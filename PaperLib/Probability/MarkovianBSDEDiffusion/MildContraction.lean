module

public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Backward Mild Feynman–Kac Operators and Bielecki Banach Contractions

Building on `PaperLib.Probability.MarkovProcess.PathLawFamily`, this module defines the backward
mild Feynman–Kac operator (`ProbabilityTheory.bsdeMildOp`), the bounded mild BSDE solution
predicate (`ProbabilityTheory.IsBSDEMildSolution`) and canonical selector
(`ProbabilityTheory.bsdeMildSolution`), the Bielecki-weighted Banach carrier
(`ProbabilityTheory.bsdeBieleckiSet`, `ProbabilityTheory.bsdeBieleckiUnweight`,
`ProbabilityTheory.bsdeBieleckiMap`), and proves strict Banach contraction and global existence and
uniqueness of bounded mild BSDE solutions on Borel topological state spaces, together with Wiener
positive and negative witnesses on `ℝ`.

## Main declarations

* `ProbabilityTheory.bsdeMildOp`, `ProbabilityTheory.bsdeMildOp_of_ge`,
  `ProbabilityTheory.bsdeMildOp_at_terminal`, `ProbabilityTheory.bsdeMildOp_zero_driver`,
  `ProbabilityTheory.IsBSDEMildSolution`, `ProbabilityTheory.isBSDEMildSolution_iff`,
  `ProbabilityTheory.bsdeMildSolution`, `ProbabilityTheory.bsdeMildOp_of_ge_eq`,
  `ProbabilityTheory.bsdeMildSolution_of_ge`, `ProbabilityTheory.bsdeMildSolution_at_terminal`.
* `ProbabilityTheory.bsdeBieleckiUnweight`, `ProbabilityTheory.abs_bsdeBieleckiUnweight_le`,
  `ProbabilityTheory.bsdeBieleckiSet`, `ProbabilityTheory.isClosed_bsdeBieleckiSet`,
  `ProbabilityTheory.isClosed_bsdeBieleckiSet_inter`,
  `ProbabilityTheory.measurable_bsdeBieleckiUnweight`,
  `ProbabilityTheory.exists_mem_bsdeBieleckiSet_unweight_eq`,
  `ProbabilityTheory.bsdeBieleckiMap`, `ProbabilityTheory.bsdeBieleckiMap_apply`,
  `ProbabilityTheory.bsdeBieleckiUnweight_bsdeBieleckiMap`.
* `ProbabilityTheory.abs_bsdeDriver_le_of_lipschitz`,
  `ProbabilityTheory.IsMarkovPathLawFamily.integrable_eval_of_bdd`,
  `ProbabilityTheory.IsMarkovPathLawFamily.intervalIntegrable_integral_profile`.
* `ProbabilityTheory.abs_bsdeMildOp_le`, `ProbabilityTheory.measurable_bsdeMildOp`,
  `ProbabilityTheory.bielecki_bsdeMildOp_sub_le`, `ProbabilityTheory.mapsTo_bsdeBieleckiMap`,
  `ProbabilityTheory.contractingWith_bsdeBieleckiMap`,
  `ProbabilityTheory.exists_isBSDEMildSolution_of_mapsTo_bsdeBieleckiMap`,
  `ProbabilityTheory.existsUnique_isBSDEMildSolution`,
  `ProbabilityTheory.isBSDEMildSolution_bsdeMildSolution`,
  `ProbabilityTheory.eq_bsdeMildSolution_of_isBSDEMildSolution`,
  `ProbabilityTheory.measurable_bsdeMildSolution`,
  `ProbabilityTheory.bsdeMildSolution_eq_bsdeMildOp`,
  `ProbabilityTheory.exists_isBSDEMildSolution_real`,
  `ProbabilityTheory.exists_not_isBSDEMildSolution_real`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Backward mild Feynman–Kac operator and bounded mild BSDE solutions -/

section BSDEMildOperator

variable {S : Type*} [TopologicalSpace S]

/-- Given a continuous-path measure family `P : S → Measure C(ℝ≥0, S)`, a maturity horizon
`T : ℝ≥0`, a terminal payoff `Φ : S → ℝ`, and a state-value BSDE driver `g : ℝ≥0 → S → ℝ → ℝ`,
the backward mild Feynman–Kac operator maps `u : ℝ≥0 → S → ℝ` to the terminal expectation plus the
driver expectation integrated over `0..(T - t)`. -/
noncomputable def bsdeMildOp (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) : ℝ :=
  (∫ ω, Φ (ω (T - t)) ∂P x) + ∫ s in (0 : ℝ)..((T - t : ℝ≥0) : ℝ),
    ∫ ω, g (t + Real.toNNReal s) (ω (Real.toNNReal s))
      (u (t + Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x

/-- Definitional unfolding of `ProbabilityTheory.bsdeMildOp` as a function of `(t, x)`. -/
theorem bsdeMildOp_def (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (u : ℝ≥0 → S → ℝ) :
    bsdeMildOp P T Φ g u = fun t x ↦ (∫ ω, Φ (ω (T - t)) ∂P x) +
      ∫ s in (0 : ℝ)..((T - t : ℝ≥0) : ℝ), ∫ ω, g (t + Real.toNNReal s) (ω (Real.toNNReal s))
        (u (t + Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bsdeMildOp` at `(t, x)`. -/
@[simp, grind =]
theorem bsdeMildOp_apply (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) :
    bsdeMildOp P T Φ g u t x = (∫ ω, Φ (ω (T - t)) ∂P x) +
      ∫ s in (0 : ℝ)..((T - t : ℝ≥0) : ℝ), ∫ ω, g (t + Real.toNNReal s) (ω (Real.toNNReal s))
        (u (t + Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x := rfl

/-- When `T ≤ t`, truncated subtraction yields `T - t = 0`, so `bsdeMildOp P T Φ g u t x` reduces
to `∫ ω, Φ (ω 0) ∂P x`. -/
theorem bsdeMildOp_of_ge (P : S → Measure C(ℝ≥0, S)) {T t : ℝ≥0} (ht : T ≤ t)
    (Φ : S → ℝ) (g : ℝ≥0 → S → ℝ → ℝ) (u : ℝ≥0 → S → ℝ) (x : S) :
    bsdeMildOp P T Φ g u t x = ∫ ω, Φ (ω 0) ∂P x := by
  rw [bsdeMildOp_apply, tsub_eq_zero_of_le ht]; simp

/-- At maturity `t = T`, `bsdeMildOp P T Φ g u T x` equals `∫ ω, Φ (ω 0) ∂P x`. -/
theorem bsdeMildOp_at_terminal (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (u : ℝ≥0 → S → ℝ) (x : S) :
    bsdeMildOp P T Φ g u T x = ∫ ω, Φ (ω 0) ∂P x :=
  bsdeMildOp_of_ge P le_rfl Φ g u x

/-- For the identically zero driver `g = 0`, `bsdeMildOp P T Φ 0 u t x` reduces to the linear
terminal expectation `∫ ω, Φ (ω (T - t)) ∂P x`. -/
theorem bsdeMildOp_zero_driver (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) :
    bsdeMildOp P T Φ 0 u t x = ∫ ω, Φ (ω (T - t)) ∂P x := by simp [bsdeMildOp_apply]

end BSDEMildOperator

section BSDEMildSolutionPredicate

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- On a topological space `S` equipped with a measurable structure, a space-time profile
`u : ℝ≥0 → S → ℝ` is a bounded mild backward Feynman–Kac solution for `(P, T, Φ, g)` if
`Function.uncurry u` is measurable on `ℝ≥0 × S`, `u` is uniformly bounded on `[0, T] × S`, and
`u t x = bsdeMildOp P T Φ g u t x` for all `t : ℝ≥0` and `x : S`. -/
def IsBSDEMildSolution (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (u : ℝ≥0 → S → ℝ) : Prop :=
  Measurable (Function.uncurry u) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ x : S, |u t x| ≤ C) ∧
    ∀ (t : ℝ≥0) (x : S), u t x = bsdeMildOp P T Φ g u t x

/-- Definitional equality for `ProbabilityTheory.IsBSDEMildSolution`. -/
theorem isBSDEMildSolution_def (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (u : ℝ≥0 → S → ℝ) :
    IsBSDEMildSolution P T Φ g u =
      (Measurable (Function.uncurry u) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ x : S, |u t x| ≤ C) ∧
        ∀ (t : ℝ≥0) (x : S), u t x = bsdeMildOp P T Φ g u t x) := rfl

/-- Characterization of `ProbabilityTheory.IsBSDEMildSolution` by measurability, boundedness, and
the mild fixed-point equation. -/
@[simp, grind =]
theorem isBSDEMildSolution_iff (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (u : ℝ≥0 → S → ℝ) :
    IsBSDEMildSolution P T Φ g u ↔
      Measurable (Function.uncurry u) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ x : S, |u t x| ≤ C) ∧
        ∀ (t : ℝ≥0) (x : S), u t x = bsdeMildOp P T Φ g u t x := Iff.rfl

/-- Constructor for `ProbabilityTheory.IsBSDEMildSolution` from joint measurability, uniform
boundedness on `[0, T] × S`, and the mild fixed-point equation. -/
theorem IsBSDEMildSolution.mk {P : S → Measure C(ℝ≥0, S)} {T : ℝ≥0} {Φ : S → ℝ}
    {g : ℝ≥0 → S → ℝ → ℝ} {u : ℝ≥0 → S → ℝ} (hmeas : Measurable (Function.uncurry u))
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ x : S, |u t x| ≤ C)
    (hfix : ∀ (t : ℝ≥0) (x : S), u t x = bsdeMildOp P T Φ g u t x) :
    IsBSDEMildSolution P T Φ g u := ⟨hmeas, hbdd, hfix⟩

/-- Joint measurability of `Function.uncurry u` for a bounded mild BSDE solution `u`. -/
theorem IsBSDEMildSolution.measurable {P : S → Measure C(ℝ≥0, S)} {T : ℝ≥0} {Φ : S → ℝ}
    {g : ℝ≥0 → S → ℝ → ℝ} {u : ℝ≥0 → S → ℝ} (hu : IsBSDEMildSolution P T Φ g u) :
    Measurable (Function.uncurry u) := hu.1

/-- Uniform bound on `[0, T] × S` for a bounded mild BSDE solution `u`. -/
theorem IsBSDEMildSolution.exists_bound {P : S → Measure C(ℝ≥0, S)} {T : ℝ≥0} {Φ : S → ℝ}
    {g : ℝ≥0 → S → ℝ → ℝ} {u : ℝ≥0 → S → ℝ} (hu : IsBSDEMildSolution P T Φ g u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ x : S, |u t x| ≤ C := hu.2.1

/-- Mild fixed-point equation for a bounded mild BSDE solution `u`. -/
theorem IsBSDEMildSolution.eq_bsdeMildOp {P : S → Measure C(ℝ≥0, S)} {T : ℝ≥0} {Φ : S → ℝ}
    {g : ℝ≥0 → S → ℝ → ℝ} {u : ℝ≥0 → S → ℝ} (hu : IsBSDEMildSolution P T Φ g u)
    (t : ℝ≥0) (x : S) : u t x = bsdeMildOp P T Φ g u t x := hu.2.2 t x

/-- Canonical bounded mild BSDE solution `(t, x) ↦ bsdeMildSolution P T Φ g t x`, selected from
`IsBSDEMildSolution P T Φ g` when a bounded mild solution exists and defaulting to `Φ x`
otherwise. -/
noncomputable def bsdeMildSolution (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (t : ℝ≥0) (x : S) : ℝ := by
  classical exact
    (if h : ∃ u : ℝ≥0 → S → ℝ, IsBSDEMildSolution P T Φ g u then Classical.choose h t x else Φ x)

/-- Definitional unfolding of `ProbabilityTheory.bsdeMildSolution` at `(t, x)`. -/
theorem bsdeMildSolution_def (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (t : ℝ≥0) (x : S) :
    bsdeMildSolution P T Φ g t x = (by
      classical exact (if h : ∃ u : ℝ≥0 → S → ℝ, IsBSDEMildSolution P T Φ g u then
        Classical.choose h t x else Φ x)) := rfl

/-- Under `IsMarkovPathLawFamily P`, `bsdeMildOp P T Φ g u t x` equals `Φ x` for every `t ≥ T`
and `x : S`. -/
theorem bsdeMildOp_of_ge_eq {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {T t : ℝ≥0} (ht : T ≤ t) (Φ : S → ℝ) (g : ℝ≥0 → S → ℝ → ℝ)
    (u : ℝ≥0 → S → ℝ) (x : S) : bsdeMildOp P T Φ g u t x = Φ x := by
  have := hP.isProbabilityMeasure x
  rw [bsdeMildOp_of_ge P ht Φ g u x]
  have hae : (fun ω : C(ℝ≥0, S) ↦ Φ (ω 0)) =ᵐ[P x] fun _ ↦ Φ x := by
    filter_upwards [hP.ae_eval_zero_eq x] with ω hω; rw [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Under `IsMarkovPathLawFamily P`, any bounded mild BSDE solution `u` agrees with `Φ` on
`[T, ∞) × S`. -/
theorem IsBSDEMildSolution.eq_of_ge {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {T : ℝ≥0} {Φ : S → ℝ} {g : ℝ≥0 → S → ℝ → ℝ} {u : ℝ≥0 → S → ℝ}
    (hu : IsBSDEMildSolution P T Φ g u) {t : ℝ≥0} (ht : T ≤ t) (x : S) : u t x = Φ x :=
  (hu.eq_bsdeMildOp t x).trans (bsdeMildOp_of_ge_eq hP ht Φ g u x)

/-- Post-maturity evaluation: under `IsMarkovPathLawFamily P`, `bsdeMildSolution P T Φ g t x = Φ x`
for every `t ≥ T` and `x : S`. -/
theorem bsdeMildSolution_of_ge {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {T t : ℝ≥0} (ht : T ≤ t) (Φ : S → ℝ) (g : ℝ≥0 → S → ℝ → ℝ) (x : S) :
    bsdeMildSolution P T Φ g t x = Φ x := by
  classical
  rw [bsdeMildSolution_def]; split_ifs with hex
  · exact (Classical.choose_spec hex).eq_of_ge hP ht x
  · rfl

/-- At maturity `t = T`, `bsdeMildSolution P T Φ g T x = Φ x` under `IsMarkovPathLawFamily P`. -/
theorem bsdeMildSolution_at_terminal {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (T : ℝ≥0) (Φ : S → ℝ) (g : ℝ≥0 → S → ℝ → ℝ) (x : S) :
    bsdeMildSolution P T Φ g T x = Φ x :=
  bsdeMildSolution_of_ge hP le_rfl Φ g x

end BSDEMildSolutionPredicate

/-! ### Analytical helpers, measurability, and backward Bielecki contraction -/

section PureAnalyticalHelpers

private lemma integral_exp_mul_sub (α τ : ℝ) (hα : α ≠ 0) :
    ∫ s in (0 : ℝ)..τ, Real.exp (α * (τ - s)) = (Real.exp (α * τ) - 1) / α := by
  have hderiv : ∀ s ∈ uIcc 0 τ,
      HasDerivAt (fun s : ℝ ↦ -(Real.exp (α * (τ - s)) / α)) (Real.exp (α * (τ - s))) s := by
    intro s _
    have hd1 : HasDerivAt (fun s : ℝ ↦ α * (τ - s)) (α * (0 - 1)) s :=
      ((hasDerivAt_const s τ).sub (hasDerivAt_id' s)).const_mul α
    convert (hd1.exp.div_const α).neg using 1
    field_simp [hα]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 τ)]; simp; ring

/-- Pointwise linear-growth bound for a BSDE driver `g : ℝ≥0 → S → ℝ → ℝ` that is bounded at
`0` by `M₀` and `L`-Lipschitz in its real value argument on `[0, T] × S`:
`|g r y z| ≤ |M₀| + |L| * |z|` for all `r ≤ T`, `y : S`, and `z : ℝ`. -/
lemma abs_bsdeDriver_le_of_lipschitz {S : Type*} {T : ℝ≥0} {g : ℝ≥0 → S → ℝ → ℝ} {M₀ L : ℝ}
    (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    {r : ℝ≥0} (hr : r ≤ T) (y : S) (z : ℝ) : |g r y z| ≤ |M₀| + |L| * |z| := by
  have h1 := (hg_zero r hr y).trans (le_abs_self M₀)
  have h2 := hg_lip r hr y z 0; rw [sub_zero] at h2
  have h3 : |g r y z| ≤ |g r y z - g r y 0| + |g r y 0| := by
    simpa using abs_add_le (g r y z - g r y 0) (g r y 0)
  linarith [mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg z)]

private lemma exp_bielecki_le {T t : ℝ≥0} (α : ℝ) :
    Real.exp (α * ((T - t : ℝ≥0) : ℝ)) ≤ Real.exp (|α| * (T : ℝ)) :=
  Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self α) (NNReal.coe_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr tsub_le_self) (abs_nonneg α)))

private lemma bsdeBieleckiWeight_memℓp {S : Type*} {T : ℝ≥0} {α : ℝ} {u : ℝ≥0 → S → ℝ}
    {C C_post : ℝ} (hu_bdd : ∀ t ≤ T, ∀ y : S, |u t y| ≤ C)
    (hu_post : ∀ t, T ≤ t → ∀ y : S, |u t y| ≤ C_post) :
    Memℓp (fun p : ℝ≥0 × S ↦ Real.exp (-α * ((T - p.1 : ℝ≥0) : ℝ)) * u p.1 p.2) ∞ := by
  refine memℓp_infty ⟨Real.exp (|α| * (T : ℝ)) * max |C| |C_post|, ?_⟩
  rintro _ ⟨⟨t, x⟩, rfl⟩; dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-α * ((T - t : ℝ≥0) : ℝ)) ≤ Real.exp (|α| * (T : ℝ)) := by
    simpa only [abs_neg] using exp_bielecki_le (T := T) (t := t) (-α)
  have hu_le : |u t x| ≤ max |C| |C_post| := by
    rcases le_total t T with ht | ht
    · exact ((hu_bdd t ht x).trans (le_abs_self C)).trans (le_max_left _ _)
    · exact ((hu_post t ht x).trans (le_abs_self C_post)).trans (le_max_right _ _)
  exact mul_le_mul hexp hu_le (abs_nonneg _) (Real.exp_nonneg _)

private lemma tendsto_lp_apply {ι : Type*} {wseq : ℕ → lp (fun _ : ι ↦ ℝ) ∞}
    {wlim : lp (fun _ : ι ↦ ℝ) ∞} (hw_tend : Filter.Tendsto wseq Filter.atTop (𝓝 wlim))
    (p : ι) : Filter.Tendsto (fun n ↦ (wseq n : ι → ℝ) p) Filter.atTop (𝓝 ((wlim : ι → ℝ) p)) := by
  rw [Metric.tendsto_atTop] at hw_tend ⊢; intro ε hε; obtain ⟨N, hN⟩ := hw_tend ε hε
  refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (hN n hn)⟩
  rw [dist_eq_norm, dist_eq_norm]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero (wseq n - wlim) p

end PureAnalyticalHelpers

section BieleckiCarrierDefs

/-- Unweighting map restoring `(t, x) ↦ exp (α * (T - t)) * w (t, x)` from `w` in `ℓ^∞`. -/
noncomputable def bsdeBieleckiUnweight {S : Type*} (T : ℝ≥0) (α : ℝ)
    (w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) (t : ℝ≥0) (x : S) : ℝ :=
  Real.exp (α * ((T - t : ℝ≥0) : ℝ)) * (w : ℝ≥0 × S → ℝ) (t, x)

/-- Definitional unfolding of `ProbabilityTheory.bsdeBieleckiUnweight`. -/
theorem bsdeBieleckiUnweight_def {S : Type*} (T : ℝ≥0) (α : ℝ)
    (w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) : bsdeBieleckiUnweight T α w = fun t x ↦
      Real.exp (α * ((T - t : ℝ≥0) : ℝ)) * (w : ℝ≥0 × S → ℝ) (t, x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bsdeBieleckiUnweight` at `(t, x)`. -/
@[simp, grind =]
theorem bsdeBieleckiUnweight_apply {S : Type*} (T : ℝ≥0) (α : ℝ)
    (w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) (t : ℝ≥0) (x : S) : bsdeBieleckiUnweight T α w t x =
      Real.exp (α * ((T - t : ℝ≥0) : ℝ)) * (w : ℝ≥0 × S → ℝ) (t, x) := rfl

/-- Uniform pointwise bound on `bsdeBieleckiUnweight T α w` in terms of `‖w‖`. -/
theorem abs_bsdeBieleckiUnweight_le {S : Type*} (T : ℝ≥0) (α : ℝ)
    (w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) (t : ℝ≥0) (x : S) :
    |bsdeBieleckiUnweight T α w t x| ≤ Real.exp (|α| * (T : ℝ)) * ‖w‖ := by
  rw [bsdeBieleckiUnweight_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hw_le : |(w : ℝ≥0 × S → ℝ) (t, x)| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero w (t, x)
  exact mul_le_mul (exp_bielecki_le α) hw_le (abs_nonneg _) (Real.exp_nonneg _)

/-- Closed subspace of `lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞` of jointly measurable profiles. -/
def bsdeBieleckiSet {S : Type*} [MeasurableSpace S] : Set (lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) :=
  {w | Measurable (fun p : ℝ≥0 × S ↦ (w : ℝ≥0 × S → ℝ) p)}

/-- Definitional unfolding of `ProbabilityTheory.bsdeBieleckiSet`. -/
theorem bsdeBieleckiSet_def {S : Type*} [MeasurableSpace S] : bsdeBieleckiSet (S := S) =
    {w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞ | Measurable (fun p : ℝ≥0 × S ↦ (w : ℝ≥0 × S → ℝ) p)} := rfl

/-- Membership characterization for `ProbabilityTheory.bsdeBieleckiSet`. -/
@[simp, grind =]
theorem mem_bsdeBieleckiSet_iff {S : Type*} [MeasurableSpace S]
    (w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) :
    w ∈ bsdeBieleckiSet (S := S) ↔ Measurable (fun p : ℝ≥0 × S ↦ (w : ℝ≥0 × S → ℝ) p) := Iff.rfl

/-- `bsdeBieleckiSet` is closed in `lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞` under the uniform norm. -/
theorem isClosed_bsdeBieleckiSet {S : Type*} [MeasurableSpace S] :
    IsClosed (bsdeBieleckiSet (S := S)) :=
  IsSeqClosed.isClosed fun _ _ hw_mem hw_tend ↦
    measurable_of_tendsto_metrizable hw_mem (tendsto_pi_nhds.mpr (tendsto_lp_apply hw_tend))

/-- Any subset of `bsdeBieleckiSet` cut out by a pointwise-closed condition on
`bsdeBieleckiUnweight T α w` is closed in `lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞`. -/
theorem isClosed_bsdeBieleckiSet_inter {S : Type*} [MeasurableSpace S]
    {Q : (ℝ≥0 → S → ℝ) → Prop} (T : ℝ≥0) (α : ℝ)
    (hQ : ∀ (wseq : ℕ → lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) (wlim : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞),
      (∀ n, Q (bsdeBieleckiUnweight T α (wseq n))) →
      (∀ p : ℝ≥0 × S,
        Filter.Tendsto (fun n ↦ (wseq n : ℝ≥0 × S → ℝ) p) Filter.atTop
          (𝓝 ((wlim : ℝ≥0 × S → ℝ) p))) →
      Q (bsdeBieleckiUnweight T α wlim)) :
    IsClosed {w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞ |
      w ∈ bsdeBieleckiSet (S := S) ∧ Q (bsdeBieleckiUnweight T α w)} :=
  IsSeqClosed.isClosed fun wseq wlim hw_mem hw_tend ↦
    ⟨measurable_of_tendsto_metrizable (fun n ↦ (hw_mem n).1)
      (tendsto_pi_nhds.mpr (tendsto_lp_apply hw_tend)),
      hQ wseq wlim (fun n ↦ (hw_mem n).2) (tendsto_lp_apply hw_tend)⟩

/-- Unweighting any element of `bsdeBieleckiSet` produces a jointly measurable profile on
`ℝ≥0 × S`. -/
theorem measurable_bsdeBieleckiUnweight {S : Type*} [MeasurableSpace S] (T : ℝ≥0) (α : ℝ)
    {w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞} (hw : w ∈ bsdeBieleckiSet (S := S)) :
    Measurable (Function.uncurry (bsdeBieleckiUnweight T α w)) :=
  (Real.continuous_exp.measurable.comp (measurable_const.mul
    (NNReal.continuous_coe.measurable.comp (measurable_const.sub measurable_fst)))).mul hw

/-- Any jointly measurable profile `u : ℝ≥0 → S → ℝ` bounded on `[0, T] × S` and on `[T, ∞) × S`
lifts to an element `w ∈ bsdeBieleckiSet` satisfying `bsdeBieleckiUnweight T α w = u`. -/
theorem exists_mem_bsdeBieleckiSet_unweight_eq {S : Type*} [MeasurableSpace S] {T : ℝ≥0} {α : ℝ}
    {u : ℝ≥0 → S → ℝ} (hu_meas : Measurable (Function.uncurry u))
    {C C_post : ℝ} (hu_bdd : ∀ t ≤ T, ∀ y : S, |u t y| ≤ C)
    (hu_post : ∀ t, T ≤ t → ∀ y : S, |u t y| ≤ C_post) :
    ∃ w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞, w ∈ bsdeBieleckiSet (S := S) ∧
      (∀ p : ℝ≥0 × S, (w : ℝ≥0 × S → ℝ) p = Real.exp (-α * ((T - p.1 : ℝ≥0) : ℝ)) * u p.1 p.2) ∧
      bsdeBieleckiUnweight T α w = u := by
  let w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞ :=
    ⟨fun p ↦ Real.exp (-α * ((T - p.1 : ℝ≥0) : ℝ)) * u p.1 p.2,
      bsdeBieleckiWeight_memℓp (α := α) hu_bdd hu_post⟩
  refine ⟨w, (Real.continuous_exp.measurable.comp (measurable_const.mul
    (NNReal.continuous_coe.measurable.comp (measurable_const.sub measurable_fst)))).mul hu_meas,
    fun _ ↦ rfl, ?_⟩
  ext t x; rw [bsdeBieleckiUnweight_apply]
  change Real.exp (α * ((T - t : ℝ≥0) : ℝ)) *
    (Real.exp (-α * ((T - t : ℝ≥0) : ℝ)) * u t x) = u t x
  rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

/-- Backward Bielecki-weighted Feynman–Kac operator on `lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞`, mapping
`w ∈ bsdeBieleckiSet` to `p ↦ exp (-α * (T - p.1)) * bsdeMildOp P T Φ g (unweight w) p.1 p.2`. -/
noncomputable def bsdeBieleckiMap {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (α : ℝ)
    (w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞ := by
  classical exact
    (if h : w ∈ bsdeBieleckiSet (S := S) ∧
        Memℓp (fun p : ℝ≥0 × S ↦ Real.exp (-α * ((T - p.1 : ℝ≥0) : ℝ)) *
          bsdeMildOp P T Φ g (bsdeBieleckiUnweight T α w) p.1 p.2) ∞ then
      ⟨fun p ↦ Real.exp (-α * ((T - p.1 : ℝ≥0) : ℝ)) *
        bsdeMildOp P T Φ g (bsdeBieleckiUnweight T α w) p.1 p.2, h.2⟩
    else 0)

/-- Definitional unfolding of `ProbabilityTheory.bsdeBieleckiMap`. -/
theorem bsdeBieleckiMap_def {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (P : S → Measure C(ℝ≥0, S)) (T : ℝ≥0) (Φ : S → ℝ)
    (g : ℝ≥0 → S → ℝ → ℝ) (α : ℝ) (w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) :
    bsdeBieleckiMap P T Φ g α w = (by
      classical exact
        (if h : w ∈ bsdeBieleckiSet (S := S) ∧
            Memℓp (fun p : ℝ≥0 × S ↦ Real.exp (-α * ((T - p.1 : ℝ≥0) : ℝ)) *
              bsdeMildOp P T Φ g (bsdeBieleckiUnweight T α w) p.1 p.2) ∞ then
          ⟨fun p ↦ Real.exp (-α * ((T - p.1 : ℝ≥0) : ℝ)) *
            bsdeMildOp P T Φ g (bsdeBieleckiUnweight T α w) p.1 p.2, h.2⟩
        else 0)) := rfl

/-- Uniform pointwise bound on `bsdeMildOp P T Φ g u t x` when `|Φ| ≤ MΦ`, `|g · · 0| ≤ M₀`,
`g` is `L`-Lipschitz in `y`, and `|u| ≤ C` on `[0, T] × S`. -/
theorem abs_bsdeMildOp_le {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ} (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    {u : ℝ≥0 → S → ℝ} {C : ℝ} (hu_bdd : ∀ t ≤ T, ∀ y : S, |u t y| ≤ C)
    (t : ℝ≥0) (x : S) :
    |bsdeMildOp P T Φ g u t x| ≤ MΦ + ((T - t : ℝ≥0) : ℝ) * (M₀ + L * C) := by
  have := hP.isProbabilityMeasure x
  have hterm_le (r : ℝ≥0) : |∫ ω, Φ (ω r) ∂P x| ≤ MΦ := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P x)
        (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hΦ_bdd _))
  rcases le_or_gt T t with ht | ht
  · rw [bsdeMildOp_of_ge P ht Φ g u x, tsub_eq_zero_of_le ht]; simpa using hterm_le 0
  · have ht_le : t ≤ T := ht.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ ∫ ω, g (t + Real.toNNReal s) (ω (Real.toNNReal s))
        (u (t + Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x)
      (C := M₀ + L * C) (a := (0 : ℝ)) (b := ((T - t : ℝ≥0) : ℝ)) fun s hs ↦ by
        rw [uIoc_of_le (NNReal.coe_nonneg _), mem_Ioc] at hs
        have hts : t + Real.toNNReal s ≤ T :=
          (le_tsub_iff_left ht_le).mp (Real.toNNReal_le_iff_le_coe.mpr hs.2)
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ ?_)).trans_eq
          (by rw [probReal_univ, mul_one])
        let r' := t + Real.toNNReal s; let y' := ω (Real.toNNReal s)
        have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hg_zero r' hts y')
        have hdrv := abs_bsdeDriver_le_of_lipschitz hg_zero hg_lip hts y' (u r' y')
        rw [abs_of_nonneg hM₀, abs_of_nonneg hL] at hdrv
        rw [Real.norm_eq_abs]
        linarith [mul_le_mul_of_nonneg_left (hu_bdd r' hts y') hL]
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _), mul_comm] at hle
    rw [bsdeMildOp_apply]; exact (abs_add_le _ _).trans (add_le_add (hterm_le (T - t)) hle)

private lemma memℓp_bsdeBieleckiMap_aux {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ} (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} {M₀ L α : ℝ} (hL : 0 ≤ L)
    (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    (w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) :
    Memℓp (fun p : ℝ≥0 × S ↦ Real.exp (-α * ((T - p.1 : ℝ≥0) : ℝ)) *
      bsdeMildOp P T Φ g (bsdeBieleckiUnweight T α w) p.1 p.2) ∞ := by
  let Cw : ℝ := Real.exp (|α| * (T : ℝ)) * ‖w‖
  have hCw : 0 ≤ Cw := mul_nonneg (Real.exp_nonneg _) (norm_nonneg w)
  refine memℓp_infty ⟨Real.exp (|α| * (T : ℝ)) * (|MΦ| + (T : ℝ) * (|M₀| + L * Cw)), ?_⟩
  rintro _ ⟨⟨t, x⟩, rfl⟩; dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-α * ((T - t : ℝ≥0) : ℝ)) ≤ Real.exp (|α| * (T : ℝ)) := by
    simpa only [abs_neg] using exp_bielecki_le (T := T) (t := t) (-α)
  have hop := (abs_bsdeMildOp_le hP T (fun y ↦ (hΦ_bdd y).trans (le_abs_self MΦ)) hL
    (fun s hs y ↦ (hg_zero s hs y).trans (le_abs_self M₀)) hg_lip
    (fun s _ y ↦ abs_bsdeBieleckiUnweight_le T α w s y) t x).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr tsub_le_self) (by positivity)) _)
  exact mul_le_mul hexp hop (abs_nonneg _) (Real.exp_nonneg _)

/-- Pointwise evaluation of `ProbabilityTheory.bsdeBieleckiMap` on `bsdeBieleckiSet` under
bounded terminal payoff and bounded-at-`0` `y`-Lipschitz driver hypotheses. -/
theorem bsdeBieleckiMap_apply {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ} (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    (α : ℝ) {w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞} (hw : w ∈ bsdeBieleckiSet (S := S))
    (t : ℝ≥0) (x : S) :
    (bsdeBieleckiMap P T Φ g α w : ℝ≥0 × S → ℝ) (t, x) =
      Real.exp (-α * ((T - t : ℝ≥0) : ℝ)) *
        bsdeMildOp P T Φ g (bsdeBieleckiUnweight T α w) t x := by
  have hcw : w ∈ bsdeBieleckiSet (S := S) ∧ _ :=
    ⟨hw, memℓp_bsdeBieleckiMap_aux hP T hΦ_bdd hL hg_zero hg_lip (α := α) w⟩
  rw [bsdeBieleckiMap_def, dite_eq_left hcw]

/-- Unweighting `ProbabilityTheory.bsdeBieleckiMap` on `bsdeBieleckiSet` recovers `bsdeMildOp`
applied to `bsdeBieleckiUnweight T α w`. -/
theorem bsdeBieleckiUnweight_bsdeBieleckiMap
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ} (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    (α : ℝ) {w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞} (hw : w ∈ bsdeBieleckiSet (S := S))
    (t : ℝ≥0) (x : S) :
    bsdeBieleckiUnweight T α (bsdeBieleckiMap P T Φ g α w) t x =
      bsdeMildOp P T Φ g (bsdeBieleckiUnweight T α w) t x := by
  rw [bsdeBieleckiUnweight_apply,
    bsdeBieleckiMap_apply hP T hΦ_bdd hL hg_zero hg_lip α hw t x, ← mul_assoc,
    ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

end BieleckiCarrierDefs

section BSDEBieleckiContraction

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Joint measurability of `bsdeMildOp P T Φ g u` on `ℝ≥0 × S` for measurable `Φ`, `g`, `u` under
`IsMarkovPathLawFamily P`. -/
theorem measurable_bsdeMildOp {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (T : ℝ≥0) {Φ : S → ℝ} (hΦ : Measurable Φ) {g : ℝ≥0 → S → ℝ → ℝ}
    (hg : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {u : ℝ≥0 → S → ℝ} (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry (bsdeMildOp P T Φ g u)) := by
  have hterm1 : Measurable (fun p : ℝ≥0 × S ↦ ∫ ω, Φ (ω (T - p.1)) ∂P p.2) :=
    measurable_integral_pathLaw (F := fun q : ℝ≥0 × S × C(ℝ≥0, S) ↦ Φ (q.2.2 (T - q.1))) hP
      (hΦ.comp ((continuous_eval.comp continuous_swap).measurable.comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd.snd)))
  have hinner : Measurable (fun q : (ℝ≥0 × ℝ≥0) × S ↦
      ∫ ω, g q.1.1 (ω q.1.2) (u q.1.1 (ω q.1.2)) ∂P q.2) := by
    have hev : Measurable (fun r : (ℝ≥0 × ℝ≥0) × S × C(ℝ≥0, S) ↦ r.2.2 r.1.2) :=
      (continuous_eval.comp continuous_swap).measurable.comp
        (measurable_fst.snd.prodMk measurable_snd.snd)
    exact measurable_integral_pathLaw hP
      (F := fun r : (ℝ≥0 × ℝ≥0) × S × C(ℝ≥0, S) ↦ g r.1.1 (r.2.2 r.1.2) (u r.1.1 (r.2.2 r.1.2)))
      (hg.comp (measurable_fst.fst.prodMk (hev.prodMk (hu.comp (measurable_fst.fst.prodMk hev)))))
  refine hterm1.add (measurable_intervalIntegral_zero
    (g := fun p : ℝ≥0 × S ↦ ((T - p.1 : ℝ≥0) : ℝ))
    (NNReal.continuous_coe.measurable.comp (measurable_const.sub measurable_fst))
    (fun _ ↦ NNReal.coe_nonneg _) ?_)
  exact hinner.comp (((measurable_fst.fst.add (measurable_real_toNNReal.comp
    measurable_snd)).prodMk (measurable_real_toNNReal.comp measurable_snd)).prodMk
    measurable_fst.snd)

/-- Under a Markov path law family `P`, evaluating a bounded measurable function `f : S → ℝ` along
a continuous path at time `s : ℝ≥0` is integrable with respect to `P x`. -/
lemma IsMarkovPathLawFamily.integrable_eval_of_bdd {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {f : S → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hf_bdd : ∀ y : S, |f y| ≤ B) (s : ℝ≥0) (x : S) :
    Integrable (fun ω : C(ℝ≥0, S) ↦ f (ω s)) (P x) := by
  have := hP.isProbabilityMeasure x
  exact Integrable.mono' (integrable_const |B|)
    (hf_meas.comp (ContinuousMap.measurable_eval s)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le ((hf_bdd _).trans (le_abs_self B)))

/-- Under a Markov path law family `P`, for any jointly measurable profile `w : ℝ≥0 → S → ℝ` that
is uniformly bounded on `[0, T] × S`, the shifted path expectation
`s ↦ ∫ ω, w (t + Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x` is interval-integrable on
`0..(T - t)` for every `t ≤ T` and `x : S`. -/
lemma IsMarkovPathLawFamily.intervalIntegrable_integral_profile {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {T : ℝ≥0} {w : ℝ≥0 → S → ℝ}
    (hw_meas : Measurable (Function.uncurry w))
    {B : ℝ} (hw_bdd : ∀ t ≤ T, ∀ y : S, |w t y| ≤ B) {t : ℝ≥0} (ht : t ≤ T) (x : S) :
    IntervalIntegrable (fun s ↦ ∫ ω, w (t + Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x)
      volume 0 ((T - t : ℝ≥0) : ℝ) := by
  have := hP.isProbabilityMeasure x
  refine MeasureTheory.IntegrableOn.intervalIntegrable (Integrable.mono'
    (integrableOn_const (C := |B|) (hs := by simp)) ?_ ?_)
  · have hev : Measurable (fun q : ℝ × S × C(ℝ≥0, S) ↦ q.2.2 (Real.toNNReal q.1)) :=
      (continuous_eval.comp continuous_swap).measurable.comp
        ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd.snd)
    have htm : Measurable (fun q : ℝ × S × C(ℝ≥0, S) ↦ t + Real.toNNReal q.1) :=
      measurable_const.add (measurable_real_toNNReal.comp measurable_fst)
    exact ((measurable_integral_pathLaw hP (hw_meas.comp (htm.prodMk hev))).comp
      (measurable_prodMk_right (m := inferInstance))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_uIcc, uIcc_of_le (NNReal.coe_nonneg _)]
    refine ae_of_all _ fun s hs ↦ ?_
    have hts : t + Real.toNNReal s ≤ T :=
      (le_tsub_iff_left ht).mp (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦
      (Real.norm_eq_abs _).trans_le ((hw_bdd _ hts _).trans (le_abs_self B)))).trans_eq
      (by rw [probReal_univ, mul_one])

/-- Pointwise backward Bielecki contraction inequality: for `0 ≤ L < α`, if the `α`-weighted
difference of bounded jointly measurable `u₁, u₂` is at most `D ≥ 0`, then the `α`-weighted
difference of their `bsdeMildOp` images is at most `(L / α) * D`. -/
theorem bielecki_bsdeMildOp_sub_le {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (T : ℝ≥0) (Φ : S → ℝ) {g : ℝ≥0 → S → ℝ → ℝ}
    (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L α : ℝ} (hL : 0 ≤ L) (hLα : L < α)
    (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    {u₁ u₂ : ℝ≥0 → S → ℝ} (hu₁_meas : Measurable (Function.uncurry u₁))
    (hu₂_meas : Measurable (Function.uncurry u₂))
    {C₁ C₂ : ℝ} (hu₁_bdd : ∀ t ≤ T, ∀ y : S, |u₁ t y| ≤ C₁)
    (hu₂_bdd : ∀ t ≤ T, ∀ y : S, |u₂ t y| ≤ C₂)
    {D : ℝ} (hD : 0 ≤ D)
    (hdiff : ∀ (r : ℝ≥0) (y : S),
      Real.exp (-α * ((T - r : ℝ≥0) : ℝ)) * |u₁ r y - u₂ r y| ≤ D)
    (t : ℝ≥0) (x : S) :
    Real.exp (-α * ((T - t : ℝ≥0) : ℝ)) *
        |bsdeMildOp P T Φ g u₁ t x - bsdeMildOp P T Φ g u₂ t x| ≤
      (L / α) * D := by
  have := hP.isProbabilityMeasure x
  have hα_pos : 0 < α := hL.trans_lt hLα
  rcases le_or_gt T t with ht | ht
  · rw [bsdeMildOp_of_ge P ht, bsdeMildOp_of_ge P ht, sub_self, abs_zero, mul_zero]
    exact mul_nonneg (div_nonneg hL hα_pos.le) hD
  · have ht_le : t ≤ T := ht.le
    let τ : ℝ := ((T - t : ℝ≥0) : ℝ)
    have hτ_nn : 0 ≤ τ := NNReal.coe_nonneg _
    let w₁ (r : ℝ≥0) (y : S) : ℝ := g r y (u₁ r y)
    let w₂ (r : ℝ≥0) (y : S) : ℝ := g r y (u₂ r y)
    have hw₁_meas : Measurable (Function.uncurry w₁) :=
      hg_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk hu₁_meas))
    have hw₂_meas : Measurable (Function.uncurry w₂) :=
      hg_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk hu₂_meas))
    have hw₁_bdd : ∀ r ≤ T, ∀ y : S, |w₁ r y| ≤ |M₀| + |L| * |C₁| := fun r hr y ↦
      (abs_bsdeDriver_le_of_lipschitz hg_zero hg_lip hr y _).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left
          ((hu₁_bdd r hr y).trans (le_abs_self C₁)) (abs_nonneg L)) _)
    have hw₂_bdd : ∀ r ≤ T, ∀ y : S, |w₂ r y| ≤ |M₀| + |L| * |C₂| := fun r hr y ↦
      (abs_bsdeDriver_le_of_lipschitz hg_zero hg_lip hr y _).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left
          ((hu₂_bdd r hr y).trans (le_abs_self C₂)) (abs_nonneg L)) _)
    have hint1 := hP.intervalIntegrable_integral_profile hw₁_meas hw₁_bdd ht_le x
    have hint2 := hP.intervalIntegrable_integral_profile hw₂_meas hw₂_bdd ht_le x
    let gDiff (s : ℝ) : ℝ :=
      (∫ ω, g (t + Real.toNNReal s) (ω (Real.toNNReal s))
          (u₁ (t + Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) -
        (∫ ω, g (t + Real.toNNReal s) (ω (Real.toNNReal s))
          (u₂ (t + Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x)
    have hsub_eq : bsdeMildOp P T Φ g u₁ t x - bsdeMildOp P T Φ g u₂ t x =
        ∫ s in (0 : ℝ)..τ, gDiff s := by
      rw [bsdeMildOp_apply, bsdeMildOp_apply, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hint1 hint2]
    rw [hsub_eq]
    have hint_le : |∫ s in (0 : ℝ)..τ, gDiff s| ≤
        (L * D) * ∫ s in (0 : ℝ)..τ, Real.exp (α * (τ - s)) := by
      rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hτ_nn).trans
        (intervalIntegral.integral_mono_on hτ_nn (hint1.sub hint2).norm
          (Continuous.intervalIntegrable (by fun_prop) 0 τ) fun s ⟨hs0, hsτ⟩ ↦ ?_)
      have hs_le : Real.toNNReal s ≤ T - t := Real.toNNReal_le_iff_le_coe.mpr hsτ
      have hts : t + Real.toNNReal s ≤ T := (le_tsub_iff_left ht_le).mp hs_le
      have hcoe_sub : ((T - (t + Real.toNNReal s) : ℝ≥0) : ℝ) = τ - s := by
        rw [tsub_add_eq_tsub_tsub, NNReal.coe_sub hs_le, Real.coe_toNNReal s hs0]
      dsimp only [gDiff]
      rw [← integral_sub
        (hP.integrable_eval_of_bdd
          (f := fun y ↦ g (t + Real.toNNReal s) y (u₁ (t + Real.toNNReal s) y))
          (hw₁_meas.comp (measurable_prodMk_left (m := inferInstance)))
          (hw₁_bdd _ hts) (Real.toNNReal s) x)
        (hP.integrable_eval_of_bdd
          (f := fun y ↦ g (t + Real.toNNReal s) y (u₂ (t + Real.toNNReal s) y))
          (hw₂_meas.comp (measurable_prodMk_left (m := inferInstance)))
          (hw₂_bdd _ hts) (Real.toNNReal s) x)]
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ ?_)).trans_eq
        (by rw [probReal_univ, mul_one])
      rw [Real.norm_eq_abs]
      have hd := hdiff (t + Real.toNNReal s) (ω (Real.toNNReal s)); rw [hcoe_sub] at hd
      have hpt : |u₁ (t + Real.toNNReal s) (ω (Real.toNNReal s)) -
          u₂ (t + Real.toNNReal s) (ω (Real.toNNReal s))| ≤ Real.exp (α * (τ - s)) * D := by
        calc |u₁ (t + Real.toNNReal s) (ω (Real.toNNReal s)) -
              u₂ (t + Real.toNNReal s) (ω (Real.toNNReal s))|
            = Real.exp (α * (τ - s)) * (Real.exp (-α * (τ - s)) *
                |u₁ (t + Real.toNNReal s) (ω (Real.toNNReal s)) -
                  u₂ (t + Real.toNNReal s) (ω (Real.toNNReal s))|) := by
              rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (α * (τ - s)) * D := mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)
      exact (hg_lip _ hts _ _ _).trans ((mul_le_mul_of_nonneg_left hpt hL).trans_eq (by ring))
    rw [integral_exp_mul_sub α τ hα_pos.ne'] at hint_le
    have he_sub : Real.exp (-α * τ) * ((Real.exp (α * τ) - 1) / α) ≤ 1 / α := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hα_pos, mul_sub, ← Real.exp_add, mul_one,
        neg_mul, neg_add_cancel, Real.exp_zero]
      linarith [Real.exp_pos (-(α * τ))]
    calc Real.exp (-α * τ) * |∫ s in (0 : ℝ)..τ, gDiff s|
        ≤ Real.exp (-α * τ) * ((L * D) * ((Real.exp (α * τ) - 1) / α)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.exp_nonneg _)
      _ = (L * D) * (Real.exp (-α * τ) * ((Real.exp (α * τ) - 1) / α)) := by ring
      _ ≤ (L * D) * (1 / α) := mul_le_mul_of_nonneg_left he_sub (mul_nonneg hL hD)
      _ = (L / α) * D := by ring

/-- Under the standing measurability, boundedness, and Lipschitz hypotheses, `bsdeBieleckiMap`
maps `bsdeBieleckiSet` into itself. -/
theorem mapsTo_bsdeBieleckiMap {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ} (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    (α : ℝ) :
    MapsTo (bsdeBieleckiMap P T Φ g α) (bsdeBieleckiSet (S := S)) (bsdeBieleckiSet (S := S)) := by
  intro w hw
  have cond : w ∈ bsdeBieleckiSet (S := S) ∧ _ :=
    ⟨hw, memℓp_bsdeBieleckiMap_aux hP T hΦ_bdd hL hg_zero hg_lip (α := α) w⟩
  rw [mem_bsdeBieleckiSet_iff, bsdeBieleckiMap_def, dite_eq_left cond]
  exact (Real.continuous_exp.measurable.comp (measurable_const.mul
    (NNReal.continuous_coe.measurable.comp (measurable_const.sub measurable_fst)))).mul
    (measurable_bsdeMildOp hP T hΦ_meas hg_meas (measurable_bsdeBieleckiUnweight T α hw))

/-- Packaged Banach contraction on `bsdeBieleckiSet`: for `0 ≤ L < α`, restricting
`bsdeBieleckiMap P T Φ g α` to `bsdeBieleckiSet` is `ContractingWith ⟨L / α, _⟩` with strict
contraction factor `L / α < 1`. -/
theorem contractingWith_bsdeBieleckiMap {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ} (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L α : ℝ} (hL : 0 ≤ L) (hLα : L < α)
    (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|) :
    ContractingWith ⟨L / α, div_nonneg hL (hL.trans_lt hLα).le⟩
      ((mapsTo_bsdeBieleckiMap hP T hΦ_meas hΦ_bdd hg_meas hL hg_zero hg_lip α).restrict
        (bsdeBieleckiMap P T Φ g α) (bsdeBieleckiSet (S := S)) (bsdeBieleckiSet (S := S))) := by
  have hα_pos : 0 < α := hL.trans_lt hLα
  refine ⟨by change L / α < 1; exact (div_lt_one hα_pos).mpr hLα,
    lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply,
    MapsTo.val_restrict_apply, dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le
    (mul_nonneg (div_nonneg hL hα_pos.le) (norm_nonneg (w₁.1 - w₂.1))) fun ⟨t, x⟩ ↦ ?_
  have happly : (bsdeBieleckiMap P T Φ g α w₁.1 - bsdeBieleckiMap P T Φ g α w₂.1 :
      lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) (t, x) =
      Real.exp (-α * ((T - t : ℝ≥0) : ℝ)) *
        (bsdeMildOp P T Φ g (bsdeBieleckiUnweight T α w₁.1) t x -
          bsdeMildOp P T Φ g (bsdeBieleckiUnweight T α w₂.1) t x) := by
    rw [lp.coeFn_sub, Pi.sub_apply,
      bsdeBieleckiMap_apply hP T hΦ_bdd hL hg_zero hg_lip α w₁.2 t x,
      bsdeBieleckiMap_apply hP T hΦ_bdd hL hg_zero hg_lip α w₂.2 t x]
    ring
  rw [happly, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  change _ ≤ (L / α) * ‖w₁.1 - w₂.1‖
  refine bielecki_bsdeMildOp_sub_le hP T Φ hg_meas hL hLα hg_zero hg_lip
    (measurable_bsdeBieleckiUnweight T α w₁.2) (measurable_bsdeBieleckiUnweight T α w₂.2)
    (fun s _ y ↦ abs_bsdeBieleckiUnweight_le T α w₁.1 s y)
    (fun s _ y ↦ abs_bsdeBieleckiUnweight_le T α w₂.1 s y)
    (norm_nonneg (w₁.1 - w₂.1)) (fun r y ↦ ?_) t x
  rw [bsdeBieleckiUnweight_apply, bsdeBieleckiUnweight_apply, ← mul_sub, abs_mul,
    abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel,
    Real.exp_zero, one_mul, ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (w₁.1 - w₂.1) (r, y)

omit [BorelSpace S] in
private lemma isBSDEMildSolution_of_fixedPt_bsdeBieleckiMap {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {T : ℝ≥0} {Φ : S → ℝ} {MΦ : ℝ} (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} {M₀ L α : ℝ} (hL : 0 ≤ L)
    (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    {w : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞} (hw_meas : w ∈ bsdeBieleckiSet (S := S))
    (hw_fix : Function.IsFixedPt (bsdeBieleckiMap P T Φ g α) w) :
    IsBSDEMildSolution P T Φ g (bsdeBieleckiUnweight T α w) := by
  refine IsBSDEMildSolution.mk (measurable_bsdeBieleckiUnweight T α hw_meas)
    ⟨Real.exp (|α| * (T : ℝ)) * ‖w‖, mul_nonneg (Real.exp_nonneg _) (norm_nonneg w),
      fun s _ z ↦ abs_bsdeBieleckiUnweight_le T α w s z⟩ fun s z ↦ ?_
  have h1 := bsdeBieleckiUnweight_bsdeBieleckiMap hP T hΦ_bdd hL hg_zero hg_lip α hw_meas s z
  rwa [hw_fix.eq] at h1

/-- Invariant-subset Banach contraction principle for `bsdeBieleckiMap`: any nonempty closed subset
`Sub ⊆ bsdeBieleckiSet` preserved by `bsdeBieleckiMap P T Φ g (L + 1)` contains a fixed point whose
unweighting solves `IsBSDEMildSolution P T Φ g`. -/
theorem exists_isBSDEMildSolution_of_mapsTo_bsdeBieleckiMap {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    {Sub : Set (lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞)} (hSub_sub : Sub ⊆ bsdeBieleckiSet (S := S))
    (hSub_closed : IsClosed Sub)
    (hMaps_Sub : MapsTo (bsdeBieleckiMap P T Φ g (L + 1)) Sub Sub)
    {w₀ : lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞} (hw₀ : w₀ ∈ Sub) :
    ∃ u : ℝ≥0 → S → ℝ, IsBSDEMildSolution P T Φ g u ∧
      ∃ w ∈ Sub, bsdeBieleckiUnweight T (L + 1) w = u := by
  let α : ℝ := L + 1
  have hLα : L < α := lt_add_one L
  have hContract_B :=
    contractingWith_bsdeBieleckiMap hP T hΦ_meas hΦ_bdd hg_meas hL hLα hg_zero hg_lip
  have hContract_Sub : ContractingWith ⟨L / α, div_nonneg hL (hL.trans_lt hLα).le⟩
      (hMaps_Sub.restrict (bsdeBieleckiMap P T Φ g α) Sub Sub) := by
    refine ⟨hContract_B.1, lipschitzWith_iff_dist_le_mul.mpr fun z₁ z₂ ↦ ?_⟩
    simpa [Subtype.dist_eq, MapsTo.val_restrict_apply] using
      hContract_B.2.dist_le_mul ⟨z₁.1, hSub_sub z₁.2⟩ ⟨z₂.1, hSub_sub z₂.2⟩
  obtain ⟨w, hw_mem, hw_fix, -, -⟩ :=
    ContractingWith.exists_fixedPoint' hSub_closed.isComplete hMaps_Sub hContract_Sub hw₀
      (edist_ne_top w₀ (bsdeBieleckiMap P T Φ g α w₀))
  exact ⟨bsdeBieleckiUnweight T α w,
    isBSDEMildSolution_of_fixedPt_bsdeBieleckiMap hP hΦ_bdd hL hg_zero hg_lip
      (hSub_sub hw_mem) hw_fix, w, hw_mem, rfl⟩

/-- Global existence and uniqueness of a bounded mild BSDE solution (`IsBSDEMildSolution P T Φ g`)
for bounded Borel `Φ` and bounded-at-`0` `y`-Lipschitz Borel driver `g`. -/
theorem existsUnique_isBSDEMildSolution {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|) :
    ∃! u : ℝ≥0 → S → ℝ, IsBSDEMildSolution P T Φ g u := by
  let α : ℝ := L + 1
  have hLα : L < α := lt_add_one L
  let E := lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞
  have hMaps := mapsTo_bsdeBieleckiMap hP T hΦ_meas hΦ_bdd hg_meas hL hg_zero hg_lip α
  have hContract :=
    contractingWith_bsdeBieleckiMap hP T hΦ_meas hΦ_bdd hg_meas hL hLα hg_zero hg_lip
  obtain ⟨wStar, hwStar_mem, hwStar_fix, -, -⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_bsdeBieleckiSet.isComplete hMaps hContract
      (measurable_const : (0 : E) ∈ bsdeBieleckiSet (S := S))
      (edist_ne_top (0 : E) (bsdeBieleckiMap P T Φ g α 0))
  refine ⟨bsdeBieleckiUnweight T α wStar,
    isBSDEMildSolution_of_fixedPt_bsdeBieleckiMap hP hΦ_bdd hL hg_zero hg_lip
      hwStar_mem hwStar_fix, fun u hu ↦ ?_⟩
  obtain ⟨Cu, _, hu_bdd⟩ := hu.exists_bound
  obtain ⟨wu, hwu_mem, hwu_val, hunw_wu⟩ := exists_mem_bsdeBieleckiSet_unweight_eq
    (T := T) (α := α) hu.measurable hu_bdd
    (fun t ht y ↦ by rw [hu.eq_of_ge hP ht y]; exact hΦ_bdd y)
  have hwu_fix : Function.IsFixedPt
      (hMaps.restrict (bsdeBieleckiMap P T Φ g α) _ _) ⟨wu, hwu_mem⟩ := by
    rw [Function.IsFixedPt, Subtype.ext_iff, MapsTo.val_restrict_apply]
    ext ⟨t, x⟩
    rw [bsdeBieleckiMap_apply hP T hΦ_bdd hL hg_zero hg_lip α hwu_mem t x, hwu_val, hunw_wu,
      ← hu.eq_bsdeMildOp t x]
  have hwStar_fix' : Function.IsFixedPt
      (hMaps.restrict (bsdeBieleckiMap P T Φ g α) _ _) ⟨wStar, hwStar_mem⟩ :=
    Subtype.ext hwStar_fix
  have heq_sub : (⟨wu, hwu_mem⟩ : bsdeBieleckiSet (S := S)) = ⟨wStar, hwStar_mem⟩ :=
    (hContract.eq_or_edist_eq_top_of_fixedPoints hwu_fix hwStar_fix').resolve_right
      (edist_ne_top _ _)
  rw [← hunw_wu, Subtype.mk.inj heq_sub]

/-- Under the standing hypotheses, `bsdeMildSolution P T Φ g` satisfies
`IsBSDEMildSolution P T Φ g`. -/
theorem isBSDEMildSolution_bsdeMildSolution {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|) :
    IsBSDEMildSolution P T Φ g (bsdeMildSolution P T Φ g) := by
  classical
  obtain ⟨u, hu, _⟩ := existsUnique_isBSDEMildSolution hP T hΦ_meas hΦ_bdd hg_meas hL hg_zero hg_lip
  have hex : ∃ v, IsBSDEMildSolution P T Φ g v := ⟨u, hu⟩
  have hEq : bsdeMildSolution P T Φ g = Classical.choose hex :=
    funext fun t ↦ funext fun x ↦ by rw [bsdeMildSolution_def, dite_eq_left hex]
  exact hEq ▸ Classical.choose_spec hex

/-- Any bounded mild BSDE solution under the standing hypotheses equals
`bsdeMildSolution P T Φ g`. -/
theorem eq_bsdeMildSolution_of_isBSDEMildSolution {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {T : ℝ≥0} {Φ : S → ℝ} {MΦ : ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    {u : ℝ≥0 → S → ℝ} (hu : IsBSDEMildSolution P T Φ g u) :
    u = bsdeMildSolution P T Φ g :=
  (existsUnique_isBSDEMildSolution hP T hΦ_meas hΦ_bdd hg_meas hL hg_zero hg_lip).unique hu
    (isBSDEMildSolution_bsdeMildSolution hP T hΦ_meas hΦ_bdd hg_meas hL hg_zero hg_lip)

/-- Joint measurability of `bsdeMildSolution P T Φ g` on `ℝ≥0 × S`. -/
theorem measurable_bsdeMildSolution {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|) :
    Measurable (Function.uncurry (bsdeMildSolution P T Φ g)) :=
  (isBSDEMildSolution_bsdeMildSolution hP T hΦ_meas hΦ_bdd hg_meas hL hg_zero hg_lip).measurable

/-- Mild fixed-point equation for `bsdeMildSolution P T Φ g`. -/
theorem bsdeMildSolution_eq_bsdeMildOp {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (T : ℝ≥0) {Φ : S → ℝ} {MΦ : ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_zero : ∀ t ≤ T, ∀ y : S, |g t y 0| ≤ M₀)
    (hg_lip : ∀ t ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g t y z₁ - g t y z₂| ≤ L * |z₁ - z₂|)
    (t : ℝ≥0) (x : S) :
    bsdeMildSolution P T Φ g t x = bsdeMildOp P T Φ g (bsdeMildSolution P T Φ g) t x :=
  (isBSDEMildSolution_bsdeMildSolution hP T hΦ_meas hΦ_bdd hg_meas hL hg_zero
    hg_lip).eq_bsdeMildOp t x

end BSDEBieleckiContraction

/-! ### Wiener witnesses for `IsBSDEMildSolution` on `ℝ` -/

section BSDEMildWitnessesReal

/-- Positive non-vacuity witness on `ℝ`: under `wienerPathLaw` with horizon `T = 1`, bounded
nonconstant terminal payoff `Φ x = (1 + x ^ 2)⁻¹`, and linear damping driver `g t x y = -y`,
there exists a bounded mild BSDE solution (`IsBSDEMildSolution`). -/
theorem exists_isBSDEMildSolution_real :
    ∃ u : ℝ≥0 → ℝ → ℝ,
      IsBSDEMildSolution wienerPathLaw 1 (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (fun _ _ y ↦ -y) u := by
  have hΦ_bdd : ∀ x : ℝ, |(1 + x ^ 2)⁻¹| ≤ 1 := fun x ↦ by
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  refine ⟨bsdeMildSolution wienerPathLaw 1 (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (fun _ _ y ↦ -y),
    isBSDEMildSolution_bsdeMildSolution isMarkovPathLawFamily_wienerPathLaw 1 (by fun_prop)
      hΦ_bdd (by fun_prop) (L := 1) zero_le_one (M₀ := 0) (fun _ _ _ ↦ by simp)
      (fun _ _ _ z₁ z₂ ↦ ?_)⟩
  have heq : -z₁ - -z₂ = -(z₁ - z₂) := by ring
  rw [heq, abs_neg, one_mul]

/-- Negative witness on `ℝ`: under `wienerPathLaw` with horizon `T = 1` and terminal payoff
`Φ ≡ 1`, the zero profile `u ≡ 0` is jointly measurable and bounded on `[0, 1] × ℝ` yet fails
`IsBSDEMildSolution`. -/
theorem exists_not_isBSDEMildSolution_real :
    ∃ u : ℝ≥0 → ℝ → ℝ,
      Measurable (Function.uncurry u) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ (1 : ℝ≥0), ∀ x : ℝ, |u t x| ≤ C) ∧
      ¬ IsBSDEMildSolution wienerPathLaw 1 (fun _ : ℝ ↦ 1) (fun _ _ _ ↦ 0) u :=
  ⟨fun _ _ ↦ 0, measurable_const, ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩, fun hu ↦
    zero_ne_one (hu.eq_of_ge isMarkovPathLawFamily_wienerPathLaw (t := 1) le_rfl 0)⟩

end BSDEMildWitnessesReal

end ProbabilityTheory
