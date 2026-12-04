module

public import PaperLib.InformationTheory.Renyi.LogConcave

import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic

/-!
# Failure of the Subcritical Rényi Entropy Power Inequality Without Concavity

Sharpness theorems (under standard Lean axioms) (Bobkov–Marsiglietti 2017, Li–Madiman–Melbourne
2020) proving that the
log-concavity hypothesis in the subcritical Rényi entropy power inequality ($\alpha \in (0, 1)$)
cannot be dropped:
1. On any finite-dimensional real inner product space `E` whose dimension $d = \mathrm{finrank}\,E$
   satisfies $\frac{2 \alpha}{1 - \alpha} < d$ (in particular on $\mathbb{R}$ for every
   $\alpha \in (0, 1 / 3)$), for every candidate constant $c > 0$, there exist $n \ge 2$ and
   identically distributed bounded compactly supported probability densities on `E` whose $n$-fold
   independent sum violates
   $c \sum_{i = 1}^n N_\alpha(X_i) \le N_\alpha\bigl(\sum_{i = 1}^n X_i\bigr)$.
2. Consequently, for **every** subcritical order $\alpha \in (0, 1)$ and **every** $c > 0$, there
   exist $d \ge 1$, $n \ge 2$, and mutually independent identically distributed random vectors
   $X_1, \dots, X_n$ on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with bounded compactly
   supported Lebesgue densities ($0 < N_\alpha(X_i) < \infty$) such that
   $N_\alpha\bigl(\sum_{i = 1}^n X_i\bigr) < c \sum_{i = 1}^n N_\alpha(X_i)$.

## Main declarations

- `InformationTheory.exists_piMeasureConv_lt_mul_sum_of_two_mul_lt_finrank`,
  `InformationTheory.exists_iIndepFun_lt_mul_sum_of_two_mul_lt_finrank`:
  subcritical Rényi EPI failure on any space `E` satisfying $\frac{2 \alpha}{1 - \alpha} <
  \mathrm{finrank}\,\mathbb{R}\,E$.
- `InformationTheory.exists_euclideanSpace_iIndepFun_lt_mul_sum_of_pos_of_lt_one`,
  `InformationTheory.not_exists_pos_renyiEPI_of_pos_of_lt_one`:
  failure of any dimension- and summand-count-independent subcritical Rényi EPI without concavity
  across the entire open interval $\alpha \in (0, 1)$.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

section SubcriticalCounterexample

/-- Pointwise subadditivity $(x + y)^a \le x^a + y^a$ on `ℝ≥0∞` for $0 < a \le 1$. -/
private lemma ennreal_add_rpow_le {x y : ℝ≥0∞} {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1) :
    (x + y) ^ a ≤ x ^ a + y ^ a := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  by_cases hxtop : x = ⊤
  · simp [hxtop, ENNReal.top_rpow_of_pos ha₀]
  by_cases hytop : y = ⊤
  · simp [hytop, ENNReal.top_rpow_of_pos ha₀]
  lift x to ℝ≥0 using hxtop
  lift y to ℝ≥0 using hytop
  have hx_pos : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (by simpa using hx0))
  have hy_pos : (0 : ℝ) < y := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (by simpa using hy0))
  have hsum_pos : (0 : ℝ) < (x : ℝ) + y := add_pos hx_pos hy_pos
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add hx_pos.le hy_pos.le,
    ENNReal.ofReal_rpow_of_pos hsum_pos, ENNReal.ofReal_rpow_of_pos hx_pos,
    ENNReal.ofReal_rpow_of_pos hy_pos,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hx_pos.le a) (Real.rpow_nonneg hy_pos.le a)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (x : ℝ) / ((x : ℝ) + y) ≤ ((x : ℝ) / ((x : ℝ) + y)) ^ a :=
    Real.self_le_rpow_of_le_one (div_nonneg hx_pos.le hsum_pos.le)
      ((div_le_one hsum_pos).mpr (by linarith)) ha₁
  have h2 : (y : ℝ) / ((x : ℝ) + y) ≤ ((y : ℝ) / ((x : ℝ) + y)) ^ a :=
    Real.self_le_rpow_of_le_one (div_nonneg hy_pos.le hsum_pos.le)
      ((div_le_one hsum_pos).mpr (by linarith)) ha₁
  have hsum1 : (x : ℝ) / ((x : ℝ) + y) + (y : ℝ) / ((x : ℝ) + y) = 1 := by
    rw [← add_div, div_self hsum_pos.ne']
  have hdiv_rpow : ((x : ℝ) / ((x : ℝ) + y)) ^ a + ((y : ℝ) / ((x : ℝ) + y)) ^ a =
      ((x : ℝ) ^ a + (y : ℝ) ^ a) / ((x : ℝ) + y) ^ a := by
    rw [Real.div_rpow hx_pos.le hsum_pos.le, Real.div_rpow hy_pos.le hsum_pos.le, add_div]
  have hge1 : 1 ≤ ((x : ℝ) ^ a + (y : ℝ) ^ a) / ((x : ℝ) + y) ^ a := by
    linarith [h1, h2, hsum1, hdiv_rpow]
  exact (one_le_div (Real.rpow_pos_of_pos hsum_pos a)).mp hge1

/-- Finite-sum subadditivity $\bigl(\sum_{i \in s} u_i\bigr)^a \le \sum_{i \in s} u_i^a$ on `ℝ≥0∞`
for $0 < a \le 1$. -/
private lemma ennreal_finset_sum_rpow_le {ι : Type*} (s : Finset ι) (u : ι → ℝ≥0∞) {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) :
    (∑ i ∈ s, u i) ^ a ≤ ∑ i ∈ s, (u i) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos ha₀]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (ennreal_add_rpow_le ha₀ ha₁).trans (add_le_add_right ih _)

/-- Finite-sum linearity of `lintegral` for measurable `ℝ≥0∞`-valued functions. -/
private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hfj : Measurable (f j) := hf j (Finset.mem_insert_self j s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    rw [lintegral_add_left hfj, ih hfs]

section IteratedConvHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Total Lebesgue integral of `iteratedConv volume f` equals the product of the factor
integrals. -/
private lemma lintegral_iteratedConv_eq_prod {m : ℕ} {f : Fin (m + 1) → E → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z : E, iteratedConv volume f z = ∏ i, ∫⁻ x : E, f i x := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hinit : Measurable (iteratedConv volume (Fin.init f)) :=
      Measurable.iteratedConv fun j ↦ hf j.castSucc
    have hflast : Measurable (f (Fin.last (m + 1))) := hf (Fin.last (m + 1))
    simp_rw [iteratedConv_succ_succ]
    have hprod_meas : Measurable fun p : E × E ↦
        iteratedConv volume (Fin.init f) p.2 * f (Fin.last (m + 1)) (p.1 - p.2) :=
      (hinit.comp measurable_snd).mul (hflast.comp (measurable_fst.sub measurable_snd))
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    have hinner : ∀ y : E,
        (∫⁻ z : E, iteratedConv volume (Fin.init f) y * f (Fin.last (m + 1)) (z - y)) =
          iteratedConv volume (Fin.init f) y * ∫⁻ x : E, f (Fin.last (m + 1)) x := fun y ↦ by
      have hsub_meas : Measurable fun z : E ↦ f (Fin.last (m + 1)) (z - y) :=
        hflast.comp (measurable_id.sub measurable_const)
      rw [lintegral_const_mul (iteratedConv volume (Fin.init f) y) hsub_meas]
      congr 1
      simpa [sub_add_cancel] using (lintegral_add_right_eq_self
        (fun z : E ↦ f (Fin.last (m + 1)) (z - y)) y).symm
    simp_rw [hinner]
    rw [lintegral_mul_const _ hinit, ih (f := Fin.init f) (fun j ↦ hf j.castSucc),
      Fin.prod_univ_castSucc (f := fun i : Fin (m + 2) ↦ ∫⁻ x : E, f i x)]
    rfl

/-- Support propagation for `iteratedConv`: if each factor `f i` vanishes outside
`Metric.closedBall 0 (r i)`, then `iteratedConv volume f` vanishes outside
`Metric.closedBall 0 (∑ i, r i)`. -/
private lemma iteratedConv_eq_zero_of_norm_gt {m : ℕ} {f : Fin (m + 1) → E → ℝ≥0∞}
    {r : Fin (m + 1) → ℝ} (hr : ∀ i x, r i < ‖x‖ → f i x = 0) {z : E} (hz : ∑ i, r i < ‖z‖) :
    iteratedConv volume f z = 0 := by
  induction m generalizing z with
  | zero =>
    rw [iteratedConv_one]
    refine hr 0 z ?_
    simpa [Fin.sum_univ_one] using hz
  | succ m ih =>
    rw [iteratedConv_succ_succ]
    have hzero : ∀ y : E,
        iteratedConv volume (Fin.init f) y * f (Fin.last (m + 1)) (z - y) = 0 := fun y ↦ by
      by_cases hy : ∑ j : Fin (m + 1), r j.castSucc < ‖y‖
      · rw [ih (f := Fin.init f) (r := Fin.init r) (fun j x hx ↦ hr j.castSucc x hx) hy, zero_mul]
      · have hy_le : ‖y‖ ≤ ∑ j : Fin (m + 1), r j.castSucc := le_of_not_gt hy
        have hzy : r (Fin.last (m + 1)) < ‖z - y‖ := by
          by_contra! hle
          have hnorm : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by
            simpa [add_sub_cancel] using norm_add_le y (z - y)
          have hsum_eq : ∑ i : Fin (m + 2), r i =
              (∑ j : Fin (m + 1), r j.castSucc) + r (Fin.last (m + 1)) := Fin.sum_univ_castSucc r
          linarith
        rw [hr (Fin.last (m + 1)) (z - y) hzy, mul_zero]
    simp [hzero]

/-- Multilinear expansion of `iteratedConv` on identical binary sums `f₀ + f₁`. -/
private lemma iteratedConv_const_add {m : ℕ} {f₀ f₁ : E → ℝ≥0∞}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (z : E) :
    iteratedConv volume (fun _ : Fin (m + 1) ↦ f₀ + f₁) z =
      ∑ b : Fin (m + 1) → Bool, iteratedConv volume (fun i ↦ if b i then f₁ else f₀) z := by
  induction m generalizing z with
  | zero =>
    simp only [iteratedConv_one, Pi.add_apply]
    have heq := (Equiv.funUnique (Fin 1) Bool).symm.sum_comp
      (fun x : Fin 1 → Bool ↦ (if x 0 then f₁ else f₀) z)
    rw [← heq]
    simp [add_comm]
  | succ m ih =>
    have hg_meas : ∀ b : Fin (m + 1) → Bool,
        Measurable (iteratedConv volume fun j : Fin (m + 1) ↦ if b j then f₁ else f₀) :=
      fun b ↦ Measurable.iteratedConv fun j ↦ by by_cases h : b j <;> simp [h, hf₀, hf₁]
    have hb₀_meas : ∀ b₀ : Bool, Measurable fun y : E ↦ (if b₀ then f₁ else f₀) (z - y) :=
      fun b₀ ↦ (by cases b₀ <;> simp [hf₀, hf₁] : Measurable _).comp
        (measurable_const.sub measurable_id)
    rw [iteratedConv_succ_succ]
    have hmul : ∀ y : E,
        iteratedConv volume (Fin.init fun _ : Fin (m + 2) ↦ f₀ + f₁) y *
            (f₀ (z - y) + f₁ (z - y)) =
          ∑ b₀ : Bool, ∑ b' : Fin (m + 1) → Bool,
            iteratedConv volume (fun j : Fin (m + 1) ↦ if b' j then f₁ else f₀) y *
              (if b₀ then f₁ else f₀) (z - y) := fun y ↦ by
      change iteratedConv volume (fun _ : Fin (m + 1) ↦ f₀ + f₁) y * (f₀ (z - y) + f₁ (z - y)) = _
      rw [ih y, Fintype.sum_bool, mul_add, add_comm, Finset.sum_mul, Finset.sum_mul]
      rfl
    simp_rw [Pi.add_apply, hmul]
    rw [lintegral_finset_sum_meas volume Finset.univ
      (f := fun b₀ y ↦ ∑ b' : Fin (m + 1) → Bool,
        iteratedConv volume (fun j : Fin (m + 1) ↦ if b' j then f₁ else f₀) y *
          (if b₀ then f₁ else f₀) (z - y))
      (fun b₀ _ ↦ Finset.measurable_sum _ fun b' _ ↦ (hg_meas b').mul (hb₀_meas b₀))]
    have hinner_sum : ∀ b₀ : Bool,
        (∫⁻ y : E, ∑ b' : Fin (m + 1) → Bool,
            iteratedConv volume (fun j : Fin (m + 1) ↦ if b' j then f₁ else f₀) y *
              (if b₀ then f₁ else f₀) (z - y)) =
          ∑ b' : Fin (m + 1) → Bool,
            ∫⁻ y : E, iteratedConv volume (fun j : Fin (m + 1) ↦ if b' j then f₁ else f₀) y *
              (if b₀ then f₁ else f₀) (z - y) := fun b₀ ↦
      lintegral_finset_sum_meas volume Finset.univ
        (f := fun b' y ↦ iteratedConv volume (fun j : Fin (m + 1) ↦ if b' j then f₁ else f₀) y *
          (if b₀ then f₁ else f₀) (z - y))
        (fun b' _ ↦ (hg_meas b').mul (hb₀_meas b₀))
    simp_rw [hinner_sum]
    let e :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ Bool) (Fin.last (m + 1))).toEquiv
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [iteratedConv_succ_succ]
    congr 1; ext y
    have hinit_e : (Fin.init fun i : Fin (m + 2) ↦ if e.symm (b₀, b') i then f₁ else f₀) =
        fun j : Fin (m + 1) ↦ if b' j then f₁ else f₀ := by
      ext j x; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init]
    have hlast_e : (if e.symm (b₀, b') (Fin.last (m + 1)) then f₁ else f₀) =
        if b₀ then f₁ else f₀ := by
      ext x; simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [hinit_e, hlast_e]

end IteratedConvHelpers

/-- Summability of the factorial-polynomial series
$\sum_{k = 0}^\infty (k!)^{-a} (k + 1)^{d (1 - a)}$ for $0 < a < 1$ and $d \in \mathbb{N}$. -/
private lemma summable_inv_factorial_rpow_mul_succ_rpow {a : ℝ} (ha₀ : 0 < a) (d : ℕ) :
    Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) ^ a * ((k : ℝ) + 1) ^ ((d : ℝ) * (1 - a)) := by
  set u : ℕ → ℝ := fun k ↦ ((k.factorial : ℝ)⁻¹) ^ a * ((k : ℝ) + 1) ^ ((d : ℝ) * (1 - a))
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ by
    dsimp only [u]
    positivity
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    (Eventually.of_forall fun k ↦ (hu_pos k).ne') ?_
  have hratio : (fun k : ℕ ↦ ‖u (k + 1)‖ / ‖u k‖) =
      fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ a *
        ((1 + ((k : ℝ) + 1)⁻¹) ^ ((d : ℝ) * (1 - a))) := by
    ext k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
    rw [Real.norm_of_nonneg (hu_pos (k + 1)).le, Real.norm_of_nonneg (hu_pos k).le]
    dsimp only [u]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_inv, Real.mul_rpow (inv_nonneg.mpr hk1.le) (inv_nonneg.mpr hfac.le)]
    have hsucc_eq : (k : ℝ) + 1 + 1 = ((k : ℝ) + 1) * (1 + ((k : ℝ) + 1)⁻¹) := by
      field_simp [hk1.ne']
    rw [hsucc_eq, Real.mul_rpow hk1.le (by positivity)]
    have hden1 : (((k.factorial : ℝ)⁻¹) ^ a) ≠ 0 := (Real.rpow_pos_of_pos (inv_pos.mpr hfac) a).ne'
    have hden2 : (((k : ℝ) + 1) ^ ((d : ℝ) * (1 - a))) ≠ 0 := (Real.rpow_pos_of_pos hk1 _).ne'
    field_simp [hden1, hden2]
  rw [hratio]
  have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ a) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow ha₀.ne'] using
      (Real.continuousAt_rpow_const 0 a (Or.inr ha₀.le)).tendsto.comp hinv_zero
  have h2 : Tendsto (fun k : ℕ ↦ (1 + ((k : ℝ) + 1)⁻¹) ^ ((d : ℝ) * (1 - a))) atTop (𝓝 1) := by
    have hbase : Tendsto (fun k : ℕ ↦ 1 + ((k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv_zero
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp hbase
  simpa using h1.mul h2

/-- **Failure of the subcritical Rényi EPI without concavity when $\frac{2\alpha}{1 - \alpha} < d$**
(Bobkov–Marsiglietti 2017, Li–Madiman–Melbourne 2020): on any finite-dimensional real inner product
space `E` satisfying $\frac{2\alpha}{1 - \alpha} < \mathrm{finrank}\,\mathbb{R}\,E$ for
$\alpha \in (0, 1)$, and for every candidate constant $c > 0$, there exist $n \ge 2$ and a
bounded compactly supported probability density $f : E \to \mathbb{R}$ with induced probability
measure $\mu = \mathrm{vol}.\mathrm{withDensity}\,(\mathrm{ofReal} \circ f)$ satisfying
$0 < N_\alpha(\mu) < \infty$ and
$$N_\alpha\bigl(\mathrm{piMeasureConv}\,(\mathrm{fun}\,\_ : \mathrm{Fin}\,n \mapsto \mu)\bigr) <
  c \sum_{i : \mathrm{Fin}\,n} N_\alpha(\mu).$$ -/
theorem exists_piMeasureConv_lt_mul_sum_of_two_mul_lt_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {α : ℝ≥0∞} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hdim : 2 * α.toReal / (1 - α.toReal) < (Module.finrank ℝ E : ℝ))
    {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (f : E → ℝ), 2 ≤ n ∧
      IsProbabilityDensity f ∧
      0 < varianceRenyiEntropyPower α f ∧
      varianceRenyiEntropyPower α f ≠ ⊤ ∧
      diffRenyiEntropyPowerMeasure α
          (piMeasureConv fun _ : Fin n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f x)) <
        ENNReal.ofReal c *
          ∑ _i : Fin n,
            diffRenyiEntropyPowerMeasure α (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  set a : ℝ := α.toReal
  have htop : α ≠ ⊤ := hα₁.ne_top
  have ha₀ : 0 < a := ENNReal.toReal_pos hα₀.ne' htop
  have ha₁ : a < 1 := by simpa [a] using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hα₁
  have h1a : 0 < 1 - a := sub_pos.mpr ha₁
  set d : ℕ := Module.finrank ℝ E
  have hd_pos_real : 0 < (d : ℝ) := lt_trans (div_pos (mul_pos two_pos ha₀) h1a) hdim
  have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mp hd_pos_real.ne'
  set B : ℝ → Set E := fun r ↦ Metric.closedBall (0 : E) r
  set V : ℝ≥0∞ := volume (B 1)
  have hV_pos : 0 < V := (Metric.isOpen_ball.measure_pos volume
    ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le (measure_mono Metric.ball_subset_closedBall)
  have hV_top : V ≠ ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  set V₀ : ℝ := V.toReal
  have hV₀_pos : 0 < V₀ := ENNReal.toReal_pos hV_pos.ne' hV_top
  have hV_eq : V = ENNReal.ofReal V₀ := (ENNReal.ofReal_toReal hV_top).symm
  have hvol_B : ∀ {r : ℝ}, 0 ≤ r → volume (B r) = ENNReal.ofReal (r ^ d) * V :=
    fun hr ↦ Measure.addHaar_closedBall' volume (0 : E) hr
  set S : ℝ := ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) ^ a * ((k : ℝ) + 1) ^ ((d : ℝ) * (1 - a))
  have hS_sum : Summable fun k : ℕ ↦
      ((k.factorial : ℝ)⁻¹) ^ a * ((k : ℝ) + 1) ^ ((d : ℝ) * (1 - a)) :=
    summable_inv_factorial_rpow_mul_succ_rpow ha₀ d
  have hS_pos : 0 < S :=
    Summable.tsum_pos hS_sum (fun k ↦ by positivity) 0 (by simp)
  set γ : ℝ := 1 - 2 * a / ((d : ℝ) * (1 - a))
  have hγ_pos : 0 < γ := by
    have hlt : 2 * a / ((d : ℝ) * (1 - a)) < 1 := by
      rw [div_lt_one (mul_pos hd_pos_real h1a)]
      have := (div_lt_iff₀ h1a).mp hdim
      linarith
    linarith
  set M_target : ℝ := S ^ (2 / ((d : ℝ) * (1 - a))) / c
  have htend_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := (htend_atTop.eventually_gt_atTop M_target).exists_forall_of_atTop
  set m_idx : ℕ := max N₀ 2 - 1
  set n : ℕ := m_idx + 1
  have hn_eq_max : n = max N₀ 2 := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn_gt : M_target < (n : ℝ) ^ γ := hn_eq_max ▸ hN₀ (max N₀ 2) (le_max_left N₀ 2)
  -- Construct the two-scale radially supported mixture density f on E
  set p : ℝ := (n : ℝ)⁻¹
  have hp_pos : 0 < p := inv_pos.mpr hn_pos
  have hp_lt1 : p < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  set c₀ : ℝ := (1 - p) * (n : ℝ) ^ d * V₀⁻¹
  set c₁ : ℝ := p * V₀⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₁_pos : 0 < c₁ := by positivity
  set f : E → ℝ := fun x ↦ (B p).indicator (fun _ ↦ c₀) x + (B 1).indicator (fun _ ↦ c₁) x
  have hf_meas : Measurable f :=
    (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).add
      (measurable_const.indicator Metric.isClosed_closedBall.measurableSet)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ add_nonneg
    (Set.indicator_nonneg (fun _ _ ↦ hc₀_pos.le) x)
    (Set.indicator_nonneg (fun _ _ ↦ hc₁_pos.le) x)
  set f₀_enn : E → ℝ≥0∞ := (B p).indicator fun _ ↦ ENNReal.ofReal c₀
  set f₁_enn : E → ℝ≥0∞ := (B 1).indicator fun _ ↦ ENNReal.ofReal c₁
  have hf₀_meas : Measurable f₀_enn :=
    measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hf₁_meas : Measurable f₁_enn :=
    measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hf_enn_eq : (fun x : E ↦ ENNReal.ofReal (f x)) = f₀_enn + f₁_enn := by
    ext x
    dsimp only [f, f₀_enn, f₁_enn, Pi.add_apply]
    rw [ENNReal.ofReal_add (Set.indicator_nonneg (fun _ _ ↦ hc₀_pos.le) x)
      (Set.indicator_nonneg (fun _ _ ↦ hc₁_pos.le) x)]
    congr 1
    · by_cases hx : x ∈ B p <;> simp [hx]
    · by_cases hx : x ∈ B 1 <;> simp [hx]
  have hint_f₀ : ∫⁻ x : E, f₀_enn x = ENNReal.ofReal (1 - p) := by
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol_B hp_pos.le, hV_eq,
      ← ENNReal.ofReal_mul (pow_nonneg hp_pos.le d), ← ENNReal.ofReal_mul hc₀_pos.le]
    congr 1
    dsimp only [c₀, p]
    rw [inv_pow]
    field_simp [hn_pos.ne', hV₀_pos.ne']
  have hint_f₁ : ∫⁻ x : E, f₁_enn x = ENNReal.ofReal p := by
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol_B zero_le_one, one_pow,
      ENNReal.ofReal_one, one_mul, hV_eq, ← ENNReal.ofReal_mul hc₁_pos.le]
    congr 1
    dsimp only [c₁]
    field_simp [hV₀_pos.ne']
  have hint_f_enn : ∫⁻ x : E, ENNReal.ofReal (f x) = 1 := by
    rw [show (∫⁻ x : E, ENNReal.ofReal (f x)) = ∫⁻ x : E, (f₀_enn x + f₁_enn x) from
      lintegral_congr fun x ↦ congrFun hf_enn_eq x]
    rw [lintegral_add_left hf₀_meas, hint_f₀, hint_f₁,
      ← ENNReal.ofReal_add h1p_pos.le hp_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hf_int : Integrable f volume :=
    ⟨hf_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nn), hint_f_enn]
      exact ENNReal.one_lt_top⟩
  have hf_prob : IsProbabilityDensity f := by
    refine (isProbabilityDensity_def f).mpr ⟨hf_nn, hf_int, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
      hf_meas.aestronglyMeasurable, hint_f_enn, ENNReal.toReal_one]
  set μ : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hint_f_enn]⟩
  -- Lower and upper bounds on varianceRenyiEntropyPower α f
  have hIa_ge : ENNReal.ofReal (V₀ ^ (1 - a) * (n : ℝ) ^ (-a)) ≤
      ∫⁻ x : E, ENNReal.ofReal (f x) ^ a := by
    calc ENNReal.ofReal (V₀ ^ (1 - a) * (n : ℝ) ^ (-a))
        = ENNReal.ofReal (c₁ ^ a) * V := by
          rw [hV_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc₁_pos.le a)]
          congr 1
          dsimp only [c₁, p]
          rw [Real.mul_rpow (inv_nonneg.mpr hn_pos.le) (inv_nonneg.mpr hV₀_pos.le),
            Real.inv_rpow hn_pos.le, Real.inv_rpow hV₀_pos.le, ← Real.rpow_neg hn_pos.le,
            ← Real.rpow_neg hV₀_pos.le, mul_assoc, ← Real.rpow_add_one hV₀_pos.ne']
          ring_nf
      _ = ∫⁻ x in B 1, ENNReal.ofReal c₁ ^ a := by
          rw [setLIntegral_const, ENNReal.ofReal_rpow_of_pos hc₁_pos]
      _ ≤ ∫⁻ x in B 1, ENNReal.ofReal (f x) ^ a := by
          refine setLIntegral_mono (hf_meas.ennreal_ofReal.pow_const a) fun x hx ↦ ?_
          refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) ha₀.le
          dsimp only [f]
          rw [Set.indicator_of_mem hx]
          linarith [Set.indicator_nonneg (s := B p) (fun _ _ ↦ hc₀_pos.le) x]
      _ ≤ ∫⁻ x : E, ENNReal.ofReal (f x) ^ a := setLIntegral_le_lintegral _ _
  have hIa_top : (∫⁻ x : E, ENNReal.ofReal (f x) ^ a) ≠ ⊤ := by
    have hle : (∫⁻ x : E, ENNReal.ofReal (f x) ^ a) ≤
        ∫⁻ x in B 1, ENNReal.ofReal (c₀ + c₁) ^ a := by
      have hsupp : ∀ x ∉ B 1, ENNReal.ofReal (f x) ^ a = 0 := fun x hx ↦ by
        have hxp : x ∉ B p := fun h ↦ hx (Metric.closedBall_subset_closedBall hp_lt1.le h)
        simp [f, hx, hxp, ENNReal.zero_rpow_of_pos ha₀]
      rw [← setLIntegral_eq_of_support_subset (s := B 1) fun x hx ↦ by
        by_contra hnot; exact Function.mem_support.mp hx (hsupp x hnot)]
      refine setLIntegral_mono measurable_const fun x _ ↦ ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal ?_) ha₀.le
      dsimp only [f]
      exact add_le_add (Set.indicator_le_self' (fun _ _ ↦ hc₀_pos.le) x)
        (Set.indicator_le_self' (fun _ _ ↦ hc₁_pos.le) x)
    refine ne_of_lt (lt_of_le_of_lt hle ?_)
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha₀.le ENNReal.ofReal_ne_top)
      hV_top.lt_top
  set exp_N : ℝ := 2 / ((d : ℝ) * (1 - a))
  have hexp_N_pos : 0 < exp_N := div_pos two_pos (mul_pos hd_pos_real h1a)
  have hNf_eq : varianceRenyiEntropyPower α f =
      (∫⁻ x : E, ENNReal.ofReal (f x) ^ a) ^ exp_N :=
    varianceRenyiEntropyPower_of_ne hd_ne hα₀.ne' hα₁.ne htop f
  have hNμ_eq : diffRenyiEntropyPowerMeasure α μ = varianceRenyiEntropyPower α f :=
    diffRenyiEntropyPowerMeasure_withDensity_ofReal α hf_meas.aemeasurable
  have hNf_pos : 0 < varianceRenyiEntropyPower α f := by
    rw [hNf_eq]
    have hIa_pos : 0 < ∫⁻ x : E, ENNReal.ofReal (f x) ^ a :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hIa_ge
    exact ENNReal.rpow_pos hIa_pos hIa_top
  have hNf_top : varianceRenyiEntropyPower α f ≠ ⊤ := by
    rw [hNf_eq]
    exact ENNReal.rpow_ne_top_of_nonneg hexp_N_pos.le hIa_top
  have hsum_ge : ENNReal.ofReal (V₀ ^ (2 / (d : ℝ)) * (n : ℝ) ^ γ) ≤
      ∑ _i : Fin n, diffRenyiEntropyPowerMeasure α μ := by
    have hNf_ge : ENNReal.ofReal (V₀ ^ (2 / (d : ℝ)) * (n : ℝ) ^ (-(2 * a / ((d : ℝ) * (1 - a))))) ≤
        varianceRenyiEntropyPower α f := by
      rw [hNf_eq]
      refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow hIa_ge hexp_N_pos.le)
      rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1
      rw [Real.mul_rpow (Real.rpow_nonneg hV₀_pos.le _) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hV₀_pos.le, ← Real.rpow_mul hn_pos.le]
      congr 2 <;> · dsimp only [exp_N]; field_simp [hd_pos_real.ne', h1a.ne']
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNμ_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hNf_ge zero_le)
    rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from (ENNReal.ofReal_natCast n).symm,
      ← ENNReal.ofReal_mul hn_pos.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hγ_add : 1 + -(2 * a / ((d : ℝ) * (1 - a))) = γ := by dsimp only [γ]; ring
    rw [mul_left_comm (n : ℝ), ← Real.rpow_one_add' hn_pos.le (by linarith [hγ_pos]), hγ_add]
  -- Upper bound on N_α of the n-fold convolution
  have hconv_law : piMeasureConv (fun _ : Fin n ↦ μ) =
      volume.withDensity (iteratedConv volume fun _ : Fin n ↦ f₀_enn + f₁_enn) := by
    have : IsProbabilityMeasure (volume.withDensity (f₀_enn + f₁_enn)) := hf_enn_eq ▸ hμ_prob
    simpa only [μ, hf_enn_eq] using piMeasureConv_withDensity_eq_iteratedConv (k := n) (by omega)
      (f := fun _ : Fin n ↦ f₀_enn + f₁_enn) (fun _ ↦ hf₀_meas.add hf₁_meas)
  set G : E → ℝ≥0∞ := iteratedConv volume fun _ : Fin n ↦ f₀_enn + f₁_enn
  have hG_meas : Measurable G := Measurable.iteratedConv fun _ ↦ hf₀_meas.add hf₁_meas
  have hac_conv : piMeasureConv (fun _ : Fin n ↦ μ) ≪ volume :=
    hconv_law ▸ withDensity_absolutelyContinuous _ _
  have hrn_conv : (piMeasureConv fun _ : Fin n ↦ μ).rnDeriv volume =ᵐ[volume] G :=
    hconv_law ▸ Measure.rnDeriv_withDensity volume hG_meas
  -- Group the 2^n binary tuples b : Fin n → Bool by card {i | b i = true}
  set cnt : (Fin n → Bool) → ℕ := fun b ↦ (Finset.univ.filter fun i ↦ b i = true).card
  set g_b : (Fin n → Bool) → E → ℝ≥0∞ :=
    fun b ↦ iteratedConv volume fun i : Fin n ↦ if b i then f₁_enn else f₀_enn
  have hgb_meas : ∀ b, Measurable (g_b b) := fun b ↦
    Measurable.iteratedConv fun i ↦ by by_cases h : b i <;> simp [h, hf₀_meas, hf₁_meas]
  set h_k : ℕ → E → ℝ≥0∞ :=
    fun k z ↦ ∑ b ∈ Finset.univ.filter (fun b ↦ cnt b = k), g_b b z
  have hhk_meas : ∀ k, Measurable (h_k k) := fun k ↦
    Finset.measurable_sum _ fun b _ ↦ hgb_meas b
  have hG_eq_sum : ∀ z : E, G z = ∑ k ∈ Finset.range (n + 1), h_k k z := fun z ↦ by
    dsimp only [G, h_k, g_b]
    rw [iteratedConv_const_add hf₀_meas hf₁_meas z]
    exact (Finset.sum_fiberwise_of_maps_to (g := cnt) (fun b _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))) _).symm
  -- Support of h_k is inside B (k + 1)
  have hhk_supp : ∀ k ≤ n, ∀ z ∉ B ((k : ℝ) + 1), h_k k z = 0 := fun k hk z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_filter] at hb
    refine iteratedConv_eq_zero_of_norm_gt
      (r := fun i : Fin n ↦ if b i then (1 : ℝ) else p) (fun i x hx ↦ ?_) ?_
    · by_cases hbi : b i
      · simp only [hbi, ↓reduceIte, f₁_enn] at hx ⊢
        rw [Set.indicator_of_notMem]
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte, f₀_enn] at hx ⊢
        rw [Set.indicator_of_notMem]
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
    · have hsum_r : (∑ i : Fin n, if b i then (1 : ℝ) else p) ≤ (k : ℝ) + 1 := by
        have hcnt_eq : (Finset.univ.filter fun x : Fin n ↦ b x = true).card = k := hb.2
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcnt_eq, nsmul_eq_mul,
          nsmul_eq_mul, mul_one]
        have hcompl : (Finset.univ.filter fun x : Fin n ↦ ¬b x = true).card ≤ n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hprod_le : ((Finset.univ.filter fun x : Fin n ↦ ¬b x = true).card : ℝ) * p ≤ 1 := by
          dsimp only [p]
          rw [← div_eq_mul_inv, div_le_one hn_pos]
          exact_mod_cast hcompl
        linarith
      exact lt_of_le_of_lt hsum_r hz
  -- Total mass of h_k is bounded by (k!)⁻¹
  have hhk_int : ∀ k ≤ n, ∫⁻ z : E, h_k k z ≤ ENNReal.ofReal ((k.factorial : ℝ)⁻¹) :=
    fun k hk ↦ by
      dsimp only [h_k]
      rw [lintegral_finset_sum_meas volume _ fun b _ ↦ hgb_meas b]
      have hterm : ∀ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ cnt b = k),
          ∫⁻ z : E, g_b b z ≤ ENNReal.ofReal (p ^ k) := fun b hb ↦ by
        rw [Finset.mem_filter] at hb
        dsimp only [g_b]
        rw [lintegral_iteratedConv_eq_prod fun i ↦ by
          by_cases h : b i <;> simp [h, hf₀_meas, hf₁_meas]]
        have hprod_eq : (∏ i : Fin n, ∫⁻ x : E, (if b i then f₁_enn else f₀_enn) x) =
            (∏ i ∈ Finset.univ.filter (fun i ↦ b i = true), ENNReal.ofReal p) *
              ∏ i ∈ Finset.univ.filter (fun i ↦ ¬b i = true), ENNReal.ofReal (1 - p) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ b i = true)]
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_filter] at hi; simp [hi.2, hint_f₁]
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_filter] at hi; simp [hi.2, hint_f₀]
        have hcnt_eq : (Finset.univ.filter fun i : Fin n ↦ b i = true).card = k := hb.2
        rw [hprod_eq, Finset.prod_const, hcnt_eq, Finset.prod_const, ← ENNReal.ofReal_pow hp_pos.le]
        have h1p_le1 : ENNReal.ofReal (1 - p) ^
            (Finset.univ.filter fun i : Fin n ↦ ¬b i = true).card ≤ 1 :=
          pow_le_one₀ zero_le (ENNReal.ofReal_le_one.mpr (by linarith))
        exact (mul_le_mul_of_nonneg_left h1p_le1 zero_le).trans_eq (mul_one _)
      calc ∑ b ∈ Finset.univ.filter (fun b ↦ cnt b = k), ∫⁻ z : E, g_b b z
          ≤ ∑ _b ∈ Finset.univ.filter (fun b ↦ cnt b = k), ENNReal.ofReal (p ^ k) :=
            Finset.sum_le_sum hterm
        _ = (Finset.univ.filter (fun b : Fin n → Bool ↦ cnt b = k)).card • ENNReal.ofReal (p ^ k) :=
            Finset.sum_const _
        _ ≤ ENNReal.ofReal ((k.factorial : ℝ)⁻¹) := by
            have hcard_eq : (Finset.univ.filter (fun b : Fin n → Bool ↦ cnt b = k)).card =
                n.choose k := by
              let e : (Fin n → Bool) ≃ Finset (Fin n) :=
                { toFun := fun b ↦ Finset.univ.filter fun i ↦ b i = true
                  invFun := fun s i ↦ decide (i ∈ s)
                  left_inv := fun b ↦ by ext i; simp
                  right_inv := fun s ↦ by ext i; simp }
              rw [← Finset.card_map e.toEmbedding]
              have hmap : (Finset.univ.filter (fun b : Fin n → Bool ↦ cnt b = k)).map
                  e.toEmbedding = Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
                ext s
                simp [e, cnt, Finset.mem_powersetCard]
              rw [hmap, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            rw [hcard_eq, nsmul_eq_mul,
              show (n.choose k : ℝ≥0∞) = ENNReal.ofReal (n.choose k : ℝ) from
                (ENNReal.ofReal_natCast _).symm,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [p]
            rw [inv_pow]
            have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
            have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
            have hchoose_fac : n.choose k * k.factorial = n.descFactorial k :=
              (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm
            have hdesc_le : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
            have hreal : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
              exact_mod_cast hchoose_fac.trans_le hdesc_le
            rw [← div_eq_mul_inv, div_le_iff₀ hnk_pos]
            calc (n.choose k : ℝ)
                = ((n.choose k : ℝ) * (k.factorial : ℝ)) * (k.factorial : ℝ)⁻¹ := by
                  field_simp [hfac_pos.ne']
              _ ≤ (n : ℝ) ^ k * (k.factorial : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right hreal (inv_nonneg.mpr hfac_pos.le)
              _ = (k.factorial : ℝ)⁻¹ * (n : ℝ) ^ k := mul_comm _ _
  -- Bound ∫⁻ h_k^a by Hölder on B (k + 1)
  have hhk_rpow : ∀ k ≤ n, ∫⁻ z : E, (h_k k z) ^ a ≤
      ENNReal.ofReal (((k.factorial : ℝ)⁻¹) ^ a * ((k : ℝ) + 1) ^ ((d : ℝ) * (1 - a)) *
        V₀ ^ (1 - a)) := fun k hk ↦ by
    have hsupp_rpow : ∀ z ∉ B ((k : ℝ) + 1), (h_k k z) ^ a = 0 := fun z hz ↦ by
      rw [hhk_supp k hk z hz, ENNReal.zero_rpow_of_pos ha₀]
    rw [← setLIntegral_eq_of_support_subset (s := B ((k : ℝ) + 1)) fun z hz ↦ by
      by_contra hnot; exact Function.mem_support.mp hz (hsupp_rpow z hnot)]
    have hpq : Real.HolderConjugate (1 / a) (1 / (1 - a)) := by
      refine Real.holderConjugate_iff.mpr ⟨one_lt_div ha₀ |>.mpr ha₁, ?_⟩
      field_simp [ha₀.ne', h1a.ne']
      ring
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (B ((k : ℝ) + 1))) hpq
      ((hhk_meas k).pow_const a).aemeasurable aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
    have hpow_cancel : ∀ z : E, ((h_k k z) ^ a) ^ (1 / a) = h_k k z := fun z ↦ by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel ha₀.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply, mul_one, one_mul, one_div_one_div, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ] at hholder
    simp_rw [hpow_cancel] at hholder
    have hvol_Bk : volume (B ((k : ℝ) + 1)) = ENNReal.ofReal (((k : ℝ) + 1) ^ d * V₀) := by
      rw [hvol_B (by positivity), hV_eq, ← ENNReal.ofReal_mul (by positivity)]
    have hrest_le : ∫⁻ z in B ((k : ℝ) + 1), h_k k z ≤ ENNReal.ofReal ((k.factorial : ℝ)⁻¹) :=
      (setLIntegral_le_lintegral _ _).trans (hhk_int k hk)
    calc ∫⁻ z in B ((k : ℝ) + 1), (h_k k z) ^ a
        ≤ (∫⁻ z in B ((k : ℝ) + 1), h_k k z) ^ a *
            (volume (B ((k : ℝ) + 1))) ^ (1 - a) := hholder
      _ ≤ ENNReal.ofReal ((k.factorial : ℝ)⁻¹) ^ a *
            ENNReal.ofReal (((k : ℝ) + 1) ^ d * V₀) ^ (1 - a) := by
          rw [hvol_Bk]
          exact mul_le_mul (ENNReal.rpow_le_rpow hrest_le ha₀.le)
            (ENNReal.rpow_le_rpow le_rfl h1a.le) zero_le zero_le
      _ = ENNReal.ofReal (((k.factorial : ℝ)⁻¹) ^ a * ((k : ℝ) + 1) ^ ((d : ℝ) * (1 - a)) *
            V₀ ^ (1 - a)) := by
          have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
          have hfac_inv_pos : 0 < (k.factorial : ℝ)⁻¹ :=
            inv_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)
          rw [ENNReal.ofReal_rpow_of_pos hfac_inv_pos,
            ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hk1_pos d) hV₀_pos),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hfac_inv_pos.le a),
            Real.mul_rpow (pow_nonneg hk1_pos.le d) hV₀_pos.le,
            ← Real.rpow_natCast ((k : ℝ) + 1) d, ← Real.rpow_mul hk1_pos.le, mul_assoc]
  -- Assemble ∫⁻ G^a ≤ S * V₀^(1 - a)
  have hG_rpow_le : ∫⁻ z : E, G z ^ a ≤ ENNReal.ofReal (S * V₀ ^ (1 - a)) := by
    calc ∫⁻ z : E, G z ^ a
        = ∫⁻ z : E, (∑ k ∈ Finset.range (n + 1), h_k k z) ^ a := by
          refine lintegral_congr fun z ↦ by rw [hG_eq_sum z]
      _ ≤ ∫⁻ z : E, ∑ k ∈ Finset.range (n + 1), (h_k k z) ^ a :=
          lintegral_mono fun z ↦ ennreal_finset_sum_rpow_le _ _ ha₀ ha₁.le
      _ = ∑ k ∈ Finset.range (n + 1), ∫⁻ z : E, (h_k k z) ^ a :=
          lintegral_finset_sum_meas volume _ fun k _ ↦ (hhk_meas k).pow_const a
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ENNReal.ofReal (((k.factorial : ℝ)⁻¹) ^ a *
              ((k : ℝ) + 1) ^ ((d : ℝ) * (1 - a)) * V₀ ^ (1 - a)) :=
          Finset.sum_le_sum fun k hk ↦ hhk_rpow k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = ENNReal.ofReal
            ((∑ k ∈ Finset.range (n + 1),
              ((k.factorial : ℝ)⁻¹) ^ a * ((k : ℝ) + 1) ^ ((d : ℝ) * (1 - a))) *
              V₀ ^ (1 - a)) := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
      _ ≤ ENNReal.ofReal (S * V₀ ^ (1 - a)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact hS_sum.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ by positivity
  have hNconv_le : diffRenyiEntropyPowerMeasure α (piMeasureConv fun _ : Fin n ↦ μ) ≤
      ENNReal.ofReal (S ^ exp_N * V₀ ^ (2 / (d : ℝ))) := by
    rw [diffRenyiEntropyPowerMeasure_of_ne_of_ac hd_ne hα₀.ne' hα₁.ne htop hac_conv]
    have hrn_eq : (∫⁻ x : E, ((piMeasureConv fun _ : Fin n ↦ μ).rnDeriv volume x) ^ a) =
        ∫⁻ x : E, G x ^ a :=
      lintegral_congr_ae (hrn_conv.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hrn_eq]
    refine (ENNReal.rpow_le_rpow hG_rpow_le hexp_N_pos.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    rw [Real.mul_rpow hS_pos.le (Real.rpow_nonneg hV₀_pos.le _), ← Real.rpow_mul hV₀_pos.le]
    congr 2
    dsimp only [exp_N]; field_simp [hd_pos_real.ne', h1a.ne']
  -- Conclude strict failure N_α(piMeasureConv) < c * ∑ N_α(μ)
  refine ⟨n, f, hn2, hf_prob, hNf_pos, hNf_top, ?_⟩
  refine lt_of_le_of_lt hNconv_le (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left hsum_ge zero_le))
  rw [← ENNReal.ofReal_mul hc.le]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  have hM : S ^ exp_N < c * (n : ℝ) ^ γ := by linarith [(div_lt_iff₀ hc).mp hn_gt]
  calc S ^ exp_N * V₀ ^ (2 / (d : ℝ))
      < (c * (n : ℝ) ^ γ) * V₀ ^ (2 / (d : ℝ)) :=
        mul_lt_mul_of_pos_right hM (Real.rpow_pos_of_pos hV₀_pos _)
    _ = c * (V₀ ^ (2 / (d : ℝ)) * (n : ℝ) ^ γ) := by ring

/-- Random-vector form of `exists_piMeasureConv_lt_mul_sum_of_two_mul_lt_finrank` on the canonical
product probability space $\Omega = \mathrm{Fin}\,n \to E$. -/
theorem exists_iIndepFun_lt_mul_sum_of_two_mul_lt_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {α : ℝ≥0∞} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hdim : 2 * α.toReal / (1 - α.toReal) < (Module.finrank ℝ E : ℝ))
    {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (f : E → ℝ) (P : Measure (Fin n → E)),
      2 ≤ n ∧ IsProbabilityMeasure P ∧
      IsProbabilityDensity f ∧
      ProbabilityTheory.iIndepFun (fun i (ω : Fin n → E) ↦ ω i) P ∧
      (∀ i : Fin n, P.map (fun ω ↦ ω i) = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      0 < varianceRenyiEntropyPower α f ∧
      varianceRenyiEntropyPower α f ≠ ⊤ ∧
      diffRenyiEntropyPowerMeasure α (P.map fun ω : Fin n → E ↦ ∑ i, ω i) <
        ENNReal.ofReal c * ∑ i : Fin n, diffRenyiEntropyPowerMeasure α (P.map fun ω ↦ ω i) := by
  obtain ⟨n, f, hn2, hf_prob, hNf_pos, hNf_top, hlt⟩ :=
    exists_piMeasureConv_lt_mul_sum_of_two_mul_lt_finrank (E := E) hα₀ hα₁ hdim hc
  set μ : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hμ_prob : IsProbabilityMeasure μ := hf_prob.isProbabilityMeasure_withDensity
  set P : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hIndep : ProbabilityTheory.iIndepFun (fun i (ω : Fin n → E) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmap : ∀ i : Fin n, P.map (fun ω ↦ ω i) = μ := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
  refine ⟨n, f, P, hn2, hP_prob, hf_prob, hIndep, hmap, hNf_pos, hNf_top, ?_⟩
  simp_rw [hmap]
  exact hlt

/-- **Failure of the subcritical Rényi EPI without concavity for EVERY $\alpha \in (0, 1)$**
(Li–Madiman–Melbourne 2020): for every subcritical order $\alpha \in (0, 1)$ and every $c > 0$,
there exist a dimension $d \ge 1$, a summand count $n \ge 2$, a bounded compactly supported
probability density $f : \mathbb{R}^d \to \mathbb{R}$, and mutually independent identically
distributed random vectors $X_1, \dots, X_n$ on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with
density $f$ ($0 < N_\alpha(X_i) < \infty$) such that
$$N_\alpha\Bigl(\sum_{i : \mathrm{Fin}\,n} X_i\Bigr) <
  c \sum_{i : \mathrm{Fin}\,n} N_\alpha(X_i).$$ -/
theorem exists_euclideanSpace_iIndepFun_lt_mul_sum_of_pos_of_lt_one
    {α : ℝ≥0∞} (hα₀ : 0 < α) (hα₁ : α < 1) {c : ℝ} (hc : 0 < c) :
    ∃ (d n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (P : Measure (Fin n → EuclideanSpace ℝ (Fin d))),
      1 ≤ d ∧ 2 ≤ n ∧ IsProbabilityMeasure P ∧
      IsProbabilityDensity f ∧
      ProbabilityTheory.iIndepFun (fun i (ω : Fin n → EuclideanSpace ℝ (Fin d)) ↦ ω i) P ∧
      (∀ i : Fin n, P.map (fun ω ↦ ω i) = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      0 < varianceRenyiEntropyPower α f ∧
      varianceRenyiEntropyPower α f ≠ ⊤ ∧
      diffRenyiEntropyPowerMeasure α
          (P.map fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦ ∑ i, ω i) <
        ENNReal.ofReal c * ∑ i : Fin n, diffRenyiEntropyPowerMeasure α (P.map fun ω ↦ ω i) := by
  have htop : α ≠ ⊤ := hα₁.ne_top
  have ha₀ : 0 < α.toReal := ENNReal.toReal_pos hα₀.ne' htop
  have ha₁ : α.toReal < 1 := (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hα₁
  set ratio : ℝ := 2 * α.toReal / (1 - α.toReal)
  have hratio_pos : 0 < ratio := div_pos (mul_pos two_pos ha₀) (sub_pos.mpr ha₁)
  set d : ℕ := ⌊ratio⌋₊ + 1
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hdim : ratio < (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast Nat.lt_floor_add_one ratio
  obtain ⟨n, f, P, hn2, hP_prob, hf_prob, hIndep, hmap, hNf_pos, hNf_top, hlt⟩ :=
    exists_iIndepFun_lt_mul_sum_of_two_mul_lt_finrank (E := EuclideanSpace ℝ (Fin d))
      hα₀ hα₁ hdim hc
  exact ⟨d, n, f, P, hd1, hn2, hP_prob, hf_prob, hIndep, hmap, hNf_pos, hNf_top, hlt⟩

/-- Negated universal-constant formulation: for every $\alpha \in (0, 1)$, there does **not** exist
a positive constant $c > 0$ such that $c \sum_{i = 1}^n N_\alpha(X_i) \le
N_\alpha\bigl(\sum_{i = 1}^n X_i\bigr)$ holds for all dimensions $d \ge 1$, all $n \ge 1$, and all
mutually independent $\mathbb{R}^d$-valued random vectors with Lebesgue densities. -/
theorem not_exists_pos_renyiEPI_of_pos_of_lt_one {α : ℝ≥0∞} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (d n : ℕ) (P : Measure (Fin n → EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
        (X : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)),
        1 ≤ d → ProbabilityTheory.iIndepFun X P → (∀ i, AEMeasurable (X i) P) →
        ENNReal.ofReal c * ∑ i, diffRenyiEntropyPowerMeasure α (P.map (X i)) ≤
          diffRenyiEntropyPowerMeasure α (P.map fun ω ↦ ∑ i, X i ω) := by
  rintro ⟨c, hc, hEPI⟩
  obtain ⟨d, n, f, P, hd1, _, hP_prob, _, hIndep, _, _, _, hlt⟩ :=
    exists_euclideanSpace_iIndepFun_lt_mul_sum_of_pos_of_lt_one hα₀ hα₁ hc
  exact not_le_of_gt hlt
    (hEPI d n P (fun i ω ↦ ω i) hd1 hIndep fun i ↦ (measurable_pi_apply i).aemeasurable)

end SubcriticalCounterexample

end InformationTheory
end
