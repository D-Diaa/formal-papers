module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Sample $U$-Statistics: Hoeffding Decomposition and ANOVA Identity

Definitions, measurability, $L^p$ preservation, unbiasedness, first-order Hájek projections,
doubly centered Hoeffding ANOVA kernel, exact algebraic remainder identity, and variance
decomposition for degree-$(1, 1)$ two-sample $U$-statistics on arbitrary probability spaces
$(\alpha, \mu)$ and $(\beta, \nu)$, proved strictly under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.twoSampleUStat`, `ProbabilityTheory.twoSampleUStatMean`: empirical two-sample
  $U$-statistic $(m n)^{-1} \sum_{i, j} h(x_i, y_j)$ and its mean $\Delta = \mathbb{E}[h(X, Y)]$.
- `ProbabilityTheory.twoSampleProjLeft`, `ProbabilityTheory.twoSampleProjRight`: centered
  first-order projections $\varphi_1(x) = \int h(x, y)\,\mathrm{d}\nu(y) - \Delta$ and
  $\varphi_2(y) = \int h(x, y)\,\mathrm{d}\mu(x) - \Delta$.
- `ProbabilityTheory.twoSampleDegenerateKernel`, `ProbabilityTheory.twoSampleHajekProj`,
  `ProbabilityTheory.twoSampleUStatRemainder`: doubly centered ANOVA kernel $W$, Hájek
  projection $\widehat{U}_{m, n}$, and exact remainder identity
  `twoSampleUStatRemainder_eq_sum_degenerateKernel`.
- `ProbabilityTheory.variance_twoSampleDegenerateKernel_eq`,
  `ProbabilityTheory.integral_sq_twoSampleDegenerateKernel_eq`: exact Hoeffding ANOVA identity
  $\mathrm{Var}(h) = \mathrm{Var}(\varphi_1) + \mathrm{Var}(\varphi_2) + \mathrm{Var}(W)$.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma integral_comp_mp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → E} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

private lemma integrable_add_fun {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ) : Integrable (fun x ↦ f x + g x) ρ := hf.add hg

/-! ### 1. Definitions, Basic API, and Algebraic Remainder Identity -/

section Definitions

variable {α β : Type*} {m n : ℕ}

/-- Two-sample $U$-statistic $(m n)^{-1} \sum_{i : \mathrm{Fin}\,m} \sum_{j : \mathrm{Fin}\,n}
h(x_i, y_j)$. -/
noncomputable def twoSampleUStat (h : α → β → ℝ) (x : Fin m → α) (y : Fin n → β) : ℝ :=
  ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ j : Fin n, h (x i) (y j)

/-- Defining formula for `ProbabilityTheory.twoSampleUStat`. -/
theorem twoSampleUStat_def (h : α → β → ℝ) (x : Fin m → α) (y : Fin n → β) :
    twoSampleUStat h x y =
      ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ j : Fin n, h (x i) (y j) := by rfl

@[simp, grind =] theorem twoSampleUStat_zero_left (h : α → β → ℝ) (x : Fin 0 → α)
    (y : Fin n → β) : twoSampleUStat h x y = 0 := by simp [twoSampleUStat_def]

@[simp, grind =] theorem twoSampleUStat_zero_right (h : α → β → ℝ) (x : Fin m → α)
    (y : Fin 0 → β) : twoSampleUStat h x y = 0 := by simp [twoSampleUStat_def]

@[simp] theorem twoSampleUStat_const (hm : 1 ≤ m) (hn : 1 ≤ n) (c : ℝ) (x : Fin m → α)
    (y : Fin n → β) : twoSampleUStat (fun _ _ ↦ c) x y = c := by
  rw [twoSampleUStat_def]; simp; field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0),
    Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

@[simp] theorem twoSampleUStat_add (h₁ h₂ : α → β → ℝ) (x : Fin m → α) (y : Fin n → β) :
    twoSampleUStat (fun a b ↦ h₁ a b + h₂ a b) x y =
      twoSampleUStat h₁ x y + twoSampleUStat h₂ x y := by
  simp only [twoSampleUStat_def, Finset.sum_add_distrib, mul_add]

@[simp] theorem twoSampleUStat_sub (h₁ h₂ : α → β → ℝ) (x : Fin m → α) (y : Fin n → β) :
    twoSampleUStat (fun a b ↦ h₁ a b - h₂ a b) x y =
      twoSampleUStat h₁ x y - twoSampleUStat h₂ x y := by
  simp only [twoSampleUStat_def, Finset.sum_sub_distrib, mul_sub]

@[simp] theorem twoSampleUStat_smul (c : ℝ) (h : α → β → ℝ) (x : Fin m → α) (y : Fin n → β) :
    twoSampleUStat (fun a b ↦ c * h a b) x y = c * twoSampleUStat h x y := by
  simp only [twoSampleUStat_def, ← Finset.mul_sum]; ring

/-- Measurability of `twoSampleUStat` on product samples. -/
theorem measurable_twoSampleUStat [MeasurableSpace α] [MeasurableSpace β] {h : α → β → ℝ}
    (hh : Measurable fun q : α × β ↦ h q.1 q.2) :
    Measurable fun p : (Fin m → α) × (Fin n → β) ↦ twoSampleUStat h p.1 p.2 := by
  simp_rw [twoSampleUStat_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ hh.comp (Measurable.prodMk
      (f := fun p : (Fin m → α) × (Fin n → β) ↦ p.1 i)
      (g := fun p : (Fin m → α) × (Fin n → β) ↦ p.2 j)
      ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)))

/-- $L^p$ preservation for `twoSampleUStat` under $\mu^{\otimes m} \otimes \nu^{\otimes n}$. -/
theorem memLp_twoSampleUStat [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ≥0∞} {h : α → β → ℝ} (hh : MemLp (fun q : α × β ↦ h q.1 q.2) p (μ.prod ν)) :
    MemLp (fun q : (Fin m → α) × (Fin n → β) ↦ twoSampleUStat h q.1 q.2) p
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)) := by
  simp_rw [twoSampleUStat_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
    hh.comp_measurePreserving ((measurePreserving_eval (fun _ : Fin m ↦ μ) i).prod
      (measurePreserving_eval (fun _ : Fin n ↦ ν) j))).const_mul _

/-- Integrability of `twoSampleUStat` under $\mu^{\otimes m} \otimes \nu^{\otimes n}$. -/
theorem integrable_twoSampleUStat [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : α → β → ℝ} (hh : Integrable (fun q : α × β ↦ h q.1 q.2) (μ.prod ν)) :
    Integrable (fun q : (Fin m → α) × (Fin n → β) ↦ twoSampleUStat h q.1 q.2)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)) :=
  memLp_one_iff_integrable.mp (memLp_twoSampleUStat μ ν (memLp_one_iff_integrable.mpr hh))

variable [MeasurableSpace α] [MeasurableSpace β]

/-- Population mean $\Delta = \int h(x, y)\,\mathrm{d}(\mu \otimes \nu)(x, y)$. -/
noncomputable def twoSampleUStatMean (μ : Measure α) (ν : Measure β) (h : α → β → ℝ) : ℝ :=
  ∫ q : α × β, h q.1 q.2 ∂(μ.prod ν)

/-- Defining formula for `ProbabilityTheory.twoSampleUStatMean`. -/
theorem twoSampleUStatMean_def (μ : Measure α) (ν : Measure β) (h : α → β → ℝ) :
    twoSampleUStatMean μ ν h = ∫ q : α × β, h q.1 q.2 ∂(μ.prod ν) := by rfl

@[simp] theorem twoSampleUStatMean_const (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ) :
    twoSampleUStatMean μ ν (fun _ _ ↦ c) = c := by
  rw [twoSampleUStatMean_def, integral_const, probReal_univ, one_smul]

/-- Unbiasedness of `twoSampleUStat` for $1 \le m$ and $1 \le n$. -/
theorem integral_twoSampleUStat (hm : 1 ≤ m) (hn : 1 ≤ n)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : α → β → ℝ} (hh : Integrable (fun q : α × β ↦ h q.1 q.2) (μ.prod ν)) :
    ∫ q : (Fin m → α) × (Fin n → β), twoSampleUStat h q.1 q.2
        ∂((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)) =
      twoSampleUStatMean μ ν h := by
  let Pmn := (Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)
  have hmp (i : Fin m) (j : Fin n) := (measurePreserving_eval (fun _ : Fin m ↦ μ) i).prod
    (measurePreserving_eval (fun _ : Fin n ↦ ν) j)
  have hc (i : Fin m) (j : Fin n) :
      Integrable (fun q : (Fin m → α) × (Fin n → β) ↦ h (q.1 i) (q.2 j)) Pmn :=
    (hmp i j).integrable_comp_of_integrable hh
  have hterm (i : Fin m) (j : Fin n) :
      ∫ a : (Fin m → α) × (Fin n → β), h (a.1 i) (a.2 j) ∂Pmn = twoSampleUStatMean μ ν h :=
    (integral_comp_mp (hmp i j) hh.aestronglyMeasurable).trans
      (twoSampleUStatMean_def μ ν h).symm
  have hrow (i : Fin m) :
      ∫ q : (Fin m → α) × (Fin n → β), ∑ j : Fin n, h (q.1 i) (q.2 j) ∂Pmn =
        (n : ℝ) * twoSampleUStatMean μ ν h := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hc i j]
    simp_rw [hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [twoSampleUStat_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hc i j]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0), Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

/-- Centered first-sample projection $\varphi_1(x) = \int h(x, y)\,\mathrm{d}\nu(y) - \Delta$. -/
noncomputable def twoSampleProjLeft (μ : Measure α) (ν : Measure β) (h : α → β → ℝ)
    (x : α) : ℝ := ∫ y, h x y ∂ν - twoSampleUStatMean μ ν h

/-- Defining formula for `ProbabilityTheory.twoSampleProjLeft`. -/
theorem twoSampleProjLeft_def (μ : Measure α) (ν : Measure β) (h : α → β → ℝ) (x : α) :
    twoSampleProjLeft μ ν h x = ∫ y, h x y ∂ν - twoSampleUStatMean μ ν h := by rfl

@[simp] theorem twoSampleProjLeft_const (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ) (x : α) :
    twoSampleProjLeft μ ν (fun _ _ ↦ c) x = 0 := by
  rw [twoSampleProjLeft_def, twoSampleUStatMean_const, integral_const, probReal_univ, one_smul,
    sub_self]

/-- Centered second-sample projection $\varphi_2(y) = \int h(x, y)\,\mathrm{d}\mu(x) - \Delta$. -/
noncomputable def twoSampleProjRight (μ : Measure α) (ν : Measure β) (h : α → β → ℝ)
    (y : β) : ℝ := ∫ x, h x y ∂μ - twoSampleUStatMean μ ν h

/-- Defining formula for `ProbabilityTheory.twoSampleProjRight`. -/
theorem twoSampleProjRight_def (μ : Measure α) (ν : Measure β) (h : α → β → ℝ) (y : β) :
    twoSampleProjRight μ ν h y = ∫ x, h x y ∂μ - twoSampleUStatMean μ ν h := by rfl

@[simp] theorem twoSampleProjRight_const (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ) (y : β) :
    twoSampleProjRight μ ν (fun _ _ ↦ c) y = 0 := by
  rw [twoSampleProjRight_def, twoSampleUStatMean_const, integral_const, probReal_univ, one_smul,
    sub_self]

/-- Doubly centered Hoeffding ANOVA kernel $W(x, y) = h(x, y) - \Delta - \varphi_1(x) -
\varphi_2(y)$. -/
noncomputable def twoSampleDegenerateKernel (μ : Measure α) (ν : Measure β) (h : α → β → ℝ)
    (x : α) (y : β) : ℝ :=
  h x y - twoSampleUStatMean μ ν h - twoSampleProjLeft μ ν h x - twoSampleProjRight μ ν h y

/-- Defining formula for `ProbabilityTheory.twoSampleDegenerateKernel`. -/
theorem twoSampleDegenerateKernel_def (μ : Measure α) (ν : Measure β) (h : α → β → ℝ)
    (x : α) (y : β) : twoSampleDegenerateKernel μ ν h x y =
      h x y - twoSampleUStatMean μ ν h - twoSampleProjLeft μ ν h x -
        twoSampleProjRight μ ν h y := by rfl

@[simp] theorem twoSampleDegenerateKernel_const (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ) (x : α) (y : β) :
    twoSampleDegenerateKernel μ ν (fun _ _ ↦ c) x y = 0 := by simp [twoSampleDegenerateKernel_def]

/-- First-order linear Hájek projection
$\widehat{U}_{m, n}(x, y) = m^{-1} \sum_i \varphi_1(x_i) + n^{-1} \sum_j \varphi_2(y_j)$. -/
noncomputable def twoSampleHajekProj (μ : Measure α) (ν : Measure β) (h : α → β → ℝ)
    (x : Fin m → α) (y : Fin n → β) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, twoSampleProjLeft μ ν h (x i) +
    (n : ℝ)⁻¹ * ∑ j : Fin n, twoSampleProjRight μ ν h (y j)

/-- Defining formula for `ProbabilityTheory.twoSampleHajekProj`. -/
theorem twoSampleHajekProj_def (μ : Measure α) (ν : Measure β) (h : α → β → ℝ)
    (x : Fin m → α) (y : Fin n → β) : twoSampleHajekProj μ ν h x y =
      (m : ℝ)⁻¹ * ∑ i : Fin m, twoSampleProjLeft μ ν h (x i) +
        (n : ℝ)⁻¹ * ∑ j : Fin n, twoSampleProjRight μ ν h (y j) := by rfl

@[simp, grind =] theorem twoSampleHajekProj_zero_zero (μ : Measure α) (ν : Measure β)
    (h : α → β → ℝ) (x : Fin 0 → α) (y : Fin 0 → β) :
    twoSampleHajekProj μ ν h x y = 0 := by simp [twoSampleHajekProj_def]

@[simp] theorem twoSampleHajekProj_const (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ) (x : Fin m → α) (y : Fin n → β) :
    twoSampleHajekProj μ ν (fun _ _ ↦ c) x y = 0 := by simp [twoSampleHajekProj_def]

/-- Second-order Hájek projection remainder $U_{m, n}(h; x, y) - \Delta - \widehat{U}_{m, n}$. -/
noncomputable def twoSampleUStatRemainder (μ : Measure α) (ν : Measure β) (h : α → β → ℝ)
    (x : Fin m → α) (y : Fin n → β) : ℝ :=
  twoSampleUStat h x y - twoSampleUStatMean μ ν h - twoSampleHajekProj μ ν h x y

/-- Defining formula for `ProbabilityTheory.twoSampleUStatRemainder`. -/
theorem twoSampleUStatRemainder_def (μ : Measure α) (ν : Measure β) (h : α → β → ℝ)
    (x : Fin m → α) (y : Fin n → β) : twoSampleUStatRemainder μ ν h x y =
      twoSampleUStat h x y - twoSampleUStatMean μ ν h - twoSampleHajekProj μ ν h x y := by rfl

@[simp] theorem twoSampleUStatRemainder_const (hm : 1 ≤ m) (hn : 1 ≤ n)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : ℝ) (x : Fin m → α) (y : Fin n → β) :
    twoSampleUStatRemainder μ ν (fun _ _ ↦ c) x y = 0 := by
  simp [twoSampleUStatRemainder_def, hm, hn]

/-- Exact algebraic Hoeffding remainder identity for $1 \le m$ and $1 \le n$:
$R_{m, n}(x, y) = (m n)^{-1} \sum_{i, j} W(x_i, y_j)$. -/
theorem twoSampleUStatRemainder_eq_sum_degenerateKernel (hm : 1 ≤ m) (hn : 1 ≤ n)
    (μ : Measure α) (ν : Measure β) (h : α → β → ℝ) (x : Fin m → α) (y : Fin n → β) :
    twoSampleUStatRemainder μ ν h x y = ((m : ℝ) * (n : ℝ))⁻¹ *
      ∑ i : Fin m, ∑ j : Fin n, twoSampleDegenerateKernel μ ν h (x i) (y j) := by
  rw [twoSampleUStatRemainder_def, twoSampleUStat_def, twoSampleHajekProj_def]
  simp only [twoSampleDegenerateKernel_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0), Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  ring

end Definitions

/-! ### 2. Projection Moments and Two-Sample Hoeffding ANOVA Identity -/

section ProjectionAndAnova

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma twoSampleUStatMean_swap (h : α → β → ℝ) :
    twoSampleUStatMean ν μ (fun b a ↦ h a b) = twoSampleUStatMean μ ν h :=
  (⟨MeasurableEquiv.prodComm.measurable, Measure.measurePreserving_swap.map_eq⟩ :
    MeasurePreserving (MeasurableEquiv.prodComm : β × α ≃ᵐ α × β) (ν.prod μ)
      (μ.prod ν)).integral_comp' (fun q : α × β ↦ h q.1 q.2)

private lemma twoSampleProjRight_eq_swap (h : α → β → ℝ) :
    twoSampleProjRight μ ν h = twoSampleProjLeft ν μ (fun b a ↦ h a b) := by
  funext y; simp only [twoSampleProjRight_def, twoSampleProjLeft_def, twoSampleUStatMean_swap]

private lemma twoSampleDegenerateKernel_swap (h : α → β → ℝ) (x : α) (y : β) :
    twoSampleDegenerateKernel μ ν h x y =
      twoSampleDegenerateKernel ν μ (fun b a ↦ h a b) y x := by
  simp only [twoSampleDegenerateKernel_def, twoSampleUStatMean_swap, twoSampleProjRight_eq_swap]
  have h2 : twoSampleProjLeft μ ν h x = twoSampleProjRight ν μ (fun b a ↦ h a b) x := by
    rw [twoSampleProjRight_eq_swap]
  rw [h2]; ring

omit [IsProbabilityMeasure μ] in
/-- Measurability of `twoSampleProjLeft` for measurable kernels. -/
theorem measurable_twoSampleProjLeft {h : α → β → ℝ}
    (hh : Measurable fun q : α × β ↦ h q.1 q.2) : Measurable (twoSampleProjLeft μ ν h) := by
  rw [show twoSampleProjLeft μ ν h = fun x ↦ ∫ y, h x y ∂ν - twoSampleUStatMean μ ν h from
    funext (twoSampleProjLeft_def μ ν h)]
  exact (hh.stronglyMeasurable.integral_prod_right (f := h)).measurable.sub measurable_const

omit [IsProbabilityMeasure ν] in
/-- Measurability of `twoSampleProjRight` for measurable kernels. -/
theorem measurable_twoSampleProjRight {h : α → β → ℝ}
    (hh : Measurable fun q : α × β ↦ h q.1 q.2) : Measurable (twoSampleProjRight μ ν h) := by
  rw [show twoSampleProjRight μ ν h = fun y ↦ ∫ x, h x y ∂μ - twoSampleUStatMean μ ν h from
    funext (twoSampleProjRight_def μ ν h)]
  exact (hh.stronglyMeasurable.integral_prod_left (f := h)).measurable.sub measurable_const

/-- Measurability of `twoSampleDegenerateKernel` for measurable kernels. -/
theorem measurable_twoSampleDegenerateKernel {h : α → β → ℝ}
    (hh : Measurable fun q : α × β ↦ h q.1 q.2) :
    Measurable fun q : α × β ↦ twoSampleDegenerateKernel μ ν h q.1 q.2 := by
  simp_rw [twoSampleDegenerateKernel_def]
  exact ((hh.sub measurable_const).sub ((measurable_twoSampleProjLeft μ ν hh).comp
    measurable_fst)).sub ((measurable_twoSampleProjRight μ ν hh).comp measurable_snd)

/-- Integrability of `twoSampleProjLeft` for $(\mu \otimes \nu)$-integrable kernels. -/
theorem integrable_twoSampleProjLeft {h : α → β → ℝ}
    (hh_int : Integrable (fun q : α × β ↦ h q.1 q.2) (μ.prod ν)) :
    Integrable (twoSampleProjLeft μ ν h) μ := by
  rw [show twoSampleProjLeft μ ν h = fun x ↦ ∫ y, h x y ∂ν - twoSampleUStatMean μ ν h from
    funext (twoSampleProjLeft_def μ ν h)]
  exact hh_int.integral_prod_left.sub (integrable_const _)

/-- Integrability of `twoSampleProjRight` for $(\mu \otimes \nu)$-integrable kernels. -/
theorem integrable_twoSampleProjRight {h : α → β → ℝ}
    (hh_int : Integrable (fun q : α × β ↦ h q.1 q.2) (μ.prod ν)) :
    Integrable (twoSampleProjRight μ ν h) ν :=
  (twoSampleProjRight_eq_swap μ ν h).symm ▸ integrable_twoSampleProjLeft ν μ
    (Measure.measurePreserving_swap.integrable_comp_of_integrable hh_int)

/-- Centering of `twoSampleProjLeft` under $\mu$. -/
theorem integral_twoSampleProjLeft {h : α → β → ℝ}
    (hh_int : Integrable (fun q : α × β ↦ h q.1 q.2) (μ.prod ν)) :
    ∫ x, twoSampleProjLeft μ ν h x ∂μ = 0 := by
  simp only [twoSampleProjLeft_def]
  rw [integral_sub hh_int.integral_prod_left (integrable_const _), ← integral_prod _ hh_int,
    integral_const, probReal_univ, one_smul, twoSampleUStatMean_def, sub_self]

/-- Centering of `twoSampleProjRight` under $\nu$. -/
theorem integral_twoSampleProjRight {h : α → β → ℝ}
    (hh_int : Integrable (fun q : α × β ↦ h q.1 q.2) (μ.prod ν)) :
    ∫ y, twoSampleProjRight μ ν h y ∂ν = 0 :=
  (twoSampleProjRight_eq_swap μ ν h).symm ▸ integral_twoSampleProjLeft ν μ
    (Measure.measurePreserving_swap.integrable_comp_of_integrable hh_int)

/-- If $h \in L^2(\mu \otimes \nu)$, then `twoSampleProjLeft μ ν h` belongs to $L^2(\mu)$. -/
theorem memLp_two_twoSampleProjLeft {h : α → β → ℝ}
    (hh2 : MemLp (fun q : α × β ↦ h q.1 q.2) 2 (μ.prod ν)) :
    MemLp (twoSampleProjLeft μ ν h) 2 μ := by
  have hh_int := hh2.integrable one_le_two
  have h1 := (integrable_twoSampleProjLeft μ ν hh_int).aestronglyMeasurable
  have hh0 : MemLp (fun q : α × β ↦ h q.1 q.2 - twoSampleUStatMean μ ν h) 2 (μ.prod ν) :=
    hh2.sub (memLp_const _)
  refine (memLp_two_iff_integrable_sq h1).mpr <|
    hh0.integrable_sq.integral_prod_left.mono' (h1.pow 2) ?_
  filter_upwards [hh_int.prod_right_ae, (hh0.integrable one_le_two).prod_right_ae,
    hh0.integrable_sq.prod_right_ae] with x hxi hx0i hx0sq
  rw [Real.norm_of_nonneg (sq_nonneg _), twoSampleProjLeft_def,
    show ∫ y, h x y ∂ν - twoSampleUStatMean μ ν h =
      ∫ y, (h x y - twoSampleUStatMean μ ν h) ∂ν by
      rw [integral_sub hxi (integrable_const _), integral_const, probReal_univ, one_smul]]
  have hv := variance_nonneg (fun y ↦ h x y - twoSampleUStatMean μ ν h) ν
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hx0i.aestronglyMeasurable).mpr hx0sq)] at hv
  simpa only [Pi.pow_apply, sub_nonneg] using hv

/-- If $h \in L^2(\mu \otimes \nu)$, then `twoSampleProjRight μ ν h` belongs to $L^2(\nu)$. -/
theorem memLp_two_twoSampleProjRight {h : α → β → ℝ}
    (hh2 : MemLp (fun q : α × β ↦ h q.1 q.2) 2 (μ.prod ν)) :
    MemLp (twoSampleProjRight μ ν h) 2 ν :=
  (twoSampleProjRight_eq_swap μ ν h).symm ▸
    memLp_two_twoSampleProjLeft ν μ (hh2.comp_measurePreserving Measure.measurePreserving_swap)

/-- If $h \in L^2(\mu \otimes \nu)$, then `twoSampleDegenerateKernel μ ν h` is in $L^2$. -/
theorem memLp_two_twoSampleDegenerateKernel {h : α → β → ℝ}
    (hh2 : MemLp (fun q : α × β ↦ h q.1 q.2) 2 (μ.prod ν)) :
    MemLp (fun q : α × β ↦ twoSampleDegenerateKernel μ ν h q.1 q.2) 2 (μ.prod ν) := by
  simp_rw [twoSampleDegenerateKernel_def]
  exact ((hh2.sub (memLp_const _)).sub
    ((memLp_two_twoSampleProjLeft μ ν hh2).comp_measurePreserving measurePreserving_fst)).sub
    ((memLp_two_twoSampleProjRight μ ν hh2).comp_measurePreserving measurePreserving_snd)

/-- Left conditional centering: for $\mu$-a.e. $x$, $\int W(x, y)\,\mathrm{d}\nu(y) = 0$. -/
theorem ae_integral_twoSampleDegenerateKernel_right {h : α → β → ℝ}
    (hh_int : Integrable (fun q : α × β ↦ h q.1 q.2) (μ.prod ν)) :
    ∀ᵐ x ∂μ, ∫ y, twoSampleDegenerateKernel μ ν h x y ∂ν = 0 := by
  have h2_int := integrable_twoSampleProjRight μ ν hh_int
  filter_upwards [hh_int.prod_right_ae] with x hx
  simp_rw [twoSampleDegenerateKernel_def]
  have hs1 : Integrable (fun y ↦ h x y - twoSampleUStatMean μ ν h) ν := hx.sub (integrable_const _)
  have hs2 : Integrable (fun y ↦ h x y - twoSampleUStatMean μ ν h -
      twoSampleProjLeft μ ν h x) ν := hs1.sub (integrable_const _)
  rw [integral_sub hs2 h2_int, integral_sub hs1 (integrable_const _),
    integral_sub hx (integrable_const _), integral_const, integral_const, probReal_univ,
    one_smul, integral_twoSampleProjRight μ ν hh_int, twoSampleProjLeft_def]; ring

/-- Right conditional centering: for $\nu$-a.e. $y$, $\int W(x, y)\,\mathrm{d}\mu(x) = 0$. -/
theorem ae_integral_twoSampleDegenerateKernel_left {h : α → β → ℝ}
    (hh_int : Integrable (fun q : α × β ↦ h q.1 q.2) (μ.prod ν)) :
    ∀ᵐ y ∂ν, ∫ x, twoSampleDegenerateKernel μ ν h x y ∂μ = 0 := by
  simp_rw [twoSampleDegenerateKernel_swap μ ν h]
  exact ae_integral_twoSampleDegenerateKernel_right ν μ
    (Measure.measurePreserving_swap.integrable_comp_of_integrable hh_int)

/-- Total mean zero of `twoSampleDegenerateKernel` under $\mu \otimes \nu$. -/
theorem integral_twoSampleDegenerateKernel {h : α → β → ℝ}
    (hh_int : Integrable (fun q : α × β ↦ h q.1 q.2) (μ.prod ν)) :
    ∫ q : α × β, twoSampleDegenerateKernel μ ν h q.1 q.2 ∂(μ.prod ν) = 0 := by
  have hW_int : Integrable (fun q : α × β ↦ twoSampleDegenerateKernel μ ν h q.1 q.2)
      (μ.prod ν) := by
    simp_rw [twoSampleDegenerateKernel_def]
    exact ((hh_int.sub (integrable_const _)).sub
      (measurePreserving_fst.integrable_comp_of_integrable
        (integrable_twoSampleProjLeft μ ν hh_int))).sub
      (measurePreserving_snd.integrable_comp_of_integrable
        (integrable_twoSampleProjRight μ ν hh_int))
  rw [integral_prod _ hW_int]
  exact integral_eq_zero_of_ae (ae_integral_twoSampleDegenerateKernel_right μ ν hh_int)

private lemma integral_sq_sum3_eq {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {a b c : Ω → ℝ} (ha : MemLp a 2 ρ) (hb : MemLp b 2 ρ) (hc : MemLp c 2 ρ)
    (hab : ∫ x, a x * b x ∂ρ = 0) (hca : ∫ x, c x * a x ∂ρ = 0)
    (hcb : ∫ x, c x * b x ∂ρ = 0) :
    ∫ x, (a x + b x + c x) ^ 2 ∂ρ = ∫ x, a x ^ 2 ∂ρ + ∫ x, b x ^ 2 ∂ρ + ∫ x, c x ^ 2 ∂ρ := by
  have ha2 : Integrable (fun x ↦ a x ^ 2) ρ := ha.integrable_sq
  have hb2 : Integrable (fun x ↦ b x ^ 2) ρ := hb.integrable_sq
  have hc2 : Integrable (fun x ↦ c x ^ 2) ρ := hc.integrable_sq
  have hab_i : Integrable (fun x ↦ a x * b x) ρ := ha.integrable_mul hb
  have hca_i : Integrable (fun x ↦ c x * a x) ρ := hc.integrable_mul ha
  have hcb_i : Integrable (fun x ↦ c x * b x) ρ := hc.integrable_mul hb
  have hcr : Integrable (fun x ↦ 2 * (a x * b x + c x * a x + c x * b x)) ρ :=
    (integrable_add_fun (integrable_add_fun hab_i hca_i) hcb_i).const_mul 2
  rw [show (fun x ↦ (a x + b x + c x) ^ 2) = fun x ↦ (a x ^ 2 + b x ^ 2 + c x ^ 2) +
      2 * (a x * b x + c x * a x + c x * b x) from funext fun _ ↦ by ring,
    integral_add (integrable_add_fun (integrable_add_fun ha2 hb2) hc2) hcr,
    integral_add (integrable_add_fun ha2 hb2) hc2, integral_add ha2 hb2, integral_const_mul,
    integral_add (integrable_add_fun hab_i hca_i) hcb_i, integral_add hab_i hca_i, hab, hca, hcb]
  ring

/-- **Two-sample Hoeffding ANOVA identity**: for $h \in L^2(\mu \otimes \nu)$,
$\mathrm{Var}_{\mu \otimes \nu}(h) = \mathrm{Var}_\mu(\varphi_1) + \mathrm{Var}_\nu(\varphi_2) +
\mathrm{Var}_{\mu \otimes \nu}(W)$. -/
theorem variance_twoSampleDegenerateKernel_eq {h : α → β → ℝ}
    (hh2 : MemLp (fun q : α × β ↦ h q.1 q.2) 2 (μ.prod ν)) :
    Var[fun q : α × β ↦ h q.1 q.2; μ.prod ν] =
      Var[twoSampleProjLeft μ ν h; μ] + Var[twoSampleProjRight μ ν h; ν] +
        Var[fun q : α × β ↦ twoSampleDegenerateKernel μ ν h q.1 q.2; μ.prod ν] := by
  have hh_int := hh2.integrable one_le_two
  have h1 := memLp_two_twoSampleProjLeft μ ν hh2
  have h2 := memLp_two_twoSampleProjRight μ ν hh2
  have hW := memLp_two_twoSampleDegenerateKernel μ ν hh2
  have h1p : MemLp (fun q : α × β ↦ twoSampleProjLeft μ ν h q.1) 2 (μ.prod ν) :=
    h1.comp_measurePreserving measurePreserving_fst
  have h2p : MemLp (fun q : α × β ↦ twoSampleProjRight μ ν h q.2) 2 (μ.prod ν) :=
    h2.comp_measurePreserving measurePreserving_snd
  have hW1_i : Integrable (fun q : α × β ↦
      twoSampleDegenerateKernel μ ν h q.1 q.2 * twoSampleProjLeft μ ν h q.1) (μ.prod ν) :=
    hW.integrable_mul h1p
  have hW2_i : Integrable (fun q : α × β ↦
      twoSampleDegenerateKernel μ ν h q.1 q.2 * twoSampleProjRight μ ν h q.2) (μ.prod ν) :=
    hW.integrable_mul h2p
  have h12 : ∫ q : α × β, twoSampleProjLeft μ ν h q.1 * twoSampleProjRight μ ν h q.2
      ∂(μ.prod ν) = 0 := by rw [integral_prod_mul, integral_twoSampleProjLeft μ ν hh_int, zero_mul]
  have hW1 : ∫ q : α × β, twoSampleDegenerateKernel μ ν h q.1 q.2 * twoSampleProjLeft μ ν h q.1
      ∂(μ.prod ν) = 0 := by
    rw [integral_prod _ hW1_i]; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_integral_twoSampleDegenerateKernel_right μ ν hh_int] with x hx
    simp [integral_mul_const, hx]
  have hW2 : ∫ q : α × β, twoSampleDegenerateKernel μ ν h q.1 q.2 * twoSampleProjRight μ ν h q.2
      ∂(μ.prod ν) = 0 := by
    rw [integral_prod_symm _ hW2_i]; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_integral_twoSampleDegenerateKernel_left μ ν hh_int] with y hy
    simp [integral_mul_const, hy]
  have h1_sq : ∫ q : α × β, twoSampleProjLeft μ ν h q.1 ^ 2 ∂(μ.prod ν) =
      ∫ x, twoSampleProjLeft μ ν h x ^ 2 ∂μ := by
    simpa only [Pi.pow_apply] using
      integral_comp_mp measurePreserving_fst (h1.aestronglyMeasurable.pow 2)
  have h2_sq : ∫ q : α × β, twoSampleProjRight μ ν h q.2 ^ 2 ∂(μ.prod ν) =
      ∫ y, twoSampleProjRight μ ν h y ^ 2 ∂ν := by
    simpa only [Pi.pow_apply] using
      integral_comp_mp measurePreserving_snd (h2.aestronglyMeasurable.pow 2)
  rw [variance_eq_integral hh2.aemeasurable,
    show ∫ q, h q.1 q.2 ∂(μ.prod ν) = twoSampleUStatMean μ ν h from rfl,
    show (fun q : α × β ↦ (h q.1 q.2 - twoSampleUStatMean μ ν h) ^ 2) = fun q ↦
      (twoSampleProjLeft μ ν h q.1 + twoSampleProjRight μ ν h q.2 +
        twoSampleDegenerateKernel μ ν h q.1 q.2) ^ 2 from
      funext fun q ↦ by simp only [twoSampleDegenerateKernel_def]; ring,
    integral_sq_sum3_eq h1p h2p hW h12 hW1 hW2, h1_sq, h2_sq,
    variance_eq_integral h1.aemeasurable, integral_twoSampleProjLeft μ ν hh_int,
    variance_eq_integral h2.aemeasurable, integral_twoSampleProjRight μ ν hh_int,
    variance_eq_integral hW.aemeasurable, integral_twoSampleDegenerateKernel μ ν hh_int]; simp

/-- Second moment of `twoSampleDegenerateKernel` equals the ANOVA residual variance. -/
theorem integral_sq_twoSampleDegenerateKernel_eq {h : α → β → ℝ}
    (hh2 : MemLp (fun q : α × β ↦ h q.1 q.2) 2 (μ.prod ν)) :
    ∫ q : α × β, (twoSampleDegenerateKernel μ ν h q.1 q.2) ^ 2 ∂(μ.prod ν) =
      Var[fun q : α × β ↦ h q.1 q.2; μ.prod ν] -
        Var[twoSampleProjLeft μ ν h; μ] - Var[twoSampleProjRight μ ν h; ν] := by
  have hv := variance_twoSampleDegenerateKernel_eq μ ν hh2
  have hvar_W : Var[fun q : α × β ↦ twoSampleDegenerateKernel μ ν h q.1 q.2; μ.prod ν] =
      ∫ q : α × β, (twoSampleDegenerateKernel μ ν h q.1 q.2) ^ 2 ∂(μ.prod ν) := by
    rw [variance_eq_integral (memLp_two_twoSampleDegenerateKernel μ ν hh2).aemeasurable,
      integral_twoSampleDegenerateKernel μ ν (hh2.integrable one_le_two)]; simp
  linarith

end ProjectionAndAnova

end ProbabilityTheory
