module

public import PaperLib.Analysis.OrliczSobolev.BanachSpace
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Orlicz Direct Sums of Bochner–Orlicz Spaces

Two-component Orlicz direct sums `OrliczSum E Φ Γ μ` over a measure space `(α, μ)` and normed
group `E`, formed with respect to a real $N$-function `Φ : ℝ → ℝ` and an Orlicz-sum kernel
`Γ : ℝ × ℝ → ℝ` (`IsOrliczSumKernel Γ`). The extended Luxemburg-sum seminorm `eOrliczSumNorm`
and real norm `orliczSumNorm` yield a Banach space `OrliczSum E Φ Γ μ` unconditionally when
`[CompleteSpace E]`, and for `Γ(x, y) = |x| + |y|` identify isometrically (`≃ₗᵢ[𝕜]`) with
`OrliczSpace E Φ` on the two-sheet sum measure `Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))`
unconditionally and on `(Measure.count : Measure (Fin 2)).prod μ` when `[SFinite μ]`.

## Main declarations
* `IsOrliczSumKernel`, `isOrliczSumKernel_iff`, `isOrliczSumKernel_of_sublevel_closedBall`,
  `isOrliczSumKernel_of_sublevel_euclidean`, `isOrliczSumKernel_abs_add`,
  `isOrliczSumKernel_max_abs`, `isOrliczSumKernel_sq_add`, `not_isOrliczSumKernel_tilted`,
  `not_isOrliczSumKernel_half_sq_add`.
* `eOrliczSumNorm`, `orliczSumNorm`, `eOrliczSumNorm_lt_top`, `eOrliczSumNorm_lt_top_iff`,
  `eOrliczSumNorm_le_coe_iff`, `eOrliczSumNorm_le_one_iff`, `eOrliczSumNorm_eq_zero_iff`,
  `eOrliczSumNorm_eq_zero_iff_ae_eq_zero`, `eOrliczSumNorm_add_le`, `eOrliczSumNorm_const_smul`,
  `max_eLuxemburgNorm_le_eOrliczSumNorm`, `eOrliczSumNorm_le_mul_max_eLuxemburgNorm`.
* `OrliczSum`, `OrliczSum.instAddCommGroup`, `OrliczSum.instModule`,
  `OrliczSum.instNormedAddCommGroup`, `OrliczSum.instNormedSpace`, `OrliczSum.instCompleteSpace`,
  `OrliczSum.prodEquivL`, `nontrivial_orliczSum_real`.
* `eOrliczSumNorm_abs_add_eq_sum`, `eOrliczSumNorm_abs_add_eq_prod`,
  `orliczSumNorm_abs_add_eq_sum`, `orliczSumNorm_abs_add_eq_prod`,
  `OrliczSum.absAddEquiv`, `OrliczSum.absAddProdEquiv`.
-/

@[expose] public noncomputable section
open Filter Set Topology
open scoped ENNReal NNReal
namespace MeasureTheory

section OrliczSumKernels

/-- A kernel `Γ : ℝ × ℝ → ℝ` is an *Orlicz direct-sum kernel* if it is convex on `ℝ × ℝ`,
continuous, vanishes at `(0, 0)`, is nonnegative everywhere, is coordinate-wise monotone on
`[0, ∞) × [0, ∞)`, and has unit sublevel on `[0, ∞) × [0, ∞)` contained in `[0, 1] × [0, 1]`. -/
def IsOrliczSumKernel (Γ : ℝ × ℝ → ℝ) : Prop :=
  ConvexOn ℝ Set.univ Γ ∧ Continuous Γ ∧ Γ (0, 0) = 0 ∧ (∀ p, 0 ≤ Γ p) ∧
    (∀ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → Γ (x₁, y₁) ≤ Γ (x₂, y₂)) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Γ (x, y) ≤ 1 → x ≤ 1 ∧ y ≤ 1)

/-- Simp/grind characterization of `MeasureTheory.IsOrliczSumKernel`. -/
@[simp, grind =] theorem isOrliczSumKernel_iff {Γ : ℝ × ℝ → ℝ} : IsOrliczSumKernel Γ ↔
    ConvexOn ℝ Set.univ Γ ∧ Continuous Γ ∧ Γ (0, 0) = 0 ∧ (∀ p, 0 ≤ Γ p) ∧
      (∀ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → Γ (x₁, y₁) ≤ Γ (x₂, y₂)) ∧
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Γ (x, y) ≤ 1 → x ≤ 1 ∧ y ≤ 1) := Iff.rfl

/-- Convexity of an Orlicz direct-sum kernel on `ℝ × ℝ`. -/
theorem IsOrliczSumKernel.convexOn {Γ : ℝ × ℝ → ℝ} (hΓ : IsOrliczSumKernel Γ) :
    ConvexOn ℝ Set.univ Γ := hΓ.1

/-- Continuity of an Orlicz direct-sum kernel on `ℝ × ℝ`. -/
@[fun_prop] theorem IsOrliczSumKernel.continuous {Γ : ℝ × ℝ → ℝ} (hΓ : IsOrliczSumKernel Γ) :
    Continuous Γ := hΓ.2.1

/-- An Orlicz direct-sum kernel vanishes at the origin `(0, 0)`. -/
theorem IsOrliczSumKernel.map_zero {Γ : ℝ × ℝ → ℝ} (hΓ : IsOrliczSumKernel Γ) :
    Γ (0, 0) = 0 := hΓ.2.2.1

/-- An Orlicz direct-sum kernel is globally nonnegative on `ℝ × ℝ`. -/
theorem IsOrliczSumKernel.nonneg {Γ : ℝ × ℝ → ℝ} (hΓ : IsOrliczSumKernel Γ) (p : ℝ × ℝ) :
    0 ≤ Γ p := hΓ.2.2.2.1 p

/-- Coordinate-wise monotonicity of an Orlicz direct-sum kernel on `[0, ∞) × [0, ∞)`. -/
theorem IsOrliczSumKernel.mono {Γ : ℝ × ℝ → ℝ} (hΓ : IsOrliczSumKernel Γ) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    Γ (x₁, y₁) ≤ Γ (x₂, y₂) := hΓ.2.2.2.2.1 x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy

/-- Unit sublevel containment in `[0, 1] × [0, 1]` on the nonnegative quadrant. -/
theorem IsOrliczSumKernel.le_one_of_apply_le_one {Γ : ℝ × ℝ → ℝ} (hΓ : IsOrliczSumKernel Γ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : Γ (x, y) ≤ 1) : x ≤ 1 ∧ y ≤ 1 :=
  hΓ.2.2.2.2.2 x y hx hy hxy

/-- Explicit radial scaling bound at `(1, 1)`: with `C = max 1 (Γ (1, 1))`,
`Γ (C⁻¹, C⁻¹) ≤ 1`. -/
theorem IsOrliczSumKernel.apply_inv_max_le_one {Γ : ℝ × ℝ → ℝ} (hΓ : IsOrliczSumKernel Γ) :
    Γ ((max 1 (Γ (1, 1)))⁻¹, (max 1 (Γ (1, 1)))⁻¹) ≤ 1 := by
  set C : ℝ := max 1 (Γ (1, 1))
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hCinv_nn : 0 ≤ C⁻¹ := inv_nonneg.2 hC_pos.le
  have hCinv_le : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC1
  have hc := hΓ.convexOn.2 (mem_univ (1, 1)) (mem_univ (0, 0)) hCinv_nn (sub_nonneg.2 hCinv_le)
    (add_sub_cancel _ _)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
    hΓ.map_zero] at hc
  refine hc.trans ?_
  rw [inv_mul_eq_div]
  exact (div_le_one hC_pos).2 (le_max_right 1 _)

/-- **Geometric sublevel criterion (closed unit ball)**: a convex continuous function
`Γ : ℝ × ℝ → ℝ` with `Γ (0, 0) = 0`, coordinate monotonicity on `[0, ∞)^2`, radial
monotonicity along rays from `0`, and `{p | Γ p ≤ 1} ⊆ Metric.closedBall 0 1` is an
`IsOrliczSumKernel`. -/
theorem isOrliczSumKernel_of_sublevel_closedBall {Γ : ℝ × ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ Γ) (hcont : Continuous Γ) (h0 : Γ (0, 0) = 0)
    (hmono : ∀ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → Γ (x₁, y₁) ≤ Γ (x₂, y₂))
    (hrad : ∀ (p : ℝ × ℝ) {a b : ℝ}, 0 ≤ a → a ≤ b → Γ (a • p) ≤ Γ (b • p))
    (hsub : {p : ℝ × ℝ | Γ p ≤ 1} ⊆ Metric.closedBall (0 : ℝ × ℝ) 1) :
    IsOrliczSumKernel Γ := by
  refine ⟨hconv, hcont, h0, fun p ↦ ?_, hmono, fun x y _ _ hxy ↦ ?_⟩
  · simpa [Prod.zero_eq_mk, h0] using hrad p le_rfl zero_le_one
  · have hmem : (x, y) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := hsub hxy
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs] at hmem
    exact ⟨(le_abs_self x).trans (le_trans (le_max_left _ _) hmem),
      (le_abs_self y).trans (le_trans (le_max_right _ _) hmem)⟩

/-- **Geometric sublevel criterion (Euclidean unit disk)**: a convex continuous function
`Γ : ℝ × ℝ → ℝ` with `Γ (0, 0) = 0`, coordinate monotonicity on `[0, ∞)^2`, radial
monotonicity along rays from `0`, and `{p | Γ p ≤ 1} ⊆ {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}` is an
`IsOrliczSumKernel`. -/
theorem isOrliczSumKernel_of_sublevel_euclidean {Γ : ℝ × ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ Γ) (hcont : Continuous Γ) (h0 : Γ (0, 0) = 0)
    (hmono : ∀ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → Γ (x₁, y₁) ≤ Γ (x₂, y₂))
    (hrad : ∀ (p : ℝ × ℝ) {a b : ℝ}, 0 ≤ a → a ≤ b → Γ (a • p) ≤ Γ (b • p))
    (hsub : {p : ℝ × ℝ | Γ p ≤ 1} ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}) :
    IsOrliczSumKernel Γ := by
  refine isOrliczSumKernel_of_sublevel_closedBall hconv hcont h0 hmono hrad fun p hp ↦ ?_
  have hp2 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hsub hp
  have hx : |p.1| ≤ 1 := abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2]) zero_le_one)
  have hy : |p.2| ≤ 1 := abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.1]) zero_le_one)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le hx hy

/-- **Positive witness (`ℓ¹` kernel)**: `(x, y) ↦ |x| + |y|` is an `IsOrliczSumKernel`. -/
theorem isOrliczSumKernel_abs_add : IsOrliczSumKernel (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) := by
  refine ⟨⟨convex_univ, fun p _ q _ a b ha hb _ ↦ ?_⟩, by fun_prop, by simp,
    fun p ↦ by positivity, fun x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy ↦ ?_, fun x y hx hy hle ↦ ?_⟩
  · simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    calc |a * p.1 + b * q.1| + |a * p.2 + b * q.2|
        ≤ (|a * p.1| + |b * q.1|) + (|a * p.2| + |b * q.2|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = a * (|p.1| + |p.2|) + b * (|q.1| + |q.2|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
  · dsimp only
    rw [abs_of_nonneg hx₁, abs_of_nonneg hy₁, abs_of_nonneg (hx₁.trans hx),
      abs_of_nonneg (hy₁.trans hy)]
    linarith
  · dsimp only at hle
    rw [abs_of_nonneg hx, abs_of_nonneg hy] at hle
    exact ⟨by linarith, by linarith⟩

/-- `Fact` instance registering that `(x, y) ↦ |x| + |y|` is an Orlicz direct-sum kernel. -/
instance fact_isOrliczSumKernel_abs_add :
    Fact (IsOrliczSumKernel (fun p : ℝ × ℝ ↦ |p.1| + |p.2|)) :=
  ⟨isOrliczSumKernel_abs_add⟩

/-- **Positive witness (`ℓ^∞` kernel)**: `(x, y) ↦ max |x| |y|` is an `IsOrliczSumKernel`. -/
theorem isOrliczSumKernel_max_abs : IsOrliczSumKernel (fun p : ℝ × ℝ ↦ max |p.1| |p.2|) := by
  refine isOrliczSumKernel_of_sublevel_closedBall ⟨convex_univ, fun p _ q _ a b ha hb _ ↦ ?_⟩
    (by fun_prop) (by simp) (fun x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy ↦ ?_) (fun p a b ha hab ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    refine max_le ?_ ?_
    · calc |a * p.1 + b * q.1| ≤ a * |p.1| + b * |q.1| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * p.1) (b * q.1)
        _ ≤ a * max |p.1| |p.2| + b * max |q.1| |q.2| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · calc |a * p.2 + b * q.2| ≤ a * |p.2| + b * |q.2| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * p.2) (b * q.2)
        _ ≤ a * max |p.1| |p.2| + b * max |q.1| |q.2| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  · dsimp only
    rw [abs_of_nonneg hx₁, abs_of_nonneg hy₁, abs_of_nonneg (hx₁.trans hx),
      abs_of_nonneg (hy₁.trans hy)]
    exact max_le_max hx hy
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg (ha.trans hab)]
    rw [← mul_max_of_nonneg _ _ ha, ← mul_max_of_nonneg _ _ (ha.trans hab)]
    exact mul_le_mul_of_nonneg_right hab (le_max_of_le_left (abs_nonneg _))
  · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hp

/-- `Fact` instance registering that `(x, y) ↦ max |x| |y|` is an Orlicz direct-sum kernel. -/
instance fact_isOrliczSumKernel_max_abs :
    Fact (IsOrliczSumKernel (fun p : ℝ × ℝ ↦ max |p.1| |p.2|)) :=
  ⟨isOrliczSumKernel_max_abs⟩

/-- **Positive witness (smooth Euclidean kernel)**: `(x, y) ↦ x^2 + y^2` is an
`IsOrliczSumKernel`. -/
theorem isOrliczSumKernel_sq_add : IsOrliczSumKernel (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) := by
  refine isOrliczSumKernel_of_sublevel_euclidean ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    (by fun_prop) (by simp) (fun x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy ↦ ?_) (fun p a b ha hab ↦ ?_)
    (fun _ hp ↦ hp)
  · dsimp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    have h1 : (a * p.1 + b * q.1) ^ 2 ≤ a * p.1 ^ 2 + b * q.1 ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.1 - q.1))]
    have h2 : (a * p.2 + b * q.2) ^ 2 ≤ a * p.2 ^ 2 + b * q.2 ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.2 - q.2))]
    linarith
  · dsimp only
    nlinarith
  · dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [sq_nonneg p.1, sq_nonneg p.2,
      mul_nonneg (add_nonneg ha (ha.trans hab)) (sub_nonneg.2 hab)]

/-- `Fact` instance registering that `(x, y) ↦ x^2 + y^2` is an Orlicz direct-sum kernel. -/
instance fact_isOrliczSumKernel_sq_add :
    Fact (IsOrliczSumKernel (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)) :=
  ⟨isOrliczSumKernel_sq_add⟩

/-- **Negative witness (monotonicity failure)**: the tilted convex gauge
`(x, y) ↦ 3 * (|x - 2 * y| + |y|)` fails `IsOrliczSumKernel` because it violates coordinate
monotonicity on `[0, ∞) × [0, ∞)` (`Γ (0, 1) = 9 > 3 = Γ (2, 1)`). -/
theorem not_isOrliczSumKernel_tilted :
    ¬ IsOrliczSumKernel (fun p : ℝ × ℝ ↦ 3 * (|p.1 - 2 * p.2| + |p.2|)) := by
  intro h
  have hle := h.mono (x₁ := 0) (x₂ := 2) (y₁ := 1) (y₂ := 1)
    le_rfl (by norm_num) zero_le_one le_rfl
  norm_num at hle

/-- **Negative witness (unit-sublevel failure)**: the rescaled quadratic gauge
`(x, y) ↦ (x^2 + y^2) / 2` satisfies convexity, continuity, vanishing at `(0, 0)`, and
quadrant monotonicity, yet fails `IsOrliczSumKernel` at `(6 / 5, 0)` since `Γ (6 / 5, 0) ≤ 1`
while `6 / 5 > 1`. -/
theorem not_isOrliczSumKernel_half_sq_add :
    ¬ IsOrliczSumKernel (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) / 2) := by
  intro h
  have hle := h.le_one_of_apply_le_one (x := 6 / 5) (y := 0) (by norm_num) le_rfl (by norm_num)
  norm_num at hle

end OrliczSumKernels

section OrliczSumNorm

/-- Extended Orlicz direct-sum seminorm `eOrliczSumNorm Φ Γ μ f g : ℝ≥0∞`, defined as the infimum
of positive scales `c : ℝ≥0` at which both modulars `I_f(c)` and `I_g(c)` are finite and satisfy
`Γ ((I_f c).toReal, (I_g c).toReal) ≤ 1`. -/
def eOrliczSumNorm (Φ : ℝ → ℝ) (Γ : ℝ × ℝ → ℝ) {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] (μ : Measure α) (f g : α → E) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c)
    (_ : (∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ < ∞) ∧
      (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ < ∞) ∧
      Γ ((∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ).toReal,
         (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ).toReal) ≤ 1), (c : ℝ≥0∞)

/-- Real-valued Orlicz direct-sum seminorm `(eOrliczSumNorm Φ Γ μ f g).toReal`. -/
def orliczSumNorm (Φ : ℝ → ℝ) (Γ : ℝ × ℝ → ℝ) {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] (μ : Measure α) (f g : α → E) : ℝ :=
  (eOrliczSumNorm Φ Γ μ f g).toReal

variable {α 𝕜 E E₁ E₂ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- Definitional unfolding of `MeasureTheory.eOrliczSumNorm`. -/
theorem eOrliczSumNorm_def (Φ : ℝ → ℝ) (Γ : ℝ × ℝ → ℝ) (μ : Measure α) (f g : α → E) :
    eOrliczSumNorm Φ Γ μ f g =
      ⨅ (c : ℝ≥0) (_ : 0 < c)
        (_ : (∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ < ∞) ∧
          (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ < ∞) ∧
          Γ ((∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ).toReal,
             (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ).toReal) ≤ 1), (c : ℝ≥0∞) := rfl

/-- Definitional unfolding of `MeasureTheory.orliczSumNorm`. -/
theorem orliczSumNorm_def (Φ : ℝ → ℝ) (Γ : ℝ × ℝ → ℝ) (μ : Measure α) (f g : α → E) :
    orliczSumNorm Φ Γ μ f g = (eOrliczSumNorm Φ Γ μ f g).toReal := rfl

/-- Nonnegativity of `MeasureTheory.orliczSumNorm`. -/
theorem orliczSumNorm_nonneg (Φ : ℝ → ℝ) (Γ : ℝ × ℝ → ℝ) (μ : Measure α) (f g : α → E) :
    0 ≤ orliczSumNorm Φ Γ μ f g := ENNReal.toReal_nonneg

/-- `eOrliczSumNorm` vanishes on `(0, 0)` whenever `Φ 0 = 0` and `Γ (0, 0) ≤ 1`. -/
@[simp, grind =] theorem eOrliczSumNorm_zero_of_map_zero {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ}
    (hΦ0 : Φ 0 = 0) (hΓ0 : Γ (0, 0) ≤ 1) (μ : Measure α) :
    eOrliczSumNorm Φ Γ μ (0 : α → E) (0 : α → E) = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ by
    rw [zero_add, eOrliczSumNorm_def]
    refine iInf₂_le_of_le c hc (iInf_le _ ?_)
    simp [toYoungFunction_apply, hΦ0, hΓ0]

/-- `orliczSumNorm` vanishes on `(0, 0)` whenever `Φ 0 = 0` and `Γ (0, 0) ≤ 1`. -/
@[simp, grind =] theorem orliczSumNorm_zero_of_map_zero {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ}
    (hΦ0 : Φ 0 = 0) (hΓ0 : Γ (0, 0) ≤ 1) (μ : Measure α) :
    orliczSumNorm Φ Γ μ (0 : α → E) (0 : α → E) = 0 := by
  simp [orliczSumNorm_def, eOrliczSumNorm_zero_of_map_zero hΦ0 hΓ0]

/-- `eOrliczSumNorm` vanishes identically on the zero measure when `Γ (0, 0) ≤ 1`. -/
@[simp] theorem eOrliczSumNorm_zero_measure (Φ : ℝ → ℝ) {Γ : ℝ × ℝ → ℝ} (hΓ0 : Γ (0, 0) ≤ 1)
    (f g : α → E) : eOrliczSumNorm Φ Γ (0 : Measure α) f g = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ by
    rw [zero_add, eOrliczSumNorm_def]
    refine iInf₂_le_of_le c hc (iInf_le _ ?_)
    simp [hΓ0]

/-- `orliczSumNorm` vanishes identically on the zero measure when `Γ (0, 0) ≤ 1`. -/
@[simp] theorem orliczSumNorm_zero_measure (Φ : ℝ → ℝ) {Γ : ℝ × ℝ → ℝ} (hΓ0 : Γ (0, 0) ≤ 1)
    (f g : α → E) : orliczSumNorm Φ Γ (0 : Measure α) f g = 0 := by
  simp [orliczSumNorm_def, eOrliczSumNorm_zero_measure Φ hΓ0]

/-- Negation invariance of `MeasureTheory.eOrliczSumNorm`. -/
@[simp, grind =] theorem eOrliczSumNorm_neg (Φ : ℝ → ℝ) (Γ : ℝ × ℝ → ℝ) (μ : Measure α)
    (f g : α → E) : eOrliczSumNorm Φ Γ μ (-f) (-g) = eOrliczSumNorm Φ Γ μ f g := by
  simp [eOrliczSumNorm_def]

/-- Negation invariance of `MeasureTheory.orliczSumNorm`. -/
@[simp, grind =] theorem orliczSumNorm_neg (Φ : ℝ → ℝ) (Γ : ℝ × ℝ → ℝ) (μ : Measure α)
    (f g : α → E) : orliczSumNorm Φ Γ μ (-f) (-g) = orliczSumNorm Φ Γ μ f g := by
  simp [orliczSumNorm_def]

/-- Almost-everywhere `nnnorm` congruence invariance of `MeasureTheory.eOrliczSumNorm`. -/
theorem eOrliczSumNorm_congr_nnnorm_ae {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} {μ : Measure α}
    {f₁ g₁ : α → E₁} {f₂ g₂ : α → E₂}
    (hf : ∀ᵐ x ∂μ, ‖f₁ x‖₊ = ‖f₂ x‖₊) (hg : ∀ᵐ x ∂μ, ‖g₁ x‖₊ = ‖g₂ x‖₊) :
    eOrliczSumNorm Φ Γ μ f₁ g₁ = eOrliczSumNorm Φ Γ μ f₂ g₂ := by
  have hint_f : ∀ c : ℝ≥0,
      ∫⁻ x, toYoungFunction Φ (‖f₁ x‖₊ / c) ∂μ =
        ∫⁻ x, toYoungFunction Φ (‖f₂ x‖₊ / c) ∂μ := fun c ↦
    lintegral_congr_ae (hf.mono fun _ hx ↦ congrArg (fun u ↦ toYoungFunction Φ (u / c)) hx)
  have hint_g : ∀ c : ℝ≥0,
      ∫⁻ x, toYoungFunction Φ (‖g₁ x‖₊ / c) ∂μ =
        ∫⁻ x, toYoungFunction Φ (‖g₂ x‖₊ / c) ∂μ := fun c ↦
    lintegral_congr_ae (hg.mono fun _ hx ↦ congrArg (fun u ↦ toYoungFunction Φ (u / c)) hx)
  simp_rw [eOrliczSumNorm_def, hint_f, hint_g]

/-- Almost-everywhere congruence invariance of `MeasureTheory.eOrliczSumNorm`. -/
theorem eOrliczSumNorm_congr_ae {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} {μ : Measure α}
    {f₁ f₂ g₁ g₂ : α → E} (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) :
    eOrliczSumNorm Φ Γ μ f₁ g₁ = eOrliczSumNorm Φ Γ μ f₂ g₂ :=
  eOrliczSumNorm_congr_nnnorm_ae (hf.mono fun _ hx ↦ by rw [hx])
    (hg.mono fun _ hx ↦ by rw [hx])

/-- Almost-everywhere congruence invariance of `MeasureTheory.orliczSumNorm`. -/
theorem orliczSumNorm_congr_ae {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} {μ : Measure α}
    {f₁ f₂ g₁ g₂ : α → E} (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) :
    orliczSumNorm Φ Γ μ f₁ g₁ = orliczSumNorm Φ Γ μ f₂ g₂ := by
  rw [orliczSumNorm_def, orliczSumNorm_def, eOrliczSumNorm_congr_ae hf hg]

/-- Almost-everywhere monotonicity of `MeasureTheory.eOrliczSumNorm`. -/
theorem eOrliczSumNorm_mono_ae {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) {μ : Measure α} {f₁ g₁ : α → E₁} {f₂ g₂ : α → E₂}
    (hf : ∀ᵐ x ∂μ, ‖f₁ x‖₊ ≤ ‖f₂ x‖₊) (hg : ∀ᵐ x ∂μ, ‖g₁ x‖₊ ≤ ‖g₂ x‖₊) :
    eOrliczSumNorm Φ Γ μ f₁ g₁ ≤ eOrliczSumNorm Φ Γ μ f₂ g₂ := by
  rw [eOrliczSumNorm_def, eOrliczSumNorm_def]
  refine le_iInf₂ fun c hc ↦ le_iInf fun ⟨hf₂_top, hg₂_top, hΓ₂⟩ ↦ ?_
  have hf_le : ∫⁻ x, toYoungFunction Φ (‖f₁ x‖₊ / c) ∂μ ≤
      ∫⁻ x, toYoungFunction Φ (‖f₂ x‖₊ / c) ∂μ :=
    lintegral_mono_ae (hf.mono fun _ hx ↦ hΦ.isYoungFunction.monotone
      (div_le_div_of_nonneg_right hx zero_le))
  have hg_le : ∫⁻ x, toYoungFunction Φ (‖g₁ x‖₊ / c) ∂μ ≤
      ∫⁻ x, toYoungFunction Φ (‖g₂ x‖₊ / c) ∂μ :=
    lintegral_mono_ae (hg.mono fun _ hx ↦ hΦ.isYoungFunction.monotone
      (div_le_div_of_nonneg_right hx zero_le))
  have hf₁_top := hf_le.trans_lt hf₂_top
  have hg₁_top := hg_le.trans_lt hg₂_top
  refine iInf₂_le_of_le c hc (iInf_le _ ⟨hf₁_top, hg₁_top, ?_⟩)
  exact (hΓ.mono ENNReal.toReal_nonneg (ENNReal.toReal_mono hf₂_top.ne hf_le)
    ENNReal.toReal_nonneg (ENNReal.toReal_mono hg₂_top.ne hg_le)).trans hΓ₂

/-- Lower comparison on the first coordinate: `eLuxemburgNorm (toYoungFunction Φ) f μ ≤
eOrliczSumNorm Φ Γ μ f g`. -/
theorem eLuxemburgNorm_fst_le_eOrliczSumNorm (Φ : ℝ → ℝ) {Γ : ℝ × ℝ → ℝ}
    (hΓ : IsOrliczSumKernel Γ) (μ : Measure α) (f g : α → E) :
    eLuxemburgNorm (toYoungFunction Φ) f μ ≤ eOrliczSumNorm Φ Γ μ f g := by
  rw [eLuxemburgNorm_def, eOrliczSumNorm_def]
  refine le_iInf₂ fun c hc ↦ le_iInf fun ⟨hf_top, _, hΓc⟩ ↦ iInf₂_le_of_le c hc (iInf_le _ ?_)
  have h1 := (hΓ.le_one_of_apply_le_one ENNReal.toReal_nonneg ENNReal.toReal_nonneg hΓc).1
  exact (ENNReal.ofReal_toReal hf_top.ne).symm.trans_le
    ((ENNReal.ofReal_le_ofReal h1).trans_eq ENNReal.ofReal_one)

/-- Lower comparison on the second coordinate: `eLuxemburgNorm (toYoungFunction Φ) g μ ≤
eOrliczSumNorm Φ Γ μ f g`. -/
theorem eLuxemburgNorm_snd_le_eOrliczSumNorm (Φ : ℝ → ℝ) {Γ : ℝ × ℝ → ℝ}
    (hΓ : IsOrliczSumKernel Γ) (μ : Measure α) (f g : α → E) :
    eLuxemburgNorm (toYoungFunction Φ) g μ ≤ eOrliczSumNorm Φ Γ μ f g := by
  rw [eLuxemburgNorm_def, eOrliczSumNorm_def]
  refine le_iInf₂ fun c hc ↦ le_iInf fun ⟨_, hg_top, hΓc⟩ ↦ iInf₂_le_of_le c hc (iInf_le _ ?_)
  have h2 := (hΓ.le_one_of_apply_le_one ENNReal.toReal_nonneg ENNReal.toReal_nonneg hΓc).2
  exact (ENNReal.ofReal_toReal hg_top.ne).symm.trans_le
    ((ENNReal.ofReal_le_ofReal h2).trans_eq ENNReal.ofReal_one)

/-- Componentwise lower bound: `max (eLuxemburgNorm f) (eLuxemburgNorm g) ≤ eOrliczSumNorm`. -/
theorem max_eLuxemburgNorm_le_eOrliczSumNorm (Φ : ℝ → ℝ) {Γ : ℝ × ℝ → ℝ}
    (hΓ : IsOrliczSumKernel Γ) (μ : Measure α) (f g : α → E) :
    max (eLuxemburgNorm (toYoungFunction Φ) f μ) (eLuxemburgNorm (toYoungFunction Φ) g μ) ≤
      eOrliczSumNorm Φ Γ μ f g :=
  max_le (eLuxemburgNorm_fst_le_eOrliczSumNorm Φ hΓ μ f g)
    (eLuxemburgNorm_snd_le_eOrliczSumNorm Φ hΓ μ f g)

private lemma lintegral_div_mul_inv_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {μ : Measure α}
    {f : α → E} {c₀ K : ℝ≥0} (hK1 : 1 ≤ K)
    (hint : ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c₀) ∂μ ≤ 1) :
    ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / (K * c₀)) ∂μ ≤ ((K⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hpt : ∀ x, toYoungFunction Φ (‖f x‖₊ / (K * c₀)) ≤
      ((K⁻¹ : ℝ≥0) : ℝ≥0∞) * toYoungFunction Φ (‖f x‖₊ / c₀) := fun x ↦ by
    have hdiv : ‖f x‖₊ / (K * c₀) = K⁻¹ * (‖f x‖₊ / c₀) := by
      calc ‖f x‖₊ / (K * c₀) = (‖f x‖₊ / c₀) / K := div_mul_eq_div_div_swap _ _ _
        _ = K⁻¹ * (‖f x‖₊ / c₀) := by rw [div_eq_inv_mul]
    rw [hdiv]
    exact hΦ.isYoungFunction.map_mul_le (inv_le_one_of_one_le₀ hK1) _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact (mul_le_mul_of_nonneg_left hint zero_le).trans_eq (mul_one _)

/-- **Upper comparison with the product Luxemburg seminorm**: with `C = max 1 (Γ (1, 1))`,
`eOrliczSumNorm Φ Γ μ f g ≤ ENNReal.ofReal C * max (eLuxemburgNorm f) (eLuxemburgNorm g)`. -/
theorem eOrliczSumNorm_le_mul_max_eLuxemburgNorm {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ}
    (hΦ : IsNFunction Φ) (hΓ : IsOrliczSumKernel Γ) (μ : Measure α) (f g : α → E) :
    eOrliczSumNorm Φ Γ μ f g ≤
      ENNReal.ofReal (max 1 (Γ (1, 1))) *
        max (eLuxemburgNorm (toYoungFunction Φ) f μ) (eLuxemburgNorm (toYoungFunction Φ) g μ) := by
  let Cnn : ℝ≥0 := ⟨max 1 (Γ (1, 1)), by positivity⟩
  have hC1 : (1 : ℝ≥0) ≤ Cnn := NNReal.coe_le_coe.1 (le_max_left 1 _)
  have hC_pos : 0 < Cnn := lt_of_lt_of_le zero_lt_one hC1
  have hC_eq : ENNReal.ofReal (max 1 (Γ (1, 1))) = (Cnn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
  rw [hC_eq]
  set M := max (eLuxemburgNorm (toYoungFunction Φ) f μ) (eLuxemburgNorm (toYoungFunction Φ) g μ)
  rcases eq_or_ne M ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hC_pos.ne')]; exact le_top
  have hstep : ∀ r : ℝ≥0, M < (r : ℝ≥0∞) → eOrliczSumNorm Φ Γ μ f g ≤ (Cnn * r : ℝ≥0∞) := by
    intro r hr
    have hrf : eLuxemburgNorm (toYoungFunction Φ) f μ < (r : ℝ≥0∞) := (le_max_left _ _).trans_lt hr
    have hrg : eLuxemburgNorm (toYoungFunction Φ) g μ < (r : ℝ≥0∞) := (le_max_right _ _).trans_lt hr
    rw [eLuxemburgNorm_def, iInf_lt_iff] at hrf hrg
    obtain ⟨a, ha⟩ := hrf; rw [iInf_lt_iff] at ha; obtain ⟨ha0, ha⟩ := ha
    rw [iInf_lt_iff] at ha; obtain ⟨hint_a, har⟩ := ha
    obtain ⟨b, hb⟩ := hrg; rw [iInf_lt_iff] at hb; obtain ⟨hb0, hb⟩ := hb
    rw [iInf_lt_iff] at hb; obtain ⟨hint_b, hbr⟩ := hb
    let c₀ : ℝ≥0 := max a b
    have hc₀_pos : 0 < c₀ := lt_of_lt_of_le ha0 (le_max_left a b)
    have hc₀_le : c₀ ≤ r := ENNReal.coe_le_coe.1 (max_le har.le hbr.le)
    have hint_f0 : ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c₀) ∂μ ≤ 1 :=
      (lintegral_mono fun x ↦ hΦ.isYoungFunction.monotone
        (div_le_div_of_nonneg_left zero_le ha0 (le_max_left a b))).trans hint_a
    have hint_g0 : ∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c₀) ∂μ ≤ 1 :=
      (lintegral_mono fun x ↦ hΦ.isYoungFunction.monotone
        (div_le_div_of_nonneg_left zero_le hb0 (le_max_right a b))).trans hint_b
    have hIf : ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / (Cnn * c₀)) ∂μ ≤ ((Cnn⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      lintegral_div_mul_inv_le hΦ hC1 hint_f0
    have hIg : ∫⁻ x, toYoungFunction Φ (‖g x‖₊ / (Cnn * c₀)) ∂μ ≤ ((Cnn⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      lintegral_div_mul_inv_le hΦ hC1 hint_g0
    have hIf_top : ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / (Cnn * c₀)) ∂μ < ∞ :=
      hIf.trans_lt (ENNReal.coe_lt_top (r := Cnn⁻¹))
    have hIg_top : ∫⁻ x, toYoungFunction Φ (‖g x‖₊ / (Cnn * c₀)) ∂μ < ∞ :=
      hIg.trans_lt (ENNReal.coe_lt_top (r := Cnn⁻¹))
    have hIf_real : (∫⁻ x, toYoungFunction Φ (‖f x‖₊ / (Cnn * c₀)) ∂μ).toReal ≤ (Cnn : ℝ)⁻¹ := by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hIf
    have hIg_real : (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / (Cnn * c₀)) ∂μ).toReal ≤ (Cnn : ℝ)⁻¹ := by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hIg
    have hΓ_le : Γ ((∫⁻ x, toYoungFunction Φ (‖f x‖₊ / (Cnn * c₀)) ∂μ).toReal,
        (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / (Cnn * c₀)) ∂μ).toReal) ≤ 1 :=
      (hΓ.mono ENNReal.toReal_nonneg hIf_real ENNReal.toReal_nonneg hIg_real).trans
        hΓ.apply_inv_max_le_one
    rw [eOrliczSumNorm_def]
    refine (iInf₂_le_of_le (Cnn * c₀) (mul_pos hC_pos hc₀_pos)
      (iInf_le _ ⟨hIf_top, hIg_top, hΓ_le⟩)).trans ?_
    rw [ENNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.2 hc₀_le) zero_le
  lift M to ℝ≥0 using hfin with m hm
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have h1 := hstep (m + ε / Cnn) (hm ▸ ENNReal.coe_lt_coe.2
    (lt_add_of_pos_right m (div_pos hε hC_pos)))
  refine h1.trans_eq ?_
  rw [← ENNReal.coe_mul, mul_add, mul_div_cancel₀ _ hC_pos.ne', ENNReal.coe_add, ENNReal.coe_mul]

/-- Finiteness characterization: `eOrliczSumNorm Φ Γ μ f g < ∞` iff both `f` and `g` have finite
Luxemburg seminorms. -/
theorem eOrliczSumNorm_lt_top_iff {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) (μ : Measure α) (f g : α → E) :
    eOrliczSumNorm Φ Γ μ f g < ∞ ↔
      eLuxemburgNorm (toYoungFunction Φ) f μ < ∞ ∧
        eLuxemburgNorm (toYoungFunction Φ) g μ < ∞ :=
  ⟨fun h ↦ ⟨(eLuxemburgNorm_fst_le_eOrliczSumNorm Φ hΓ μ f g).trans_lt h,
      (eLuxemburgNorm_snd_le_eOrliczSumNorm Φ hΓ μ f g).trans_lt h⟩,
    fun ⟨hf, hg⟩ ↦ (eOrliczSumNorm_le_mul_max_eLuxemburgNorm hΦ hΓ μ f g).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (max_lt hf hg))⟩

/-- Finiteness of `eOrliczSumNorm Φ Γ μ f g` for functions in `MemOrlicz`. -/
theorem eOrliczSumNorm_lt_top {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) {μ : Measure α} {f g : α → E}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) (hg : MemOrlicz (toYoungFunction Φ) g μ) :
    eOrliczSumNorm Φ Γ μ f g < ∞ :=
  (eOrliczSumNorm_lt_top_iff hΦ hΓ μ f g).2
    ⟨hf.eLuxemburgNorm_lt_top, hg.eLuxemburgNorm_lt_top⟩

omit [MeasurableSpace α] in
private lemma monotone_toYoungFunction_div {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {cSeq : ℕ → ℝ≥0} (hc_mono : Antitone cSeq) (hc_pos : ∀ n, 0 < cSeq n) (f : α → E) (x : α) :
    Monotone (fun n ↦ toYoungFunction Φ (‖f x‖₊ / cSeq n)) := fun _ n hmn ↦
  hΦ.isYoungFunction.monotone (div_le_div_of_nonneg_left zero_le (hc_pos n) (hc_mono hmn))

omit [MeasurableSpace α] in
private lemma antitone_add_one_div_succ (c : ℝ≥0) :
    Antitone (fun n : ℕ ↦ c * (1 + 1 / ((n : ℝ≥0) + 1))) := fun m n hmn ↦ by
  dsimp only
  gcongr

omit [MeasurableSpace α] in
private lemma iSup_toYoungFunction_div {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {c : ℝ≥0} (hc : 0 < c)
    (f : α → E) (x : α) :
    (⨆ n : ℕ, toYoungFunction Φ (‖f x‖₊ / (c * (1 + 1 / ((n : ℝ≥0) + 1))))) =
      toYoungFunction Φ (‖f x‖₊ / c) := by
  let cSeq : ℕ → ℝ≥0 := fun n ↦ c * (1 + 1 / ((n : ℝ≥0) + 1))
  have hc_lt : ∀ n, c < cSeq n := fun n ↦ lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1
    (one_div_pos.2 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)))
  have hc_ant : Antitone cSeq := antitone_add_one_div_succ c
  have htend_1 : Tendsto (fun n : ℕ ↦ c * (1 + 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (c * (1 + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
  have htend_c : Tendsto cSeq atTop (𝓝 c) := by simpa [cSeq] using htend_1
  have htend_val : Tendsto (fun n ↦ toYoungFunction Φ (‖f x‖₊ / cSeq n)) atTop
      (𝓝 (toYoungFunction Φ (‖f x‖₊ / c))) := by
    simp only [toYoungFunction_apply]
    exact ((ENNReal.continuous_ofReal.comp
      (hΦ.continuous.comp NNReal.continuous_coe)).tendsto (‖f x‖₊ / c)).comp
      (tendsto_const_nhds.div htend_c hc.ne')
  exact tendsto_nhds_unique (tendsto_atTop_ciSup
    (monotone_toYoungFunction_div hΦ hc_ant (fun n ↦ hc.trans (hc_lt n)) f x)
    ⟨toYoungFunction Φ (‖f x‖₊ / c), by
      rintro _ ⟨n, rfl⟩
      exact hΦ.isYoungFunction.monotone (div_le_div_of_nonneg_left zero_le hc (hc_lt n).le)⟩)
    htend_val

/-- **Threshold attainment**: for `AEStronglyMeasurable` functions `f, g` and `0 < c`,
`eOrliczSumNorm Φ Γ μ f g ≤ c` iff both modulars at scale `c` are finite and satisfy
`Γ ((I_f c).toReal, (I_g c).toReal) ≤ 1`. -/
theorem eOrliczSumNorm_le_coe_iff {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) {μ : Measure α} {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {c : ℝ≥0} (hc : 0 < c) :
    eOrliczSumNorm Φ Γ μ f g ≤ (c : ℝ≥0∞) ↔
      (∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ < ∞) ∧
      (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ < ∞) ∧
      Γ ((∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ).toReal,
         (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ).toReal) ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hcond ↦ by
    rw [eOrliczSumNorm_def]; exact iInf₂_le_of_le c hc (iInf_le _ hcond)⟩
  let cSeq : ℕ → ℝ≥0 := fun n ↦ c * (1 + 1 / ((n : ℝ≥0) + 1))
  have hc_lt : ∀ n, c < cSeq n := fun n ↦ lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1
    (one_div_pos.2 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)))
  have hc_pos : ∀ n, 0 < cSeq n := fun n ↦ hc.trans (hc_lt n)
  have hc_ant : Antitone cSeq := antitone_add_one_div_succ c
  have hseq_cond : ∀ n,
      (∫⁻ x, toYoungFunction Φ (‖f x‖₊ / cSeq n) ∂μ ≤ 1) ∧
      (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / cSeq n) ∂μ ≤ 1) ∧
      Γ ((∫⁻ x, toYoungFunction Φ (‖f x‖₊ / cSeq n) ∂μ).toReal,
         (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / cSeq n) ∂μ).toReal) ≤ 1 := by
    intro n
    have hlt := hle.trans_lt (ENNReal.coe_lt_coe.2 (hc_lt n))
    rw [eOrliczSumNorm_def, iInf_lt_iff] at hlt
    obtain ⟨d, hd⟩ := hlt; rw [iInf_lt_iff] at hd; obtain ⟨hd0, hd⟩ := hd
    rw [iInf_lt_iff] at hd; obtain ⟨⟨hd_ft, hd_gt, hd_Γ⟩, hdc⟩ := hd
    have hdc_le : d ≤ cSeq n := ENNReal.coe_le_coe.1 hdc.le
    have hmf_le : ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / cSeq n) ∂μ ≤
        ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / d) ∂μ :=
      lintegral_mono fun x ↦
        hΦ.isYoungFunction.monotone (div_le_div_of_nonneg_left zero_le hd0 hdc_le)
    have hmg_le : ∫⁻ x, toYoungFunction Φ (‖g x‖₊ / cSeq n) ∂μ ≤
        ∫⁻ x, toYoungFunction Φ (‖g x‖₊ / d) ∂μ :=
      lintegral_mono fun x ↦
        hΦ.isYoungFunction.monotone (div_le_div_of_nonneg_left zero_le hd0 hdc_le)
    have hΓ_n : Γ ((∫⁻ x, toYoungFunction Φ (‖f x‖₊ / cSeq n) ∂μ).toReal,
        (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / cSeq n) ∂μ).toReal) ≤ 1 :=
      (hΓ.mono ENNReal.toReal_nonneg (ENNReal.toReal_mono hd_ft.ne hmf_le)
        ENNReal.toReal_nonneg (ENNReal.toReal_mono hd_gt.ne hmg_le)).trans hd_Γ
    have h1 := hΓ.le_one_of_apply_le_one ENNReal.toReal_nonneg ENNReal.toReal_nonneg hΓ_n
    refine ⟨?_, ?_, hΓ_n⟩
    · exact (ENNReal.ofReal_toReal (hmf_le.trans_lt hd_ft).ne).symm.trans_le
        ((ENNReal.ofReal_le_ofReal h1.1).trans_eq ENNReal.ofReal_one)
    · exact (ENNReal.ofReal_toReal (hmg_le.trans_lt hd_gt).ne).symm.trans_le
        ((ENNReal.ofReal_le_ofReal h1.2).trans_eq ENNReal.ofReal_one)
  have hm_f : ∀ n, AEMeasurable (fun x ↦ toYoungFunction Φ (‖f x‖₊ / cSeq n)) μ := fun n ↦
    hΦ.isYoungFunction.measurable.comp_aemeasurable (hf.nnNorm.aemeasurable.div_const (cSeq n))
  have hm_g : ∀ n, AEMeasurable (fun x ↦ toYoungFunction Φ (‖g x‖₊ / cSeq n)) μ := fun n ↦
    hΦ.isYoungFunction.measurable.comp_aemeasurable (hg.nnNorm.aemeasurable.div_const (cSeq n))
  have hmct_f := lintegral_iSup' hm_f
    (Eventually.of_forall (monotone_toYoungFunction_div hΦ hc_ant hc_pos f))
  have hmct_g := lintegral_iSup' hm_g
    (Eventually.of_forall (monotone_toYoungFunction_div hΦ hc_ant hc_pos g))
  dsimp only [cSeq] at hmct_f hmct_g
  simp_rw [iSup_toYoungFunction_div hΦ hc f] at hmct_f
  simp_rw [iSup_toYoungFunction_div hΦ hc g] at hmct_g
  have hIf_le1 : ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ ≤ 1 :=
    hmct_f ▸ iSup_le fun n ↦ (hseq_cond n).1
  have hIg_le1 : ∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ ≤ 1 :=
    hmct_g ▸ iSup_le fun n ↦ (hseq_cond n).2.1
  have hIf_top := hIf_le1.trans_lt ENNReal.one_lt_top
  have hIg_top := hIg_le1.trans_lt ENNReal.one_lt_top
  refine ⟨hIf_top, hIg_top, ?_⟩
  have hmono_If : Monotone fun n ↦ ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / cSeq n) ∂μ := fun m n hmn ↦
    lintegral_mono fun x ↦ monotone_toYoungFunction_div hΦ hc_ant hc_pos f x hmn
  have hmono_Ig : Monotone fun n ↦ ∫⁻ x, toYoungFunction Φ (‖g x‖₊ / cSeq n) ∂μ := fun m n hmn ↦
    lintegral_mono fun x ↦ monotone_toYoungFunction_div hΦ hc_ant hc_pos g x hmn
  have htend_f : Tendsto (fun n ↦ (∫⁻ x, toYoungFunction Φ (‖f x‖₊ / cSeq n) ∂μ).toReal)
      atTop (𝓝 (∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ).toReal) :=
    (ENNReal.continuousAt_toReal hIf_top.ne).tendsto.comp
      (hmct_f ▸ tendsto_atTop_iSup hmono_If)
  have htend_g : Tendsto (fun n ↦ (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / cSeq n) ∂μ).toReal)
      atTop (𝓝 (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ).toReal) :=
    (ENNReal.continuousAt_toReal hIg_top.ne).tendsto.comp
      (hmct_g ▸ tendsto_atTop_iSup hmono_Ig)
  exact le_of_tendsto ((hΓ.continuous.tendsto _).comp (htend_f.prodMk_nhds htend_g))
    (Eventually.of_forall fun n ↦ (hseq_cond n).2.2)

/-- **Unit-ball characterization** for `eOrliczSumNorm`. -/
theorem eOrliczSumNorm_le_one_iff {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) {μ : Measure α} {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eOrliczSumNorm Φ Γ μ f g ≤ 1 ↔
      (∫⁻ x, toYoungFunction Φ ‖f x‖₊ ∂μ < ∞) ∧
      (∫⁻ x, toYoungFunction Φ ‖g x‖₊ ∂μ < ∞) ∧
      Γ ((∫⁻ x, toYoungFunction Φ ‖f x‖₊ ∂μ).toReal,
         (∫⁻ x, toYoungFunction Φ ‖g x‖₊ ∂μ).toReal) ≤ 1 := by
  simpa only [ENNReal.coe_one, div_one] using eOrliczSumNorm_le_coe_iff hΦ hΓ hf hg zero_lt_one

/-- **Modular attainment at `eOrliczSumNorm`** when `0 < eOrliczSumNorm Φ Γ μ f g < ∞`. -/
theorem lintegral_div_eOrliczSumNorm_le_one {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) {μ : Measure α} {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h0 : eOrliczSumNorm Φ Γ μ f g ≠ 0) (htop : eOrliczSumNorm Φ Γ μ f g ≠ ∞) :
    (∫⁻ x, toYoungFunction Φ (‖f x‖₊ / (eOrliczSumNorm Φ Γ μ f g).toNNReal) ∂μ < ∞) ∧
    (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / (eOrliczSumNorm Φ Γ μ f g).toNNReal) ∂μ < ∞) ∧
    Γ ((∫⁻ x, toYoungFunction Φ (‖f x‖₊ / (eOrliczSumNorm Φ Γ μ f g).toNNReal) ∂μ).toReal,
       (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / (eOrliczSumNorm Φ Γ μ f g).toNNReal) ∂μ).toReal) ≤ 1 :=
  (eOrliczSumNorm_le_coe_iff hΦ hΓ hf hg (ENNReal.toNNReal_pos h0 htop)).1
    (ENNReal.coe_toNNReal htop).symm.le

/-- **Nullity characterization**: `eOrliczSumNorm Φ Γ μ f g = 0 ↔ (∀ᵐ x ∂μ, ‖f x‖ = 0) ∧
(∀ᵐ x ∂μ, ‖g x‖ = 0)`. -/
theorem eOrliczSumNorm_eq_zero_iff {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) {μ : Measure α} {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eOrliczSumNorm Φ Γ μ f g = 0 ↔ (∀ᵐ x ∂μ, ‖f x‖ = 0) ∧ (∀ᵐ x ∂μ, ‖g x‖ = 0) := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hf0, hg0⟩ ↦ ?_⟩
  · have hf0_e : eLuxemburgNorm (toYoungFunction Φ) f μ = 0 :=
      le_antisymm ((eLuxemburgNorm_fst_le_eOrliczSumNorm Φ hΓ μ f g).trans_eq h0) zero_le
    have hg0_e : eLuxemburgNorm (toYoungFunction Φ) g μ = 0 :=
      le_antisymm ((eLuxemburgNorm_snd_le_eOrliczSumNorm Φ hΓ μ f g).trans_eq h0) zero_le
    exact ⟨(eLuxemburgNorm_eq_zero_iff hΦ.isYoungFunction hf).1 hf0_e,
      (eLuxemburgNorm_eq_zero_iff hΦ.isYoungFunction hg).1 hg0_e⟩
  · rw [← eOrliczSumNorm_zero_of_map_zero (E := E) (Γ := Γ) hΦ.map_zero
      (by rw [hΓ.map_zero]; exact zero_le_one) μ]
    exact eOrliczSumNorm_congr_nnnorm_ae (E₁ := E) (E₂ := E)
      (hf0.mono fun _ hx ↦ NNReal.eq (by simpa using hx))
      (hg0.mono fun _ hx ↦ NNReal.eq (by simpa using hx))

/-- On a normed group `F`, `eOrliczSumNorm Φ Γ μ f g = 0 ↔ f =ᵐ[μ] 0 ∧ g =ᵐ[μ] 0`. -/
theorem eOrliczSumNorm_eq_zero_iff_ae_eq_zero {F : Type*} [NormedAddCommGroup F]
    {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ) (hΓ : IsOrliczSumKernel Γ)
    {μ : Measure α} {f g : α → F} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eOrliczSumNorm Φ Γ μ f g = 0 ↔ f =ᵐ[μ] 0 ∧ g =ᵐ[μ] 0 := by
  rw [eOrliczSumNorm_eq_zero_iff hΦ hΓ hf hg]
  simp only [norm_eq_zero, Filter.EventuallyEq, Pi.zero_apply]

private lemma lintegral_add_div_le_convex {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {μ : Measure α}
    {f₁ f₂ : α → E} (hf₁ : AEStronglyMeasurable f₁ μ) {a b : ℝ≥0} (ha0 : 0 < a) (hb0 : 0 < b) :
    ∫⁻ x, toYoungFunction Φ (‖(f₁ + f₂) x‖₊ / (a + b)) ∂μ ≤
      ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, toYoungFunction Φ (‖f₁ x‖₊ / a) ∂μ +
        ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, toYoungFunction Φ (‖f₂ x‖₊ / b) ∂μ := by
  have hab0 : 0 < a + b := add_pos ha0 hb0
  have ht : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab0.ne']
  have hpt : ∀ x, toYoungFunction Φ (‖(f₁ + f₂) x‖₊ / (a + b)) ≤
      ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * toYoungFunction Φ (‖f₁ x‖₊ / a) +
        ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * toYoungFunction Φ (‖f₂ x‖₊ / b) := fun x ↦ by
    have h1 : a / (a + b) * (‖f₁ x‖₊ / a) = ‖f₁ x‖₊ / (a + b) := by
      rw [div_mul_div_comm, mul_comm a, mul_div_mul_right _ _ ha0.ne']
    have h2 : b / (a + b) * (‖f₂ x‖₊ / b) = ‖f₂ x‖₊ / (a + b) := by
      rw [div_mul_div_comm, mul_comm b, mul_div_mul_right _ _ hb0.ne']
    refine (hΦ.isYoungFunction.monotone ?_).trans (hΦ.isYoungFunction.convex_le ht)
    rw [h1, h2, ← add_div]
    exact div_le_div_of_nonneg_right (nnNorm_add_le (f₁ x) (f₂ x)) zero_le
  have hm : AEMeasurable
      (fun x ↦ ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * toYoungFunction Φ (‖f₁ x‖₊ / a)) μ :=
    (hΦ.isYoungFunction.measurable.comp_aemeasurable
      (hf₁.nnNorm.aemeasurable.div_const a)).const_mul _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]

/-- **Triangle inequality for `MeasureTheory.eOrliczSumNorm`.** -/
theorem eOrliczSumNorm_add_le {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) {μ : Measure α} {f₁ g₁ f₂ g₂ : α → E}
    (hf₁ : AEStronglyMeasurable f₁ μ) (hg₁ : AEStronglyMeasurable g₁ μ)
    (hf₂ : AEStronglyMeasurable f₂ μ) (hg₂ : AEStronglyMeasurable g₂ μ) :
    eOrliczSumNorm Φ Γ μ (f₁ + f₂) (g₁ + g₂) ≤
      eOrliczSumNorm Φ Γ μ f₁ g₁ + eOrliczSumNorm Φ Γ μ f₂ g₂ := by
  have hzero : ∀ {u₁ v₁ u₂ v₂ : α → E},
      AEStronglyMeasurable u₁ μ → AEStronglyMeasurable v₁ μ →
      eOrliczSumNorm Φ Γ μ u₁ v₁ = 0 →
      eOrliczSumNorm Φ Γ μ (u₁ + u₂) (v₁ + v₂) = eOrliczSumNorm Φ Γ μ u₂ v₂ := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ h0
    obtain ⟨hu0, hv0⟩ := (eOrliczSumNorm_eq_zero_iff hΦ hΓ hu₁ hv₁).1 h0
    refine eOrliczSumNorm_congr_nnnorm_ae (E₁ := E) (E₂ := E) ?_ ?_
    · filter_upwards [hu0] with x hx; ext; simp only [Pi.add_apply, coe_nnNorm]
      exact le_antisymm ((norm_add_le _ _).trans_eq (by rw [hx, zero_add]))
        (by simpa [hx] using norm_sub_le (u₁ x + u₂ x) (u₁ x))
    · filter_upwards [hv0] with x hx; ext; simp only [Pi.add_apply, coe_nnNorm]
      exact le_antisymm ((norm_add_le _ _).trans_eq (by rw [hx, zero_add]))
        (by simpa [hx] using norm_sub_le (v₁ x + v₂ x) (v₁ x))
  rcases eq_or_ne (eOrliczSumNorm Φ Γ μ f₁ g₁) ∞ with htop₁ | hfin₁; · simp [htop₁]
  rcases eq_or_ne (eOrliczSumNorm Φ Γ μ f₂ g₂) ∞ with htop₂ | hfin₂; · simp [htop₂]
  rcases eq_or_ne (eOrliczSumNorm Φ Γ μ f₁ g₁) 0 with h0₁ | h0₁
  · rw [h0₁, zero_add, hzero hf₁ hg₁ h0₁]
  rcases eq_or_ne (eOrliczSumNorm Φ Γ μ f₂ g₂) 0 with h0₂ | h0₂
  · rw [h0₂, add_zero, add_comm f₁ f₂, add_comm g₁ g₂, hzero hf₂ hg₂ h0₂]
  lift eOrliczSumNorm Φ Γ μ f₁ g₁ to ℝ≥0 using hfin₁ with a ha
  lift eOrliczSumNorm Φ Γ μ f₂ g₂ to ℝ≥0 using hfin₂ with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 h0₁)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 h0₂)
  have hab0 : 0 < a + b := add_pos ha0 hb0
  rw [← ENNReal.coe_add, eOrliczSumNorm_le_coe_iff hΦ hΓ (hf₁.add hf₂) (hg₁.add hg₂) hab0]
  obtain ⟨hf₁_top, hg₁_top, hΓ₁⟩ := (eOrliczSumNorm_le_coe_iff hΦ hΓ hf₁ hg₁ ha0).1 ha.symm.le
  obtain ⟨hf₂_top, hg₂_top, hΓ₂⟩ := (eOrliczSumNorm_le_coe_iff hΦ hΓ hf₂ hg₂ hb0).1 hb.symm.le
  have hIf_le := lintegral_add_div_le_convex hΦ hf₁ (f₂ := f₂) ha0 hb0
  have hIg_le := lintegral_add_div_le_convex hΦ hg₁ (f₂ := g₂) ha0 hb0
  have hrf_top : ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, toYoungFunction Φ (‖f₁ x‖₊ / a) ∂μ +
      ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, toYoungFunction Φ (‖f₂ x‖₊ / b) ∂μ < ∞ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hf₁_top,
      ENNReal.mul_lt_top ENNReal.coe_lt_top hf₂_top⟩
  have hrg_top : ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, toYoungFunction Φ (‖g₁ x‖₊ / a) ∂μ +
      ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, toYoungFunction Φ (‖g₂ x‖₊ / b) ∂μ < ∞ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hg₁_top,
      ENNReal.mul_lt_top ENNReal.coe_lt_top hg₂_top⟩
  have hIf_top := hIf_le.trans_lt hrf_top
  have hIg_top := hIg_le.trans_lt hrg_top
  let t₁ : ℝ := ((a / (a + b) : ℝ≥0) : ℝ)
  let t₂ : ℝ := ((b / (a + b) : ℝ≥0) : ℝ)
  have ht₁ : 0 ≤ t₁ := NNReal.coe_nonneg _
  have ht₂ : 0 ≤ t₂ := NNReal.coe_nonneg _
  have htsum : t₁ + t₂ = 1 := by
    dsimp [t₁, t₂]
    exact_mod_cast (by rw [← add_div, div_self hab0.ne'] : a / (a + b) + b / (a + b) = 1)
  have hIf_real : (∫⁻ x, toYoungFunction Φ (‖(f₁ + f₂) x‖₊ / (a + b)) ∂μ).toReal ≤
      t₁ * (∫⁻ x, toYoungFunction Φ (‖f₁ x‖₊ / a) ∂μ).toReal +
        t₂ * (∫⁻ x, toYoungFunction Φ (‖f₂ x‖₊ / b) ∂μ).toReal := by
    have h := ENNReal.toReal_mono hrf_top.ne hIf_le
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hf₁_top.ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hf₂_top.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  have hIg_real : (∫⁻ x, toYoungFunction Φ (‖(g₁ + g₂) x‖₊ / (a + b)) ∂μ).toReal ≤
      t₁ * (∫⁻ x, toYoungFunction Φ (‖g₁ x‖₊ / a) ∂μ).toReal +
        t₂ * (∫⁻ x, toYoungFunction Φ (‖g₂ x‖₊ / b) ∂μ).toReal := by
    have h := ENNReal.toReal_mono hrg_top.ne hIg_le
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hg₁_top.ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hg₂_top.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  refine ⟨hIf_top, hIg_top, ?_⟩
  have hconv := hΓ.convexOn.2
    (mem_univ ((∫⁻ x, toYoungFunction Φ (‖f₁ x‖₊ / a) ∂μ).toReal,
      (∫⁻ x, toYoungFunction Φ (‖g₁ x‖₊ / a) ∂μ).toReal))
    (mem_univ ((∫⁻ x, toYoungFunction Φ (‖f₂ x‖₊ / b) ∂μ).toReal,
      (∫⁻ x, toYoungFunction Φ (‖g₂ x‖₊ / b) ∂μ).toReal))
    ht₁ ht₂ htsum
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hconv
  refine (hΓ.mono ENNReal.toReal_nonneg hIf_real ENNReal.toReal_nonneg hIg_real).trans ?_
  refine hconv.trans ?_
  calc t₁ * Γ ((∫⁻ x, toYoungFunction Φ (‖f₁ x‖₊ / a) ∂μ).toReal,
          (∫⁻ x, toYoungFunction Φ (‖g₁ x‖₊ / a) ∂μ).toReal) +
        t₂ * Γ ((∫⁻ x, toYoungFunction Φ (‖f₂ x‖₊ / b) ∂μ).toReal,
          (∫⁻ x, toYoungFunction Φ (‖g₂ x‖₊ / b) ∂μ).toReal)
      ≤ t₁ * 1 + t₂ * 1 := add_le_add (mul_le_mul_of_nonneg_left hΓ₁ ht₁)
          (mul_le_mul_of_nonneg_left hΓ₂ ht₂)
    _ = 1 := by linarith

/-- **Scalar homogeneity for `MeasureTheory.eOrliczSumNorm`.** -/
theorem eOrliczSumNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ}
    {Γ : ℝ × ℝ → ℝ} (hΦ0 : Φ 0 = 0) (hΓ0 : Γ (0, 0) ≤ 1) (k : 𝕜) (f g : α → E)
    (μ : Measure α) :
    eOrliczSumNorm Φ Γ μ (k • f) (k • g) = ‖k‖ₑ * eOrliczSumNorm Φ Γ μ f g := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [eOrliczSumNorm_zero_of_map_zero hΦ0 hΓ0]
  · have hscale : ∀ (k' : 𝕜) (hk' : k' ≠ 0) (u v : α → E),
        eOrliczSumNorm Φ Γ μ (k' • u) (k' • v) ≤ ‖k'‖ₑ * eOrliczSumNorm Φ Γ μ u v := by
      intro k' hk' u v
      have hk'0 : 0 < ‖k'‖₊ := nnNorm_pos.2 hk'
      have hke0 : ‖k'‖ₑ ≠ 0 := eNorm_ne_zero.2 hk'
      rw [← ENNReal.inv_mul_le_iff hke0 eNorm_ne_top, eOrliczSumNorm_def, eOrliczSumNorm_def]
      refine le_iInf₂ fun c hc ↦ le_iInf fun hcond ↦ ?_
      have hsu : ∫⁻ x, toYoungFunction Φ (‖(k' • u) x‖₊ / (‖k'‖₊ * c)) ∂μ =
          ∫⁻ x, toYoungFunction Φ (‖u x‖₊ / c) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        simp only [Pi.smul_apply, nnNorm_smul, mul_div_mul_left _ _ hk'0.ne']
      have hsv : ∫⁻ x, toYoungFunction Φ (‖(k' • v) x‖₊ / (‖k'‖₊ * c)) ∂μ =
          ∫⁻ x, toYoungFunction Φ (‖v x‖₊ / c) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        simp only [Pi.smul_apply, nnNorm_smul, mul_div_mul_left _ _ hk'0.ne']
      have hcond' : (∫⁻ x, toYoungFunction Φ (‖(k' • u) x‖₊ / (‖k'‖₊ * c)) ∂μ < ∞) ∧
          (∫⁻ x, toYoungFunction Φ (‖(k' • v) x‖₊ / (‖k'‖₊ * c)) ∂μ < ∞) ∧
          Γ ((∫⁻ x, toYoungFunction Φ (‖(k' • u) x‖₊ / (‖k'‖₊ * c)) ∂μ).toReal,
             (∫⁻ x, toYoungFunction Φ (‖(k' • v) x‖₊ / (‖k'‖₊ * c)) ∂μ).toReal) ≤ 1 := by
        rwa [hsu, hsv]
      exact (mul_le_mul_of_nonneg_left
        (iInf₂_le_of_le (‖k'‖₊ * c) (mul_pos hk'0 hc) (iInf_le _ hcond')) zero_le).trans_eq (by
          rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← mul_assoc,
            ENNReal.inv_mul_cancel hke0 eNorm_ne_top, one_mul])
    refine le_antisymm (hscale k hk f g) ?_
    have hback := mul_le_mul_of_nonneg_left
      (hscale k⁻¹ (inv_ne_zero hk) (k • f) (k • g)) (by positivity : (0 : ℝ≥0∞) ≤ ‖k‖ₑ)
    rw [inv_smul_smul₀ hk, inv_smul_smul₀ hk, ← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hk,
      eNorm_one, one_mul] at hback
    exact hback

/-- Real-valued componentwise lower bound:
`max (luxemburgNorm Φ f μ) (luxemburgNorm Φ g μ) ≤ orliczSumNorm Φ Γ μ f g` on `MemOrlicz`. -/
theorem max_luxemburgNorm_le_orliczSumNorm {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) {μ : Measure α} {f g : α → E}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) (hg : MemOrlicz (toYoungFunction Φ) g μ) :
    max (luxemburgNorm Φ f μ) (luxemburgNorm Φ g μ) ≤ orliczSumNorm Φ Γ μ f g := by
  have hfin := (eOrliczSumNorm_lt_top hΦ hΓ hf hg).ne
  simp only [orliczSumNorm_def, luxemburgNorm_def]
  exact max_le (ENNReal.toReal_mono hfin (eLuxemburgNorm_fst_le_eOrliczSumNorm Φ hΓ μ f g))
    (ENNReal.toReal_mono hfin (eLuxemburgNorm_snd_le_eOrliczSumNorm Φ hΓ μ f g))

/-- Real-valued upper comparison:
`orliczSumNorm Φ Γ μ f g ≤ max 1 (Γ (1, 1)) * max (luxemburgNorm Φ f μ) (luxemburgNorm Φ g μ)`. -/
theorem orliczSumNorm_le_mul_max_luxemburgNorm {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) {μ : Measure α} {f g : α → E}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) (hg : MemOrlicz (toYoungFunction Φ) g μ) :
    orliczSumNorm Φ Γ μ f g ≤
      max 1 (Γ (1, 1)) * max (luxemburgNorm Φ f μ) (luxemburgNorm Φ g μ) := by
  have hmax_ne : max (eLuxemburgNorm (toYoungFunction Φ) f μ)
      (eLuxemburgNorm (toYoungFunction Φ) g μ) ≠ ∞ :=
    (max_lt hf.eLuxemburgNorm_lt_top hg.eLuxemburgNorm_lt_top).ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmax_ne)
    (eOrliczSumNorm_le_mul_max_eLuxemburgNorm hΦ hΓ μ f g)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  rw [orliczSumNorm_def, luxemburgNorm_def, luxemburgNorm_def]
  refine h.trans_eq (congrArg (max 1 (Γ (1, 1)) * ·) ?_)
  exact ENNReal.toReal_max hf.eLuxemburgNorm_lt_top.ne hg.eLuxemburgNorm_lt_top.ne

/-- **Triangle inequality for `MeasureTheory.orliczSumNorm`** on `MemOrlicz`. -/
theorem orliczSumNorm_add_le {Φ : ℝ → ℝ} {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΓ : IsOrliczSumKernel Γ) {μ : Measure α} {f₁ g₁ f₂ g₂ : α → E}
    (hf₁ : MemOrlicz (toYoungFunction Φ) f₁ μ) (hg₁ : MemOrlicz (toYoungFunction Φ) g₁ μ)
    (hf₂ : MemOrlicz (toYoungFunction Φ) f₂ μ) (hg₂ : MemOrlicz (toYoungFunction Φ) g₂ μ) :
    orliczSumNorm Φ Γ μ (f₁ + f₂) (g₁ + g₂) ≤
      orliczSumNorm Φ Γ μ f₁ g₁ + orliczSumNorm Φ Γ μ f₂ g₂ := by
  have h1 := (eOrliczSumNorm_lt_top hΦ hΓ hf₁ hg₁).ne
  have h2 := (eOrliczSumNorm_lt_top hΦ hΓ hf₂ hg₂).ne
  simp only [orliczSumNorm_def]
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (eOrliczSumNorm_add_le hΦ hΓ hf₁.aestronglyMeasurable hg₁.aestronglyMeasurable
      hf₂.aestronglyMeasurable hg₂.aestronglyMeasurable)

/-- **Scalar homogeneity for `MeasureTheory.orliczSumNorm`.** -/
theorem orliczSumNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ}
    {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ) (hΓ : IsOrliczSumKernel Γ) (k : 𝕜) (f g : α → E)
    (μ : Measure α) :
    orliczSumNorm Φ Γ μ (k • f) (k • g) = ‖k‖ * orliczSumNorm Φ Γ μ f g := by
  simp only [orliczSumNorm_def, eOrliczSumNorm_const_smul hΦ.map_zero (hΓ.map_zero ▸ zero_le_one),
    ENNReal.toReal_mul, toReal_eNorm]

/-- **Nullity characterization for `MeasureTheory.orliczSumNorm`** on `MemOrlicz` over a normed
group `F`. -/
theorem orliczSumNorm_eq_zero_iff_ae_eq_zero {F : Type*} [NormedAddCommGroup F] {Φ : ℝ → ℝ}
    {Γ : ℝ × ℝ → ℝ} (hΦ : IsNFunction Φ) (hΓ : IsOrliczSumKernel Γ) {μ : Measure α}
    {f g : α → F} (hf : MemOrlicz (toYoungFunction Φ) f μ)
    (hg : MemOrlicz (toYoungFunction Φ) g μ) :
    orliczSumNorm Φ Γ μ f g = 0 ↔ f =ᵐ[μ] 0 ∧ g =ᵐ[μ] 0 := by
  rw [orliczSumNorm_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (eOrliczSumNorm_lt_top hΦ hΓ hf hg).ne,
    eOrliczSumNorm_eq_zero_iff_ae_eq_zero hΦ hΓ hf.aestronglyMeasurable hg.aestronglyMeasurable]

end OrliczSumNorm

section OrliczDirectSumSpace

/-- Two-component Orlicz direct sum `OrliczSum E Φ Γ μ` of `OrliczSpace E Φ μ` with itself,
equipped with the Orlicz direct-sum norm `orliczSumNorm Φ Γ μ`. -/
@[ext]
structure OrliczSum {α : Type*} (E : Type*) [MeasurableSpace α] [NormedAddCommGroup E]
    (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)] (Γ : ℝ × ℝ → ℝ) [Fact (IsOrliczSumKernel Γ)]
    (μ : Measure α := by volume_tac) where
  /-- First coordinate in `OrliczSpace E Φ μ`. -/
  fst : OrliczSpace E Φ μ
  /-- Second coordinate in `OrliczSpace E Φ μ`. -/
  snd : OrliczSpace E Φ μ

namespace OrliczSum

section AlgebraAndNorm

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {Γ : ℝ × ℝ → ℝ} [hΓ : Fact (IsOrliczSumKernel Γ)]
  {μ : Measure α}

/-- Zero element `⟨0, 0⟩` of `OrliczSum E Φ Γ μ`. -/
instance instZero : Zero (OrliczSum E Φ Γ μ) := ⟨⟨0, 0⟩⟩

/-- Coordinatewise addition on `OrliczSum E Φ Γ μ`. -/
instance instAdd : Add (OrliczSum E Φ Γ μ) := ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩

/-- Coordinatewise negation on `OrliczSum E Φ Γ μ`. -/
instance instNeg : Neg (OrliczSum E Φ Γ μ) := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩

/-- Coordinatewise subtraction on `OrliczSum E Φ Γ μ`. -/
instance instSub : Sub (OrliczSum E Φ Γ μ) := ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩

/-- Natural scalar multiplication on `OrliczSum E Φ Γ μ`. -/
instance instSMulNat : SMul ℕ (OrliczSum E Φ Γ μ) := ⟨fun n p ↦ ⟨n • p.fst, n • p.snd⟩⟩

/-- Integer scalar multiplication on `OrliczSum E Φ Γ μ`. -/
instance instSMulInt : SMul ℤ (OrliczSum E Φ Γ μ) := ⟨fun z p ↦ ⟨z • p.fst, z • p.snd⟩⟩

/-- First coordinate of zero in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem fst_zero : (0 : OrliczSum E Φ Γ μ).fst = 0 := rfl

/-- Second coordinate of zero in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem snd_zero : (0 : OrliczSum E Φ Γ μ).snd = 0 := rfl

/-- First coordinate of addition in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem fst_add (p q : OrliczSum E Φ Γ μ) : (p + q).fst = p.fst + q.fst := rfl

/-- Second coordinate of addition in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem snd_add (p q : OrliczSum E Φ Γ μ) : (p + q).snd = p.snd + q.snd := rfl

/-- First coordinate of negation in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem fst_neg (p : OrliczSum E Φ Γ μ) : (-p).fst = -p.fst := rfl

/-- Second coordinate of negation in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem snd_neg (p : OrliczSum E Φ Γ μ) : (-p).snd = -p.snd := rfl

/-- First coordinate of subtraction in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem fst_sub (p q : OrliczSum E Φ Γ μ) : (p - q).fst = p.fst - q.fst := rfl

/-- Second coordinate of subtraction in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem snd_sub (p q : OrliczSum E Φ Γ μ) : (p - q).snd = p.snd - q.snd := rfl

/-- First coordinate of natural scalar multiplication in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem fst_nsmul (n : ℕ) (p : OrliczSum E Φ Γ μ) : (n • p).fst = n • p.fst := rfl

/-- Second coordinate of natural scalar multiplication in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem snd_nsmul (n : ℕ) (p : OrliczSum E Φ Γ μ) : (n • p).snd = n • p.snd := rfl

/-- First coordinate of integer scalar multiplication in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem fst_zsmul (z : ℤ) (p : OrliczSum E Φ Γ μ) : (z • p).fst = z • p.fst := rfl

/-- Second coordinate of integer scalar multiplication in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem snd_zsmul (z : ℤ) (p : OrliczSum E Φ Γ μ) : (z • p).snd = z • p.snd := rfl

/-- Abelian group structure on `OrliczSum E Φ Γ μ`. -/
instance instAddCommGroup : AddCommGroup (OrliczSum E Φ Γ μ) :=
  fast_instance%
  Function.Injective.addCommGroup (fun p : OrliczSum E Φ Γ μ ↦ (p.fst, p.snd))
    (fun _ _ h ↦ OrliczSum.ext (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Scalar multiplication by a normed field `𝕜` on `OrliczSum E Φ Γ μ`. -/
instance instSMul [NormedField 𝕜] [NormedSpace 𝕜 E] : SMul 𝕜 (OrliczSum E Φ Γ μ) :=
  ⟨fun k p ↦ ⟨k • p.fst, k • p.snd⟩⟩

/-- First coordinate of scalar multiplication in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem fst_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (k : 𝕜) (p : OrliczSum E Φ Γ μ) :
    (k • p).fst = k • p.fst := rfl

/-- Second coordinate of scalar multiplication in `OrliczSum E Φ Γ μ`. -/
@[simp] theorem snd_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (k : 𝕜) (p : OrliczSum E Φ Γ μ) :
    (k • p).snd = k • p.snd := rfl

/-- `𝕜`-module structure on `OrliczSum E Φ Γ μ` over any normed field `𝕜`. -/
instance instModule [NormedField 𝕜] [NormedSpace 𝕜 E] : Module 𝕜 (OrliczSum E Φ Γ μ) :=
  fast_instance%
  Function.Injective.module 𝕜
    ⟨⟨fun p : OrliczSum E Φ Γ μ ↦ (p.fst, p.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ OrliczSum.ext (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2) (fun _ _ ↦ rfl)

/-- Orlicz direct-sum norm on `OrliczSum E Φ Γ μ`. -/
instance instNorm : Norm (OrliczSum E Φ Γ μ) where
  norm p := orliczSumNorm Φ Γ μ p.fst p.snd

/-- Nonnegative Orlicz direct-sum norm on `OrliczSum E Φ Γ μ`. -/
instance instNNNorm : NNNorm (OrliczSum E Φ Γ μ) where
  nnNorm p := ⟨‖p‖, orliczSumNorm_nonneg Φ Γ μ p.fst p.snd⟩

/-- Metric distance induced by `orliczSumNorm` on `OrliczSum E Φ Γ μ`. -/
instance instDist : Dist (OrliczSum E Φ Γ μ) where
  dist p q := ‖-p + q‖

/-- Extended metric distance induced by `eOrliczSumNorm` on `OrliczSum E Φ Γ μ`. -/
instance instEDist : EDist (OrliczSum E Φ Γ μ) where
  edist p q := eOrliczSumNorm Φ Γ μ (-⇑p.fst + ⇑q.fst) (-⇑p.snd + ⇑q.snd)

/-- Definitional unfolding of the norm on `OrliczSum E Φ Γ μ`. -/
theorem norm_def (p : OrliczSum E Φ Γ μ) : ‖p‖ = orliczSumNorm Φ Γ μ p.fst p.snd := rfl

/-- Compatibility of `edist` and `dist` on `OrliczSum E Φ Γ μ`. -/
protected theorem edist_dist (p q : OrliczSum E Φ Γ μ) : edist p q = .ofReal (dist p q) := by
  change eOrliczSumNorm Φ Γ μ (-⇑p.fst + ⇑q.fst) (-⇑p.snd + ⇑q.snd) =
    .ofReal (orliczSumNorm Φ Γ μ ⇑(-p + q).fst ⇑(-p + q).snd)
  have hfin : eOrliczSumNorm Φ Γ μ ⇑(-p + q).fst ⇑(-p + q).snd < ∞ :=
    eOrliczSumNorm_lt_top hΦ.out hΓ.out (OrliczSpace.memOrlicz _) (OrliczSpace.memOrlicz _)
  rw [orliczSumNorm_def, ENNReal.ofReal_toReal hfin.ne]
  refine eOrliczSumNorm_congr_ae ?_ ?_
  · rw [fst_add, fst_neg]
    exact ((OrliczSpace.coeFn_add (-p.fst) q.fst).trans
      ((OrliczSpace.coeFn_neg p.fst).add .rfl)).symm
  · rw [snd_add, snd_neg]
    exact ((OrliczSpace.coeFn_add (-p.snd) q.snd).trans
      ((OrliczSpace.coeFn_neg p.snd).add .rfl)).symm

/-- `OrliczSum E Φ Γ μ` is a normed abelian group under `orliczSumNorm`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (OrliczSum E Φ Γ μ) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : OrliczSum E Φ Γ μ → ℝ)
        map_zero' := by
          rw [norm_def, fst_zero, snd_zero, orliczSumNorm_def,
            eOrliczSumNorm_congr_ae OrliczSpace.coeFn_zero OrliczSpace.coeFn_zero,
            eOrliczSumNorm_zero_of_map_zero hΦ.out.map_zero
              (by rw [hΓ.out.map_zero]; exact zero_le_one), ENNReal.toReal_zero]
        neg' := fun p ↦ by
          rw [norm_def, norm_def, fst_neg, snd_neg, orliczSumNorm_def, orliczSumNorm_def,
            eOrliczSumNorm_congr_ae (OrliczSpace.coeFn_neg p.fst) (OrliczSpace.coeFn_neg p.snd),
            eOrliczSumNorm_neg]
        add_le' := fun p q ↦ by
          rw [norm_def, norm_def, norm_def, fst_add, snd_add, orliczSumNorm_def,
            eOrliczSumNorm_congr_ae (OrliczSpace.coeFn_add p.fst q.fst)
              (OrliczSpace.coeFn_add p.snd q.snd), ← orliczSumNorm_def]
          exact orliczSumNorm_add_le hΦ.out hΓ.out (OrliczSpace.memOrlicz p.fst)
            (OrliczSpace.memOrlicz p.snd) (OrliczSpace.memOrlicz q.fst)
            (OrliczSpace.memOrlicz q.snd)
        eq_zero_of_map_eq_zero' := fun p hp ↦ by
          rw [norm_def, orliczSumNorm_eq_zero_iff_ae_eq_zero hΦ.out hΓ.out
            (OrliczSpace.memOrlicz p.fst) (OrliczSpace.memOrlicz p.snd)] at hp
          exact OrliczSum.ext (OrliczSpace.eq_zero_iff_ae_eq_zero.2 hp.1)
            (OrliczSpace.eq_zero_iff_ae_eq_zero.2 hp.2) } with
    edist := edist, edist_dist := OrliczSum.edist_dist }

/-- The extended norm on `OrliczSum E Φ Γ μ` equals `eOrliczSumNorm`. -/
theorem enorm_def (p : OrliczSum E Φ Γ μ) : ‖p‖ₑ = eOrliczSumNorm Φ Γ μ p.fst p.snd := by
  have hfin := (eOrliczSumNorm_lt_top hΦ.out hΓ.out
    (OrliczSpace.memOrlicz p.fst) (OrliczSpace.memOrlicz p.snd)).ne
  rw [← ofReal_norm, norm_def, orliczSumNorm_def, ENNReal.ofReal_toReal hfin]

/-- `OrliczSum E Φ Γ μ` is a normed `𝕜`-vector space for any normed field `𝕜`. -/
instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (OrliczSum E Φ Γ μ) where
  norm_smul_le k p := by
    rw [norm_def, norm_def, fst_smul, snd_smul, orliczSumNorm_def,
      eOrliczSumNorm_congr_ae (OrliczSpace.coeFn_smul k p.fst) (OrliczSpace.coeFn_smul k p.snd),
      ← orliczSumNorm_def]
    exact (orliczSumNorm_const_smul hΦ.out hΓ.out k p.fst p.snd μ).le

/-- Componentwise norm domination: `max ‖p.fst‖ ‖p.snd‖ ≤ ‖p‖` in `OrliczSum E Φ Γ μ`. -/
theorem max_norm_le_norm (p : OrliczSum E Φ Γ μ) : max ‖p.fst‖ ‖p.snd‖ ≤ ‖p‖ := by
  rw [norm_def, OrliczSpace.norm_def, OrliczSpace.norm_def]
  exact max_luxemburgNorm_le_orliczSumNorm hΦ.out hΓ.out
    (OrliczSpace.memOrlicz p.fst) (OrliczSpace.memOrlicz p.snd)

/-- Upper norm comparison in `OrliczSum E Φ Γ μ`:
`‖p‖ ≤ max 1 (Γ (1, 1)) * max ‖p.fst‖ ‖p.snd‖`. -/
theorem norm_le_mul_max_norm (p : OrliczSum E Φ Γ μ) :
    ‖p‖ ≤ max 1 (Γ (1, 1)) * max ‖p.fst‖ ‖p.snd‖ := by
  rw [norm_def, OrliczSpace.norm_def, OrliczSpace.norm_def]
  exact orliczSumNorm_le_mul_max_luxemburgNorm hΦ.out hΓ.out
    (OrliczSpace.memOrlicz p.fst) (OrliczSpace.memOrlicz p.snd)

/-- **Banach space completeness of `OrliczSum E Φ Γ μ`** whenever `[CompleteSpace E]`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (OrliczSum E Φ Γ μ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hfst_cauchy : CauchySeq (fun n ↦ (u n).fst) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist := (le_max_left ‖(u m - u n).fst‖ ‖(u m - u n).snd‖).trans
      (max_norm_le_norm (u m - u n))
    rw [fst_sub, ← dist_eq_norm] at hdist
    exact hdist.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  have hsnd_cauchy : CauchySeq (fun n ↦ (u n).snd) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist := (le_max_right ‖(u m - u n).fst‖ ‖(u m - u n).snd‖).trans
      (max_norm_le_norm (u m - u n))
    rw [snd_sub, ← dist_eq_norm] at hdist
    exact hdist.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hfst_cauchy
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hsnd_cauchy
  refine ⟨⟨f, g⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  set C : ℝ := max 1 (Γ (1, 1))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hf (ε / C) (div_pos hε hC_pos)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hg (ε / C) (div_pos hε hC_pos)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hbd := norm_le_mul_max_norm (u n - ⟨f, g⟩)
  rw [← dist_eq_norm, fst_sub, snd_sub, ← dist_eq_norm, ← dist_eq_norm] at hbd
  have hmax : max (dist (u n).fst f) (dist (u n).snd g) < ε / C :=
    max_lt (hN₁ n (le_of_max_le_left hn)) (hN₂ n (le_of_max_le_right hn))
  exact hbd.trans_lt ((mul_lt_mul_of_pos_left hmax hC_pos).trans_eq (mul_div_cancel₀ _ hC_pos.ne'))

end AlgebraAndNorm

end OrliczSum

/-- Positive non-vacuity witness: `OrliczSum ℝ Φ Γ volume` is nontrivial for any $N$-function `Φ`
and Orlicz direct-sum kernel `Γ`. -/
instance nontrivial_orliczSum_real {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {Γ : ℝ × ℝ → ℝ}
    [Fact (IsOrliczSumKernel Γ)] : Nontrivial (OrliczSum ℝ Φ Γ (volume : Measure ℝ)) := by
  obtain ⟨f, g, hfg⟩ := (inferInstance : Nontrivial (OrliczSpace ℝ Φ (volume : Measure ℝ)))
  exact ⟨⟨⟨f, 0⟩, ⟨g, 0⟩, fun h ↦ hfg (congrArg OrliczSum.fst h)⟩⟩

end OrliczDirectSumSpace

section AbsAddIdentification

private lemma lintegral_sum_prodMk_fin_two (Φ : ℝ → ℝ) {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] (μ : Measure α) (f g : α → E) (c : ℝ≥0) :
    ∫⁻ z, toYoungFunction Φ (‖if z.1 = 0 then f z.2 else g z.2‖₊ / c)
        ∂(Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))) =
      (∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ) +
        (∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ) := by
  rw [lintegral_sum_measure, tsum_fintype, Fin.sum_univ_two]
  have h0 : ∫⁻ z, toYoungFunction Φ (‖if z.1 = 0 then f z.2 else g z.2‖₊ / c)
      ∂(μ.map (Prod.mk (0 : Fin 2))) = ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ := by
    rw [(measurableEmbedding_prodMk_left (0 : Fin 2)).lintegral_map]
    simp
  have h1 : ∫⁻ z, toYoungFunction Φ (‖if z.1 = 0 then f z.2 else g z.2‖₊ / c)
      ∂(μ.map (Prod.mk (1 : Fin 2))) = ∫⁻ x, toYoungFunction Φ (‖g x‖₊ / c) ∂μ := by
    rw [(measurableEmbedding_prodMk_left (1 : Fin 2)).lintegral_map]
    simp
  rw [h0, h1]

private lemma add_le_one_ennreal_iff {a b : ℝ≥0∞} :
    a + b ≤ 1 ↔ a < ∞ ∧ b < ∞ ∧ |a.toReal| + |b.toReal| ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hab⟩ ↦ ?_⟩
  · have ha_le : a ≤ 1 := le_self_add.trans h
    have hb_le : b ≤ 1 := le_add_self.trans h
    have ha_top : a < ∞ := ha_le.trans_lt ENNReal.one_lt_top
    have hb_top : b < ∞ := hb_le.trans_lt ENNReal.one_lt_top
    refine ⟨ha_top, hb_top, ?_⟩
    rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.toReal_add ha_top.ne hb_top.ne]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one
  · rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.toReal_add ha.ne hb.ne] at hab
    exact (ENNReal.ofReal_toReal (ENNReal.add_lt_top.2 ⟨ha, hb⟩).ne).symm.trans_le
      ((ENNReal.ofReal_le_ofReal hab).trans_eq ENNReal.ofReal_one)

/-- **Unconditional `ℓ¹`-Orlicz norm identity** on the two-sheet sum measure:
`eOrliczSumNorm Φ (fun p ↦ |p.1| + |p.2|) μ f g` equals the Luxemburg seminorm of
`fun z : Fin 2 × α ↦ if z.1 = 0 then f z.2 else g z.2` on
`Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))`. -/
theorem eOrliczSumNorm_abs_add_eq_sum (Φ : ℝ → ℝ) {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] (μ : Measure α) (f g : α → E) :
    eOrliczSumNorm Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ f g =
      eLuxemburgNorm (toYoungFunction Φ) (fun z : Fin 2 × α ↦ if z.1 = 0 then f z.2 else g z.2)
        (Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))) := by
  rw [eOrliczSumNorm_def, eLuxemburgNorm_def]
  simp_rw [lintegral_sum_prodMk_fin_two, add_le_one_ennreal_iff]

private lemma count_prod_fin_two_eq_sum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] :
    (Measure.count : Measure (Fin 2)).prod μ =
      Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i)) := by
  rw [Measure.count, Measure.prod_sum_left]
  simp_rw [Measure.dirac_prod]

/-- **Product-measure `ℓ¹`-Orlicz norm identity** under `[SFinite μ]`:
`eOrliczSumNorm Φ (fun p ↦ |p.1| + |p.2|) μ f g` equals the Luxemburg seminorm of
`fun z : Fin 2 × α ↦ if z.1 = 0 then f z.2 else g z.2` on
`(Measure.count : Measure (Fin 2)).prod μ`. -/
theorem eOrliczSumNorm_abs_add_eq_prod (Φ : ℝ → ℝ) {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] (μ : Measure α) [SFinite μ] (f g : α → E) :
    eOrliczSumNorm Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ f g =
      eLuxemburgNorm (toYoungFunction Φ) (fun z : Fin 2 × α ↦ if z.1 = 0 then f z.2 else g z.2)
        ((Measure.count : Measure (Fin 2)).prod μ) := by
  rw [count_prod_fin_two_eq_sum, eOrliczSumNorm_abs_add_eq_sum]

private lemma stronglyMeasurable_pair {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] {f g : α → E} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun z : Fin 2 × α ↦ if z.1 = 0 then f z.2 else g z.2) :=
  StronglyMeasurable.ite (measurable_fst (MeasurableSet.singleton 0))
    (hf.comp_measurable measurable_snd) (hg.comp_measurable measurable_snd)

private lemma ae_sum_prodMk_fin_two_iff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {P : Fin 2 × α → Prop} :
    (∀ᵐ z ∂(Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))), P z) ↔
      (∀ᵐ x ∂μ, P (0, x)) ∧ (∀ᵐ x ∂μ, P (1, x)) := by
  rw [Measure.ae_sum_iff]
  simp_rw [(measurableEmbedding_prodMk_left _).ae_map_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma absAdd_pair_memOrlicz {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {μ : Measure α} (ν : Measure (Fin 2 × α))
    (hν : ν = Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i)))
    (u : OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ) :
    MemOrlicz (toYoungFunction Φ)
      (fun z : Fin 2 × α ↦ if z.1 = 0 then u.fst z.2 else u.snd z.2) ν := by
  subst hν
  refine memOrlicz_iff.2 ⟨(stronglyMeasurable_pair (OrliczSpace.stronglyMeasurable u.fst)
    (OrliczSpace.stronglyMeasurable u.snd)).aestronglyMeasurable, ?_⟩
  rw [← eOrliczSumNorm_abs_add_eq_sum]
  exact eOrliczSumNorm_lt_top hΦ.out isOrliczSumKernel_abs_add
    (OrliczSpace.memOrlicz u.fst) (OrliczSpace.memOrlicz u.snd)

private lemma absAdd_inv_lt_top {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α} (ν : Measure (Fin 2 × α))
    (hν : ν = Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))) (w : OrliczSpace E Φ ν) :
    eOrliczSumNorm Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ
        (fun x ↦ w (0, x)) (fun x ↦ w (1, x)) < ∞ := by
  subst hν
  have he_eq : eOrliczSumNorm Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ
      (fun x ↦ w (0, x)) (fun x ↦ w (1, x)) =
      eLuxemburgNorm (toYoungFunction Φ) w (Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))) := by
    rw [eOrliczSumNorm_abs_add_eq_sum]
    refine eLuxemburgNorm_congr_ae (Eventually.of_forall fun z ↦ ?_)
    rcases z with ⟨i, x⟩
    fin_cases i <;> simp
  exact he_eq.trans_lt (OrliczSpace.eLuxemburgNorm_lt_top w)

private lemma absAdd_inv_memOrlicz_fst {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α} (ν : Measure (Fin 2 × α))
    (hν : ν = Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))) (w : OrliczSpace E Φ ν) :
    MemOrlicz (toYoungFunction Φ) (fun x ↦ w (0, x)) μ :=
  memOrlicz_iff.2 ⟨((OrliczSpace.stronglyMeasurable w).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable,
    (eLuxemburgNorm_fst_le_eOrliczSumNorm Φ isOrliczSumKernel_abs_add μ _ _).trans_lt
      (absAdd_inv_lt_top ν hν w)⟩

private lemma absAdd_inv_memOrlicz_snd {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α} (ν : Measure (Fin 2 × α))
    (hν : ν = Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))) (w : OrliczSpace E Φ ν) :
    MemOrlicz (toYoungFunction Φ) (fun x ↦ w (1, x)) μ :=
  memOrlicz_iff.2 ⟨((OrliczSpace.stronglyMeasurable w).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable,
    (eLuxemburgNorm_snd_le_eOrliczSumNorm Φ isOrliczSumKernel_abs_add μ _ _).trans_lt
      (absAdd_inv_lt_top ν hν w)⟩

private lemma absAdd_left_inv {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α} (ν : Measure (Fin 2 × α))
    (hν : ν = Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i)))
    (u : OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ) :
    let w := (absAdd_pair_memOrlicz ν hν u).toOrliczSpace _
    (⟨(absAdd_inv_memOrlicz_fst ν hν w).toOrliczSpace _,
      (absAdd_inv_memOrlicz_snd ν hν w).toOrliczSpace _⟩ :
      OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ) = u := by
  subst hν
  intro w
  have hae := OrliczSpace.coeFn_toOrliczSpace (absAdd_pair_memOrlicz _ rfl u)
  change (w : Fin 2 × α → E) =ᵐ[_] _ at hae
  rw [Filter.EventuallyEq, ae_sum_prodMk_fin_two_iff] at hae
  ext
  · filter_upwards [OrliczSpace.coeFn_toOrliczSpace (absAdd_inv_memOrlicz_fst _ rfl w),
      hae.1] with a ha1 ha2
    simpa using ha1.trans ha2
  · filter_upwards [OrliczSpace.coeFn_toOrliczSpace (absAdd_inv_memOrlicz_snd _ rfl w),
      hae.2] with a ha1 ha2
    simpa using ha1.trans ha2

private lemma absAdd_right_inv {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α} (ν : Measure (Fin 2 × α))
    (hν : ν = Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))) (w : OrliczSpace E Φ ν) :
    let u : OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ :=
      ⟨(absAdd_inv_memOrlicz_fst ν hν w).toOrliczSpace _,
       (absAdd_inv_memOrlicz_snd ν hν w).toOrliczSpace _⟩
    (absAdd_pair_memOrlicz ν hν u).toOrliczSpace _ = w := by
  subst hν
  intro u
  apply OrliczSpace.ext
  refine (OrliczSpace.coeFn_toOrliczSpace (absAdd_pair_memOrlicz _ rfl u)).trans ?_
  rw [Filter.EventuallyEq, ae_sum_prodMk_fin_two_iff]
  refine ⟨?_, ?_⟩
  · filter_upwards [OrliczSpace.coeFn_toOrliczSpace (absAdd_inv_memOrlicz_fst _ rfl w)] with x hx
    simpa [u] using hx
  · filter_upwards [OrliczSpace.coeFn_toOrliczSpace (absAdd_inv_memOrlicz_snd _ rfl w)] with x hx
    simpa [u] using hx

private lemma absAdd_map_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α} (ν : Measure (Fin 2 × α))
    (hν : ν = Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i)))
    (u v : OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ) :
    (absAdd_pair_memOrlicz ν hν (u + v)).toOrliczSpace _ =
      (absAdd_pair_memOrlicz ν hν u).toOrliczSpace _ +
        (absAdd_pair_memOrlicz ν hν v).toOrliczSpace _ := by
  subst hν
  apply OrliczSpace.ext
  refine (OrliczSpace.coeFn_toOrliczSpace (absAdd_pair_memOrlicz _ rfl (u + v))).trans ?_
  refine EventuallyEq.trans ?_ (OrliczSpace.coeFn_add _ _).symm
  have hu := OrliczSpace.coeFn_toOrliczSpace (absAdd_pair_memOrlicz _ rfl u)
  have hv := OrliczSpace.coeFn_toOrliczSpace (absAdd_pair_memOrlicz _ rfl v)
  rw [Filter.EventuallyEq, ae_sum_prodMk_fin_two_iff] at hu hv ⊢
  refine ⟨?_, ?_⟩
  · filter_upwards [OrliczSpace.coeFn_add u.fst v.fst, hu.1, hv.1] with x hadd hu0 hv0
    simp only [↓reduceIte] at hu0 hv0
    simpa [hu0, hv0] using hadd
  · filter_upwards [OrliczSpace.coeFn_add u.snd v.snd, hu.2, hv.2] with x hadd hu1 hv1
    simp only [Fin.isValue, Fin.one_eq_zero_iff] at hu1 hv1
    simpa [hu1, hv1] using hadd

private lemma absAdd_map_smul {α 𝕜 E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α}
    (ν : Measure (Fin 2 × α)) (hν : ν = Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i)))
    (k : 𝕜) (u : OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ) :
    (absAdd_pair_memOrlicz ν hν (k • u)).toOrliczSpace _ =
      k • (absAdd_pair_memOrlicz ν hν u).toOrliczSpace _ := by
  subst hν
  apply OrliczSpace.ext
  refine (OrliczSpace.coeFn_toOrliczSpace (absAdd_pair_memOrlicz _ rfl (k • u))).trans ?_
  refine EventuallyEq.trans ?_ (OrliczSpace.coeFn_smul k _).symm
  have hu := OrliczSpace.coeFn_toOrliczSpace (absAdd_pair_memOrlicz _ rfl u)
  rw [Filter.EventuallyEq, ae_sum_prodMk_fin_two_iff] at hu ⊢
  refine ⟨?_, ?_⟩
  · filter_upwards [OrliczSpace.coeFn_smul k u.fst, hu.1] with x hsm hu0
    simp only [↓reduceIte] at hu0
    simpa [hu0] using hsm
  · filter_upwards [OrliczSpace.coeFn_smul k u.snd, hu.2] with x hsm hu1
    simp only [Fin.isValue, Fin.one_eq_zero_iff] at hu1
    simpa [hu1] using hsm

private lemma absAdd_norm_map {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α} (ν : Measure (Fin 2 × α))
    (hν : ν = Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i)))
    (u : OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ) :
    ‖(absAdd_pair_memOrlicz ν hν u).toOrliczSpace _‖ = ‖u‖ := by
  subst hν
  rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def, ← eOrliczSumNorm_abs_add_eq_sum,
    ← orliczSumNorm_def, ← OrliczSum.norm_def]

/-- **Unconditional `ℓ¹`-Orlicz linear isometric equivalence**:
`OrliczSum E Φ (fun p ↦ |p.1| + |p.2|) μ` is linearly isometric to
`OrliczSpace E Φ (Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i)))`. -/
def OrliczSum.absAddEquiv {α 𝕜 E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α} :
    OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ ≃ₗᵢ[𝕜]
      OrliczSpace E Φ (Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))) where
  toFun u := MemOrlicz.toOrliczSpace
    (fun z : Fin 2 × α ↦ if z.1 = 0 then u.fst z.2 else u.snd z.2)
    (by exact absAdd_pair_memOrlicz _ rfl u)
  invFun w :=
    ⟨MemOrlicz.toOrliczSpace (fun x ↦ w (0, x)) (by exact absAdd_inv_memOrlicz_fst _ rfl w),
     MemOrlicz.toOrliczSpace (fun x ↦ w (1, x)) (by exact absAdd_inv_memOrlicz_snd _ rfl w)⟩
  left_inv u := by exact absAdd_left_inv _ rfl u
  right_inv w := by exact absAdd_right_inv _ rfl w
  map_add' u v := by exact absAdd_map_add _ rfl u v
  map_smul' k u := by exact absAdd_map_smul _ rfl k u
  norm_map' u := by exact absAdd_norm_map _ rfl u

/-- Representative evaluation of `OrliczSum.absAddEquiv`. -/
theorem OrliczSum.absAddEquiv_apply_coeFn {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ}
    [Fact (IsNFunction Φ)] {μ : Measure α}
    (u : OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ) :
    ⇑(OrliczSum.absAddEquiv (𝕜 := 𝕜) u) =ᵐ[Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))]
      fun z : Fin 2 × α ↦ if z.1 = 0 then u.fst z.2 else u.snd z.2 :=
  OrliczSpace.coeFn_toOrliczSpace (absAdd_pair_memOrlicz _ rfl u)

/-- **Product-measure `ℓ¹`-Orlicz linear isometric equivalence** under `[SFinite μ]`:
`OrliczSum E Φ (fun p ↦ |p.1| + |p.2|) μ` is linearly isometric to
`OrliczSpace E Φ ((Measure.count : Measure (Fin 2)).prod μ)`. -/
def OrliczSum.absAddProdEquiv {α 𝕜 E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α}
    [SFinite μ] :
    OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ ≃ₗᵢ[𝕜]
      OrliczSpace E Φ ((Measure.count : Measure (Fin 2)).prod μ) where
  toFun u := MemOrlicz.toOrliczSpace
    (fun z : Fin 2 × α ↦ if z.1 = 0 then u.fst z.2 else u.snd z.2)
    (by exact absAdd_pair_memOrlicz _ (count_prod_fin_two_eq_sum μ) u)
  invFun w :=
    ⟨MemOrlicz.toOrliczSpace (fun x ↦ w (0, x))
      (by exact absAdd_inv_memOrlicz_fst _ (count_prod_fin_two_eq_sum μ) w),
     MemOrlicz.toOrliczSpace (fun x ↦ w (1, x))
      (by exact absAdd_inv_memOrlicz_snd _ (count_prod_fin_two_eq_sum μ) w)⟩
  left_inv u := by exact absAdd_left_inv _ (count_prod_fin_two_eq_sum μ) u
  right_inv w := by exact absAdd_right_inv _ (count_prod_fin_two_eq_sum μ) w
  map_add' u v := by exact absAdd_map_add _ (count_prod_fin_two_eq_sum μ) u v
  map_smul' k u := by exact absAdd_map_smul _ (count_prod_fin_two_eq_sum μ) k u
  norm_map' u := by exact absAdd_norm_map _ (count_prod_fin_two_eq_sum μ) u

/-- Representative evaluation of `OrliczSum.absAddProdEquiv`. -/
theorem OrliczSum.absAddProdEquiv_apply_coeFn {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ}
    [Fact (IsNFunction Φ)] {μ : Measure α} [SFinite μ]
    (u : OrliczSum E Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ) :
    ⇑(OrliczSum.absAddProdEquiv (𝕜 := 𝕜) u) =ᵐ[(Measure.count : Measure (Fin 2)).prod μ]
      fun z : Fin 2 × α ↦ if z.1 = 0 then u.fst z.2 else u.snd z.2 :=
  OrliczSpace.coeFn_toOrliczSpace (absAdd_pair_memOrlicz _ (count_prod_fin_two_eq_sum μ) u)

/-- First-coordinate evaluation of the inverse of `OrliczSum.absAddEquiv`. -/
theorem OrliczSum.absAddEquiv_symm_fst_coeFn {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ}
    [Fact (IsNFunction Φ)] {μ : Measure α}
    (w : OrliczSpace E Φ (Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i)))) :
    ⇑((OrliczSum.absAddEquiv (𝕜 := 𝕜)).symm w).fst =ᵐ[μ] fun x ↦ w (0, x) :=
  OrliczSpace.coeFn_toOrliczSpace (absAdd_inv_memOrlicz_fst _ rfl w)

/-- Second-coordinate evaluation of the inverse of `OrliczSum.absAddEquiv`. -/
theorem OrliczSum.absAddEquiv_symm_snd_coeFn {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ}
    [Fact (IsNFunction Φ)] {μ : Measure α}
    (w : OrliczSpace E Φ (Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i)))) :
    ⇑((OrliczSum.absAddEquiv (𝕜 := 𝕜)).symm w).snd =ᵐ[μ] fun x ↦ w (1, x) :=
  OrliczSpace.coeFn_toOrliczSpace (absAdd_inv_memOrlicz_snd _ rfl w)

/-- First-coordinate evaluation of the inverse of `OrliczSum.absAddProdEquiv`. -/
theorem OrliczSum.absAddProdEquiv_symm_fst_coeFn {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ}
    [Fact (IsNFunction Φ)] {μ : Measure α} [SFinite μ]
    (w : OrliczSpace E Φ ((Measure.count : Measure (Fin 2)).prod μ)) :
    ⇑((OrliczSum.absAddProdEquiv (𝕜 := 𝕜)).symm w).fst =ᵐ[μ] fun x ↦ w (0, x) :=
  OrliczSpace.coeFn_toOrliczSpace (absAdd_inv_memOrlicz_fst _ (count_prod_fin_two_eq_sum μ) w)

/-- Second-coordinate evaluation of the inverse of `OrliczSum.absAddProdEquiv`. -/
theorem OrliczSum.absAddProdEquiv_symm_snd_coeFn {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ}
    [Fact (IsNFunction Φ)] {μ : Measure α} [SFinite μ]
    (w : OrliczSpace E Φ ((Measure.count : Measure (Fin 2)).prod μ)) :
    ⇑((OrliczSum.absAddProdEquiv (𝕜 := 𝕜)).symm w).snd =ᵐ[μ] fun x ↦ w (1, x) :=
  OrliczSpace.coeFn_toOrliczSpace (absAdd_inv_memOrlicz_snd _ (count_prod_fin_two_eq_sum μ) w)

/-- **Real-valued `ℓ¹`-Orlicz norm identity** on the two-sheet sum measure. -/
theorem orliczSumNorm_abs_add_eq_sum (Φ : ℝ → ℝ) {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] (μ : Measure α) (f g : α → E) :
    orliczSumNorm Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ f g =
      luxemburgNorm Φ (fun z : Fin 2 × α ↦ if z.1 = 0 then f z.2 else g z.2)
        (Measure.sum (fun i : Fin 2 ↦ μ.map (Prod.mk i))) := by
  rw [orliczSumNorm_def, luxemburgNorm_def, eOrliczSumNorm_abs_add_eq_sum]

/-- **Real-valued product-measure `ℓ¹`-Orlicz norm identity** under `[SFinite μ]`. -/
theorem orliczSumNorm_abs_add_eq_prod (Φ : ℝ → ℝ) {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] (μ : Measure α) [SFinite μ] (f g : α → E) :
    orliczSumNorm Φ (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) μ f g =
      luxemburgNorm Φ (fun z : Fin 2 × α ↦ if z.1 = 0 then f z.2 else g z.2)
        ((Measure.count : Measure (Fin 2)).prod μ) := by
  rw [orliczSumNorm_def, luxemburgNorm_def, eOrliczSumNorm_abs_add_eq_prod]

/-- **Continuous linear equivalence** between `OrliczSum E Φ Γ μ` and the product Banach space
`OrliczSpace E Φ μ × OrliczSpace E Φ μ`. -/
def OrliczSum.prodEquivL {α 𝕜 E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)]
    {Γ : ℝ × ℝ → ℝ} [Fact (IsOrliczSumKernel Γ)] {μ : Measure α} :
    OrliczSum E Φ Γ μ ≃L[𝕜] OrliczSpace E Φ μ × OrliczSpace E Φ μ where
  toFun p := (p.fst, p.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := AddMonoidHomClass.continuous_of_bound
    (⟨⟨fun p : OrliczSum E Φ Γ μ ↦ (p.fst, p.snd), rfl⟩, fun _ _ ↦ rfl⟩ :
      OrliczSum E Φ Γ μ →+ OrliczSpace E Φ μ × OrliczSpace E Φ μ)
    1 (fun p ↦ by simpa [Prod.norm_def] using OrliczSum.max_norm_le_norm p)
  continuous_invFun := AddMonoidHomClass.continuous_of_bound
    (⟨⟨fun q : OrliczSpace E Φ μ × OrliczSpace E Φ μ ↦ ⟨q.1, q.2⟩, rfl⟩, fun _ _ ↦ rfl⟩ :
      OrliczSpace E Φ μ × OrliczSpace E Φ μ →+ OrliczSum E Φ Γ μ)
    (max 1 (Γ (1, 1))) (fun q ↦ by
      simpa [Prod.norm_def] using OrliczSum.norm_le_mul_max_norm (Γ := Γ) ⟨q.1, q.2⟩)

/-- First coordinate of `OrliczSum.prodEquivL`. -/
@[simp] theorem OrliczSum.prodEquivL_apply_fst {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)]
    {Γ : ℝ × ℝ → ℝ} [Fact (IsOrliczSumKernel Γ)] {μ : Measure α} (p : OrliczSum E Φ Γ μ) :
    (OrliczSum.prodEquivL (𝕜 := 𝕜) p).1 = p.fst := rfl

/-- Second coordinate of `OrliczSum.prodEquivL`. -/
@[simp] theorem OrliczSum.prodEquivL_apply_snd {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)]
    {Γ : ℝ × ℝ → ℝ} [Fact (IsOrliczSumKernel Γ)] {μ : Measure α} (p : OrliczSum E Φ Γ μ) :
    (OrliczSum.prodEquivL (𝕜 := 𝕜) p).2 = p.snd := rfl

/-- Inverse evaluation of `OrliczSum.prodEquivL`. -/
@[simp] theorem OrliczSum.prodEquivL_symm_apply {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)]
    {Γ : ℝ × ℝ → ℝ} [Fact (IsOrliczSumKernel Γ)] {μ : Measure α}
    (q : OrliczSpace E Φ μ × OrliczSpace E Φ μ) :
    (OrliczSum.prodEquivL (𝕜 := 𝕜) (Γ := Γ)).symm q = ⟨q.1, q.2⟩ := rfl

end AbsAddIdentification

end MeasureTheory
