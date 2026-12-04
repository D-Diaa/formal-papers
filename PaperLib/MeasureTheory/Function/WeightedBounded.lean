module

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.Probability.Kernel.MeasurableIntegral

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Weighted Bounded Measurable Spaces $B^\infty_{\mathcal{K}}(X)$

The weighted Banach space $B^\infty_{\mathcal{K}}(X)$ (`MeasureTheory.WeightedBoundedMap K`)
consists of measurable functions `f : X → ℝ` satisfying `∃ C ≥ 0, ∀ x, |f x| ≤ C * K x` for a
weight `K : X → ℝ`, endowed with pointwise operations and the gauge norm
`‖f‖ := sInf {C : ℝ | 0 ≤ C ∧ ∀ x, |f x| ≤ C * K x}` (matching `⨆ x, |f x| / K x` when `0 < K`,
and collapsing to `{0}` if `K` takes any negative value). We establish:
1. `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`, and norm-calculus API (`norm_nonneg`,
   `abs_apply_le_norm_mul`, `norm_le_iff`, `norm_eq_iSup_div`).
2. Constructors and embeddings: `ofFunction`, `const` / `constCLM`, `weight`, the contractive
   inclusion `ofBoundedBorelMap : BoundedBorelMap X ℝ →L[ℝ] WeightedBoundedMap K` (`1 ≤ K`),
   and Bochner integrability `integrable` with `integralCLM` (`Integrable K μ`).
3. Markov kernel operators `kernelOp` / `kernelCLM` under Lyapunov drift
   `∫ y, K y ∂(κ x) ≤ a * K x + b` (`a, b ≥ 0`, `1 ≤ K`), centering projection `centerCLM`,
   commutation `centerCLM_kernelCLM_comm` under `κ.Invariant μ`, and quantitative contraction
   bounds from `ProbabilityTheory.weightedTVDist`.
4. Concrete witnesses on `ℝ` with `K x = 1 + x ^ 2`: `idQuadraticWeighted` (`‖·‖ = 1 / 2`),
   `not_exists_bound_cube_quadratic` (`x ↦ x ^ 3`), and a `resetMixtureKernel` contraction.

## Main declarations

* `MeasureTheory.WeightedBoundedMap`, `MeasureTheory.WeightedBoundedMap.ofFunction`,
  `MeasureTheory.WeightedBoundedMap.instNormedAddCommGroup`,
  `MeasureTheory.WeightedBoundedMap.instNormedSpace`,
  `MeasureTheory.WeightedBoundedMap.instCompleteSpace`,
  `MeasureTheory.WeightedBoundedMap.norm_nonneg`,
  `MeasureTheory.WeightedBoundedMap.abs_apply_le_norm_mul`,
  `MeasureTheory.WeightedBoundedMap.norm_le_iff`,
  `MeasureTheory.WeightedBoundedMap.norm_eq_iSup_div`.
* `MeasureTheory.WeightedBoundedMap.const`, `MeasureTheory.WeightedBoundedMap.constCLM`,
  `MeasureTheory.WeightedBoundedMap.weight`, `MeasureTheory.WeightedBoundedMap.ofBoundedBorelMap`,
  `MeasureTheory.WeightedBoundedMap.integrable`,
  `MeasureTheory.WeightedBoundedMap.abs_integral_le_norm_mul_integral`,
  `MeasureTheory.WeightedBoundedMap.integralCLM`.
* `MeasureTheory.WeightedBoundedMap.kernelOp`, `MeasureTheory.WeightedBoundedMap.norm_kernelOp_le`,
  `MeasureTheory.WeightedBoundedMap.kernelCLM`,
  `MeasureTheory.WeightedBoundedMap.norm_kernelCLM_le`,
  `MeasureTheory.WeightedBoundedMap.kernelCLM_pow_apply`,
  `MeasureTheory.WeightedBoundedMap.centerCLM`, `MeasureTheory.WeightedBoundedMap.centerCLM_idem`,
  `MeasureTheory.WeightedBoundedMap.centerCLM_kernelCLM_comm`,
  `MeasureTheory.WeightedBoundedMap.norm_kernelCLM_sub_const_integral_le_of_weightedTVDist`,
  `MeasureTheory.WeightedBoundedMap.norm_kernelCLM_pow_sub_const_integral_le_of_weightedTVDist`.
* `MeasureTheory.WeightedBoundedMap.idQuadraticWeighted`,
  `MeasureTheory.WeightedBoundedMap.norm_idQuadraticWeighted`,
  `MeasureTheory.WeightedBoundedMap.not_exists_bound_cube_quadratic`,
  `MeasureTheory.WeightedBoundedMap.exists_resetMixture_kernelCLM_contraction_quadratic`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- The space $B^\infty_{\mathcal{K}}(X)$ of measurable real-valued functions `f : X → ℝ` bounded
in absolute value by a nonnegative multiple of a weight function `K : X → ℝ`. -/
structure WeightedBoundedMap {X : Type*} [MeasurableSpace X] (K : X → ℝ) where
  /-- The underlying real-valued function. -/
  toFun : X → ℝ
  /-- Measurability of the underlying function. -/
  measurable_toFun : Measurable toFun
  /-- Existence of a nonnegative constant `C` such that `|toFun x| ≤ C * K x` for all `x`. -/
  exists_bound' : ∃ C ≥ 0, ∀ x, |toFun x| ≤ C * K x

namespace WeightedBoundedMap

section Basic

variable {X : Type*} [MeasurableSpace X] {K : X → ℝ}

/-- Coercion of a weighted bounded map to its underlying function `X → ℝ`. -/
instance instFunLike : FunLike (WeightedBoundedMap K) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Equational identity between the stored field `toFun` and function coercion. -/
theorem toFun_eq_coe (f : WeightedBoundedMap K) : f.toFun = f := rfl

/-- Coercion to `X → ℝ` determines a weighted bounded map uniquely. -/
theorem coe_injective : Function.Injective (DFunLike.coe : WeightedBoundedMap K → X → ℝ) :=
  DFunLike.coe_injective

/-- Two weighted bounded maps are equal if and only if they agree pointwise. -/
@[ext] theorem ext {f g : WeightedBoundedMap K} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of a weighted bounded map is measurable. -/
@[fun_prop] protected theorem measurable (f : WeightedBoundedMap K) : Measurable f :=
  f.measurable_toFun

/-- Every weighted bounded map admits a nonnegative weighted growth constant. -/
protected theorem exists_bound (f : WeightedBoundedMap K) : ∃ C ≥ 0, ∀ x, |f x| ≤ C * K x :=
  f.exists_bound'

/-- Bundle a measurable function `f : X → ℝ` together with a weighted growth bound. -/
@[expose]
def ofFunction (f : X → ℝ) (hf : Measurable f)
    (hbound : ∃ C ≥ 0, ∀ x, |f x| ≤ C * K x) : WeightedBoundedMap K :=
  ⟨f, hf, hbound⟩

/-- Definitional unfolding of `WeightedBoundedMap.ofFunction`. -/
theorem ofFunction_def (f : X → ℝ) (hf : Measurable f)
    (hbound : ∃ C ≥ 0, ∀ x, |f x| ≤ C * K x) :
    (ofFunction f hf hbound : X → ℝ) = f := rfl

@[simp, grind =]
theorem ofFunction_apply (f : X → ℝ) (hf : Measurable f)
    (hbound : ∃ C ≥ 0, ∀ x, |f x| ≤ C * K x) (x : X) :
    ofFunction f hf hbound x = f x := rfl

/-- Zero element of `WeightedBoundedMap K`. -/
instance instZero : Zero (WeightedBoundedMap K) where
  zero := ⟨0, measurable_const, ⟨0, le_rfl, fun x ↦ by simp⟩⟩

@[simp] theorem coe_zero : ⇑(0 : WeightedBoundedMap K) = 0 := rfl

@[simp] theorem zero_apply (x : X) : (0 : WeightedBoundedMap K) x = 0 := rfl

/-- Pointwise addition on `WeightedBoundedMap K`. -/
instance instAdd : Add (WeightedBoundedMap K) where
  add f g :=
    ⟨fun x ↦ f x + g x, f.measurable.add g.measurable, by
      obtain ⟨Cf, hCf, hbf⟩ := f.exists_bound
      obtain ⟨Cg, hCg, hbg⟩ := g.exists_bound
      refine ⟨Cf + Cg, add_nonneg hCf hCg, fun x ↦ ?_⟩
      calc
        |f x + g x| ≤ |f x| + |g x| := abs_add_le (f x) (g x)
        _ ≤ Cf * K x + Cg * K x := add_le_add (hbf x) (hbg x)
        _ = (Cf + Cg) * K x := (add_mul Cf Cg (K x)).symm⟩

@[simp] theorem coe_add (f g : WeightedBoundedMap K) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] theorem add_apply (f g : WeightedBoundedMap K) (x : X) : (f + g) x = f x + g x := rfl

/-- Pointwise negation on `WeightedBoundedMap K`. -/
instance instNeg : Neg (WeightedBoundedMap K) where
  neg f :=
    ⟨fun x ↦ -f x, f.measurable.neg, by
      obtain ⟨C, hC, hb⟩ := f.exists_bound
      exact ⟨C, hC, fun x ↦ by simpa only [abs_neg] using hb x⟩⟩

@[simp] theorem coe_neg (f : WeightedBoundedMap K) : ⇑(-f) = -⇑f := rfl

@[simp] theorem neg_apply (f : WeightedBoundedMap K) (x : X) : (-f) x = -f x := rfl

/-- Pointwise subtraction on `WeightedBoundedMap K`. -/
instance instSub : Sub (WeightedBoundedMap K) where
  sub f g :=
    ⟨fun x ↦ f x - g x, f.measurable.sub g.measurable, by
      obtain ⟨Cf, hCf, hbf⟩ := f.exists_bound
      obtain ⟨Cg, hCg, hbg⟩ := g.exists_bound
      refine ⟨Cf + Cg, add_nonneg hCf hCg, fun x ↦ ?_⟩
      calc
        |f x - g x| ≤ |f x| + |g x| := abs_sub (f x) (g x)
        _ ≤ Cf * K x + Cg * K x := add_le_add (hbf x) (hbg x)
        _ = (Cf + Cg) * K x := (add_mul Cf Cg (K x)).symm⟩

@[simp] theorem coe_sub (f g : WeightedBoundedMap K) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] theorem sub_apply (f g : WeightedBoundedMap K) (x : X) : (f - g) x = f x - g x := rfl

/-- Pointwise real scalar multiplication on `WeightedBoundedMap K`. -/
instance instSMul : SMul ℝ (WeightedBoundedMap K) where
  smul c f :=
    ⟨fun x ↦ c * f x, measurable_const.mul f.measurable, by
      obtain ⟨C, hC, hb⟩ := f.exists_bound
      refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦ ?_⟩
      calc
        |c * f x| = |c| * |f x| := abs_mul c (f x)
        _ ≤ |c| * (C * K x) := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)
        _ = (|c| * C) * K x := (mul_assoc |c| C (K x)).symm⟩

@[simp] theorem coe_smul (c : ℝ) (f : WeightedBoundedMap K) : ⇑(c • f) = c • ⇑f := rfl

@[simp] theorem smul_apply (c : ℝ) (f : WeightedBoundedMap K) (x : X) : (c • f) x = c * f x := rfl

/-- Additive commutative group structure on `WeightedBoundedMap K`. -/
instance instAddCommGroup : AddCommGroup (WeightedBoundedMap K) where
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `WeightedBoundedMap K`. -/
instance instModule : Module ℝ (WeightedBoundedMap K) where
  one_smul f := ext fun x ↦ one_mul (f x)
  mul_smul a b f := ext fun x ↦ mul_assoc a b (f x)
  smul_zero a := ext fun _ ↦ mul_zero a
  smul_add a f g := ext fun x ↦ mul_add a (f x) (g x)
  add_smul a b f := ext fun x ↦ add_mul a b (f x)
  zero_smul f := ext fun x ↦ zero_mul (f x)

end Basic

section NormedSpace

variable {X : Type*} [MeasurableSpace X] {K : X → ℝ}

/-- Weighted gauge norm on `WeightedBoundedMap K`:
`‖f‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x, |f x| ≤ C * K x}`. -/
instance instNorm : Norm (WeightedBoundedMap K) where
  norm f := sInf {C : ℝ | 0 ≤ C ∧ ∀ x, |f x| ≤ C * K x}

/-- Definitional unfolding of the norm on `WeightedBoundedMap K`. -/
theorem norm_def (f : WeightedBoundedMap K) :
    ‖f‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x, |f x| ≤ C * K x} := rfl

private lemma bddBelow_admissible (f : WeightedBoundedMap K) :
    BddBelow {C : ℝ | 0 ≤ C ∧ ∀ x, |f x| ≤ C * K x} :=
  ⟨0, fun _ hC ↦ hC.1⟩

private lemma eq_zero_of_exists_weight_lt_zero (hneg : ∃ x₀, K x₀ < 0)
    (f : WeightedBoundedMap K) : f = 0 ∧ ‖f‖ = 0 := by
  obtain ⟨x₀, hx₀⟩ := hneg
  have hall0 : ∀ C ∈ {C : ℝ | 0 ≤ C ∧ ∀ x, |f x| ≤ C * K x}, C = 0 := by
    intro C ⟨hC0, hCb⟩
    have h1 : 0 ≤ C * K x₀ := (abs_nonneg (f x₀)).trans (hCb x₀)
    have h2 : C * K x₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC0 hx₀.le
    exact (mul_eq_zero.mp (le_antisymm h2 h1)).resolve_right hx₀.ne
  obtain ⟨C₀, hC₀⟩ := f.exists_bound
  have hC₀_eq : C₀ = 0 := hall0 C₀ hC₀
  have hf0 : f = 0 := by
    ext x
    have hx := hC₀.2 x
    rw [hC₀_eq, zero_mul] at hx
    exact abs_nonpos_iff.mp hx
  have hnorm0 : ‖f‖ = 0 := by
    rw [norm_def]
    refine le_antisymm ?_ (le_csInf f.exists_bound fun _ h ↦ h.1)
    exact (csInf_le (bddBelow_admissible f) hC₀).trans hC₀_eq.le
  exact ⟨hf0, hnorm0⟩

/-- Nonnegativity of the weighted norm on `WeightedBoundedMap K`. -/
theorem norm_nonneg (f : WeightedBoundedMap K) : 0 ≤ ‖f‖ :=
  le_csInf f.exists_bound fun _ hC ↦ hC.1

/-- Pointwise weighted growth bound `|f x| ≤ ‖f‖ * K x`. -/
theorem abs_apply_le_norm_mul (f : WeightedBoundedMap K) (x : X) :
    |f x| ≤ ‖f‖ * K x := by
  rcases lt_trichotomy (K x) 0 with hxneg | hx0 | hxpos
  · have ⟨hf0, hnorm0⟩ := eq_zero_of_exists_weight_lt_zero ⟨x, hxneg⟩ f
    rw [hnorm0, hf0]
    simp
  · obtain ⟨C, _, hCb⟩ := f.exists_bound
    have hfx : |f x| ≤ 0 := by simpa [hx0] using hCb x
    simp [hx0, abs_nonpos_iff.mp hfx]
  · have hle : |f x| / K x ≤ ‖f‖ := by
      rw [norm_def]
      refine le_csInf f.exists_bound fun C hC ↦ ?_
      exact (div_le_iff₀ hxpos).mpr (hC.2 x)
    exact (div_le_iff₀ hxpos).mp hle

/-- If `0 ≤ C` and `∀ x, |f x| ≤ C * K x`, then `‖f‖ ≤ C`. -/
theorem norm_le_of_forall_le {f : WeightedBoundedMap K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, |f x| ≤ C * K x) : ‖f‖ ≤ C :=
  csInf_le (bddBelow_admissible f) ⟨hC, h⟩

/-- Characterization of `‖f‖ ≤ C` for `0 ≤ C` by `∀ x, |f x| ≤ C * K x` when `0 ≤ K`
pointwise. -/
theorem norm_le_iff (hK : ∀ x, 0 ≤ K x) {f : WeightedBoundedMap K} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x, |f x| ≤ C * K x :=
  ⟨fun h x ↦ (abs_apply_le_norm_mul f x).trans (mul_le_mul_of_nonneg_right h (hK x)),
    norm_le_of_forall_le hC⟩

private lemma norm_zero_aux : ‖(0 : WeightedBoundedMap K)‖ = 0 :=
  le_antisymm (norm_le_of_forall_le le_rfl fun x ↦ by simp) (norm_nonneg 0)

private lemma norm_smul_aux (c : ℝ) (f : WeightedBoundedMap K) :
    ‖c • f‖ = |c| * ‖f‖ := by
  by_cases hK : ∀ x, 0 ≤ K x
  · refine le_antisymm ?_ ?_
    · refine (norm_le_iff hK (mul_nonneg (abs_nonneg c) (norm_nonneg f))).mpr fun x ↦ ?_
      calc
        |(c • f) x| = |c| * |f x| := by rw [smul_apply, abs_mul]
        _ ≤ |c| * (‖f‖ * K x) :=
          mul_le_mul_of_nonneg_left (abs_apply_le_norm_mul f x) (abs_nonneg c)
        _ = (|c| * ‖f‖) * K x := (mul_assoc _ _ _).symm
    · by_cases hc : c = 0
      · simp [hc, norm_zero_aux]
      · have hc_pos : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' hc_pos]
        refine (norm_le_iff hK (div_nonneg (norm_nonneg (c • f)) hc_pos.le)).mpr fun x ↦ ?_
        have h := abs_apply_le_norm_mul (c • f) x
        rw [smul_apply, abs_mul] at h
        calc
          |f x| = (|c| * |f x|) / |c| := (mul_div_cancel_left₀ |f x| hc_pos.ne').symm
          _ ≤ (‖c • f‖ * K x) / |c| := div_le_div_of_nonneg_right h hc_pos.le
          _ = (‖c • f‖ / |c|) * K x := (div_mul_eq_mul_div _ _ _).symm
  · push Not at hK
    rw [(eq_zero_of_exists_weight_lt_zero hK (c • f)).2,
      (eq_zero_of_exists_weight_lt_zero hK f).2, mul_zero]

private lemma norm_add_le_aux (f g : WeightedBoundedMap K) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  refine norm_le_of_forall_le (add_nonneg (norm_nonneg f) (norm_nonneg g)) fun x ↦ ?_
  calc
    |(f + g) x| ≤ |f x| + |g x| := abs_add_le (f x) (g x)
    _ ≤ ‖f‖ * K x + ‖g‖ * K x := add_le_add (abs_apply_le_norm_mul f x) (abs_apply_le_norm_mul g x)
    _ = (‖f‖ + ‖g‖) * K x := (add_mul ‖f‖ ‖g‖ (K x)).symm

private lemma eq_zero_of_norm_eq_zero_aux (f : WeightedBoundedMap K) (hf : ‖f‖ = 0) :
    f = 0 := by
  ext x
  have h1 : |f x| ≤ 0 := by simpa [hf] using abs_apply_le_norm_mul f x
  exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))

/-- Core normed-space axioms for `WeightedBoundedMap K`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (WeightedBoundedMap K) where
  norm_nonneg := norm_nonneg
  norm_eq_zero_iff f := ⟨eq_zero_of_norm_eq_zero_aux f, fun h ↦ h ▸ norm_zero_aux⟩
  norm_smul c f := by simpa [Real.norm_eq_abs] using norm_smul_aux c f
  norm_triangle := norm_add_le_aux

/-- Normed additive commutative group structure on `WeightedBoundedMap K`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedBoundedMap K) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed space structure on `WeightedBoundedMap K`. -/
instance instNormedSpace : NormedSpace ℝ (WeightedBoundedMap K) :=
  NormedSpace.ofCore normedSpaceCore

/-- On an empty domain every weighted bounded map has norm zero. -/
theorem norm_eq_zero_of_empty [IsEmpty X] (f : WeightedBoundedMap K) : ‖f‖ = 0 := by
  have hf : f = 0 := ext fun x ↦ IsEmpty.elim ‹IsEmpty X› x
  simp [hf]

/-- Pointwise weighted difference bound `|f x - g x| ≤ dist f g * K x`. -/
theorem abs_sub_le_dist_mul (f g : WeightedBoundedMap K) (x : X) :
    |f x - g x| ≤ dist f g * K x := by
  simpa [dist_eq_norm, sub_apply] using abs_apply_le_norm_mul (f - g) x

/-- Characterization of `dist f g ≤ C` for `0 ≤ C` by `∀ x, |f x - g x| ≤ C * K x` when
`0 ≤ K` pointwise. -/
theorem dist_le_iff (hK : ∀ x, 0 ≤ K x) {f g : WeightedBoundedMap K} {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ x, |f x - g x| ≤ C * K x := by
  rw [dist_eq_norm, norm_le_iff hK hC]
  rfl

/-- Convergence in `WeightedBoundedMap K` implies pointwise convergence at every `x : X`. -/
theorem tendsto_apply_of_tendsto {ι : Type*} {l : Filter ι} {u : ι → WeightedBoundedMap K}
    {f : WeightedBoundedMap K} (h : Tendsto u l (𝓝 f)) (x : X) :
    Tendsto (fun n ↦ u n x) l (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  rcases le_or_gt (K x) 0 with hx0 | hxpos
  · filter_upwards with n
    have hle : |u n x - f x| ≤ 0 :=
      (abs_sub_le_dist_mul (u n) f x).trans (mul_nonpos_of_nonneg_of_nonpos dist_nonneg hx0)
    simpa [Real.dist_eq, abs_nonpos_iff.mp hle] using hε
  · filter_upwards [h (ε / K x) (div_pos hε hxpos)] with n hn
    rw [Real.dist_eq]
    calc
      |u n x - f x| ≤ dist (u n) f * K x := abs_sub_le_dist_mul (u n) f x
      _ < (ε / K x) * K x := mul_lt_mul_of_pos_right hn hxpos
      _ = ε := div_mul_cancel₀ ε hxpos.ne'

/-- Pointwise evaluation `f ↦ f x` is continuous on `WeightedBoundedMap K`. -/
theorem continuous_apply (x : X) : Continuous fun f : WeightedBoundedMap K ↦ f x :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_apply_of_tendsto tendsto_id x

/-- Completeness of `WeightedBoundedMap K` (Banach space) for any weight `K : X → ℝ`. -/
instance instCompleteSpace : CompleteSpace (WeightedBoundedMap K) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  by_cases hK : ∀ x, 0 ≤ K x
  · have hpt_cauchy : ∀ x : X, CauchySeq fun n ↦ u n x := by
      intro x
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      rcases eq_or_lt_of_le (hK x) with hx0 | hxpos
      · refine ⟨0, fun m _ n _ ↦ ?_⟩
        have hle : |u m x - u n x| ≤ 0 := by
          simpa [← hx0] using abs_sub_le_dist_mul (u m) (u n) x
        simpa [Real.dist_eq, abs_nonpos_iff.mp hle] using hε
      · obtain ⟨N, hN⟩ := hu (ε / K x) (div_pos hε hxpos)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [Real.dist_eq]
        calc
          |u m x - u n x| ≤ dist (u m) (u n) * K x := abs_sub_le_dist_mul (u m) (u n) x
          _ < (ε / K x) * K x := mul_lt_mul_of_pos_right (hN m hm n hn) hxpos
          _ = ε := div_mul_cancel₀ ε hxpos.ne'
    choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
    have hg_meas : Measurable g :=
      measurable_of_tendsto_metrizable (fun n ↦ (u n).measurable) (tendsto_pi_nhds.mpr hg)
    have hbound : ∃ C ≥ 0, ∀ x, |g x| ≤ C * K x := by
      rw [Metric.cauchySeq_iff] at hu
      obtain ⟨N, hN⟩ := hu 1 zero_lt_one
      refine ⟨‖u N‖ + 1, add_nonneg (norm_nonneg (u N)) zero_le_one, fun x ↦ ?_⟩
      have hlim : Tendsto (fun n ↦ |u n x|) atTop (𝓝 |g x|) :=
        continuous_abs.continuousAt.tendsto.comp (hg x)
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hdiff : |u n x - u N x| ≤ K x := by
        have h1 : |u n x - u N x| ≤ dist (u n) (u N) * K x := abs_sub_le_dist_mul (u n) (u N) x
        have h2 : dist (u n) (u N) ≤ 1 := (hN n hn N le_rfl).le
        exact h1.trans ((mul_le_mul_of_nonneg_right h2 (hK x)).trans_eq (one_mul (K x)))
      have htri : |u n x| ≤ |u N x| + |u n x - u N x| := by
        simpa [add_sub_cancel] using abs_add_le (u N x) (u n x - u N x)
      calc
        |u n x| ≤ |u N x| + |u n x - u N x| := htri
        _ ≤ ‖u N‖ * K x + K x := add_le_add (abs_apply_le_norm_mul (u N) x) hdiff
        _ = (‖u N‖ + 1) * K x := by ring
    let f : WeightedBoundedMap K := ⟨g, hg_meas, hbound⟩
    refine ⟨f, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : dist (u n) f ≤ ε / 2 := by
      refine (dist_le_iff hK (half_pos hε).le).mpr fun x ↦ ?_
      have hlim : Tendsto (fun m ↦ |u n x - u m x|) atTop (𝓝 |u n x - g x|) :=
        continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hg x))
      change |u n x - g x| ≤ (ε / 2) * K x
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      calc
        |u n x - u m x| ≤ dist (u n) (u m) * K x := abs_sub_le_dist_mul (u n) (u m) x
        _ ≤ (ε / 2) * K x := mul_le_mul_of_nonneg_right (hN n hn m hm).le (hK x)
    linarith
  · push Not at hK
    refine ⟨0, tendsto_const_nhds.congr fun n ↦ ?_⟩
    exact (eq_zero_of_exists_weight_lt_zero hK (u n)).1.symm

/-- When `K` is pointwise strictly positive, `‖f‖ = ⨆ x, |f x| / K x`. -/
theorem norm_eq_iSup_div (hK : ∀ x, 0 < K x) (f : WeightedBoundedMap K) :
    ‖f‖ = ⨆ x, |f x| / K x := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp [norm_eq_zero_of_empty f]
  · have hbdd : BddAbove (Set.range fun x : X ↦ |f x| / K x) := by
      obtain ⟨C, _, hC⟩ := f.exists_bound
      refine ⟨C, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact (div_le_iff₀ (hK x)).mpr (hC x)
    refine le_antisymm ?_ ?_
    · obtain ⟨x₀⟩ := hNonempty
      have h0 : 0 ≤ ⨆ x, |f x| / K x :=
        (div_nonneg (abs_nonneg _) (hK x₀).le).trans (le_ciSup hbdd x₀)
      refine norm_le_of_forall_le h0 fun x ↦ ?_
      exact (div_le_iff₀ (hK x)).mp (le_ciSup hbdd x)
    · refine ciSup_le fun x ↦ ?_
      exact (div_le_iff₀ (hK x)).mpr (abs_apply_le_norm_mul f x)

end NormedSpace

section Constructors

variable {X : Type*} [MeasurableSpace X] {K : X → ℝ}

/-- Constant functions belong to `WeightedBoundedMap K` whenever `∀ x, 1 ≤ K x`. -/
@[expose]
def const (hK : ∀ x, 1 ≤ K x) (c : ℝ) : WeightedBoundedMap K :=
  ofFunction (fun _ ↦ c) measurable_const
    ⟨|c|, abs_nonneg c, fun x ↦ by
      simpa using mul_le_mul_of_nonneg_left (hK x) (abs_nonneg c)⟩

@[simp] theorem const_apply (hK : ∀ x, 1 ≤ K x) (c : ℝ) (x : X) :
    const hK c x = c := rfl

/-- The norm of a constant weighted bounded map is at most `|c|`. -/
theorem norm_const_le (hK : ∀ x, 1 ≤ K x) (c : ℝ) : ‖const hK c‖ ≤ |c| :=
  norm_le_of_forall_le (abs_nonneg c) fun x ↦ by
    simpa [const_apply] using mul_le_mul_of_nonneg_left (hK x) (abs_nonneg c)

@[simp] theorem const_zero (hK : ∀ x, 1 ≤ K x) : const hK 0 = 0 := by
  ext x; rfl

@[simp] theorem const_add (hK : ∀ x, 1 ≤ K x) (c d : ℝ) :
    const hK (c + d) = const hK c + const hK d := by
  ext x; rfl

@[simp] theorem const_neg (hK : ∀ x, 1 ≤ K x) (c : ℝ) :
    const hK (-c) = -const hK c := by
  ext x; rfl

@[simp] theorem const_sub (hK : ∀ x, 1 ≤ K x) (c d : ℝ) :
    const hK (c - d) = const hK c - const hK d := by
  ext x; rfl

@[simp] theorem const_smul (hK : ∀ x, 1 ≤ K x) (a c : ℝ) :
    const hK (a * c) = a • const hK c := by
  ext x; rfl

/-- Constant map embedding `ℝ →L[ℝ] WeightedBoundedMap K` when `∀ x, 1 ≤ K x`. -/
@[expose]
def constCLM (hK : ∀ x, 1 ≤ K x) : ℝ →L[ℝ] WeightedBoundedMap K :=
  LinearMap.mkContinuous
    { toFun := const hK
      map_add' := const_add hK
      map_smul' := const_smul hK }
    1 fun c ↦ by
      simpa [Real.norm_eq_abs, one_mul] using norm_const_le hK c

@[simp] theorem constCLM_apply (hK : ∀ x, 1 ≤ K x) (c : ℝ) :
    constCLM hK c = const hK c := rfl

/-- The constant-map embedding `constCLM hK` has operator norm at most `1`. -/
theorem norm_constCLM_le (hK : ∀ x, 1 ≤ K x) : ‖constCLM hK‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The weight `K` itself viewed as an element of `WeightedBoundedMap K` when `K` is measurable
and nonnegative pointwise. -/
@[expose]
def weight (hKm : Measurable K) (hK0 : ∀ x, 0 ≤ K x) : WeightedBoundedMap K :=
  ofFunction K hKm ⟨1, zero_le_one, fun x ↦ by rw [one_mul, abs_of_nonneg (hK0 x)]⟩

@[simp] theorem weight_apply (hKm : Measurable K) (hK0 : ∀ x, 0 ≤ K x) (x : X) :
    weight hKm hK0 x = K x := rfl

/-- The weight element `weight hKm hK0` has norm at most `1`. -/
theorem norm_weight_le (hKm : Measurable K) (hK0 : ∀ x, 0 ≤ K x) :
    ‖weight hKm hK0‖ ≤ 1 :=
  norm_le_of_forall_le zero_le_one fun x ↦ by
    rw [weight_apply, one_mul, abs_of_nonneg (hK0 x)]

/-- If `K` is measurable, nonnegative, and strictly positive at some point, then `‖weight‖ = 1`. -/
theorem norm_weight_eq_one (hKm : Measurable K) (hK0 : ∀ x, 0 ≤ K x) (hpos : ∃ x, 0 < K x) :
    ‖weight hKm hK0‖ = 1 := by
  refine le_antisymm (norm_weight_le hKm hK0) ?_
  obtain ⟨x, hx⟩ := hpos
  have h := abs_apply_le_norm_mul (weight hKm hK0) x
  rw [weight_apply, abs_of_pos hx] at h
  exact le_of_mul_le_mul_right (by simpa [one_mul] using h) hx

/-- Continuous `ℝ`-linear inclusion `BoundedBorelMap X ℝ →L[ℝ] WeightedBoundedMap K` when
`∀ x, 1 ≤ K x`, with operator norm at most `1`. -/
@[expose]
def ofBoundedBorelMap (hK : ∀ x, 1 ≤ K x) :
    BoundedBorelMap X ℝ →L[ℝ] WeightedBoundedMap K :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ofFunction f f.measurable ⟨‖f‖, _root_.norm_nonneg f, fun x ↦ by
          rw [← Real.norm_eq_abs]
          exact (f.norm_coe_le_norm x).trans <|
            (mul_one ‖f‖).symm.trans_le (mul_le_mul_of_nonneg_left (hK x) (_root_.norm_nonneg f))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul]
      refine norm_le_of_forall_le (_root_.norm_nonneg f) fun x ↦ ?_
      change |f x| ≤ ‖f‖ * K x
      rw [← Real.norm_eq_abs]
      exact (f.norm_coe_le_norm x).trans <|
        (mul_one ‖f‖).symm.trans_le (mul_le_mul_of_nonneg_left (hK x) (_root_.norm_nonneg f))

@[simp] theorem ofBoundedBorelMap_apply (hK : ∀ x, 1 ≤ K x)
    (f : BoundedBorelMap X ℝ) (x : X) :
    ofBoundedBorelMap hK f x = f x := rfl

/-- The inclusion `ofBoundedBorelMap hK` has operator norm at most `1`. -/
theorem norm_ofBoundedBorelMap_le (hK : ∀ x, 1 ≤ K x) :
    ‖ofBoundedBorelMap hK‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every `f : WeightedBoundedMap K` is Bochner integrable against any measure `μ` making `K`
integrable. -/
theorem integrable (f : WeightedBoundedMap K) {μ : Measure X} (hKμ : Integrable K μ) :
    Integrable f μ := by
  refine (hKμ.const_mul ‖f‖).mono' f.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact f.abs_apply_le_norm_mul x

/-- Integral bound `|∫ x, f x ∂μ| ≤ ‖f‖ * ∫ x, K x ∂μ` whenever `Integrable K μ`. -/
theorem abs_integral_le_norm_mul_integral (f : WeightedBoundedMap K) {μ : Measure X}
    (hKμ : Integrable K μ) :
    |∫ x, f x ∂μ| ≤ ‖f‖ * ∫ x, K x ∂μ := by
  calc
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ f x) (μ := μ)
    _ ≤ ∫ x, ‖f‖ * K x ∂μ :=
      integral_mono (f.integrable hKμ).abs (hKμ.const_mul ‖f‖) f.abs_apply_le_norm_mul
    _ = ‖f‖ * ∫ x, K x ∂μ := integral_const_mul _ _

/-- Integration against a measure `μ` with `Integrable K μ` as a continuous `ℝ`-linear
functional `WeightedBoundedMap K →L[ℝ] ℝ`. -/
@[expose]
def integralCLM (μ : Measure X) (hKμ : Integrable K μ) : WeightedBoundedMap K →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f g ↦ integral_add (f.integrable hKμ) (g.integrable hKμ)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_apply, smul_eq_mul]
        exact integral_const_mul c (fun x ↦ f x) }
    (max (∫ x, K x ∂μ) 0) fun f ↦ by
      rw [Real.norm_eq_abs]
      calc
        |∫ x, f x ∂μ| ≤ ‖f‖ * ∫ x, K x ∂μ := f.abs_integral_le_norm_mul_integral hKμ
        _ ≤ ‖f‖ * max (∫ x, K x ∂μ) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg f)
        _ = max (∫ x, K x ∂μ) 0 * ‖f‖ := mul_comm _ _

@[simp] theorem integralCLM_apply (μ : Measure X) (hKμ : Integrable K μ)
    (f : WeightedBoundedMap K) :
    integralCLM μ hKμ f = ∫ x, f x ∂μ := rfl

/-- When `0 ≤ K` pointwise, `‖integralCLM μ hKμ‖ ≤ ∫ x, K x ∂μ`. -/
theorem norm_integralCLM_le (μ : Measure X) (hKμ : Integrable K μ) (hK0 : ∀ x, 0 ≤ K x) :
    ‖integralCLM μ hKμ‖ ≤ ∫ x, K x ∂μ :=
  (LinearMap.mkContinuous_norm_le (E := WeightedBoundedMap K) (F := ℝ) _
    (le_max_right (∫ x, K x ∂μ) 0) _).trans_eq (max_eq_left (integral_nonneg hK0))

end Constructors

section MarkovKernel

variable {X : Type*} [MeasurableSpace X] {K : X → ℝ}

private lemma integral_comp_measure {κ : Kernel X X} {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ z, f z ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [hcomp] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

/-- Action of a transition kernel `κ : Kernel X X` satisfying the Lyapunov drift bound
`∫ y, K y ∂(κ x) ≤ a * K x + b` (`a, b ≥ 0`, `1 ≤ K`) on `WeightedBoundedMap K`. -/
@[expose]
def kernelOp (κ : Kernel X X) (hK1 : ∀ x, 1 ≤ K x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b)
    (f : WeightedBoundedMap K) : WeightedBoundedMap K :=
  ofFunction (fun x ↦ ∫ y, f y ∂(κ x))
    (StronglyMeasurable.integral_kernel f.measurable.stronglyMeasurable).measurable
    ⟨(a + b) * ‖f‖, mul_nonneg (add_nonneg ha hb) (norm_nonneg f), fun x ↦ by
      have h1 := f.abs_integral_le_norm_mul_integral (hdrift x).1
      have h2 : ∫ y, K y ∂(κ x) ≤ (a + b) * K x := by
        calc
          ∫ y, K y ∂(κ x) ≤ a * K x + b := (hdrift x).2
          _ ≤ a * K x + b * K x := add_le_add_right (by nlinarith [hK1 x]) _
          _ = (a + b) * K x := (add_mul a b (K x)).symm
      calc
        |∫ y, f y ∂(κ x)| ≤ ‖f‖ * ∫ y, K y ∂(κ x) := h1
        _ ≤ ‖f‖ * ((a + b) * K x) := mul_le_mul_of_nonneg_left h2 (norm_nonneg f)
        _ = (a + b) * ‖f‖ * K x := by ring⟩

@[simp] theorem kernelOp_apply (κ : Kernel X X) (hK1 : ∀ x, 1 ≤ K x) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b)
    (f : WeightedBoundedMap K) (x : X) :
    kernelOp κ hK1 ha hb hdrift f x = ∫ y, f y ∂(κ x) := rfl

/-- Norm bound `‖kernelOp κ hK1 ha hb hdrift f‖ ≤ (a + b) * ‖f‖`. -/
theorem norm_kernelOp_le (κ : Kernel X X) (hK1 : ∀ x, 1 ≤ K x) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b)
    (f : WeightedBoundedMap K) :
    ‖kernelOp κ hK1 ha hb hdrift f‖ ≤ (a + b) * ‖f‖ := by
  refine norm_le_of_forall_le (mul_nonneg (add_nonneg ha hb) (norm_nonneg f)) fun x ↦ ?_
  have h1 := f.abs_integral_le_norm_mul_integral (hdrift x).1
  have h2 : ∫ y, K y ∂(κ x) ≤ (a + b) * K x := by
    calc
      ∫ y, K y ∂(κ x) ≤ a * K x + b := (hdrift x).2
      _ ≤ a * K x + b * K x := add_le_add_right (by nlinarith [hK1 x]) _
      _ = (a + b) * K x := (add_mul a b (K x)).symm
  calc
    |kernelOp κ hK1 ha hb hdrift f x| = |∫ y, f y ∂(κ x)| := rfl
    _ ≤ ‖f‖ * ∫ y, K y ∂(κ x) := h1
    _ ≤ ‖f‖ * ((a + b) * K x) := mul_le_mul_of_nonneg_left h2 (norm_nonneg f)
    _ = (a + b) * ‖f‖ * K x := by ring

/-- Bounded linear Markov operator `kernelCLM : WeightedBoundedMap K →L[ℝ] WeightedBoundedMap K`
induced by a transition kernel `κ` satisfying the Lyapunov drift bound
`∫ y, K y ∂(κ x) ≤ a * K x + b` (`a, b ≥ 0`, `1 ≤ K`). -/
@[expose]
def kernelCLM (κ : Kernel X X) (hK1 : ∀ x, 1 ≤ K x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b) :
    WeightedBoundedMap K →L[ℝ] WeightedBoundedMap K :=
  LinearMap.mkContinuous
    { toFun := kernelOp κ hK1 ha hb hdrift
      map_add' := fun f g ↦ by
        ext x
        simp only [kernelOp_apply, add_apply]
        exact integral_add (f.integrable (hdrift x).1) (g.integrable (hdrift x).1)
      map_smul' := fun c f ↦ by
        ext x
        simp only [kernelOp_apply, RingHom.id_apply, smul_apply]
        exact integral_const_mul c (fun y ↦ f y) }
    (a + b) (norm_kernelOp_le κ hK1 ha hb hdrift)

@[simp] theorem kernelCLM_apply (κ : Kernel X X) (hK1 : ∀ x, 1 ≤ K x) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b)
    (f : WeightedBoundedMap K) (x : X) :
    kernelCLM κ hK1 ha hb hdrift f x = ∫ y, f y ∂(κ x) := rfl

/-- Operator norm bound `‖kernelCLM κ hK1 ha hb hdrift‖ ≤ a + b`. -/
theorem norm_kernelCLM_le (κ : Kernel X X) (hK1 : ∀ x, 1 ≤ K x) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b) :
    ‖kernelCLM κ hK1 ha hb hdrift‖ ≤ a + b :=
  LinearMap.mkContinuous_norm_le _ (add_nonneg ha hb) _

/-- A Markov kernel operator fixes constant functions. -/
@[simp] theorem kernelCLM_const (κ : Kernel X X) [IsMarkovKernel κ] (hK1 : ∀ x, 1 ≤ K x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b) (c : ℝ) :
    kernelCLM κ hK1 ha hb hdrift (const hK1 c) = const hK1 c := by
  ext x
  simp [kernelCLM_apply, const_apply]

/-- Iterates of `kernelCLM` evaluate to integration against kernel powers `κ ^ n`. -/
theorem kernelCLM_pow_apply (κ : Kernel X X) (hK1 : ∀ x, 1 ≤ K x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b)
    (n : ℕ) (f : WeightedBoundedMap K) (x : X) :
    ((kernelCLM κ hK1 ha hb hdrift ^ n) f) x = ∫ y, f y ∂((κ ^ n) x) := by
  let T := kernelCLM κ hK1 ha hb hdrift
  suffices h : ∀ (m : ℕ) (g : WeightedBoundedMap K) (y : X),
      Integrable g ((κ ^ m) y) ∧ ((T ^ m) g) y = ∫ z, g z ∂((κ ^ m) y) from
    (h n f x).2
  intro m
  induction m with
  | zero =>
    intro g y
    have h0 : (κ ^ 0 : Kernel X X) y = Measure.dirac y := by
      simp [Kernel.one_def, Kernel.id_apply]
    rw [h0, pow_zero]
    exact ⟨integrable_dirac' g.measurable.stronglyMeasurable (by simp),
      (integral_dirac' g y g.measurable.stronglyMeasurable).symm⟩
  | succ m ih =>
    intro g y
    have hstep : (κ ^ (m + 1) : Kernel X X) y = (κ ^ m : Kernel X X) ∘ₘ (κ y) := by
      rw [pow_succ]
      exact Kernel.comp_apply (κ ^ m) κ y
    let gAbs : WeightedBoundedMap K :=
      ⟨fun z ↦ |g z|, continuous_abs.measurable.comp g.measurable, by
        obtain ⟨C, hC, hb⟩ := g.exists_bound
        exact ⟨C, hC, fun z ↦ by simpa only [abs_abs] using hb z⟩⟩
    have hint_outer : Integrable (fun w ↦ ∫ z, ‖g z‖ ∂((κ ^ m : Kernel X X) w)) (κ y) := by
      have heq : (fun w ↦ ∫ z, ‖g z‖ ∂((κ ^ m : Kernel X X) w)) = fun w ↦ ((T ^ m) gAbs) w := by
        ext w
        have hw : ∫ z, |g z| ∂((κ ^ m : Kernel X X) w) = ((T ^ m) gAbs) w := (ih gAbs w).2.symm
        simpa [Real.norm_eq_abs] using hw
      rw [heq]
      exact ((T ^ m) gAbs).integrable (hdrift y).1
    have hint_comp : Integrable g ((κ ^ m : Kernel X X) ∘ₘ (κ y)) :=
      (Measure.integrable_comp_iff g.measurable.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun w ↦ (ih g w).1, hint_outer⟩
    have hint_eq : ((T ^ (m + 1)) g) y = ∫ z, g z ∂((κ ^ (m + 1) : Kernel X X) y) := by
      rw [hstep, integral_comp_measure hint_comp]
      have hcongr :
          ∫ w, ∫ z, g z ∂((κ ^ m : Kernel X X) w) ∂(κ y) = ∫ w, ((T ^ m) g) w ∂(κ y) :=
        integral_congr_ae (ae_of_all _ fun w ↦ (ih g w).2.symm)
      rw [hcongr, pow_succ']
      rfl
    exact ⟨hstep ▸ hint_comp, hint_eq⟩

/-- Centering projection `centerCLM hK1 μ hKμ : f ↦ f - const hK1 (∫ y, f y ∂μ)` on
`WeightedBoundedMap K` for a measure `μ` with `Integrable K μ`. -/
@[expose]
def centerCLM (hK1 : ∀ x, 1 ≤ K x) (μ : Measure X) (hKμ : Integrable K μ) :
    WeightedBoundedMap K →L[ℝ] WeightedBoundedMap K :=
  ContinuousLinearMap.id ℝ (WeightedBoundedMap K) - (constCLM hK1).comp (integralCLM μ hKμ)

@[simp] theorem centerCLM_apply (hK1 : ∀ x, 1 ≤ K x) (μ : Measure X) (hKμ : Integrable K μ)
    (f : WeightedBoundedMap K) (x : X) :
    centerCLM hK1 μ hKμ f x = f x - ∫ y, f y ∂μ := rfl

/-- Operator norm bound `‖centerCLM hK1 μ hKμ‖ ≤ 1 + ∫ x, K x ∂μ`. -/
theorem norm_centerCLM_le (hK1 : ∀ x, 1 ≤ K x) (μ : Measure X) (hKμ : Integrable K μ) :
    ‖centerCLM hK1 μ hKμ‖ ≤ 1 + ∫ x, K x ∂μ := by
  have hK0 : ∀ x, 0 ≤ K x := fun x ↦ zero_le_one.trans (hK1 x)
  calc
    ‖centerCLM hK1 μ hKμ‖
        ≤ ‖ContinuousLinearMap.id ℝ (WeightedBoundedMap K)‖ +
          ‖(constCLM hK1).comp (integralCLM μ hKμ)‖ := norm_sub_le _ _
    _ ≤ 1 + ‖constCLM hK1‖ * ‖integralCLM μ hKμ‖ :=
      add_le_add (ContinuousLinearMap.norm_id_le) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ 1 + 1 * ∫ x, K x ∂μ := by
      gcongr
      · exact norm_constCLM_le hK1
      · exact norm_integralCLM_le μ hKμ hK0
    _ = 1 + ∫ x, K x ∂μ := by rw [one_mul]

/-- For a probability measure `μ`, centered functions have zero `μ`-integral. -/
theorem integralCLM_centerCLM (hK1 : ∀ x, 1 ≤ K x) (μ : Measure X)
    [IsProbabilityMeasure μ] (hKμ : Integrable K μ) (f : WeightedBoundedMap K) :
    ∫ x, centerCLM hK1 μ hKμ f x ∂μ = 0 := by
  simp only [centerCLM_apply]
  rw [integral_sub (f.integrable hKμ) (integrable_const _), integral_const, smul_eq_mul,
    Measure.real, measure_univ, ENNReal.toReal_one, one_mul, sub_self]

/-- For a probability measure `μ`, `centerCLM hK1 μ hKμ` is an idempotent projection. -/
theorem centerCLM_idem (hK1 : ∀ x, 1 ≤ K x) (μ : Measure X) [IsProbabilityMeasure μ]
    (hKμ : Integrable K μ) :
    (centerCLM hK1 μ hKμ).comp (centerCLM hK1 μ hKμ) = centerCLM hK1 μ hKμ := by
  ext f x
  rw [ContinuousLinearMap.comp_apply, centerCLM_apply, integralCLM_centerCLM, sub_zero]

/-- Invariance of `μ` under `κ` makes `kernelCLM` preserve `μ`-integrals. -/
theorem integral_kernelCLM_of_invariant (κ : Kernel X X) (hK1 : ∀ x, 1 ≤ K x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b)
    {μ : Measure X} (hKμ : Integrable K μ) (hinv : κ.Invariant μ)
    (f : WeightedBoundedMap K) :
    ∫ x, kernelCLM κ hK1 ha hb hdrift f x ∂μ = ∫ x, f x ∂μ := by
  have hfcomp : Integrable f (κ ∘ₘ μ) := by rw [hinv.def]; exact f.integrable hKμ
  calc
    ∫ x, kernelCLM κ hK1 ha hb hdrift f x ∂μ
        = ∫ x, ∫ y, f y ∂(κ x) ∂μ := rfl
    _ = ∫ z, f z ∂(κ ∘ₘ μ) := (integral_comp_measure hfcomp).symm
    _ = ∫ z, f z ∂μ := by rw [hinv.def]

/-- When `κ` is a Markov kernel with invariant measure `μ`, the centering projection `centerCLM`
commutes with `kernelCLM`. -/
theorem centerCLM_kernelCLM_comm (κ : Kernel X X) [IsMarkovKernel κ] (hK1 : ∀ x, 1 ≤ K x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b)
    (μ : Measure X) (hKμ : Integrable K μ) (hinv : κ.Invariant μ) :
    (centerCLM hK1 μ hKμ).comp (kernelCLM κ hK1 ha hb hdrift) =
      (kernelCLM κ hK1 ha hb hdrift).comp (centerCLM hK1 μ hKμ) := by
  ext f x
  simp only [ContinuousLinearMap.comp_apply, centerCLM_apply]
  rw [integral_kernelCLM_of_invariant κ hK1 ha hb hdrift hKμ hinv f]
  simp only [kernelCLM_apply, centerCLM_apply]
  rw [integral_sub (f.integrable (hdrift x).1) (integrable_const _)]
  simp

/-- Quantitative one-step error bound in `WeightedBoundedMap K` from a `weightedTVDist`
estimate: if `∀ x, weightedTVDist K (κ x) μ ≤ r * K x` with `0 ≤ r`, then
`‖kernelCLM f - const (∫ f dμ)‖ ≤ r * ‖f‖`. -/
theorem norm_kernelCLM_sub_const_integral_le_of_weightedTVDist
    (κ : Kernel X X) (hK1 : ∀ x, 1 ≤ K x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b)
    {μ : Measure X} (hKμ : Integrable K μ) {r : ℝ} (hr : 0 ≤ r)
    (htv : ∀ x, weightedTVDist K (κ x) μ ≤ r * K x) (f : WeightedBoundedMap K) :
    ‖kernelCLM κ hK1 ha hb hdrift f - const hK1 (∫ y, f y ∂μ)‖ ≤ r * ‖f‖ := by
  have hK0 : ∀ x, 0 ≤ K x := fun x ↦ zero_le_one.trans (hK1 x)
  refine (norm_le_iff hK0 (mul_nonneg hr (norm_nonneg f))).mpr fun x ↦ ?_
  rw [sub_apply, kernelCLM_apply, const_apply]
  rcases eq_or_lt_of_le (norm_nonneg f) with hnorm0 | hnormpos
  · have hf0 : f = 0 := norm_eq_zero.mp hnorm0.symm
    simp [hf0]
  · let h : X → ℝ := fun y ↦ ‖f‖⁻¹ * f y
    have hm : Measurable h := measurable_const.mul f.measurable
    have hle : ∀ y, |h y| ≤ K y := fun y ↦ by
      rw [show |h y| = ‖f‖⁻¹ * |f y| by simp [h, abs_mul, abs_of_pos (inv_pos.mpr hnormpos)]]
      calc
        ‖f‖⁻¹ * |f y| ≤ ‖f‖⁻¹ * (‖f‖ * K y) :=
          mul_le_mul_of_nonneg_left (f.abs_apply_le_norm_mul y) (inv_pos.mpr hnormpos).le
        _ = K y := by rw [← mul_assoc, inv_mul_cancel₀ hnormpos.ne', one_mul]
    have htv_h := (abs_integral_sub_le_weightedTVDist (hdrift x).1 hKμ hm hle).trans (htv x)
    have hscaled : ‖f‖⁻¹ * |(∫ y, f y ∂(κ x)) - ∫ y, f y ∂μ| ≤ r * K x := by
      calc
        ‖f‖⁻¹ * |(∫ y, f y ∂(κ x)) - ∫ y, f y ∂μ|
            = |‖f‖⁻¹ * (∫ y, f y ∂(κ x)) - ‖f‖⁻¹ * (∫ y, f y ∂μ)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hnormpos)]
        _ = |∫ y, h y ∂(κ x) - ∫ y, h y ∂μ| := by
          simp only [h, integral_const_mul]
        _ ≤ r * K x := htv_h
    calc
      |(∫ y, f y ∂(κ x)) - ∫ y, f y ∂μ|
          = ‖f‖ * (‖f‖⁻¹ * |(∫ y, f y ∂(κ x)) - ∫ y, f y ∂μ|) := by
        rw [← mul_assoc, mul_inv_cancel₀ hnormpos.ne', one_mul]
      _ ≤ ‖f‖ * (r * K x) := mul_le_mul_of_nonneg_left hscaled hnormpos.le
      _ = r * ‖f‖ * K x := by ring

/-- Geometric convergence of operator iterates `(kernelCLM κ) ^ n` toward the equilibrium
expectation `const (∫ f dμ)` under `weightedTVDist K (κ x) μ ≤ r * K x`. -/
theorem norm_kernelCLM_pow_sub_const_integral_le_of_weightedTVDist
    (κ : Kernel X X) [IsMarkovKernel κ] (hK1 : ∀ x, 1 ≤ K x) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hdrift : ∀ x, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ a * K x + b)
    {μ : Measure X} [IsProbabilityMeasure μ] (hKμ : Integrable K μ) (hinv : κ.Invariant μ)
    {r : ℝ} (hr : 0 ≤ r) (htv : ∀ x, weightedTVDist K (κ x) μ ≤ r * K x)
    (f : WeightedBoundedMap K) (n : ℕ) :
    ‖(kernelCLM κ hK1 ha hb hdrift ^ n) f - const hK1 (∫ y, f y ∂μ)‖ ≤
      r ^ n * ‖centerCLM hK1 μ hKμ f‖ := by
  let T := kernelCLM κ hK1 ha hb hdrift
  let P := centerCLM hK1 μ hKμ
  have hpow_sub : ∀ k : ℕ, (T ^ k) f - const hK1 (∫ y, f y ∂μ) = (T ^ k) (P f) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change T ((T ^ k) f) - const hK1 (∫ y, f y ∂μ) = T ((T ^ k) (P f))
      rw [← kernelCLM_const κ hK1 ha hb hdrift (∫ y, f y ∂μ), ← map_sub, ih]
  have hint_zero : ∀ k : ℕ, ∫ y, ((T ^ k) (P f)) y ∂μ = 0 := by
    intro k
    induction k with
    | zero => exact integralCLM_centerCLM hK1 μ hKμ f
    | succ k ih =>
      rw [pow_succ']
      exact (integral_kernelCLM_of_invariant κ hK1 ha hb hdrift hKμ hinv _).trans ih
  rw [hpow_sub n]
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    exact le_rfl
  | succ n ih =>
    rw [pow_succ']
    have hstep := norm_kernelCLM_sub_const_integral_le_of_weightedTVDist
      κ hK1 ha hb hdrift hKμ hr htv ((T ^ n) (P f))
    rw [hint_zero n, const_zero, sub_zero] at hstep
    calc
      ‖(T * T ^ n) (P f)‖ = ‖T ((T ^ n) (P f))‖ := rfl
      _ ≤ r * ‖(T ^ n) (P f)‖ := hstep
      _ ≤ r * (r ^ n * ‖P f‖) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (n + 1) * ‖P f‖ := by rw [pow_succ']; ring

end MarkovKernel

section Witnesses

/-- Concrete positive witness on `ℝ` with quadratic weight `K x = 1 + x ^ 2`: the identity map
`x ↦ x` belongs to `WeightedBoundedMap (fun x : ℝ ↦ 1 + x ^ 2)`. -/
@[expose]
def idQuadraticWeighted : WeightedBoundedMap (fun x : ℝ ↦ 1 + x ^ 2) :=
  ofFunction (fun x : ℝ ↦ x) measurable_id
    ⟨1 / 2, by norm_num, fun x ↦ by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]⟩

@[simp] theorem idQuadraticWeighted_apply (x : ℝ) : idQuadraticWeighted x = x := rfl

/-- Upper bound `‖idQuadraticWeighted‖ ≤ 1 / 2`. -/
theorem norm_idQuadraticWeighted_le : ‖idQuadraticWeighted‖ ≤ 1 / 2 :=
  norm_le_of_forall_le (by norm_num) fun x ↦ by
    rw [idQuadraticWeighted_apply]
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

/-- Exact norm `‖idQuadraticWeighted‖ = 1 / 2` in `WeightedBoundedMap (fun x : ℝ ↦ 1 + x ^ 2)`. -/
theorem norm_idQuadraticWeighted : ‖idQuadraticWeighted‖ = 1 / 2 := by
  refine le_antisymm norm_idQuadraticWeighted_le ?_
  have h1 := abs_apply_le_norm_mul idQuadraticWeighted 1
  rw [idQuadraticWeighted_apply] at h1
  norm_num at h1
  linarith

/-- Concrete negative witness on `ℝ`: `x ↦ x ^ 3` admits no finite constant `C ≥ 0` bounding
`|x ^ 3| ≤ C * (1 + x ^ 2)` for all `x : ℝ`. -/
theorem not_exists_bound_cube_quadratic :
    ¬ ∃ C ≥ 0, ∀ x : ℝ, |x ^ 3| ≤ C * (1 + x ^ 2) := by
  rintro ⟨C, hC, hbound⟩
  let x : ℝ := 2 * C + 1
  have hx1 : 1 ≤ x := by linarith
  have hx_bound := hbound x
  have hcube : |x ^ 3| = x ^ 3 := abs_of_nonneg (pow_nonneg (by linarith) 3)
  rw [hcube] at hx_bound
  have hsq : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
  have hlt : C * (1 + x ^ 2) ≤ 2 * C * x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hC]
  nlinarith [sq_nonneg x]

/-- Concrete Markov-kernel contraction witness on `ℝ` with weight `K x = 1 + x ^ 2`: the reset
kernel `κ = resetMixtureKernel (3 / 4) (Measure.dirac 0)` satisfies Lyapunov drift with
`(a, b) = (1 / 4, 3 / 4)`, leaves `Measure.dirac 0` invariant, satisfies
`weightedTVDist K (κ x) (Measure.dirac 0) ≤ (1 / 2) * K x`, and contracts `centerCLM` iterates
at rate `(1 / 2) ^ n`. -/
theorem exists_resetMixture_kernelCLM_contraction_quadratic :
    ∃ (κ : Kernel ℝ ℝ) (μ : Measure ℝ)
      (hK1 : ∀ x : ℝ, 1 ≤ 1 + x ^ 2)
      (hdrift : ∀ x, Integrable (fun y : ℝ ↦ 1 + y ^ 2) (κ x) ∧
        ∫ y, (1 + y ^ 2) ∂(κ x) ≤ (1 / 4) * (1 + x ^ 2) + 3 / 4)
      (hKμ : Integrable (fun y : ℝ ↦ 1 + y ^ 2) μ),
      IsMarkovKernel κ ∧ IsProbabilityMeasure μ ∧ κ.Invariant μ ∧
      (‖(kernelCLM κ hK1 (by norm_num) (by norm_num) hdrift :
          WeightedBoundedMap (fun x : ℝ ↦ 1 + x ^ 2) →L[ℝ]
            WeightedBoundedMap (fun x : ℝ ↦ 1 + x ^ 2))‖ ≤ 1) ∧
      (∀ (f : WeightedBoundedMap (fun x : ℝ ↦ 1 + x ^ 2)) (n : ℕ),
        ‖(kernelCLM κ hK1 (by norm_num) (by norm_num) hdrift ^ n) f -
            const hK1 (∫ y, f y ∂μ)‖ ≤
          (1 / 2 : ℝ) ^ n * ‖centerCLM hK1 μ hKμ f‖) := by
  let K : ℝ → ℝ := fun x ↦ 1 + x ^ 2
  let μ : Measure ℝ := Measure.dirac 0
  let κ : Kernel ℝ ℝ := resetMixtureKernel (3 / 4) μ
  have hK1 : ∀ x : ℝ, 1 ≤ K x := fun x ↦ by dsimp [K]; nlinarith [sq_nonneg x]
  have hKm : Measurable K := by fun_prop
  have hKμ : Integrable K μ := integrable_dirac' hKm.stronglyMeasurable (by simp)
  have hκ_mk : IsMarkovKernel κ := isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) μ
  have hκ_inv : κ.Invariant μ := invariant_resetMixtureKernel (by norm_num) (by norm_num) μ
  have hK_dir : ∀ x : ℝ, Integrable K (Measure.dirac x) := fun x ↦
    integrable_dirac' hKm.stronglyMeasurable (by simp)
  have h_eq : ∀ x, κ x = ENNReal.ofReal (1 / 4) • Measure.dirac x + ENNReal.ofReal (3 / 4) • μ :=
    fun x ↦ by rw [resetMixtureKernel_apply]; norm_num
  have hdrift : ∀ x : ℝ, Integrable K (κ x) ∧ ∫ y, K y ∂(κ x) ≤ (1 / 4) * K x + 3 / 4 := by
    intro x
    have h1 := (hK_dir x).smul_measure ENNReal.ofReal_lt_top.ne (c := ENNReal.ofReal (1 / 4))
    have h2 := hKμ.smul_measure ENNReal.ofReal_lt_top.ne (c := ENNReal.ofReal (3 / 4))
    refine ⟨by rw [h_eq x]; exact h1.add_measure h2, ?_⟩
    rw [h_eq x, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      smul_eq_mul, integral_dirac' K x hKm.stronglyMeasurable,
      integral_dirac' K 0 hKm.stronglyMeasurable]
    dsimp [K]; norm_num
  have htv : ∀ x : ℝ, weightedTVDist K (κ x) μ ≤ (1 / 2) * K x := by
    intro x
    refine (weightedTVDist_le_iff (hdrift x).1 hKμ (by positivity)).mpr fun h hm hle ↦ ?_
    have hh1 := ((hK_dir x).mono' hm.aestronglyMeasurable (ae_of_all _ hle)).smul_measure
      ENNReal.ofReal_lt_top.ne (c := ENNReal.ofReal (1 / 4))
    have hh2 := (hKμ.mono' hm.aestronglyMeasurable (ae_of_all _ hle)).smul_measure
      ENNReal.ofReal_lt_top.ne (c := ENNReal.ofReal (3 / 4))
    rw [h_eq x, integral_add_measure hh1 hh2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      smul_eq_mul, integral_dirac' h x hm.stronglyMeasurable,
      integral_dirac' h 0 hm.stronglyMeasurable]
    have hdiff :
        |((1 / 4 : ℝ) * h x + (3 / 4 : ℝ) * h 0) - h 0| = (1 / 4 : ℝ) * |h x - h 0| := by
      rw [show ((1 / 4 : ℝ) * h x + (3 / 4 : ℝ) * h 0) - h 0 = (1 / 4 : ℝ) * (h x - h 0) by ring,
        abs_mul, abs_of_pos (by norm_num)]
    rw [hdiff]
    have h0 : |h 0| ≤ 1 := by simpa [K] using hle 0
    have htri : |h x - h 0| ≤ |h x| + |h 0| := abs_sub _ _
    nlinarith [hle x, hK1 x]
  refine ⟨κ, μ, hK1, hdrift, hKμ, hκ_mk, inferInstance, hκ_inv, ?_, ?_⟩
  · exact (norm_kernelCLM_le κ hK1 (by norm_num) (by norm_num) hdrift).trans (by norm_num)
  · intro f n
    exact norm_kernelCLM_pow_sub_const_integral_le_of_weightedTVDist
      κ hK1 (by norm_num) (by norm_num) hdrift hKμ hκ_inv (by norm_num) htv f n

end Witnesses

end WeightedBoundedMap

end MeasureTheory
