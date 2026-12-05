module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Sobolev Intersection Spaces and Smooth Schwartz-Kernel Convolutions

This file constructs the intersection Sobolev space `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` for arbitrary
exponents `1 ≤ p, q ≤ ∞` on an open subset `Ω` of a finite-dimensional real inner product space `E`,
and develops smooth Schwartz-kernel convolution and divergence-form convolution operators on
`W^{1,p}(E)` and `W^{1,p}(E) ∩ W^{1,q}(E)` across the full exponent range `1 ≤ p, q ≤ ∞`
(including `p = ∞` and `q = ∞`).

## Main declarations

* `PaperLib.Sobolev.w1pInterSubmodule`, `PaperLib.Sobolev.W1pInter`: the closed intersection
  subspace `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` inside `W1p mu Omega p × W1p mu Omega q`, complete when `E`
  is complete.
* `PaperLib.Sobolev.W1pInter.fstL`, `PaperLib.Sobolev.W1pInter.sndL`,
  `PaperLib.Sobolev.W1pInter.fst`, `PaperLib.Sobolev.W1pInter.snd`, `PaperLib.Sobolev.W1pInter.mk`:
  continuous linear projections and constructor.
* `PaperLib.Sobolev.W1pInter.value_fst_ae_eq_snd`,
  `PaperLib.Sobolev.W1pInter.gradient_fst_ae_eq_snd`, `PaperLib.Sobolev.W1pInter.ext`,
  `PaperLib.Sobolev.W1pInter.ext_value`: compatibility of values and weak gradients, and
  single-component extensionality.
* `PaperLib.Sobolev.W1pInter.memLp_value_of_le`, `PaperLib.Sobolev.W1pInter.memLp_gradient_of_le`,
  `PaperLib.Sobolev.W1pInter.exists_value_gradient_ae_eq_of_hasCompactSupport`,
  `PaperLib.Sobolev.W1pInter.exists_value_gradient_ae_eq_of_contDiff`,
  `PaperLib.Sobolev.W1pInter.ofSchwartz`: intermediate-exponent `Lʳ` membership and `C¹`/Schwartz
  constructors on `Ω = ⊤`.
* `PaperLib.Sobolev.schwartzConvolution`: real bilinear convolution
  `𝓢(E, ℝ) →ₗ[ℝ] 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℝ)`.
* `PaperLib.Sobolev.schwartzConvolveW1pL`, `PaperLib.Sobolev.schwartzConvolveW1pInterL`:
  Schwartz-kernel convolution operators on `W^{1,p}(E)` and `W^{1,p}(E) ∩ W^{1,q}(E)` for all
  `1 ≤ p, q ≤ ∞`, with `L¹` operator-norm bounds, `L^∞` dispersive bounds, associativity, and
  kernel-difference estimates (`PaperLib.Sobolev.norm_schwartzConvolveW1pL_sub_le`).
* `PaperLib.Sobolev.schwartzDivConvolveW1p`, `PaperLib.Sobolev.schwartzDivConvolveW1pInter`:
  divergence-form Schwartz convolution in `W^{1,p}(E)` and `W^{1,p}(E) ∩ W^{1,q}(E)`, with `Lᵖ`,
  `L^∞`, `W^{1,p}`, and kernel-difference bounds
  (`PaperLib.Sobolev.norm_schwartzDivConvolveW1p_sub_le`).
-/

public section

noncomputable section

namespace PaperLib.Sobolev

open ContinuousLinearMap Filter MeasureTheory TauCeti TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace SchwartzMap Topology

/-! ### Part 1: Intersection Sobolev Space `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` -/

section W1pInterDef

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E]

private theorem isClosed_value_ae_eq (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsClosed {w : W1p mu Omega p × W1p mu Omega q |
      (W1p.value w.1 : E → ℝ) =ᵐ[mu.restrict Omega] W1p.value w.2} := by
  rw [← isSeqClosed_iff_isClosed]
  intro z w hz hzw
  have h1 : Tendsto (fun n ↦ W1p.value (z n).1) atTop (𝓝 (W1p.value w.1)) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL.continuous.tendsto w.1).comp hzw.fst_nhds
  have h2 : Tendsto (fun n ↦ W1p.value (z n).2) atTop (𝓝 (W1p.value w.2)) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL.continuous.tendsto w.2).comp hzw.snd_nhds
  obtain ⟨φ₁, hφ₁, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h2.comp hφ₁.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hae₁, hae₂, ae_all_iff.2 fun m ↦ hz (φ₁ (φ₂ m))] with x hx₁ hx₂ hxeq
  exact tendsto_nhds_unique (hx₁.comp hφ₂.tendsto_atTop)
    (hx₂.congr' (Eventually.of_forall fun m ↦ (hxeq m).symm))

/-- The closed subspace of `W^{1,p}(Ω) × W^{1,q}(Ω)` consisting of pairs `(u, v)` whose `Lᵖ(Ω)`
and `L^q(Ω)` value components agree almost everywhere on `Ω`. -/
def w1pInterSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ClosedSubmodule ℝ (W1p mu Omega p × W1p mu Omega q) where
  carrier := {w | (W1p.value w.1 : E → ℝ) =ᵐ[mu.restrict Omega] W1p.value w.2}
  zero_mem' := by
    have h0p : (W1p.value (0 : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict Omega] 0 := by
      rw [← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ p (mu.restrict Omega)
    have h0q : (W1p.value (0 : W1p mu Omega q) : E → ℝ) =ᵐ[mu.restrict Omega] 0 := by
      rw [← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ q (mu.restrict Omega)
    exact h0p.trans h0q.symm
  add_mem' {a b} ha hb :=
    (W1p.value_add_ae a.1 b.1).trans ((ha.add hb).trans (W1p.value_add_ae a.2 b.2).symm)
  smul_mem' c {a} ha :=
    (W1p.value_smul_ae c a.1).trans ((ha.const_smul c).trans (W1p.value_smul_ae c a.2).symm)
  isClosed' := isClosed_value_ae_eq mu Omega p q

/-- The intersection Sobolev space `W^{1,p}(Ω) ∩ W^{1,q}(Ω)`, realized as a closed subspace of
`W^{1,p}(Ω) × W^{1,q}(Ω)` with the `max` norm `‖u‖ = max ‖fst u‖ ‖snd u‖`. -/
abbrev W1pInter (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :=
  (w1pInterSubmodule mu Omega p q).toSubmodule

end W1pInterDef

section W1pInterAPI

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

@[simp, grind =]
theorem mem_w1pInterSubmodule_iff {w : W1p mu Omega p × W1p mu Omega q} :
    w ∈ w1pInterSubmodule mu Omega p q ↔
      (W1p.value w.1 : E → ℝ) =ᵐ[mu.restrict Omega] W1p.value w.2 :=
  Iff.rfl

/-- `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` is a complete normed space whenever `E` is complete. -/
instance [CompleteSpace E] : CompleteSpace (W1pInter mu Omega p q) :=
  (w1pInterSubmodule mu Omega p q).isClosed.completeSpace_coe

/-- Continuous linear projection from `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` to `W^{1,p}(Ω)`. -/
def W1pInter.fstL : W1pInter mu Omega p q →L[ℝ] W1p mu Omega p :=
  (ContinuousLinearMap.fst ℝ (W1p mu Omega p) (W1p mu Omega q)).comp
    (w1pInterSubmodule mu Omega p q).toSubmodule.subtypeL

/-- Continuous linear projection from `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` to `W^{1,q}(Ω)`. -/
def W1pInter.sndL : W1pInter mu Omega p q →L[ℝ] W1p mu Omega q :=
  (ContinuousLinearMap.snd ℝ (W1p mu Omega p) (W1p mu Omega q)).comp
    (w1pInterSubmodule mu Omega p q).toSubmodule.subtypeL

/-- The `W^{1,p}(Ω)` component of an element of `W^{1,p}(Ω) ∩ W^{1,q}(Ω)`. -/
def W1pInter.fst (u : W1pInter mu Omega p q) : W1p mu Omega p := W1pInter.fstL u

/-- The `W^{1,q}(Ω)` component of an element of `W^{1,p}(Ω) ∩ W^{1,q}(Ω)`. -/
def W1pInter.snd (u : W1pInter mu Omega p q) : W1p mu Omega q := W1pInter.sndL u

@[simp, grind =]
theorem W1pInter.fstL_apply (u : W1pInter mu Omega p q) : W1pInter.fstL u = W1pInter.fst u := (rfl)

@[simp, grind =]
theorem W1pInter.sndL_apply (u : W1pInter mu Omega p q) : W1pInter.sndL u = W1pInter.snd u := (rfl)

/-- Unfolding identity identifying `W1pInter.fst u` with the first product coordinate. -/
theorem W1pInter.fst_def (u : W1pInter mu Omega p q) :
    W1pInter.fst u = (u : W1p mu Omega p × W1p mu Omega q).1 := (rfl)

/-- Unfolding identity identifying `W1pInter.snd u` with the second product coordinate. -/
theorem W1pInter.snd_def (u : W1pInter mu Omega p q) :
    W1pInter.snd u = (u : W1p mu Omega p × W1p mu Omega q).2 := (rfl)

@[simp] theorem W1pInter.fst_zero : W1pInter.fst (0 : W1pInter mu Omega p q) = 0 := (rfl)

@[simp] theorem W1pInter.snd_zero : W1pInter.snd (0 : W1pInter mu Omega p q) = 0 := (rfl)

@[simp] theorem W1pInter.fst_add (u v : W1pInter mu Omega p q) :
    W1pInter.fst (u + v) = W1pInter.fst u + W1pInter.fst v := (rfl)

@[simp] theorem W1pInter.snd_add (u v : W1pInter mu Omega p q) :
    W1pInter.snd (u + v) = W1pInter.snd u + W1pInter.snd v := (rfl)

@[simp] theorem W1pInter.fst_neg (u : W1pInter mu Omega p q) :
    W1pInter.fst (-u) = -W1pInter.fst u := (rfl)

@[simp] theorem W1pInter.snd_neg (u : W1pInter mu Omega p q) :
    W1pInter.snd (-u) = -W1pInter.snd u := (rfl)

@[simp] theorem W1pInter.fst_sub (u v : W1pInter mu Omega p q) :
    W1pInter.fst (u - v) = W1pInter.fst u - W1pInter.fst v := (rfl)

@[simp] theorem W1pInter.snd_sub (u v : W1pInter mu Omega p q) :
    W1pInter.snd (u - v) = W1pInter.snd u - W1pInter.snd v := (rfl)

@[simp] theorem W1pInter.fst_smul (c : ℝ) (u : W1pInter mu Omega p q) :
    W1pInter.fst (c • u) = c • W1pInter.fst u := (rfl)

@[simp] theorem W1pInter.snd_smul (c : ℝ) (u : W1pInter mu Omega p q) :
    W1pInter.snd (c • u) = c • W1pInter.snd u := (rfl)

/-- Construct an element of `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` from `u ∈ W^{1,p}(Ω)`, `v ∈ W^{1,q}(Ω)`,
and almost-everywhere equality of their value components on `Ω`. -/
def W1pInter.mk (u : W1p mu Omega p) (v : W1p mu Omega q)
    (h : (W1p.value u : E → ℝ) =ᵐ[mu.restrict Omega] W1p.value v) :
    W1pInter mu Omega p q := ⟨(u, v), h⟩

@[simp, grind =]
theorem W1pInter.fst_mk (u : W1p mu Omega p) (v : W1p mu Omega q)
    (h : (W1p.value u : E → ℝ) =ᵐ[mu.restrict Omega] W1p.value v) :
    W1pInter.fst (W1pInter.mk u v h) = u := (rfl)

@[simp, grind =]
theorem W1pInter.snd_mk (u : W1p mu Omega p) (v : W1p mu Omega q)
    (h : (W1p.value u : E → ℝ) =ᵐ[mu.restrict Omega] W1p.value v) :
    W1pInter.snd (W1pInter.mk u v h) = v := (rfl)

/-- The `Lᵖ(Ω)` and `L^q(Ω)` value components of `u ∈ W^{1,p}(Ω) ∩ W^{1,q}(Ω)` agree almost
everywhere on `Ω`. -/
theorem W1pInter.value_fst_ae_eq_snd (u : W1pInter mu Omega p q) :
    (W1p.value (W1pInter.fst u) : E → ℝ) =ᵐ[mu.restrict Omega] W1p.value (W1pInter.snd u) := u.2

/-- On `Ω = ⊤`, the value components of `fst u` and `snd u` agree `mu`-almost everywhere. -/
theorem W1pInter.value_fst_ae_eq_snd_top (u : W1pInter mu ⊤ p q) :
    (W1p.value (W1pInter.fst u) : E → ℝ) =ᵐ[mu] W1p.value (W1pInter.snd u) := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using W1pInter.value_fst_ae_eq_snd u

/-- The norm on `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` is `max ‖fst u‖ ‖snd u‖`. -/
theorem W1pInter.norm_eq_max (u : W1pInter mu Omega p q) :
    ‖u‖ = max ‖W1pInter.fst u‖ ‖W1pInter.snd u‖ := (rfl)

/-- The `W^{1,p}(Ω)` norm of the first component is at most `‖u‖`. -/
theorem W1pInter.norm_fst_le (u : W1pInter mu Omega p q) : ‖W1pInter.fst u‖ ≤ ‖u‖ := le_max_left _ _

/-- The `W^{1,q}(Ω)` norm of the second component is at most `‖u‖`. -/
theorem W1pInter.norm_snd_le (u : W1pInter mu Omega p q) : ‖W1pInter.snd u‖ ≤ ‖u‖ :=
  le_max_right _ _

/-- Upper bound `‖u‖ ≤ max ‖fst u‖ ‖snd u‖` in `W^{1,p}(Ω) ∩ W^{1,q}(Ω)`. -/
theorem W1pInter.norm_le_max (u : W1pInter mu Omega p q) :
    ‖u‖ ≤ max ‖W1pInter.fst u‖ ‖W1pInter.snd u‖ := (W1pInter.norm_eq_max u).le

/-- Bounding `‖u‖ ≤ C` in `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` is equivalent to bounding both components. -/
theorem W1pInter.norm_le_iff {u : W1pInter mu Omega p q} {C : ℝ} :
    ‖u‖ ≤ C ↔ ‖W1pInter.fst u‖ ≤ C ∧ ‖W1pInter.snd u‖ ≤ C := by
  rw [W1pInter.norm_eq_max, max_le_iff]

/-- Convergence in `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` is equivalent to convergence of both projections. -/
theorem W1pInter.tendsto_iff_fst_snd {I : Type*} {l : Filter I}
    {v : I → W1pInter mu Omega p q} {u : W1pInter mu Omega p q} :
    Tendsto v l (𝓝 u) ↔
      Tendsto (fun i ↦ W1pInter.fst (v i)) l (𝓝 (W1pInter.fst u)) ∧
        Tendsto (fun i ↦ W1pInter.snd (v i)) l (𝓝 (W1pInter.snd u)) := by
  rw [tendsto_subtype_rng, Prod.tendsto_iff]; rfl

/-- On the whole space, the value of `u ∈ W^{1,p}(E) ∩ W^{1,q}(E)` belongs to `Lʳ(mu)` for every
intermediate exponent `r` between `p` and `q` (`p ≤ r ≤ q` or `q ≤ r ≤ p`). -/
theorem W1pInter.memLp_value_of_le (u : W1pInter mu ⊤ p q) {r : ℝ≥0∞}
    (hr : (p ≤ r ∧ r ≤ q) ∨ (q ≤ r ∧ r ≤ p)) :
    MemLp (W1p.value (W1pInter.fst u) : E → ℝ) r mu := by
  have hup := W1p.memLp_value (W1pInter.fst u)
  have huq := (W1p.memLp_value (W1pInter.snd u)).ae_eq (W1pInter.value_fst_ae_eq_snd_top u).symm
  rcases hr with ⟨hpr, hrq⟩ | ⟨hqr, hrp⟩
  · exact MemLp.of_le_of_le hup huq (zero_lt_one.trans_le Fact.out).ne' hpr hrq
  · exact MemLp.of_le_of_le huq hup (zero_lt_one.trans_le Fact.out).ne' hqr hrp

end W1pInterAPI

section SchwartzDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Canonical gradient map on real Schwartz space `𝓢(E, ℝ) →L[ℝ] 𝓢(E, E)`. -/
def schwartzGradientCLM : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, E) :=
  (SchwartzMap.postcompCLM (𝕜 := ℝ)
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).comp
    (SchwartzMap.fderivCLM ℝ E ℝ)

@[simp, grind =]
theorem schwartzGradientCLM_apply (φ : 𝓢(E, ℝ)) (x : E) :
    schwartzGradientCLM φ x = ∇ (φ : E → ℝ) x := (rfl)

/-- Canonical Hessian operator map `x ↦ fderiv ℝ (∇ φ) x` on real Schwartz space
`𝓢(E, ℝ) →L[ℝ] 𝓢(E, E →L[ℝ] E)`. -/
def schwartzHessianCLM : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, E →L[ℝ] E) :=
  (SchwartzMap.fderivCLM ℝ E E).comp schwartzGradientCLM

@[simp, grind =]
theorem schwartzHessianCLM_apply (φ : 𝓢(E, ℝ)) (x : E) :
    schwartzHessianCLM φ x = fderiv ℝ (∇ (φ : E → ℝ)) x := (rfl)

/-- Pointwise norm equality between `fderiv ℝ (∇ f)` and `iteratedFDeriv ℝ 2 f` for `C²` `f`. -/
theorem norm_fderiv_gradient_eq_norm_iteratedFDeriv_two {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E) : ‖fderiv ℝ (∇ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  let T : StrongDual ℝ E →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hTnorm (y : StrongDual ℝ E) : ‖T y‖ = ‖y‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map y
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hfderiv : fderiv ℝ (∇ f) x = T.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (T.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have hcomp : ‖T.comp (fderiv ℝ (fderiv ℝ f) x)‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
    refine le_antisymm
      (opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [comp_apply, hTnorm]; exact (fderiv ℝ (fderiv ℝ f) x).le_opNorm v)
      (opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [← hTnorm ((fderiv ℝ (fderiv ℝ f) x) v)]
        exact (T.comp (fderiv ℝ (fderiv ℝ f) x)).le_opNorm v)
  rw [hfderiv, hcomp, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

private theorem inner_fderiv_gradient_eq {f : E → ℝ} (hf : ContDiff ℝ 2 f) (z u w : E) :
    ⟪fderiv ℝ (∇ f) z u, w⟫_ℝ = ⟪u, fderiv ℝ (∇ f) z w⟫_ℝ := by
  let T : StrongDual ℝ E →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero z
  have hfderiv : fderiv ℝ (∇ f) z = T.comp (fderiv ℝ (fderiv ℝ f) z) :=
    (T.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have h1 (a b : E) : ⟪fderiv ℝ (∇ f) z a, b⟫_ℝ = fderiv ℝ (fderiv ℝ f) z a b := by
    rw [hfderiv, comp_apply]; exact InnerProductSpace.toDual_symm_apply
  rw [h1 u w, real_inner_comm (fderiv ℝ (∇ f) z w) u, h1 w u]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq u w

end SchwartzDerivatives

section W1pInterFiniteDimensional

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Embed a real Schwartz function `φ : 𝓢(E, ℝ)` into `W^{1,p}(E)` (`1 ≤ p ≤ ∞`). -/
def W1p.ofSchwartz (mu : Measure E) [mu.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : 𝓢(E, ℝ)) : W1p mu ⊤ p :=
  let hμ : mu.restrict ((⊤ : Opens E) : Set E) = mu := by simp
  have hv : MemLp (φ : E → ℝ) p (mu.restrict (⊤ : Opens E)) := by rw [hμ]; exact φ.memLp p mu
  have hg : MemLp (∇ (φ : E → ℝ)) p (mu.restrict (⊤ : Opens E)) := by
    rw [hμ]; exact (schwartzGradientCLM φ).memLp p mu
  W1p.mk (hv.toLp (φ : E → ℝ)) (hg.toLp (∇ (φ : E → ℝ))) <| by
    refine ((hasWeakFDerivOn_gradient_of_contDiffOn (φ.smooth 1).contDiffOn).congr_ae
      hv.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg.coeFn_toLp] with x hx; rw [hx]

/-- Embed a real Schwartz function `φ : 𝓢(E, ℝ)` into `W^{1,p}(E) ∩ W^{1,q}(E)`
(`1 ≤ p, q ≤ ∞`). -/
def W1pInter.ofSchwartz (mu : Measure E) [mu.IsAddHaarMeasure] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (φ : 𝓢(E, ℝ)) : W1pInter mu ⊤ p q :=
  W1pInter.mk (W1p.ofSchwartz mu p φ) (W1p.ofSchwartz mu q φ) <| by
    have hμ : mu.restrict ((⊤ : Opens E) : Set E) = mu := by simp
    have hp : (W1p.value (W1p.ofSchwartz mu p φ) : E → ℝ) =ᵐ[mu] φ := by
      simpa only [W1p.ofSchwartz, W1p.value_mk, hμ] using
        (by rw [hμ]; exact φ.memLp p mu :
          MemLp (φ : E → ℝ) p (mu.restrict (⊤ : Opens E))).coeFn_toLp
    have hq : (W1p.value (W1p.ofSchwartz mu q φ) : E → ℝ) =ᵐ[mu] φ := by
      simpa only [W1p.ofSchwartz, W1p.value_mk, hμ] using
        (by rw [hμ]; exact φ.memLp q mu :
          MemLp (φ : E → ℝ) q (mu.restrict (⊤ : Opens E))).coeFn_toLp
    simpa only [hμ] using hp.trans hq.symm

variable {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The `Lᵖ(Ω)` and `L^q(Ω)` weak-gradient components of `u ∈ W^{1,p}(Ω) ∩ W^{1,q}(Ω)` agree
almost everywhere on `Ω` by uniqueness of weak derivatives. -/
theorem W1pInter.gradient_fst_ae_eq_snd (u : W1pInter mu Omega p q) :
    (W1p.gradient (W1pInter.fst u) : E → E) =ᵐ[mu.restrict Omega]
      W1p.gradient (W1pInter.snd u) := by
  have hderiv := ((W1p.hasWeakFDerivOn (W1pInter.fst u)).congr_ae
    (W1pInter.value_fst_ae_eq_snd u)).ae_eq (W1p.hasWeakFDerivOn (W1pInter.snd u))
  filter_upwards [hderiv] with x hx; exact innerSL_inj.mp hx

/-- Two elements of `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` are equal when their `W^{1,p}(Ω)` projections are
equal. -/
@[ext]
theorem W1pInter.ext {u v : W1pInter mu Omega p q}
    (h : W1pInter.fst u = W1pInter.fst v) : u = v := by
  refine Subtype.ext (Prod.ext h (W1p.ext_value (Lp.ext ?_)))
  calc (W1p.value (W1pInter.snd u) : E → ℝ)
      =ᵐ[mu.restrict Omega] W1p.value (W1pInter.fst u) := (W1pInter.value_fst_ae_eq_snd u).symm
    _ = W1p.value (W1pInter.fst v) := by rw [h]
    _ =ᵐ[mu.restrict Omega] W1p.value (W1pInter.snd v) := W1pInter.value_fst_ae_eq_snd v

/-- Two elements of `W^{1,p}(Ω) ∩ W^{1,q}(Ω)` are equal when the `Lᵖ(Ω)` values of their first
projections coincide. -/
theorem W1pInter.ext_value {u v : W1pInter mu Omega p q}
    (h : W1p.value (W1pInter.fst u) = W1p.value (W1pInter.fst v)) : u = v :=
  W1pInter.ext (W1p.ext_value h)

/-- On `Ω = ⊤`, the weak gradients of `fst u` and `snd u` agree `mu`-almost everywhere. -/
theorem W1pInter.gradient_fst_ae_eq_snd_top (u : W1pInter mu ⊤ p q) :
    (W1p.gradient (W1pInter.fst u) : E → E) =ᵐ[mu] W1p.gradient (W1pInter.snd u) := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using W1pInter.gradient_fst_ae_eq_snd u

/-- On the whole space, the weak gradient of `u ∈ W^{1,p}(E) ∩ W^{1,q}(E)` belongs to `Lʳ(mu)` for
every intermediate exponent `r` between `p` and `q` (`p ≤ r ≤ q` or `q ≤ r ≤ p`). -/
theorem W1pInter.memLp_gradient_of_le (u : W1pInter mu ⊤ p q) {r : ℝ≥0∞}
    (hr : (p ≤ r ∧ r ≤ q) ∨ (q ≤ r ∧ r ≤ p)) :
    MemLp (W1p.gradient (W1pInter.fst u) : E → E) r mu := by
  have hgp : MemLp (W1p.gradient (W1pInter.fst u) : E → E) p mu := by
    simpa using Lp.memLp (W1p.gradient (W1pInter.fst u))
  have hgq_snd : MemLp (W1p.gradient (W1pInter.snd u) : E → E) q mu := by
    simpa using Lp.memLp (W1p.gradient (W1pInter.snd u))
  have hgq := hgq_snd.ae_eq (W1pInter.gradient_fst_ae_eq_snd_top u).symm
  rcases hr with ⟨hpr, hrq⟩ | ⟨hqr, hrp⟩
  · exact MemLp.of_le_of_le hgp hgq (zero_lt_one.trans_le Fact.out).ne' hpr hrq
  · exact MemLp.of_le_of_le hgq hgp (zero_lt_one.trans_le Fact.out).ne' hqr hrp

/-- **Compactly supported `C¹` functions belong to `W^{1,p}(E) ∩ W^{1,q}(E)`.** -/
theorem W1pInter.exists_value_gradient_ae_eq_of_hasCompactSupport {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
    ∃ v : W1pInter mu ⊤ p q,
      (W1p.value (W1pInter.fst v) : E → ℝ) =ᵐ[mu] u ∧
      (W1p.value (W1pInter.snd v) : E → ℝ) =ᵐ[mu] u ∧
      (W1p.gradient (W1pInter.fst v) : E → E) =ᵐ[mu] ∇ u ∧
      (W1p.gradient (W1pInter.snd v) : E → E) =ᵐ[mu] ∇ u ∧
      ‖W1p.value (W1pInter.fst v)‖ = (eLpNorm u p mu).toReal ∧
      ‖W1p.gradient (W1pInter.fst v)‖ = (eLpNorm (∇ u) p mu).toReal ∧
      ‖W1p.value (W1pInter.snd v)‖ = (eLpNorm u q mu).toReal ∧
      ‖W1p.gradient (W1pInter.snd v)‖ = (eLpNorm (∇ u) q mu).toReal := by
  obtain ⟨vp, hvp, hgp, hnvp, hngp⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := mu) (p := p) hu hus
  obtain ⟨vq, hvq, hgq, hnvq, hngq⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := mu) (p := q) hu hus
  refine ⟨W1pInter.mk vp vq (by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hvp.trans hvq.symm),
    hvp, hvq, hgp, hgq, hnvp, hngp, hnvq, hngq⟩

/-- **`C¹` functions with `Lᵖ ∩ L^q` values and gradients belong to `W^{1,p}(E) ∩ W^{1,q}(E)`.** -/
theorem W1pInter.exists_value_gradient_ae_eq_of_contDiff {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hup : MemLp u p mu) (huq : MemLp u q mu)
    (hgp : MemLp (∇ u) p mu) (hgq : MemLp (∇ u) q mu) :
    ∃ v : W1pInter mu ⊤ p q,
      (W1p.value (W1pInter.fst v) : E → ℝ) =ᵐ[mu] u ∧
      (W1p.value (W1pInter.snd v) : E → ℝ) =ᵐ[mu] u ∧
      (W1p.gradient (W1pInter.fst v) : E → E) =ᵐ[mu] ∇ u ∧
      (W1p.gradient (W1pInter.snd v) : E → E) =ᵐ[mu] ∇ u := by
  have hμ : mu.restrict ((⊤ : Opens E) : Set E) = mu := by simp
  obtain ⟨vp, hvp, hgp'⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := mu)
    (Omega := ⊤) (p := p) hu.contDiffOn (by rwa [hμ]) (by rwa [hμ])
  obtain ⟨vq, hvq, hgq'⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := mu)
    (Omega := ⊤) (p := q) hu.contDiffOn (by rwa [hμ]) (by rwa [hμ])
  refine ⟨W1pInter.mk vp vq (hvp.trans hvq.symm),
    by simpa only [W1pInter.fst_mk, hμ] using hvp,
    by simpa only [W1pInter.snd_mk, hμ] using hvq,
    by simpa only [W1pInter.fst_mk, hμ] using hgp',
    by simpa only [W1pInter.snd_mk, hμ] using hgq'⟩

/-- The value of `W1p.ofSchwartz` agrees almost everywhere with `φ`. -/
theorem W1p.value_ofSchwartz_ae (φ : 𝓢(E, ℝ)) :
    (W1p.value (W1p.ofSchwartz mu p φ) : E → ℝ) =ᵐ[mu] φ := by
  have hμ : mu.restrict ((⊤ : Opens E) : Set E) = mu := by simp
  simpa only [W1p.ofSchwartz, W1p.value_mk, hμ] using
    (by rw [hμ]; exact φ.memLp p mu : MemLp (φ : E → ℝ) p (mu.restrict (⊤ : Opens E))).coeFn_toLp

/-- The weak gradient of `W1p.ofSchwartz` agrees almost everywhere with `∇ φ`. -/
theorem W1p.gradient_ofSchwartz_ae (φ : 𝓢(E, ℝ)) :
    (W1p.gradient (W1p.ofSchwartz mu p φ) : E → E) =ᵐ[mu] ∇ (φ : E → ℝ) := by
  have hμ : mu.restrict ((⊤ : Opens E) : Set E) = mu := by simp
  simpa only [W1p.ofSchwartz, W1p.gradient_mk, hμ] using
    (by rw [hμ]; exact (schwartzGradientCLM φ).memLp p mu :
      MemLp (∇ (φ : E → ℝ)) p (mu.restrict (⊤ : Opens E))).coeFn_toLp

@[simp, grind =]
theorem W1pInter.fst_ofSchwartz (φ : 𝓢(E, ℝ)) :
    W1pInter.fst (W1pInter.ofSchwartz mu p q φ) = W1p.ofSchwartz mu p φ := (rfl)

@[simp, grind =]
theorem W1pInter.snd_ofSchwartz (φ : 𝓢(E, ℝ)) :
    W1pInter.snd (W1pInter.ofSchwartz mu p q φ) = W1p.ofSchwartz mu q φ := (rfl)

end W1pInterFiniteDimensional

/-! ### Part 2: Real Schwartz Convolution and All-Exponent Convolution on `W^{1,p}(E)` -/

private theorem toReal_eLpNorm_one_eq_integral_norm {α F₁ : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F₁] {ν : Measure α} {f : α → F₁} (hf : Integrable f ν) :
    (eLpNorm f 1 ν).toReal = ∫ x, ‖f x‖ ∂ν := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

private theorem opNorm_innerSL_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact opNorm_le_bound _ (norm_nonneg u) fun w ↦ norm_inner_le_norm u w

section SchwartzConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Equality of `eLpNorm` between `fderiv ℝ (∇ k)` and `iteratedFDeriv ℝ 2 k` for `k : 𝓢(E, ℝ)`. -/
theorem eLpNorm_fderiv_gradient_schwartz_eq (k : 𝓢(E, ℝ)) (r : ℝ≥0∞) (μ : Measure E) :
    eLpNorm (fderiv ℝ (∇ (k : E → ℝ))) r μ = eLpNorm (iteratedFDeriv ℝ 2 (k : E → ℝ)) r μ :=
  eLpNorm_congr_norm_ae (schwartzHessianCLM k).continuous.aestronglyMeasurable
    ((k.smooth 2).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
    (Eventually.of_forall (norm_fderiv_gradient_eq_norm_iteratedFDeriv_two (k.smooth 2)))

/-- Equality of `eLpNorm` between `∇ k` and `iteratedFDeriv ℝ 1 k` for `k : 𝓢(E, ℝ)`. -/
theorem eLpNorm_gradient_schwartz_eq (k : 𝓢(E, ℝ)) (r : ℝ≥0∞) (μ : Measure E) :
    eLpNorm (∇ (k : E → ℝ)) r μ = eLpNorm (iteratedFDeriv ℝ 1 (k : E → ℝ)) r μ :=
  eLpNorm_congr_norm_ae (schwartzGradientCLM k).continuous.aestronglyMeasurable
    ((k.smooth 1).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [norm_gradient_eq_norm_fderiv, norm_iteratedFDeriv_one])

/-- Bilinear convolution of real-valued Schwartz functions `k₁, k₂ : 𝓢(E, ℝ)`. -/
def schwartzConvolution : 𝓢(E, ℝ) →ₗ[ℝ] 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℝ) where
  toFun k₁ :=
    (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM).comp <|
      ((SchwartzMap.convolution (lsmul ℂ ℂ)
        (k₁.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)).restrictScalars ℝ).comp
        (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)
  map_add' k₁ k₂ := by ext g x; simp [map_add]
  map_smul' c k := by
    ext g x
    have hsmul : (c • k).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM =
        (c : ℂ) • k.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM := by ext y; simp [Complex.real_smul]
    simp [hsmul]

@[simp, grind =]
theorem schwartzConvolution_apply (k₁ k₂ : 𝓢(E, ℝ)) (x : E) :
    schwartzConvolution k₁ k₂ x =
      ((k₁ : E → ℝ) ⋆[lsmul ℝ ℝ, (volume : Measure E)] (k₂ : E → ℝ)) x := by
  change (SchwartzMap.convolution (lsmul ℂ ℂ)
    (k₁.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)
    (k₂.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM) x).re = _
  rw [SchwartzMap.convolution_apply]
  have heq : (((k₁.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM : 𝓢(E, ℂ)) : E → ℂ)
      ⋆[lsmul ℂ ℂ, (volume : Measure E)]
      ((k₂.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM : 𝓢(E, ℂ)) : E → ℂ)) x =
      (((k₁ : E → ℝ) ⋆[lsmul ℝ ℝ, (volume : Measure E)] (k₂ : E → ℝ)) x : ℂ) := by
    simp only [convolution_def, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      lsmul_apply, smul_eq_mul, ← Complex.ofReal_mul, integral_complex_ofReal]
  rw [heq, Complex.ofReal_re]

/-- Function-level coercion identity for `PaperLib.Sobolev.schwartzConvolution`. -/
theorem coe_schwartzConvolution (k₁ k₂ : 𝓢(E, ℝ)) :
    (schwartzConvolution k₁ k₂ : E → ℝ) =
      (k₁ : E → ℝ) ⋆[lsmul ℝ ℝ, (volume : Measure E)] (k₂ : E → ℝ) :=
  funext (schwartzConvolution_apply k₁ k₂)

section BilinearHelpers

variable {ν : Measure E} [ν.IsAddHaarMeasure]
  {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

private theorem convolutionExistsAt_schwartz (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (K : 𝓢(E, F₁))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E → F₂} (hg : MemLp g p ν) (x : E) :
    ConvolutionExistsAt (K : E → F₁) g x B ν := by
  have _ : p.conjExponent.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have hgx : MemLp (fun y ↦ g (x - y)) p ν :=
    hg.comp_measurePreserving (ν.measurePreserving_sub_left x)
  have hdom : Integrable (fun y ↦ ‖B‖ * (‖K y‖ * ‖g (x - y)‖)) ν :=
    ((K.memLp p.conjExponent ν).norm.integrable_mul hgx.norm).const_mul ‖B‖
  refine hdom.mono'
    (B.continuous₂.comp_aestronglyMeasurable₂ K.continuous.aestronglyMeasurable
      hgx.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by simpa only [mul_assoc] using B.le_opNorm₂ (K y) (g (x - y)))

private theorem convolution_schwartz_congr_ae (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (K : 𝓢(E, F₁))
    {g₁ g₂ : E → F₂} (h : g₁ =ᵐ[ν] g₂) :
    (K : E → F₁) ⋆[B, ν] g₁ = (K : E → F₁) ⋆[B, ν] g₂ := by
  funext x; simp only [convolution_def]
  exact integral_congr_ae (((ν.measurePreserving_sub_left x).quasiMeasurePreserving.ae h).mono
    fun y hy ↦ by dsimp only; rw [hy])

private theorem eLpNorm_convolution_schwartz_le_of_opNorm_le_one (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB : ‖B‖ ≤ 1) (K : 𝓢(E, F₁)) {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E → F₂}
    (hg : AEStronglyMeasurable g ν) :
    eLpNorm ((K : E → F₁) ⋆[B, ν] g) p ν ≤ eLpNorm (K : E → F₁) 1 ν * eLpNorm g p ν := by
  have hB' : ‖B‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 hB
  refine (eLpNorm_convolution_le B K.continuous.aestronglyMeasurable hg Fact.out).trans ?_
  calc ‖B‖ₑ * eLpNorm (K : E → F₁) 1 ν * eLpNorm g p ν
      ≤ 1 * eLpNorm (K : E → F₁) 1 ν * eLpNorm g p ν := by gcongr
    _ = eLpNorm (K : E → F₁) 1 ν * eLpNorm g p ν := by rw [one_mul]

private theorem eLpNorm_convolution_schwartz_top_le_of_opNorm_le_one (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB : ‖B‖ ≤ 1) (K : 𝓢(E, F₁)) {g : E → F₂} (hg : AEStronglyMeasurable g ν)
    {r r' : ℝ≥0∞} (hr : 1 ≤ r) (hrr' : r⁻¹ + r'⁻¹ = 1) :
    eLpNorm ((K : E → F₁) ⋆[B, ν] g) ∞ ν ≤ eLpNorm (K : E → F₁) r' ν * eLpNorm g r ν := by
  have hr' : 1 ≤ r' := ENNReal.inv_le_one.1 (by rw [← hrr']; exact le_add_self)
  have hB' : ‖B‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 hB
  refine (eLpNorm_convolution_le_of_inv_add_inv_eq B hr' hr
    (by simp [add_comm r'⁻¹, hrr']) K.continuous.aestronglyMeasurable hg).trans ?_
  calc ‖B‖ₑ * eLpNorm (K : E → F₁) r' ν * eLpNorm g r ν
      ≤ 1 * eLpNorm (K : E → F₁) r' ν * eLpNorm g r ν := by gcongr
    _ = eLpNorm (K : E → F₁) r' ν * eLpNorm g r ν := by rw [one_mul]

private theorem memLp_convolution_schwartz (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (K : 𝓢(E, F₁))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E → F₂} (hg : MemLp g p ν) :
    MemLp ((K : E → F₁) ⋆[B, ν] g) p ν :=
  (eLpNorm_convolution_le B K.continuous.aestronglyMeasurable
    hg.aestronglyMeasurable Fact.out).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top (K.memLp 1 ν).eLpNorm_lt_top)
      hg.eLpNorm_lt_top

private theorem integral_mul_convolution_schwartz_eq_right (B : F₁ →L[ℝ] F₂ →L[ℝ] ℝ)
    (K : 𝓢(E, F₁)) {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E → F₂} (hg : MemLp g p ν)
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x * ((K : E → F₁) ⋆[B, ν] g) x ∂ν =
      ∫ y, ∫ x, ψ x * B (K y) (g (x - y)) ∂ν ∂ν := by
  let s := tsupport ψ
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hprod_s : Integrable (Function.uncurry fun x y ↦ ‖K y‖ * ‖g (x - y)‖)
      ((ν.restrict s).prod ν) := by
    simpa only [Function.uncurry, smul_eq_mul] using
      integrable_convolution_integrand_restrict (μ := ν) (K.integrable (μ := ν)).norm hg.norm
        hψc.isCompact.measure_lt_top
  rw [Measure.restrict_prod_eq_prod_univ] at hprod_s
  have hprod_ind : Integrable (fun z : E × E ↦
      s.indicator (fun _ ↦ (1 : ℝ)) z.1 * (‖K z.2‖ * ‖g (z.1 - z.2)‖)) (ν.prod ν) := by
    refine ((integrable_indicator_iff (hψc.isCompact.measurableSet.prod MeasurableSet.univ)).2
      hprod_s).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z.1 ∈ s
    · have hz' : z ∈ s ×ˢ Set.univ := ⟨hz, trivial⟩
      rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz, one_mul]; rfl
    · have hz' : z ∉ s ×ˢ Set.univ := fun h ↦ hz h.1
      rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz, zero_mul]
  have hmeas : AEStronglyMeasurable (fun z : E × E ↦ ψ z.1 * B (K z.2) (g (z.1 - z.2)))
      (ν.prod ν) :=
    (hψ.comp continuous_fst).aestronglyMeasurable.mul <|
      B.continuous₂.comp_aestronglyMeasurable₂
        (K.continuous.comp continuous_snd).aestronglyMeasurable
        (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub ν ν))
  have hint : Integrable (Function.uncurry fun x y ↦ ψ x * B (K y) (g (x - y))) (ν.prod ν) := by
    refine (hprod_ind.const_mul (M * ‖B‖)).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.uncurry]
    by_cases hz : z.1 ∈ s
    · rw [Set.indicator_of_mem hz, one_mul, norm_mul]
      calc ‖ψ z.1‖ * ‖B (K z.2) (g (z.1 - z.2))‖
          ≤ M * (‖B‖ * ‖K z.2‖ * ‖g (z.1 - z.2)‖) :=
            mul_le_mul (hM z.1) (B.le_opNorm₂ _ _) (norm_nonneg _) hM0
        _ = M * ‖B‖ * (‖K z.2‖ * ‖g (z.1 - z.2)‖) := by ring
    · rw [image_eq_zero_of_notMem_tsupport hz, Set.indicator_of_notMem hz]; simp
  calc ∫ x, ψ x * ((K : E → F₁) ⋆[B, ν] g) x ∂ν
      = ∫ x, ∫ y, ψ x * B (K y) (g (x - y)) ∂ν ∂ν :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp only [convolution_def, ← integral_const_mul])
    _ = ∫ y, ∫ x, ψ x * B (K y) (g (x - y)) ∂ν ∂ν := integral_integral_swap hint

private theorem integral_mul_convolution_schwartz_eq_left (B : F₁ →L[ℝ] F₂ →L[ℝ] ℝ)
    (K : 𝓢(E, F₁)) {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E → F₂} (hg : MemLp g p ν)
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x * ((K : E → F₁) ⋆[B, ν] g) x ∂ν =
      ∫ y, ∫ x, ψ x * B (K (x - y)) (g y) ∂ν ∂ν := by
  have hconj : p.conjExponent.HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have h1q : 1 ≤ p.conjExponent :=
    ENNReal.inv_le_one.1 (by rw [← hconj.inv_add_inv_eq_one]; exact le_self_add)
  have hKneg : MemLp (fun z ↦ ‖K (-z)‖) p.conjExponent ν :=
    ((K.memLp p.conjExponent ν).comp_measurePreserving (Measure.measurePreserving_neg ν)).norm
  have hψ1 : MemLp (fun x ↦ |ψ x|) 1 ν :=
    memLp_one_iff_integrable.2 (hψ.norm.integrable_of_hasCompactSupport hψc.norm)
  have hconv_mem : MemLp (((fun z ↦ ‖K (-z)‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, ν]
      fun x ↦ |ψ x|)) p.conjExponent ν :=
    (eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.mul ℝ ℝ) h1q le_rfl
      (by simp [add_comm]) hKneg.aestronglyMeasurable hψ1.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hKneg.eLpNorm_lt_top)
        hψ1.eLpNorm_lt_top)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x y ↦ ψ x * B (K (x - y)) (g y))
      (ν.prod ν) :=
    (hψ.comp continuous_fst).aestronglyMeasurable.mul <|
      B.continuous₂.comp_aestronglyMeasurable₂
        (K.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
        hg.aestronglyMeasurable.comp_snd
  have hint : Integrable (Function.uncurry fun x y ↦ ψ x * B (K (x - y)) (g y)) (ν.prod ν) := by
    refine (integrable_prod_iff' hmeas).2 ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · exact (hψ.mul ((B.flip (g y)).continuous.comp (K.continuous.comp
        (continuous_id.sub continuous_const)))).integrable_of_hasCompactSupport hψc.mul_right
    · refine ((hconv_mem.integrable_mul hg.norm).const_mul ‖B‖).mono'
        hmeas.prod_swap.norm.integral_prod_right' (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hc : Continuous fun x ↦ |ψ x| * (‖B‖ * ‖K (x - y)‖ * ‖g y‖) := by fun_prop
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hc.integrable_of_hasCompactSupport hψc.norm.mul_right)
        (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
      · simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using B.le_opNorm₂ (K (x - y)) (g y)) (abs_nonneg _)
      · have hrw : (fun x ↦ |ψ x| * (‖B‖ * ‖K (x - y)‖ * ‖g y‖)) =
            fun x ↦ ‖B‖ * ((‖K (-(y - x))‖ * |ψ x|) * ‖g y‖) := by ext x; rw [neg_sub]; ring
        rw [hrw, integral_const_mul, integral_mul_const]
        congr 2; rw [convolution_eq_swap]; rfl
  calc ∫ x, ψ x * ((K : E → F₁) ⋆[B, ν] g) x ∂ν
      = ∫ x, ∫ y, ψ x * B (K (x - y)) (g y) ∂ν ∂ν :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [convolution_eq_swap, ← integral_const_mul])
    _ = ∫ y, ∫ x, ψ x * B (K (x - y)) (g y) ∂ν ∂ν := integral_integral_swap hint

end BilinearHelpers

/-! #### All-exponent Schwartz convolution on `W^{1,p}(E)` and `W^{1,p}(E) ∩ W^{1,q}(E)` -/

section W1pConvolve

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private local instance instIsAddHaarMeasureVolumeRestrictTop :
    ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)).IsAddHaarMeasure := by
  rw [Opens.coe_top, Measure.restrict_univ]; infer_instance

private theorem w1p_top_ext_of_value_ae {u v : W1p (volume : Measure E) ⊤ p}
    (h : (W1p.value u : E → ℝ) =ᵐ[volume] W1p.value v) : u = v := by
  have hν : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  exact W1p.ext_value (Lp.ext (by simpa only [hν] using h))

private def schwartzConvolveLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : 𝓢(E, ℝ)) (ν : Measure E) [ν.IsAddHaarMeasure] :
    Lp F p ν →L[ℝ] Lp F p ν :=
  LinearMap.mkContinuous
    { toFun f :=
        (memLp_convolution_schwartz (lsmul ℝ ℝ) k (Lp.memLp f)).toLp
          ((k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] (f : E → F))
      map_add' f₁ f₂ := by
        apply Lp.ext
        have h1 := memLp_convolution_schwartz (lsmul ℝ ℝ) k (Lp.memLp f₁)
        have h2 := memLp_convolution_schwartz (lsmul ℝ ℝ) k (Lp.memLp f₂)
        have h12 := memLp_convolution_schwartz (lsmul ℝ ℝ) k (Lp.memLp (f₁ + f₂))
        have hpt : (k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] ((f₁ + f₂ : Lp F p ν) : E → F) =
            ((k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] (f₁ : E → F)) +
              ((k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] (f₂ : E → F)) := by
          rw [convolution_schwartz_congr_ae (lsmul ℝ ℝ) k (Lp.coeFn_add f₁ f₂)]
          funext x; simp only [convolution_def, Pi.add_apply, map_add]
          exact integral_add
            (convolutionExistsAt_schwartz (lsmul ℝ ℝ) k (Lp.memLp f₁) x).integrable
            (convolutionExistsAt_schwartz (lsmul ℝ ℝ) k (Lp.memLp f₂) x).integrable
        filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h1.toLp _) (h2.toLp _),
          h1.coeFn_toLp, h2.coeFn_toLp] with x hx12 hxadd hx1 hx2
        rw [hx12, hpt, Pi.add_apply, hxadd, Pi.add_apply, hx1, hx2]
      map_smul' c f := by
        apply Lp.ext
        have h1 := memLp_convolution_schwartz (lsmul ℝ ℝ) k (Lp.memLp f)
        have hc1 := memLp_convolution_schwartz (lsmul ℝ ℝ) k (Lp.memLp (c • f))
        have hpt : (k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] ((c • f : Lp F p ν) : E → F) =
            c • ((k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] (f : E → F)) := by
          rw [convolution_schwartz_congr_ae (lsmul ℝ ℝ) k (Lp.coeFn_smul c f)]
          funext x; simp only [convolution_lsmul, Pi.smul_apply, smul_comm _ c, integral_smul]
        filter_upwards [hc1.coeFn_toLp, Lp.coeFn_smul c (h1.toLp _), h1.coeFn_toLp]
          with x hxc hxsmul hx1
        simp only [RingHom.id_apply]; rw [hxc, hpt, Pi.smul_apply, hxsmul, Pi.smul_apply, hx1] }
    (∫ x, |k x| ∂ν) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp, Lp.norm_def]
      have he := eLpNorm_convolution_schwartz_le_of_opNorm_le_one (p := p) (lsmul ℝ ℝ (E := F))
        opNorm_lsmul_le k (Lp.aestronglyMeasurable f)
      have hfin := ENNReal.mul_ne_top (k.memLp 1 ν).eLpNorm_lt_top.ne (Lp.eLpNorm_lt_top f).ne
      refine (ENNReal.toReal_mono hfin he).trans_eq ?_
      rw [ENNReal.toReal_mul, toReal_eLpNorm_one_eq_integral_norm (k.integrable (μ := ν))]
      simp only [Real.norm_eq_abs]

private theorem schwartzConvolveLp_ae_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : 𝓢(E, ℝ)) (ν : Measure E) [ν.IsAddHaarMeasure] (f : Lp F p ν) :
    (schwartzConvolveLp k ν f : E → F) =ᵐ[ν] (k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] (f : E → F) :=
  (memLp_convolution_schwartz (lsmul ℝ ℝ) k (Lp.memLp f)).coeFn_toLp

private theorem norm_schwartzConvolveLp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : 𝓢(E, ℝ)) (ν : Measure E) [ν.IsAddHaarMeasure] :
    ‖schwartzConvolveLp (p := p) (F := F) k ν‖ ≤ ∫ x, |k x| ∂ν :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ abs_nonneg _) _

private theorem value_schwartzConvolveJet (k : 𝓢(E, ℝ))
    (J : Sobolev1JetLp (volume : Measure E) ⊤ p) :
    Sobolev1JetLp.value
        (schwartzConvolveLp k ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) J) =
      schwartzConvolveLp k ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
        (Sobolev1JetLp.value J) := by
  let ν := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  apply Lp.ext
  filter_upwards [Sobolev1JetLp.value_apply_ae (schwartzConvolveLp k ν J),
    schwartzConvolveLp_ae_eq k ν J,
    schwartzConvolveLp_ae_eq k ν (Sobolev1JetLp.value J)] with x hv hconvJ hconvV
  rw [hv, hconvJ, hconvV,
    convolution_schwartz_congr_ae (lsmul ℝ ℝ) k (Sobolev1JetLp.value_apply_ae J)]
  exact ((WithLp.fstL 2 ℝ ℝ E).convolution_lsmul_comp_comm
    (convolutionExistsAt_schwartz (lsmul ℝ ℝ) k (Lp.memLp J) x)).symm

private theorem gradient_schwartzConvolveJet (k : 𝓢(E, ℝ))
    (J : Sobolev1JetLp (volume : Measure E) ⊤ p) :
    Sobolev1JetLp.gradient
        (schwartzConvolveLp k ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) J) =
      schwartzConvolveLp k ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
        (Sobolev1JetLp.gradient J) := by
  let ν := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  apply Lp.ext
  filter_upwards [Sobolev1JetLp.gradient_apply_ae (schwartzConvolveLp k ν J),
    schwartzConvolveLp_ae_eq k ν J,
    schwartzConvolveLp_ae_eq k ν (Sobolev1JetLp.gradient J)] with x hg hconvJ hconvG
  rw [hg, hconvJ, hconvG,
    convolution_schwartz_congr_ae (lsmul ℝ ℝ) k (Sobolev1JetLp.gradient_apply_ae J)]
  exact ((WithLp.sndL 2 ℝ ℝ E).convolution_lsmul_comp_comm
    (convolutionExistsAt_schwartz (lsmul ℝ ℝ) k (Lp.memLp J) x)).symm

private theorem schwartzConvolveJet_mem_w1pSubmodule (k : 𝓢(E, ℝ))
    {J : Sobolev1JetLp (volume : Measure E) ⊤ p} (hJ : J ∈ w1pSubmodule (volume : Measure E) ⊤ p) :
    schwartzConvolveLp k ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) J ∈
      w1pSubmodule (volume : Measure E) ⊤ p := by
  set ν := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  rw [mem_w1pSubmodule_iff] at hJ ⊢
  intro phi v
  set u := Sobolev1JetLp.value J; set g := Sobolev1JetLp.gradient J
  have hline_fun : (fun x ↦ lineDeriv ℝ (phi : E → ℝ) x v) =
      fun x ↦ (TestFunction.lineDerivCLM ℝ v phi : 𝓓((⊤ : Opens E), ℝ)) x :=
    funext fun _ ↦ (TestFunction.lineDerivCLM_apply_of_le le_top).symm
  have hphi_line_cont : Continuous fun x ↦ lineDeriv ℝ (phi : E → ℝ) x v := by
    rw [hline_fun]; exact (TestFunction.lineDerivCLM ℝ v phi).contDiff.continuous
  have hphi_line_cpt : HasCompactSupport fun x ↦ lineDeriv ℝ (phi : E → ℝ) x v := by
    rw [hline_fun]; exact (TestFunction.lineDerivCLM ℝ v phi).hasCompactSupport
  have _ : p.conjExponent.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have hd_mem : MemLp (fun x ↦ lineDeriv ℝ (phi : E → ℝ) x v) p.conjExponent ν :=
    hphi_line_cont.memLp_of_hasCompactSupport hphi_line_cpt
  have hphi_mem : MemLp (phi : E → ℝ) p.conjExponent ν :=
    phi.contDiff.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport
  have hint1 : Integrable (fun x ↦ lineDeriv ℝ (phi : E → ℝ) x v *
      ((k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] (u : E → ℝ)) x) ν :=
    hd_mem.integrable_mul (memLp_convolution_schwartz (lsmul ℝ ℝ) k (Lp.memLp u))
  have hint2 : Integrable (fun x ↦ phi x *
      ⟪v, ((k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] (g : E → E)) x⟫_ℝ) ν :=
    hphi_mem.integrable_mul ((memLp_convolution_schwartz (lsmul ℝ ℝ) k (Lp.memLp g)).const_inner v)
  have hinner_conv (x : E) : ⟪v, ((k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] (g : E → E)) x⟫_ℝ =
      ((k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] fun y ↦ ⟪v, g y⟫_ℝ) x := by
    simpa only [innerSL_apply_apply] using ((innerSL ℝ v).convolution_lsmul_comp_comm
      (convolutionExistsAt_schwartz (lsmul ℝ ℝ) k (Lp.memLp g) x)).symm
  have hv_eq : Sobolev1JetLp.value (schwartzConvolveLp k ν J) = schwartzConvolveLp k ν u :=
    value_schwartzConvolveJet k J
  have hg_eq : Sobolev1JetLp.gradient (schwartzConvolveLp k ν J) = schwartzConvolveLp k ν g :=
    gradient_schwartzConvolveJet k J
  have hae : (fun x ↦ lineDeriv ℝ (phi : E → ℝ) x v *
        Sobolev1JetLp.value (schwartzConvolveLp k ν J) x +
      phi x * Sobolev1JetLp.candidateWeakFDeriv (schwartzConvolveLp k ν J) x v) =ᵐ[ν]
      fun x ↦ lineDeriv ℝ (phi : E → ℝ) x v * ((k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] (u : E → ℝ)) x +
        phi x * ((k : E → ℝ) ⋆[lsmul ℝ ℝ, ν] fun y ↦ ⟪v, g y⟫_ℝ) x := by
    simp only [Sobolev1JetLp.candidateWeakFDeriv_apply, hv_eq, hg_eq]
    filter_upwards [schwartzConvolveLp_ae_eq k ν u, schwartzConvolveLp_ae_eq k ν g]
      with x hxu hxg
    rw [hxu, hxg, hinner_conv]
  rw [integral_congr_ae hae,
    integral_add hint1 (hint2.congr (Eventually.of_forall fun x ↦ by dsimp; rw [hinner_conv])),
    integral_mul_convolution_schwartz_eq_right (lsmul ℝ ℝ) k (Lp.memLp u)
      hphi_line_cont hphi_line_cpt,
    integral_mul_convolution_schwartz_eq_right (lsmul ℝ ℝ) k ((Lp.memLp g).const_inner v)
      phi.contDiff.continuous phi.hasCompactSupport]
  have hinner_zero (y : E) :
      ∫ x, (phi : E → ℝ) x * (lsmul ℝ ℝ (k y) ⟪v, g (x - y)⟫_ℝ) ∂ν =
        -∫ x, lineDeriv ℝ (phi : E → ℝ) x v * (lsmul ℝ ℝ (k y) (u (x - y))) ∂ν := by
    simp only [lsmul_apply, smul_eq_mul]
    have htop : Set.MapsTo (· + (-y)) (⊤ : Opens E) (⊤ : Opens E) := fun _ _ ↦ trivial
    have h1y : Integrable (fun x ↦ lineDeriv ℝ (phi : E → ℝ) x v * u (x - y)) ν :=
      hd_mem.integrable_mul ((Lp.memLp u).comp_measurePreserving (measurePreserving_sub_right ν y))
    have h2y : Integrable (fun x ↦ (phi : E → ℝ) x * ⟪v, g (x - y)⟫_ℝ) ν :=
      hphi_mem.integrable_mul
        (((Lp.memLp g).const_inner v).comp_measurePreserving (measurePreserving_sub_right ν y))
    have hsum_zero :
        ∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u (x - y) ∂ν +
          ∫ x, (phi : E → ℝ) x * ⟪v, g (x - y)⟫_ℝ ∂ν = 0 := by
      rw [← integral_add h1y h2y]
      let fn : E → ℝ := fun z ↦
        lineDeriv ℝ (translateTestFunction htop phi : E → ℝ) z v * u z +
          translateTestFunction htop phi z * Sobolev1JetLp.candidateWeakFDeriv J z v
      have htr : (fun x ↦ lineDeriv ℝ (phi : E → ℝ) x v * u (x - y) +
            (phi : E → ℝ) x * ⟪v, g (x - y)⟫_ℝ) = fun x ↦ fn (x - y) := by
        ext x; dsimp only [fn, u, g]
        rw [Sobolev1JetLp.candidateWeakFDeriv_apply, lineDeriv_translateTestFunction,
          translateTestFunction_apply]
        simp only [sub_eq_add_neg, neg_neg, neg_add_cancel_right]
      rw [htr, integral_sub_right_eq_self fn y]; exact hJ (translateTestFunction htop phi) v
    have hpull1 : ∫ x, lineDeriv ℝ (phi : E → ℝ) x v * (k y * u (x - y)) ∂ν =
        k y * ∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u (x - y) ∂ν := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp; ring)
    have hpull2 : ∫ x, (phi : E → ℝ) x * (k y * ⟪v, g (x - y)⟫_ℝ) ∂ν =
        k y * ∫ x, (phi : E → ℝ) x * ⟪v, g (x - y)⟫_ℝ ∂ν := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp; ring)
    rw [hpull1, hpull2]; linarith [congrArg (k y * ·) hsum_zero]
  rw [integral_congr_ae (Eventually.of_forall hinner_zero), integral_neg, add_neg_cancel]

/-- **All-exponent Schwartz-kernel convolution on `W^{1,p}(E)`.** For any `k : 𝓢(E, ℝ)` and any
`1 ≤ p ≤ ∞`, convolving both value and weak gradient with `k` defines a bounded linear operator on
`W1p (volume : Measure E) ⊤ p` of norm at most `∫ x, |k x|`. -/
def schwartzConvolveW1pL (k : 𝓢(E, ℝ)) :
    W1p (volume : Measure E) ⊤ p →L[ℝ] W1p (volume : Measure E) ⊤ p :=
  ContinuousLinearMap.codRestrict
    ((schwartzConvolveLp k ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))).comp
      (w1pSubmodule (volume : Measure E) ⊤ p).toSubmodule.subtypeL)
    (w1pSubmodule (volume : Measure E) ⊤ p).toSubmodule
    fun u ↦ schwartzConvolveJet_mem_w1pSubmodule k u.2

private theorem coe_schwartzConvolveW1pL (k : 𝓢(E, ℝ)) (u : W1p (volume : Measure E) ⊤ p) :
    (schwartzConvolveW1pL k u).1 =
      schwartzConvolveLp k ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) u.1 := rfl

/-- The `Lᵖ` value of `schwartzConvolveW1pL k u` agrees a.e. with `k ⋆ W1p.value u`. -/
theorem value_schwartzConvolveW1pL_ae (k : 𝓢(E, ℝ)) (u : W1p (volume : Measure E) ⊤ p) :
    (W1p.value (schwartzConvolveW1pL k u) : E → ℝ) =ᵐ[volume]
      (k : E → ℝ) ⋆[lsmul ℝ ℝ, (volume : Measure E)] (W1p.value u : E → ℝ) := by
  rw [W1p.value_coe, coe_schwartzConvolveW1pL, value_schwartzConvolveJet, ← W1p.value_coe]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    schwartzConvolveLp_ae_eq k ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) (W1p.value u)

/-- The `Lᵖ` weak gradient of `schwartzConvolveW1pL k u` agrees a.e. with `k ⋆ W1p.gradient u`. -/
theorem gradient_schwartzConvolveW1pL_ae (k : 𝓢(E, ℝ)) (u : W1p (volume : Measure E) ⊤ p) :
    (W1p.gradient (schwartzConvolveW1pL k u) : E → E) =ᵐ[volume]
      (k : E → ℝ) ⋆[lsmul ℝ ℝ, (volume : Measure E)] (W1p.gradient u : E → E) := by
  rw [W1p.gradient_coe, coe_schwartzConvolveW1pL, gradient_schwartzConvolveJet, ← W1p.gradient_coe]
  simpa only [Opens.coe_top, Measure.restrict_univ] using schwartzConvolveLp_ae_eq k
    ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) (W1p.gradient u)

/-- **Operator-norm Young bound on `W^{1,p}(E)`** (`1 ≤ p ≤ ∞`):
`‖schwartzConvolveW1pL k‖ ≤ ∫ x, |k x|`. -/
theorem norm_schwartzConvolveW1pL_le (k : 𝓢(E, ℝ)) :
    ‖schwartzConvolveW1pL (p := p) k‖ ≤ ∫ x, |k x| := by
  refine opNorm_le_bound _ (integral_nonneg fun _ ↦ abs_nonneg _) fun u ↦ ?_
  rw [← Submodule.norm_coe, coe_schwartzConvolveW1pL, ← Submodule.norm_coe u]
  simpa only [Opens.coe_top, Measure.restrict_univ] using le_of_opNorm_le _
    (norm_schwartzConvolveLp_le (p := p) (F := Sobolev1Jet E) k
      ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) u.1

/-- Applied `W^{1,p}` norm bound `‖schwartzConvolveW1pL k u‖ ≤ (∫ x, |k x|) * ‖u‖`. -/
theorem norm_schwartzConvolveW1pL_apply_le (k : 𝓢(E, ℝ)) (u : W1p (volume : Measure E) ⊤ p) :
    ‖schwartzConvolveW1pL k u‖ ≤ (∫ x, |k x|) * ‖u‖ :=
  le_of_opNorm_le _ (norm_schwartzConvolveW1pL_le (p := p) k) u

/-- `Lᵖ` value norm bound
`‖W1p.value (schwartzConvolveW1pL k u)‖ ≤ (∫ x, |k x|) * ‖W1p.value u‖`. -/
theorem norm_value_schwartzConvolveW1pL_le (k : 𝓢(E, ℝ)) (u : W1p (volume : Measure E) ⊤ p) :
    ‖W1p.value (schwartzConvolveW1pL k u)‖ ≤ (∫ x, |k x|) * ‖W1p.value u‖ := by
  rw [W1p.value_coe, coe_schwartzConvolveW1pL, value_schwartzConvolveJet, ← W1p.value_coe]
  simpa only [Opens.coe_top, Measure.restrict_univ] using le_of_opNorm_le _
    (norm_schwartzConvolveLp_le k ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (W1p.value u)

/-- `Lᵖ` gradient norm bound
`‖W1p.gradient (schwartzConvolveW1pL k u)‖ ≤ (∫ x, |k x|) * ‖W1p.gradient u‖`. -/
theorem norm_gradient_schwartzConvolveW1pL_le (k : 𝓢(E, ℝ)) (u : W1p (volume : Measure E) ⊤ p) :
    ‖W1p.gradient (schwartzConvolveW1pL k u)‖ ≤ (∫ x, |k x|) * ‖W1p.gradient u‖ := by
  rw [W1p.gradient_coe, coe_schwartzConvolveW1pL, gradient_schwartzConvolveJet, ← W1p.gradient_coe]
  simpa only [Opens.coe_top, Measure.restrict_univ] using le_of_opNorm_le _
    (norm_schwartzConvolveLp_le k ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (W1p.gradient u)

/-- **Dispersive `L^{r'} ⋆ Lʳ → L^∞` bound on the value of `schwartzConvolveW1pL k u`**. -/
theorem eLpNorm_value_schwartzConvolveW1pL_top_le_of_inv_add_inv_eq (k : 𝓢(E, ℝ))
    (u : W1p (volume : Measure E) ⊤ p) {r r' : ℝ≥0∞} (hr : 1 ≤ r) (hrr' : r⁻¹ + r'⁻¹ = 1) :
    eLpNorm (W1p.value (schwartzConvolveW1pL k u)) ∞ volume ≤
      eLpNorm (k : E → ℝ) r' volume * eLpNorm (W1p.value u) r volume := by
  rw [eLpNorm_congr_ae (value_schwartzConvolveW1pL_ae k u)]
  exact eLpNorm_convolution_schwartz_top_le_of_opNorm_le_one (lsmul ℝ ℝ) opNorm_lsmul_le k
    (W1p.memLp_value u).aestronglyMeasurable hr hrr'

/-- **Dispersive `L^{p'} ⋆ Lᵖ → L^∞` bound on the value of `schwartzConvolveW1pL k u`**. -/
theorem eLpNorm_value_schwartzConvolveW1pL_top_le (k : 𝓢(E, ℝ))
    (u : W1p (volume : Measure E) ⊤ p) {p' : ℝ≥0∞} (hp' : p⁻¹ + p'⁻¹ = 1) :
    eLpNorm (W1p.value (schwartzConvolveW1pL k u)) ∞ volume ≤
      eLpNorm (k : E → ℝ) p' volume * eLpNorm (W1p.value u) p volume :=
  eLpNorm_value_schwartzConvolveW1pL_top_le_of_inv_add_inv_eq k u Fact.out hp'

/-- **Dispersive `L^{r'} ⋆ Lʳ → L^∞` bound on the weak gradient of `schwartzConvolveW1pL k u`**. -/
theorem eLpNorm_gradient_schwartzConvolveW1pL_top_le_of_inv_add_inv_eq (k : 𝓢(E, ℝ))
    (u : W1p (volume : Measure E) ⊤ p) {r r' : ℝ≥0∞} (hr : 1 ≤ r) (hrr' : r⁻¹ + r'⁻¹ = 1) :
    eLpNorm (W1p.gradient (schwartzConvolveW1pL k u)) ∞ volume ≤
      eLpNorm (k : E → ℝ) r' volume * eLpNorm (W1p.gradient u) r volume := by
  have hg_meas : AEStronglyMeasurable (W1p.gradient u : E → E) volume := by
    simpa using Lp.aestronglyMeasurable (W1p.gradient u)
  rw [eLpNorm_congr_ae (gradient_schwartzConvolveW1pL_ae k u)]
  exact eLpNorm_convolution_schwartz_top_le_of_opNorm_le_one (lsmul ℝ ℝ) opNorm_lsmul_le k
    hg_meas hr hrr'

/-- **Dispersive `L^{p'} ⋆ Lᵖ → L^∞` bound on the weak gradient of `schwartzConvolveW1pL k u`**. -/
theorem eLpNorm_gradient_schwartzConvolveW1pL_top_le (k : 𝓢(E, ℝ))
    (u : W1p (volume : Measure E) ⊤ p) {p' : ℝ≥0∞} (hp' : p⁻¹ + p'⁻¹ = 1) :
    eLpNorm (W1p.gradient (schwartzConvolveW1pL k u)) ∞ volume ≤
      eLpNorm (k : E → ℝ) p' volume * eLpNorm (W1p.gradient u) p volume :=
  eLpNorm_gradient_schwartzConvolveW1pL_top_le_of_inv_add_inv_eq k u Fact.out hp'

/-- **Associativity of Schwartz-kernel convolution on `W^{1,p}(E)`** (`1 ≤ p ≤ ∞`). -/
theorem schwartzConvolveW1pL_schwartzConvolveW1pL (k₁ k₂ : 𝓢(E, ℝ))
    (u : W1p (volume : Measure E) ⊤ p) :
    schwartzConvolveW1pL k₁ (schwartzConvolveW1pL k₂ u) =
      schwartzConvolveW1pL (schwartzConvolution k₁ k₂) u := by
  refine w1p_top_ext_of_value_ae ?_
  have hv1 := value_schwartzConvolveW1pL_ae k₁ (schwartzConvolveW1pL k₂ u)
  have hv2 := value_schwartzConvolveW1pL_ae k₂ u
  have hv12 := value_schwartzConvolveW1pL_ae (schwartzConvolution k₁ k₂) u
  have hcongr := convolution_schwartz_congr_ae (lsmul ℝ ℝ) k₁ hv2
  rcases eq_or_ne p ∞ with rfl | hp
  · have hb : ∀ᵐ x ∂(volume : Measure E), ‖(W1p.value u : E → ℝ) x‖ ≤
        (eLpNormEssSup (W1p.value u : E → ℝ) volume).toReal := by
      have hmem := W1p.memLp_value u
      have htop : eLpNormEssSup (W1p.value u : E → ℝ) volume ≠ ∞ := by
        rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable]; exact hmem.eLpNorm_lt_top.ne
      filter_upwards [ae_le_eLpNormEssSup (f := (W1p.value u : E → ℝ)) (μ := volume)] with x hx
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
        (by rwa [ofReal_norm, ENNReal.ofReal_toReal htop])
    have hassoc := convolution_assoc_of_integrable_of_ae_norm_le
      (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (fun _ _ _ ↦ by simp [mul_assoc])
      k₁.integrable k₂.integrable (W1p.memLp_value u).aestronglyMeasurable hb
    filter_upwards [hv1, hv12] with x hx1 hx12
    rw [hx1, hcongr, hx12, coe_schwartzConvolution, hassoc]
  · have hmem : MemLp (W1p.value u : E → ℝ) p volume := W1p.memLp_value u
    have hmem2 := memLp_convolution_schwartz (lsmul ℝ ℝ) k₂ hmem
    have hc1 := convolutionLp_ae_eq_convolution hp k₁.integrable hmem2
    have hc2 := convolutionLp_ae_eq_convolution hp k₂.integrable hmem
    have hc12 := convolutionLp_ae_eq_convolution hp
      (k₁.integrable.integrable_convolution (lsmul ℝ ℝ) k₂.integrable) hmem
    have htoLp : hmem2.toLp _ = convolutionLp hp (k₂ : E → ℝ) volume (hmem.toLp _) :=
      Lp.ext (hmem2.coeFn_toLp.trans hc2.symm)
    have hcomp := congrArg (fun T : Lp ℝ p volume →L[ℝ] Lp ℝ p volume ↦ T (hmem.toLp _))
      (convolutionLp_convolution (F := ℝ) hp k₁.integrable k₂.integrable)
    simp only [comp_apply, ← htoLp] at hcomp
    have heq_lp : (convolutionLp hp ((k₁ : E → ℝ) ⋆[lsmul ℝ ℝ, volume] (k₂ : E → ℝ)) volume
        (hmem.toLp _) : E → ℝ) =
        convolutionLp hp (k₁ : E → ℝ) volume (hmem2.toLp _) :=
      congrArg (fun f : Lp ℝ p volume ↦ (f : E → ℝ)) hcomp
    filter_upwards [hv1, hv12, hc1, hc12] with x hx1 hx12 h1x h12x
    rw [hx1, hcongr, ← h1x, ← heq_lp, h12x, hx12, coe_schwartzConvolution]

/-- Operator-composition form of associativity for `schwartzConvolveW1pL`. -/
theorem schwartzConvolveW1pL_comp (k₁ k₂ : 𝓢(E, ℝ)) :
    (schwartzConvolveW1pL (p := p) k₁).comp (schwartzConvolveW1pL k₂) =
      schwartzConvolveW1pL (schwartzConvolution k₁ k₂) := by
  ext1 u; exact schwartzConvolveW1pL_schwartzConvolveW1pL k₁ k₂ u

@[simp]
theorem schwartzConvolveW1pL_add (k₁ k₂ : 𝓢(E, ℝ)) :
    schwartzConvolveW1pL (p := p) (k₁ + k₂) =
      schwartzConvolveW1pL k₁ + schwartzConvolveW1pL k₂ := by
  ext1 u; rw [add_apply]; refine w1p_top_ext_of_value_ae ?_
  have hν : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  have hadd_ae : (W1p.value (schwartzConvolveW1pL k₁ u + schwartzConvolveW1pL k₂ u) : E → ℝ)
      =ᵐ[volume] ⇑(W1p.value (schwartzConvolveW1pL k₁ u)) +
        ⇑(W1p.value (schwartzConvolveW1pL k₂ u)) := by
    simpa only [hν] using W1p.value_add_ae (schwartzConvolveW1pL k₁ u) (schwartzConvolveW1pL k₂ u)
  filter_upwards [value_schwartzConvolveW1pL_ae (k₁ + k₂) u, hadd_ae,
    value_schwartzConvolveW1pL_ae k₁ u, value_schwartzConvolveW1pL_ae k₂ u]
    with x hx12 hxadd hx1 hx2
  rw [hx12, hxadd, Pi.add_apply, hx1, hx2]
  simp only [convolution_def, add_apply, lsmul_apply, add_smul]
  exact integral_add
    (convolutionExistsAt_schwartz (lsmul ℝ ℝ) k₁ (W1p.memLp_value u) x).integrable
    (convolutionExistsAt_schwartz (lsmul ℝ ℝ) k₂ (W1p.memLp_value u) x).integrable

@[simp]
theorem schwartzConvolveW1pL_smul (c : ℝ) (k : 𝓢(E, ℝ)) :
    schwartzConvolveW1pL (p := p) (c • k) = c • schwartzConvolveW1pL k := by
  ext1 u; rw [smul_apply]; refine w1p_top_ext_of_value_ae ?_
  have hν : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  have hsmul_ae : (W1p.value (c • schwartzConvolveW1pL k u) : E → ℝ) =ᵐ[volume]
      c • ⇑(W1p.value (schwartzConvolveW1pL k u)) := by
    simpa only [hν] using W1p.value_smul_ae c (schwartzConvolveW1pL k u)
  filter_upwards [value_schwartzConvolveW1pL_ae (c • k) u, hsmul_ae,
    value_schwartzConvolveW1pL_ae k u] with x hxc hxsmul hx
  rw [hxc, hxsmul, Pi.smul_apply, hx]
  simp only [convolution_def, smul_apply, lsmul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

@[simp]
theorem schwartzConvolveW1pL_sub (k₁ k₂ : 𝓢(E, ℝ)) :
    schwartzConvolveW1pL (p := p) (k₁ - k₂) =
      schwartzConvolveW1pL k₁ - schwartzConvolveW1pL k₂ := by
  rw [sub_eq_add_neg, schwartzConvolveW1pL_add, ← neg_one_smul ℝ k₂,
    schwartzConvolveW1pL_smul, neg_one_smul, ← sub_eq_add_neg]

/-- **Kernel-difference operator-norm estimate on `W^{1,p}(E)`** (`1 ≤ p ≤ ∞`). -/
theorem norm_schwartzConvolveW1pL_sub_le (k₁ k₂ : 𝓢(E, ℝ)) :
    ‖schwartzConvolveW1pL (p := p) k₁ - schwartzConvolveW1pL k₂‖ ≤ ∫ x, |k₁ x - k₂ x| := by
  rw [← schwartzConvolveW1pL_sub]; exact norm_schwartzConvolveW1pL_le (p := p) (k₁ - k₂)

/-- Applied kernel-difference estimate on `W^{1,p}(E)`. -/
theorem norm_schwartzConvolveW1pL_sub_apply_le (k₁ k₂ : 𝓢(E, ℝ))
    (u : W1p (volume : Measure E) ⊤ p) :
    ‖schwartzConvolveW1pL k₁ u - schwartzConvolveW1pL k₂ u‖ ≤
      (∫ x, |k₁ x - k₂ x|) * ‖u‖ := by
  simpa only [sub_apply] using le_of_opNorm_le _ (norm_schwartzConvolveW1pL_sub_le (p := p) k₁ k₂) u

/-- **Schwartz-kernel convolution on `W^{1,p}(E) ∩ W^{1,q}(E)`** (`1 ≤ p, q ≤ ∞`). -/
def schwartzConvolveW1pInterL (k : 𝓢(E, ℝ)) :
    W1pInter (volume : Measure E) ⊤ p q →L[ℝ] W1pInter (volume : Measure E) ⊤ p q :=
  ContinuousLinearMap.codRestrict
    (((schwartzConvolveW1pL (p := p) k).comp W1pInter.fstL).prod
      ((schwartzConvolveW1pL (p := q) k).comp W1pInter.sndL))
    (w1pInterSubmodule (volume : Measure E) ⊤ p q).toSubmodule
    fun u ↦ by
      change _ ∈ w1pInterSubmodule (volume : Measure E) ⊤ p q
      rw [mem_w1pInterSubmodule_iff]
      simp only [ContinuousLinearMap.prod_apply, comp_apply, W1pInter.fstL_apply,
        W1pInter.sndL_apply]
      have hae : (W1p.value (schwartzConvolveW1pL k (W1pInter.fst u)) : E → ℝ) =ᵐ[volume]
          W1p.value (schwartzConvolveW1pL k (W1pInter.snd u)) := by
        have hcongr := convolution_schwartz_congr_ae (lsmul ℝ ℝ) k
          (W1pInter.value_fst_ae_eq_snd_top u)
        filter_upwards [value_schwartzConvolveW1pL_ae k (W1pInter.fst u),
          value_schwartzConvolveW1pL_ae k (W1pInter.snd u)] with x hxp hxq
        rw [hxp, hxq, hcongr]
      simpa only [Opens.coe_top, Measure.restrict_univ] using hae

/-- First projection of `schwartzConvolveW1pInterL k u`. -/
@[grind =]
theorem fst_schwartzConvolveW1pInterL (k : 𝓢(E, ℝ)) (u : W1pInter (volume : Measure E) ⊤ p q) :
    W1pInter.fst (schwartzConvolveW1pInterL k u) = schwartzConvolveW1pL k (W1pInter.fst u) := (rfl)

/-- Second projection of `schwartzConvolveW1pInterL k u`. -/
@[grind =]
theorem snd_schwartzConvolveW1pInterL (k : 𝓢(E, ℝ)) (u : W1pInter (volume : Measure E) ⊤ p q) :
    W1pInter.snd (schwartzConvolveW1pInterL k u) = schwartzConvolveW1pL k (W1pInter.snd u) := (rfl)

/-- Operator-norm Young bound `‖schwartzConvolveW1pInterL k‖ ≤ ∫ x, |k x|`. -/
theorem norm_schwartzConvolveW1pInterL_le (k : 𝓢(E, ℝ)) :
    ‖schwartzConvolveW1pInterL (p := p) (q := q) k‖ ≤ ∫ x, |k x| := by
  refine opNorm_le_bound _ (integral_nonneg fun _ ↦ abs_nonneg _) fun u ↦ ?_
  rw [W1pInter.norm_eq_max]
  refine max_le ?_ ?_
  · rw [fst_schwartzConvolveW1pInterL (p := p) (q := q) k u]
    exact (norm_schwartzConvolveW1pL_apply_le k _).trans
      (mul_le_mul_of_nonneg_left (W1pInter.norm_fst_le u) (integral_nonneg fun _ ↦ abs_nonneg _))
  · rw [snd_schwartzConvolveW1pInterL (p := p) (q := q) k u]
    exact (norm_schwartzConvolveW1pL_apply_le k _).trans
      (mul_le_mul_of_nonneg_left (W1pInter.norm_snd_le u) (integral_nonneg fun _ ↦ abs_nonneg _))

/-- Associativity of `schwartzConvolveW1pInterL` under `schwartzConvolution`. -/
theorem schwartzConvolveW1pInterL_schwartzConvolveW1pInterL (k₁ k₂ : 𝓢(E, ℝ))
    (u : W1pInter (volume : Measure E) ⊤ p q) :
    schwartzConvolveW1pInterL k₁ (schwartzConvolveW1pInterL k₂ u) =
      schwartzConvolveW1pInterL (schwartzConvolution k₁ k₂) u := by
  apply W1pInter.ext
  simp only [fst_schwartzConvolveW1pInterL, schwartzConvolveW1pL_schwartzConvolveW1pL]

/-- Operator-composition form of associativity for `schwartzConvolveW1pInterL`. -/
theorem schwartzConvolveW1pInterL_comp (k₁ k₂ : 𝓢(E, ℝ)) :
    (schwartzConvolveW1pInterL (p := p) (q := q) k₁).comp (schwartzConvolveW1pInterL k₂) =
      schwartzConvolveW1pInterL (schwartzConvolution k₁ k₂) := by
  ext1 u; exact schwartzConvolveW1pInterL_schwartzConvolveW1pInterL k₁ k₂ u

@[simp]
theorem schwartzConvolveW1pInterL_sub (k₁ k₂ : 𝓢(E, ℝ)) :
    schwartzConvolveW1pInterL (p := p) (q := q) (k₁ - k₂) =
      schwartzConvolveW1pInterL k₁ - schwartzConvolveW1pInterL k₂ := by
  ext1 u; apply W1pInter.ext
  simp only [sub_apply, W1pInter.fst_sub, fst_schwartzConvolveW1pInterL, schwartzConvolveW1pL_sub]

/-- Kernel-difference operator-norm estimate on `W^{1,p}(E) ∩ W^{1,q}(E)`. -/
theorem norm_schwartzConvolveW1pInterL_sub_le (k₁ k₂ : 𝓢(E, ℝ)) :
    ‖schwartzConvolveW1pInterL (p := p) (q := q) k₁ - schwartzConvolveW1pInterL k₂‖ ≤
      ∫ x, |k₁ x - k₂ x| := by
  rw [← schwartzConvolveW1pInterL_sub]
  exact norm_schwartzConvolveW1pInterL_le (p := p) (q := q) (k₁ - k₂)

end W1pConvolve

/-! ### Part 3: Divergence-Form Schwartz Convolution -/

section DivConvolve

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private def divConvolveVal (k : 𝓢(E, ℝ)) (F : E → E) : E → ℝ :=
  (schwartzGradientCLM k : E → E) ⋆[innerSL ℝ, (volume : Measure E)] F

private def divConvolveGrad (k : 𝓢(E, ℝ)) (F : E → E) : E → E :=
  (schwartzHessianCLM k : E → E →L[ℝ] E)
    ⋆[ContinuousLinearMap.id ℝ (E →L[ℝ] E), (volume : Measure E)] F

private theorem divConvolveVal_apply (k : 𝓢(E, ℝ)) (F : E → E) (x : E) :
    divConvolveVal k F x = ∫ y, ⟪∇ (k : E → ℝ) (x - y), F y⟫_ℝ := by
  rw [divConvolveVal, convolution_eq_swap]; rfl

private theorem divConvolveGrad_apply (k : 𝓢(E, ℝ)) (F : E → E) (x : E) :
    divConvolveGrad k F x = ∫ y, fderiv ℝ (∇ (k : E → ℝ)) (x - y) (F y) := by
  rw [divConvolveGrad, convolution_eq_swap]; rfl

private theorem hasWeakFDerivOn_divConvolve (k : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) :
    HasWeakFDerivOn (volume : Measure E) ⊤ (divConvolveVal k F)
      (fun x ↦ innerSL ℝ (divConvolveGrad k F x)) := by
  have hval_mem := memLp_convolution_schwartz (innerSL ℝ) (schwartzGradientCLM k) hF
  have hgrad_mem := memLp_convolution_schwartz
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (schwartzHessianCLM k) hF
  rw [hasWeakFDerivOn_iff]; intro v; rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, (hval_mem.locallyIntegrable Fact.out).locallyIntegrableOn _,
    (((hgrad_mem.inner_const v).ae_eq (Eventually.of_forall fun _ ↦
      (innerSL_apply_apply ℝ _ _).symm)).locallyIntegrable
      Fact.out).locallyIntegrableOn _, fun φ ↦ ?_⟩
  simp only [smul_eq_mul, innerSL_apply_apply]
  have hline_fun : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) =
      fun x ↦ (TestFunction.lineDerivCLM ℝ v φ : 𝓓((⊤ : Opens E), ℝ)) x :=
    funext fun _ ↦ (TestFunction.lineDerivCLM_apply_of_le le_top).symm
  have hφ_line_cont : Continuous fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v := by
    rw [hline_fun]; exact (TestFunction.lineDerivCLM ℝ v φ).contDiff.continuous
  have hφ_line_cpt : HasCompactSupport fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v := by
    rw [hline_fun]; exact (TestFunction.lineDerivCLM ℝ v φ).hasCompactSupport
  let Bv : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] ℝ := ContinuousLinearMap.compL ℝ E E ℝ (innerSL ℝ v)
  have hgrad_inner (x : E) : ⟪divConvolveGrad k F x, v⟫_ℝ =
      ((schwartzHessianCLM k : E → E →L[ℝ] E) ⋆[Bv, (volume : Measure E)] F) x := by
    rw [real_inner_comm]
    have hcomm := (innerSL ℝ v).integral_comp_comm
      (convolutionExistsAt_schwartz (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
        (schwartzHessianCLM k) hF x).integrable
    simpa only [divConvolveGrad, convolution_def, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, Bv, compL_apply, comp_apply] using hcomm.symm
  rw [divConvolveVal,
    integral_mul_convolution_schwartz_eq_left (innerSL ℝ) (schwartzGradientCLM k) hF
      hφ_line_cont hφ_line_cpt]
  simp_rw [hgrad_inner]
  rw [integral_mul_convolution_schwartz_eq_left Bv (schwartzHessianCLM k) hF
      φ.contDiff.continuous φ.hasCompactSupport, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  let gy : E → ℝ := fun x ↦ ⟪∇ (k : E → ℝ) (x - y), F y⟫_ℝ
  let gy' : E → ℝ := fun x ↦ ⟪fderiv ℝ (∇ (k : E → ℝ)) (x - y) v, F y⟫_ℝ
  have hgy_cont : Continuous gy :=
    ((schwartzGradientCLM k).continuous.comp (continuous_id.sub continuous_const)).inner
      continuous_const
  have hgy'_cont : Continuous gy' :=
    (((schwartzHessianCLM k).continuous.comp (continuous_id.sub continuous_const)).clm_apply
      continuous_const).inner continuous_const
  have hderiv_y : ∀ x ∈ ((⊤ : Opens E) : Set E), HasLineDerivAt ℝ gy (gy' x) x v := by
    intro x _
    have hsub : HasFDerivAt (fun z : E ↦ z - y) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const y
    have hgk : HasFDerivAt (∇ (k : E → ℝ)) (fderiv ℝ (∇ (k : E → ℝ)) (x - y)) (x - y) :=
      (schwartzGradientCLM k).hasFDerivAt (x - y)
    have hcomp := ((innerSL ℝ (F y)).hasFDerivAt.comp x (hgk.comp x hsub)).hasLineDerivAt v
    have hgy_eq : ((innerSL ℝ (F y)) ∘ (∇ (k : E → ℝ) ∘ fun z : E ↦ z - y)) = gy := by
      ext z; simp [gy, real_inner_comm]
    have hgy'_eq : ((innerSL ℝ (F y)).comp
        ((fderiv ℝ (∇ (k : E → ℝ)) (x - y)).comp (ContinuousLinearMap.id ℝ E))) v = gy' x := by
      simp [gy', real_inner_comm]
    rwa [hgy_eq, hgy'_eq] at hcomp
  have hibp := (hasWeakLineDerivOn_of_hasLineDerivAt (μ := (volume : Measure E))
    (hgy_cont.locallyIntegrable.locallyIntegrableOn _)
    (hgy'_cont.locallyIntegrable.locallyIntegrableOn _) hderiv_y)
    |>.integral_lineDeriv_smul_eq_neg_integral_smul φ
  simp only [smul_eq_mul, gy, gy'] at hibp
  have hlhs : (∫ x, lineDeriv ℝ (φ : E → ℝ) x v *
      (innerSL ℝ ((schwartzGradientCLM k) (x - y))) (F y)) =
      ∫ x, lineDeriv ℝ (φ : E → ℝ) x v * ⟪∇ (k : E → ℝ) (x - y), F y⟫_ℝ := rfl
  rw [hlhs, hibp]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Bv]
  simp only [compL_apply, comp_apply, innerSL_apply_apply, schwartzHessianCLM_apply]
  rw [inner_fderiv_gradient_eq (k.smooth 2) (x - y) v (F y)]

/-- **Divergence-form Schwartz convolution in `W^{1,p}(E)`.** Represents
`x ↦ ∫ y, ⟪∇k (x - y), F y⟫_ℝ` in `W1p (volume : Measure E) ⊤ p` with weak gradient
`x ↦ ∫ y, fderiv ℝ (∇k) (x - y) (F y)` for any `1 ≤ p ≤ ∞`. -/
def schwartzDivConvolveW1p (k : 𝓢(E, ℝ)) {F : E → E} (hF : MemLp F p (volume : Measure E)) :
    W1p (volume : Measure E) ⊤ p :=
  let hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  have hv : MemLp (divConvolveVal k F) p ((volume : Measure E).restrict (⊤ : Opens E)) := by
    rw [hμ]; exact memLp_convolution_schwartz (innerSL ℝ) (schwartzGradientCLM k) hF
  have hg : MemLp (divConvolveGrad k F) p ((volume : Measure E).restrict (⊤ : Opens E)) := by
    rw [hμ]; exact memLp_convolution_schwartz (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
      (schwartzHessianCLM k) hF
  W1p.mk (hv.toLp (divConvolveVal k F)) (hg.toLp (divConvolveGrad k F)) <| by
    refine ((hasWeakFDerivOn_divConvolve k hF).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg.coeFn_toLp] with x hx; rw [hx]

/-- Almost-everywhere formula for the value of `schwartzDivConvolveW1p k hF`. -/
theorem value_schwartzDivConvolveW1p_ae (k : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) :
    (W1p.value (schwartzDivConvolveW1p k hF) : E → ℝ) =ᵐ[volume]
      fun x ↦ ∫ y, ⟪∇ (k : E → ℝ) (x - y), F y⟫_ℝ := by
  have hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  have hv : MemLp (divConvolveVal k F) p ((volume : Measure E).restrict (⊤ : Opens E)) := by
    rw [hμ]; exact memLp_convolution_schwartz (innerSL ℝ) (schwartzGradientCLM k) hF
  exact (by simpa only [schwartzDivConvolveW1p, W1p.value_mk, hμ] using
    hv.coeFn_toLp : (W1p.value (schwartzDivConvolveW1p k hF) : E → ℝ) =ᵐ[volume]
      divConvolveVal k F).trans (Eventually.of_forall (divConvolveVal_apply k F))

/-- Almost-everywhere formula for the weak gradient of `schwartzDivConvolveW1p k hF`. -/
theorem gradient_schwartzDivConvolveW1p_ae (k : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) :
    (W1p.gradient (schwartzDivConvolveW1p k hF) : E → E) =ᵐ[volume]
      fun x ↦ ∫ y, fderiv ℝ (∇ (k : E → ℝ)) (x - y) (F y) := by
  have hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  have hg : MemLp (divConvolveGrad k F) p ((volume : Measure E).restrict (⊤ : Opens E)) := by
    rw [hμ]; exact memLp_convolution_schwartz (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
      (schwartzHessianCLM k) hF
  exact (by simpa only [schwartzDivConvolveW1p, W1p.gradient_mk, hμ] using
    hg.coeFn_toLp : (W1p.gradient (schwartzDivConvolveW1p k hF) : E → E) =ᵐ[volume]
      divConvolveGrad k F).trans (Eventually.of_forall (divConvolveGrad_apply k F))

/-- `Lᵖ` bound on the value of `schwartzDivConvolveW1p k hF` in `ℝ≥0∞`. -/
theorem eLpNorm_value_schwartzDivConvolveW1p_le (k : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) :
    eLpNorm (W1p.value (schwartzDivConvolveW1p k hF)) p volume ≤
      eLpNorm (∇ (k : E → ℝ)) 1 volume * eLpNorm F p volume := by
  rw [eLpNorm_congr_ae ((value_schwartzDivConvolveW1p_ae k hF).trans
    (Eventually.of_forall fun x ↦ (divConvolveVal_apply k F x).symm))]
  exact eLpNorm_convolution_schwartz_le_of_opNorm_le_one (p := p) (innerSL ℝ) opNorm_innerSL_le_one
    (schwartzGradientCLM k) hF.aestronglyMeasurable

/-- `Lᵖ` bound on the weak gradient of `schwartzDivConvolveW1p k hF` in `ℝ≥0∞`. -/
theorem eLpNorm_gradient_schwartzDivConvolveW1p_le (k : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) :
    eLpNorm (W1p.gradient (schwartzDivConvolveW1p k hF)) p volume ≤
      eLpNorm (fderiv ℝ (∇ (k : E → ℝ))) 1 volume * eLpNorm F p volume := by
  rw [eLpNorm_congr_ae ((gradient_schwartzDivConvolveW1p_ae k hF).trans
    (Eventually.of_forall fun x ↦ (divConvolveGrad_apply k F x).symm))]
  exact eLpNorm_convolution_schwartz_le_of_opNorm_le_one (p := p)
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) norm_id_le
    (schwartzHessianCLM k) hF.aestronglyMeasurable

/-- **Dispersive `L^∞` bound on the value of `schwartzDivConvolveW1p k hF`** (`r⁻¹ + r'⁻¹ = 1`). -/
theorem eLpNorm_value_schwartzDivConvolveW1p_top_le (k : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) {r r' : ℝ≥0∞} (hr : 1 ≤ r) (hrr' : r⁻¹ + r'⁻¹ = 1) :
    eLpNorm (W1p.value (schwartzDivConvolveW1p k hF)) ∞ volume ≤
      eLpNorm (∇ (k : E → ℝ)) r' volume * eLpNorm F r volume := by
  rw [eLpNorm_congr_ae ((value_schwartzDivConvolveW1p_ae k hF).trans
    (Eventually.of_forall fun x ↦ (divConvolveVal_apply k F x).symm))]
  exact eLpNorm_convolution_schwartz_top_le_of_opNorm_le_one (innerSL ℝ) opNorm_innerSL_le_one
    (schwartzGradientCLM k) hF.aestronglyMeasurable hr hrr'

/-- **Dispersive `L^∞` bound on the weak gradient of `schwartzDivConvolveW1p k hF`**. -/
theorem eLpNorm_gradient_schwartzDivConvolveW1p_top_le (k : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) {r r' : ℝ≥0∞} (hr : 1 ≤ r) (hrr' : r⁻¹ + r'⁻¹ = 1) :
    eLpNorm (W1p.gradient (schwartzDivConvolveW1p k hF)) ∞ volume ≤
      eLpNorm (fderiv ℝ (∇ (k : E → ℝ))) r' volume * eLpNorm F r volume := by
  rw [eLpNorm_congr_ae ((gradient_schwartzDivConvolveW1p_ae k hF).trans
    (Eventually.of_forall fun x ↦ (divConvolveGrad_apply k F x).symm))]
  exact eLpNorm_convolution_schwartz_top_le_of_opNorm_le_one
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) norm_id_le
    (schwartzHessianCLM k) hF.aestronglyMeasurable hr hrr'

omit [Fact (1 ≤ p)] in
private theorem lp_norm_le_integral_norm_mul_of_eLpNorm_le {G₀ G₁ : Type*}
    [NormedAddCommGroup G₀] [NormedAddCommGroup G₁]
    {f : Lp G₀ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    {K : E → G₁} {F : E → E} (hK : Integrable K volume) (hF : MemLp F p volume)
    (hle : eLpNorm f p volume ≤ eLpNorm K 1 volume * eLpNorm F p volume) :
    ‖f‖ ≤ (∫ x, ‖K x‖) * (eLpNorm F p volume).toReal := by
  have hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  have heq : eLpNorm (f : E → G₀) p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) =
      eLpNorm (f : E → G₀) p volume := congrArg (fun ν : Measure E ↦ eLpNorm (f : E → G₀) p ν) hμ
  rw [Lp.norm_def, heq]
  have hfin := ENNReal.mul_ne_top
    (memLp_one_iff_integrable.2 hK).eLpNorm_lt_top.ne hF.eLpNorm_lt_top.ne
  refine (ENNReal.toReal_mono hfin hle).trans_eq ?_
  rw [ENNReal.toReal_mul, toReal_eLpNorm_one_eq_integral_norm hK]

/-- Real `Lᵖ` norm bound on the value of `schwartzDivConvolveW1p k hF`. -/
theorem norm_value_schwartzDivConvolveW1p_le (k : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) :
    ‖W1p.value (schwartzDivConvolveW1p k hF)‖ ≤
      (∫ x, ‖∇ (k : E → ℝ) x‖) * (eLpNorm F p volume).toReal :=
  lp_norm_le_integral_norm_mul_of_eLpNorm_le ((schwartzGradientCLM k).integrable (μ := volume)) hF
    (eLpNorm_value_schwartzDivConvolveW1p_le k hF)

/-- Real `Lᵖ` norm bound on the weak gradient of `schwartzDivConvolveW1p k hF`. -/
theorem norm_gradient_schwartzDivConvolveW1p_le (k : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) :
    ‖W1p.gradient (schwartzDivConvolveW1p k hF)‖ ≤
      (∫ x, ‖fderiv ℝ (∇ (k : E → ℝ)) x‖) * (eLpNorm F p volume).toReal :=
  lp_norm_le_integral_norm_mul_of_eLpNorm_le ((schwartzHessianCLM k).integrable (μ := volume)) hF
    (eLpNorm_gradient_schwartzDivConvolveW1p_le k hF)

/-- **`W^{1,p}(E)` norm bound on `schwartzDivConvolveW1p k hF`**. -/
theorem norm_schwartzDivConvolveW1p_le (k : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) :
    ‖schwartzDivConvolveW1p k hF‖ ≤
      ((∫ x, ‖∇ (k : E → ℝ) x‖) + ∫ x, ‖fderiv ℝ (∇ (k : E → ℝ)) x‖) *
        (eLpNorm F p volume).toReal := by
  refine (W1p.norm_le_norm_value_add_norm_gradient _).trans ?_
  linarith [norm_value_schwartzDivConvolveW1p_le k hF, norm_gradient_schwartzDivConvolveW1p_le k hF]

@[simp]
theorem schwartzDivConvolveW1p_sub_left (k₁ k₂ : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) :
    schwartzDivConvolveW1p (k₁ - k₂) hF =
      schwartzDivConvolveW1p k₁ hF - schwartzDivConvolveW1p k₂ hF := by
  refine w1p_top_ext_of_value_ae ?_
  have hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  have hsub_ae : (W1p.value (schwartzDivConvolveW1p k₁ hF - schwartzDivConvolveW1p k₂ hF) : E → ℝ)
      =ᵐ[volume] ⇑(W1p.value (schwartzDivConvolveW1p k₁ hF)) -
        ⇑(W1p.value (schwartzDivConvolveW1p k₂ hF)) := by
    simpa only [hμ] using
      W1p.value_sub_ae (schwartzDivConvolveW1p k₁ hF) (schwartzDivConvolveW1p k₂ hF)
  filter_upwards [value_schwartzDivConvolveW1p_ae (k₁ - k₂) hF, hsub_ae,
    value_schwartzDivConvolveW1p_ae k₁ hF, value_schwartzDivConvolveW1p_ae k₂ hF]
    with x hx12 hxsub hx1 hx2
  rw [hx12, hxsub, Pi.sub_apply, hx1, hx2, ← divConvolveVal_apply, ← divConvolveVal_apply,
    ← divConvolveVal_apply, divConvolveVal, divConvolveVal, divConvolveVal, map_sub]
  simp only [convolution_def, sub_apply, map_sub]
  exact integral_sub
    (convolutionExistsAt_schwartz (innerSL ℝ) (schwartzGradientCLM k₁) hF x).integrable
    (convolutionExistsAt_schwartz (innerSL ℝ) (schwartzGradientCLM k₂) hF x).integrable

/-- Subtraction in the vector-field argument of `schwartzDivConvolveW1p`. -/
theorem schwartzDivConvolveW1p_sub_right (k : 𝓢(E, ℝ)) {F₁ F₂ : E → E}
    (hF₁ : MemLp F₁ p (volume : Measure E)) (hF₂ : MemLp F₂ p (volume : Measure E)) :
    schwartzDivConvolveW1p k (hF₁.sub hF₂) =
      schwartzDivConvolveW1p k hF₁ - schwartzDivConvolveW1p k hF₂ := by
  refine w1p_top_ext_of_value_ae ?_
  have hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  have hsub_ae : (W1p.value (schwartzDivConvolveW1p k hF₁ - schwartzDivConvolveW1p k hF₂) : E → ℝ)
      =ᵐ[volume] ⇑(W1p.value (schwartzDivConvolveW1p k hF₁)) -
        ⇑(W1p.value (schwartzDivConvolveW1p k hF₂)) := by
    simpa only [hμ] using
      W1p.value_sub_ae (schwartzDivConvolveW1p k hF₁) (schwartzDivConvolveW1p k hF₂)
  filter_upwards [value_schwartzDivConvolveW1p_ae k (hF₁.sub hF₂), hsub_ae,
    value_schwartzDivConvolveW1p_ae k hF₁, value_schwartzDivConvolveW1p_ae k hF₂]
    with x hx12 hxsub hx1 hx2
  rw [hx12, hxsub, Pi.sub_apply, hx1, hx2, ← divConvolveVal_apply, ← divConvolveVal_apply,
    ← divConvolveVal_apply, divConvolveVal, divConvolveVal, divConvolveVal]
  simp only [convolution_def, Pi.sub_apply, map_sub]
  exact integral_sub
    (convolutionExistsAt_schwartz (innerSL ℝ) (schwartzGradientCLM k) hF₁ x).integrable
    (convolutionExistsAt_schwartz (innerSL ℝ) (schwartzGradientCLM k) hF₂ x).integrable

private theorem integral_norm_gradient_hessian_sub (k₁ k₂ : 𝓢(E, ℝ)) :
    (∫ x, ‖∇ ((k₁ - k₂ : 𝓢(E, ℝ)) : E → ℝ) x‖) +
        ∫ x, ‖fderiv ℝ (∇ ((k₁ - k₂ : 𝓢(E, ℝ)) : E → ℝ)) x‖ =
      (∫ x, ‖∇ (k₁ : E → ℝ) x - ∇ (k₂ : E → ℝ) x‖) +
        ∫ x, ‖fderiv ℝ (∇ (k₁ : E → ℝ)) x - fderiv ℝ (∇ (k₂ : E → ℝ)) x‖ := by
  congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  · dsimp only; rw [← schwartzGradientCLM_apply, map_sub]; rfl
  · dsimp only; rw [← schwartzHessianCLM_apply, map_sub]; rfl

/-- **Kernel-difference `W^{1,p}(E)` norm bound for `schwartzDivConvolveW1p`**. -/
theorem norm_schwartzDivConvolveW1p_sub_le (k₁ k₂ : 𝓢(E, ℝ)) {F : E → E}
    (hF : MemLp F p (volume : Measure E)) :
    ‖schwartzDivConvolveW1p k₁ hF - schwartzDivConvolveW1p k₂ hF‖ ≤
      ((∫ x, ‖∇ (k₁ : E → ℝ) x - ∇ (k₂ : E → ℝ) x‖) +
        ∫ x, ‖fderiv ℝ (∇ (k₁ : E → ℝ)) x - fderiv ℝ (∇ (k₂ : E → ℝ)) x‖) *
        (eLpNorm F p volume).toReal := by
  rw [← schwartzDivConvolveW1p_sub_left, ← integral_norm_gradient_hessian_sub]
  exact norm_schwartzDivConvolveW1p_le (k₁ - k₂) hF

/-- Vector-field difference `W^{1,p}(E)` norm bound for `schwartzDivConvolveW1p`. -/
theorem norm_schwartzDivConvolveW1p_sub_right_le (k : 𝓢(E, ℝ)) {F₁ F₂ : E → E}
    (hF₁ : MemLp F₁ p (volume : Measure E)) (hF₂ : MemLp F₂ p (volume : Measure E)) :
    ‖schwartzDivConvolveW1p k hF₁ - schwartzDivConvolveW1p k hF₂‖ ≤
      ((∫ x, ‖∇ (k : E → ℝ) x‖) + ∫ x, ‖fderiv ℝ (∇ (k : E → ℝ)) x‖) *
        (eLpNorm (F₁ - F₂) p volume).toReal := by
  rw [← schwartzDivConvolveW1p_sub_right]; exact norm_schwartzDivConvolveW1p_le k (hF₁.sub hF₂)

/-- **Divergence-form Schwartz convolution in `W^{1,p}(E) ∩ W^{1,q}(E)`** (`1 ≤ p, q ≤ ∞`). -/
def schwartzDivConvolveW1pInter (k : 𝓢(E, ℝ)) {F : E → E}
    (hFp : MemLp F p (volume : Measure E)) (hFq : MemLp F q (volume : Measure E)) :
    W1pInter (volume : Measure E) ⊤ p q :=
  W1pInter.mk (schwartzDivConvolveW1p k hFp) (schwartzDivConvolveW1p k hFq) <| by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (value_schwartzDivConvolveW1p_ae k hFp).trans (value_schwartzDivConvolveW1p_ae k hFq).symm

@[simp, grind =]
theorem fst_schwartzDivConvolveW1pInter (k : 𝓢(E, ℝ)) {F : E → E}
    (hFp : MemLp F p (volume : Measure E)) (hFq : MemLp F q (volume : Measure E)) :
    W1pInter.fst (schwartzDivConvolveW1pInter k hFp hFq) = schwartzDivConvolveW1p k hFp := (rfl)

@[simp, grind =]
theorem snd_schwartzDivConvolveW1pInter (k : 𝓢(E, ℝ)) {F : E → E}
    (hFp : MemLp F p (volume : Measure E)) (hFq : MemLp F q (volume : Measure E)) :
    W1pInter.snd (schwartzDivConvolveW1pInter k hFp hFq) = schwartzDivConvolveW1p k hFq := (rfl)

/-- Norm bound on `schwartzDivConvolveW1pInter` in `W^{1,p}(E) ∩ W^{1,q}(E)`. -/
theorem norm_schwartzDivConvolveW1pInter_le (k : 𝓢(E, ℝ)) {F : E → E}
    (hFp : MemLp F p (volume : Measure E)) (hFq : MemLp F q (volume : Measure E)) :
    ‖schwartzDivConvolveW1pInter k hFp hFq‖ ≤
      ((∫ x, ‖∇ (k : E → ℝ) x‖) + ∫ x, ‖fderiv ℝ (∇ (k : E → ℝ)) x‖) *
        max (eLpNorm F p volume).toReal (eLpNorm F q volume).toReal := by
  have hc : 0 ≤ (∫ x, ‖∇ (k : E → ℝ) x‖) + ∫ x, ‖fderiv ℝ (∇ (k : E → ℝ)) x‖ :=
    add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [W1pInter.norm_le_iff, fst_schwartzDivConvolveW1pInter, snd_schwartzDivConvolveW1pInter]
  exact ⟨(norm_schwartzDivConvolveW1p_le k hFp).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hc),
    (norm_schwartzDivConvolveW1p_le k hFq).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)⟩

/-- Kernel-difference norm bound on `schwartzDivConvolveW1pInter` in `W^{1,p}(E) ∩ W^{1,q}(E)`. -/
theorem norm_schwartzDivConvolveW1pInter_sub_le (k₁ k₂ : 𝓢(E, ℝ)) {F : E → E}
    (hFp : MemLp F p (volume : Measure E)) (hFq : MemLp F q (volume : Measure E)) :
    ‖schwartzDivConvolveW1pInter k₁ hFp hFq - schwartzDivConvolveW1pInter k₂ hFp hFq‖ ≤
      ((∫ x, ‖∇ (k₁ : E → ℝ) x - ∇ (k₂ : E → ℝ) x‖) +
        ∫ x, ‖fderiv ℝ (∇ (k₁ : E → ℝ)) x - fderiv ℝ (∇ (k₂ : E → ℝ)) x‖) *
        max (eLpNorm F p volume).toReal (eLpNorm F q volume).toReal := by
  have hsub : schwartzDivConvolveW1pInter k₁ hFp hFq - schwartzDivConvolveW1pInter k₂ hFp hFq =
      schwartzDivConvolveW1pInter (k₁ - k₂) hFp hFq := by
    apply W1pInter.ext
    simp only [W1pInter.fst_sub, fst_schwartzDivConvolveW1pInter, schwartzDivConvolveW1p_sub_left]
  rw [hsub, ← integral_norm_gradient_hessian_sub]
  exact norm_schwartzDivConvolveW1pInter_le (k₁ - k₂) hFp hFq

/-- Vector-field difference norm bound on `schwartzDivConvolveW1pInter` in
`W^{1,p}(E) ∩ W^{1,q}(E)`. -/
theorem norm_schwartzDivConvolveW1pInter_sub_right_le (k : 𝓢(E, ℝ)) {F₁ F₂ : E → E}
    (hFp₁ : MemLp F₁ p (volume : Measure E)) (hFq₁ : MemLp F₁ q (volume : Measure E))
    (hFp₂ : MemLp F₂ p (volume : Measure E)) (hFq₂ : MemLp F₂ q (volume : Measure E)) :
    ‖schwartzDivConvolveW1pInter k hFp₁ hFq₁ - schwartzDivConvolveW1pInter k hFp₂ hFq₂‖ ≤
      ((∫ x, ‖∇ (k : E → ℝ) x‖) + ∫ x, ‖fderiv ℝ (∇ (k : E → ℝ)) x‖) *
        max (eLpNorm (F₁ - F₂) p volume).toReal (eLpNorm (F₁ - F₂) q volume).toReal := by
  have hsub : schwartzDivConvolveW1pInter k hFp₁ hFq₁ - schwartzDivConvolveW1pInter k hFp₂ hFq₂ =
      schwartzDivConvolveW1pInter k (hFp₁.sub hFp₂) (hFq₁.sub hFq₂) := by
    apply W1pInter.ext
    rw [W1pInter.fst_sub, fst_schwartzDivConvolveW1pInter, fst_schwartzDivConvolveW1pInter,
      fst_schwartzDivConvolveW1pInter, schwartzDivConvolveW1p_sub_right]
  rw [hsub]
  exact norm_schwartzDivConvolveW1pInter_le k (hFp₁.sub hFp₂) (hFq₁.sub hFq₂)

end DivConvolve

end SchwartzConvolution

end PaperLib.Sobolev
