module

public import PaperLib.Dynamics.Nonautonomous.TimedNormDichotomy.TimedNormFamily

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Young

/-!
# Time-Dependent $L^p(\mathbb{R}, X; \|\cdot\|_t)$ Banach Spaces

This module constructs the time-dependent Bochner--Lebesgue Banach spaces
$L^p(\mathbb{R}, X; \|\cdot\|_t)$ ($1 \le p \le \infty$) associated with a measurable exponentially
tempered norm family $t \mapsto \|\cdot\|_t$ on a Banach space $X$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, proves completeness, and establishes Young convolution
and local interval Hölder estimates in the time-dependent norm.

## Main definitions

- `PaperLib.MeasureTheory.timedELpNorm`, `PaperLib.MeasureTheory.timedLpNorm`: extended and
  real-valued $L^p$ norms with respect to a timed norm family.
- `PaperLib.MeasureTheory.TimedLp`, `PaperLib.MeasureTheory.TimedLp.ofAEStronglyMeasurable`:
  the Banach space $L^p(\mathbb{R}, X; \|\cdot\|_t)$ and its constructor from a.e. strongly
  measurable functions.

## Main results

- `PaperLib.MeasureTheory.timedELpNorm_le_convolution`,
  `PaperLib.MeasureTheory.timedLpNorm_le_convolution`: Young convolution estimates in the
  time-dependent norm.
- `PaperLib.MeasureTheory.timedELpNorm_restrict_Ioc_le`,
  `PaperLib.MeasureTheory.integral_Ioc_eval_le_timedLpNorm`: local $L^q$-to-$L^p$ and interval
  integral Hölder comparisons.

## References

- C. Chicone and Y. Latushkin, *Evolution Semigroups in Dynamical Systems and Differential
  Equations*, Mathematical Surveys and Monographs **70**, AMS, Providence, RI, 1999,
  doi:10.1090/surv/070.
- N. V. Minh, F. Räbiger, and R. Schnaubelt, *Exponential stability, exponential expansiveness,
  and exponential dichotomy of evolution equations on the half-line*, Integral Equations Operator
  Theory **32** (1998), 332–353, doi:10.1007/BF01203774.
- L. Barreira and C. Valls, *Stability of Nonautonomous Differential Equations*, Lecture Notes in
  Mathematics **1926**, Springer, Berlin, 2007, doi:10.1007/978-3-540-74775-8.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Extended and real-valued time-dependent $L^p$ norms -/

section TimedELpNorm

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Extended $L^p$ norm of $f : \mathbb{R} \to X$ with respect to the time-dependent norm family
`pNorm`: $\|f\|_{L^p_t} = \|t \mapsto \|f(t)\|_t\|_{L^p(\mathbb{R})}$. -/
@[expose] noncomputable def timedELpNorm (pNorm : ℝ → Seminorm 𝕜 X) (f : ℝ → X) (p : ℝ≥0∞) :
    ℝ≥0∞ :=
  eLpNorm (fun t ↦ pNorm t (f t)) p volume

lemma timedELpNorm_def (pNorm : ℝ → Seminorm 𝕜 X) (f : ℝ → X) (p : ℝ≥0∞) :
    timedELpNorm pNorm f p = eLpNorm (fun t ↦ pNorm t (f t)) p volume := rfl

/-- Real-valued $L^p$ norm of $f : \mathbb{R} \to X$ with respect to the time-dependent norm
family `pNorm`. -/
@[expose] noncomputable def timedLpNorm (pNorm : ℝ → Seminorm 𝕜 X) (f : ℝ → X) (p : ℝ≥0∞) : ℝ :=
  (timedELpNorm pNorm f p).toReal

lemma timedLpNorm_def (pNorm : ℝ → Seminorm 𝕜 X) (f : ℝ → X) (p : ℝ≥0∞) :
    timedLpNorm pNorm f p = (timedELpNorm pNorm f p).toReal := rfl

lemma eLpNorm_le_timedELpNorm {pNorm : ℝ → Seminorm 𝕜 X} (h : HasTimedNormFamily pNorm)
    {f : ℝ → X} (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞) :
    eLpNorm f p volume ≤ timedELpNorm pNorm f p :=
  eLpNorm_mono_real hf fun t ↦ h.norm_le t (f t)

lemma timedELpNorm_congr_ae {pNorm : ℝ → Seminorm 𝕜 X} {f g : ℝ → X}
    (hfg : f =ᵐ[volume] g) (p : ℝ≥0∞) :
    timedELpNorm pNorm f p = timedELpNorm pNorm g p :=
  eLpNorm_congr_ae (hfg.mono fun t ht ↦ congrArg (pNorm t) ht)

lemma timedLpNorm_congr_ae {pNorm : ℝ → Seminorm 𝕜 X} {f g : ℝ → X}
    (hfg : f =ᵐ[volume] g) (p : ℝ≥0∞) :
    timedLpNorm pNorm f p = timedLpNorm pNorm g p :=
  congrArg ENNReal.toReal (timedELpNorm_congr_ae hfg p)

lemma timedELpNorm_add_le {pNorm : ℝ → Seminorm 𝕜 X} (h : HasTimedNormFamily pNorm)
    {f g : ℝ → X} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    timedELpNorm pNorm (f + g) p ≤ timedELpNorm pNorm f p + timedELpNorm pNorm g p := by
  have hsum : AEStronglyMeasurable (fun t ↦ pNorm t ((f + g) t)) volume :=
    h.aestronglyMeasurable_eval (hf.add hg)
  calc timedELpNorm pNorm (f + g) p
      ≤ eLpNorm (fun t ↦ pNorm t (f t) + pNorm t (g t)) p volume := by
        refine eLpNorm_mono_real hsum fun t ↦ ?_
        rw [Real.norm_of_nonneg (apply_nonneg (pNorm t) _)]
        exact map_add_le_add (pNorm t) (f t) (g t)
    _ ≤ timedELpNorm pNorm f p + timedELpNorm pNorm g p := eLpNorm_add_le hp

lemma timedELpNorm_smul (pNorm : ℝ → Seminorm 𝕜 X) (c : 𝕜) (f : ℝ → X) (p : ℝ≥0∞) :
    timedELpNorm pNorm (c • f) p = ‖c‖ₑ * timedELpNorm pNorm f p := by
  have h_eq : (fun t ↦ pNorm t ((c • f) t)) = ‖c‖ • fun t ↦ pNorm t (f t) := by
    ext t
    simp [map_smul_eq_mul]
  rw [timedELpNorm_def, h_eq, eLpNorm_const_smul, eNorm_norm, timedELpNorm_def]

lemma timedELpNorm_eq_zero_iff {pNorm : ℝ → Seminorm 𝕜 X} (h : HasTimedNormFamily pNorm)
    {f : ℝ → X} {p : ℝ≥0∞} (hp : p ≠ 0) :
    timedELpNorm pNorm f p = 0 ↔ f =ᵐ[volume] 0 := by
  rw [timedELpNorm_def, eLpNorm_eq_zero_iff hp]
  refine ⟨fun hae ↦ hae.mono fun t ht ↦ (h.eq_zero_iff t (f t)).mp ht,
    fun hae ↦ hae.mono fun t ht ↦ (h.eq_zero_iff t (f t)).mpr ht⟩

end TimedELpNorm

/-! ### 2. The Banach space `TimedLp` -/

section TimedLp

/-- Time-dependent $L^p(\mathbb{R}, X; \|\cdot\|_t)$ space, consisting of elements of
$L^p(\mathbb{R}, X)$ whose time-dependent $L^p$ norm is finite. -/
@[ext]
structure TimedLp (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) where
  /-- Underlying equivalence class in $L^p(\mathbb{R}, X)$. -/
  toLp : Lp X p (volume : Measure ℝ)
  /-- Finiteness of the extended time-dependent $L^p$ norm. -/
  timedELpNorm_lt_top : eLpNorm (fun t ↦ pNorm t (toLp t)) p (volume : Measure ℝ) < ⊤

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma TimedLp.toLp_injective {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞} :
    Function.Injective (TimedLp.toLp : TimedLp 𝕜 X pNorm p → Lp X p volume) :=
  fun _ _ h ↦ TimedLp.ext h

noncomputable instance instCoeFunTimedLp (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) :
    CoeFun (TimedLp 𝕜 X pNorm p) (fun _ ↦ ℝ → X) where
  coe f := f.toLp

lemma TimedLp.ext_ae {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞} {f g : TimedLp 𝕜 X pNorm p}
    (h : (f : ℝ → X) =ᵐ[volume] g) : f = g :=
  TimedLp.ext (Lp.ext h)

noncomputable instance instNormTimedLp (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) :
    Norm (TimedLp 𝕜 X pNorm p) where
  norm f := (eLpNorm (fun t ↦ pNorm t (f t)) p volume).toReal

lemma TimedLp.norm_def {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞} (f : TimedLp 𝕜 X pNorm p) :
    ‖f‖ = (eLpNorm (fun t ↦ pNorm t (f t)) p volume).toReal := rfl

lemma TimedLp.norm_eq_timedLpNorm {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (f : TimedLp 𝕜 X pNorm p) :
    ‖f‖ = timedLpNorm pNorm f p := rfl

private lemma timedELpNorm_toLp_zero {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞} :
    eLpNorm (fun t ↦ pNorm t ((0 : Lp X p volume) t)) p volume < ⊤ := by
  have hae : (fun t ↦ pNorm t ((0 : Lp X p volume) t)) =ᵐ[volume] 0 :=
    (Lp.coeFn_zero X p volume).mono fun t ht ↦ by dsimp only; rw [ht]; simp
  rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  exact ENNReal.zero_lt_top

noncomputable instance instZeroTimedLp (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) :
    Zero (TimedLp 𝕜 X pNorm p) where
  zero := ⟨0, by exact timedELpNorm_toLp_zero⟩

@[simp]
lemma TimedLp.toLp_zero {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞} :
    (0 : TimedLp 𝕜 X pNorm p).toLp = 0 := rfl

lemma TimedLp.coe_zero {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞} :
    ((0 : TimedLp 𝕜 X pNorm p) : ℝ → X) =ᵐ[volume] 0 :=
  Lp.coeFn_zero X p volume

private lemma timedELpNorm_toLp_neg {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (f : TimedLp 𝕜 X pNorm p) :
    eLpNorm (fun t ↦ pNorm t ((-f.toLp : Lp X p volume) t)) p volume < ⊤ := by
  have hae : (fun t ↦ pNorm t ((-f.toLp : Lp X p volume) t)) =ᵐ[volume]
      fun t ↦ pNorm t (f t) :=
    (Lp.coeFn_neg f.toLp).mono fun t ht ↦ by dsimp only; rw [ht]; simp
  rw [eLpNorm_congr_ae hae]
  exact f.timedELpNorm_lt_top

noncomputable instance instNegTimedLp (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) :
    Neg (TimedLp 𝕜 X pNorm p) where
  neg f := ⟨-f.toLp, by exact timedELpNorm_toLp_neg f⟩

@[simp]
lemma TimedLp.toLp_neg {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞} (f : TimedLp 𝕜 X pNorm p) :
    (-f).toLp = -f.toLp := rfl

lemma TimedLp.coe_neg {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞} (f : TimedLp 𝕜 X pNorm p) :
    ((-f : TimedLp 𝕜 X pNorm p) : ℝ → X) =ᵐ[volume] -f :=
  Lp.coeFn_neg f.toLp

private lemma timedELpNorm_toLp_smul {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (c : 𝕜) (f : TimedLp 𝕜 X pNorm p) :
    eLpNorm (fun t ↦ pNorm t ((c • f.toLp : Lp X p volume) t)) p volume < ⊤ := by
  have hae : (fun t ↦ pNorm t ((c • f.toLp : Lp X p volume) t)) =ᵐ[volume]
      ‖c‖ • fun t ↦ pNorm t (f t) :=
    (Lp.coeFn_smul c f.toLp).mono fun t ht ↦ by dsimp only; rw [ht]; simp [map_smul_eq_mul]
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]
  exact ENNReal.mul_lt_top eNorm_lt_top f.timedELpNorm_lt_top

noncomputable instance instSMulTimedLp (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) :
    SMul 𝕜 (TimedLp 𝕜 X pNorm p) where
  smul c f := ⟨c • f.toLp, by exact timedELpNorm_toLp_smul c f⟩

@[simp]
lemma TimedLp.toLp_smul {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (c : 𝕜) (f : TimedLp 𝕜 X pNorm p) :
    (c • f).toLp = c • f.toLp := rfl

lemma TimedLp.coe_smul {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (c : 𝕜) (f : TimedLp 𝕜 X pNorm p) :
    ((c • f : TimedLp 𝕜 X pNorm p) : ℝ → X) =ᵐ[volume] c • f :=
  Lp.coeFn_smul c f.toLp

private lemma timedELpNorm_toLp_add {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (h : HasTimedNormFamily pNorm) (f g : TimedLp 𝕜 X pNorm p) :
    eLpNorm (fun t ↦ pNorm t ((f.toLp + g.toLp : Lp X p volume) t)) p volume < ⊤ := by
  have hae : (fun t ↦ pNorm t ((f.toLp + g.toLp : Lp X p volume) t)) =ᵐ[volume]
      fun t ↦ pNorm t (f t + g t) :=
    (Lp.coeFn_add f.toLp g.toLp).mono fun t ht ↦ congrArg (pNorm t) ht
  have hsum : AEStronglyMeasurable (fun t ↦ pNorm t (f t + g t)) volume :=
    h.aestronglyMeasurable_eval
      ((Lp.aestronglyMeasurable f.toLp).add (Lp.aestronglyMeasurable g.toLp))
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm (fun t ↦ pNorm t (f t + g t)) p volume
      ≤ eLpNorm (fun t ↦ pNorm t (f t) + pNorm t (g t)) p volume := by
        refine eLpNorm_mono_real hsum fun t ↦ ?_
        rw [Real.norm_of_nonneg (apply_nonneg (pNorm t) _)]
        exact map_add_le_add (pNorm t) (f t) (g t)
    _ ≤ ENNReal.LpAddConst p *
          (eLpNorm (fun t ↦ pNorm t (f t)) p volume +
            eLpNorm (fun t ↦ pNorm t (g t)) p volume) := eLpNorm_add_le' p
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
        (ENNReal.add_lt_top.mpr ⟨f.timedELpNorm_lt_top, g.timedELpNorm_lt_top⟩)

noncomputable instance instAddTimedLp (pNorm : ℝ → Seminorm 𝕜 X)
    [h : Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) :
    Add (TimedLp 𝕜 X pNorm p) where
  add f g := ⟨f.toLp + g.toLp, by exact timedELpNorm_toLp_add h.out f g⟩

@[simp]
lemma TimedLp.toLp_add {pNorm : ℝ → Seminorm 𝕜 X} [Fact (HasTimedNormFamily pNorm)] {p : ℝ≥0∞}
    (f g : TimedLp 𝕜 X pNorm p) :
    (f + g).toLp = f.toLp + g.toLp := rfl

lemma TimedLp.coe_add {pNorm : ℝ → Seminorm 𝕜 X} [Fact (HasTimedNormFamily pNorm)] {p : ℝ≥0∞}
    (f g : TimedLp 𝕜 X pNorm p) :
    ((f + g : TimedLp 𝕜 X pNorm p) : ℝ → X) =ᵐ[volume] f + g :=
  Lp.coeFn_add f.toLp g.toLp

private lemma timedELpNorm_toLp_sub {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (h : HasTimedNormFamily pNorm) (f g : TimedLp 𝕜 X pNorm p) :
    eLpNorm (fun t ↦ pNorm t ((f.toLp - g.toLp : Lp X p volume) t)) p volume < ⊤ := by
  rw [sub_eq_add_neg]
  exact timedELpNorm_toLp_add h f (-g)

noncomputable instance instSubTimedLp (pNorm : ℝ → Seminorm 𝕜 X)
    [h : Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) :
    Sub (TimedLp 𝕜 X pNorm p) where
  sub f g := ⟨f.toLp - g.toLp, by exact timedELpNorm_toLp_sub h.out f g⟩

@[simp]
lemma TimedLp.toLp_sub {pNorm : ℝ → Seminorm 𝕜 X} [Fact (HasTimedNormFamily pNorm)] {p : ℝ≥0∞}
    (f g : TimedLp 𝕜 X pNorm p) :
    (f - g).toLp = f.toLp - g.toLp := rfl

lemma TimedLp.coe_sub {pNorm : ℝ → Seminorm 𝕜 X} [Fact (HasTimedNormFamily pNorm)] {p : ℝ≥0∞}
    (f g : TimedLp 𝕜 X pNorm p) :
    ((f - g : TimedLp 𝕜 X pNorm p) : ℝ → X) =ᵐ[volume] f - g :=
  Lp.coeFn_sub f.toLp g.toLp

noncomputable instance instAddCommGroupTimedLp (pNorm : ℝ → Seminorm 𝕜 X)
    [Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) :
    AddCommGroup (TimedLp 𝕜 X pNorm p) :=
  let instNSMul : SMul ℕ (TimedLp 𝕜 X pNorm p) :=
    ⟨fun n f ↦ ⟨n • f.toLp, by
      rw [← Nat.cast_smul_eq_nsmul 𝕜 n f.toLp]
      exact timedELpNorm_toLp_smul (n : 𝕜) f⟩⟩
  let instZSMul : SMul ℤ (TimedLp 𝕜 X pNorm p) :=
    ⟨fun z f ↦ ⟨z • f.toLp, by
      rw [← Int.cast_smul_eq_zsmul 𝕜 z f.toLp]
      exact timedELpNorm_toLp_smul (z : 𝕜) f⟩⟩
  Function.Injective.addCommGroup TimedLp.toLp TimedLp.toLp_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleTimedLp (pNorm : ℝ → Seminorm 𝕜 X)
    [Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) :
    Module 𝕜 (TimedLp 𝕜 X pNorm p) :=
  Function.Injective.module 𝕜 ⟨⟨TimedLp.toLp, rfl⟩, fun _ _ ↦ rfl⟩
    TimedLp.toLp_injective (fun _ _ ↦ rfl)

lemma TimedLp.norm_smul {pNorm : ℝ → Seminorm 𝕜 X}
    {p : ℝ≥0∞} (c : 𝕜) (f : TimedLp 𝕜 X pNorm p) :
    ‖c • f‖ = ‖c‖ * ‖f‖ := by
  have hae : (fun t ↦ pNorm t ((c • f : TimedLp 𝕜 X pNorm p) t)) =ᵐ[volume]
      fun t ↦ pNorm t ((c • (f : ℝ → X)) t) :=
    (TimedLp.coe_smul c f).mono fun t ht ↦ congrArg (pNorm t) ht
  rw [TimedLp.norm_def, eLpNorm_congr_ae hae, ← timedELpNorm_def, timedELpNorm_smul,
    ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
  rfl

lemma timedLp_norm_triangle {pNorm : ℝ → Seminorm 𝕜 X}
    [hNorm : Fact (HasTimedNormFamily pNorm)] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f g : TimedLp 𝕜 X pNorm p) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  have hae : (fun t ↦ pNorm t ((f + g : TimedLp 𝕜 X pNorm p) t)) =ᵐ[volume]
      fun t ↦ pNorm t ((f : ℝ → X) t + (g : ℝ → X) t) :=
    (TimedLp.coe_add f g).mono fun t ht ↦ congrArg (pNorm t) ht
  have hle : eLpNorm (fun t ↦ pNorm t ((f + g : TimedLp 𝕜 X pNorm p) t)) p volume ≤
      timedELpNorm pNorm f p + timedELpNorm pNorm g p :=
    (eLpNorm_congr_ae hae).trans_le
      (timedELpNorm_add_le hNorm.out (Lp.aestronglyMeasurable f.toLp)
        (Lp.aestronglyMeasurable g.toLp) hp)
  calc ‖f + g‖
      = (eLpNorm (fun t ↦ pNorm t ((f + g : TimedLp 𝕜 X pNorm p) t)) p volume).toReal := rfl
    _ ≤ (timedELpNorm pNorm f p + timedELpNorm pNorm g p).toReal :=
      ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨f.timedELpNorm_lt_top.ne, g.timedELpNorm_lt_top.ne⟩) hle
    _ = ‖f‖ + ‖g‖ := ENNReal.toReal_add f.timedELpNorm_lt_top.ne g.timedELpNorm_lt_top.ne

lemma timedLp_norm_eq_zero_iff {pNorm : ℝ → Seminorm 𝕜 X}
    (hNorm : HasTimedNormFamily pNorm) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : TimedLp 𝕜 X pNorm p) :
    ‖f‖ = 0 ↔ f = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [TimedLp.norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left f.timedELpNorm_lt_top.ne,
    ← timedELpNorm_def (𝕜 := 𝕜), timedELpNorm_eq_zero_iff hNorm hp0, ← Lp.eq_zero_iff_ae_eq_zero,
    ← TimedLp.toLp_zero (𝕜 := 𝕜), TimedLp.toLp_injective.eq_iff]

noncomputable instance instNormedAddCommGroupTimedLp (pNorm : ℝ → Seminorm 𝕜 X)
    [hNorm : Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    NormedAddCommGroup (TimedLp 𝕜 X pNorm p) :=
  fast_instance% (NormedAddCommGroup.ofCore
    { norm_nonneg := fun _ ↦ ENNReal.toReal_nonneg
      norm_triangle := timedLp_norm_triangle hp.out
      norm_smul := TimedLp.norm_smul
      norm_eq_zero_iff := timedLp_norm_eq_zero_iff hNorm.out hp.out })

noncomputable instance instNormedSpaceTimedLp (pNorm : ℝ → Seminorm 𝕜 X)
    [Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace 𝕜 (TimedLp 𝕜 X pNorm p) where
  norm_smul_le c f := (TimedLp.norm_smul c f).le

lemma TimedLp.norm_toLp_le {pNorm : ℝ → Seminorm 𝕜 X} (h : HasTimedNormFamily pNorm)
    {p : ℝ≥0∞} (f : TimedLp 𝕜 X pNorm p) :
    ‖f.toLp‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, TimedLp.norm_def]
  exact ENNReal.toReal_mono f.timedELpNorm_lt_top.ne
    (eLpNorm_le_timedELpNorm h (Lp.aestronglyMeasurable f.toLp) p)

lemma TimedLp.dist_toLp_le {pNorm : ℝ → Seminorm 𝕜 X} [hNorm : Fact (HasTimedNormFamily pNorm)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f g : TimedLp 𝕜 X pNorm p) :
    dist f.toLp g.toLp ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (f - g).norm_toLp_le hNorm.out

noncomputable instance instCompleteSpaceTimedLp [CompleteSpace X] (pNorm : ℝ → Seminorm 𝕜 X)
    [hNorm : Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    CompleteSpace (TimedLp 𝕜 X pNorm p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hfLp : CauchySeq (fun n ↦ (f n).toLp) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
      exact ⟨N, fun m hm n hn ↦ (TimedLp.dist_toLp_le (f m) (f n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hfLp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hf 1 zero_lt_one
  let M : ℝ := (Finset.range (N₀ + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ (fun n ↦ ‖f n‖) + 1
  have hM_bound : ∀ n, eLpNorm (fun t ↦ pNorm t ((f n).toLp t)) p volume ≤ ENNReal.ofReal M := by
    intro n
    have hM_nonneg : 0 ≤ M := add_nonneg
      (Finset.le_sup'_of_le (fun k ↦ ‖f k‖) (Finset.mem_range.mpr (Nat.zero_lt_succ N₀))
        (norm_nonneg (f 0))) zero_le_one
    refine (ENNReal.le_ofReal_iff_toReal_le (f n).timedELpNorm_lt_top.ne hM_nonneg).mpr ?_
    rcases le_total n N₀ with hn | hn
    · exact (Finset.le_sup'_of_le (fun k ↦ ‖f k‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) le_rfl).trans
        (le_add_of_nonneg_right zero_le_one)
    · have hle : ‖f n‖ ≤ ‖f N₀‖ + dist (f n) (f N₀) := by
        simpa [dist_eq_norm, add_comm] using norm_add_le (f n - f N₀) (f N₀)
      exact hle.trans (add_le_add
        (Finset.le_sup'_of_le (fun k ↦ ‖f k‖) (Finset.mem_range.mpr (Nat.lt_succ_self N₀)) le_rfl)
        (hN₀ n hn N₀ le_rfl).le)
  have hg_bound : eLpNorm (fun t ↦ pNorm t (g t)) p volume ≤ ENNReal.ofReal M :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun k ↦ hM_bound (φ k))
      (fun k ↦ hNorm.out.aestronglyMeasurable_eval (Lp.aestronglyMeasurable (f (φ k)).toLp))
      (hNorm.out.aestronglyMeasurable_eval (Lp.aestronglyMeasurable g))
      (hφ_ae.mono fun t (ht : Tendsto (fun i ↦ (f (φ i)).toLp t) atTop (𝓝 (g t))) ↦
        ((hNorm.out.continuous_eval t).tendsto (g t)).comp ht)
  let gT : TimedLp 𝕜 X pNorm p := ⟨g, hg_bound.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨gT, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff_bound : eLpNorm (fun t ↦ pNorm t ((f n).toLp t - g t)) p volume ≤
      ENNReal.ofReal (ε / 2) := by
    refine Lp.eLpNorm_le_of_ae_tendsto
      (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      (fun k ↦ hNorm.out.aestronglyMeasurable_eval
        ((Lp.aestronglyMeasurable (f n).toLp).sub (Lp.aestronglyMeasurable (f (φ k)).toLp)))
      (hNorm.out.aestronglyMeasurable_eval
        ((Lp.aestronglyMeasurable (f n).toLp).sub (Lp.aestronglyMeasurable g)))
      (hφ_ae.mono fun t (ht : Tendsto (fun i ↦ (f (φ i)).toLp t) atTop (𝓝 (g t))) ↦
        ((hNorm.out.continuous_eval t).tendsto _).comp (tendsto_const_nhds.sub ht))
    have hae : (fun t ↦ pNorm t ((f n).toLp t - (f (φ k)).toLp t)) =ᵐ[volume]
        fun t ↦ pNorm t ((f n - f (φ k)).toLp t) :=
      (Lp.coeFn_sub (f n).toLp (f (φ k)).toLp).symm.mono fun t ht ↦ congrArg (pNorm t) ht
    have hdist : ‖f n - f (φ k)‖ ≤ ε / 2 := by
      rw [← dist_eq_norm]
      exact (hN n hn (φ k) (hk.trans (hφ_mono.id_le k))).le
    have hsub_le : eLpNorm (fun t ↦ pNorm t ((f n - f (φ k)).toLp t)) p volume ≤
        ENNReal.ofReal (ε / 2) :=
      (ENNReal.le_ofReal_iff_toReal_le (f n - f (φ k)).timedELpNorm_lt_top.ne
        (half_pos hε).le).mpr hdist
    exact (eLpNorm_congr_ae hae).trans_le hsub_le
  have hae_g : (fun t ↦ pNorm t ((f n - gT).toLp t)) =ᵐ[volume]
      fun t ↦ pNorm t ((f n).toLp t - g t) :=
    (Lp.coeFn_sub (f n).toLp g).mono fun t ht ↦ congrArg (pNorm t) ht
  have hdist_le : dist (f n) gT ≤ ε / 2 := by
    rw [dist_eq_norm, TimedLp.norm_def, eLpNorm_congr_ae hae_g]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff_bound).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  exact hdist_le.trans_lt (half_lt_self hε)

/-- Construct an element of `TimedLp` from an almost everywhere strongly measurable function with
finite `timedELpNorm`. -/
@[expose] noncomputable def TimedLp.ofAEStronglyMeasurable {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (h : HasTimedNormFamily pNorm) (f : ℝ → X) (hf : AEStronglyMeasurable f volume)
    (hfin : timedELpNorm pNorm f p < ⊤) : TimedLp 𝕜 X pNorm p where
  toLp := MemLp.toLp f ((eLpNorm_le_timedELpNorm h hf p).trans_lt hfin)
  timedELpNorm_lt_top := by
    have hae : (MemLp.toLp f ((eLpNorm_le_timedELpNorm h hf p).trans_lt hfin) : ℝ → X)
        =ᵐ[volume] f := MemLp.coeFn_toLp ((eLpNorm_le_timedELpNorm h hf p).trans_lt hfin)
    rw [eLpNorm_congr_ae (hae.mono fun t ht ↦ congrArg (pNorm t) ht)]
    exact hfin

lemma TimedLp.coe_ofAEStronglyMeasurable {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (h : HasTimedNormFamily pNorm) (f : ℝ → X) (hf : AEStronglyMeasurable f volume)
    (hfin : timedELpNorm pNorm f p < ⊤) :
    (TimedLp.ofAEStronglyMeasurable h f hf hfin : ℝ → X) =ᵐ[volume] f :=
  MemLp.coeFn_toLp ((eLpNorm_le_timedELpNorm h hf p).trans_lt hfin)

@[simp]
lemma TimedLp.norm_ofAEStronglyMeasurable {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (h : HasTimedNormFamily pNorm) (f : ℝ → X) (hf : AEStronglyMeasurable f volume)
    (hfin : timedELpNorm pNorm f p < ⊤) :
    ‖TimedLp.ofAEStronglyMeasurable h f hf hfin‖ = timedLpNorm pNorm f p := by
  rw [TimedLp.norm_eq_timedLpNorm,
    timedLpNorm_congr_ae (TimedLp.coe_ofAEStronglyMeasurable h f hf hfin)]

end TimedLp

/-! ### 3. Young convolution and local Hölder estimates -/

section ConvolutionAndHolder

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

open scoped Convolution in
/-- Young convolution inequality in extended $L^p$ norm for functions bounded pointwise in the
time-dependent norm by a scalar convolution $|g| * \|y(\cdot)\|_{\cdot}$. -/
theorem timedELpNorm_le_convolution {pNorm : ℝ → Seminorm 𝕜 X} (h : HasTimedNormFamily pNorm)
    {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume)
    (y : TimedLp 𝕜 X pNorm q) {z : ℝ → X} (hz : AEStronglyMeasurable z volume)
    (hconv : ∀ t, pNorm t (z t) ≤ ∫ s, |g (t - s)| * pNorm s (y s)) :
    timedELpNorm pNorm z p ≤
      eLpNorm g (1 - q⁻¹ + p⁻¹)⁻¹ volume * timedELpNorm pNorm y q := by
  set r : ℝ≥0∞ := (1 - q⁻¹ + p⁻¹)⁻¹
  have hr_inv : r⁻¹ = 1 - q⁻¹ + p⁻¹ := inv_inv _
  have hr1 : 1 ≤ r := by
    rw [← ENNReal.inv_le_one, hr_inv]
    exact (add_le_add_right (ENNReal.inv_le_inv.2 hqp) _).trans_eq
      (tsub_add_cancel_of_le (ENNReal.inv_le_one.2 hq))
  have hrq_eq : r⁻¹ + q⁻¹ = 1 + p⁻¹ := by
    have hq1 : q⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hq
    rw [hr_inv]
    calc 1 - q⁻¹ + p⁻¹ + q⁻¹
        = (1 - q⁻¹ + q⁻¹) + p⁻¹ := by ac_rfl
      _ = 1 + p⁻¹ := by rw [tsub_add_cancel_of_le hq1]
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let gAbs : ℝ → ℝ := fun u ↦ |g u|
  let yNorm : ℝ → ℝ := fun s ↦ pNorm s (y s)
  have hL_norm : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
        simp [L]
  have hL : ‖L‖ₑ ≤ 1 := by
    rw [← eNorm_one (G := ℝ)]
    exact eNorm_le_iff_norm_le.mpr (by simpa using hL_norm)
  have hconv_eq : ∀ t, (gAbs ⋆[L, volume] yNorm) t = ∫ s, |g (t - s)| * pNorm s (y s) := by
    intro t
    have h1 := integral_add_right_eq_self (μ := volume)
      (fun s ↦ |g (-s)| * pNorm (t - -s) (y (t - -s))) (-t)
    have h2 := integral_neg_eq_self (fun u ↦ |g u| * pNorm (t - u) (y (t - u))) volume
    rw [convolution_def]
    dsimp only [L, gAbs, yNorm]
    simp only [ContinuousLinearMap.mul_apply']
    rw [← h1.trans h2]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    have hts : -(s + -t) = t - s := by ring
    simp [hts]
  have hpt : ∀ t, ‖pNorm t (z t)‖ ≤ ‖(gAbs ⋆[L, volume] yNorm) t‖ := fun t ↦ by
    rw [Real.norm_of_nonneg (apply_nonneg (pNorm t) (z t))]
    exact (hconv t).trans ((hconv_eq t).symm.trans_le (le_abs_self _))
  have hz_meas : AEStronglyMeasurable (fun t ↦ pNorm t (z t)) volume :=
    h.aestronglyMeasurable_eval hz
  have hy_meas : AEStronglyMeasurable yNorm volume :=
    h.aestronglyMeasurable_eval (Lp.aestronglyMeasurable y.toLp)
  have hyoung := eLpNorm_convolution_le_of_inv_add_inv_eq (μ := volume) L hr1 hq hrq_eq
    hg.norm hy_meas
  have hg_abs : eLpNorm gAbs r volume = eLpNorm g r volume := eLpNorm_norm g hg
  have hy_eq : eLpNorm yNorm q volume = timedELpNorm pNorm y q := rfl
  calc timedELpNorm pNorm z p
      ≤ eLpNorm (gAbs ⋆[L, volume] yNorm) p volume := eLpNorm_mono hz_meas hpt
    _ ≤ ‖L‖ₑ * eLpNorm gAbs r volume * eLpNorm yNorm q volume := hyoung
    _ ≤ eLpNorm g r volume * timedELpNorm pNorm y q := by
        rw [hg_abs, hy_eq, mul_assoc]
        exact mul_le_of_le_one_left (by positivity) hL

/-- Real-valued Young convolution inequality for `timedLpNorm`. -/
theorem timedLpNorm_le_convolution {pNorm : ℝ → Seminorm 𝕜 X} (h : HasTimedNormFamily pNorm)
    {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume)
    (hg_fin : eLpNorm g (1 - q⁻¹ + p⁻¹)⁻¹ volume < ⊤)
    (y : TimedLp 𝕜 X pNorm q) {z : ℝ → X} (hz : AEStronglyMeasurable z volume)
    (hconv : ∀ t, pNorm t (z t) ≤ ∫ s, |g (t - s)| * pNorm s (y s)) :
    timedLpNorm pNorm z p ≤
      (eLpNorm g (1 - q⁻¹ + p⁻¹)⁻¹ volume).toReal * ‖y‖ := by
  have hle := timedELpNorm_le_convolution h hq hqp hg y hz hconv
  rw [timedLpNorm_def, TimedLp.norm_eq_timedLpNorm, timedLpNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hg_fin.ne y.timedELpNorm_lt_top.ne) hle

/-- Local $L^q$-to-$L^p$ Hölder comparison on bounded intervals $(a, b]$ in the time-dependent
norm. -/
theorem timedELpNorm_restrict_Ioc_le (pNorm : ℝ → Seminorm 𝕜 X) (f : ℝ → X)
    {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) {a b : ℝ} (hab : a ≤ b) :
    eLpNorm (fun t ↦ pNorm t (f t)) q (volume.restrict (Ioc a b)) ≤
      ENNReal.ofReal ((b - a) ^ (1 / q.toReal - 1 / p.toReal)) *
        eLpNorm (fun t ↦ pNorm t (f t)) p (volume.restrict (Ioc a b)) := by
  have hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
    rw [sub_nonneg]
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    · have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne'
          (hqp.trans_lt (lt_top_iff_ne_top.mpr hp_top)).ne
      exact one_div_le_one_div_of_le hq_pos (ENNReal.toReal_mono hp_top hqp)
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := fun t ↦ pNorm t (f t)) (μ := volume.restrict (Ioc a b)) hqp (zero_lt_one.trans_le hq)
  rw [Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) hexp, mul_comm] at hle
  exact hle

/-- Interval integral bound $\int_a^b \|y(s)\|_s\,\mathrm{d}s \le (b - a)^{1 - 1/q} \|y\|_{L^q_t}$
for $y \in L^q(\mathbb{R}, X; \|\cdot\|_t)$. -/
theorem integral_Ioc_eval_le_timedLpNorm {pNorm : ℝ → Seminorm 𝕜 X}
    (h : HasTimedNormFamily pNorm) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (y : TimedLp 𝕜 X pNorm q) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, pNorm s (y s) ≤ (b - a) ^ (1 - 1 / q.toReal) * ‖y‖ := by
  let g : ℝ → ℝ := fun s ↦ pNorm s (y s)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc a b)) :=
    (h.aestronglyMeasurable_eval (Lp.aestronglyMeasurable y.toLp)).restrict
  have hle_el : eLpNorm g 1 (volume.restrict (Ioc a b)) ≤
      ENNReal.ofReal ((b - a) ^ (1 - 1 / q.toReal)) * timedELpNorm pNorm y q := by
    have h1 := timedELpNorm_restrict_Ioc_le pNorm y le_rfl hq hab
    simp only [ENNReal.toReal_one, div_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure g Measure.restrict_le_self)
      (by positivity))
  have hint_eq : ∫ s in a..b, pNorm s (y s) = (eLpNorm g 1 (volume.restrict (Ioc a b))).toReal := by
    rw [intervalIntegral.integral_of_le hab,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s ↦ apply_nonneg (pNorm s) (y s))
        hg_meas,
      eLpNorm_one_eq_lintegral_eNorm hg_meas]
    congr 1
    exact lintegral_congr fun s ↦ (Real.eNorm_of_nonneg (apply_nonneg (pNorm s) (y s))).symm
  rw [hint_eq, TimedLp.norm_eq_timedLpNorm, timedLpNorm_def,
    ← ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hab) _), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top y.timedELpNorm_lt_top.ne) hle_el

end ConvolutionAndHolder

end PaperLib.MeasureTheory
