module

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import PaperLib.MeasureTheory.Function.MusielakOrlicz.Luxemburg
public import Mathlib.MeasureTheory.Function.AEEqFun

/-!
# Musielak–Orlicz Quotient Normed Spaces and Generalized Young Duality Inequality

This module constructs the canonical quotient Musielak–Orlicz normed vector space
`PaperLib.MeasureTheory.MusielakOrliczSpace E μ φ` of `μ`-almost-everywhere equivalence classes
in `α →ₘ[μ] E` having finite Luxemburg gauge `PaperLib.MeasureTheory.musielakNorm μ φ f < ∞`
for a generalized convex `Φ`-function `φ : α → ℝ≥0 → ℝ≥0∞`. It also defines the pointwise
Legendre–Fenchel conjugate profile `PaperLib.MeasureTheory.genYoungComplement φ` and proves Young's
inequality and the Musielak–Orlicz Hölder inequality relating `musielakNorm μ φ` and
`musielakNorm μ (genYoungComplement φ)`.

## Main definitions

* `PaperLib.MeasureTheory.MusielakOrliczSpace`: the additive subgroup (and submodule) of
  `α →ₘ[μ] E` consisting of `μ`-almost-everywhere equivalence classes with finite Luxemburg norm.
* `PaperLib.MeasureTheory.MemMusielakOrlicz.toMusielakOrliczSpace`: canonical projection from
  representative functions in `MemMusielakOrlicz μ φ` to `MusielakOrliczSpace E μ φ`.
* `PaperLib.MeasureTheory.MusielakOrliczSpace.submoduleAEEqFun`: `𝕜`-submodule embedding into
  `α →ₘ[μ] E`.
* `PaperLib.MeasureTheory.genYoungComplement`: the pointwise Legendre–Fenchel conjugate profile
  `φ*`.

## Main results

* `PaperLib.MeasureTheory.MusielakOrliczSpace.instNormedAddCommGroup`,
  `PaperLib.MeasureTheory.MusielakOrliczSpace.instNormedSpace`: the Luxemburg normed space
  structure.
* `PaperLib.MeasureTheory.MusielakOrliczSpace.norm_le_iff_musielakModular_div_le_one`,
  `PaperLib.MeasureTheory.MusielakOrliczSpace.norm_le_one_iff_musielakModular_le_one`,
  `PaperLib.MeasureTheory.MusielakOrliczSpace.mem_closedBall_zero_one_iff`: unit-ball and
  scaled-ball characterizations via `musielakModular`.
* `PaperLib.MeasureTheory.mul_le_add_genYoungComplement`,
  `PaperLib.MeasureTheory.lintegral_enorm_mul_le_two_mul_musielakNorm`: pointwise Young
  inequality and Musielak–Orlicz Hölder inequality.

## References

* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
  Mathematics 2236, Springer, 2019, `doi:10.1007/978-3-030-15100-3`.
* J. Musielak, *Orlicz Spaces and Modular Spaces*, Lecture Notes in Mathematics 1034, Springer,
  1983, `doi:10.1007/bfb0072210`.
* L. Diening, P. Harjulehto, P. Hästö, and M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011, `doi:10.1007/978-3-642-18363-8`.
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section QuotientMusielakOrliczSpace

private lemma ae_map_zero_of_fact {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ≥0 → ℝ≥0∞} [hφ : Fact (IsGenConvexPhiFunction μ φ)] :
    ∀ᵐ x ∂μ, φ x 0 = 0 :=
  hφ.out.1.isGenPhiPrefunction.1.mono fun _ hx ↦ hx.map_zero

private lemma musielakNorm_congr_ae_eq {α E : Type*} [MeasurableSpace α] [ENorm E]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} {f g : α → E} (h : f =ᵐ[μ] g) :
    musielakNorm μ φ f = musielakNorm μ φ g :=
  musielakNorm_congr_ae (h.mono fun _ hx ↦ by rw [hx])

private lemma musielakNorm_neg_fun {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → E) :
    musielakNorm μ φ (-f) = musielakNorm μ φ f :=
  musielakNorm_congr_ae (Eventually.of_forall fun _ ↦ by simp)

/-- The Musielak–Orlicz space `MusielakOrliczSpace E μ φ` of `μ`-almost-everywhere equivalence
classes in `α →ₘ[μ] E` with finite Luxemburg norm `musielakNorm μ φ f < ∞`. -/
@[expose] def MusielakOrliczSpace {α : Type*} (E : Type*) [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞)
    [hφ : Fact (IsGenConvexPhiFunction μ φ)] :
    AddSubgroup (α →ₘ[μ] E) where
  carrier := {f | musielakNorm μ φ f < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, musielakNorm_congr_ae_eq AEEqFun.coeFn_zero,
      musielakNorm_zero' μ φ (ae_map_zero_of_fact (μ := μ) (φ := φ))]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, musielakNorm_congr_ae_eq (AEEqFun.coeFn_add f g)]
    exact (hφ.out.musielakNorm_add_le f.aestronglyMeasurable.eNorm
      g.aestronglyMeasurable.eNorm).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, musielakNorm_congr_ae_eq (AEEqFun.coeFn_neg f),
      musielakNorm_neg_fun]

variable {α 𝕜 E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} [hφ : Fact (IsGenConvexPhiFunction μ φ)]

/-- Project a representative function `f : α → E` satisfying `MemMusielakOrlicz μ φ f`
into `MusielakOrliczSpace E μ φ`. -/
@[expose] def MemMusielakOrlicz.toMusielakOrliczSpace {f : α → E}
    (hf : MemMusielakOrlicz μ φ f) :
    MusielakOrliczSpace E μ φ :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, by
    change musielakNorm μ φ (AEEqFun.mk f hf.aestronglyMeasurable) < ∞
    rw [musielakNorm_congr_ae_eq (AEEqFun.coeFn_mk f hf.aestronglyMeasurable)]
    exact hf.musielakNorm_lt_top⟩

namespace MusielakOrliczSpace

/-- Coercion of an element of `MusielakOrliczSpace E μ φ` to its canonical `AEEqFun`
representative `α → E`. -/
instance instCoeFun : CoeFun (MusielakOrliczSpace E μ φ) (fun _ ↦ α → E) :=
  ⟨fun f ↦ ((f : α →ₘ[μ] E) : α → E)⟩

/-- Almost-everywhere equal representatives determine the same element of
`MusielakOrliczSpace E μ φ`. -/
@[ext] theorem ext {f g : MusielakOrliczSpace E μ φ} (h : (f : α → E) =ᵐ[μ] g) : f = g := by
  ext; exact h

@[simp, grind =] theorem mem_iff {f : α →ₘ[μ] E} :
    f ∈ MusielakOrliczSpace E μ φ ↔ musielakNorm μ φ f < ∞ := Iff.rfl

/-- Every element of `MusielakOrliczSpace E μ φ` has finite extended Luxemburg norm. -/
theorem musielakNorm_lt_top (f : MusielakOrliczSpace E μ φ) :
    musielakNorm μ φ f < ∞ := f.prop

/-- The extended Luxemburg norm of an element of `MusielakOrliczSpace E μ φ` is not `∞`. -/
theorem musielakNorm_ne_top (f : MusielakOrliczSpace E μ φ) :
    musielakNorm μ φ f ≠ ∞ := f.prop.ne

/-- Representatives of `MusielakOrliczSpace E μ φ` are strongly measurable. -/
@[fun_prop] protected theorem stronglyMeasurable (f : MusielakOrliczSpace E μ φ) :
    StronglyMeasurable f := f.val.stronglyMeasurable

/-- Representatives of `MusielakOrliczSpace E μ φ` are `μ`-almost-everywhere strongly
measurable. -/
@[fun_prop] protected theorem aestronglyMeasurable (f : MusielakOrliczSpace E μ φ) :
    AEStronglyMeasurable f μ := f.val.aestronglyMeasurable

/-- The extended norm profile `x ↦ ‖f x‖ₑ` of `f : MusielakOrliczSpace E μ φ` is
`μ`-almost-everywhere measurable. -/
protected theorem aemeasurable_enorm (f : MusielakOrliczSpace E μ φ) :
    AEMeasurable (fun x ↦ ‖f x‖ₑ) μ :=
  (MusielakOrliczSpace.aestronglyMeasurable f).eNorm

/-- Every element of `MusielakOrliczSpace E μ φ` satisfies `MemMusielakOrlicz μ φ`. -/
protected theorem memMusielakOrlicz (f : MusielakOrliczSpace E μ φ) :
    MemMusielakOrlicz μ φ f :=
  memMusielakOrlicz_iff.2 ⟨MusielakOrliczSpace.aestronglyMeasurable f, musielakNorm_lt_top f⟩

/-- The representative of `0` in `MusielakOrliczSpace E μ φ` vanishes `μ`-almost everywhere. -/
theorem coeFn_zero : ⇑(0 : MusielakOrliczSpace E μ φ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero

/-- The representative of `-f` in `MusielakOrliczSpace E μ φ` equals `-⇑f` `μ`-almost
everywhere. -/
theorem coeFn_neg (f : MusielakOrliczSpace E μ φ) : ⇑(-f) =ᵐ[μ] -f := AEEqFun.coeFn_neg _

/-- The representative of `f + g` in `MusielakOrliczSpace E μ φ` equals `⇑f + ⇑g` `μ`-almost
everywhere. -/
theorem coeFn_add (f g : MusielakOrliczSpace E μ φ) : ⇑(f + g) =ᵐ[μ] f + g :=
  AEEqFun.coeFn_add _ _

/-- The representative of `f - g` in `MusielakOrliczSpace E μ φ` equals `⇑f - ⇑g` `μ`-almost
everywhere. -/
theorem coeFn_sub (f g : MusielakOrliczSpace E μ φ) : ⇑(f - g) =ᵐ[μ] f - g :=
  AEEqFun.coeFn_sub _ _

/-- The representative of a finite sum in `MusielakOrliczSpace E μ φ` equals the pointwise sum
`μ`-almost everywhere. -/
theorem coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → MusielakOrliczSpace E μ φ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  simpa using AEEqFun.coeFn_finsetSum s (fun i ↦ (f i : α →ₘ[μ] E))

/-- The representative of `hf.toMusielakOrliczSpace` agrees `μ`-almost everywhere with `f`. -/
theorem coeFn_toMusielakOrliczSpace {f : α → E} (hf : MemMusielakOrlicz μ φ f) :
    ⇑hf.toMusielakOrliczSpace =ᵐ[μ] f :=
  AEEqFun.coeFn_mk f hf.aestronglyMeasurable

/-- Almost-everywhere equal functions yield the same element of `MusielakOrliczSpace E μ φ`. -/
theorem toMusielakOrliczSpace_congr {f g : α → E}
    (hf : MemMusielakOrlicz μ φ f) (hg : MemMusielakOrlicz μ φ g) (hfg : f =ᵐ[μ] g) :
    hf.toMusielakOrliczSpace = hg.toMusielakOrliczSpace :=
  ext <| (coeFn_toMusielakOrliczSpace hf).trans
    (hfg.trans (coeFn_toMusielakOrliczSpace hg).symm)

@[simp] theorem toMusielakOrliczSpace_eq_iff {f g : α → E}
    (hf : MemMusielakOrlicz μ φ f) (hg : MemMusielakOrlicz μ φ g) :
    hf.toMusielakOrliczSpace = hg.toMusielakOrliczSpace ↔ f =ᵐ[μ] g :=
  ⟨fun h ↦ (coeFn_toMusielakOrliczSpace hf).symm.trans
      ((MusielakOrliczSpace.ext_iff.1 h).trans (coeFn_toMusielakOrliczSpace hg)),
    toMusielakOrliczSpace_congr hf hg⟩

@[simp] theorem toMusielakOrliczSpace_coeFn (f : MusielakOrliczSpace E μ φ) :
    (MusielakOrliczSpace.memMusielakOrlicz f).toMusielakOrliczSpace = f :=
  ext (coeFn_toMusielakOrliczSpace _)

/-- Real-valued Luxemburg norm on `MusielakOrliczSpace E μ φ`. -/
instance instNorm : Norm (MusielakOrliczSpace E μ φ) where
  norm f := (musielakNorm μ φ f).toReal

/-- Nonnegative Luxemburg norm on `MusielakOrliczSpace E μ φ`. -/
instance instNNNorm : NNNorm (MusielakOrliczSpace E μ φ) where
  nnNorm f := (musielakNorm μ φ f).toNNReal

/-- Metric distance induced by the Luxemburg norm on `MusielakOrliczSpace E μ φ`. -/
instance instDist : Dist (MusielakOrliczSpace E μ φ) where
  dist f g := ‖-f + g‖

/-- Extended metric distance induced by `musielakNorm` on `MusielakOrliczSpace E μ φ`. -/
instance instEDist : EDist (MusielakOrliczSpace E μ φ) where
  edist f g := musielakNorm μ φ (-⇑f + ⇑g)

/-- Definitional unfolding of the Luxemburg norm on `MusielakOrliczSpace E μ φ`. -/
theorem norm_def (f : MusielakOrliczSpace E μ φ) :
    ‖f‖ = (musielakNorm μ φ f).toReal := rfl

@[simp] theorem norm_toMusielakOrliczSpace {f : α → E} (hf : MemMusielakOrlicz μ φ f) :
    ‖hf.toMusielakOrliczSpace‖ = (musielakNorm μ φ f).toReal := by
  rw [norm_def, musielakNorm_congr_ae_eq (coeFn_toMusielakOrliczSpace hf)]

/-- An element of `MusielakOrliczSpace E μ φ` is zero if and only if its representative vanishes
`μ`-almost everywhere. -/
theorem eq_zero_iff_ae_eq_zero {f : MusielakOrliczSpace E μ φ} :
    f = 0 ↔ (f : α → E) =ᵐ[μ] 0 := by
  rw [MusielakOrliczSpace.ext_iff]
  exact EventuallyEq.congr_right coeFn_zero

/-- Compatibility of `edist` and `dist` on `MusielakOrliczSpace E μ φ`. -/
protected theorem edist_dist (f g : MusielakOrliczSpace E μ φ) :
    edist f g = .ofReal (dist f g) := by
  change musielakNorm μ φ (-⇑f + ⇑g) = .ofReal (musielakNorm μ φ ⇑(-f + g)).toReal
  rw [ENNReal.ofReal_toReal (musielakNorm_ne_top (-f + g))]
  exact musielakNorm_congr_ae_eq ((coeFn_add (-f) g).trans ((coeFn_neg f).add .rfl)).symm

/-- `MusielakOrliczSpace E μ φ` is a normed additive commutative group under the Luxemburg norm. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MusielakOrliczSpace E μ φ) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : MusielakOrliczSpace E μ φ → ℝ)
        map_zero' := by
          rw [norm_def, musielakNorm_congr_ae_eq coeFn_zero,
            musielakNorm_zero' μ φ (ae_map_zero_of_fact (μ := μ) (φ := φ)),
            ENNReal.toReal_zero]
        neg' := fun f ↦ by
          rw [norm_def, norm_def, musielakNorm_congr_ae_eq (coeFn_neg f),
            musielakNorm_neg_fun]
        add_le' := fun f g ↦ by
          rw [norm_def, norm_def, norm_def, musielakNorm_congr_ae_eq (coeFn_add f g),
            ← ENNReal.toReal_add (musielakNorm_ne_top f) (musielakNorm_ne_top g)]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.2 ⟨musielakNorm_ne_top f, musielakNorm_ne_top g⟩)
            (hφ.out.musielakNorm_add_le (MusielakOrliczSpace.aemeasurable_enorm f)
              (MusielakOrliczSpace.aemeasurable_enorm g))
        eq_zero_of_map_eq_zero' := fun f hf ↦ by
          have he0 : musielakNorm μ φ f = 0 :=
            (ENNReal.toReal_eq_zero_iff _).1 hf |>.resolve_right (musielakNorm_ne_top f)
          have hae0 := (musielakNorm_eq_zero_iff hφ.out.1
            (MusielakOrliczSpace.aemeasurable_enorm f)).1 he0
          exact eq_zero_iff_ae_eq_zero.2 (hae0.mono fun x hx ↦ eNorm_eq_zero.1 hx) } with
    edist := edist, edist_dist := MusielakOrliczSpace.edist_dist }

/-- The extended norm `‖f‖ₑ` on `MusielakOrliczSpace E μ φ` equals `musielakNorm μ φ f`. -/
theorem enorm_def (f : MusielakOrliczSpace E μ φ) :
    ‖f‖ₑ = musielakNorm μ φ f := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_toReal (musielakNorm_ne_top f)]

/-- Pointwise almost-everywhere norm domination implies Luxemburg norm domination in
`MusielakOrliczSpace`. -/
theorem norm_le_norm_of_ae_le {f : MusielakOrliczSpace E μ φ} {g : MusielakOrliczSpace F μ φ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : ‖f‖ ≤ ‖g‖ := by
  have hmono : ∀ᵐ x ∂μ, Monotone (φ x) :=
    hφ.out.1.isGenPhiPrefunction.1.mono fun _ hx ↦ hx.monotone
  rw [norm_def, norm_def]
  refine ENNReal.toReal_mono (musielakNorm_ne_top g) (musielakNorm_mono_ae hmono ?_)
  refine h.mono fun x hx ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

/-- `MusielakOrliczSpace E μ φ` as a `𝕜`-submodule of `α →ₘ[μ] E`. -/
@[expose] def submoduleAEEqFun (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E] :
    Submodule 𝕜 (α →ₘ[μ] E) :=
  { MusielakOrliczSpace E μ φ with
    smul_mem' := fun k f hf ↦ by
      change musielakNorm μ φ ⇑(k • f) < ∞
      rw [musielakNorm_congr_ae_eq (AEEqFun.coeFn_smul k f),
        musielakNorm_smul μ φ (ae_map_zero_of_fact (μ := μ) (φ := φ)) k ⇑f]
      exact ENNReal.mul_lt_top eNorm_lt_top hf }

/-- `𝕜`-module structure on `MusielakOrliczSpace E μ φ` inherited from `α →ₘ[μ] E`. -/
instance instModule [NormedField 𝕜] [NormedSpace 𝕜 E] :
    Module 𝕜 (MusielakOrliczSpace E μ φ) :=
  fast_instance% (submoduleAEEqFun (E := E) (μ := μ) (φ := φ) 𝕜).module

/-- The representative of `k • f` in `MusielakOrliczSpace E μ φ` equals `k • ⇑f` `μ`-almost
everywhere. -/
theorem coeFn_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (k : 𝕜) (f : MusielakOrliczSpace E μ φ) :
    ⇑(k • f) =ᵐ[μ] k • ⇑f := AEEqFun.coeFn_smul k (f : α →ₘ[μ] E)

/-- `MusielakOrliczSpace E μ φ` is a normed `𝕜`-vector space for any normed field `𝕜`. -/
instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (MusielakOrliczSpace E μ φ) where
  norm_smul_le k f := by
    rw [norm_def, norm_def, musielakNorm_congr_ae_eq (coeFn_smul k f),
      musielakNorm_smul μ φ (ae_map_zero_of_fact (μ := μ) (φ := φ)) k ⇑f,
      ENNReal.toReal_mul, toReal_eNorm]

/-- Unit-ball equivalence on `MusielakOrliczSpace E μ φ`: `‖f‖ ≤ 1` if and only if
`musielakModular μ φ f ≤ 1`. -/
theorem norm_le_one_iff_musielakModular_le_one (f : MusielakOrliczSpace E μ φ) :
    ‖f‖ ≤ 1 ↔ musielakModular μ φ f ≤ 1 := by
  rw [norm_def, ← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (musielakNorm_ne_top f)]
  exact hφ.out.musielakNorm_le_one_iff_musielakModular_le_one
    (MusielakOrliczSpace.aemeasurable_enorm f)

/-- Membership in the closed unit ball `Metric.closedBall 0 1` of `MusielakOrliczSpace E μ φ`
is equivalent to `musielakModular μ φ f ≤ 1`. -/
theorem mem_closedBall_zero_one_iff (f : MusielakOrliczSpace E μ φ) :
    f ∈ Metric.closedBall (0 : MusielakOrliczSpace E μ φ) 1 ↔ musielakModular μ φ f ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_le_one_iff_musielakModular_le_one]

/-- Scaled-ball equivalence on `MusielakOrliczSpace E μ φ`: for `r > 0`, `‖f‖ ≤ r` if and only if
`musielakModular μ φ (fun x ↦ ‖f x‖ₑ / ENNReal.ofReal r) ≤ 1`. -/
theorem norm_le_iff_musielakModular_div_le_one {r : ℝ} (hr : 0 < r)
    (f : MusielakOrliczSpace E μ φ) :
    ‖f‖ ≤ r ↔ musielakModular μ φ (fun x ↦ ‖f x‖ₑ / ENNReal.ofReal r) ≤ 1 := by
  let rnn : ℝ≥0 := ⟨r, hr.le⟩
  have hrnn_pos : 0 < rnn := hr
  have hr_eq : ENNReal.ofReal r = (rnn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hr.le
  rw [norm_def, ← ENNReal.ofReal_le_ofReal_iff hr.le, hr_eq,
    ENNReal.ofReal_toReal (musielakNorm_ne_top f)]
  have hscale : musielakNorm μ φ (fun x ↦ (rnn⁻¹ : ℝ≥0) * ‖f x‖ₑ) =
      ((rnn⁻¹ : ℝ≥0) : ℝ≥0∞) * musielakNorm μ φ f :=
    musielakNorm_nnreal_mul_enorm_of_pos μ φ f (inv_pos.2 hrnn_pos)
  have hdiv_eq : (fun x ↦ ‖f x‖ₑ / (rnn : ℝ≥0∞)) =
      fun x ↦ ((rnn⁻¹ : ℝ≥0) : ℝ≥0∞) * ‖f x‖ₑ := by
    ext x
    rw [div_eq_mul_inv, mul_comm, ENNReal.coe_inv hrnn_pos.ne']
  have hmeas_div : AEMeasurable (fun x ↦ ‖‖f x‖ₑ / (rnn : ℝ≥0∞)‖ₑ) μ := by
    simpa only [eNorm_eq_self] using (MusielakOrliczSpace.aemeasurable_enorm f).div_const _
  rw [← hφ.out.musielakNorm_le_one_iff_musielakModular_le_one hmeas_div,
    hdiv_eq, hscale, ENNReal.coe_inv hrnn_pos.ne', mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.coe_ne_zero.2 hrnn_pos.ne'))
      (Or.inl ENNReal.coe_ne_top), one_mul]

end MusielakOrliczSpace

end QuotientMusielakOrliczSpace

section YoungComplementAndHolder

/-- The pointwise Legendre–Fenchel conjugate profile (complementary generalized `Φ`-function)
`φ*(x, u) = sup_{t ≥ 0} (t * u - φ(x, t))` of `φ : α → ℝ≥0 → ℝ≥0∞`. -/
@[expose] def genYoungComplement {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (u : ℝ≥0) : ℝ≥0∞ :=
  youngComplement (φ x) u

/-- Definitional unfolding of `PaperLib.MeasureTheory.genYoungComplement`. -/
theorem genYoungComplement_def {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (u : ℝ≥0) :
    genYoungComplement φ x u = ⨆ t : ℝ≥0, ((t : ℝ≥0∞) * (u : ℝ≥0∞) - φ x t) :=
  youngComplement_apply (φ x) u

@[simp, grind =] theorem genYoungComplement_apply {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞)
    (x : α) (u : ℝ≥0) :
    genYoungComplement φ x u = youngComplement (φ x) u := rfl

@[grind =] theorem genYoungComplement_zero {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) :
    genYoungComplement φ x 0 = 0 :=
  youngComplement_zero_apply (φ x)

/-- **Pointwise Young inequality** for a generalized profile `φ` and its conjugate
`genYoungComplement φ`: `(t : ℝ≥0∞) * (u : ℝ≥0∞) ≤ φ x t + genYoungComplement φ x u`. -/
theorem mul_le_add_genYoungComplement {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞)
    (x : α) (t u : ℝ≥0) :
    (t : ℝ≥0∞) * (u : ℝ≥0∞) ≤ φ x t + genYoungComplement φ x u :=
  mul_le_add_youngComplement (φ x) t u

/-- Extended pointwise Young inequality on finite extended nonnegative reals. -/
theorem mul_le_add_extendGenPhi_genYoungComplement {α : Type*} (φ : α → ℝ≥0 → ℝ≥0∞) (x : α)
    {t u : ℝ≥0∞} (ht : t ≠ ∞) (hu : u ≠ ∞) :
    t * u ≤ extendGenPhi φ x t + extendGenPhi (genYoungComplement φ) x u := by
  lift t to ℝ≥0 using ht with t₀
  lift u to ℝ≥0 using hu with u₀
  simpa only [extendGenPhi_coe] using mul_le_add_genYoungComplement φ x t₀ u₀

variable {α E₁ E₂ : Type*} [MeasurableSpace α]

/-- **Modular Young inequality**: if `‖f x‖ₑ < ∞` and `‖g x‖ₑ < ∞` `μ`-almost everywhere, then
`∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ musielakModular μ φ f + musielakModular μ (genYoungComplement φ) g`. -/
theorem lintegral_enorm_mul_le_add_musielakModular [ENorm E₁] [ENorm E₂]
    (μ : Measure α) (φ : α → ℝ≥0 → ℝ≥0∞) {f : α → E₁} {g : α → E₂}
    (hf_fin : ∀ᵐ x ∂μ, ‖f x‖ₑ < ∞) (hg_fin : ∀ᵐ x ∂μ, ‖g x‖ₑ < ∞)
    (hf_meas : AEMeasurable (fun x ↦ extendGenPhi φ x ‖f x‖ₑ) μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      musielakModular μ φ f + musielakModular μ (genYoungComplement φ) g := by
  calc ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ
      ≤ ∫⁻ x, (extendGenPhi φ x ‖f x‖ₑ +
          extendGenPhi (genYoungComplement φ) x ‖g x‖ₑ) ∂μ :=
        lintegral_mono_ae ((hf_fin.and hg_fin).mono fun x ⟨hfx, hgx⟩ ↦
          mul_le_add_extendGenPhi_genYoungComplement φ x hfx.ne hgx.ne)
    _ = musielakModular μ φ f + musielakModular μ (genYoungComplement φ) g := by
        rw [lintegral_add_left' hf_meas, musielakModular_def, musielakModular_def]

/-- **Musielak–Orlicz Hölder inequality**: for a generalized `Φ`-prefunction `φ` whose conjugate
`genYoungComplement φ` is also a generalized `Φ`-prefunction on `(α, μ)`,
`∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ 2 * musielakNorm μ φ f * musielakNorm μ (genYoungComplement φ) g`. -/
theorem lintegral_enorm_mul_le_two_mul_musielakNorm [ENorm E₁] [ENorm E₂]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsGenPhiPrefunction μ φ)
    (hφc : IsGenPhiPrefunction μ (genYoungComplement φ))
    {f : α → E₁} {g : α → E₂}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (hg : AEMeasurable (fun x ↦ ‖g x‖ₑ) μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      2 * musielakNorm μ φ f * musielakNorm μ (genYoungComplement φ) g := by
  rcases eq_zero_or_pos (musielakNorm μ φ f) with hf0 | hf_pos
  · have hae0 := (hφ.musielakNorm_eq_zero_iff hf).1 hf0
    have hmul0 : (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) =ᵐ[μ] fun _ ↦ 0 :=
      hae0.mono fun x hx ↦ by simp [hx]
    rw [lintegral_congr_ae hmul0, lintegral_const, zero_mul]
    exact zero_le
  rcases eq_zero_or_pos (musielakNorm μ (genYoungComplement φ) g) with hg0 | hg_pos
  · have hae0 := (hφc.musielakNorm_eq_zero_iff hg).1 hg0
    have hmul0 : (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) =ᵐ[μ] fun _ ↦ 0 :=
      hae0.mono fun x hx ↦ by simp [hx]
    rw [lintegral_congr_ae hmul0, lintegral_const, zero_mul]
    exact zero_le
  rcases eq_top_or_lt_top (musielakNorm μ φ f) with hft | hft
  · rw [hft, ENNReal.mul_top (by norm_num), ENNReal.top_mul hg_pos.ne']
    exact le_top
  rcases eq_top_or_lt_top (musielakNorm μ (genYoungComplement φ) g) with hgt | hgt
  · have h2f_ne : 2 * musielakNorm μ φ f ≠ 0 :=
      mul_ne_zero (by norm_num) hf_pos.ne'
    rw [hgt, ENNReal.mul_top h2f_ne]
    exact le_top
  have hmono₁ : ∀ᵐ x ∂μ, Monotone (φ x) := hφ.1.mono fun _ hx ↦ hx.monotone
  have hmono₂ : ∀ᵐ x ∂μ, Monotone (genYoungComplement φ x) := hφc.1.mono fun _ hx ↦ hx.monotone
  suffices hstep : ∀ (r₁ r₂ : ℝ≥0),
      musielakNorm μ φ f < (r₁ : ℝ≥0∞) →
      musielakNorm μ (genYoungComplement φ) g < (r₂ : ℝ≥0∞) →
      ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ 2 * (r₁ : ℝ≥0∞) * (r₂ : ℝ≥0∞) by
    have hstep₁ : ∀ (r₂ : ℝ≥0),
        musielakNorm μ (genYoungComplement φ) g < (r₂ : ℝ≥0∞) →
        ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ 2 * musielakNorm μ φ f * (r₂ : ℝ≥0∞) := by
      intro r₂ hgr₂
      obtain ⟨hr₂_pos, _⟩ := musielakModular_div_le_one_of_musielakNorm_lt hmono₂ hgr₂
      have h2r₂_pos : (0 : ℝ≥0) < 2 * r₂ := mul_pos two_pos hr₂_pos
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let δ : ℝ≥0 := ε / (2 * r₂)
      have hδ_pos : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) := ENNReal.coe_pos.2 (div_pos hε h2r₂_pos)
      obtain ⟨u₁, hfu₁, hu₁_lt⟩ := exists_between (ENNReal.lt_add_right hft.ne hδ_pos.ne')
      have hu₁_top : u₁ < ∞ := hu₁_lt.trans (ENNReal.add_lt_top.2 ⟨hft, ENNReal.coe_lt_top⟩)
      lift u₁ to ℝ≥0 using hu₁_top.ne with r₁
      refine (hstep r₁ r₂ hfu₁ hgr₂).trans ?_
      have hδ_mul : (2 : ℝ≥0∞) * (δ : ℝ≥0∞) * (r₂ : ℝ≥0∞) = (ε : ℝ≥0∞) := by
        dsimp [δ]
        have h1 : (2 : ℝ≥0) * (ε / (2 * r₂)) * r₂ = ε := by
          rw [mul_comm (2 : ℝ≥0), mul_assoc, div_mul_eq_mul_div,
            mul_div_cancel_right₀ ε h2r₂_pos.ne']
        exact_mod_cast h1
      calc 2 * (r₁ : ℝ≥0∞) * (r₂ : ℝ≥0∞)
          ≤ 2 * (musielakNorm μ φ f + (δ : ℝ≥0∞)) * (r₂ : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₁_lt.le zero_le) zero_le
        _ = 2 * musielakNorm μ φ f * (r₂ : ℝ≥0∞) + 2 * (δ : ℝ≥0∞) * (r₂ : ℝ≥0∞) := by ring
        _ = 2 * musielakNorm μ φ f * (r₂ : ℝ≥0∞) + (ε : ℝ≥0∞) := by rw [hδ_mul]
    lift (musielakNorm μ φ f) to ℝ≥0 using hft.ne with nf hnf
    have hnf_pos : 0 < nf := ENNReal.coe_pos.1 (hnf ▸ hf_pos)
    have h2nf_pos : (0 : ℝ≥0) < 2 * nf := mul_pos two_pos hnf_pos
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ≥0 := ε / (2 * nf)
    have hδ_pos : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) := ENNReal.coe_pos.2 (div_pos hε h2nf_pos)
    obtain ⟨u₂, hgu₂, hu₂_lt⟩ := exists_between (ENNReal.lt_add_right hgt.ne hδ_pos.ne')
    have hu₂_top : u₂ < ∞ := hu₂_lt.trans (ENNReal.add_lt_top.2 ⟨hgt, ENNReal.coe_lt_top⟩)
    lift u₂ to ℝ≥0 using hu₂_top.ne with r₂
    refine (hstep₁ r₂ hgu₂).trans ?_
    have hδ_mul : 2 * (nf : ℝ≥0∞) * (δ : ℝ≥0∞) = (ε : ℝ≥0∞) := by
      dsimp [δ]
      have h1 : (2 : ℝ≥0) * nf * (ε / (2 * nf)) = ε :=
        mul_div_cancel₀ ε h2nf_pos.ne'
      exact_mod_cast h1
    calc 2 * (nf : ℝ≥0∞) * (r₂ : ℝ≥0∞)
        ≤ 2 * (nf : ℝ≥0∞) * (musielakNorm μ (genYoungComplement φ) g + (δ : ℝ≥0∞)) :=
          mul_le_mul_of_nonneg_left hu₂_lt.le zero_le
      _ = 2 * (nf : ℝ≥0∞) * musielakNorm μ (genYoungComplement φ) g +
            2 * (nf : ℝ≥0∞) * (δ : ℝ≥0∞) := by ring
      _ = 2 * (nf : ℝ≥0∞) * musielakNorm μ (genYoungComplement φ) g + (ε : ℝ≥0∞) := by
          rw [hδ_mul]
  intro r₁ r₂ hfr₁ hgr₂
  obtain ⟨hr₁, hmod₁⟩ := musielakModular_div_le_one_of_musielakNorm_lt hmono₁ hfr₁
  obtain ⟨hr₂, hmod₂⟩ := musielakModular_div_le_one_of_musielakNorm_lt hmono₂ hgr₂
  have hm₁ : AEMeasurable (fun x ↦ extendGenPhi φ x (‖f x‖ₑ / (r₁ : ℝ≥0∞))) μ :=
    hφ.aemeasurable_extendGenPhi (hf.div_const _)
  have hm₂ :
      AEMeasurable (fun x ↦ extendGenPhi (genYoungComplement φ) x (‖g x‖ₑ / (r₂ : ℝ≥0∞))) μ :=
    hφc.aemeasurable_extendGenPhi (hg.div_const _)
  have hfin₁ : ∀ᵐ x ∂μ, ‖f x‖ₑ / (r₁ : ℝ≥0∞) < ∞ :=
    (ae_lt_top' hm₁ (hmod₁.trans_lt ENNReal.one_lt_top).ne).mono
      fun _ hx ↦ lt_top_of_extendPhi_lt_top hx
  have hfin₂ : ∀ᵐ x ∂μ, ‖g x‖ₑ / (r₂ : ℝ≥0∞) < ∞ :=
    (ae_lt_top' hm₂ (hmod₂.trans_lt ENNReal.one_lt_top).ne).mono
      fun _ hx ↦ lt_top_of_extendPhi_lt_top hx
  have hdiv_le : ∫⁻ x, (‖f x‖ₑ / (r₁ : ℝ≥0∞)) * (‖g x‖ₑ / (r₂ : ℝ≥0∞)) ∂μ ≤ 2 := by
    calc ∫⁻ x, (‖f x‖ₑ / (r₁ : ℝ≥0∞)) * (‖g x‖ₑ / (r₂ : ℝ≥0∞)) ∂μ
        ≤ ∫⁻ x, (extendGenPhi φ x (‖f x‖ₑ / (r₁ : ℝ≥0∞)) +
            extendGenPhi (genYoungComplement φ) x (‖g x‖ₑ / (r₂ : ℝ≥0∞))) ∂μ :=
          lintegral_mono_ae ((hfin₁.and hfin₂).mono fun x ⟨hfx, hgx⟩ ↦
            mul_le_add_extendGenPhi_genYoungComplement φ x hfx.ne hgx.ne)
      _ = musielakModular μ φ (fun x ↦ ‖f x‖ₑ / (r₁ : ℝ≥0∞)) +
            musielakModular μ (genYoungComplement φ) (fun x ↦ ‖g x‖ₑ / (r₂ : ℝ≥0∞)) := by
          rw [lintegral_add_left' hm₁]
          simp only [musielakModular_def, eNorm_eq_self]
      _ ≤ 1 + 1 := add_le_add hmod₁ hmod₂
      _ = 2 := by norm_num
  have hr₁_ne0 : (r₁ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr₁.ne'
  have hr₂_ne0 : (r₂ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr₂.ne'
  have hpoint : ∀ x, ‖f x‖ₑ * ‖g x‖ₑ =
      ((r₁ : ℝ≥0∞) * (r₂ : ℝ≥0∞)) * ((‖f x‖ₑ / (r₁ : ℝ≥0∞)) * (‖g x‖ₑ / (r₂ : ℝ≥0∞))) := by
    intro x
    calc ‖f x‖ₑ * ‖g x‖ₑ
        = ((r₁ : ℝ≥0∞) * (‖f x‖ₑ / (r₁ : ℝ≥0∞))) *
            ((r₂ : ℝ≥0∞) * (‖g x‖ₑ / (r₂ : ℝ≥0∞))) := by
          rw [ENNReal.mul_div_cancel hr₁_ne0 ENNReal.coe_ne_top,
            ENNReal.mul_div_cancel hr₂_ne0 ENNReal.coe_ne_top]
      _ = ((r₁ : ℝ≥0∞) * (r₂ : ℝ≥0∞)) * ((‖f x‖ₑ / (r₁ : ℝ≥0∞)) * (‖g x‖ₑ / (r₂ : ℝ≥0∞))) := by
          ring
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
  calc ((r₁ : ℝ≥0∞) * (r₂ : ℝ≥0∞)) *
        ∫⁻ x, (‖f x‖ₑ / (r₁ : ℝ≥0∞)) * (‖g x‖ₑ / (r₂ : ℝ≥0∞)) ∂μ
      ≤ ((r₁ : ℝ≥0∞) * (r₂ : ℝ≥0∞)) * 2 := mul_le_mul_of_nonneg_left hdiv_le zero_le
    _ = 2 * (r₁ : ℝ≥0∞) * (r₂ : ℝ≥0∞) := by ring

end YoungComplementAndHolder

end PaperLib.MeasureTheory

