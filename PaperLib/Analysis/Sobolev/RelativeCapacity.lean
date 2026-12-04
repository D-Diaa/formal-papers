module

public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.Sobolev.BallPoincareSobolev
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Relative Capacity, `h1Tilde`, Polarity, and Relative Quasi-Continuity

Hilbert-space `(1, 2)`-capacity `absCap`, relative capacity `relCap Ω`, the closure `h1Tilde Ω` of
`W^{1,2}(Ω)` functions with compactly supported continuous representatives on `closure Ω`, polar
and relatively polar sets, relatively quasi-everywhere (r.q.e.) properties, and quasi-continuity
/ relative quasi-continuity (r.q.c.) with the Chebyshev capacity estimate.

## Main declarations

* `Analysis.h1ContCompact`, `Analysis.contCompactRep`, `Analysis.h1Tilde`,
  `Analysis.w1p0Submodule_le_h1Tilde`, `Analysis.mul_mem_h1Tilde`: continuous compact-support
  representatives on `closure Ω`, `h1Tilde Ω`, lattice/smooth-cutoff closure, and bounded products.
* `Analysis.absCap`, `Analysis.relCap`, `Analysis.absCap_iUnion_le`, `Analysis.relCap_iUnion_le`:
  absolute and relative `(1, 2)`-capacities with monotonicity, comparison, finiteness, and
  countable subadditivity.
* `Analysis.IsPolar`, `Analysis.IsRelPolar`, `Analysis.RelQuasiEverywhere`,
  `Analysis.IsQuasiContinuous`, `Analysis.IsRelQuasiContinuous`,
  `Analysis.isPolar_iff_isRelPolar_of_subset`, `Analysis.relCap_abs_gt_le_of_isRelQuasiContinuous`:
  polarity, local coincidence inside `Ω`, r.q.c. stability, and Chebyshev capacity bound.
-/

public section

noncomputable section

namespace Analysis

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  Topology

section H1Tilde

private lemma extend_val_apply {E α : Type*} [Zero α] {s : Set E} (f : s → α) {x : E}
    (hx : x ∈ s) : Function.extend Subtype.val f 0 x = f ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩

private lemma extend_val_apply_notMem {E α : Type*} [Zero α] {s : Set E} (f : s → α) {x : E}
    (hx : x ∉ s) : Function.extend Subtype.val f (0 : E → α) x = 0 :=
  Function.extend_apply' f (0 : E → α) x fun ⟨y, hy⟩ ↦ by subst hy; exact hx y.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- For an open set `Ω ⊆ E`, `closure (Ω : Set E)` is locally compact and Hausdorff. -/
theorem locallyCompactSpace_closure (Ω : Opens E) : LocallyCompactSpace (closure (Ω : Set E)) :=
  isClosed_closure.locallyCompactSpace

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_extend_closure {Ω : Opens E} (g : C_c(closure (Ω : Set E), ℝ)) :
    ContinuousOn (Function.extend Subtype.val (g : closure (Ω : Set E) → ℝ) 0) (Ω : Set E) :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((g.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)).congr fun x ↦
      (extend_val_apply (g : closure (Ω : Set E) → ℝ) (subset_closure x.2)).symm)

private lemma eq_of_extend_closure_ae_eq {Ω : Opens E} {g₁ g₂ : C_c(closure (Ω : Set E), ℝ)}
    (h : Function.extend Subtype.val (g₁ : closure (Ω : Set E) → ℝ) 0
      =ᵐ[volume.restrict (Ω : Set E)]
      Function.extend Subtype.val (g₂ : closure (Ω : Set E) → ℝ) 0) : g₁ = g₂ := by
  have heq := Measure.eqOn_open_of_ae_eq h Ω.isOpen (continuousOn_extend_closure g₁)
    (continuousOn_extend_closure g₂)
  ext x
  have hsub : Subtype.val ⁻¹' (Ω : Set E) ⊆ {y : closure (Ω : Set E) | g₁ y = g₂ y} := fun y hy ↦ by
    have hxy := heq hy; rwa [extend_val_apply _ y.2, extend_val_apply _ y.2] at hxy
  have hdense : closure (Subtype.val ⁻¹' (Ω : Set E) : Set (closure (Ω : Set E))) = univ :=
    eq_univ_iff_forall.mpr fun y ↦ mem_closure_iff.mpr fun U hU hyU ↦ by
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
      obtain ⟨z, hzV, hzΩ⟩ := mem_closure_iff.mp y.2 V hV hyU
      exact ⟨⟨z, subset_closure hzΩ⟩, hzV, hzΩ⟩
  exact (hdense ▸ closure_minimal hsub (isClosed_eq g₁.continuous g₂.continuous)) (mem_univ x)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurable_extend_closure {Ω : Opens E} (g : C_c(closure (Ω : Set E), ℝ)) :
    Measurable (Function.extend Subtype.val (g : closure (Ω : Set E) → ℝ) 0) := by
  classical
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' isClosed_closure.isClosedEmbedding_subtypeVal
    g.toContinuousMap
  have hEq : Function.extend Subtype.val (g : closure (Ω : Set E) → ℝ) 0 =
      (closure (Ω : Set E)).indicator G := funext fun x ↦
    if hx : x ∈ closure (Ω : Set E) then by
      rw [extend_val_apply _ hx, indicator_of_mem hx]; exact (congrFun hG ⟨x, hx⟩).symm
    else by rw [extend_val_apply_notMem _ hx, indicator_of_notMem hx]
  exact hEq ▸ G.continuous.measurable.indicator isClosed_closure.measurableSet

private lemma w1p_value_zero (Ω : Opens E) : W1p.value (0 : W1p volume Ω 2) = 0 := by
  rw [← TauCeti.W1p.valueL_apply, map_zero]

/-- The submodule of `W^{1,2}(Ω)` admitting a compactly supported continuous representative on
`closure Ω`. -/
def h1ContCompact (Ω : Opens E) : Submodule ℝ (W1p volume Ω 2) where
  carrier := {u | ∃ g : C_c(closure (Ω : Set E), ℝ),
    ⇑(W1p.value u) =ᵐ[volume.restrict (Ω : Set E)]
      Function.extend Subtype.val (g : closure (Ω : Set E) → ℝ) 0}
  zero_mem' := ⟨0, by
    rw [w1p_value_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E)),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, Pi.zero_apply, extend_val_apply _ (subset_closure hxΩ)]; rfl⟩
  add_mem' := by
    rintro u v ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩; refine ⟨g₁ + g₂, ?_⟩
    filter_upwards [TauCeti.W1p.value_add_ae u v, hg₁, hg₂,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hadd h1 h2 hxΩ
    have hx := subset_closure hxΩ
    rw [hadd, Pi.add_apply, h1, h2, extend_val_apply _ hx, extend_val_apply _ hx,
      extend_val_apply _ hx]; rfl
  smul_mem' := by
    rintro c u ⟨g, hg⟩; refine ⟨c • g, ?_⟩
    filter_upwards [TauCeti.W1p.value_smul_ae c u, hg,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hsmul h1 hxΩ
    have hx := subset_closure hxΩ
    rw [hsmul, Pi.smul_apply, h1, extend_val_apply _ hx, extend_val_apply _ hx]; rfl

/-- Definitional formula for `Analysis.h1ContCompact`. -/
theorem h1ContCompact_def (Ω : Opens E) :
    (h1ContCompact Ω : Set (W1p volume Ω 2)) = {u | ∃ g : C_c(closure (Ω : Set E), ℝ),
      ⇑(W1p.value u) =ᵐ[volume.restrict (Ω : Set E)]
        Function.extend Subtype.val (g : closure (Ω : Set E) → ℝ) 0} := by rfl

@[simp] theorem mem_h1ContCompact_iff {Ω : Opens E} {u : W1p volume Ω 2} :
    u ∈ h1ContCompact Ω ↔ ∃ g : C_c(closure (Ω : Set E), ℝ),
      ⇑(W1p.value u) =ᵐ[volume.restrict (Ω : Set E)]
        Function.extend Subtype.val (g : closure (Ω : Set E) → ℝ) 0 := by rfl

/-- The unique compactly supported continuous representative on `closure Ω` of `u`. -/
def contCompactRep (Ω : Opens E) (u : h1ContCompact Ω) : C_c(closure (Ω : Set E), ℝ) :=
  (mem_h1ContCompact_iff.mp u.2).choose

/-- Definitional formula for `Analysis.contCompactRep`. -/
theorem contCompactRep_def (Ω : Opens E) (u : h1ContCompact Ω) :
    contCompactRep Ω u = (mem_h1ContCompact_iff.mp u.2).choose := by rfl

/-- The representative `contCompactRep Ω u` agrees a.e. on `Ω` with `W1p.value u`. -/
theorem contCompactRep_ae (Ω : Opens E) (u : h1ContCompact Ω) :
    ⇑(W1p.value (u : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)]
      Function.extend Subtype.val (contCompactRep Ω u : closure (Ω : Set E) → ℝ) 0 :=
  (mem_h1ContCompact_iff.mp u.2).choose_spec

/-- Uniqueness of the compactly supported continuous representative on `closure Ω`. -/
theorem contCompactRep_eq_of_ae {Ω : Opens E} (u : h1ContCompact Ω)
    {g : C_c(closure (Ω : Set E), ℝ)}
    (hg : ⇑(W1p.value (u : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)]
      Function.extend Subtype.val (g : closure (Ω : Set E) → ℝ) 0) : contCompactRep Ω u = g :=
  eq_of_extend_closure_ae_eq ((contCompactRep_ae Ω u).symm.trans hg)

/-- Two elements of `h1ContCompact Ω` with equal representatives are equal. -/
theorem contCompactRep_injective (Ω : Opens E) : Function.Injective (contCompactRep Ω) :=
  fun u v huv ↦ Subtype.ext (TauCeti.W1p.ext_value (Lp.ext
    ((contCompactRep_ae Ω u).trans (huv ▸ (contCompactRep_ae Ω v).symm))))

/-- Extensionality of `h1ContCompact Ω` via `contCompactRep`. -/
theorem contCompactRep_ext {Ω : Opens E} {u v : h1ContCompact Ω}
    (h : ∀ x, contCompactRep Ω u x = contCompactRep Ω v x) : u = v :=
  contCompactRep_injective Ω (CompactlySupportedContinuousMap.ext h)

@[simp] theorem contCompactRep_zero (Ω : Opens E) : contCompactRep Ω 0 = 0 := by
  refine contCompactRep_eq_of_ae 0 ?_
  change ⇑(W1p.value (0 : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)] _
  rw [w1p_value_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E)),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx, Pi.zero_apply, extend_val_apply _ (subset_closure hxΩ)]; rfl

@[simp] theorem contCompactRep_add (Ω : Opens E) (u v : h1ContCompact Ω) :
    contCompactRep Ω (u + v) = contCompactRep Ω u + contCompactRep Ω v := by
  refine contCompactRep_eq_of_ae (u + v) ?_
  filter_upwards [TauCeti.W1p.value_add_ae (u : W1p volume Ω 2) (v : W1p volume Ω 2),
    contCompactRep_ae Ω u, contCompactRep_ae Ω v,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hadd h1 h2 hxΩ
  have hx := subset_closure hxΩ
  change W1p.value ((u : W1p volume Ω 2) + (v : W1p volume Ω 2)) x = _
  rw [hadd, Pi.add_apply, h1, h2, extend_val_apply _ hx, extend_val_apply _ hx,
    extend_val_apply _ hx]; rfl

@[simp] theorem contCompactRep_smul (Ω : Opens E) (c : ℝ) (u : h1ContCompact Ω) :
    contCompactRep Ω (c • u) = c • contCompactRep Ω u := by
  refine contCompactRep_eq_of_ae (c • u) ?_
  filter_upwards [TauCeti.W1p.value_smul_ae c (u : W1p volume Ω 2),
    contCompactRep_ae Ω u, ae_restrict_mem Ω.isOpen.measurableSet] with x hsmul h1 hxΩ
  have hx := subset_closure hxΩ
  change W1p.value (c • (u : W1p volume Ω 2)) x = _
  rw [hsmul, Pi.smul_apply, h1, extend_val_apply _ hx, extend_val_apply _ hx]; rfl

@[simp] theorem contCompactRep_neg (Ω : Opens E) (u : h1ContCompact Ω) :
    contCompactRep Ω (-u) = -contCompactRep Ω u := by
  rw [← neg_one_smul ℝ u, ← neg_one_smul ℝ (contCompactRep Ω u)]; exact contCompactRep_smul Ω (-1) u

@[simp] theorem contCompactRep_sub (Ω : Opens E) (u v : h1ContCompact Ω) :
    contCompactRep Ω (u - v) = contCompactRep Ω u - contCompactRep Ω v := by
  rw [sub_eq_add_neg u v, sub_eq_add_neg, contCompactRep_add, contCompactRep_neg]

private lemma compLeft_ae {Ω : Opens E} {u v : W1p volume Ω 2} (hu : u ∈ h1ContCompact Ω)
    {F : C(ℝ, ℝ)} (hF0 : F 0 = 0)
    (hv : ⇑(W1p.value v) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ F (W1p.value u x)) :
    ⇑(W1p.value v) =ᵐ[volume.restrict (Ω : Set E)]
      Function.extend Subtype.val
        (((contCompactRep Ω ⟨u, hu⟩).compLeft F : C_c(closure (Ω : Set E), ℝ)) :
          closure (Ω : Set E) → ℝ) 0 := by
  filter_upwards [hv, contCompactRep_ae Ω ⟨u, hu⟩,
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hxΩ
  have hx := subset_closure hxΩ
  rw [h1, h2, extend_val_apply _ hx, extend_val_apply _ hx,
    CompactlySupportedContinuousMap.compLeft_apply hF0]

/-- `h1ContCompact Ω` is closed under `TauCeti.W1p.posPart`. -/
theorem posPart_mem_h1ContCompact {Ω : Opens E} {u : W1p volume Ω 2} (hu : u ∈ h1ContCompact Ω) :
    TauCeti.W1p.posPart (by norm_num) u ∈ h1ContCompact Ω :=
  ⟨(contCompactRep Ω ⟨u, hu⟩).compLeft ⟨fun t ↦ max t 0, continuous_id.max continuous_const⟩,
    compLeft_ae hu (max_self 0)
      ((TauCeti.W1p.value_posPart (by norm_num) u).symm ▸ Lp.coeFn_posPart (W1p.value u))⟩

@[simp] theorem contCompactRep_posPart {Ω : Opens E} (u : h1ContCompact Ω)
    (x : closure (Ω : Set E)) :
    contCompactRep Ω ⟨TauCeti.W1p.posPart (by norm_num) (u : W1p volume Ω 2),
      posPart_mem_h1ContCompact u.2⟩ x = max (contCompactRep Ω u x) 0 := by
  rw [contCompactRep_eq_of_ae _ (compLeft_ae u.2
    (F := ⟨fun t ↦ max t 0, continuous_id.max continuous_const⟩) (max_self 0)
    ((TauCeti.W1p.value_posPart (by norm_num) (u : W1p volume Ω 2)).symm ▸
      Lp.coeFn_posPart (W1p.value (u : W1p volume Ω 2)))),
    CompactlySupportedContinuousMap.compLeft_apply (max_self 0)]; rfl

/-- `h1ContCompact Ω` is closed under `TauCeti.W1p.negPart`. -/
theorem negPart_mem_h1ContCompact {Ω : Opens E} {u : W1p volume Ω 2} (hu : u ∈ h1ContCompact Ω) :
    TauCeti.W1p.negPart (by norm_num) u ∈ h1ContCompact Ω :=
  posPart_mem_h1ContCompact ((h1ContCompact Ω).neg_mem hu)

/-- `h1ContCompact Ω` is closed under `TauCeti.W1p.abs`. -/
theorem abs_mem_h1ContCompact {Ω : Opens E} {u : W1p volume Ω 2} (hu : u ∈ h1ContCompact Ω) :
    TauCeti.W1p.abs (by norm_num) u ∈ h1ContCompact Ω :=
  (h1ContCompact Ω).add_mem (posPart_mem_h1ContCompact hu) (negPart_mem_h1ContCompact hu)

/-- `h1ContCompact Ω` is closed under `TauCeti.W1p.sup`. -/
theorem sup_mem_h1ContCompact {Ω : Opens E} {u v : W1p volume Ω 2}
    (hu : u ∈ h1ContCompact Ω) (hv : v ∈ h1ContCompact Ω) :
    TauCeti.W1p.sup (by norm_num) u v ∈ h1ContCompact Ω :=
  (h1ContCompact Ω).add_mem hv (posPart_mem_h1ContCompact ((h1ContCompact Ω).sub_mem hu hv))

/-- `h1ContCompact Ω` is closed under `TauCeti.W1p.inf`. -/
theorem inf_mem_h1ContCompact {Ω : Opens E} {u v : W1p volume Ω 2}
    (hu : u ∈ h1ContCompact Ω) (hv : v ∈ h1ContCompact Ω) :
    TauCeti.W1p.inf (by norm_num) u v ∈ h1ContCompact Ω :=
  (h1ContCompact Ω).sub_mem hv (posPart_mem_h1ContCompact ((h1ContCompact Ω).sub_mem hv hu))

/-- `h1ContCompact Ω` is closed under two-sided clamping `TauCeti.W1p.clamp`. -/
theorem clamp_mem_h1ContCompact {Ω : Opens E} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {u : W1p volume Ω 2} (hu : u ∈ h1ContCompact Ω) :
    TauCeti.W1p.clamp (by norm_num) ha hb u ∈ h1ContCompact Ω :=
  ⟨(contCompactRep Ω ⟨u, hu⟩).compLeft
      ⟨fun t ↦ min (max t a) b, (continuous_id.max continuous_const).min continuous_const⟩,
    compLeft_ae hu (by simp [max_eq_left ha, min_eq_left hb])
      (TauCeti.W1p.value_clamp_ae (by norm_num) ha hb u)⟩

@[simp] theorem contCompactRep_clamp {Ω : Opens E} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : h1ContCompact Ω) (x : closure (Ω : Set E)) :
    contCompactRep Ω ⟨TauCeti.W1p.clamp (by norm_num) ha hb (u : W1p volume Ω 2),
      clamp_mem_h1ContCompact ha hb u.2⟩ x = min (max (contCompactRep Ω u x) a) b := by
  let F : C(ℝ, ℝ) :=
    ⟨fun t ↦ min (max t a) b, (continuous_id.max continuous_const).min continuous_const⟩
  have hF0 : F 0 = 0 := by simp [F, max_eq_left ha, min_eq_left hb]
  rw [contCompactRep_eq_of_ae _
    (compLeft_ae u.2 (F := F) hF0 (TauCeti.W1p.value_clamp_ae (by norm_num) ha hb _)),
    CompactlySupportedContinuousMap.compLeft_apply hF0]; rfl

private lemma contDiffSMul_ae_extend {Ω : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (u : h1ContCompact Ω) :
    ⇑(W1p.value (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (u : W1p volume Ω 2)))
      =ᵐ[volume.restrict (Ω : Set E)]
      Function.extend Subtype.val
        ((((⟨fun y ↦ ψ y, hψ.continuous.comp continuous_subtype_val⟩ :
          C(closure (Ω : Set E), ℝ)) • contCompactRep Ω u) :
          C_c(closure (Ω : Set E), ℝ)) : closure (Ω : Set E) → ℝ) 0 := by
  filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hM hψM hgradM (u : W1p volume Ω 2),
    contCompactRep_ae Ω u, ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hxΩ
  have hx := subset_closure hxΩ
  rw [h1, h2, smul_eq_mul, extend_val_apply _ hx, extend_val_apply _ hx,
    CompactlySupportedContinuousMap.smulc_apply, smul_eq_mul]; rfl

/-- `h1ContCompact Ω` is closed under bounded smooth multiplication `TauCeti.W1p.contDiffSMul`. -/
theorem contDiffSMul_mem_h1ContCompact {Ω : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    {u : W1p volume Ω 2} (hu : u ∈ h1ContCompact Ω) :
    TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM u ∈ h1ContCompact Ω :=
  ⟨_, contDiffSMul_ae_extend hψ hM hψM hgradM ⟨u, hu⟩⟩

@[simp] theorem contCompactRep_contDiffSMul {Ω : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (u : h1ContCompact Ω) (x : closure (Ω : Set E)) :
    contCompactRep Ω ⟨TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (u : W1p volume Ω 2),
      contDiffSMul_mem_h1ContCompact hψ hM hψM hgradM u.2⟩ x = ψ x * contCompactRep Ω u x := by
  rw [contCompactRep_eq_of_ae _ (contDiffSMul_ae_extend hψ hM hψM hgradM u),
    CompactlySupportedContinuousMap.smulc_apply, smul_eq_mul]; rfl

/-- On a bounded open set `Ω`, constant functions belong to `h1ContCompact Ω`. -/
theorem const_mem_h1ContCompact {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] (c : ℝ) :
    TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := 2) c ∈ h1ContCompact Ω := by
  have : CompactSpace (closure (Ω : Set E)) := isCompact_iff_compactSpace.mp hΩ.isCompact_closure
  refine ⟨CompactlySupportedContinuousMap.continuousMapEquiv (ContinuousMap.const _ c), ?_⟩
  rw [TauCeti.W1p.value_const]
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) c,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx, Function.const_apply, extend_val_apply _ (subset_closure hxΩ)]; rfl

@[simp] theorem contCompactRep_const {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] (c : ℝ) (x : closure (Ω : Set E)) :
    contCompactRep Ω ⟨TauCeti.W1p.const c, const_mem_h1ContCompact hΩ c⟩ x = c := by
  have : CompactSpace (closure (Ω : Set E)) := isCompact_iff_compactSpace.mp hΩ.isCompact_closure
  rw [contCompactRep_eq_of_ae _ (g := CompactlySupportedContinuousMap.continuousMapEquiv
    (ContinuousMap.const (closure (Ω : Set E)) c)) (by
      rw [TauCeti.W1p.value_const]
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) c,
        ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
      rw [hy, Function.const_apply, extend_val_apply _ (subset_closure hyΩ)]; rfl)]; rfl

/-- The Sobolev closure `H̃¹(Ω)` of `h1ContCompact Ω` inside `W^{1,2}(Ω)`. -/
def h1Tilde (Ω : Opens E) : ClosedSubmodule ℝ (W1p volume Ω 2) := (h1ContCompact Ω).closure

/-- Definitional formula for `Analysis.h1Tilde`. -/
theorem h1Tilde_def (Ω : Opens E) : h1Tilde Ω = (h1ContCompact Ω).closure := by rfl

theorem mem_h1Tilde_iff {Ω : Opens E} {u : W1p volume Ω 2} :
    u ∈ h1Tilde Ω ↔ u ∈ (h1ContCompact Ω).topologicalClosure := Submodule.mem_closure_iff

/-- `h1Tilde Ω` is a complete metric (Hilbert) space. -/
theorem completeSpace_h1Tilde (Ω : Opens E) : CompleteSpace (h1Tilde Ω) :=
  (h1Tilde Ω).isClosed.completeSpace_coe

/-- Every function in `h1ContCompact Ω` belongs to `h1Tilde Ω`. -/
theorem h1ContCompact_le_h1Tilde (Ω : Opens E) : h1ContCompact Ω ≤ (h1Tilde Ω).toSubmodule :=
  Submodule.le_topologicalClosure (h1ContCompact Ω)

/-- Any `W^{1,2}(Ω)` function agreeing a.e. on `Ω` with a test function is in `h1ContCompact Ω`. -/
theorem testFunction_mem_h1ContCompact {Ω U : Opens E} (φ : 𝓓(U, ℝ))
    {u : W1p volume Ω 2} (hu : ⇑(W1p.value u) =ᵐ[volume.restrict (Ω : Set E)] φ) :
    u ∈ h1ContCompact Ω := by
  refine ⟨⟨⟨fun x ↦ φ x, φ.contDiff.continuous.comp continuous_subtype_val⟩,
    φ.hasCompactSupport.comp_isClosedEmbedding isClosed_closure.isClosedEmbedding_subtypeVal⟩, ?_⟩
  filter_upwards [hu, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx, extend_val_apply _ (subset_closure hxΩ)]; rfl

/-- Restricting any global `W^{1,2}(E)` function to `Ω` lands in `h1Tilde Ω`. -/
theorem restrictL_top_mem_h1Tilde (Ω : Opens E) (u : W1p volume (⊤ : Opens E) 2) :
    TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) u ∈ h1Tilde Ω :=
  TauCeti.w1p0Submodule_subset_of_isClosed
    ((h1Tilde Ω).isClosed.preimage (TauCeti.W1p.restrictL le_top).continuous)
    (fun φ ↦ h1ContCompact_le_h1Tilde Ω (testFunction_mem_h1ContCompact φ
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) (le_top : Ω ≤ ⊤) φ)))
    (TauCeti.W1p.mem_w1p0Submodule_top (by norm_num) u)

/-- `W^{1,2}_0(Ω)` is contained in `h1Tilde Ω`. -/
theorem w1p0Submodule_le_h1Tilde (Ω : Opens E) :
    TauCeti.w1p0Submodule volume Ω 2 ≤ h1Tilde Ω := fun _ hu ↦
  TauCeti.w1p0Submodule_subset_of_isClosed (h1Tilde Ω).isClosed
    (fun φ ↦ h1ContCompact_le_h1Tilde Ω
      (testFunction_mem_h1ContCompact φ (TauCeti.W1p.value_ofTestFunctionₗ_ae φ))) hu

private theorem mem_h1Tilde_of_continuous_preimage {Ω : Opens E}
    {F : W1p volume Ω 2 → W1p volume Ω 2} (hF : Continuous F)
    (himg : ∀ u, u ∈ h1ContCompact Ω → F u ∈ h1ContCompact Ω)
    {u : W1p volume Ω 2} (hu : u ∈ h1Tilde Ω) : F u ∈ h1Tilde Ω :=
  have hsub : (h1ContCompact Ω : Set (W1p volume Ω 2)) ⊆
      F ⁻¹' (h1Tilde Ω : Set (W1p volume Ω 2)) :=
    fun w hw ↦ h1ContCompact_le_h1Tilde Ω (himg w hw)
  closure_minimal hsub ((h1Tilde Ω).isClosed.preimage hF) (mem_h1Tilde_iff.mp hu)

/-- `h1Tilde Ω` is closed under `TauCeti.W1p.posPart`. -/
theorem posPart_mem_h1Tilde {Ω : Opens E} {u : W1p volume Ω 2} (hu : u ∈ h1Tilde Ω) :
    TauCeti.W1p.posPart (by norm_num) u ∈ h1Tilde Ω :=
  mem_h1Tilde_of_continuous_preimage (TauCeti.W1p.continuous_posPart (by norm_num))
    (fun _ ↦ posPart_mem_h1ContCompact) hu

/-- `h1Tilde Ω` is closed under `TauCeti.W1p.negPart`. -/
theorem negPart_mem_h1Tilde {Ω : Opens E} {u : W1p volume Ω 2} (hu : u ∈ h1Tilde Ω) :
    TauCeti.W1p.negPart (by norm_num) u ∈ h1Tilde Ω :=
  posPart_mem_h1Tilde ((h1Tilde Ω).neg_mem hu)

/-- `h1Tilde Ω` is closed under `TauCeti.W1p.abs`. -/
theorem abs_mem_h1Tilde {Ω : Opens E} {u : W1p volume Ω 2} (hu : u ∈ h1Tilde Ω) :
    TauCeti.W1p.abs (by norm_num) u ∈ h1Tilde Ω :=
  (h1Tilde Ω).add_mem (posPart_mem_h1Tilde hu) (negPart_mem_h1Tilde hu)

/-- `h1Tilde Ω` is closed under `TauCeti.W1p.clamp`. -/
theorem clamp_mem_h1Tilde {Ω : Opens E} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {u : W1p volume Ω 2} (hu : u ∈ h1Tilde Ω) :
    TauCeti.W1p.clamp (by norm_num) ha hb u ∈ h1Tilde Ω :=
  mem_h1Tilde_of_continuous_preimage (TauCeti.W1p.continuous_clamp (by norm_num) ha hb)
    (fun _ ↦ clamp_mem_h1ContCompact ha hb) hu

/-- `h1Tilde Ω` is closed under `TauCeti.W1p.sup`. -/
theorem sup_mem_h1Tilde {Ω : Opens E} {u v : W1p volume Ω 2}
    (hu : u ∈ h1Tilde Ω) (hv : v ∈ h1Tilde Ω) :
    TauCeti.W1p.sup (by norm_num) u v ∈ h1Tilde Ω :=
  (h1Tilde Ω).add_mem hv (posPart_mem_h1Tilde ((h1Tilde Ω).sub_mem hu hv))

/-- `h1Tilde Ω` is closed under `TauCeti.W1p.inf`. -/
theorem inf_mem_h1Tilde {Ω : Opens E} {u v : W1p volume Ω 2}
    (hu : u ∈ h1Tilde Ω) (hv : v ∈ h1Tilde Ω) :
    TauCeti.W1p.inf (by norm_num) u v ∈ h1Tilde Ω :=
  (h1Tilde Ω).sub_mem hv (posPart_mem_h1Tilde ((h1Tilde Ω).sub_mem hv hu))

/-- `h1Tilde Ω` is closed under bounded smooth multiplication `TauCeti.W1p.contDiffSMul`. -/
theorem contDiffSMul_mem_h1Tilde {Ω : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    {u : W1p volume Ω 2} (hu : u ∈ h1Tilde Ω) :
    TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM u ∈ h1Tilde Ω := by
  rw [← TauCeti.W1p.contDiffSMulL_apply (p := 2) hψ hM hψM hgradM u]
  exact mem_h1Tilde_of_continuous_preimage
    (TauCeti.W1p.contDiffSMulL (p := 2) ψ hψ hM hψM hgradM).continuous
    (fun w hw ↦ by
      rw [TauCeti.W1p.contDiffSMulL_apply (p := 2) hψ hM hψM hgradM w]
      exact contDiffSMul_mem_h1ContCompact hψ hM hψM hgradM hw) hu

private lemma memLp_bounded_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens E} {M : ℝ} (f : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set E), |f x| ≤ M)
    (g : Lp F 2 (volume.restrict (Ω : Set E))) :
    MemLp (fun x ↦ f x • g x) 2 (volume.restrict (Ω : Set E)) :=
  ((Lp.memLp g).const_smul M).of_le
    ((Lp.aestronglyMeasurable f).smul (Lp.aestronglyMeasurable g)) <|
    hf.mono fun _ hx ↦ by
      rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) (norm_nonneg _)

/-- Product of two essentially bounded `W^{1,2}(Ω)` functions belongs to `W^{1,2}(Ω)` with the
weak Leibniz gradient. -/
theorem exists_w12_mul_of_bounded {Ω : Opens E} (u v : W1p volume Ω 2)
    (hb : ∃ M : ℝ, (∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value u x| ≤ M) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value v x| ≤ M)) :
    ∃ uv : W1p volume Ω 2,
      W1p.value uv =ᵐ[volume.restrict (Ω : Set E)] (fun x ↦ W1p.value u x * W1p.value v x) ∧
      W1p.gradient uv =ᵐ[volume.restrict (Ω : Set E)]
        (fun x ↦ W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x) := by
  obtain ⟨M, huM, hvM⟩ := hb
  have huv_mem : MemLp (fun x ↦ W1p.value u x * W1p.value v x) 2 (volume.restrict (Ω : Set E)) :=
    by simpa only [smul_eq_mul] using memLp_bounded_smul (W1p.value u) huM (W1p.value v)
  have hg_mem := (memLp_bounded_smul (W1p.value u) huM (W1p.gradient v)).add
    (memLp_bounded_smul (W1p.value v) hvM (W1p.gradient u))
  have hD_mem : MemLp (fun x ↦ innerSL ℝ (W1p.value u x • W1p.gradient v x +
      W1p.value v x • W1p.gradient u x)) 2 (volume.restrict (Ω : Set E)) :=
    hg_mem.of_le ((InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable
      hg_mem.aestronglyMeasurable) (Eventually.of_forall fun _ ↦ by
        rw [Pi.add_apply, innerSL_apply_norm])
  obtain ⟨uv, hval, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    huv_mem hD_mem (TauCeti.W1p.hasWeakFDerivOn_mul_of_w12 u v)
  refine ⟨uv, hval, hgrad.mono fun x hx ↦ ?_⟩
  dsimp only at hx ⊢; rw [hx]
  have hid : innerSL ℝ (W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x) =
      InnerProductSpace.toDual ℝ E
        (W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x) := by
    ext w; rw [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  rw [hid, LinearIsometryEquiv.symm_apply_apply]

/-- The positive part does not increase the `W^{1,2}(Ω)` norm. -/
theorem norm_posPart_w12_le {Ω : Opens E} (u : W1p volume Ω 2) :
    ‖TauCeti.W1p.posPart (by norm_num) u‖ ≤ ‖u‖ :=
  TauCeti.W1p.norm_le_of_value_gradient_le _ _
    (((TauCeti.W1p.value_posPart (by norm_num) u).symm ▸ Lp.coeFn_posPart (W1p.value u)).mono
      fun _ hx ↦ by
        rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
    ((TauCeti.W1p.gradient_posPart_ae (by norm_num) u).mono fun _ hx ↦
      hx ▸ norm_indicator_le_norm_self _ _)

private lemma tendsto_bounded_smul_lp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens E} {M : ℝ} (hM : 0 ≤ M) {f : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {f₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} (hf : Tendsto f atTop (𝓝 f₀))
    (hf_bdd : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E), |f n x| ≤ M)
    (hf₀_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |f₀ x| ≤ M)
    {g : ℕ → Lp F 2 (volume.restrict (Ω : Set E))} {g₀ : Lp F 2 (volume.restrict (Ω : Set E))}
    (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n ↦ (memLp_bounded_smul (f n) (hf_bdd n) (g n)).toLp _)
      atTop (𝓝 ((memLp_bounded_smul f₀ hf₀_bdd g₀).toLp _)) := by
  have hsub_zero : Tendsto (fun n ↦ (eLpNorm (fun x ↦ (f n x - f₀ x) • g₀ x) 2
      (volume.restrict (Ω : Set E))).toReal) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨φ, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
      (tendsto_sub_nhds_zero_iff.mpr (hf.comp hns))).exists_seq_tendsto_ae
    let C : ℝ≥0 := ⟨2 * M, by positivity⟩
    have henn := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := C) (by norm_num)
      (f := fun k x ↦ (f (ns (φ k)) x - f₀ x) • g₀ x) (g := 0)
      (Eventually.of_forall fun k ↦
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).smul
          (Lp.aestronglyMeasurable g₀)) (Lp.memLp g₀)
      (Eventually.of_forall fun k ↦ ((hf_bdd (ns (φ k))).and hf₀_bdd).mono fun x ⟨hk, h0⟩ ↦ by
        rw [Pi.zero_apply, sub_zero, eNorm_smul, Real.eNorm_eq_ofReal_abs]
        exact mul_le_mul_of_nonneg_right ((ENNReal.ofReal_le_ofReal
          ((abs_sub _ _).trans (by change _ ≤ 2 * M; linarith))).trans_eq
            ENNReal.ofReal_coe_nnreal) zero_le)
      (by
        filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E)),
          ae_all_iff.mpr fun k ↦ Lp.coeFn_sub ((f ∘ ns) (φ k)) f₀] with x hx hz hsub
        rw [hz, Pi.zero_apply] at hx
        simpa only [Pi.zero_apply, zero_smul] using
          (hx.congr fun k ↦ by rw [hsub k, Pi.sub_apply]; rfl).smul
            (tendsto_const_nhds (x := g₀ x)))
    refine ⟨φ, by
      simpa only [Function.comp_def, sub_zero, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hg ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa [mul_zero, add_zero] using (hg.const_mul M).add hsub_zero)
  have hmem : MemLp (fun x ↦ (f n x - f₀ x) • g₀ x) 2 (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp g₀).const_smul (2 * M)).of_le
      (((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).smul
        (Lp.aestronglyMeasurable g₀))
      (((hf_bdd n).and hf₀_bdd).mono fun _ ⟨h1, h2⟩ ↦ by
        rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (((abs_sub _ _).trans (by linarith)).trans (le_abs_self _)) (norm_nonneg _))
  refine (MeasureTheory.Lp.norm_le_add_of_ae_norm_le hM zero_le_one
    (g := g n - g₀) (h := hmem.toLp _) ?_).trans_eq (by rw [one_mul, Lp.norm_toLp])
  filter_upwards [
    Lp.coeFn_sub ((memLp_bounded_smul (f n) (hf_bdd n) (g n)).toLp _)
      ((memLp_bounded_smul f₀ hf₀_bdd g₀).toLp _),
    (memLp_bounded_smul (f n) (hf_bdd n) (g n)).coeFn_toLp,
    (memLp_bounded_smul f₀ hf₀_bdd g₀).coeFn_toLp,
    Lp.coeFn_sub (g n) g₀, hf_bdd n, hmem.coeFn_toLp] with x hsub1 ht1 ht2 hsubg hMf hto
  rw [hsub1, Pi.sub_apply, ht1, ht2, hsubg, Pi.sub_apply, hto, one_mul]
  have hid : f n x • g n x - f₀ x • g₀ x = f n x • (g n x - g₀ x) + (f n x - f₀ x) • g₀ x := by
    rw [smul_sub, sub_smul]; abel
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add (by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hMf (norm_nonneg _)) le_rfl)

/-- Convergence of uniformly bounded products in `W^{1,2}(Ω)` under convergence of factors. -/
theorem tendsto_mul_w12_of_bounded {Ω : Opens E} {M : ℝ} (hM : 0 ≤ M)
    {a b w : ℕ → W1p volume Ω 2} {u v uv : W1p volume Ω 2}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (ha_bdd : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value (a n) x| ≤ M)
    (hb_bdd : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value (b n) x| ≤ M)
    (hu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value u x| ≤ M)
    (hv_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value v x| ≤ M)
    (hw_val : ∀ n, W1p.value (w n) =ᵐ[volume.restrict (Ω : Set E)]
      (fun x ↦ W1p.value (a n) x * W1p.value (b n) x))
    (hw_grad : ∀ n, W1p.gradient (w n) =ᵐ[volume.restrict (Ω : Set E)]
      (fun x ↦ W1p.value (a n) x • W1p.gradient (b n) x +
        W1p.value (b n) x • W1p.gradient (a n) x))
    (huv_val : W1p.value uv =ᵐ[volume.restrict (Ω : Set E)]
      (fun x ↦ W1p.value u x * W1p.value v x))
    (huv_grad : W1p.gradient uv =ᵐ[volume.restrict (Ω : Set E)]
      (fun x ↦ W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x)) :
    Tendsto w atTop (𝓝 uv) := by
  obtain ⟨hv_a, hg_a⟩ := TauCeti.W1p.tendsto_iff_value_gradient.mp ha
  obtain ⟨hv_b, hg_b⟩ := TauCeti.W1p.tendsto_iff_value_gradient.mp hb
  have ht_val := tendsto_bounded_smul_lp hM hv_a ha_bdd hu_bdd hv_b
  have ht_g1 := tendsto_bounded_smul_lp hM hv_a ha_bdd hu_bdd hg_b
  have ht_g2 := tendsto_bounded_smul_lp hM hv_b hb_bdd hv_bdd hg_a
  refine TauCeti.W1p.tendsto_iff_value_gradient.mpr ⟨?_, ?_⟩
  · have hlim : (memLp_bounded_smul (W1p.value u) hu_bdd (W1p.value v)).toLp _ = W1p.value uv :=
      Lp.ext (by
        filter_upwards [(memLp_bounded_smul (W1p.value u) hu_bdd (W1p.value v)).coeFn_toLp,
          huv_val] with x h1 h2
        rw [h1, smul_eq_mul, h2])
    rw [← hlim]
    exact ht_val.congr fun n ↦ Lp.ext (by
      filter_upwards [
        (memLp_bounded_smul (W1p.value (a n)) (ha_bdd n) (W1p.value (b n))).coeFn_toLp,
        hw_val n] with x h1 h2
      rw [h1, smul_eq_mul, h2])
  · have hlim : (memLp_bounded_smul (W1p.value u) hu_bdd (W1p.gradient v)).toLp _ +
        (memLp_bounded_smul (W1p.value v) hv_bdd (W1p.gradient u)).toLp _ = W1p.gradient uv :=
      Lp.ext (by
        filter_upwards [
          Lp.coeFn_add ((memLp_bounded_smul (W1p.value u) hu_bdd (W1p.gradient v)).toLp _)
            ((memLp_bounded_smul (W1p.value v) hv_bdd (W1p.gradient u)).toLp _),
          (memLp_bounded_smul (W1p.value u) hu_bdd (W1p.gradient v)).coeFn_toLp,
          (memLp_bounded_smul (W1p.value v) hv_bdd (W1p.gradient u)).coeFn_toLp, huv_grad]
          with x hadd h1 h2 h3
        rw [hadd, Pi.add_apply, h1, h2, h3])
    rw [← hlim]
    exact (ht_g1.add ht_g2).congr fun n ↦ Lp.ext (by
      filter_upwards [
        Lp.coeFn_add ((memLp_bounded_smul (W1p.value (a n)) (ha_bdd n) (W1p.gradient (b n))).toLp _)
          ((memLp_bounded_smul (W1p.value (b n)) (hb_bdd n) (W1p.gradient (a n))).toLp _),
        (memLp_bounded_smul (W1p.value (a n)) (ha_bdd n) (W1p.gradient (b n))).coeFn_toLp,
        (memLp_bounded_smul (W1p.value (b n)) (hb_bdd n) (W1p.gradient (a n))).coeFn_toLp,
        hw_grad n] with x hadd h1 h2 h3
      rw [hadd, Pi.add_apply, h1, h2, h3])

/-- Bounded products of functions in `h1Tilde Ω` remain in `h1Tilde Ω`. -/
theorem mul_mem_h1Tilde {Ω : Opens E} {u v uv : W1p volume Ω 2}
    (hu : u ∈ h1Tilde Ω) (hv : v ∈ h1Tilde Ω)
    (hb : ∃ M : ℝ, (∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value u x| ≤ M) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value v x| ≤ M))
    (huv : W1p.value uv =ᵐ[volume.restrict (Ω : Set E)]
      (fun x ↦ W1p.value u x * W1p.value v x)) :
    uv ∈ h1Tilde Ω := by
  obtain ⟨M₀, huM₀, hvM₀⟩ := hb
  let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have huM := huM₀.mono fun _ hx ↦ hx.trans (le_max_left M₀ 0)
  have hvM := hvM₀.mono fun _ hx ↦ hx.trans (le_max_left M₀ 0)
  obtain ⟨a₀, ha₀_mem, ha₀_tend⟩ := mem_closure_iff_seq_limit.mp (mem_h1Tilde_iff.mp hu)
  obtain ⟨b₀, hb₀_mem, hb₀_tend⟩ := mem_closure_iff_seq_limit.mp (mem_h1Tilde_iff.mp hv)
  let cl (z : W1p volume Ω 2) := TauCeti.W1p.clamp (by norm_num) (neg_nonpos.mpr hM) hM z
  have hb_cl (z : W1p volume Ω 2) : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value (cl z) x| ≤ M :=
    (TauCeti.W1p.value_clamp_ae (by norm_num) (neg_nonpos.mpr hM) hM z).mono fun x hx ↦ by
      rw [hx]; exact abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have h_self {z : W1p volume Ω 2} (hz : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value z x| ≤ M) :
      cl z = z := TauCeti.W1p.ext_value (Lp.ext (by
    filter_upwards [TauCeti.W1p.value_clamp_ae (by norm_num) (neg_nonpos.mpr hM) hM z, hz]
      with _ hx hMx
    rw [hx, max_eq_left (neg_le_of_abs_le hMx), min_eq_left (le_of_abs_le hMx)]))
  choose w hw_val hw_grad using fun n ↦
    exists_w12_mul_of_bounded (cl (a₀ n)) (cl (b₀ n)) ⟨M, hb_cl (a₀ n), hb_cl (b₀ n)⟩
  have hw_mem (n : ℕ) : w n ∈ h1ContCompact Ω := by
    refine ⟨contCompactRep Ω ⟨cl (a₀ n), clamp_mem_h1ContCompact _ _ (ha₀_mem n)⟩ *
      contCompactRep Ω ⟨cl (b₀ n), clamp_mem_h1ContCompact _ _ (hb₀_mem n)⟩, ?_⟩
    filter_upwards [hw_val n,
      contCompactRep_ae Ω ⟨cl (a₀ n), clamp_mem_h1ContCompact _ _ (ha₀_mem n)⟩,
      contCompactRep_ae Ω ⟨cl (b₀ n), clamp_mem_h1ContCompact _ _ (hb₀_mem n)⟩,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 hxΩ
    have hx := subset_closure hxΩ
    rw [h1, h2, h3, extend_val_apply _ hx, extend_val_apply _ hx, extend_val_apply _ hx,
      CompactlySupportedContinuousMap.mul_apply]
  obtain ⟨uv', huv'_val, huv'_grad⟩ := exists_w12_mul_of_bounded u v ⟨M, huM, hvM⟩
  rw [TauCeti.W1p.ext_value (Lp.ext (huv.trans huv'_val.symm))]
  exact (h1Tilde Ω).isClosed.mem_of_tendsto
    (tendsto_mul_w12_of_bounded hM
      (h_self huM ▸ ((TauCeti.W1p.continuous_clamp (by norm_num) (neg_nonpos.mpr hM) hM).tendsto
        u).comp ha₀_tend)
      (h_self hvM ▸ ((TauCeti.W1p.continuous_clamp (by norm_num) (neg_nonpos.mpr hM) hM).tendsto
        v).comp hb₀_tend)
      (fun n ↦ hb_cl (a₀ n)) (fun n ↦ hb_cl (b₀ n)) huM hvM hw_val hw_grad huv'_val huv'_grad)
    (Eventually.of_forall fun n ↦ h1ContCompact_le_h1Tilde Ω (hw_mem n))

end H1Tilde

section Capacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The absolute `(1, 2)`-capacity of a subset `A ⊆ E`, measured in `W^{1,2}(E)`. -/
def absCap (A : Set E) : ℝ≥0∞ :=
  ⨅ (u : W1p volume (⊤ : Opens E) 2)
    (_ : ∃ O : Set E, IsOpen O ∧ A ⊆ O ∧ ∀ᵐ x ∂volume.restrict O, 1 ≤ W1p.value u x),
    ENNReal.ofReal ‖u‖

/-- Definitional formula for `Analysis.absCap`. -/
theorem absCap_def (A : Set E) :
    absCap A = ⨅ (u : W1p volume (⊤ : Opens E) 2)
      (_ : ∃ O : Set E, IsOpen O ∧ A ⊆ O ∧ ∀ᵐ x ∂volume.restrict O, 1 ≤ W1p.value u x),
      ENNReal.ofReal ‖u‖ := by rfl

/-- The relative `(1, 2)`-capacity of `A ⊆ E` with respect to an open set `Ω ⊆ E`. -/
def relCap (Ω : Opens E) (A : Set E) : ℝ≥0∞ :=
  ⨅ (u : h1Tilde Ω)
    (_ : ∃ O : Set E, IsOpen O ∧ A ⊆ O ∧
      ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ O), 1 ≤ W1p.value (u : W1p volume Ω 2) x),
    ENNReal.ofReal ‖(u : W1p volume Ω 2)‖

/-- Definitional formula for `Analysis.relCap`. -/
theorem relCap_def (Ω : Opens E) (A : Set E) :
    relCap Ω A = ⨅ (u : h1Tilde Ω)
      (_ : ∃ O : Set E, IsOpen O ∧ A ⊆ O ∧
        ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ O), 1 ≤ W1p.value (u : W1p volume Ω 2) x),
      ENNReal.ofReal ‖(u : W1p volume Ω 2)‖ := by rfl

private def capSub {Ω : Opens E} (S : ClosedSubmodule ℝ (W1p volume Ω 2)) (A : Set E) : ℝ≥0∞ :=
  ⨅ (u : S) (_ : ∃ O : Set E, IsOpen O ∧ A ⊆ O ∧
      ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ O), 1 ≤ W1p.value (u : W1p volume Ω 2) x),
    ENNReal.ofReal ‖(u : W1p volume Ω 2)‖

private lemma absCap_eq_capSub (A : Set E) :
    absCap A = capSub (⊤ : ClosedSubmodule ℝ (W1p volume (⊤ : Opens E) 2)) A := by
  rw [absCap_def, capSub]
  refine le_antisymm
    (le_iInf₂ fun u ⟨O, hO, hAO, hae⟩ ↦ iInf₂_le (u : W1p volume (⊤ : Opens E) 2)
      ⟨O, hO, hAO, by simpa only [Opens.coe_top, univ_inter] using hae⟩)
    (le_iInf₂ fun u ⟨O, hO, hAO, hae⟩ ↦ iInf₂_le (⟨u, trivial⟩ :
      (⊤ : ClosedSubmodule ℝ (W1p volume (⊤ : Opens E) 2)))
      ⟨O, hO, hAO, by simpa only [Opens.coe_top, univ_inter] using hae⟩)

private lemma capSub_empty {Ω : Opens E} (S : ClosedSubmodule ℝ (W1p volume Ω 2)) :
    capSub S (∅ : Set E) = 0 :=
  le_antisymm ((iInf₂_le (0 : S) ⟨∅, isOpen_empty, Subset.rfl, by simp⟩).trans_eq (by simp))
    zero_le

private lemma capSub_mono {Ω : Opens E} (S : ClosedSubmodule ℝ (W1p volume Ω 2))
    {A B : Set E} (hAB : A ⊆ B) : capSub S A ≤ capSub S B :=
  le_iInf₂ fun u ⟨O, hO, hBO, hae⟩ ↦ iInf₂_le u ⟨O, hO, hAB.trans hBO, hae⟩

private lemma lp_coeFn_finset_sum {Ω : Opens E} (N : ℕ)
    (f : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⇑(∑ n ∈ Finset.range N, f n) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ ∑ n ∈ Finset.range N, f n x := by
  induction N with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))] with x hx
    rw [Finset.range_zero, Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range N, f n) (f N), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_range_succ]

private lemma capSub_iUnion_le {Ω : Opens E} (S : ClosedSubmodule ℝ (W1p volume Ω 2))
    (hpos : ∀ {u : W1p volume Ω 2}, u ∈ S → TauCeti.W1p.posPart (by norm_num) u ∈ S)
    (A : ℕ → Set E) : capSub S (⋃ n, A n) ≤ ∑' n, capSub S (A n) := by
  by_cases htop : ∑' n, capSub S (A n) = ⊤
  · simp [htop]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hterm_ne (n : ℕ) : capSub S (A n) ≠ ⊤ :=
    ne_top_of_le_ne_top htop (le_tsum (fun k ↦ capSub S (A k)) n)
  have hex (n : ℕ) : ∃ u : S, ∃ O : Set E, IsOpen O ∧ A n ⊆ O ∧
      (∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ O), 1 ≤ W1p.value (u : W1p volume Ω 2) x) ∧
      ENNReal.ofReal ‖(u : W1p volume Ω 2)‖ <
        capSub S (A n) + (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
    have hlt := ENNReal.lt_add_right (hterm_ne n) (mul_ne_zero (ENNReal.coe_ne_zero.mpr hε.ne')
      (pow_ne_zero (n + 1) (by simp : (2⁻¹ : ℝ≥0∞) ≠ 0)))
    obtain ⟨u, hu⟩ := iInf_lt_iff.mp hlt; obtain ⟨⟨O, hO, hAO, hae⟩, hlt'⟩ := iInf_lt_iff.mp hu
    exact ⟨u, O, hO, hAO, hae, hlt'⟩
  choose u₀ O hO hAO hae hlt using hex
  let v : ℕ → S := fun n ↦
    ⟨TauCeti.W1p.posPart (by norm_num) (u₀ n : W1p volume Ω 2), hpos (u₀ n).2⟩
  have hv_ae (n : ℕ) : ⇑(W1p.value (v n : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (W1p.value (u₀ n : W1p volume Ω 2) x) 0 :=
    TauCeti.W1p.value_posPart (by norm_num) (u₀ n : W1p volume Ω 2) ▸
      Lp.coeFn_posPart (W1p.value (u₀ n : W1p volume Ω 2))
  have hv_ge_one (n : ℕ) : ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ O n),
      1 ≤ W1p.value (v n : W1p volume Ω 2) x := by
    filter_upwards [hae n, (hv_ae n).filter_mono
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))] with _ h1 h2
    exact h2 ▸ h1.trans (le_max_left _ _)
  have hbound_real (n : ℕ) : ‖(v n : W1p volume Ω 2)‖ ≤
      (capSub S (A n)).toReal + (ε : ℝ) * (2⁻¹ : ℝ) ^ (n + 1) := by
    have hne : capSub S (A n) + (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hterm_ne n,
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top (by simp))⟩
    have h2 := ENNReal.toReal_mono hne
      ((ENNReal.ofReal_le_ofReal (norm_posPart_w12_le _)).trans (hlt n).le)
    rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_add (hterm_ne n)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top (by simp))),
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_pow] at h2
    simpa using h2
  have hsum_eps : Summable fun n ↦ (ε : ℝ) * (2⁻¹ : ℝ) ^ (n + 1) :=
    (hasSum_geometric_two' (ε : ℝ)).summable.congr fun n ↦ by
      rw [div_eq_mul_inv, div_eq_mul_inv, pow_succ', inv_pow]; ring
  have hsum_norm : Summable fun n ↦ ‖(v n : W1p volume Ω 2)‖ :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (v n : W1p volume Ω 2)) hbound_real
      ((ENNReal.summable_toReal htop).add hsum_eps)
  let w₀ : W1p volume Ω 2 := ∑' n, (v n : W1p volume Ω 2)
  have hw₀_mem : w₀ ∈ S := S.isClosed.mem_of_tendsto hsum_norm.of_norm.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ S.sum_mem fun n _ ↦ (v n).2)
  let pSum : ℕ → W1p volume Ω 2 := fun N ↦ ∑ n ∈ Finset.range N, (v n : W1p volume Ω 2)
  have hpsum_tend : Tendsto (fun N ↦ W1p.value (pSum N)) atTop (𝓝 (W1p.value w₀)) := by
    have ht := ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto
      w₀).comp hsum_norm.of_norm.hasSum.tendsto_sum_nat
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using ht
  obtain ⟨φ, hφ_strict, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_sub_nhds_zero_iff.mpr hpsum_tend)).exists_seq_tendsto_ae
  have hv_nn (n : ℕ) : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ W1p.value (v n : W1p volume Ω 2) x :=
    (hv_ae n).mono fun _ hx ↦ by rw [hx]; exact le_max_right _ _
  have hw_ge (m : ℕ) : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.value (v m : W1p volume Ω 2) x ≤ W1p.value w₀ x := by
    have hval_sum (N : ℕ) : W1p.value (pSum N) =
        ∑ n ∈ Finset.range N, W1p.value (v n : W1p volume Ω 2) := by
      simp only [pSum, ← TauCeti.W1p.valueL_apply, map_sum]
    filter_upwards [hφ_ae, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E)), ae_all_iff.mpr hv_nn,
      ae_all_iff.mpr fun k ↦ Lp.coeFn_sub (W1p.value (pSum (φ k))) (W1p.value w₀),
      ae_all_iff.mpr fun k ↦ lp_coeFn_finset_sum (φ k)
        (fun n ↦ W1p.value (v n : W1p volume Ω 2))] with x hx hz hnn hsub hsum
    rw [hz, Pi.zero_apply] at hx
    refine ge_of_tendsto (tendsto_sub_nhds_zero_iff.mp (hx.congr fun k ↦ by rw [hsub k]; rfl)) ?_
    filter_upwards [eventually_gt_atTop m] with k hkm
    rw [hval_sum (φ k), hsum k]
    exact Finset.single_le_sum (f := fun n ↦ W1p.value (v n : W1p volume Ω 2) x)
      (fun n _ ↦ hnn n) (Finset.mem_range.mpr (hkm.trans_le (hφ_strict.id_le k)))
  have hw_ge_union : ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ ⋃ n, O n), 1 ≤ W1p.value w₀ x := by
    rw [inter_iUnion, ae_restrict_iUnion_iff]; intro m
    filter_upwards [hv_ge_one m, (hw_ge m).filter_mono
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))] with _ h1 h2
    exact h1.trans h2
  have hw_norm : ‖w₀‖ ≤ (∑' n, (capSub S (A n)).toReal) + (ε : ℝ) := by
    calc ‖w₀‖ ≤ ∑' n, ‖(v n : W1p volume Ω 2)‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n, ((capSub S (A n)).toReal + (ε : ℝ) * (2⁻¹ : ℝ) ^ (n + 1)) :=
        hsum_norm.tsum_le_tsum hbound_real ((ENNReal.summable_toReal htop).add hsum_eps)
      _ = (∑' n, (capSub S (A n)).toReal) + ∑' n, (ε : ℝ) * (2⁻¹ : ℝ) ^ (n + 1) :=
        (ENNReal.summable_toReal htop).tsum_add hsum_eps
      _ = (∑' n, (capSub S (A n)).toReal) + (ε : ℝ) := by
        congr 1; exact (tsum_congr fun n ↦ by
          rw [div_eq_mul_inv, div_eq_mul_inv, pow_succ', inv_pow]; ring).trans
          (hasSum_geometric_two' (ε : ℝ)).tsum_eq
  refine (iInf₂_le (⟨w₀, hw₀_mem⟩ : S)
    ⟨⋃ n, O n, isOpen_iUnion hO, iUnion_mono hAO, hw_ge_union⟩).trans ?_
  calc ENNReal.ofReal ‖w₀‖
      ≤ ENNReal.ofReal ((∑' n, (capSub S (A n)).toReal) + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal hw_norm
    _ = ENNReal.ofReal (∑' n, (capSub S (A n)).toReal) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg) ε.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
    _ = (∑' n, capSub S (A n)) + (ε : ℝ≥0∞) := by
        rw [← ENNReal.tsum_toReal_eq hterm_ne, ENNReal.ofReal_toReal htop]

private lemma capSub_union_le {Ω : Opens E} (S : ClosedSubmodule ℝ (W1p volume Ω 2))
    (hpos : ∀ {u : W1p volume Ω 2}, u ∈ S → TauCeti.W1p.posPart (by norm_num) u ∈ S)
    (A B : Set E) : capSub S (A ∪ B) ≤ capSub S A + capSub S B := by
  let f : ℕ → Set E | 0 => A | 1 => B | _ + 2 => ∅
  have hu : A ∪ B = ⋃ n, f n := by
    ext x; simp only [mem_union, mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun hA ↦ ⟨0, hA⟩) (fun hB ↦ ⟨1, hB⟩),
      fun ⟨n, hn⟩ ↦ by rcases n with _ | _ | n <;> simp [f] at hn ⊢ <;> tauto⟩
  rw [hu]
  refine (capSub_iUnion_le S hpos f).trans_eq ?_
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [f]
  · intro b hb; rcases b with _ | _ | b <;> simp [f, capSub_empty] at hb ⊢

@[simp] theorem absCap_empty : absCap (∅ : Set E) = 0 := by
  rw [absCap_eq_capSub]; exact capSub_empty _

@[simp] theorem relCap_empty (Ω : Opens E) : relCap Ω (∅ : Set E) = 0 :=
  capSub_empty (h1Tilde Ω)

/-- Monotonicity of `Analysis.absCap`. -/
theorem absCap_mono {A B : Set E} (hAB : A ⊆ B) : absCap A ≤ absCap B := by
  rw [absCap_eq_capSub, absCap_eq_capSub]; exact capSub_mono _ hAB

/-- Monotonicity of `Analysis.relCap`. -/
theorem relCap_mono (Ω : Opens E) {A B : Set E} (hAB : A ⊆ B) : relCap Ω A ≤ relCap Ω B :=
  capSub_mono (h1Tilde Ω) hAB

/-- Relative capacity is bounded above by absolute capacity. -/
theorem relCap_le_absCap (Ω : Opens E) (A : Set E) : relCap Ω A ≤ absCap A := by
  rw [relCap_def, absCap_def]
  refine le_iInf₂ fun u ⟨O, hO, hAO, hae⟩ ↦ ?_
  let v : h1Tilde Ω := ⟨TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) u, restrictL_top_mem_h1Tilde Ω u⟩
  have hge : ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ O),
      1 ≤ W1p.value (v : W1p volume Ω 2) x := by
    filter_upwards [hae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)),
      (TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) u).filter_mono
        (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))] with _ hx1 hx2
    rwa [hx2]
  exact (iInf₂_le v ⟨O, hO, hAO, hge⟩).trans
    (ENNReal.ofReal_le_ofReal (TauCeti.W1p.norm_restrictL_le le_top u))

/-- Every bounded subset of `E` has finite absolute capacity. -/
theorem absCap_lt_top_of_isBounded {A : Set E} (hA : IsBounded A) : absCap A < ⊤ := by
  obtain ⟨ψ, hψ, _, hψ_one, hcpt, _⟩ :=
    hA.isCompact_closure.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ, hψ, hcpt, subset_univ _⟩
  let u : W1p volume (⊤ : Opens E) 2 := W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 φ
  have huae : ⇑(W1p.value u) =ᵐ[volume] φ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) φ
  have hge : ∀ᵐ x ∂volume.restrict (interior (ψ ⁻¹' {1})), 1 ≤ W1p.value u x := by
    filter_upwards [huae.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem isOpen_interior.measurableSet] with x hx hxO
    rw [hx]; exact (interior_subset hxO : ψ x = 1).ge
  rw [absCap_def]
  exact (iInf₂_le u ⟨interior (ψ ⁻¹' {1}), isOpen_interior, subset_closure.trans hψ_one,
    hge⟩).trans_lt ENNReal.ofReal_lt_top

/-- Every bounded subset of `E` has finite relative capacity. -/
theorem relCap_lt_top_of_isBounded (Ω : Opens E) {A : Set E} (hA : IsBounded A) :
    relCap Ω A < ⊤ :=
  (relCap_le_absCap Ω A).trans_lt (absCap_lt_top_of_isBounded hA)

/-- Countable subadditivity of `Analysis.absCap`. -/
theorem absCap_iUnion_le (A : ℕ → Set E) : absCap (⋃ n, A n) ≤ ∑' n, absCap (A n) := by
  simp_rw [absCap_eq_capSub]; exact capSub_iUnion_le _ (fun _ ↦ trivial) A

/-- Countable subadditivity of `Analysis.relCap`. -/
theorem relCap_iUnion_le (Ω : Opens E) (A : ℕ → Set E) :
    relCap Ω (⋃ n, A n) ≤ ∑' n, relCap Ω (A n) :=
  capSub_iUnion_le (h1Tilde Ω) posPart_mem_h1Tilde A

/-- Finite subadditivity of `Analysis.absCap`. -/
theorem absCap_union_le (A B : Set E) : absCap (A ∪ B) ≤ absCap A + absCap B := by
  simp_rw [absCap_eq_capSub]; exact capSub_union_le _ (fun _ ↦ trivial) A B

/-- Finite subadditivity of `Analysis.relCap`. -/
theorem relCap_union_le (Ω : Opens E) (A B : Set E) :
    relCap Ω (A ∪ B) ≤ relCap Ω A + relCap Ω B :=
  capSub_union_le (h1Tilde Ω) posPart_mem_h1Tilde A B

end Capacity

section PolarAndRQC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A subset `A ⊆ E` is polar if `absCap A = 0`. -/
def IsPolar (A : Set E) : Prop := absCap A = 0

/-- Definitional formula for `Analysis.IsPolar`. -/
theorem isPolar_def (A : Set E) : IsPolar A = (absCap A = 0) := by rfl

@[simp] theorem isPolar_iff {A : Set E} : IsPolar A ↔ absCap A = 0 := by rfl

/-- A subset `A ⊆ E` is relatively polar with respect to `Ω` if `relCap Ω A = 0`. -/
def IsRelPolar (Ω : Opens E) (A : Set E) : Prop := relCap Ω A = 0

/-- Definitional formula for `Analysis.IsRelPolar`. -/
theorem isRelPolar_def (Ω : Opens E) (A : Set E) : IsRelPolar Ω A = (relCap Ω A = 0) := by rfl

@[simp] theorem isRelPolar_iff {Ω : Opens E} {A : Set E} : IsRelPolar Ω A ↔ relCap Ω A = 0 := by
  rfl

/-- A predicate `P : E → Prop` holds relatively quasi-everywhere (r.q.e.) on `closure Ω` if the
exceptional set `{x ∈ closure Ω | ¬ P x}` is relatively polar. -/
def RelQuasiEverywhere (Ω : Opens E) (P : E → Prop) : Prop :=
  IsRelPolar Ω {x ∈ closure (Ω : Set E) | ¬ P x}

/-- Definitional formula for `Analysis.RelQuasiEverywhere`. -/
theorem relQuasiEverywhere_def (Ω : Opens E) (P : E → Prop) :
    RelQuasiEverywhere Ω P = IsRelPolar Ω {x ∈ closure (Ω : Set E) | ¬ P x} := by rfl

@[simp] theorem relQuasiEverywhere_iff {Ω : Opens E} {P : E → Prop} :
    RelQuasiEverywhere Ω P ↔ relCap Ω {x ∈ closure (Ω : Set E) | ¬ P x} = 0 := by rfl

/-- A function `u : E → ℝ` is quasi-continuous if for every `ε > 0` there is an open set `G`
with `absCap G < ENNReal.ofReal ε` such that `u` is continuous on `Gᶜ`. -/
def IsQuasiContinuous (u : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : Set E, IsOpen G ∧ absCap G < ENNReal.ofReal ε ∧ ContinuousOn u Gᶜ

/-- Definitional formula for `Analysis.IsQuasiContinuous`. -/
theorem isQuasiContinuous_def (u : E → ℝ) :
    IsQuasiContinuous u =
      ∀ ε : ℝ, 0 < ε → ∃ G : Set E, IsOpen G ∧ absCap G < ENNReal.ofReal ε ∧ ContinuousOn u Gᶜ :=
  by rfl

@[simp] theorem isQuasiContinuous_iff {u : E → ℝ} :
    IsQuasiContinuous u ↔
      ∀ ε : ℝ, 0 < ε → ∃ G : Set E, IsOpen G ∧ absCap G < ENNReal.ofReal ε ∧ ContinuousOn u Gᶜ :=
  by rfl

/-- A function `u : E → ℝ` is relatively quasi-continuous (r.q.c.) on `closure Ω` if for every
`ε > 0` there is an open set `G` with `relCap Ω (G ∩ closure Ω) < ENNReal.ofReal ε` such that
`u` is continuous on `closure Ω \ G`. -/
def IsRelQuasiContinuous (Ω : Opens E) (u : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : Set E, IsOpen G ∧
    relCap Ω (G ∩ closure (Ω : Set E)) < ENNReal.ofReal ε ∧
    ContinuousOn u (closure (Ω : Set E) \ G)

/-- Definitional formula for `Analysis.IsRelQuasiContinuous`. -/
theorem isRelQuasiContinuous_def (Ω : Opens E) (u : E → ℝ) :
    IsRelQuasiContinuous Ω u =
      ∀ ε : ℝ, 0 < ε → ∃ G : Set E, IsOpen G ∧
        relCap Ω (G ∩ closure (Ω : Set E)) < ENNReal.ofReal ε ∧
        ContinuousOn u (closure (Ω : Set E) \ G) := by rfl

@[simp] theorem isRelQuasiContinuous_iff {Ω : Opens E} {u : E → ℝ} :
    IsRelQuasiContinuous Ω u ↔
      ∀ ε : ℝ, 0 < ε → ∃ G : Set E, IsOpen G ∧
        relCap Ω (G ∩ closure (Ω : Set E)) < ENNReal.ofReal ε ∧
        ContinuousOn u (closure (Ω : Set E) \ G) := by rfl

/-- Witness extraction from a strict upper bound on `relCap Ω A`. -/
theorem exists_admissible_of_relCap_lt {Ω : Opens E} {A : Set E} {r : ℝ}
    (h : relCap Ω A < ENNReal.ofReal r) :
    ∃ (u : h1Tilde Ω) (O : Set E), IsOpen O ∧ A ⊆ O ∧
      (∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ O), 1 ≤ W1p.value (u : W1p volume Ω 2) x) ∧
      ENNReal.ofReal ‖(u : W1p volume Ω 2)‖ < ENNReal.ofReal r := by
  rw [relCap_def] at h; obtain ⟨u, hu⟩ := iInf_lt_iff.mp h
  obtain ⟨⟨O, hO, hAO, hae⟩, hnorm⟩ := iInf_lt_iff.mp hu; exact ⟨u, O, hO, hAO, hae, hnorm⟩

/-- Subsets of relatively polar sets are relatively polar. -/
theorem isRelPolar_mono {Ω : Opens E} {A B : Set E} (hAB : A ⊆ B) (hB : IsRelPolar Ω B) :
    IsRelPolar Ω A := le_antisymm ((relCap_mono Ω hAB).trans_eq hB) zero_le

/-- Binary unions of relatively polar sets are relatively polar. -/
theorem isRelPolar_union {Ω : Opens E} {A B : Set E}
    (hA : IsRelPolar Ω A) (hB : IsRelPolar Ω B) : IsRelPolar Ω (A ∪ B) :=
  le_antisymm
    ((relCap_union_le Ω A B).trans_eq (by simp [isRelPolar_iff.mp hA, isRelPolar_iff.mp hB]))
    zero_le

/-- Countable unions of relatively polar sets are relatively polar. -/
theorem isRelPolar_iUnion {Ω : Opens E} {A : ℕ → Set E}
    (hA : ∀ n, IsRelPolar Ω (A n)) : IsRelPolar Ω (⋃ n, A n) :=
  le_antisymm ((relCap_iUnion_le Ω A).trans_eq (by simp [isRelPolar_iff.mp (hA _)])) zero_le

/-- Conjunction of two r.q.e. predicates holds r.q.e. -/
theorem relQuasiEverywhere_and {Ω : Opens E} {P Q : E → Prop}
    (hP : RelQuasiEverywhere Ω P) (hQ : RelQuasiEverywhere Ω Q) :
    RelQuasiEverywhere Ω (fun x ↦ P x ∧ Q x) := by
  refine isRelPolar_mono ?_ (isRelPolar_union hP hQ)
  rintro x ⟨hx, hnot⟩
  by_cases hPx : P x
  · exact Or.inr ⟨hx, fun hQx ↦ hnot ⟨hPx, hQx⟩⟩
  · exact Or.inl ⟨hx, hPx⟩

/-- Countable conjunction of r.q.e. predicates holds r.q.e. -/
theorem relQuasiEverywhere_forall_nat {Ω : Opens E} {P : ℕ → E → Prop}
    (hP : ∀ n, RelQuasiEverywhere Ω (P n)) :
    RelQuasiEverywhere Ω (fun x ↦ ∀ n, P n x) := by
  refine isRelPolar_mono ?_ (isRelPolar_iUnion hP)
  rintro x ⟨hx, hnot⟩; push Not at hnot; obtain ⟨n, hn⟩ := hnot; exact mem_iUnion.mpr ⟨n, hx, hn⟩

/-- Monotonicity of `RelQuasiEverywhere` under pointwise implication on `closure Ω`. -/
theorem relQuasiEverywhere_mono {Ω : Opens E} {P Q : E → Prop}
    (hPQ : ∀ x ∈ closure (Ω : Set E), P x → Q x) (hP : RelQuasiEverywhere Ω P) :
    RelQuasiEverywhere Ω Q := by
  refine isRelPolar_mono ?_ hP
  rintro x ⟨hx, hnQ⟩; exact ⟨hx, fun hPx ↦ hnQ (hPQ x hx hPx)⟩

private lemma isPolar_of_isRelPolar_of_isCompact_subset {Ω : Opens E} {K B : Set E}
    (hK : IsCompact K) (hKO : K ⊆ (Ω : Set E)) (hBK : B ⊆ K) (hB : IsRelPolar Ω B) :
    IsPolar B := by
  obtain ⟨ψ, M, hψ, _, hψ_one, hψ_cpt, hψ_ts, hM0, hψM_all, hgradψM_all⟩ :=
    hK.exists_contDiff_cutoff_with_bounds Ω.isOpen hKO
  let C : ℝ := 2 * M + 1; have hC : 0 < C := by linarith
  rw [isPolar_iff, absCap_def]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  obtain ⟨u, O, hO, hBO, hae, hlt'⟩ := exists_admissible_of_relCap_lt
    ((isRelPolar_iff.mp hB).trans_lt (ENNReal.ofReal_pos.mpr (div_pos (NNReal.coe_pos.mpr hε) hC)))
  let v : W1p volume Ω 2 := TauCeti.W1p.contDiffSMul ψ hψ hM0
    (fun x _ ↦ hψM_all x) (fun x _ ↦ hgradψM_all x) (u : W1p volume Ω 2)
  have hv_mem : v ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by norm_num) hψ hM0
      (fun x _ ↦ hψM_all x) (fun x _ ↦ hgradψM_all x) hψ_cpt hψ_ts _
  let w : W1p volume (⊤ : Opens E) 2 := W1p0.extendByZeroL (le_top : Ω ≤ ⊤) ⟨v, hv_mem⟩
  let O' : Set E := (Ω : Set E) ∩ O ∩ interior (ψ ⁻¹' {1})
  have hO' : IsOpen O' := (Ω.isOpen.inter hO).inter isOpen_interior
  have hge : ∀ᵐ x ∂volume.restrict O', 1 ≤ W1p.value w x := by
    filter_upwards [(TauCeti.W1p.value_extendByZeroL_contDiffSMul_ae (le_top : Ω ≤ ⊤) hψ hM0
        (fun x _ ↦ hψM_all x) (fun x _ ↦ hgradψM_all x) (u : W1p volume Ω 2) hv_mem).filter_mono
        (ae_mono (Measure.restrict_mono (subset_univ O') le_rfl)),
      hae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
      ae_restrict_mem hO'.measurableSet] with _ h1 h2 hxO'
    rwa [h1, indicator_of_mem hxO'.1.1, (interior_subset hxO'.2 : ψ _ = 1), one_mul]
  refine (iInf₂_le w ⟨O', hO', fun _ hxB ↦ ⟨⟨hKO (hBK hxB), hBO hxB⟩, hψ_one (hBK hxB)⟩, hge⟩).trans
    ?_
  have hunorm : ‖(u : W1p volume Ω 2)‖ ≤ (ε : ℝ) / C := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hlt'.le
    rwa [ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (div_nonneg ε.coe_nonneg hC.le)] at h2
  have hwnorm : ‖w‖ ≤ (ε : ℝ) := by
    change ‖(W1p0.extendByZeroL (le_top : Ω ≤ ⊤) ⟨v, hv_mem⟩ : W1p0 volume ⊤ 2)‖ ≤ (ε : ℝ)
    rw [W1p0.norm_extendByZeroL]
    calc ‖v‖ ≤ 2 * M * ‖(u : W1p volume Ω 2)‖ :=
          TauCeti.W1p.norm_contDiffSMul_le hψ hM0 (fun x _ ↦ hψM_all x) (fun x _ ↦ hgradψM_all x) _
      _ ≤ C * ((ε : ℝ) / C) := mul_le_mul (by linarith) hunorm (norm_nonneg _) hC.le
      _ = (ε : ℝ) := mul_div_cancel₀ _ hC.ne'
  exact (ENNReal.ofReal_le_ofReal hwnorm).trans_eq ENNReal.ofReal_coe_nnreal

/-- Inside `Ω`, polarity and relative polarity coincide. -/
theorem isPolar_iff_isRelPolar_of_subset {Ω : Opens E} {A : Set E} (hA : A ⊆ (Ω : Set E)) :
    IsPolar A ↔ IsRelPolar Ω A := by
  refine ⟨fun h ↦ le_antisymm ((relCap_le_absCap Ω A).trans_eq h) zero_le, fun h ↦ ?_⟩
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let K : CompactExhaustion Ω := CompactExhaustion.choice Ω
  have hcov : A = ⋃ n, (A ∩ (Subtype.val '' (K n : Set Ω))) := by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun hxA ↦ ⟨K.find ⟨x, hA hxA⟩, hxA, hA hxA, K.mem_find _⟩, fun ⟨_, hxA, _⟩ ↦ hxA⟩
  rw [isPolar_iff, hcov]
  refine le_antisymm ((absCap_iUnion_le _).trans_eq ?_) zero_le
  rw [tsum_eq_zero_iff]
  exact fun n ↦ isPolar_of_isRelPolar_of_isCompact_subset
    ((K.isCompact n).image continuous_subtype_val) (Subtype.coe_image_subset _ _)
    inter_subset_right (isRelPolar_mono inter_subset_left h)

/-- Every quasi-continuous function on `E` is relatively quasi-continuous on `closure Ω`. -/
theorem isRelQuasiContinuous_of_isQuasiContinuous (Ω : Opens E) {u : E → ℝ}
    (hu : IsQuasiContinuous u) : IsRelQuasiContinuous Ω u := fun ε hε ↦ by
  obtain ⟨G, hG, hcap, hcont⟩ := hu ε hε
  exact ⟨G, hG, (relCap_mono Ω inter_subset_left).trans_lt
    ((relCap_le_absCap Ω G).trans_lt hcap), hcont.mono fun _ hx ↦ hx.2⟩

/-- Constant functions are relatively quasi-continuous. -/
theorem IsRelQuasiContinuous.const (Ω : Opens E) (c : ℝ) :
    IsRelQuasiContinuous Ω (fun _ ↦ c) := fun ε hε ↦
  ⟨∅, isOpen_empty, by simpa using ENNReal.ofReal_pos.mpr hε, continuousOn_const⟩

/-- Sum of two relatively quasi-continuous functions is relatively quasi-continuous. -/
theorem IsRelQuasiContinuous.add {Ω : Opens E} {u v : E → ℝ}
    (hu : IsRelQuasiContinuous Ω u) (hv : IsRelQuasiContinuous Ω v) :
    IsRelQuasiContinuous Ω (fun x ↦ u x + v x) := fun ε hε ↦ by
  obtain ⟨G₁, hG₁, hc₁, hcont₁⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨G₂, hG₂, hc₂, hcont₂⟩ := hv (ε / 2) (half_pos hε)
  refine ⟨G₁ ∪ G₂, hG₁.union hG₂, ?_,
    (hcont₁.mono (sdiff_subset_sdiff_right subset_union_left)).add
      (hcont₂.mono (sdiff_subset_sdiff_right subset_union_right))⟩
  have hsub : (G₁ ∪ G₂) ∩ closure (Ω : Set E) ⊆
      (G₁ ∩ closure (Ω : Set E)) ∪ (G₂ ∩ closure (Ω : Set E)) := by
    rintro x ⟨h1 | h2, hcl⟩; exacts [Or.inl ⟨h1, hcl⟩, Or.inr ⟨h2, hcl⟩]
  calc relCap Ω ((G₁ ∪ G₂) ∩ closure (Ω : Set E))
      ≤ relCap Ω (G₁ ∩ closure (Ω : Set E)) + relCap Ω (G₂ ∩ closure (Ω : Set E)) :=
        (relCap_mono Ω hsub).trans (relCap_union_le Ω _ _)
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hc₁ hc₂
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Scalar multiple of a relatively quasi-continuous function is relatively quasi-continuous. -/
theorem IsRelQuasiContinuous.smul {Ω : Opens E} (c : ℝ) {u : E → ℝ}
    (hu : IsRelQuasiContinuous Ω u) : IsRelQuasiContinuous Ω (fun x ↦ c * u x) := fun ε hε ↦ by
  obtain ⟨G, hG, hcap, hcont⟩ := hu ε hε; exact ⟨G, hG, hcap, continuousOn_const.mul hcont⟩

/-- Negation of a relatively quasi-continuous function is relatively quasi-continuous. -/
theorem IsRelQuasiContinuous.neg {Ω : Opens E} {u : E → ℝ} (hu : IsRelQuasiContinuous Ω u) :
    IsRelQuasiContinuous Ω (fun x ↦ -u x) := by simpa only [neg_one_mul] using hu.smul (-1)

/-- Difference of two relatively quasi-continuous functions is relatively quasi-continuous. -/
theorem IsRelQuasiContinuous.sub {Ω : Opens E} {u v : E → ℝ}
    (hu : IsRelQuasiContinuous Ω u) (hv : IsRelQuasiContinuous Ω v) :
    IsRelQuasiContinuous Ω (fun x ↦ u x - v x) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Absolute value of a relatively quasi-continuous function is relatively quasi-continuous. -/
theorem IsRelQuasiContinuous.abs {Ω : Opens E} {u : E → ℝ} (hu : IsRelQuasiContinuous Ω u) :
    IsRelQuasiContinuous Ω (fun x ↦ |u x|) := fun ε hε ↦ by
  obtain ⟨G, hG, hcap, hcont⟩ := hu ε hε; exact ⟨G, hG, hcap, hcont.abs⟩

/-- Two-sided clamping of a relatively quasi-continuous function is relatively quasi-continuous. -/
theorem IsRelQuasiContinuous.clamp {Ω : Opens E} (a b : ℝ) {u : E → ℝ}
    (hu : IsRelQuasiContinuous Ω u) :
    IsRelQuasiContinuous Ω (fun x ↦ min (max (u x) a) b) := fun ε hε ↦ by
  obtain ⟨G, hG, hcap, hcont⟩ := hu ε hε
  exact ⟨G, hG, hcap,
    ((continuous_id.max continuous_const).min continuous_const).continuousOn.comp hcont
      (mapsTo_univ _ _)⟩

/-- Chebyshev-type capacity inequality for relatively quasi-continuous functions. -/
theorem relCap_abs_gt_le_of_isRelQuasiContinuous {Ω : Opens E} {u : W1p volume Ω 2}
    (hu : u ∈ h1Tilde Ω) {u_tilde : E → ℝ} (hqr : IsRelQuasiContinuous Ω u_tilde)
    (hae : ⇑(W1p.value u) =ᵐ[volume.restrict (Ω : Set E)] u_tilde) {t : ℝ} (ht : 0 < t) :
    relCap Ω {x ∈ closure (Ω : Set E) | t < |u_tilde x|} ≤ ENNReal.ofReal (‖u‖ / t) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨G, _, hcapG, hcont⟩ := hqr (ε : ℝ) (NNReal.coe_pos.mpr hε)
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp
    (isOpen_lt (f := fun _ : ↥(closure (Ω : Set E) \ G) ↦ t) continuous_const hcont.abs.domRestrict)
  obtain ⟨g, O_G, hO_G, hGO_G, haeG, hgnorm⟩ := exists_admissible_of_relCap_lt hcapG
  let w : W1p volume Ω 2 := t⁻¹ • TauCeti.W1p.abs (by norm_num) u
  let z : h1Tilde Ω := ⟨TauCeti.W1p.posPart (by norm_num) w +
      TauCeti.W1p.posPart (by norm_num) (g : W1p volume Ω 2),
    (h1Tilde Ω).add_mem (posPart_mem_h1Tilde ((h1Tilde Ω).smul_mem t⁻¹ (abs_mem_h1Tilde hu)))
      (posPart_mem_h1Tilde g.2)⟩
  have hsub_open : {x ∈ closure (Ω : Set E) | t < |u_tilde x|} ⊆ U ∪ O_G := by
    rintro x ⟨hxcl, htx⟩
    by_cases hxG : x ∈ G
    · exact Or.inr (hGO_G ⟨hxG, hxcl⟩)
    · have hmem : (⟨x, hxcl, hxG⟩ : ↥(closure (Ω : Set E) \ G)) ∈ Subtype.val ⁻¹' U := by
        rw [hUeq]; exact htx
      exact Or.inl hmem
  have hge_z : ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ (U ∪ O_G)),
      1 ≤ W1p.value (z : W1p volume Ω 2) x := by
    have hmono := ae_mono (Measure.restrict_mono (s := (Ω : Set E) ∩ (U ∪ O_G))
      (s' := (Ω : Set E)) inter_subset_left (le_rfl : (volume : Measure E) ≤ volume))
    have hG_all : ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ (U ∪ O_G)),
        x ∈ (Ω : Set E) ∩ O_G → 1 ≤ W1p.value (g : W1p volume Ω 2) x :=
      ae_restrict_of_ae ((ae_restrict_iff' (Ω.isOpen.inter hO_G).measurableSet).mp haeG)
    filter_upwards [hae.filter_mono hmono,
      (TauCeti.W1p.value_add_ae (TauCeti.W1p.posPart (by norm_num) w)
        (TauCeti.W1p.posPart (by norm_num) (g : W1p volume Ω 2))).filter_mono hmono,
      ((TauCeti.W1p.value_posPart (by norm_num) w).symm ▸
        Lp.coeFn_posPart (W1p.value w)).filter_mono hmono,
      ((TauCeti.W1p.value_posPart (by norm_num) (g : W1p volume Ω 2)).symm ▸
        Lp.coeFn_posPart (W1p.value (g : W1p volume Ω 2))).filter_mono hmono,
      (TauCeti.W1p.value_smul_ae t⁻¹ (TauCeti.W1p.abs (by norm_num) u)).filter_mono hmono,
      (TauCeti.W1p.value_abs_ae (by norm_num) u).filter_mono hmono,
      hG_all, ae_restrict_mem (Ω.isOpen.inter (hU.union hO_G)).measurableSet]
      with x hutilde hadd hp2 hg2 hsmul habs hG1 hxUO
    have hz_eq : W1p.value (z : W1p volume Ω 2) x =
        max (t⁻¹ * |u_tilde x|) 0 + max (W1p.value (g : W1p volume Ω 2) x) 0 := by
      change W1p.value (TauCeti.W1p.posPart (by norm_num) w +
        TauCeti.W1p.posPart (by norm_num) (g : W1p volume Ω 2)) x = _
      rw [hadd, Pi.add_apply, hp2, hg2, hsmul, Pi.smul_apply, habs, hutilde, smul_eq_mul]
    rw [hz_eq]
    rcases hxUO.2 with hxU | hxOG
    · by_cases hxG : x ∈ G
      · have h1 := hG1 ⟨hxUO.1, hGO_G ⟨hxG, subset_closure hxUO.1⟩⟩
        have h2 := le_max_right (t⁻¹ * |u_tilde x|) 0
        have h3 := le_max_left (W1p.value (g : W1p volume Ω 2) x) 0; linarith
      · have hmem : (⟨x, subset_closure hxUO.1, hxG⟩ : ↥(closure (Ω : Set E) \ G)) ∈
            Subtype.val ⁻¹' U := hxU
        rw [hUeq] at hmem
        have h1 : 1 ≤ t⁻¹ * |u_tilde x| := by rw [inv_mul_eq_div, one_le_div ht]; exact hmem.le
        have h2 := le_max_left (t⁻¹ * |u_tilde x|) 0
        have h3 := le_max_right (W1p.value (g : W1p volume Ω 2) x) 0; linarith
    · have h1 := hG1 ⟨hxUO.1, hxOG⟩
      have h2 := le_max_right (t⁻¹ * |u_tilde x|) 0
      have h3 := le_max_left (W1p.value (g : W1p volume Ω 2) x) 0; linarith
  have hw_norm : ‖w‖ = ‖u‖ / t := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      TauCeti.W1p.norm_abs (by norm_num) u, inv_mul_eq_div]
  have hg_norm : ‖(g : W1p volume Ω 2)‖ ≤ (ε : ℝ) := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hgnorm.le
    rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal ε.coe_nonneg] at h2
  have hznorm : ‖(z : W1p volume Ω 2)‖ ≤ ‖u‖ / t + (ε : ℝ) :=
    (norm_add_le _ _).trans
      (add_le_add ((norm_posPart_w12_le w).trans_eq hw_norm)
        ((norm_posPart_w12_le _).trans hg_norm))
  rw [relCap_def]
  refine (iInf₂_le z ⟨U ∪ O_G, hU.union hO_G, hsub_open, hge_z⟩).trans ?_
  calc ENNReal.ofReal ‖(z : W1p volume Ω 2)‖
      ≤ ENNReal.ofReal (‖u‖ / t + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hznorm
    _ = ENNReal.ofReal (‖u‖ / t) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (div_nonneg (norm_nonneg _) ht.le) ε.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]

end PolarAndRQC

end Analysis

end
