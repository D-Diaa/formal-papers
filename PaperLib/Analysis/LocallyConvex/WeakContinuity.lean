module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weakly Continuous Maps and Weak Arzelà–Ascoli Compactness

This module develops the general theory of weakly continuous maps
$C^0_w(K; E) = C(K, \mathrm{WeakSpace}\,\mathbb{K}\,E)$ from a topological space $K$ into a
normed or locally convex topological vector space $E$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
(and general topological semirings/fields where applicable).

## Main declarations

* `WeakContinuity.WeakContinuousMap`, `WeakContinuity.weakEval`,
  `WeakContinuity.ofWeakContinuous`, `WeakContinuity.WeakContinuousMap.ext`: the space
  $C^0_w(K; E)$ and its evaluation and constructor API.
* `WeakContinuity.continuous_toWeakSpace_comp_iff`,
  `WeakContinuity.continuousOn_toWeakSpace_comp_iff`: characterization of weak continuity via
  continuity after composition with every continuous linear functional $\varphi \in E^*$.
* `WeakContinuity.isBounded_range_weakEval`,
  `WeakContinuity.exists_norm_weakEval_le_of_compactSpace`,
  `WeakContinuity.exists_norm_le_on_Icc`: uniform norm boundedness of weakly continuous maps on
  compact domains (including compact intervals $[a, b] \subseteq \mathbb{R}$) via the uniform
  boundedness principle.
* `WeakContinuity.norm_le_liminf_of_tendsto_toWeakSpace`,
  `WeakContinuity.norm_le_liminf_of_tendsto_toWeakSpace_seq`,
  `WeakContinuity.norm_le_norm_of_tendsto_toWeakSpace`: weak lower semicontinuity of the norm
  for general filters with eventual norm bounds and for sequences via Hahn–Banach.
* `WeakContinuity.compCLM`, `WeakContinuity.ofContinuousMap`: pushforward by continuous linear
  operators and the canonical embedding $C(K, E) \to C^0_w(K; E)$.
* `WeakContinuity.equicontinuous_toWeakSpace_iff`,
  `WeakContinuity.uniformEquicontinuous_toWeakSpace_iff`: weak equicontinuity with respect to the
  right uniformity on `WeakSpace 𝕜 E` characterized via equicontinuity under every dual
  functional.
* `WeakContinuity.exists_subseq_weakContinuousMap_of_isCompact_closure`,
  `WeakContinuity.exists_subseq_weakContinuousMap_of_isCompact`,
  `WeakContinuity.exists_subseq_weakContinuousMap_of_reflexive`: weak Arzelà–Ascoli sequential
  compactness for weakly equicontinuous families taking values in a weakly compact (or bounded
  in a reflexive space) set over a compact separable domain, yielding uniform convergence of
  $\varphi \circ u_{\sigma(n)}$ for every $\varphi \in E^*$ and pointwise weak convergence.
* `WeakContinuity.exists_nonconstant_weakContinuousMap_Icc_lp_two`,
  `WeakContinuity.tendsto_toWeakSpace_lp_single_two`,
  `WeakContinuity.exists_tendsto_toWeakSpace_norm_lt_liminf`,
  `WeakContinuity.exists_equicontinuous_weakContinuousMap_subseq_not_tendsto_norm`: non-vacuity
  and sharpness witnesses on $\ell^2(\mathbb{N}; \mathbb{R})$.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2011, Chapter 3.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998, §§2.5–2.8.
* H. H. Schaefer, *Topological Vector Spaces*, Springer, 1966.
-/

public section

noncomputable section

open Bornology Filter Function Metric Set Topology

namespace WeakContinuity

/-! ### 1. The space of weakly continuous maps `C^0_w(K; E)` -/

/-- The space `C^0_w(K; E)` of weakly continuous maps from `K` into `E`, represented as
continuous maps into `WeakSpace 𝕜 E`. -/
abbrev WeakContinuousMap (K 𝕜 E : Type*) [TopologicalSpace K]
    [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] : Type _ :=
  C(K, WeakSpace 𝕜 E)

section Basic

variable {K 𝕜 E : Type*} [TopologicalSpace K]
  [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Evaluation of a weakly continuous map `f : WeakContinuousMap K 𝕜 E` as a point in `E`. -/
@[expose]
def weakEval (f : WeakContinuousMap K 𝕜 E) (t : K) : E :=
  (toWeakSpace 𝕜 E).symm (f t)

/-- Definitional characterization of `weakEval`. -/
theorem weakEval_def (f : WeakContinuousMap K 𝕜 E) :
    weakEval f = fun t ↦ (toWeakSpace 𝕜 E).symm (f t) :=
  rfl

/-- Evaluation of a weakly continuous map in `E` equals applying `(toWeakSpace 𝕜 E).symm`. -/
@[simp, grind =]
theorem weakEval_apply (f : WeakContinuousMap K 𝕜 E) (t : K) :
    weakEval f t = (toWeakSpace 𝕜 E).symm (f t) :=
  rfl

/-- Applying `toWeakSpace 𝕜 E` to `weakEval f t` recovers `f t`. -/
theorem toWeakSpace_weakEval (f : WeakContinuousMap K 𝕜 E) (t : K) :
    toWeakSpace 𝕜 E (weakEval f t) = f t :=
  (toWeakSpace 𝕜 E).apply_symm_apply (f t)

/-- Construct a weakly continuous map from `f : K → E` that is continuous into `WeakSpace 𝕜 E`. -/
@[expose]
def ofWeakContinuous (f : K → E) (hf : Continuous fun t ↦ toWeakSpace 𝕜 E (f t)) :
    WeakContinuousMap K 𝕜 E :=
  ⟨fun t ↦ toWeakSpace 𝕜 E (f t), hf⟩

/-- Definitional characterization of `ofWeakContinuous`. -/
theorem ofWeakContinuous_def (f : K → E)
    (hf : Continuous fun t ↦ toWeakSpace 𝕜 E (f t)) :
    ofWeakContinuous f hf = ⟨fun t ↦ toWeakSpace 𝕜 E (f t), hf⟩ :=
  rfl

/-- Pointwise value of `ofWeakContinuous f hf` in `WeakSpace 𝕜 E`. -/
@[simp, grind =]
theorem ofWeakContinuous_apply (f : K → E)
    (hf : Continuous fun t ↦ toWeakSpace 𝕜 E (f t)) (t : K) :
    ofWeakContinuous f hf t = toWeakSpace 𝕜 E (f t) :=
  rfl

/-- Pointwise value of `weakEval (ofWeakContinuous f hf) t` in `E`. -/
theorem weakEval_ofWeakContinuous (f : K → E)
    (hf : Continuous fun t ↦ toWeakSpace 𝕜 E (f t)) (t : K) :
    weakEval (ofWeakContinuous f hf) t = f t :=
  (toWeakSpace 𝕜 E).symm_apply_apply (f t)

/-- Extensionality for `WeakContinuousMap` via `weakEval`. -/
theorem WeakContinuousMap.ext {f g : WeakContinuousMap K 𝕜 E}
    (h : ∀ t, weakEval f t = weakEval g t) : f = g := by
  ext t
  exact (toWeakSpace 𝕜 E).symm.injective (h t)

/-- Extensionality equivalence for `WeakContinuousMap` via `weakEval`. -/
theorem WeakContinuousMap.ext_iff {f g : WeakContinuousMap K 𝕜 E} :
    f = g ↔ ∀ t, weakEval f t = weakEval g t :=
  ⟨fun h t ↦ by rw [h], WeakContinuousMap.ext⟩

/-! ### 2. Scalar-functional characterization of weak continuity -/

/-- A map `f : K → E` is continuous into `WeakSpace 𝕜 E` if and only if `t ↦ φ (f t)` is
continuous for every continuous linear functional `φ : StrongDual 𝕜 E`. -/
theorem continuous_toWeakSpace_comp_iff {f : K → E} :
    Continuous (fun t : K ↦ toWeakSpace 𝕜 E (f t)) ↔
      ∀ φ : StrongDual 𝕜 E, Continuous fun t : K ↦ φ (f t) :=
  ⟨fun h φ ↦ (WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip φ).comp h,
    fun h ↦ WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 E).flip h⟩

/-- A map `f : K → E` is weakly continuous on a subset `s ⊆ K` if and only if `t ↦ φ (f t)` is
continuous on `s` for every continuous linear functional `φ : StrongDual 𝕜 E`. -/
theorem continuousOn_toWeakSpace_comp_iff {s : Set K} {f : K → E} :
    ContinuousOn (fun t : K ↦ toWeakSpace 𝕜 E (f t)) s ↔
      ∀ φ : StrongDual 𝕜 E, ContinuousOn (fun t : K ↦ φ (f t)) s := by
  simp only [continuousOn_iff_continuous_domRestrict]
  exact continuous_toWeakSpace_comp_iff

/-- For `f : WeakContinuousMap K 𝕜 E` and `φ : StrongDual 𝕜 E`, `t ↦ φ (weakEval f t)` is
continuous on `K`. -/
theorem continuous_dual_comp_weakEval (f : WeakContinuousMap K 𝕜 E) (φ : StrongDual 𝕜 E) :
    Continuous fun t : K ↦ φ (weakEval f t) :=
  continuous_toWeakSpace_comp_iff.mp (by
    simpa only [toWeakSpace_weakEval] using f.continuous) φ

/-- Construct a weakly continuous map from scalar continuity against every
`φ : StrongDual 𝕜 E`. -/
@[expose]
def ofDualContinuous (f : K → E)
    (hf : ∀ φ : StrongDual 𝕜 E, Continuous fun t : K ↦ φ (f t)) :
    WeakContinuousMap K 𝕜 E :=
  ofWeakContinuous f (continuous_toWeakSpace_comp_iff.mpr hf)

/-- Definitional characterization of `ofDualContinuous`. -/
theorem ofDualContinuous_def (f : K → E)
    (hf : ∀ φ : StrongDual 𝕜 E, Continuous fun t : K ↦ φ (f t)) :
    ofDualContinuous f hf = ofWeakContinuous f (continuous_toWeakSpace_comp_iff.mpr hf) :=
  rfl

/-- Pointwise value of `ofDualContinuous f hf` in `WeakSpace 𝕜 E`. -/
@[simp, grind =]
theorem ofDualContinuous_apply (f : K → E)
    (hf : ∀ φ : StrongDual 𝕜 E, Continuous fun t : K ↦ φ (f t)) (t : K) :
    ofDualContinuous f hf t = toWeakSpace 𝕜 E (f t) :=
  rfl

/-- Pointwise value of `weakEval (ofDualContinuous f hf) t` in `E`. -/
theorem weakEval_ofDualContinuous (f : K → E)
    (hf : ∀ φ : StrongDual 𝕜 E, Continuous fun t : K ↦ φ (f t)) (t : K) :
    weakEval (ofDualContinuous f hf) t = f t :=
  weakEval_ofWeakContinuous f _ t

end Basic

/-! ### 3. Norm boundedness on compact domains -/

section Boundedness

variable {K 𝕜 E : Type*} [TopologicalSpace K] [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The image of a compact subset `s ⊆ K` under `weakEval f` is norm bounded in `E`. -/
theorem isBounded_image_weakEval_of_isCompact (f : WeakContinuousMap K 𝕜 E) {s : Set K}
    (hs : IsCompact s) : Bornology.IsBounded (weakEval f '' s) := by
  have hcomp : IsCompact (f '' s) := hs.image f.continuous
  have hpre : weakEval f '' s ⊆ toWeakSpace 𝕜 E ⁻¹' (f '' s) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht, (toWeakSpace_weakEval f t).symm⟩
  exact hcomp.isBounded_toWeakSpace_preimage.subset hpre

/-- The range of a weakly continuous map on a compact space is norm bounded in `E`. -/
theorem isBounded_range_weakEval [CompactSpace K] (f : WeakContinuousMap K 𝕜 E) :
    Bornology.IsBounded (range (weakEval f)) := by
  simpa only [image_univ] using isBounded_image_weakEval_of_isCompact f isCompact_univ

/-- Every weakly continuous map on a compact space admits a uniform norm bound. -/
theorem exists_norm_weakEval_le_of_compactSpace [CompactSpace K]
    (f : WeakContinuousMap K 𝕜 E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : K, ‖weakEval f t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_weakEval f)
  exact ⟨max C 0, le_max_right C 0, fun t ↦ (hC _ (mem_range_self t)).trans (le_max_left C 0)⟩

/-- A map weakly continuous on a compact subset `s ⊆ K` has norm-bounded image on `s`. -/
theorem isBounded_image_of_continuousOn_toWeakSpace {f : K → E} {s : Set K}
    (hs : IsCompact s) (hf : ContinuousOn (fun t ↦ toWeakSpace 𝕜 E (f t)) s) :
    Bornology.IsBounded (f '' s) := by
  have hcomp : IsCompact ((fun t ↦ toWeakSpace 𝕜 E (f t)) '' s) := hs.image_of_continuousOn hf
  have hpre : f '' s ⊆ toWeakSpace 𝕜 E ⁻¹' ((fun t ↦ toWeakSpace 𝕜 E (f t)) '' s) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  exact hcomp.isBounded_toWeakSpace_preimage.subset hpre

/-- A map `f : ℝ → E` weakly continuous on a compact interval `Set.Icc a b` is norm bounded on
`Set.Icc a b`. -/
theorem exists_norm_le_on_Icc {a b : ℝ} {f : ℝ → E}
    (hf : ContinuousOn (fun t ↦ toWeakSpace 𝕜 E (f t)) (Set.Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_image_of_continuousOn_toWeakSpace isCompact_Icc hf)
  exact ⟨max C 0, le_max_right C 0, fun t ht ↦
    (hC _ (mem_image_of_mem f ht)).trans (le_max_left C 0)⟩

/-- Scalar-functional variant of `exists_norm_le_on_Icc`. -/
theorem exists_norm_le_on_Icc_of_forall_dual {a b : ℝ} {f : ℝ → E}
    (hf : ∀ φ : StrongDual 𝕜 E, ContinuousOn (fun t ↦ φ (f t)) (Set.Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ C :=
  exists_norm_le_on_Icc (continuousOn_toWeakSpace_comp_iff.mpr hf)

end Boundedness

/-! ### 4. Weak lower semicontinuity of the norm -/

section NormLowerSemicontinuous

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Weak lower semicontinuity of the norm** for an arbitrary filter `l` under the sharp
coboundedness condition ensuring `liminf` is well-behaved in `ℝ`. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace_of_isCobounded
    {ι : Type*} {l : Filter ι} {u : ι → E} {x : E}
    (hlim : Tendsto (fun i ↦ toWeakSpace 𝕜 E (u i)) l (𝓝 (toWeakSpace 𝕜 E x)))
    (hcobdd : l.IsCoboundedUnder (· ≥ ·) (fun i ↦ ‖u i‖)) :
    ‖x‖ ≤ liminf (fun i ↦ ‖u i‖) l := by
  obtain ⟨φ, hφ_norm, hφ_apply⟩ := exists_dual_vector'' 𝕜 x
  have hφ_lim : Tendsto (fun i ↦ ‖φ (u i)‖) l (𝓝 ‖x‖) := by
    have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) φ
    have h2 : ‖φ x‖ = ‖x‖ := by
      rw [hφ_apply, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
    exact h2 ▸ (continuous_norm.tendsto (φ x)).comp h1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ i in l, ‖x‖ - ε ≤ ‖u i‖ := by
    filter_upwards [hφ_lim (Ioi_mem_nhds (sub_lt_self ‖x‖ hε))] with i hi
    have hle : ‖φ (u i)‖ ≤ ‖u i‖ :=
      (φ.le_opNorm (u i)).trans (mul_le_of_le_one_left (norm_nonneg (u i)) hφ_norm)
    exact hi.le.trans hle
  linarith [le_liminf_of_le hcobdd hev]

/-- **Weak lower semicontinuity of the norm** for an arbitrary nontrivial filter `l` with an
eventual norm bound. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → E} {x : E}
    (hlim : Tendsto (fun i ↦ toWeakSpace 𝕜 E (u i)) l (𝓝 (toWeakSpace 𝕜 E x)))
    {C : ℝ} (hC : ∀ᶠ i in l, ‖u i‖ ≤ C) :
    ‖x‖ ≤ liminf (fun i ↦ ‖u i‖) l :=
  norm_le_liminf_of_tendsto_toWeakSpace_of_isCobounded hlim
    (IsCoboundedUnder.of_frequently_le hC.frequently)

/-- **Weak lower semicontinuity of the norm for sequences**: every weakly convergent sequence in
a seminormed space over `ℝ` or `ℂ` is automatically norm bounded, so no explicit norm bound is
needed. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace_seq {u : ℕ → E} {x : E}
    (hlim : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    ‖x‖ ≤ liminf (fun n ↦ ‖u n‖) atTop := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  exact norm_le_liminf_of_tendsto_toWeakSpace hlim
    (Eventually.of_forall fun n ↦ hC (u n) (mem_range_self n))

/-- A weak limit along a nontrivial filter inherits any eventual norm bound
`∀ᶠ i in l, ‖u i‖ ≤ C`. -/
theorem norm_le_norm_of_tendsto_toWeakSpace
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → E} {x : E}
    (hlim : Tendsto (fun i ↦ toWeakSpace 𝕜 E (u i)) l (𝓝 (toWeakSpace 𝕜 E x)))
    {C : ℝ} (hC : ∀ᶠ i in l, ‖u i‖ ≤ C) :
    ‖x‖ ≤ C := by
  obtain ⟨φ, hφ_norm, hφ_apply⟩ := exists_dual_vector'' 𝕜 x
  have hφ_lim : Tendsto (fun i ↦ ‖φ (u i)‖) l (𝓝 ‖x‖) := by
    have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) φ
    have h2 : ‖φ x‖ = ‖x‖ := by
      rw [hφ_apply, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
    exact h2 ▸ (continuous_norm.tendsto (φ x)).comp h1
  refine le_of_tendsto hφ_lim ?_
  filter_upwards [hC] with i hi
  exact (φ.le_opNorm (u i)).trans ((mul_le_of_le_one_left (norm_nonneg (u i)) hφ_norm).trans hi)

end NormLowerSemicontinuous

/-! ### 5. Continuous linear pushforward and strong-to-weak embedding -/

section Functorial

variable {K 𝕜 E F G : Type*} [TopologicalSpace K]
  [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G]

/-- Pushforward of a weakly continuous map `f : WeakContinuousMap K 𝕜 E` along a continuous
linear map `L : E →L[𝕜] F`. -/
@[expose]
def compCLM (L : E →L[𝕜] F) (f : WeakContinuousMap K 𝕜 E) : WeakContinuousMap K 𝕜 F :=
  ⟨fun t ↦ WeakSpace.map L (f t), (WeakSpace.map L).continuous.comp f.continuous⟩

/-- Definitional characterization of `compCLM`. -/
theorem compCLM_def (L : E →L[𝕜] F) (f : WeakContinuousMap K 𝕜 E) :
    compCLM L f = ⟨fun t ↦ WeakSpace.map L (f t),
      (WeakSpace.map L).continuous.comp f.continuous⟩ :=
  rfl

/-- Pointwise evaluation of `compCLM L f` in `WeakSpace 𝕜 F`. -/
@[simp, grind =]
theorem compCLM_apply (L : E →L[𝕜] F) (f : WeakContinuousMap K 𝕜 E) (t : K) :
    compCLM L f t = WeakSpace.map L (f t) :=
  rfl

/-- Pointwise evaluation of `weakEval (compCLM L f) t` in `F`. -/
theorem weakEval_compCLM (L : E →L[𝕜] F) (f : WeakContinuousMap K 𝕜 E) (t : K) :
    weakEval (compCLM L f) t = L (weakEval f t) :=
  rfl

/-- Pushing forward by the identity continuous linear map leaves `f` unchanged. -/
theorem compCLM_id (f : WeakContinuousMap K 𝕜 E) :
    compCLM (ContinuousLinearMap.id 𝕜 E) f = f := by
  ext t
  rfl

/-- Composition law for `compCLM`. -/
theorem compCLM_comp (L₂ : F →L[𝕜] G) (L₁ : E →L[𝕜] F) (f : WeakContinuousMap K 𝕜 E) :
    compCLM (L₂.comp L₁) f = compCLM L₂ (compCLM L₁ f) := by
  ext t
  rfl

/-- Canonical embedding of a norm-continuous (strongly continuous) map `C(K, E)` into
`WeakContinuousMap K 𝕜 E`. -/
@[expose]
def ofContinuousMap (f : C(K, E)) : WeakContinuousMap K 𝕜 E :=
  ⟨fun t ↦ toWeakSpace 𝕜 E (f t), (toWeakSpaceCLM 𝕜 E).continuous.comp f.continuous⟩

/-- Definitional characterization of `ofContinuousMap`. -/
theorem ofContinuousMap_def (f : C(K, E)) :
    ofContinuousMap (𝕜 := 𝕜) f =
      ⟨fun t ↦ toWeakSpace 𝕜 E (f t), (toWeakSpaceCLM 𝕜 E).continuous.comp f.continuous⟩ :=
  rfl

/-- Pointwise evaluation of `ofContinuousMap f` in `WeakSpace 𝕜 E`. -/
@[simp, grind =]
theorem ofContinuousMap_apply (f : C(K, E)) (t : K) :
    (ofContinuousMap (𝕜 := 𝕜) f) t = toWeakSpace 𝕜 E (f t) :=
  rfl

/-- Pointwise evaluation of `weakEval (ofContinuousMap f) t` in `E`. -/
theorem weakEval_ofContinuousMap (f : C(K, E)) (t : K) :
    weakEval (ofContinuousMap (𝕜 := 𝕜) f) t = f t :=
  rfl

/-- Compatibility of `compCLM` with `ofContinuousMap`. -/
theorem compCLM_ofContinuousMap (L : E →L[𝕜] F) (f : C(K, E)) :
    compCLM L (ofContinuousMap (𝕜 := 𝕜) f) =
      ofContinuousMap (𝕜 := 𝕜) ⟨fun t ↦ L (f t), L.continuous.comp f.continuous⟩ :=
  rfl

end Functorial

/-! ### 6. Weak equicontinuity and Arzelà–Ascoli sequential compactness -/

section Equicontinuity

/-- A seminorm evaluation `w ↦ φ ((toWeakSpace 𝕜 E).symm w)` is an isometry for the seminormed
group structure induced by the weak-topology seminorm associated to `φ`. -/
private lemma isUniformInducing_seminorm_dual {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (φ : StrongDual 𝕜 E) :
    let p := LinearMap.toSeminormFamily (topDualPairing 𝕜 E).flip
    @IsUniformInducing (WeakSpace 𝕜 E) 𝕜 (p φ).toSeminormedAddCommGroup.toUniformSpace _
      (fun w : WeakSpace 𝕜 E ↦ φ ((toWeakSpace 𝕜 E).symm w)) := by
  intro p
  let _ : SeminormedAddCommGroup (WeakSpace 𝕜 E) := (p φ).toSeminormedAddCommGroup
  refine Isometry.isUniformInducing ?_
  intro x y
  rw [edist_dist, edist_dist]
  congr 1
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (LinearMap.toSeminormFamily_apply
    (B := (topDualPairing 𝕜 E).flip) (x := x - y) (y := φ)).symm

/-- **Weak equicontinuity characterization**: with respect to the right uniformity on
`WeakSpace 𝕜 E`, a family `u : ι → K → E` is weakly equicontinuous if and only if
`t ↦ φ (u i t)` is equicontinuous for every `φ : StrongDual 𝕜 E`. -/
theorem equicontinuous_toWeakSpace_iff {ι K 𝕜 E : Type*} [TopologicalSpace K]
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {u : ι → K → E} :
    Equicontinuous (uα := IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 E))
        (fun i (t : K) ↦ toWeakSpace 𝕜 E (u i t)) ↔
      ∀ φ : StrongDual 𝕜 E, Equicontinuous (fun i (t : K) ↦ φ (u i t)) := by
  let p : SeminormFamily 𝕜 (WeakSpace 𝕜 E) (StrongDual 𝕜 E) :=
    LinearMap.toSeminormFamily (topDualPairing 𝕜 E).flip
  have hu_eq : IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 E) =
      ⨅ φ : StrongDual 𝕜 E, (p φ).toSeminormedAddCommGroup.toUniformSpace := by
    let uW : UniformSpace (WeakSpace 𝕜 E) :=
      IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 E)
    have hu : @IsUniformAddGroup (WeakSpace 𝕜 E) uW _ :=
      @isUniformAddGroup_of_addCommGroup (WeakSpace 𝕜 E) _ _ _
    have hp : WithSeminorms p := LinearMap.weakBilin_withSeminorms (topDualPairing 𝕜 E).flip
    exact (@SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf
      _ _ _ _ _ _ uW hu p).mp hp
  rw [hu_eq, equicontinuous_iInf_rng]
  refine forall_congr' fun φ ↦ ?_
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    IsUniformInducing.equicontinuous_iff
      (uα := (p φ).toSeminormedAddCommGroup.toUniformSpace)
      (isUniformInducing_seminorm_dual φ)
      (F := fun i (t : K) ↦ toWeakSpace 𝕜 E (u i t))

/-- **Uniform weak equicontinuity characterization**: for a uniform space `K`, a family
`u : ι → K → E` is uniformly weakly equicontinuous if and only if `t ↦ φ (u i t)` is uniformly
equicontinuous for every `φ : StrongDual 𝕜 E`. -/
theorem uniformEquicontinuous_toWeakSpace_iff {ι K 𝕜 E : Type*} [UniformSpace K]
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {u : ι → K → E} :
    UniformEquicontinuous (uα := IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 E))
        (fun i (t : K) ↦ toWeakSpace 𝕜 E (u i t)) ↔
      ∀ φ : StrongDual 𝕜 E, UniformEquicontinuous (fun i (t : K) ↦ φ (u i t)) := by
  let p : SeminormFamily 𝕜 (WeakSpace 𝕜 E) (StrongDual 𝕜 E) :=
    LinearMap.toSeminormFamily (topDualPairing 𝕜 E).flip
  have hu_eq : IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 E) =
      ⨅ φ : StrongDual 𝕜 E, (p φ).toSeminormedAddCommGroup.toUniformSpace := by
    let uW : UniformSpace (WeakSpace 𝕜 E) :=
      IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 E)
    have hu : @IsUniformAddGroup (WeakSpace 𝕜 E) uW _ :=
      @isUniformAddGroup_of_addCommGroup (WeakSpace 𝕜 E) _ _ _
    have hp : WithSeminorms p := LinearMap.weakBilin_withSeminorms (topDualPairing 𝕜 E).flip
    exact (@SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf
      _ _ _ _ _ _ uW hu p).mp hp
  rw [hu_eq, uniformEquicontinuous_iInf_rng]
  refine forall_congr' fun φ ↦ ?_
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    IsUniformInducing.uniformEquicontinuous_iff
      (uα := (p φ).toSeminormedAddCommGroup.toUniformSpace)
      (isUniformInducing_seminorm_dual φ)
      (F := fun i (t : K) ↦ toWeakSpace 𝕜 E (u i t))

end Equicontinuity

section ArzelaAscoli

variable {K 𝕜 E : Type*} [TopologicalSpace K] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Weak Arzelà–Ascoli theorem (relatively weakly compact range)**: on a compact separable
space `K`, if a sequence `u : ℕ → K → E` takes values in a set `B` with weakly compact closure
and is weakly equicontinuous (`Equicontinuous (fun n t ↦ φ (u n t))` for every
`φ : StrongDual 𝕜 E`), then there exist a strictly monotone `σ : ℕ → ℕ` and a weakly continuous
limit `g : WeakContinuousMap K 𝕜 E` with `∀ t, g t ∈ closure (toWeakSpace 𝕜 E '' B)` such that
`φ ∘ u (σ n)` converges uniformly on `K` to `φ ∘ weakEval g` for every `φ : StrongDual 𝕜 E`, and
`toWeakSpace 𝕜 E (u (σ n) t) → g t` for every `t : K`. -/
theorem exists_subseq_weakContinuousMap_of_isCompact_closure
    [TopologicalSpace.SeparableSpace K] [CompactSpace K] {B : Set E}
    (hB : IsCompact (closure (toWeakSpace 𝕜 E '' B))) {u : ℕ → K → E}
    (huB : ∀ n t, u n t ∈ B)
    (hequi : ∀ φ : StrongDual 𝕜 E, Equicontinuous (fun n (t : K) ↦ φ (u n t))) :
    ∃ (σ : ℕ → ℕ) (g : WeakContinuousMap K 𝕜 E),
      StrictMono σ ∧
      (∀ t : K, g t ∈ closure (toWeakSpace 𝕜 E '' B)) ∧
      (∀ φ : StrongDual 𝕜 E,
        TendstoUniformly (fun n (t : K) ↦ φ (u (σ n) t)) (fun t ↦ φ (weakEval g t)) atTop) ∧
      (∀ t : K, Tendsto (fun n ↦ toWeakSpace 𝕜 E (u (σ n) t)) atTop (𝓝 (g t))) := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · refine ⟨id, ofWeakContinuous (fun t ↦ IsEmpty.elim hK t) continuous_of_discreteTopology,
      strictMono_id, fun t ↦ IsEmpty.elim hK t, fun φ ↦ ?_, fun t ↦ IsEmpty.elim hK t⟩
    rw [tendstoUniformly_iff]
    exact fun _ _ ↦ Eventually.of_forall fun _ t ↦ IsEmpty.elim hK t
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
  have hD_ne : D.Nonempty := by
    by_contra hD_empty
    rw [not_nonempty_iff_eq_empty] at hD_empty
    have huniv : (univ : Set K) = ∅ := by
      simpa only [hD_empty, closure_empty] using hD_dense.closure_eq.symm
    exact univ_nonempty.ne_empty huniv
  obtain ⟨d, hd⟩ := hD_cnt.exists_eq_range hD_ne
  let M₀ : Set E := (toWeakSpace 𝕜 E).symm '' closure (toWeakSpace 𝕜 E '' B)
  have hM₀ : toWeakSpace 𝕜 E '' M₀ = closure (toWeakSpace 𝕜 E '' B) :=
    (toWeakSpace 𝕜 E).image_symm_image _
  have huM₀ : ∀ n t, u n t ∈ M₀ := fun n t ↦
    ⟨toWeakSpace 𝕜 E (u n t), subset_closure (mem_image_of_mem _ (huB n t)),
      (toWeakSpace 𝕜 E).symm_apply_apply _⟩
  let S : Set E := range fun p : ℕ × ℕ ↦ u p.1 (d p.2)
  let Y : Set E := closure (Submodule.span 𝕜 S : Set E)
  have hYsep : TopologicalSpace.IsSeparable Y := (countable_range _).isSeparable.span.closure
  have hYclosed : IsClosed (toWeakSpace 𝕜 E '' Y) := by
    let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    have _ : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
    have hconv : Convex ℝ (Submodule.span 𝕜 S : Set E) :=
      ((Submodule.span 𝕜 S).restrictScalars ℝ).convex
    rw [show Y = closure (Submodule.span 𝕜 S : Set E) from rfl, hconv.toWeakSpace_closure 𝕜]
    exact isClosed_closure
  let L : Set (WeakSpace 𝕜 E) := toWeakSpace 𝕜 E '' (M₀ ∩ Y)
  have hL_compact : IsCompact L := by
    rw [show L = toWeakSpace 𝕜 E '' (M₀ ∩ Y) from rfl,
      image_inter (toWeakSpace 𝕜 E).injective, hM₀]
    exact hB.inter_right hYclosed
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL_compact
  have : TopologicalSpace.MetrizableSpace L :=
    TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact
      (hYsep.mono inter_subset_right) hL_compact
  have hudL : ∀ n k, toWeakSpace 𝕜 E (u n (d k)) ∈ L := fun n k ↦
    ⟨u n (d k), ⟨huM₀ n (d k), subset_closure (Submodule.subset_span ⟨(n, k), rfl⟩)⟩, rfl⟩
  let seq : ℕ → (ℕ → L) := fun n k ↦ ⟨toWeakSpace 𝕜 E (u n (d k)), hudL n k⟩
  obtain ⟨a, σ, hσ, ha⟩ := SeqCompactSpace.tendsto_subseq seq
  have hdense_lim : ∀ k : ℕ,
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u (σ n) (d k))) atTop (𝓝 ((a k : L) : WeakSpace 𝕜 E)) :=
    fun k ↦ ((continuous_subtype_val.tendsto (a k)).comp ((continuous_apply k).tendsto a)).comp ha
  have hpt_lim : ∀ t : K, ∃ x ∈ M₀,
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u (σ n) t)) atTop (𝓝 (toWeakSpace 𝕜 E x)) := by
    intro t
    have hcauchy : ∀ φ : StrongDual 𝕜 E, CauchySeq (fun n ↦ φ (u (σ n) t)) := by
      intro φ
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hU_mem : ∀ᶠ s in 𝓝 t, ∀ n : ℕ, dist (φ (u n t)) (φ (u n s)) < ε / 3 := by
        simpa only [mem_ofPred_eq] using
          (hequi φ t) _ (Metric.dist_mem_uniformity (by positivity : 0 < ε / 3))
      obtain ⟨s, hsU, hsD⟩ :=
        mem_closure_iff_nhds.mp (hD_dense t) _ hU_mem
      have hs_range : s ∈ range d := hd ▸ hsD
      obtain ⟨k, rfl⟩ := hs_range
      have hk_lim : Tendsto (fun n ↦ φ (u (σ n) (d k))) atTop
          (𝓝 (φ ((toWeakSpace 𝕜 E).symm ((a k : L) : WeakSpace 𝕜 E)))) :=
        ((WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip φ).tendsto _).comp (hdense_lim k)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hk_lim.cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 : dist (φ (u (σ m) t)) (φ (u (σ m) (d k))) < ε / 3 := hsU (σ m)
      have h2 : dist (φ (u (σ m) (d k))) (φ (u (σ n) (d k))) < ε / 3 := hN m hm n hn
      have h3 : dist (φ (u (σ n) (d k))) (φ (u (σ n) t)) < ε / 3 := by
        rw [dist_comm]
        exact hsU (σ n)
      linarith [dist_triangle4 (φ (u (σ m) t)) (φ (u (σ m) (d k)))
        (φ (u (σ n) (d k))) (φ (u (σ n) t))]
    obtain ⟨w, hw, τ, hτ, hw_lim⟩ :=
      (TauCeti.isSeqCompact_toWeakSpace_of_isCompact (hM₀ ▸ hB))
        (fun n ↦ mem_image_of_mem _ (huM₀ (σ n) t))
    obtain ⟨x, hxM₀, rfl⟩ := hw
    refine ⟨x, hxM₀, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ ?_⟩
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (hcauchy φ)
    have hsub₁ : Tendsto (fun m ↦ φ (u (σ (τ m)) t)) atTop (𝓝 c) :=
      hc.comp hτ.tendsto_atTop
    have hsub₂ : Tendsto (fun m ↦ φ (u (σ (τ m)) t)) atTop (𝓝 (φ x)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim) φ
    have hcx : c = φ x := tendsto_nhds_unique hsub₁ hsub₂
    rwa [← hcx]
  choose gFun hgM₀ hg_lim using hpt_lim
  have hg_dual_cont : ∀ φ : StrongDual 𝕜 E, Continuous fun t : K ↦ φ (gFun t) := by
    intro φ
    have hpt_φ : Tendsto (fun n (t : K) ↦ φ (u (σ n) t)) atTop (𝓝 (fun t ↦ φ (gFun t))) :=
      tendsto_pi_nhds.mpr fun t ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hg_lim t)) φ
    exact hpt_φ.continuous_of_equicontinuous ((hequi φ).comp σ)
  let g : WeakContinuousMap K 𝕜 E :=
    ofWeakContinuous gFun (continuous_toWeakSpace_comp_iff.mpr hg_dual_cont)
  refine ⟨σ, g, hσ, fun t ↦ ?_, fun φ ↦ ?_, fun t ↦ hg_lim t⟩
  · change toWeakSpace 𝕜 E (gFun t) ∈ closure (toWeakSpace 𝕜 E '' B)
    rw [← hM₀]
    exact mem_image_of_mem _ (hgM₀ t)
  · have hpt_φ : Tendsto (fun n (t : K) ↦ φ (u (σ n) t)) atTop
        (𝓝 (fun t ↦ φ (weakEval g t))) :=
      tendsto_pi_nhds.mpr fun t ↦ by
        simpa only [g, weakEval_ofWeakContinuous] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hg_lim t)) φ
    have hequi_σ : Equicontinuous (fun n (t : K) ↦ φ (u (σ n) t)) := (hequi φ).comp σ
    exact UniformFun.tendsto_iff_tendstoUniformly.mp
      ((hequi_σ.tendsto_uniformFun_iff_pi atTop (fun t ↦ φ (weakEval g t))).mpr hpt_φ)

/-- **Weak Arzelà–Ascoli theorem (weakly compact range)**: on a compact separable space `K`, if
`u : ℕ → K → E` takes values in a weakly compact set `B` (`IsCompact (toWeakSpace 𝕜 E '' B)`) and
is weakly equicontinuous, then there exist a strictly monotone `σ : ℕ → ℕ` and
`g : WeakContinuousMap K 𝕜 E` with `∀ t, weakEval g t ∈ B` such that `φ ∘ u (σ n)` converges
uniformly on `K` to `φ ∘ weakEval g` for every `φ : StrongDual 𝕜 E`, and
`toWeakSpace 𝕜 E (u (σ n) t) → g t` pointwise weakly. -/
theorem exists_subseq_weakContinuousMap_of_isCompact
    [TopologicalSpace.SeparableSpace K] [CompactSpace K] {B : Set E}
    (hB : IsCompact (toWeakSpace 𝕜 E '' B)) {u : ℕ → K → E}
    (huB : ∀ n t, u n t ∈ B)
    (hequi : ∀ φ : StrongDual 𝕜 E, Equicontinuous (fun n (t : K) ↦ φ (u n t))) :
    ∃ (σ : ℕ → ℕ) (g : WeakContinuousMap K 𝕜 E),
      StrictMono σ ∧
      (∀ t : K, weakEval g t ∈ B) ∧
      (∀ φ : StrongDual 𝕜 E,
        TendstoUniformly (fun n (t : K) ↦ φ (u (σ n) t)) (fun t ↦ φ (weakEval g t)) atTop) ∧
      (∀ t : K, Tendsto (fun n ↦ toWeakSpace 𝕜 E (u (σ n) t)) atTop (𝓝 (g t))) := by
  have hB_closed : IsClosed (toWeakSpace 𝕜 E '' B) := hB.isClosed
  have hB' : IsCompact (closure (toWeakSpace 𝕜 E '' B)) := by
    rwa [hB_closed.closure_eq]
  obtain ⟨σ, g, hσ, hgB, hunif, hpt⟩ :=
    exists_subseq_weakContinuousMap_of_isCompact_closure hB' huB hequi
  refine ⟨σ, g, hσ, fun t ↦ ?_, hunif, hpt⟩
  have hmem : toWeakSpace 𝕜 E (weakEval g t) ∈ toWeakSpace 𝕜 E '' B := by
    simpa only [toWeakSpace_weakEval, hB_closed.closure_eq] using hgB t
  obtain ⟨x, hx, hxeq⟩ := hmem
  rwa [(toWeakSpace 𝕜 E).injective hxeq] at hx

/-- **Weak Arzelà–Ascoli theorem in reflexive normed spaces**: on a compact separable space `K`,
every uniformly norm-bounded, weakly equicontinuous sequence `u : ℕ → K → E` in a reflexive space
has a subsequence `u ∘ σ` converging pointwise weakly (and uniformly under every
`φ : StrongDual 𝕜 E`) to a weakly continuous map `g : WeakContinuousMap K 𝕜 E` obeying the same
norm bound `‖weakEval g t‖ ≤ R`. -/
theorem exists_subseq_weakContinuousMap_of_reflexive
    [TopologicalSpace.SeparableSpace K] [CompactSpace K]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    {R : ℝ} {u : ℕ → K → E} (huR : ∀ n t, ‖u n t‖ ≤ R)
    (hequi : ∀ φ : StrongDual 𝕜 E, Equicontinuous (fun n (t : K) ↦ φ (u n t))) :
    ∃ (σ : ℕ → ℕ) (g : WeakContinuousMap K 𝕜 E),
      StrictMono σ ∧
      (∀ t : K, ‖weakEval g t‖ ≤ R) ∧
      (∀ φ : StrongDual 𝕜 E,
        TendstoUniformly (fun n (t : K) ↦ φ (u (σ n) t)) (fun t ↦ φ (weakEval g t)) atTop) ∧
      (∀ t : K, Tendsto (fun n ↦ toWeakSpace 𝕜 E (u (σ n) t)) atTop (𝓝 (g t))) := by
  have hball : IsCompact (toWeakSpace 𝕜 E '' closedBall (0 : E) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hE 0 R
  have huB : ∀ n t, u n t ∈ closedBall (0 : E) R := fun n t ↦
    mem_closedBall_zero_iff.mpr (huR n t)
  obtain ⟨σ, g, hσ, hgB, hunif, hpt⟩ :=
    exists_subseq_weakContinuousMap_of_isCompact hball huB hequi
  exact ⟨σ, g, hσ, fun t ↦ mem_closedBall_zero_iff.mp (hgB t), hunif, hpt⟩

end ArzelaAscoli

/-! ### 7. Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness: there exists a non-constant weakly continuous path on `[0, 1]` taking
values in the infinite-dimensional Hilbert sequence space `ℓ²(ℕ; ℝ)`. -/
theorem exists_nonconstant_weakContinuousMap_Icc_lp_two :
    ∃ f : WeakContinuousMap (Set.Icc (0 : ℝ) 1) ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      weakEval f ⟨0, left_mem_Icc.mpr zero_le_one⟩ ≠
        weakEval f ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let c : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨fun t ↦ (t : ℝ) • e₀, continuous_subtype_val.smul continuous_const⟩
  refine ⟨ofContinuousMap (𝕜 := ℝ) c, fun h ↦ ?_⟩
  have h0 : weakEval (ofContinuousMap (𝕜 := ℝ) c) ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    rw [weakEval_ofContinuousMap]
    simp [c]
  have h1 : weakEval (ofContinuousMap (𝕜 := ℝ) c) ⟨1, right_mem_Icc.mpr zero_le_one⟩ = e₀ := by
    rw [weakEval_ofContinuousMap]
    simp [c]
  rw [h0, h1] at h
  have hnorm : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  rw [← h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The standard unit basis vectors `e_n = lp.single 2 n (1 : ℝ)` in `ℓ²(ℕ; ℝ)` converge weakly
to `0`. -/
theorem tendsto_toWeakSpace_lp_single_two :
    Tendsto (fun n : ℕ ↦
        toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro φ
  let g : ℕ → ℝ := fun n ↦ φ (lp.single 2 n (1 : ℝ))
  have hsum : Summable (fun n : ℕ ↦ g n ^ 2) := by
    refine summable_of_sum_le (c := ‖φ‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    set z : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ n ∈ s, lp.single 2 n (g n)
    have hnorm : ‖z‖ ^ 2 = ∑ n ∈ s, g n ^ 2 := by
      have hr : ‖z‖ ^ (2 : ℝ) = ∑ n ∈ s, ‖g n‖ ^ (2 : ℝ) := by
        simpa only [z, ENNReal.toReal_ofNat] using
          lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) g s
      rw [← Real.rpow_two, hr]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hfz : ∑ n ∈ s, g n ^ 2 = φ z := by
      simp only [z, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [sq, ← smul_eq_mul, ← φ.map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
    have hle : ∑ n ∈ s, g n ^ 2 ≤ ‖φ‖ * ‖z‖ :=
      hfz.trans_le ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using φ.le_opNorm z))
    nlinarith [sq_nonneg (‖φ‖ - ‖z‖), norm_nonneg φ, norm_nonneg z]
  have habs0 : Tendsto (fun n : ℕ ↦ |g n|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  have hf0 : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs0)
  simpa only [g, map_zero] using hf0

/-- **Sharpness of weak lower semicontinuity of the norm**: in `ℓ²(ℕ; ℝ)`, the unit basis
vectors `e_n = lp.single 2 n 1` converge weakly to `0`, yet `‖e_n‖ = 1` for every `n`, so
`‖0‖ = 0 < 1 = liminf_{n → ∞} ‖e_n‖`. -/
theorem exists_tendsto_toWeakSpace_norm_lt_liminf :
    ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (x : lp (fun _ : ℕ ↦ ℝ) 2),
      Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (u n))
        atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x)) ∧
      (∀ n, ‖u n‖ = 1) ∧
      ‖x‖ < liminf (fun n ↦ ‖u n‖) atTop := by
  refine ⟨fun n ↦ lp.single 2 n (1 : ℝ), 0, tendsto_toWeakSpace_lp_single_two, fun n ↦ ?_, ?_⟩
  · change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  · simp only [norm_zero]
    have hnorm : ∀ n, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1 := fun n ↦ by
      rw [lp.norm_single two_pos, norm_one]
    simp_rw [hnorm, liminf_const]
    exact zero_lt_one

/-- **Sharpness of weak Arzelà–Ascoli**: the curves `γ_n(t) = t • lp.single 2 n 1` on `[0, 1]`
into `ℓ²(ℕ; ℝ)` are uniformly `1`-Lipschitz (hence weakly equicontinuous) and uniformly bounded in
the closed unit ball, converge uniformly under every `φ : StrongDual ℝ ℓ²` to `0`, yet have no
norm-convergent subsequence at `t = 1`. -/
theorem exists_equicontinuous_weakContinuousMap_subseq_not_tendsto_norm :
    ∃ u : ℕ → Set.Icc (0 : ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ n t, ‖u n t‖ ≤ 1) ∧
      (∀ φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2), Equicontinuous (fun n t ↦ φ (u n t))) ∧
      (∀ φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        TendstoUniformly (fun n t ↦ φ (u n t)) (fun _ ↦ 0) atTop) ∧
      (∀ (σ : ℕ → ℕ) (y : lp (fun _ : ℕ ↦ ℝ) 2), StrictMono σ →
        ¬ Tendsto (fun n ↦ u (σ n) ⟨1, right_mem_Icc.mpr zero_le_one⟩) atTop (𝓝 y)) := by
  let u : ℕ → Set.Icc (0 : ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun n t ↦ (t : ℝ) • lp.single 2 n (1 : ℝ)
  have he_norm (n : ℕ) : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1 := by
    rw [lp.norm_single two_pos, norm_one]
  have hu_bound : ∀ n t, ‖u n t‖ ≤ 1 := fun n t ↦ by
    rw [norm_smul, he_norm n, mul_one, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact t.2.2
  have hu_equi : ∀ φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      Equicontinuous (fun n t ↦ φ (u n t)) := by
    intro φ s₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (‖φ‖ + 1), by positivity, fun t ht n ↦ ?_⟩
    have hle : |φ (lp.single 2 n (1 : ℝ))| ≤ ‖φ‖ := by
      simpa only [Real.norm_eq_abs, he_norm n, mul_one] using
        φ.le_opNorm (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))
    have hdiff : dist (φ (u n s₀)) (φ (u n t)) =
        |(s₀ : ℝ) - (t : ℝ)| * |φ (lp.single 2 n (1 : ℝ))| := by
      simp only [u, map_smul, smul_eq_mul, Real.dist_eq, ← sub_mul, abs_mul]
    rw [hdiff]
    calc
      |(s₀ : ℝ) - (t : ℝ)| * |φ (lp.single 2 n (1 : ℝ))|
          ≤ dist t s₀ * ‖φ‖ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ ≤ dist t s₀ * (‖φ‖ + 1) := by
        gcongr
        linarith
      _ < (ε / (‖φ‖ + 1)) * (‖φ‖ + 1) := by gcongr
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hu_unif : ∀ φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      TendstoUniformly (fun n t ↦ φ (u n t)) (fun _ ↦ 0) atTop := by
    intro φ
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hφ0 : Tendsto (fun n ↦ φ (lp.single 2 n (1 : ℝ))) atTop (𝓝 0) := by
      simpa only [map_zero] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
          tendsto_toWeakSpace_lp_single_two) φ
    filter_upwards [hφ0 (Metric.ball_mem_nhds 0 hε)] with n hn t
    simp only [u, dist_zero_left, Real.norm_eq_abs, map_smul, smul_eq_mul, abs_mul]
    rw [abs_of_nonneg t.2.1]
    have hdt : |φ (lp.single 2 n (1 : ℝ))| < ε := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hn
    exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans_lt hdt
  refine ⟨u, hu_bound, hu_equi, hu_unif, fun σ y hσ hy ↦ ?_⟩
  have hweak_y : Tendsto
      (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
        (u (σ n) ⟨1, right_mem_Icc.mpr zero_le_one⟩))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) y)) :=
    ((toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).continuous.tendsto y).comp hy
  have hweak_0 : Tendsto
      (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
        (u (σ n) ⟨1, right_mem_Icc.mpr zero_le_one⟩))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
    simpa only [u, Function.comp_def, Subtype.coe_mk, one_smul] using
      tendsto_toWeakSpace_lp_single_two.comp hσ.tendsto_atTop
  have hy0 : y = 0 :=
    (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).injective (tendsto_nhds_unique hweak_y hweak_0)
  have hnorm_lim : Tendsto (fun n ↦ ‖u (σ n) ⟨1, right_mem_Icc.mpr zero_le_one⟩‖)
      atTop (𝓝 ‖y‖) := (continuous_norm.tendsto y).comp hy
  have hnorm_one :
      (fun n ↦ ‖u (σ n) ⟨1, right_mem_Icc.mpr zero_le_one⟩‖) = fun _ ↦ 1 := by
    ext n
    simp only [u, one_smul, he_norm]
  rw [hnorm_one, hy0, norm_zero] at hnorm_lim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hnorm_lim)

end Witnesses

end WeakContinuity
