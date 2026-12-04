module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.EMetricSpace.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Łojasiewicz Ideals in Smooth Function Algebras

This module introduces the foundational definitions and properties for finitely generated ideals in
rings of smooth real-valued functions on open subsets of real normed spaces, focusing on
Łojasiewicz inequalities, zero loci, flatness of smooth functions, and concrete witnesses.

## Main definitions

* `PaperLib.ContMDiffMap.extendZero` and `PaperLib.ContMDiffMap.ofContDiff`: extend a smooth
  function on an open subset `Ω` by `0` outside `Ω` and restrict global `C^∞` functions to `Ω`.
* `PaperLib.Ideal.smoothZeroLocus`: the common zero locus inside `Ω` of an ideal of smooth
  functions on `Ω`.
* `PaperLib.ContMDiffMap.HasLojasiewiczIneqOn`: the Łojasiewicz inequality on compact subsets of
  `Ω` with respect to a target set `X`.
* `PaperLib.Ideal.IsLojasiewiczIdeal`: finitely generated ideals containing a generator satisfying
  the Łojasiewicz inequality relative to the ideal's smooth zero locus.
* `PaperLib.ContDiff.IsInfinitelyFlatAt`: vanishing of all iterated Fréchet derivatives at a point.

## Main results

* `PaperLib.ContMDiffMap.contDiffOn_extendZero`,
  `PaperLib.ContMDiffMap.extendZero_restrictRingHom_eqOn`, and algebraic API for zero extensions.
* `PaperLib.Ideal.smoothZeroLocus_span`, `PaperLib.Ideal.isCompact_smoothZeroLocus_inter`, and
  `PaperLib.Ideal.smoothZeroLocus_map_restrictRingHom`: order, span, closedness, compactness, and
  restriction properties of smooth zero loci.
* `PaperLib.ContMDiffMap.hasLojasiewiczIneqOn_iff_infDist`,
  `PaperLib.ContMDiffMap.HasLojasiewiczIneqOn.mono_open`, and
  `PaperLib.ContMDiffMap.HasLojasiewiczIneqOn.restrict_inter`: `Metric.infDist` characterization
  and localization of Łojasiewicz inequalities.
* `PaperLib.Ideal.IsLojasiewiczIdeal.hasLojasiewiczIneqOn_sum_abs`,
  `PaperLib.Ideal.IsLojasiewiczIdeal.hasLojasiewiczIneqOn_sum_sq`, and
  `PaperLib.Ideal.IsLojasiewiczIdeal.map_restrictRingHom`: generator-sum inequalities and open
  restriction invariance for Łojasiewicz ideals.
* `PaperLib.ContDiffOn.exists_norm_le_mul_norm_sub_pow_of_isInfinitelyFlatAt`: arbitrary-order
  Taylor flatness bound on closed balls in proper spaces.
* `PaperLib.ContDiff.exists_contDiff_nonneg_zero_iff_of_isClosed`,
  `PaperLib.ContMDiffMap.exists_nonneg_smoothZeroLocus_eq_of_isClosed`,
  `PaperLib.Ideal.isLojasiewiczIdeal_span_coord`,
  `PaperLib.ContDiff.isInfinitelyFlatAt_expNegInvGlue_sq`,
  `PaperLib.ContMDiffMap.not_hasLojasiewiczIneqOn_expNegInvGlue_sq`, and
  `PaperLib.Ideal.not_isLojasiewiczIdeal_span_expNegInvGlue_sq`: Whitney smooth realization of
  closed sets and concrete one-dimensional positive and flat witnesses.

## References

* Jacek Bochnak, Michel Coste, and Marie-Françoise Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI `10.1007/978-3-662-03718-8`.
* Lars Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  DOI `10.1007/978-3-642-61497-2`.
* Stanisław Łojasiewicz, *Sur le problème de la division*, Studia Mathematica 18 (1959), 87–136,
  DOI `10.4064/sm-18-1-87-136`.
* Hassler Whitney, *On Ideals of Differentiable Functions*, American Journal of Mathematics 70
  (1948), 635–658, DOI `10.2307/2372203`.
* Edward Bierstone and Pierre D. Milman, *Semianalytic and subanalytic sets*, Publications
  Mathématiques de l'IHÉS 67 (1988), 5–42, DOI `10.1007/bf02699126`.
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace PaperLib

section ExtendZero

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a smooth real-valued function on an open subset `Ω` by `0` outside `Ω`. -/
noncomputable def extendZero {Ω : TopologicalSpace.Opens E}
    (f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) : E → ℝ :=
  Function.extend Subtype.val ⇑f (0 : E → ℝ)

/-- Definitional unfolding of `PaperLib.ContMDiffMap.extendZero`. -/
theorem extendZero_def {Ω : TopologicalSpace.Opens E}
    (f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    extendZero f = Function.extend Subtype.val ⇑f (0 : E → ℝ) := by
  rfl

@[simp, grind =]
theorem extendZero_coe {Ω : TopologicalSpace.Opens E}
    (f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) (x : Ω) :
    extendZero f x = f x :=
  Subtype.val_injective.extend_apply ⇑f (0 : E → ℝ) x

/-- Evaluating `extendZero f` at a point `x ∈ Ω` using its proof of membership. -/
theorem extendZero_of_mem {Ω : TopologicalSpace.Opens E}
    (f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) {x : E} (hx : x ∈ Ω) :
    extendZero f x = f ⟨x, hx⟩ :=
  extendZero_coe f ⟨x, hx⟩

@[simp]
theorem extendZero_of_notMem {Ω : TopologicalSpace.Opens E}
    (f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) {x : E} (hx : x ∉ Ω) :
    extendZero f x = 0 :=
  Function.extend_apply' ⇑f (0 : E → ℝ) x fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)

@[simp]
theorem extendZero_zero {Ω : TopologicalSpace.Opens E} :
    extendZero (0 : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  ext x; by_cases hx : x ∈ Ω <;> simp [extendZero_of_mem, hx]

@[simp]
theorem extendZero_one {Ω : TopologicalSpace.Opens E} :
    extendZero (1 : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) = Set.indicator (Ω : Set E) 1 := by
  ext x; by_cases hx : x ∈ Ω <;> simp [extendZero_of_mem, hx]

@[simp]
theorem extendZero_add {Ω : TopologicalSpace.Opens E}
    (f g : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    extendZero (f + g) = extendZero f + extendZero g := by
  ext x; by_cases hx : x ∈ Ω <;> simp [extendZero_of_mem, hx]

@[simp]
theorem extendZero_neg {Ω : TopologicalSpace.Opens E}
    (f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    extendZero (-f) = -extendZero f := by
  ext x; by_cases hx : x ∈ Ω <;> simp [extendZero_of_mem, hx]

@[simp]
theorem extendZero_sub {Ω : TopologicalSpace.Opens E}
    (f g : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    extendZero (f - g) = extendZero f - extendZero g := by
  ext x; by_cases hx : x ∈ Ω <;> simp [extendZero_of_mem, hx]

@[simp]
theorem extendZero_mul {Ω : TopologicalSpace.Opens E}
    (f g : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    extendZero (f * g) = extendZero f * extendZero g := by
  ext x; by_cases hx : x ∈ Ω <;> simp [extendZero_of_mem, hx]

@[simp]
theorem extendZero_smul {Ω : TopologicalSpace.Opens E}
    (c : ℝ) (f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    extendZero (c • f) = c • extendZero f := by
  ext x; by_cases hx : x ∈ Ω <;> simp [extendZero_of_mem, hx]

@[simp]
theorem extendZero_pow {Ω : TopologicalSpace.Opens E}
    (f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) {n : ℕ} (hn : n ≠ 0) :
    extendZero (f ^ n) = extendZero f ^ n := by
  ext x; by_cases hx : x ∈ Ω <;> simp [extendZero_of_mem, hx, zero_pow hn]

/-- Extending a finite sum of smooth functions by zero commutes with summation. -/
theorem extendZero_sum {Ω : TopologicalSpace.Opens E} {ι : Type*} (s : Finset ι)
    (f : ι → C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    extendZero (∑ i ∈ s, f i) = ∑ i ∈ s, extendZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- The zero extension of a smooth function on `Ω` is `C^∞` on `Ω`. -/
theorem contDiffOn_extendZero {Ω : TopologicalSpace.Opens E}
    (f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) : ContDiffOn ℝ ∞ (extendZero f) Ω :=
  (_root_.ContMDiffMap.contMDiffOn_extend Ω f 0).contDiffOn

/-- The zero extension of a smooth function on `Ω` is continuous on `Ω`. -/
theorem continuousOn_extendZero {Ω : TopologicalSpace.Opens E}
    (f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) : ContinuousOn (extendZero f) Ω :=
  (contDiffOn_extendZero f).continuousOn

private lemma restrictRingHom_coe {U V : TopologicalSpace.Opens E} (hUV : U ≤ V)
    (f : C^∞⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯) (x : U) :
    (_root_.ContMDiffMap.restrictRingHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ hUV f) x = f ⟨x.1, hUV x.2⟩ := rfl

/-- Extending the restriction of `f` to `U ≤ V` by zero agrees with `extendZero f` on `U`. -/
theorem extendZero_restrictRingHom_eqOn {U V : TopologicalSpace.Opens E} (hUV : U ≤ V)
    (f : C^∞⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯) :
    Set.EqOn (extendZero (_root_.ContMDiffMap.restrictRingHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ hUV f))
      (extendZero f) U :=
  fun x hx ↦ by simp [extendZero_of_mem _ hx, extendZero_of_mem _ (hUV hx), restrictRingHom_coe]

/-- Restrict a globally `C^∞` function `E → ℝ` to an open subset `Ω` as a `ContMDiffMap`. -/
noncomputable def ofContDiff {Ω : TopologicalSpace.Opens E} {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x : Ω ↦ f x.1, hf.contMDiff.comp contMDiff_subtype_val⟩

/-- Definitional unfolding of `PaperLib.ContMDiffMap.ofContDiff`. -/
theorem ofContDiff_def {Ω : TopologicalSpace.Opens E} {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    (ofContDiff (Ω := Ω) hf : Ω → ℝ) = fun x : Ω ↦ f x.1 := by rfl

@[simp, grind =]
theorem ofContDiff_coe {Ω : TopologicalSpace.Opens E} {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : Ω) :
    ofContDiff (Ω := Ω) hf x = f x.1 := by rfl

@[simp]
theorem extendZero_ofContDiff_top {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    extendZero (ofContDiff (Ω := (⊤ : TopologicalSpace.Opens E)) hf) = f := by
  ext x; exact extendZero_of_mem _ trivial

end ContMDiffMap

end ExtendZero

section SmoothZeroLocus

namespace Ideal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : TopologicalSpace.Opens E}

/-- The common zero locus inside `Ω` of all smooth functions in an ideal `I`. -/
def smoothZeroLocus (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) : Set E :=
  {x : E | ∃ hx : x ∈ Ω, ∀ f ∈ I, f ⟨x, hx⟩ = 0}

/-- Definitional unfolding of `PaperLib.Ideal.smoothZeroLocus`. -/
theorem smoothZeroLocus_def (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    smoothZeroLocus I = {x : E | ∃ hx : x ∈ Ω, ∀ f ∈ I, f ⟨x, hx⟩ = 0} := by rfl

@[grind =]
theorem mem_smoothZeroLocus_iff (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) {x : E} :
    x ∈ smoothZeroLocus I ↔ ∃ hx : x ∈ Ω, ∀ f ∈ I, f ⟨x, hx⟩ = 0 := Iff.rfl

/-- The smooth zero locus of an ideal on `Ω` is contained in `Ω`. -/
theorem smoothZeroLocus_subset (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    smoothZeroLocus I ⊆ (Ω : Set E) := fun _ ⟨hx, _⟩ ↦ hx

@[simp]
theorem smoothZeroLocus_bot :
    smoothZeroLocus (⊥ : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) = (Ω : Set E) := by
  ext x; simp [mem_smoothZeroLocus_iff]

@[simp]
theorem smoothZeroLocus_top :
    smoothZeroLocus (⊤ : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) = ∅ := by
  ext x
  simp only [mem_smoothZeroLocus_iff, mem_empty_iff_false, iff_false, not_exists]
  intro hx h
  simpa using h 1 Submodule.mem_top

/-- Inclusion of ideals reverses their smooth zero loci. -/
@[gcongr]
theorem smoothZeroLocus_anti {I J : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯} (hIJ : I ≤ J) :
    smoothZeroLocus J ⊆ smoothZeroLocus I :=
  fun _ ⟨hx, hJ⟩ ↦ ⟨hx, fun f hf ↦ hJ f (hIJ hf)⟩

/-- The zero locus of the ideal generated by `S` is the common zero set of `S` in `Ω`. -/
theorem smoothZeroLocus_span (S : Set C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    smoothZeroLocus (_root_.Ideal.span S) = {x : E | ∃ hx : x ∈ Ω, ∀ f ∈ S, f ⟨x, hx⟩ = 0} := by
  ext x
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun f hf ↦ h f (_root_.Ideal.subset_span hf)⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, ?_⟩⟩
  intro f hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- The preimage of `smoothZeroLocus I` in `Ω` is closed in the subspace topology of `Ω`. -/
theorem isClosed_preimage_val_smoothZeroLocus (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsClosed ((Subtype.val : Ω → E) ⁻¹' smoothZeroLocus I) := by
  have heq : (Subtype.val : Ω → E) ⁻¹' smoothZeroLocus I =
      ⋂ f ∈ I, f ⁻¹' ({0} : Set ℝ) := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, mem_smoothZeroLocus_iff, Set.mem_iInter, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ f hf ↦ h f hf, fun h ↦ ⟨hx, h⟩⟩
  rw [heq]
  exact isClosed_biInter fun f _ ↦ isClosed_singleton.preimage f.contMDiff.continuous

/-- The intersection of `smoothZeroLocus I` with any compact subset of `Ω` is compact. -/
theorem isCompact_smoothZeroLocus_inter (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E)) :
    IsCompact (smoothZeroLocus I ∩ K) := by
  have hK' : IsCompact ((Subtype.val : Ω → E) ⁻¹' K) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hK
    ext x; exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨⟨x, hKΩ hx⟩, hx, rfl⟩⟩
  have himg : Subtype.val '' (((Subtype.val : Ω → E) ⁻¹' smoothZeroLocus I) ∩
      ((Subtype.val : Ω → E) ⁻¹' K)) = smoothZeroLocus I ∩ K := by
    ext x
    exact ⟨fun ⟨⟨y, _⟩, ⟨hy1, hy2⟩, hyx⟩ ↦ hyx ▸ ⟨hy1, hy2⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, hKΩ hx2⟩, ⟨hx1, hx2⟩, rfl⟩⟩
  rw [← himg]
  exact (hK'.inter_left (isClosed_preimage_val_smoothZeroLocus I)).image continuous_subtype_val

/-- Restricting an ideal to a smaller open subset `U ≤ Ω` intersects its zero locus with `U`. -/
theorem smoothZeroLocus_map_restrictRingHom {U V : TopologicalSpace.Opens E} (hUV : U ≤ V)
    (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯) :
    smoothZeroLocus (I.map (_root_.ContMDiffMap.restrictRingHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ hUV)) =
      smoothZeroLocus I ∩ (U : Set E) := by
  ext x
  constructor
  · rintro ⟨hxU, hmap⟩
    refine ⟨⟨hUV hxU, fun f hf ↦ ?_⟩, hxU⟩
    simpa [ContMDiffMap.restrictRingHom_coe] using
      hmap (_root_.ContMDiffMap.restrictRingHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ hUV f)
        (_root_.Ideal.mem_map_of_mem _ hf)
  · rintro ⟨⟨hxV, hI⟩, hxU⟩
    refine ⟨hxU, fun g hg ↦ ?_⟩
    rw [_root_.Ideal.map] at hg
    induction hg using Submodule.span_induction with
    | mem _ hmem =>
        rcases hmem with ⟨f, hf, rfl⟩
        simpa [ContMDiffMap.restrictRingHom_coe] using hI f hf
    | zero => rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]

end Ideal

end SmoothZeroLocus

section Lojasiewicz

namespace ContMDiffMap

section Metric

variable {E : Type*} [PseudoMetricSpace E]

/-- A function `φ : E → ℝ` satisfies the Łojasiewicz inequality on an open set `Ω` with respect
to `X : Set E` if on every compact subset `K ⊆ Ω` there exist `C > 0` and `ν ≥ 0` such that
`ENNReal.ofReal C * Metric.infEDist x X ^ ν ≤ ENNReal.ofReal |φ x|` for all `x ∈ K`. -/
def HasLojasiewiczIneqOn (Ω : TopologicalSpace.Opens E) (φ : E → ℝ) (X : Set E) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
    ∃ C > (0 : ℝ), ∃ ν ≥ (0 : ℝ), ∀ x ∈ K,
      ENNReal.ofReal C * Metric.infEDist x X ^ ν ≤ ENNReal.ofReal |φ x|

/-- Definitional unfolding of `PaperLib.ContMDiffMap.HasLojasiewiczIneqOn`. -/
theorem hasLojasiewiczIneqOn_def (Ω : TopologicalSpace.Opens E) (φ : E → ℝ) (X : Set E) :
    HasLojasiewiczIneqOn Ω φ X =
      (∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
        ∃ C > (0 : ℝ), ∃ ν ≥ (0 : ℝ), ∀ x ∈ K,
          ENNReal.ofReal C * Metric.infEDist x X ^ ν ≤ ENNReal.ofReal |φ x|) := by
  rfl

/-- Logical characterization of `PaperLib.ContMDiffMap.HasLojasiewiczIneqOn`. -/
theorem hasLojasiewiczIneqOn_iff (Ω : TopologicalSpace.Opens E) (φ : E → ℝ) (X : Set E) :
    HasLojasiewiczIneqOn Ω φ X ↔
      ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
        ∃ C > (0 : ℝ), ∃ ν ≥ (0 : ℝ), ∀ x ∈ K,
          ENNReal.ofReal C * Metric.infEDist x X ^ ν ≤ ENNReal.ofReal |φ x| :=
  Iff.rfl

private lemma ennreal_lojasiewicz_iff_real
    {X : Set E} (hX : X.Nonempty) {C ν : ℝ} (hC : 0 < C) (hν : 0 ≤ ν) {φ : E → ℝ} {x : E} :
    ENNReal.ofReal C * Metric.infEDist x X ^ ν ≤ ENNReal.ofReal |φ x| ↔
      C * Metric.infDist x X ^ ν ≤ |φ x| := by
  have hpow : Metric.infEDist x X ^ ν = ENNReal.ofReal (Metric.infDist x X ^ ν) := by
    rw [Metric.infDist, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hν,
      ENNReal.ofReal_toReal (Metric.infEDist_ne_top hX)]
  rw [hpow, ← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]

/-- When `X` is nonempty, `HasLojasiewiczIneqOn` is equivalent to the real-valued inequality
`C * Metric.infDist x X ^ ν ≤ |φ x|` on compact subsets `K ⊆ Ω`. -/
theorem hasLojasiewiczIneqOn_iff_infDist (Ω : TopologicalSpace.Opens E) (φ : E → ℝ)
    {X : Set E} (hX : X.Nonempty) :
    HasLojasiewiczIneqOn Ω φ X ↔
      ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
        ∃ C > (0 : ℝ), ∃ ν ≥ (0 : ℝ), ∀ x ∈ K,
          C * Metric.infDist x X ^ ν ≤ |φ x| := by
  refine ⟨fun h K hK hKΩ ↦ ?_, fun h K hK hKΩ ↦ ?_⟩
  · obtain ⟨C, hC, ν, hν, hb⟩ := h K hK hKΩ
    exact ⟨C, hC, ν, hν, fun x hx ↦ (ennreal_lojasiewicz_iff_real hX hC hν).mp (hb x hx)⟩
  · obtain ⟨C, hC, ν, hν, hb⟩ := h K hK hKΩ
    exact ⟨C, hC, ν, hν, fun x hx ↦ (ennreal_lojasiewicz_iff_real hX hC hν).mpr (hb x hx)⟩

/-- Functions agreeing on `Ω` satisfy the same Łojasiewicz inequalities on `Ω`. -/
theorem HasLojasiewiczIneqOn.congr_eqOn {Ω : TopologicalSpace.Opens E} {φ ψ : E → ℝ}
    {X : Set E} (h : HasLojasiewiczIneqOn Ω φ X) (hEq : Set.EqOn φ ψ Ω) :
    HasLojasiewiczIneqOn Ω ψ X := by
  intro K hK hKΩ
  obtain ⟨C, hC, ν, hν, hb⟩ := h K hK hKΩ
  exact ⟨C, hC, ν, hν, fun x hx ↦ by rw [← hEq (hKΩ hx)]; exact hb x hx⟩

/-- A Łojasiewicz inequality on `Ω` remains valid on every smaller open subset `U ≤ Ω`. -/
theorem HasLojasiewiczIneqOn.mono_open {U Ω : TopologicalSpace.Opens E} {φ : E → ℝ}
    {X : Set E} (h : HasLojasiewiczIneqOn Ω φ X) (hUΩ : U ≤ Ω) :
    HasLojasiewiczIneqOn U φ X :=
  fun K hK hKU ↦ h K hK (hKU.trans hUΩ)

/-- Restricting a Łojasiewicz inequality on `Ω` to an open subset `U ≤ Ω` preserves the
inequality relative to the intersected target `X ∩ U`. -/
theorem HasLojasiewiczIneqOn.restrict_inter {U Ω : TopologicalSpace.Opens E} {φ : E → ℝ}
    {X : Set E} (h : HasLojasiewiczIneqOn Ω φ X) (hUΩ : U ≤ Ω) :
    HasLojasiewiczIneqOn U φ (X ∩ (U : Set E)) := by
  intro K hK hKU
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 0, le_rfl, fun _ hx ↦ False.elim hx⟩
  obtain ⟨C₀, hC₀, ν₀, hν₀, hbound⟩ := h K hK (hKU.trans hUΩ)
  rcases eq_or_lt_of_le hν₀ with rfl | hν₀pos
  · exact ⟨C₀, hC₀, 0, le_rfl, fun x hx ↦ by simpa using hbound x hx⟩
  have hdisj : Disjoint K (U : Set E)ᶜ := Set.disjoint_compl_right_iff_subset.mpr hKU
  obtain ⟨r, hr, hr_dist⟩ := Metric.exists_pos_forall_lt_edist hK U.isOpen.isClosed_compl hdisj
  rcases (X ∩ (U : Set E)).eq_empty_or_nonempty with hXU | hXU
  · refine ⟨C₀ * (r : ℝ) ^ ν₀, mul_pos hC₀ (Real.rpow_pos_of_pos hr _), 0, le_rfl, fun x hx ↦ ?_⟩
    have hr_le : (r : ℝ≥0∞) ≤ Metric.infEDist x X := Metric.le_infEDist.mpr fun y hy ↦
      (hr_dist x hx y fun hyU ↦ by have hmem : y ∈ (∅ : Set E) := hXU ▸ ⟨hy, hyU⟩; exact hmem).le
    have hr_pow : ENNReal.ofReal ((r : ℝ) ^ ν₀) ≤ Metric.infEDist x X ^ ν₀ := by
      rw [← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal, ENNReal.coe_rpow_of_nonneg _ hν₀pos.le]
      exact ENNReal.rpow_le_rpow hr_le hν₀pos.le
    calc ENNReal.ofReal (C₀ * (r : ℝ) ^ ν₀) * Metric.infEDist x (X ∩ (U : Set E)) ^ (0 : ℝ)
        = ENNReal.ofReal C₀ * ENNReal.ofReal ((r : ℝ) ^ ν₀) := by
          rw [ENNReal.rpow_zero, mul_one, ENNReal.ofReal_mul hC₀.le]
      _ ≤ ENNReal.ofReal C₀ * Metric.infEDist x X ^ ν₀ := by gcongr
      _ ≤ ENNReal.ofReal |φ x| := hbound x hx
  · have hXne : X.Nonempty := hXU.mono Set.inter_subset_left
    obtain ⟨x₀, _, hmax⟩ :=
      hK.exists_isMaxOn hKne (Metric.continuous_infDist_pt (X ∩ (U : Set E))).continuousOn
    set D : ℝ := Metric.infDist x₀ (X ∩ (U : Set E))
    set M : ℝ := max 1 (D / (r : ℝ))
    have hM_ge_one : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge_one
    have hC_pos : 0 < C₀ / M ^ ν₀ := div_pos hC₀ (Real.rpow_pos_of_pos hM_pos _)
    refine ⟨C₀ / M ^ ν₀, hC_pos, ν₀, hν₀pos.le, fun x hx ↦ ?_⟩
    have hdist_le : Metric.infDist x (X ∩ (U : Set E)) ≤ M * Metric.infDist x X := by
      rcases lt_or_ge (Metric.infEDist x X) (r : ℝ≥0∞) with hlt | hge
      · have heq : Metric.infEDist x (X ∩ (U : Set E)) = Metric.infEDist x X := by
          refine le_antisymm ?_ (Metric.infEDist_anti Set.inter_subset_left)
          refine not_lt.mp fun hcontra ↦ ?_
          obtain ⟨y, hyX, hy⟩ := Metric.infEDist_lt_iff.mp (lt_min hlt hcontra)
          have hyU : y ∈ (U : Set E) := by
            by_contra hyUc
            exact (lt_trans (lt_min_iff.mp hy).1 (hr_dist x hx y hyUc)).false
          have hle : Metric.infEDist x (X ∩ (U : Set E)) ≤ edist x y :=
            Metric.infEDist_le_edist_of_mem ⟨hyX, hyU⟩
          exact (hle.trans_lt (lt_min_iff.mp hy).2).false
        rw [show Metric.infDist x (X ∩ (U : Set E)) = Metric.infDist x X by
          simp [Metric.infDist, heq]]
        exact le_mul_of_one_le_left Metric.infDist_nonneg hM_ge_one
      · have hr_real : (r : ℝ) ≤ Metric.infDist x X := by
          rw [Metric.infDist, ← ENNReal.ofReal_le_iff_le_toReal (Metric.infEDist_ne_top hXne),
            ENNReal.ofReal_coe_nnreal]
          exact hge
        have hDr : D ≤ M * (r : ℝ) :=
          (div_mul_cancel₀ D (NNReal.coe_pos.mpr hr).ne').symm.le.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (NNReal.coe_pos.mpr hr).le)
        exact (hmax hx).trans (hDr.trans (mul_le_mul_of_nonneg_left hr_real hM_pos.le))
    have hpow_le : Metric.infDist x (X ∩ (U : Set E)) ^ ν₀ ≤ M ^ ν₀ * Metric.infDist x X ^ ν₀ :=
      (Real.rpow_le_rpow Metric.infDist_nonneg hdist_le hν₀pos.le).trans_eq
        (Real.mul_rpow hM_pos.le Metric.infDist_nonneg)
    rw [ennreal_lojasiewicz_iff_real hXU hC_pos hν₀pos.le]
    have hreal_bound : C₀ * Metric.infDist x X ^ ν₀ ≤ |φ x| :=
      (ennreal_lojasiewicz_iff_real hXne hC₀ hν₀pos.le).mp (hbound x hx)
    calc (C₀ / M ^ ν₀) * Metric.infDist x (X ∩ (U : Set E)) ^ ν₀
        ≤ (C₀ / M ^ ν₀) * (M ^ ν₀ * Metric.infDist x X ^ ν₀) := by gcongr
      _ = C₀ * Metric.infDist x X ^ ν₀ := by
          rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hM_pos _).ne']
      _ ≤ |φ x| := hreal_bound

end Metric

end ContMDiffMap

namespace Ideal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finitely generated ideal `I` in `C^∞(Ω)` is a Łojasiewicz ideal if it contains an element
whose zero extension satisfies the Łojasiewicz inequality on `Ω` with respect to
`smoothZeroLocus I`. -/
def IsLojasiewiczIdeal {Ω : TopologicalSpace.Opens E}
    (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) : Prop :=
  I.FG ∧ ∃ g ∈ I, ContMDiffMap.HasLojasiewiczIneqOn Ω (ContMDiffMap.extendZero g)
    (smoothZeroLocus I)

/-- Definitional unfolding of `PaperLib.Ideal.IsLojasiewiczIdeal`. -/
theorem isLojasiewiczIdeal_def {Ω : TopologicalSpace.Opens E}
    (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsLojasiewiczIdeal I =
      (I.FG ∧ ∃ g ∈ I, ContMDiffMap.HasLojasiewiczIneqOn Ω (ContMDiffMap.extendZero g)
        (smoothZeroLocus I)) := by
  rfl

/-- Logical characterization of `PaperLib.Ideal.IsLojasiewiczIdeal`. -/
theorem isLojasiewiczIdeal_iff {Ω : TopologicalSpace.Opens E}
    (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsLojasiewiczIdeal I ↔
      I.FG ∧ ∃ g ∈ I, ContMDiffMap.HasLojasiewiczIneqOn Ω (ContMDiffMap.extendZero g)
        (smoothZeroLocus I) :=
  Iff.rfl

/-- If `I` is a Łojasiewicz ideal and `S` is any finite generating set of `I`, then the sum of
absolute values `∑ g ∈ S, |ContMDiffMap.extendZero g x|` satisfies the Łojasiewicz inequality on
`Ω` with respect to `smoothZeroLocus I`. -/
theorem IsLojasiewiczIdeal.hasLojasiewiczIneqOn_sum_abs {Ω : TopologicalSpace.Opens E}
    {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯} (hI : IsLojasiewiczIdeal I)
    {S : Finset C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯} (hS : _root_.Ideal.span (S : Set _) = I) :
    ContMDiffMap.HasLojasiewiczIneqOn Ω (fun x ↦ ∑ g ∈ S, |ContMDiffMap.extendZero g x|)
      (smoothZeroLocus I) := by
  classical
  obtain ⟨h, hh_mem, hh_loj⟩ := hI.2
  rw [← hS] at hh_mem
  obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hh_mem
  have hh_eq : ∑ g ∈ S, c g * g = h :=
    ((Finset.sum_subset hc_supp fun _ _ hg ↦ by simp [Finsupp.notMem_support_iff.mp hg]).symm).trans
      hc_sum
  intro K hK hKΩ
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 0, le_rfl, fun _ hx ↦ False.elim hx⟩
  obtain ⟨C₀, hC₀, ν, hν, hbound⟩ := hh_loj K hK hKΩ
  have hM_each : ∀ g : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |ContMDiffMap.extendZero (c g) x| ≤ M := fun g ↦ by
    obtain ⟨x₀, _, hx₀⟩ :=
      hK.exists_isMaxOn hKne ((ContMDiffMap.continuousOn_extendZero (c g)).mono hKΩ).norm
    exact ⟨‖ContMDiffMap.extendZero (c g) x₀‖, norm_nonneg _, fun x hx ↦ hx₀ hx⟩
  choose M hM_nonneg hM_bound using hM_each
  set B : ℝ := 1 + ∑ g ∈ S, M g
  have hB_pos : 0 < B := by
    have hsum_nonneg : 0 ≤ ∑ g ∈ S, M g := Finset.sum_nonneg fun g _ ↦ hM_nonneg g
    linarith
  have hB_bound : ∀ g ∈ S, ∀ x ∈ K, |ContMDiffMap.extendZero (c g) x| ≤ B := fun g hg x hx ↦
    (hM_bound g x hx).trans ((Finset.single_le_sum (fun g' _ ↦ hM_nonneg g') hg).trans
      (le_add_of_nonneg_left zero_le_one))
  refine ⟨C₀ / B, div_pos hC₀ hB_pos, ν, hν, fun x hx ↦ ?_⟩
  have hsum_abs_nonneg : 0 ≤ ∑ g ∈ S, |ContMDiffMap.extendZero g x| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_abs_le :
      |ContMDiffMap.extendZero h x| ≤ B * ∑ g ∈ S, |ContMDiffMap.extendZero g x| := by
    rw [← hh_eq, ContMDiffMap.extendZero_sum]
    simp only [Finset.sum_apply, ContMDiffMap.extendZero_mul, Pi.mul_apply]
    calc |∑ g ∈ S, ContMDiffMap.extendZero (c g) x * ContMDiffMap.extendZero g x|
        ≤ ∑ g ∈ S, |ContMDiffMap.extendZero (c g) x * ContMDiffMap.extendZero g x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ g ∈ S, |ContMDiffMap.extendZero (c g) x| * |ContMDiffMap.extendZero g x| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ g ∈ S, B * |ContMDiffMap.extendZero g x| := Finset.sum_le_sum fun g hg ↦
          mul_le_mul_of_nonneg_right (hB_bound g hg x hx) (abs_nonneg _)
      _ = B * ∑ g ∈ S, |ContMDiffMap.extendZero g x| := (Finset.mul_sum _ _ _).symm
  have h_enn : ENNReal.ofReal |ContMDiffMap.extendZero h x| ≤
      ENNReal.ofReal B * ENNReal.ofReal (∑ g ∈ S, |ContMDiffMap.extendZero g x|) :=
    (ENNReal.ofReal_mul hB_pos.le) ▸ ENNReal.ofReal_le_ofReal h_abs_le
  dsimp only; rw [abs_of_nonneg hsum_abs_nonneg]
  have hstep := (hbound x hx).trans h_enn
  calc ENNReal.ofReal (C₀ / B) * Metric.infEDist x (smoothZeroLocus I) ^ ν
      = (ENNReal.ofReal B)⁻¹ *
          (ENNReal.ofReal C₀ * Metric.infEDist x (smoothZeroLocus I) ^ ν) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_inv_of_pos hB_pos]; ring
    _ ≤ (ENNReal.ofReal B)⁻¹ *
          (ENNReal.ofReal B * ENNReal.ofReal (∑ g ∈ S, |ContMDiffMap.extendZero g x|)) := by gcongr
    _ = ENNReal.ofReal (∑ g ∈ S, |ContMDiffMap.extendZero g x|) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hB_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]

/-- If `I` is a Łojasiewicz ideal and `S` is any finite generating set of `I`, then `∑ g ∈ S, g ^ 2`
satisfies the Łojasiewicz inequality on `Ω` with respect to `smoothZeroLocus I`. -/
theorem IsLojasiewiczIdeal.hasLojasiewiczIneqOn_sum_sq {Ω : TopologicalSpace.Opens E}
    {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯} (hI : IsLojasiewiczIdeal I)
    {S : Finset C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯} (hS : _root_.Ideal.span (S : Set _) = I) :
    ContMDiffMap.HasLojasiewiczIneqOn Ω (ContMDiffMap.extendZero (∑ g ∈ S, g ^ 2))
      (smoothZeroLocus I) := by
  intro K hK hKΩ
  obtain ⟨C₁, hC₁, ν₁, hν₁, hbound⟩ := (hI.hasLojasiewiczIneqOn_sum_abs hS) K hK hKΩ
  set N : ℝ := max 1 ((S.card : ℝ) ^ 2)
  have hN_pos : 0 < N := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C₁ ^ 2 / N, div_pos (sq_pos_of_pos hC₁) hN_pos, 2 * ν₁,
    mul_nonneg zero_le_two hν₁, fun x hx ↦ ?_⟩
  have hsum_sq_nn : 0 ≤ ∑ g ∈ S, (ContMDiffMap.extendZero g x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h_ext :
      |ContMDiffMap.extendZero (∑ g ∈ S, g ^ 2) x| =
        ∑ g ∈ S, (ContMDiffMap.extendZero g x) ^ 2 := by
    rw [ContMDiffMap.extendZero_sum]
    simp only [Finset.sum_apply, ContMDiffMap.extendZero_pow _ two_ne_zero, Pi.pow_apply]
    exact abs_of_nonneg hsum_sq_nn
  rw [h_ext]
  have hsq_le :
      (∑ g ∈ S, |ContMDiffMap.extendZero g x|) ^ 2 ≤
        N * ∑ g ∈ S, (ContMDiffMap.extendZero g x) ^ 2 := by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · obtain ⟨g₀, hg₀, hmax⟩ := S.exists_max_image (fun g ↦ |ContMDiffMap.extendZero g x|) hSne
      have hsum_nn : 0 ≤ ∑ g ∈ S, |ContMDiffMap.extendZero g x| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsum_le :
          ∑ g ∈ S, |ContMDiffMap.extendZero g x| ≤
            (S.card : ℝ) * |ContMDiffMap.extendZero g₀ x| :=
        (Finset.sum_le_sum fun g hg ↦ hmax g hg).trans_eq (by simp)
      have hsq1 :
          (∑ g ∈ S, |ContMDiffMap.extendZero g x|) ^ 2 ≤
            (S.card : ℝ) ^ 2 * (ContMDiffMap.extendZero g₀ x) ^ 2 := by
        simpa [mul_pow, sq_abs] using pow_le_pow_left₀ hsum_nn hsum_le 2
      have hsq3 :
          (ContMDiffMap.extendZero g₀ x) ^ 2 ≤ ∑ g ∈ S, (ContMDiffMap.extendZero g x) ^ 2 :=
        Finset.single_le_sum (fun g _ ↦ sq_nonneg (ContMDiffMap.extendZero g x)) hg₀
      exact hsq1.trans (mul_le_mul (le_max_right _ _) hsq3 (sq_nonneg _) hN_pos.le)
  have hb := hbound x hx
  have hsum_abs_nn : 0 ≤ ∑ g ∈ S, |ContMDiffMap.extendZero g x| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  dsimp only at hb; rw [abs_of_nonneg hsum_abs_nn] at hb
  have hb_sq : (ENNReal.ofReal C₁ * Metric.infEDist x (smoothZeroLocus I) ^ ν₁) ^ 2 ≤
      (ENNReal.ofReal (∑ g ∈ S, |ContMDiffMap.extendZero g x|)) ^ 2 := pow_le_pow_left' hb 2
  have h_lhs : (ENNReal.ofReal C₁ * Metric.infEDist x (smoothZeroLocus I) ^ ν₁) ^ 2 =
      ENNReal.ofReal (C₁ ^ 2) * Metric.infEDist x (smoothZeroLocus I) ^ (2 * ν₁) := by
    rw [mul_pow, ← ENNReal.ofReal_pow hC₁.le, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_comm ν₁ 2]
  have h_rhs : (ENNReal.ofReal (∑ g ∈ S, |ContMDiffMap.extendZero g x|)) ^ 2 ≤
      ENNReal.ofReal N * ENNReal.ofReal (∑ g ∈ S, (ContMDiffMap.extendZero g x) ^ 2) := by
    rw [← ENNReal.ofReal_pow hsum_abs_nn, ← ENNReal.ofReal_mul hN_pos.le]
    exact ENNReal.ofReal_le_ofReal hsq_le
  have h_tot := (h_lhs.symm.trans_le hb_sq).trans h_rhs
  calc ENNReal.ofReal (C₁ ^ 2 / N) * Metric.infEDist x (smoothZeroLocus I) ^ (2 * ν₁)
      = (ENNReal.ofReal N)⁻¹ *
          (ENNReal.ofReal (C₁ ^ 2) * Metric.infEDist x (smoothZeroLocus I) ^ (2 * ν₁)) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg C₁),
          ENNReal.ofReal_inv_of_pos hN_pos]
        ring
    _ ≤ (ENNReal.ofReal N)⁻¹ *
          (ENNReal.ofReal N *
            ENNReal.ofReal (∑ g ∈ S, (ContMDiffMap.extendZero g x) ^ 2)) := by gcongr
    _ = ENNReal.ofReal (∑ g ∈ S, (ContMDiffMap.extendZero g x) ^ 2) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hN_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]

/-- The property of being a Łojasiewicz ideal is preserved under restriction to smaller open
subsets `U ≤ Ω`. -/
theorem IsLojasiewiczIdeal.map_restrictRingHom {U Ω : TopologicalSpace.Opens E} (hUΩ : U ≤ Ω)
    {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯} (hI : IsLojasiewiczIdeal I) :
    IsLojasiewiczIdeal
      (I.map (_root_.ContMDiffMap.restrictRingHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ hUΩ)) := by
  classical
  have hfg : (I.map (_root_.ContMDiffMap.restrictRingHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ hUΩ)).FG := by
    obtain ⟨S, hS⟩ := hI.1
    refine ⟨S.image (_root_.ContMDiffMap.restrictRingHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ hUΩ), ?_⟩
    rw [Finset.coe_image, ← _root_.Ideal.map_span, hS]
  refine ⟨hfg, ?_⟩
  obtain ⟨g, hg_mem, hg_loj⟩ := hI.2
  refine ⟨_root_.ContMDiffMap.restrictRingHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ hUΩ g,
    _root_.Ideal.mem_map_of_mem _ hg_mem, ?_⟩
  rw [smoothZeroLocus_map_restrictRingHom hUΩ I]
  exact (hg_loj.restrict_inter hUΩ).congr_eqOn
    (ContMDiffMap.extendZero_restrictRingHom_eqOn hUΩ g).symm

end Ideal

end Lojasiewicz

section Flatness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace ContDiff

/-- A function `f : E → F` is infinitely flat at `p : E` if all its iterated Fréchet derivatives
at `p` vanish. -/
def IsInfinitelyFlatAt (f : E → F) (p : E) : Prop :=
  ∀ k : ℕ, iteratedFDeriv ℝ k f p = 0

/-- Definitional unfolding of `PaperLib.ContDiff.IsInfinitelyFlatAt`. -/
theorem isInfinitelyFlatAt_def (f : E → F) (p : E) :
    IsInfinitelyFlatAt f p = (∀ k : ℕ, iteratedFDeriv ℝ k f p = 0) := by
  rfl

@[grind =]
theorem isInfinitelyFlatAt_iff (f : E → F) (p : E) :
    IsInfinitelyFlatAt f p ↔ ∀ k : ℕ, iteratedFDeriv ℝ k f p = 0 :=
  Iff.rfl

/-- A function that is infinitely flat at `p` vanishes at `p`. -/
theorem IsInfinitelyFlatAt.apply_eq_zero {f : E → F} {p : E} (hf : IsInfinitelyFlatAt f p) :
    f p = 0 := by
  have h0 : iteratedFDeriv ℝ 0 f p = 0 := hf 0
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f) (x := p), h0, norm_zero]

/-- All iterated Fréchet derivatives of a function infinitely flat at `p` vanish at `p`. -/
theorem IsInfinitelyFlatAt.iteratedFDeriv_eq_zero {f : E → F} {p : E}
    (hf : IsInfinitelyFlatAt f p) (k : ℕ) :
    iteratedFDeriv ℝ k f p = 0 :=
  hf k

/-- Infinite-order flatness at `p` depends only on the germ of `f` at `p`. -/
theorem IsInfinitelyFlatAt.congr_of_eventuallyEq {f g : E → F} {p : E}
    (hg : IsInfinitelyFlatAt g p) (hfg : f =ᶠ[𝓝 p] g) : IsInfinitelyFlatAt f p :=
  fun k ↦ (hfg.iteratedFDeriv ℝ k).eq_of_nhds.trans (hg k)

/-- The sum of two smooth germs that are infinitely flat at `p` is infinitely flat at `p`. -/
theorem IsInfinitelyFlatAt.add {f g : E → F} {p : E}
    (hf_cd : ContDiffAt ℝ ∞ f p) (hg_cd : ContDiffAt ℝ ∞ g p)
    (hf : IsInfinitelyFlatAt f p) (hg : IsInfinitelyFlatAt g p) :
    IsInfinitelyFlatAt (f + g) p := by
  intro k
  rw [iteratedFDeriv_add_apply (hf_cd.of_le (mod_cast le_top)) (hg_cd.of_le (mod_cast le_top)),
    hf k, hg k, add_zero]

/-- The negation of a function infinitely flat at `p` is infinitely flat at `p`. -/
theorem IsInfinitelyFlatAt.neg {f : E → F} {p : E} (hf : IsInfinitelyFlatAt f p) :
    IsInfinitelyFlatAt (-f) p := by
  intro k
  rw [iteratedFDeriv_neg_apply, hf k, neg_zero]

/-- Constant scalar multiples of a function infinitely flat at `p` are infinitely flat at `p`. -/
theorem IsInfinitelyFlatAt.smul (c : ℝ) {f : E → F} {p : E} (hf : IsInfinitelyFlatAt f p) :
    IsInfinitelyFlatAt (c • f) p := by
  intro k
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul]
  · let e : F ≃L[ℝ] F :=
      { toFun := (c • ·), invFun := (c⁻¹ • ·),
        left_inv := fun v ↦ by simp [smul_smul, hc],
        right_inv := fun v ↦ by simp [smul_smul, hc],
        map_add' := fun u v ↦ smul_add c u v, map_smul' := fun r v ↦ smul_comm c r v,
        continuous_toFun := continuous_const_smul c,
        continuous_invFun := continuous_const_smul c⁻¹ }
    change iteratedFDeriv ℝ k (e ∘ f) p = 0
    rw [e.iteratedFDeriv_comp_left, hf k]
    ext m; simp

/-- Pointwise scalar multiplication of a smooth infinitely flat germ `f` by a smooth scalar germ
`φ` is infinitely flat at `p`. -/
theorem IsInfinitelyFlatAt.fun_smul {φ : E → ℝ} {f : E → F} {p : E}
    (hφ : ContDiffAt ℝ ∞ φ p) (hf_cd : ContDiffAt ℝ ∞ f p) (hf : IsInfinitelyFlatAt f p) :
    IsInfinitelyFlatAt (φ • f) p := by
  intro k
  obtain ⟨u, hu, hφu⟩ := hφ.contDiffOn (m := (k : ℕ)) (mod_cast le_top) (by simp)
  obtain ⟨v, hv, hfv⟩ := hf_cd.contDiffOn (m := (k : ℕ)) (mod_cast le_top) (by simp)
  obtain ⟨s, hsuv, hs, hps⟩ := mem_nhds_iff.mp (Filter.inter_mem hu hv)
  have hbound := norm_iteratedFDerivWithin_smul_le
    (hφu.mono fun _ hy ↦ (hsuv hy).1) (hfv.mono fun _ hy ↦ (hsuv hy).2) hs.uniqueDiffOn hps
    (n := k) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hs hps] at hbound
  exact norm_le_zero_iff.mp (hbound.trans (Finset.sum_eq_zero fun i _ ↦ by simp [hf (k - i)]).le)

/-- The product of a smooth infinitely flat germ `f` with any smooth germ `g` is infinitely flat
at `p`. -/
theorem IsInfinitelyFlatAt.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : E → A}
    {p : E} (hf_cd : ContDiffAt ℝ ∞ f p) (hg_cd : ContDiffAt ℝ ∞ g p)
    (hf : IsInfinitelyFlatAt f p) : IsInfinitelyFlatAt (f * g) p := fun k ↦
  TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add hf_cd hg_cd (m := k + 1) (n := 0)
    (fun i _ ↦ hf i) (fun _ h ↦ (Nat.not_lt_zero _ h).elim) (by omega) (mod_cast le_top)

/-- The product of any smooth germ `f` with a smooth infinitely flat germ `g` is infinitely flat
at `p`. -/
theorem IsInfinitelyFlatAt.mul_right {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : E → A}
    {p : E} (hf_cd : ContDiffAt ℝ ∞ f p) (hg_cd : ContDiffAt ℝ ∞ g p)
    (hg : IsInfinitelyFlatAt g p) : IsInfinitelyFlatAt (f * g) p := fun k ↦
  TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add hf_cd hg_cd (m := 0) (n := k + 1)
    (fun _ h ↦ (Nat.not_lt_zero _ h).elim) (fun i _ ↦ hg i) (by omega) (mod_cast le_top)

end ContDiff

namespace ContDiffOn

/-- **Taylor flatness estimate**: if `f` is `C^∞` on an open neighborhood `s` of `p` in a proper
real normed space `E` and infinitely flat at `p`, then on a closed ball `Metric.closedBall p r ⊆ s`
with `r > 0`, `‖f x‖` decays faster than any power `‖x - p‖ ^ N`. -/
theorem exists_norm_le_mul_norm_sub_pow_of_isInfinitelyFlatAt [ProperSpace E]
    {f : E → F} {s : Set E} {p : E} (hs : IsOpen s) (hp : p ∈ s)
    (hf : _root_.ContDiffOn ℝ ∞ f s) (hflat : ContDiff.IsInfinitelyFlatAt f p) :
    ∃ r > (0 : ℝ), Metric.closedBall p r ⊆ s ∧
      ∀ N : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ Metric.closedBall p r, ‖f x‖ ≤ C * ‖x - p‖ ^ N := by
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hs p hp
  have hball_sub : Metric.closedBall p (δ / 2) ⊆ s :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδ_sub
  refine ⟨δ / 2, half_pos hδ, hball_sub, fun N ↦ ?_⟩
  have hcb_compact : IsCompact (Metric.closedBall p (δ / 2)) := isCompact_closedBall p (δ / 2)
  have hcb_ne : (Metric.closedBall p (δ / 2)).Nonempty :=
    ⟨p, Metric.mem_closedBall_self (half_pos hδ).le⟩
  cases N with
  | zero =>
    obtain ⟨x₀, _, hx₀⟩ := hcb_compact.exists_isMaxOn hcb_ne (hf.continuousOn.mono hball_sub).norm
    refine ⟨max 1 ‖f x₀‖, lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx ↦ ?_⟩
    simpa only [pow_zero, mul_one] using (hx₀ hx).trans (le_max_right _ _)
  | succ k =>
    have hcont_it : ContinuousOn (iteratedFDeriv ℝ (k + 1) f) s :=
      (hf.continuousOn_iteratedFDerivWithin (m := k + 1) (mod_cast le_top)
        hs.uniqueDiffOn).congr fun z hz ↦ (iteratedFDerivWithin_of_isOpen (k + 1) hs hz).symm
    obtain ⟨z₀, _, hz₀⟩ := hcb_compact.exists_isMaxOn hcb_ne (hcont_it.mono hball_sub).norm
    set M : ℝ := max (1 : ℝ) ‖iteratedFDeriv ℝ (k + 1) f z₀‖
    refine ⟨M, lt_of_lt_of_le (one_pos (α := ℝ)) (le_max_left (1 : ℝ) _), fun x hx ↦ ?_⟩
    have hkey := TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero (k := k)
      (fun z hz ↦ (hf.contDiffAt (hs.mem_nhds (hball_sub hz))).of_le (mod_cast le_top))
      (convex_closedBall p (δ / 2)) (Metric.mem_closedBall_self (half_pos hδ).le) hx
      (fun z hz ↦ (hz₀ hz).trans (le_max_right (1 : ℝ) _)) (fun i _ _ ↦ hflat i)
    simpa [hflat.apply_eq_zero] using hkey

end ContDiffOn

end Flatness

section RealizationAndWitnesses

section Realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, every closed set is the exact zero set of a
nonnegative `C^n` function. -/
theorem ContDiff.exists_contDiff_nonneg_zero_iff_of_isClosed {n : ℕ∞} {s : Set E}
    (hs : IsClosed s) :
    ∃ f : E → ℝ, _root_.ContDiff ℝ n f ∧ (∀ x, 0 ≤ f x) ∧ ∀ x, x ∈ s ↔ f x = 0 := by
  obtain ⟨f, hf_cd, hf_range, hzero, _⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := n) hs isClosed_empty (disjoint_empty s)
  exact ⟨f, hf_cd, fun x ↦ (hf_range (Set.mem_range_self x)).1, hzero⟩

/-- On an open subset `Ω` of a finite-dimensional real normed space, every relatively closed subset
`Z ⊆ Ω` is the smooth zero locus of the principal ideal generated by a nonnegative `C^∞` function
on `Ω`. -/
theorem ContMDiffMap.exists_nonneg_smoothZeroLocus_eq_of_isClosed
    {Ω : TopologicalSpace.Opens E} {Z : Set E}
    (hZΩ : Z ⊆ (Ω : Set E)) (hZ : IsClosed ((Subtype.val : Ω → E) ⁻¹' Z)) :
    ∃ f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : Ω, 0 ≤ f x) ∧ Ideal.smoothZeroLocus (_root_.Ideal.span {f}) = Z := by
  obtain ⟨F, hF_cd, hF_nonneg, hF_zero⟩ :=
    ContDiff.exists_contDiff_nonneg_zero_iff_of_isClosed (n := (⊤ : ℕ∞)) (s := closure Z)
      isClosed_closure
  let f : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ContMDiffMap.ofContDiff (Ω := Ω) (hF_cd.of_le (mod_cast le_top))
  refine ⟨f, fun x ↦ hF_nonneg x.1, ?_⟩
  rw [Ideal.smoothZeroLocus_span]
  ext x
  constructor
  · rintro ⟨hxΩ, hx⟩
    have hx_cl : x ∈ closure Z := (hF_zero x).mpr (by simpa [f] using hx f rfl)
    by_contra hxZ
    have hopen : IsOpen ((Ω : Set E) \ Z) := by
      have heq : (Ω : Set E) \ Z = Subtype.val '' (((Subtype.val : Ω → E) ⁻¹' Z)ᶜ) := by
        ext y; exact ⟨fun ⟨hyΩ, hyZ⟩ ↦ ⟨⟨y, hyΩ⟩, hyZ, rfl⟩,
          fun ⟨⟨z, hzΩ⟩, hzZ, hzy⟩ ↦ hzy ▸ ⟨hzΩ, hzZ⟩⟩
      rw [heq]; exact Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hZ.isOpen_compl
    obtain ⟨z, hz_mem, hzZ⟩ := mem_closure_iff.mp hx_cl _ hopen ⟨hxΩ, hxZ⟩
    exact hz_mem.2 hzZ
  · intro hxZ
    refine ⟨hZΩ hxZ, fun g hg ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hg]
    simpa [f] using (hF_zero x).mp (subset_closure hxZ)

end Realization

section Witnesses

/-- The smooth zero locus of the coordinate ideal on `ℝ` is `{0}`. -/
theorem Ideal.smoothZeroLocus_span_coord :
    Ideal.smoothZeroLocus (_root_.Ideal.span (Set.singleton (ContMDiffMap.ofContDiff
      (Ω := (⊤ : TopologicalSpace.Opens ℝ)) contDiff_id))) = {0} := by
  let f₀ := ContMDiffMap.ofContDiff (Ω := (⊤ : TopologicalSpace.Opens ℝ)) contDiff_id
  change Ideal.smoothZeroLocus (_root_.Ideal.span {f₀}) = {0}
  rw [Ideal.smoothZeroLocus_span]
  ext x
  simp [f₀]

/-- Concrete positive witness: on `ℝ`, the principal ideal generated by `x ↦ x` on `⊤` is a
Łojasiewicz ideal. -/
theorem Ideal.isLojasiewiczIdeal_span_coord :
    Ideal.IsLojasiewiczIdeal (_root_.Ideal.span (Set.singleton (ContMDiffMap.ofContDiff
      (Ω := (⊤ : TopologicalSpace.Opens ℝ)) contDiff_id))) := by
  let f₀ := ContMDiffMap.ofContDiff (Ω := (⊤ : TopologicalSpace.Opens ℝ)) contDiff_id
  refine ⟨Submodule.fg_span_singleton f₀, f₀, _root_.Ideal.subset_span rfl, ?_⟩
  rw [Ideal.smoothZeroLocus_span_coord]
  intro K _ _
  refine ⟨1, one_pos, 1, zero_le_one, fun x _ ↦ ?_⟩
  rw [ContMDiffMap.extendZero_ofContDiff_top, ENNReal.ofReal_one, one_mul, ENNReal.rpow_one,
    Metric.infEDist_singleton, edist_dist, Real.dist_eq, sub_zero]
  rfl

/-- The function `x ↦ expNegInvGlue (x ^ 2)` is `C^∞` on `ℝ`. -/
theorem ContDiff.contDiff_expNegInvGlue_sq :
    _root_.ContDiff ℝ ∞ (fun x : ℝ ↦ expNegInvGlue (x ^ 2)) :=
  expNegInvGlue.contDiff.comp (contDiff_id.pow 2)

/-- The function `x ↦ expNegInvGlue (x ^ 2)` vanishes precisely at `0`. -/
theorem ContDiff.expNegInvGlue_sq_eq_zero_iff (x : ℝ) :
    expNegInvGlue (x ^ 2) = 0 ↔ x = 0 := by
  rw [expNegInvGlue.zero_iff_nonpos]
  exact ⟨fun hx ↦ sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x)), fun hx ↦ by simp [hx]⟩

/-- The function `expNegInvGlue` is infinitely flat at `0`. -/
private theorem isInfinitelyFlatAt_expNegInvGlue :
    ContDiff.IsInfinitelyFlatAt expNegInvGlue 0 := by
  intro k
  have hcont : Continuous (iteratedFDeriv ℝ k expNegInvGlue) :=
    expNegInvGlue.contDiff.continuous_iteratedFDeriv (m := k) (mod_cast le_top)
  have hzero_neg : ∀ y : ℝ, y < 0 → iteratedFDeriv ℝ k expNegInvGlue y = 0 := by
    intro y hy
    have hev : expNegInvGlue =ᶠ[𝓝 y] (0 : ℝ → ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hy] with z hz
      exact expNegInvGlue.zero_of_nonpos hz.le
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    simp [Pi.zero_def]
  have hcl : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by simp [closure_Iio]
  have hne : (𝓝[Set.Iio (0 : ℝ)] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem
      (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ))) fun y hy ↦
        (hzero_neg y (Set.mem_Iio.mp hy)).symm))

private lemma contDiff_deriv_of_contDiff {g : ℝ → ℝ} (hg : _root_.ContDiff ℝ ∞ g) :
    _root_.ContDiff ℝ ∞ (deriv g) := by
  rw [show deriv g = fun x ↦ fderiv ℝ g x 1 from
    funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact (hg.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const

/-- Helper: composition of a smooth infinitely flat function at `0` on `ℝ` with a smooth function
vanishing at `0` is infinitely flat at `0`. -/
private theorem isInfinitelyFlatAt_comp_zero {u : ℝ → ℝ} (hu : _root_.ContDiff ℝ ∞ u)
    (hu0 : u 0 = 0) :
    ∀ k : ℕ, ∀ f : ℝ → ℝ, _root_.ContDiff ℝ ∞ f → ContDiff.IsInfinitelyFlatAt f 0 →
      ∀ i ≤ k, iteratedFDeriv ℝ i (f ∘ u) 0 = 0 := by
  intro k
  induction k with
  | zero =>
    intro f _ hflat i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, Function.comp_apply, hu0,
      hflat.apply_eq_zero, norm_zero]
  | succ k ih =>
    intro f hf hflat i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · have hf_deriv : _root_.ContDiff ℝ ∞ (deriv f) := contDiff_deriv_of_contDiff hf
      have hflat_deriv : ContDiff.IsInfinitelyFlatAt (deriv f) 0 := by
        intro j
        have h1 : iteratedFDeriv ℝ (j + 1) f 0 = 0 := hflat (j + 1)
        exact norm_eq_zero.mp (by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ',
            ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h1, norm_zero])
      have hdu : _root_.ContDiff ℝ ∞ (deriv u) := contDiff_deriv_of_contDiff hu
      have hcomp_eq : fderiv ℝ (f ∘ u) =
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) ∘
            fun x ↦ deriv u x * (deriv f ∘ u) x := by
        ext x
        have hdiff_f : DifferentiableAt ℝ f (u x) := (hf.differentiable (by simp)).differentiableAt
        have hdiff_u : DifferentiableAt ℝ u x := (hu.differentiable (by simp)).differentiableAt
        simp only [Function.comp_apply, fderiv_comp _ hdiff_f hdiff_u,
          ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul,
          ContinuousLinearMap.lsmul_apply, one_mul]
        ring
      have hflat_prod : iteratedFDeriv ℝ k (fun x ↦ deriv u x * (deriv f ∘ u) x) 0 = 0 :=
        TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add hdu.contDiffAt
          (hf_deriv.comp hu).contDiffAt (m := 0) (n := k + 1)
          (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
          (fun m hm ↦ ih (deriv f) hf_deriv hflat_deriv m (Nat.lt_succ_iff.mp hm))
          (by omega) (mod_cast le_top)
      have hflat_fderiv : iteratedFDeriv ℝ k (fderiv ℝ (f ∘ u)) 0 = 0 := by
        rw [hcomp_eq, (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).iteratedFDeriv_comp_left
          (hdu.mul (hf_deriv.comp hu)).contDiffAt (mod_cast le_top)]
        change (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fun x ↦ deriv u x * (deriv f ∘ u) x) 0) = 0
        rw [hflat_prod]
        ext; simp
      exact norm_eq_zero.mp (by rw [← norm_iteratedFDeriv_fderiv, hflat_fderiv, norm_zero])
    · exact ih f hf hflat i (Nat.lt_succ_iff.mp hlt)

/-- The function `x ↦ expNegInvGlue (x ^ 2)` is infinitely flat at `0`. -/
theorem ContDiff.isInfinitelyFlatAt_expNegInvGlue_sq :
    ContDiff.IsInfinitelyFlatAt (fun x : ℝ ↦ expNegInvGlue (x ^ 2)) 0 :=
  fun k ↦ isInfinitelyFlatAt_comp_zero (contDiff_id.pow 2) (by simp) k expNegInvGlue
    expNegInvGlue.contDiff isInfinitelyFlatAt_expNegInvGlue k le_rfl

/-- Any `C^∞` function `φ : ℝ → ℝ` that is infinitely flat at `0` fails
`HasLojasiewiczIneqOn ⊤ φ {0}`. -/
private theorem not_hasLojasiewiczIneqOn_of_isInfinitelyFlatAt_zero {φ : ℝ → ℝ}
    (hφ : _root_.ContDiff ℝ ∞ φ) (hflat : ContDiff.IsInfinitelyFlatAt φ 0) :
    ¬ ContMDiffMap.HasLojasiewiczIneqOn (⊤ : TopologicalSpace.Opens ℝ) φ {0} := by
  intro hloj
  rw [ContMDiffMap.hasLojasiewiczIneqOn_iff_infDist _ _ (Set.singleton_nonempty 0)] at hloj
  obtain ⟨C, hC, ν, _, hbound⟩ :=
    hloj (Metric.closedBall (0 : ℝ) 1) (isCompact_closedBall 0 1) (Set.subset_univ _)
  obtain ⟨r, hr, _, hflat_bound⟩ :=
    ContDiffOn.exists_norm_le_mul_norm_sub_pow_of_isInfinitelyFlatAt
      isOpen_univ (Set.mem_univ 0) hφ.contDiffOn hflat
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ν < N := exists_nat_gt ν
  obtain ⟨M, hM, hMbound⟩ := hflat_bound N
  set d : ℝ := (N : ℝ) - ν
  have hd : 0 < d := sub_pos.mpr hN
  set t : ℝ := min (1 : ℝ) (min r ((C / (2 * M)) ^ d⁻¹))
  have ht_pos : 0 < t := lt_min one_pos (lt_min hr (Real.rpow_pos_of_pos (by positivity) _))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htr : t ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have htd : t ≤ (C / (2 * M)) ^ d⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hMt : M * t ^ d < C := by
    have hpow : t ^ d ≤ C / (2 * M) := by
      calc t ^ d ≤ ((C / (2 * M)) ^ d⁻¹) ^ d := Real.rpow_le_rpow ht_pos.le htd hd.le
        _ = C / (2 * M) := Real.rpow_inv_rpow (by positivity) hd.ne'
    calc M * t ^ d ≤ M * (C / (2 * M)) := mul_le_mul_of_nonneg_left hpow hM.le
      _ = C / 2 := by field_simp
      _ < C := half_lt_self hC
  have h1 : C * t ^ ν ≤ |φ t| := by
    have hb := hbound t
      (Metric.mem_closedBall.mpr (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht1))
    simpa [Metric.infDist_singleton, Real.dist_eq, abs_of_pos ht_pos] using hb
  have h2 : |φ t| ≤ M * t ^ N := by
    have hb := hMbound t
      (Metric.mem_closedBall.mpr (by simpa [Real.dist_eq, abs_of_pos ht_pos] using htr))
    simpa [Real.norm_eq_abs, abs_of_pos ht_pos] using hb
  have h3 : M * t ^ N < C * t ^ ν := by
    have htν : 0 < t ^ ν := Real.rpow_pos_of_pos ht_pos ν
    rw [show t ^ N = t ^ d * t ^ ν by
      rw [← Real.rpow_natCast t N, ← Real.rpow_add ht_pos, sub_add_cancel], ← mul_assoc]
    exact mul_lt_mul_of_pos_right hMt htν
  linarith

/-- Concrete negative witness: `x ↦ expNegInvGlue (x ^ 2)` fails the Łojasiewicz inequality on
`ℝ` with respect to `{0}`. -/
theorem ContMDiffMap.not_hasLojasiewiczIneqOn_expNegInvGlue_sq :
    ¬ ContMDiffMap.HasLojasiewiczIneqOn (⊤ : TopologicalSpace.Opens ℝ)
      (fun x : ℝ ↦ expNegInvGlue (x ^ 2)) {0} :=
  not_hasLojasiewiczIneqOn_of_isInfinitelyFlatAt_zero ContDiff.contDiff_expNegInvGlue_sq
    ContDiff.isInfinitelyFlatAt_expNegInvGlue_sq

/-- Concrete negative witness for ideals: the principal ideal generated by `expNegInvGlue (x ^ 2)`
on `ℝ` has zero locus `{0}` yet is not a Łojasiewicz ideal. -/
theorem Ideal.not_isLojasiewiczIdeal_span_expNegInvGlue_sq :
    ¬ Ideal.IsLojasiewiczIdeal (_root_.Ideal.span (Set.singleton (ContMDiffMap.ofContDiff
      (Ω := (⊤ : TopologicalSpace.Opens ℝ))
      ContDiff.contDiff_expNegInvGlue_sq))) := by
  let f := ContMDiffMap.ofContDiff (Ω := (⊤ : TopologicalSpace.Opens ℝ))
    ContDiff.contDiff_expNegInvGlue_sq
  change ¬ Ideal.IsLojasiewiczIdeal (_root_.Ideal.span {f})
  have hZ : Ideal.smoothZeroLocus (_root_.Ideal.span {f}) = {0} := by
    rw [Ideal.smoothZeroLocus_span]; ext x; simp [f]
  rintro ⟨_, g, hg_mem, hg_loj⟩
  rw [hZ] at hg_loj
  obtain ⟨a, rfl⟩ := _root_.Ideal.mem_span_singleton.mp hg_mem
  have ha_cd : _root_.ContDiff ℝ ∞ (ContMDiffMap.extendZero a) := by
    rw [← contDiffOn_univ]; exact ContMDiffMap.contDiffOn_extendZero a
  have hg_cd : _root_.ContDiff ℝ ∞ (ContMDiffMap.extendZero (f * a)) := by
    rw [← contDiffOn_univ]; exact ContMDiffMap.contDiffOn_extendZero (f * a)
  have hg_flat : ContDiff.IsInfinitelyFlatAt (ContMDiffMap.extendZero (f * a)) 0 := by
    rw [ContMDiffMap.extendZero_mul, ContMDiffMap.extendZero_ofContDiff_top]
    exact ContDiff.IsInfinitelyFlatAt.mul ContDiff.contDiff_expNegInvGlue_sq.contDiffAt
      ha_cd.contDiffAt ContDiff.isInfinitelyFlatAt_expNegInvGlue_sq
  exact not_hasLojasiewiczIneqOn_of_isInfinitelyFlatAt_zero hg_cd hg_flat hg_loj

end Witnesses

end RealizationAndWitnesses

end PaperLib
