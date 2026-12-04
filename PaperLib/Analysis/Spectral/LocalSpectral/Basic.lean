/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.SingleValuedExtension
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RieszLemma
import TauCeti.Analysis.Normed.Module.Dual.Spectrum
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# Local Spectral Theory, the Single-Valued Extension Property, and Local Spectral Radius

This module develops local spectral theory for bounded linear operators `T : X →L[ℂ] X` on a
complex Banach space `X` in Lean with standard axioms, following Laursen and Neumann (*An
Introduction to Local Spectral Theory*, 2000).

## Main declarations

* `PaperLib.ContinuousLinearMap.localResolventSet`,
  `PaperLib.ContinuousLinearMap.localSpectrum`: the local resolvent set $\rho_T(x)$ and local
  spectrum $\sigma_T(x) = (\rho_T(x))^c$, together with openness and compactness, inclusion
  $\sigma_T(x) \subseteq \sigma(T)$, scalar invariance, subadditivity, and commutant monotonicity.
* `PaperLib.ContinuousLinearMap.hasSVEP_iff_analyticOnNhd_global`,
  `PaperLib.ContinuousLinearMap.hasSVEP_iff_differentiableOn_global`,
  `PaperLib.ContinuousLinearMap.localResolventFun`: global characterizations of the single-valued
  extension property (reusing `ContinuousLinearMap.HasSVEP` from
  `PaperLib.Analysis.Fredholm.SingleValuedExtension`), uniqueness of local resolvents, the glued
  holomorphic local resolvent on $\rho_T(x)$, Finch's empty-local-spectrum criterion
  (`PaperLib.ContinuousLinearMap.HasSVEP.localSpectrum_eq_empty_iff`), and empty-interior and
  empty point-spectrum sufficient conditions.
* `PaperLib.ContinuousLinearMap.spectralSubspace`,
  `PaperLib.ContinuousLinearMap.HasDunfordPropertyC`,
  `PaperLib.ContinuousLinearMap.glocalSubspace`: analytic spectral subspaces $X_T(A)$, Dunford's
  property $(\mathrm{C})$ and its implication
  `PaperLib.ContinuousLinearMap.HasDunfordPropertyC.hasSVEP`, and glocal spectral subspaces
  $\mathcal{X}_T(F)$ with closed-set comparison and eigenvector membership.
* `PaperLib.ContinuousLinearMap.localSpectralRadius`,
  `PaperLib.ContinuousLinearMap.HasSVEP.localSpectralRadius_eq_iSup_localSpectrum`: the local
  spectral radius $r_T(x) = \limsup_{n \to \infty} \|T^n x\|^{1/n}$ and the Laursen--Neumann
  equality $r_T(x) = \sup_{\lambda \in \sigma_T(x)} |\lambda|$ under SVEP.

## References

* Kjeld B. Laursen and Michael M. Neumann, *An Introduction to Local Spectral Theory*,
  London Mathematical Society Monographs, New Series, Vol. 20, Oxford University Press, 2000.
  DOI: `10.1093/oso/9780198523819.001.0001`.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace _root_.ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace PaperLib.ContinuousLinearMap

/-! ### 1. Local Resolvent Set, Local Spectrum, and SVEP on Normed Spaces -/

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The **local resolvent set** $\rho_T(x)$ of a bounded linear operator $T \in \mathcal{B}(X)$ at
$x \in X$: the union of all open subsets $U \subseteq \mathbb{C}$ admitting a holomorphic map
$f : \mathbb{C} \to X$ on $U$ such that $(T - w \cdot I) (f w) = x$ for all $w \in U$. -/
def localResolventSet (T : X →L[ℂ] X) (x : X) : Set ℂ :=
  ⋃₀ {U : Set ℂ | IsOpen U ∧ ∃ f : ℂ → X, DifferentiableOn ℂ f U ∧
    ∀ w ∈ U, (T - w • (1 : X →L[ℂ] X)) (f w) = x}

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.localResolventSet`. -/
theorem localResolventSet_def (T : X →L[ℂ] X) (x : X) :
    localResolventSet T x =
      ⋃₀ {U : Set ℂ | IsOpen U ∧ ∃ f : ℂ → X, DifferentiableOn ℂ f U ∧
        ∀ w ∈ U, (T - w • (1 : X →L[ℂ] X)) (f w) = x} := by rfl

/-- Membership characterization of `localResolventSet` via open neighborhoods and `DifferentiableOn`
local resolvent functions. -/
@[grind =]
theorem mem_localResolventSet_iff {T : X →L[ℂ] X} {x : X} {z : ℂ} :
    z ∈ localResolventSet T x ↔
      ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
        ∃ f : ℂ → X, DifferentiableOn ℂ f U ∧
          ∀ w ∈ U, (T - w • (1 : X →L[ℂ] X)) (f w) = x := by
  simp only [localResolventSet, mem_sUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨U, ⟨hU, hf⟩, hz⟩ ↦ ⟨U, hU, hz, hf⟩, fun ⟨U, hU, hz, hf⟩ ↦ ⟨U, ⟨hU, hf⟩, hz⟩⟩

/-- If $U$ is open and $f : \mathbb{C} \to X$ is holomorphic on $U$ solving
$(T - w \cdot I)(f w) = x$, then $U \subseteq \rho_T(x)$. -/
theorem subset_localResolventSet_of_differentiableOn {T : X →L[ℂ] X} {x : X} {U : Set ℂ}
    (hU : IsOpen U) {f : ℂ → X} (hf : DifferentiableOn ℂ f U)
    (hsol : ∀ w ∈ U, (T - w • (1 : X →L[ℂ] X)) (f w) = x) :
    U ⊆ localResolventSet T x :=
  fun _ hz ↦ mem_localResolventSet_iff.mpr ⟨U, hU, hz, f, hf, hsol⟩

/-- The local resolvent set $\rho_T(x)$ is open in $\mathbb{C}$. -/
theorem isOpen_localResolventSet (T : X →L[ℂ] X) (x : X) :
    IsOpen (localResolventSet T x) :=
  isOpen_sUnion fun _ hU ↦ hU.1

/-- Unconditional uniqueness on the global resolvent set $\rho(T)$: any vector $y \in X$ solving
$(T - z \cdot I) y = x$ at $z \in \rho(T)$ equals $-R(z, T) x$, without assuming SVEP. -/
theorem eq_neg_resolvent_apply_of_sub_smul_eq {T : X →L[ℂ] X} {x y : X} {z : ℂ}
    (hz : z ∈ resolventSet ℂ T) (hy : (T - z • (1 : X →L[ℂ] X)) y = x) :
    y = -resolvent T z x := by
  have hsub : algebraMap ℂ (X →L[ℂ] X) z - T = -(T - z • (1 : X →L[ℂ] X)) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_sub]
  have happ : (algebraMap ℂ (X →L[ℂ] X) z - T) y = -x := by rw [hsub, neg_apply, hy]
  calc y = Ring.inverse (algebraMap ℂ (X →L[ℂ] X) z - T)
          ((algebraMap ℂ (X →L[ℂ] X) z - T) y) := (ringInverse_apply_apply hz y).symm
    _ = -resolvent T z x := by rw [happ, map_neg]; rfl

/-- Evaluation of $(T - z \cdot I)$ on $-R(z, T) x$ recovers $x$ for every $z \in \rho(T)$. -/
theorem sub_smul_neg_resolvent_apply (T : X →L[ℂ] X) (x : X) {z : ℂ}
    (hz : z ∈ resolventSet ℂ T) :
    (T - z • (1 : X →L[ℂ] X)) (-resolvent T z x) = x := by
  have hsub : T - z • (1 : X →L[ℂ] X) = -(algebraMap ℂ (X →L[ℂ] X) z - T) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_sub]
  rw [map_neg, hsub, neg_apply, neg_neg]
  change (((algebraMap ℂ (X →L[ℂ] X) z - T) *
    Ring.inverse (algebraMap ℂ (X →L[ℂ] X) z - T)) x) = x
  rw [Ring.mul_inverse_cancel _ hz, one_apply_eq_self]

/-- The **local spectrum** $\sigma_T(x) \coloneqq (\rho_T(x))^c$ of $T \in \mathcal{B}(X)$ at
$x \in X$. -/
def localSpectrum (T : X →L[ℂ] X) (x : X) : Set ℂ :=
  (localResolventSet T x)ᶜ

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.localSpectrum`. -/
theorem localSpectrum_def (T : X →L[ℂ] X) (x : X) :
    localSpectrum T x = (localResolventSet T x)ᶜ := by rfl

/-- A complex number $z$ belongs to $\sigma_T(x)$ if and only if $z \notin \rho_T(x)$. -/
@[simp, grind =]
theorem mem_localSpectrum_iff {T : X →L[ℂ] X} {x : X} {z : ℂ} :
    z ∈ localSpectrum T x ↔ z ∉ localResolventSet T x := Iff.rfl

/-- Complementarity between `localSpectrum` and `localResolventSet`. -/
@[simp]
theorem compl_localSpectrum (T : X →L[ℂ] X) (x : X) :
    (localSpectrum T x)ᶜ = localResolventSet T x :=
  compl_compl (localResolventSet T x)

/-- The local spectrum $\sigma_T(x)$ is closed in $\mathbb{C}$. -/
theorem isClosed_localSpectrum (T : X →L[ℂ] X) (x : X) :
    IsClosed (localSpectrum T x) :=
  (isOpen_localResolventSet T x).isClosed_compl

/-- At the zero vector, $\rho_T(0) = \mathbb{C}$. -/
@[simp]
theorem localResolventSet_zero (T : X →L[ℂ] X) :
    localResolventSet T 0 = Set.univ :=
  eq_univ_of_univ_subset <| subset_localResolventSet_of_differentiableOn isOpen_univ
    (differentiableOn_const 0) fun _ _ ↦ map_zero _

/-- At the zero vector, $\sigma_T(0) = \emptyset$. -/
@[simp]
theorem localSpectrum_zero (T : X →L[ℂ] X) :
    localSpectrum T 0 = ∅ := by
  rw [localSpectrum_def, localResolventSet_zero, compl_univ]

/-- Scaling by any scalar $c \in \mathbb{C}$ can only shrink the local spectrum:
$\sigma_T(c \cdot x) \subseteq \sigma_T(x)$. -/
theorem localSpectrum_smul_subset (T : X →L[ℂ] X) (c : ℂ) (x : X) :
    localSpectrum T (c • x) ⊆ localSpectrum T x := by
  refine compl_subset_compl.mpr fun z hz ↦ ?_
  obtain ⟨U, hU, hzU, f, hf, hsol⟩ := mem_localResolventSet_iff.mp hz
  exact mem_localResolventSet_iff.mpr ⟨U, hU, hzU, fun w ↦ c • f w, hf.const_smul c,
    fun w hw ↦ by rw [map_smul, hsol w hw]⟩

/-- Scaling by a nonzero scalar preserves the local resolvent set:
$\rho_T(c \cdot x) = \rho_T(x)$ for $c \ne 0$. -/
theorem localResolventSet_smul_of_ne_zero (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) (x : X) :
    localResolventSet T (c • x) = localResolventSet T x := by
  rw [← compl_localSpectrum, ← compl_localSpectrum, compl_inj_iff]
  refine Subset.antisymm (localSpectrum_smul_subset T c x) ?_
  simpa [smul_smul, inv_mul_cancel₀ hc] using localSpectrum_smul_subset T c⁻¹ (c • x)

/-- Scaling by a nonzero scalar preserves the local spectrum:
$\sigma_T(c \cdot x) = \sigma_T(x)$ for $c \ne 0$. -/
theorem localSpectrum_smul_of_ne_zero (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) (x : X) :
    localSpectrum T (c • x) = localSpectrum T x := by
  rw [localSpectrum_def, localResolventSet_smul_of_ne_zero T hc x, ← localSpectrum_def]

/-- Negation preserves the local spectrum: $\sigma_T(-x) = \sigma_T(x)$. -/
@[simp]
theorem localSpectrum_neg (T : X →L[ℂ] X) (x : X) :
    localSpectrum T (-x) = localSpectrum T x := by
  simpa using localSpectrum_smul_of_ne_zero T (c := -1) (by norm_num) x

/-- Subadditivity of local spectra: $\sigma_T(x + y) \subseteq \sigma_T(x) \cup \sigma_T(y)$. -/
theorem localSpectrum_add_subset (T : X →L[ℂ] X) (x y : X) :
    localSpectrum T (x + y) ⊆ localSpectrum T x ∪ localSpectrum T y := by
  rw [localSpectrum_def, localSpectrum_def, localSpectrum_def, ← compl_inter]
  refine compl_subset_compl.mpr fun z ⟨hzx, hzy⟩ ↦ ?_
  obtain ⟨U₁, hU₁, hz₁, f₁, hf₁, hsol₁⟩ := mem_localResolventSet_iff.mp hzx
  obtain ⟨U₂, hU₂, hz₂, f₂, hf₂, hsol₂⟩ := mem_localResolventSet_iff.mp hzy
  refine mem_localResolventSet_iff.mpr ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hz₁, hz₂⟩, f₁ + f₂,
    (hf₁.mono inter_subset_left).add (hf₂.mono inter_subset_right), fun w hw ↦ ?_⟩
  rw [Pi.add_apply, map_add, hsol₁ w hw.1, hsol₂ w hw.2]

/-- Every operator commuting with $T$ shrinks local spectra: if $S T = T S$, then
$\sigma_T(S x) \subseteq \sigma_T(x)$. -/
theorem localSpectrum_commute_subset {T S : X →L[ℂ] X} (hST : Commute S T) (x : X) :
    localSpectrum T (S x) ⊆ localSpectrum T x := by
  refine compl_subset_compl.mpr fun z hz ↦ ?_
  obtain ⟨U, hU, hzU, f, hf, hsol⟩ := mem_localResolventSet_iff.mp hz
  refine mem_localResolventSet_iff.mpr ⟨U, hU, hzU, S ∘ f,
    S.differentiable.comp_differentiableOn hf, fun w hw ↦ ?_⟩
  have hcomm : (T - w • (1 : X →L[ℂ] X)) (S (f w)) = S ((T - w • (1 : X →L[ℂ] X)) (f w)) := by
    have hSTx : T (S (f w)) = S (T (f w)) := DFunLike.congr_fun hST.eq.symm (f w)
    simp [sub_apply, hSTx]
  rw [Function.comp_apply, hcomm, hsol w hw]

/-- Global analytic characterization of `ContinuousLinearMap.HasSVEP` on any complex normed
space: $T$ has SVEP if and only if every `AnalyticOnNhd` solution of $(T - z \cdot I)(f z) = 0$
on any open set $U \subseteq \mathbb{C}$ vanishes identically on $U$. -/
theorem hasSVEP_iff_analyticOnNhd_global (T : X →L[ℂ] X) :
    T.HasSVEP ↔
      ∀ U : Set ℂ, IsOpen U → ∀ f : ℂ → X, AnalyticOnNhd ℂ f U →
        (∀ z ∈ U, (T - z • (1 : X →L[ℂ] X)) (f z) = 0) → ∀ z ∈ U, f z = 0 := by
  rw [hasSVEP_iff]
  constructor
  · intro hT U hU f hf hker z₀ hz₀
    obtain ⟨r, hr, hball⟩ := hasSVEPAt_iff.mp (hT z₀)
    exact hball (U ∩ Metric.ball z₀ r) (hU.inter Metric.isOpen_ball) inter_subset_right f
      (hf.mono inter_subset_left) (fun μ hμ ↦ hker μ hμ.1) z₀ ⟨hz₀, Metric.mem_ball_self hr⟩
  · intro hglobal z₀
    exact hasSVEPAt_iff.mpr ⟨1, zero_lt_one, fun V hV _ f hf hker μ hμ ↦
      hglobal V hV f hf hker μ hμ⟩

/-- Global holomorphic (`DifferentiableOn`) characterization of `ContinuousLinearMap.HasSVEP` on
a complex Banach space. -/
theorem hasSVEP_iff_differentiableOn_global [CompleteSpace X] (T : X →L[ℂ] X) :
    T.HasSVEP ↔
      ∀ U : Set ℂ, IsOpen U → ∀ f : ℂ → X, DifferentiableOn ℂ f U →
        (∀ z ∈ U, (T - z • (1 : X →L[ℂ] X)) (f z) = 0) → ∀ z ∈ U, f z = 0 := by
  rw [hasSVEP_iff_analyticOnNhd_global]
  constructor <;> intro h U hU f hf hker z hz
  · exact h U hU f ((Complex.analyticOnNhd_iff_differentiableOn hU).mpr hf) hker z hz
  · exact h U hU f ((Complex.analyticOnNhd_iff_differentiableOn hU).mp hf) hker z hz

/-- Under `HasSVEP` on a complex Banach space, any two local holomorphic resolvent solutions for
$x$ agree on the intersection of their open domains. -/
theorem HasSVEP.eqOn_of_local_resolvent [CompleteSpace X] {T : X →L[ℂ] X} (hT : T.HasSVEP)
    {x : X} {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) {f₁ f₂ : ℂ → X}
    (hf₁ : DifferentiableOn ℂ f₁ U₁) (hf₂ : DifferentiableOn ℂ f₂ U₂)
    (hsol₁ : ∀ w ∈ U₁, (T - w • (1 : X →L[ℂ] X)) (f₁ w) = x)
    (hsol₂ : ∀ w ∈ U₂, (T - w • (1 : X →L[ℂ] X)) (f₂ w) = x) :
    Set.EqOn f₁ f₂ (U₁ ∩ U₂) := fun z hz ↦ by
  have h0 := (hasSVEP_iff_differentiableOn_global T).mp hT (U₁ ∩ U₂) (hU₁.inter hU₂) (f₁ - f₂)
    ((hf₁.mono inter_subset_left).sub (hf₂.mono inter_subset_right))
    (fun w hw ↦ by rw [Pi.sub_apply, map_sub, hsol₁ w hw.1, hsol₂ w hw.2, sub_self]) z hz
  exact sub_eq_zero.mp h0

/-- Pointwise local resolvent function $f_x : \mathbb{C} \to X$ on $\rho_T(x)$ (extended by $0$
on $\sigma_T(x)$); under `HasSVEP` this function is uniquely determined and holomorphic across
the entire local resolvent set $\rho_T(x)$. -/
def localResolventFun (T : X →L[ℂ] X) (x : X) (z : ℂ) : X :=
  by
    classical
    exact if hz : z ∈ localResolventSet T x then
      (mem_localResolventSet_iff.mp hz).choose_spec.2.2.choose z
    else 0

/-- Pointwise resolvent identity $(T - z \cdot I)(f_x(z)) = x$ for every $z \in \rho_T(x)$. -/
theorem sub_smul_localResolventFun (T : X →L[ℂ] X) (x : X) {z : ℂ}
    (hz : z ∈ localResolventSet T x) :
    (T - z • (1 : X →L[ℂ] X)) (localResolventFun T x z) = x := by
  classical
  simp only [localResolventFun, hz, ↓reduceDIte]
  obtain ⟨_, hz₀, hU₀_ex⟩ := (mem_localResolventSet_iff.mp hz).choose_spec
  exact hU₀_ex.choose_spec.2 z hz₀

/-- Under `HasSVEP` on a complex Banach space, if $U$ is open and $f : \mathbb{C} \to X$ is
holomorphic on $U$ solving $(T - w \cdot I)(f w) = x$, then `localResolventFun T x` agrees with
$f$ throughout $U$. -/
theorem HasSVEP.localResolventFun_eq_of_differentiableOn [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : T.HasSVEP) {x : X} {U : Set ℂ} (hU : IsOpen U) {f : ℂ → X}
    (hf : DifferentiableOn ℂ f U) (hsol : ∀ w ∈ U, (T - w • (1 : X →L[ℂ] X)) (f w) = x)
    {z : ℂ} (hz : z ∈ U) :
    localResolventFun T x z = f z := by
  classical
  have hz_mem : z ∈ localResolventSet T x :=
    subset_localResolventSet_of_differentiableOn hU hf hsol hz
  simp only [localResolventFun, hz_mem, ↓reduceDIte]
  set U₀ := (mem_localResolventSet_iff.mp hz_mem).choose
  obtain ⟨hU₀, hz₀, hU₀_ex⟩ := (mem_localResolventSet_iff.mp hz_mem).choose_spec
  set f₀ := hU₀_ex.choose
  obtain ⟨hf₀, hsol₀⟩ := hU₀_ex.choose_spec
  exact HasSVEP.eqOn_of_local_resolvent hT hU₀ hU hf₀ hf hsol₀ hsol ⟨hz₀, hz⟩

/-- Under `HasSVEP` on a complex Banach space, `localResolventFun T x` is complex differentiable
on $\rho_T(x)$. -/
theorem HasSVEP.differentiableOn_localResolventFun [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : T.HasSVEP) (x : X) :
    DifferentiableOn ℂ (localResolventFun T x) (localResolventSet T x) := by
  intro z hz
  obtain ⟨U, hU, hzU, f, hf, hsol⟩ := mem_localResolventSet_iff.mp hz
  have heq : Set.EqOn (localResolventFun T x) f U :=
    fun w hw ↦ HasSVEP.localResolventFun_eq_of_differentiableOn hT hU hf hsol hw
  have hdiffU : DifferentiableOn ℂ (localResolventFun T x) U := hf.congr heq
  exact (hdiffU.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- If the interior of the point spectrum
$\{\lambda \in \mathbb{C} : \ker(T - \lambda I) \ne \bot\}$ is empty, then $T$ has SVEP. -/
theorem hasSVEP_of_interior_pointSpectrum_eq_empty (T : X →L[ℂ] X)
    (hint : interior {z : ℂ | LinearMap.ker (T - z • (1 : X →L[ℂ] X)).toLinearMap ≠ ⊥} = ∅) :
    T.HasSVEP := by
  rw [hasSVEP_iff_analyticOnNhd_global]
  intro U hU f hf hsol z hz
  let P : Set ℂ := {w : ℂ | LinearMap.ker (T - w • (1 : X →L[ℂ] X)).toLinearMap ≠ ⊥}
  have hdense : Dense Pᶜ := by
    rw [dense_iff_closure_eq, closure_compl, hint, compl_empty]
  by_contra hne
  have hpos : 0 < ‖f z‖ := norm_pos_iff.mpr hne
  have hcont : ContinuousWithinAt f U z := (hf z hz).continuousAt.continuousWithinAt
  have hev : f ⁻¹' ball (f z) ‖f z‖ ∈ 𝓝[U] z := hcont (ball_mem_nhds (f z) hpos)
  obtain ⟨V, hV_nhds, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨W, hW_sub, hW_open, hzW⟩ := _root_.mem_nhds_iff.mp hV_nhds
  obtain ⟨w, ⟨hwU, hwW⟩, hwP⟩ :=
    hdense.inter_open_nonempty (U ∩ W) (hU.inter hW_open) ⟨z, hz, hzW⟩
  have hker : LinearMap.ker (T - w • (1 : X →L[ℂ] X)).toLinearMap = ⊥ := not_ne_iff.mp hwP
  have hfw0 : f w = 0 := (LinearMap.ker_eq_bot'.mp hker) (f w) (hsol w hwU)
  have hlt : dist (f w) (f z) < ‖f z‖ := hV_sub ⟨hW_sub hwW, hwU⟩
  rw [hfw0, dist_zero_left] at hlt
  exact lt_irrefl _ hlt

/-- If $T - z \cdot I$ is injective for every $z \in \mathbb{C}$ (empty point spectrum), then
$T$ has SVEP. -/
theorem hasSVEP_of_pointSpectrum_eq_empty (T : X →L[ℂ] X)
    (hinj : ∀ z : ℂ, Function.Injective (T - z • (1 : X →L[ℂ] X))) :
    T.HasSVEP := by
  refine hasSVEP_of_interior_pointSpectrum_eq_empty T ?_
  have hemp : {z : ℂ | LinearMap.ker (T - z • (1 : X →L[ℂ] X)).toLinearMap ≠ ⊥} = ∅ := by
    ext z
    rw [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    exact LinearMap.ker_eq_bot.mpr (hinj z)
  rw [hemp, interior_empty]

/-! ### 2. Analytic Spectral Subspaces, Dunford's Property (C), and Glocal Subspaces -/

/-- The **analytic spectral subspace** $X_T(A) = \{x \in X : \sigma_T(x) \subseteq A\}$ of $T$
associated with a subset $A \subseteq \mathbb{C}$. -/
def spectralSubspace (T : X →L[ℂ] X) (A : Set ℂ) : Submodule ℂ X where
  carrier := {x : X | localSpectrum T x ⊆ A}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (localSpectrum_add_subset T x y).trans (union_subset hx hy)
  smul_mem' c {x} hx := (localSpectrum_smul_subset T c x).trans hx

/-- Definitional unfolding of the carrier of `PaperLib.ContinuousLinearMap.spectralSubspace`. -/
theorem coe_spectralSubspace (T : X →L[ℂ] X) (A : Set ℂ) :
    (spectralSubspace T A : Set X) = {x : X | localSpectrum T x ⊆ A} := by rfl

/-- Membership in `spectralSubspace T A` holds iff `localSpectrum T x ⊆ A`. -/
@[simp, grind =]
theorem mem_spectralSubspace_iff {T : X →L[ℂ] X} {A : Set ℂ} {x : X} :
    x ∈ spectralSubspace T A ↔ localSpectrum T x ⊆ A := Iff.rfl

/-- Monotonicity of `spectralSubspace T A` in $A \subseteq \mathbb{C}$. -/
@[gcongr]
theorem spectralSubspace_mono (T : X →L[ℂ] X) {A B : Set ℂ} (hAB : A ⊆ B) :
    spectralSubspace T A ≤ spectralSubspace T B :=
  fun _ hx ↦ hx.trans hAB

/-- Hyperinvariance of `spectralSubspace T A`: every operator $S$ commuting with $T$ maps
$X_T(A)$ into itself. -/
theorem map_mem_spectralSubspace_of_commute {T S : X →L[ℂ] X} (hST : Commute S T) {A : Set ℂ}
    {x : X} (hx : x ∈ spectralSubspace T A) :
    S x ∈ spectralSubspace T A :=
  (localSpectrum_commute_subset hST x).trans hx

/-- Invariance of `spectralSubspace T A` under $T$ itself. -/
theorem apply_mem_spectralSubspace (T : X →L[ℂ] X) {A : Set ℂ} {x : X}
    (hx : x ∈ spectralSubspace T A) :
    T x ∈ spectralSubspace T A :=
  map_mem_spectralSubspace_of_commute (Commute.refl T) hx

/-- **Dunford's property $(\mathrm{C})$**: for every closed subset $F \subseteq \mathbb{C}$, the
analytic spectral subspace $X_T(F)$ is closed in $X$. -/
def HasDunfordPropertyC (T : X →L[ℂ] X) : Prop :=
  ∀ F : Set ℂ, IsClosed F → IsClosed (spectralSubspace T F : Set X)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.HasDunfordPropertyC`. -/
theorem hasDunfordPropertyC_def (T : X →L[ℂ] X) :
    HasDunfordPropertyC T = ∀ F : Set ℂ, IsClosed F → IsClosed (spectralSubspace T F : Set X) := by
  rfl

/-- Logical characterization of `PaperLib.ContinuousLinearMap.HasDunfordPropertyC`. -/
@[grind =]
theorem hasDunfordPropertyC_iff (T : X →L[ℂ] X) :
    HasDunfordPropertyC T ↔ ∀ F : Set ℂ, IsClosed F → IsClosed (spectralSubspace T F : Set X) :=
  Iff.rfl

/-- The **glocal spectral subspace** $\mathcal{X}_T(F)$ of $T$ associated with
$F \subseteq \mathbb{C}$: the submodule of vectors $x \in X$ admitting a single holomorphic
function $f : \mathbb{C} \to X$ on $F^c$ solving $(T - z \cdot I)(f z) = x$ for all $z \in F^c$. -/
def glocalSubspace (T : X →L[ℂ] X) (F : Set ℂ) : Submodule ℂ X where
  carrier := {x : X | ∃ f : ℂ → X, DifferentiableOn ℂ f Fᶜ ∧
    ∀ z ∈ Fᶜ, (T - z • (1 : X →L[ℂ] X)) (f z) = x}
  zero_mem' := ⟨0, differentiableOn_const 0, fun _ _ ↦ map_zero _⟩
  add_mem' := by
    rintro x y ⟨f, hf, hfx⟩ ⟨g, hg, hgy⟩
    exact ⟨f + g, hf.add hg, fun z hz ↦ by rw [Pi.add_apply, map_add, hfx z hz, hgy z hz]⟩
  smul_mem' := by
    rintro c x ⟨f, hf, hfx⟩
    exact ⟨fun z ↦ c • f z, hf.const_smul c, fun z hz ↦ by rw [map_smul, hfx z hz]⟩

/-- Definitional unfolding of the carrier of `PaperLib.ContinuousLinearMap.glocalSubspace`. -/
theorem coe_glocalSubspace (T : X →L[ℂ] X) (F : Set ℂ) :
    (glocalSubspace T F : Set X) = {x : X | ∃ f : ℂ → X, DifferentiableOn ℂ f Fᶜ ∧
      ∀ z ∈ Fᶜ, (T - z • (1 : X →L[ℂ] X)) (f z) = x} := by rfl

/-- Membership characterization for `glocalSubspace T F`. -/
@[grind =]
theorem mem_glocalSubspace_iff {T : X →L[ℂ] X} {F : Set ℂ} {x : X} :
    x ∈ glocalSubspace T F ↔ ∃ f : ℂ → X, DifferentiableOn ℂ f Fᶜ ∧
      ∀ z ∈ Fᶜ, (T - z • (1 : X →L[ℂ] X)) (f z) = x := Iff.rfl

/-- Monotonicity of `glocalSubspace T F` in $F \subseteq \mathbb{C}$. -/
@[gcongr]
theorem glocalSubspace_mono (T : X →L[ℂ] X) {F G : Set ℂ} (hFG : F ⊆ G) :
    glocalSubspace T F ≤ glocalSubspace T G := by
  rintro x ⟨f, hf, hsol⟩
  have hc : Gᶜ ⊆ Fᶜ := compl_subset_compl.mpr hFG
  exact ⟨f, hf.mono hc, fun z hz ↦ hsol z (hc hz)⟩

/-- Hyperinvariance of `glocalSubspace T F`: every operator $S$ commuting with $T$ maps
$\mathcal{X}_T(F)$ into itself. -/
theorem map_mem_glocalSubspace_of_commute {T S : X →L[ℂ] X} (hST : Commute S T) {F : Set ℂ}
    {x : X} (hx : x ∈ glocalSubspace T F) :
    S x ∈ glocalSubspace T F := by
  obtain ⟨f, hf, hsol⟩ := hx
  refine ⟨S ∘ f, S.differentiable.comp_differentiableOn hf, fun z hz ↦ ?_⟩
  have hcomm : (T - z • (1 : X →L[ℂ] X)) (S (f z)) = S ((T - z • (1 : X →L[ℂ] X)) (f z)) := by
    have hSTx : T (S (f z)) = S (T (f z)) := DFunLike.congr_fun hST.eq.symm (f z)
    simp [sub_apply, hSTx]
  rw [Function.comp_apply, hcomm, hsol z hz]

/-- For every closed set $F \subseteq \mathbb{C}$, $\mathcal{X}_T(F) \le X_T(F)$. -/
theorem glocalSubspace_le_spectralSubspace (T : X →L[ℂ] X) {F : Set ℂ} (hF : IsClosed F) :
    glocalSubspace T F ≤ spectralSubspace T F := by
  rintro x ⟨f, hf, hsol⟩
  rw [mem_spectralSubspace_iff, localSpectrum_def, compl_subset_comm]
  exact subset_localResolventSet_of_differentiableOn hF.isOpen_compl hf hsol

/-- Under `HasSVEP` on a complex Banach space, $\mathcal{X}_T(F) = X_T(F)$ for every closed
subset $F \subseteq \mathbb{C}$. -/
theorem HasSVEP.glocalSubspace_eq_spectralSubspace [CompleteSpace X] {T : X →L[ℂ] X}
    (hT : T.HasSVEP) {F : Set ℂ} (hF : IsClosed F) :
    glocalSubspace T F = spectralSubspace T F := by
  refine le_antisymm (glocalSubspace_le_spectralSubspace T hF) fun x hx ↦ ?_
  have hsub : Fᶜ ⊆ localResolventSet T x := compl_subset_comm.mp hx
  exact ⟨localResolventFun T x, (HasSVEP.differentiableOn_localResolventFun hT x).mono hsub,
    fun z hz ↦ sub_smul_localResolventFun T x (hsub hz)⟩

/-- **Eigenvector glocal membership**: if $T x = \mu x$, then $x \in \mathcal{X}_T(\{\mu\})$,
witnessed by $z \mapsto (\mu - z)^{-1} x$ on $\{\mu\}^c$. -/
theorem mem_glocalSubspace_singleton_of_apply_eq_smul {T : X →L[ℂ] X} {x : X} {μ : ℂ}
    (hx : T x = μ • x) :
    x ∈ glocalSubspace T {μ} := by
  refine ⟨fun z ↦ (μ - z)⁻¹ • x, ?_, fun z hz ↦ ?_⟩
  · refine ((differentiableOn_const μ).sub differentiableOn_id).inv
      (fun z hz ↦ sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hz))) |>.smul_const x
  · have hne : μ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hz))
    rw [map_smul, sub_apply, hx, smul_apply, one_apply_eq_self, ← sub_smul, inv_smul_smul₀ hne]

/-- If $T x = \mu x$, then $\sigma_T(x) \subseteq \{\mu\}$. -/
theorem localSpectrum_subset_singleton_of_apply_eq_smul {T : X →L[ℂ] X} {x : X} {μ : ℂ}
    (hx : T x = μ • x) :
    localSpectrum T x ⊆ {μ} :=
  glocalSubspace_le_spectralSubspace T isClosed_singleton
    (mem_glocalSubspace_singleton_of_apply_eq_smul hx)

/-- The **local spectral radius** of $T \in \mathcal{B}(X)$ at $x \in X$:
$r_T(x) = \limsup_{n \to \infty} \|T^n x\|_+^{1/n} \in [0, \infty]$. -/
def localSpectralRadius (T : X →L[ℂ] X) (x : X) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ (‖(T ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.localSpectralRadius`. -/
theorem localSpectralRadius_def (T : X →L[ℂ] X) (x : X) :
    localSpectralRadius T x =
      limsup (fun n : ℕ ↦ (‖(T ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by rfl

/-- Equivalent norm-based formula for `PaperLib.ContinuousLinearMap.localSpectralRadius`. -/
theorem localSpectralRadius_eq_limsup_norm (T : X →L[ℂ] X) (x : X) :
    localSpectralRadius T x =
      limsup (fun n : ℕ ↦ ENNReal.ofReal (‖(T ^ n) x‖ ^ (1 / (n : ℝ)))) atTop := by
  rw [localSpectralRadius_def]
  congr 1; ext n
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
    ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

private lemma tendsto_coe_nnreal_rpow_one_div_atTop {c : ℝ≥0} (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ (c : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  have hreal : Tendsto (fun n : ℕ ↦ (c : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 ((c : ℝ) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hc_pos.ne').tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  rw [Real.rpow_zero] at hreal
  have hnn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((c : ℝ) ^ (1 / (n : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal 1)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  rw [ENNReal.ofReal_one] at hnn
  refine hnn.congr fun n ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_pos hc_pos, ENNReal.ofReal_coe_nnreal]

private lemma limsup_nnnorm_rpow_one_div_le_of_le {u v : ℕ → ℝ≥0} {C : ℝ≥0}
    (hle : ∀ n : ℕ, v n ≤ C * u n) :
    limsup (fun n : ℕ ↦ (v n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤
      limsup (fun n : ℕ ↦ (u n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by
  let C' : ℝ≥0 := max C 1
  have hC' : C' ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
  have hlim : Tendsto (fun n : ℕ ↦ (C' : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
    tendsto_coe_nnreal_rpow_one_div_atTop hC'
  have hbound : (fun n : ℕ ↦ (v n : ℝ≥0∞) ^ (1 / (n : ℝ))) ≤ᶠ[atTop]
      fun n : ℕ ↦ (C' : ℝ≥0∞) ^ (1 / (n : ℝ)) * (u n : ℝ≥0∞) ^ (1 / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n _
    have hexp : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    calc (v n : ℝ≥0∞) ^ (1 / (n : ℝ))
        ≤ ((C' * u n : ℝ≥0) : ℝ≥0∞) ^ (1 / (n : ℝ)) := by
          gcongr
          exact (hle n).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) bot_le)
      _ = (C' : ℝ≥0∞) ^ (1 / (n : ℝ)) * (u n : ℝ≥0∞) ^ (1 / (n : ℝ)) := by
          rw [ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hexp]
  calc limsup (fun n : ℕ ↦ (v n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop
      ≤ limsup (fun n : ℕ ↦ (C' : ℝ≥0∞) ^ (1 / (n : ℝ)) *
          (u n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := limsup_le_limsup hbound
    _ ≤ limsup (fun n : ℕ ↦ (C' : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop *
          limsup (fun n : ℕ ↦ (u n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by
        refine ENNReal.limsup_mul_le' (Or.inl ?_) (Or.inl ?_)
        · rw [hlim.limsup_eq]; exact one_ne_zero
        · rw [hlim.limsup_eq]; exact ENNReal.one_ne_top
    _ = limsup (fun n : ℕ ↦ (u n : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by
        rw [hlim.limsup_eq, one_mul]

/-- Comparison principle for local spectral radii: if $\|S^n y\|_+ \le C \|T^n x\|_+$ for all
$n \in \mathbb{N}$, then $r_S(y) \le r_T(x)$. -/
theorem localSpectralRadius_le_of_nnnorm_pow_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} {x : X} {y : Y} {C : ℝ≥0}
    (hle : ∀ n : ℕ, ‖(S ^ n) y‖₊ ≤ C * ‖(T ^ n) x‖₊) :
    localSpectralRadius S y ≤ localSpectralRadius T x :=
  limsup_nnnorm_rpow_one_div_le_of_le hle

/-- At the zero vector, $r_T(0) = 0$. -/
@[simp]
theorem localSpectralRadius_zero (T : X →L[ℂ] X) :
    localSpectralRadius T 0 = 0 := by
  rw [localSpectralRadius_def]
  have htend : Tendsto (fun n : ℕ ↦ (‖(T ^ n) (0 : X)‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
      rw [map_zero, nnNorm_zero, ENNReal.coe_zero, one_div, ENNReal.zero_rpow_of_pos hpos]
  exact htend.limsup_eq

/-- The local spectral radius is bounded above by the operator norm: $r_T(x) \le \|T\|_+$. -/
theorem localSpectralRadius_le_nnnorm (T : X →L[ℂ] X) (x : X) :
    localSpectralRadius T x ≤ ‖T‖₊ := by
  have hpow_le : ∀ n : ℕ, n ≠ 0 → ‖T ^ n‖₊ ≤ ‖T‖₊ ^ n := by
    intro n hn
    induction n with
    | zero => exact absurd rfl hn
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · calc ‖T ^ (k + 1)‖₊ = ‖T ^ k * T‖₊ := by rw [pow_succ]
          _ ≤ ‖T ^ k‖₊ * ‖T‖₊ := opNNNorm_comp_le (T ^ k) T
          _ ≤ ‖T‖₊ ^ k * ‖T‖₊ := by gcongr; exact ih hk
          _ = ‖T‖₊ ^ (k + 1) := (pow_succ ‖T‖₊ k).symm
  have hbound : (fun n : ℕ ↦ (‖(T ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) ≤ᶠ[atTop]
      fun n : ℕ ↦ ((max ‖x‖₊ 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / (n : ℝ)) *
        ((‖T‖₊ ^ n : ℝ≥0) : ℝ≥0∞) ^ (1 / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hexp : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have h1 : ‖(T ^ n) x‖₊ ≤ max ‖x‖₊ 1 * ‖T‖₊ ^ n := by
      calc ‖(T ^ n) x‖₊ ≤ ‖T ^ n‖₊ * ‖x‖₊ := (T ^ n).le_opNNNorm x
        _ ≤ ‖T‖₊ ^ n * max ‖x‖₊ 1 := by gcongr; exacts [hpow_le n hn.ne', le_max_left _ _]
        _ = max ‖x‖₊ 1 * ‖T‖₊ ^ n := mul_comm _ _
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hexp, ← ENNReal.coe_mul]
    gcongr
  have hlim1 : Tendsto (fun n : ℕ ↦ ((max ‖x‖₊ 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
    tendsto_coe_nnreal_rpow_one_div_atTop (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
  have hlim2 : Tendsto (fun n : ℕ ↦ ((‖T‖₊ ^ n : ℝ≥0) : ℝ≥0∞) ^ (1 / (n : ℝ)))
      atTop (𝓝 (‖T‖₊ : ℝ≥0∞)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [ENNReal.coe_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        mul_one_div_cancel hn0, ENNReal.rpow_one]
  calc localSpectralRadius T x
      ≤ limsup (fun n : ℕ ↦ ((max ‖x‖₊ 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / (n : ℝ)) *
          ((‖T‖₊ ^ n : ℝ≥0) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := limsup_le_limsup hbound
    _ ≤ limsup (fun n : ℕ ↦ ((max ‖x‖₊ 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop *
          limsup (fun n : ℕ ↦ ((‖T‖₊ ^ n : ℝ≥0) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by
        refine ENNReal.limsup_mul_le' (Or.inl ?_) (Or.inl ?_)
        · rw [hlim1.limsup_eq]; exact one_ne_zero
        · rw [hlim1.limsup_eq]; exact ENNReal.one_ne_top
    _ = ‖T‖₊ := by rw [hlim1.limsup_eq, hlim2.limsup_eq, one_mul]

/-- Scaling by a nonzero scalar preserves the local spectral radius:
$r_T(c \cdot x) = r_T(x)$ for $c \ne 0$. -/
theorem localSpectralRadius_smul_of_ne_zero (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) (x : X) :
    localSpectralRadius T (c • x) = localSpectralRadius T x := by
  have hle : ∀ (a : ℂ) (y : X), localSpectralRadius T (a • y) ≤ localSpectralRadius T y :=
    fun a y ↦ localSpectralRadius_le_of_nnnorm_pow_le (C := ‖a‖₊) fun n ↦ by
      rw [map_smul, nnNorm_smul]
  refine le_antisymm (hle c x) ?_
  simpa [smul_smul, inv_mul_cancel₀ hc] using hle c⁻¹ (c • x)

private def localNeumannSeries (T : X →L[ℂ] X) (x : X) : FormalMultilinearSeries ℂ ℂ X :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((T ^ n) x)

private lemma localNeumannSeries_norm (T : X →L[ℂ] X) (x : X) (n : ℕ) :
    ‖localNeumannSeries T x n‖₊ = ‖(T ^ n) x‖₊ := by
  rw [localNeumannSeries, ← norm_toNNReal, ContinuousMultilinearMap.norm_mkPiRing, norm_toNNReal]

private lemma radius_inv_localNeumannSeries (T : X →L[ℂ] X) (x : X) :
    (localNeumannSeries T x).radius⁻¹ = localSpectralRadius T x := by
  rw [(localNeumannSeries T x).radius_inv_eq_limsup, localSpectralRadius_def]
  congr 1; ext n
  rw [localNeumannSeries_norm, ENNReal.coe_rpow_of_nonneg _ (by positivity)]

end Normed

/-! ### 3. Banach-Space Theorems: Global Spectrum, Finch's Criterion, and Property (C) -/

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Equivalent characterization of `localResolventSet` via `AnalyticOnNhd` local resolvent
functions on open neighborhoods. -/
theorem mem_localResolventSet_iff_analyticOnNhd {T : X →L[ℂ] X} {x : X} {z : ℂ} :
    z ∈ localResolventSet T x ↔
      ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
        ∃ f : ℂ → X, AnalyticOnNhd ℂ f U ∧
          ∀ w ∈ U, (T - w • (1 : X →L[ℂ] X)) (f w) = x := by
  rw [mem_localResolventSet_iff]
  refine exists_congr fun U ↦ and_congr_right fun hU ↦ and_congr_right fun _ ↦
    exists_congr fun f ↦ and_congr_left fun _ ↦ (Complex.analyticOnNhd_iff_differentiableOn hU).symm

/-- Pointwise germ characterization of `localResolventSet` via `AnalyticAt` and local eventual
solutions of $(T - w \cdot I)(f w) = x$. -/
theorem mem_localResolventSet_iff_analyticAt {T : X →L[ℂ] X} {x : X} {z : ℂ} :
    z ∈ localResolventSet T x ↔
      ∃ f : ℂ → X, AnalyticAt ℂ f z ∧
        ∀ᶠ w in 𝓝 z, (T - w • (1 : X →L[ℂ] X)) (f w) = x := by
  rw [mem_localResolventSet_iff_analyticOnNhd]
  constructor
  · rintro ⟨U, hU, hz, f, hf, hsol⟩
    exact ⟨f, hf z hz, Filter.eventually_of_mem (hU.mem_nhds hz) hsol⟩
  · rintro ⟨f, hf, hsol⟩
    obtain ⟨V, hV_mem, hV_an⟩ := hf.exists_mem_nhds_analyticOnNhd
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hV_mem hsol)
    exact ⟨U, hU_open, hzU, f, hV_an.mono fun w hw ↦ (hU_sub hw).1, fun w hw ↦ (hU_sub hw).2⟩

/-- Under `HasSVEP`, `localResolventFun T x` is analytic on $\rho_T(x)$. -/
theorem HasSVEP.analyticOnNhd_localResolventFun {T : X →L[ℂ] X} (hT : T.HasSVEP) (x : X) :
    AnalyticOnNhd ℂ (localResolventFun T x) (localResolventSet T x) :=
  (Complex.analyticOnNhd_iff_differentiableOn (isOpen_localResolventSet T x)).mpr
    (HasSVEP.differentiableOn_localResolventFun hT x)

/-- The global resolvent set $\rho(T) = (\sigma(T))^c$ is contained in $\rho_T(x)$ for every
$x \in X$. -/
theorem resolventSet_subset_localResolventSet (T : X →L[ℂ] X) (x : X) :
    (spectrum ℂ T)ᶜ ⊆ localResolventSet T x := by
  have hopen : IsOpen (spectrum ℂ T)ᶜ := (spectrum.isClosed (𝕜 := ℂ) T).isOpen_compl
  refine subset_localResolventSet_of_differentiableOn hopen
    (f := fun z ↦ -resolvent T z x) (fun z hz ↦ ?_)
    (fun z hz ↦ sub_smul_neg_resolvent_apply T x (spectrum.notMem_iff.mp hz))
  have hz' : z ∈ resolventSet ℂ T := spectrum.notMem_iff.mp hz
  have hderiv : HasDerivAt (resolvent T) (-resolvent T z ^ (2 : ℕ)) z :=
    spectrum.hasDerivAt_resolvent_const_left hz'
  have heval : DifferentiableAt ℂ (fun A : X →L[ℂ] X ↦ -(A x)) (resolvent T z) :=
    ((_root_.ContinuousLinearMap.apply ℂ X x).differentiableAt).neg
  exact (heval.comp z hderiv.differentiableAt).differentiableWithinAt

/-- Every local spectrum is contained in the global spectrum: $\sigma_T(x) \subseteq \sigma(T)$. -/
theorem localSpectrum_subset_spectrum (T : X →L[ℂ] X) (x : X) :
    localSpectrum T x ⊆ spectrum ℂ T :=
  compl_subset_comm.mp (resolventSet_subset_localResolventSet T x)

/-- The local spectrum $\sigma_T(x)$ is compact in $\mathbb{C}$. -/
theorem isCompact_localSpectrum (T : X →L[ℂ] X) (x : X) :
    IsCompact (localSpectrum T x) :=
  (spectrum.isCompact T).of_isClosed_subset (isClosed_localSpectrum T x)
    (localSpectrum_subset_spectrum T x)

/-- On the global resolvent set $\rho(T)$, `localResolventFun T x z = -resolvent T z x`. -/
theorem localResolventFun_eq_neg_resolvent (T : X →L[ℂ] X) (x : X)
    {z : ℂ} (hz : z ∈ resolventSet ℂ T) :
    localResolventFun T x z = -resolvent T z x := by
  have hz_compl : z ∈ (spectrum ℂ T)ᶜ := spectrum.notMem_iff.mpr hz
  exact eq_neg_resolvent_apply_of_sub_smul_eq hz
    (sub_smul_localResolventFun T x (resolventSet_subset_localResolventSet T x hz_compl))

private lemma subset_localResolventSet_apply_of_sub_smul_const {T : X →L[ℂ] X} {U : Set ℂ}
    (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {f : ℂ → X} (hf : DifferentiableOn ℂ f U) {m : X}
    (hsol : ∀ w ∈ U, (T - w • (1 : X →L[ℂ] X)) (f w) = m) :
    U ⊆ localResolventSet T (f z₀) := by
  have hd : DifferentiableOn ℂ (dslope f z₀) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hz₀)).mpr hf
  refine subset_localResolventSet_of_differentiableOn hU hd fun w hw ↦ ?_
  have hformula : ∀ u ∈ U, u ≠ z₀ → (T - u • (1 : X →L[ℂ] X)) (dslope f z₀ u) = f z₀ := by
    intro u huU hu_ne
    have hne : u - z₀ ≠ 0 := sub_ne_zero.mpr hu_ne
    rw [dslope_of_ne f hu_ne, slope_def_module, map_smul, map_sub, hsol u huU, ← hsol z₀ hz₀]
    simp only [sub_apply, smul_apply]
    calc (u - z₀)⁻¹ • (T (f z₀) - z₀ • (1 : X →L[ℂ] X) (f z₀) -
            (T (f z₀) - u • (1 : X →L[ℂ] X) (f z₀)))
        = (u - z₀)⁻¹ • ((u - z₀) • f z₀) := by
          congr 1
          rw [one_apply_eq_self, sub_sub_sub_cancel_left, ← sub_smul]
      _ = f z₀ := inv_smul_smul₀ hne (f z₀)
  by_cases hwz : w = z₀
  · subst hwz
    have hcont : ContinuousOn (fun u : ℂ ↦ (T - u • (1 : X →L[ℂ] X)) (dslope f w u)) U :=
      (T.continuous.comp_continuousOn hd.continuousOn).sub (continuousOn_id.smul hd.continuousOn)
    have hacc : Tendsto (fun u : ℂ ↦ (T - u • (1 : X →L[ℂ] X)) (dslope f w u))
        (𝓝[≠] w) (𝓝 ((T - w • (1 : X →L[ℂ] X)) (dslope f w w))) :=
      (hcont.continuousAt (hU.mem_nhds hw)).continuousWithinAt
    have hacc' : Tendsto (fun u : ℂ ↦ (T - u • (1 : X →L[ℂ] X)) (dslope f w u))
        (𝓝[≠] w) (𝓝 (f w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hw), self_mem_nhdsWithin]
        with u huU hu_ne using (hformula u huU hu_ne).symm
    exact tendsto_nhds_unique hacc hacc'
  · exact hformula w hw hwz

/-- **Finch's empty-local-spectrum criterion**: $T$ has SVEP if and only if every vector with
empty local spectrum is zero. -/
theorem hasSVEP_iff_forall_localSpectrum_eq_empty (T : X →L[ℂ] X) :
    T.HasSVEP ↔ ∀ x : X, localSpectrum T x = ∅ → x = 0 := by
  constructor
  · intro hT x hx
    have hres : localResolventSet T x = Set.univ := by
      rw [← compl_localSpectrum, hx, compl_empty]
    have hentire : Differentiable ℂ (localResolventFun T x) := by
      rw [← differentiableOn_univ, ← hres]
      exact HasSVEP.differentiableOn_localResolventFun hT x
    have htend : Tendsto (localResolventFun T x) (Filter.cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      have hR : Tendsto (fun z : ℂ ↦ -resolvent T z x) (Bornology.cobounded ℂ) (𝓝 0) := by
        simpa using (((_root_.ContinuousLinearMap.apply ℂ X x).continuous.tendsto 0).comp
          (spectrum.resolvent_tendsto_cobounded T (𝕜 := ℂ))).neg
      refine hR.congr' ?_
      have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, ‖T‖ < ‖z‖ :=
        tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖T‖
      filter_upwards [hev] with z hz
      have hz_res : z ∈ resolventSet ℂ T := by
        refine spectrum.mem_resolventSet_of_spectralRadius_lt ?_
        calc spectralRadius ℂ T ≤ ‖T‖₊ := spectralRadius_le_nnNorm (𝕜 := ℂ) T
          _ < ‖z‖₊ := ENNReal.coe_lt_coe.mpr hz
      exact (localResolventFun_eq_neg_resolvent T x hz_res).symm
    have hzero : localResolventFun T x = Function.const ℂ 0 :=
      hentire.eq_const_of_tendsto_cocompact htend
    have h0_mem : (0 : ℂ) ∈ localResolventSet T x := by rw [hres]; trivial
    have hx_eq := sub_smul_localResolventFun T x h0_mem
    rw [hzero, Function.const_apply, map_zero] at hx_eq
    exact hx_eq.symm
  · intro hemp
    rw [hasSVEP_iff_differentiableOn_global]
    intro U hU f hf hsol z₀ hz₀
    apply hemp (f z₀)
    rw [localSpectrum_def, compl_empty_iff]
    refine eq_univ_iff_forall.mpr fun w ↦ ?_
    by_cases hw : w = z₀
    · subst hw
      exact subset_localResolventSet_apply_of_sub_smul_const hU hz₀ hf hsol hz₀
    · have hopen : IsOpen ({z₀}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      refine subset_localResolventSet_of_differentiableOn hopen
        (f := fun u ↦ (z₀ - u)⁻¹ • f z₀) ?_ ?_ (mem_compl_singleton_iff.mpr hw)
      · refine ((differentiableOn_const z₀).sub differentiableOn_id).inv
          (fun u hu ↦ sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hu))) |>.smul_const _
      · intro u hu
        have hne : z₀ - u ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hu))
        have hTf : T (f z₀) = z₀ • f z₀ := by
          have h0 := hsol z₀ hz₀
          rwa [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at h0
        rw [map_smul, sub_apply, hTf, smul_apply, one_apply_eq_self, ← sub_smul,
          inv_smul_smul₀ hne]

/-- Under `HasSVEP`, $\sigma_T(x) = \emptyset$ if and only if $x = 0$. -/
theorem HasSVEP.localSpectrum_eq_empty_iff {T : X →L[ℂ] X} (hT : T.HasSVEP) {x : X} :
    localSpectrum T x = ∅ ↔ x = 0 :=
  ⟨(hasSVEP_iff_forall_localSpectrum_eq_empty T).mp hT x, fun hx ↦ hx ▸ localSpectrum_zero T⟩

/-- Under `HasSVEP`, every nonzero vector has nonempty local spectrum. -/
theorem HasSVEP.localSpectrum_nonempty_of_ne_zero {T : X →L[ℂ] X} (hT : T.HasSVEP) {x : X}
    (hx : x ≠ 0) :
    (localSpectrum T x).Nonempty :=
  nonempty_iff_ne_empty.mpr (mt (HasSVEP.localSpectrum_eq_empty_iff hT).mp hx)

/-- Intersecting $A$ with $\sigma(T)$ does not change $X_T(A)$:
$X_T(A) = X_T(A \cap \sigma(T))$. -/
theorem spectralSubspace_inter_spectrum (T : X →L[ℂ] X) (A : Set ℂ) :
    spectralSubspace T A = spectralSubspace T (A ∩ spectrum ℂ T) := by
  ext x
  simp only [mem_spectralSubspace_iff, subset_inter_iff]
  exact ⟨fun hx ↦ ⟨hx, localSpectrum_subset_spectrum T x⟩, fun hx ↦ hx.1⟩

/-- The spectral subspace of the full spectrum is the whole space: $X_T(\sigma(T)) = \top$. -/
@[simp]
theorem spectralSubspace_spectrum_eq_top (T : X →L[ℂ] X) :
    spectralSubspace T (spectrum ℂ T) = ⊤ := by
  ext x
  simp [localSpectrum_subset_spectrum T x]

private lemma subsingleton_of_forall_surjective_sub_smul {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] [CompleteSpace M] (A : M →L[ℂ] M)
    (hsurj : ∀ z : ℂ, Function.Surjective (A - z • (1 : M →L[ℂ] M))) :
    Subsingleton M := by
  by_contra hnot
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hnot
  let S : Set ℂ := (spectrum ℂ A)ᶜ
  have hS_open : IsOpen S := (spectrum.isClosed (𝕜 := ℂ) A).isOpen_compl
  have hS_ne : S.Nonempty := by
    refine ⟨((‖A‖ + 1 : ℝ) : ℂ), spectrum.notMem_iff.mpr
      (spectrum.mem_resolventSet_of_spectralRadius_lt ?_)⟩
    calc spectralRadius ℂ A ≤ ‖A‖₊ := spectralRadius_le_nnNorm (𝕜 := ℂ) A
      _ < ‖((‖A‖ + 1 : ℝ) : ℂ)‖₊ := by
        apply ENNReal.coe_lt_coe.mpr
        change ‖A‖ < ‖((‖A‖ + 1 : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [norm_nonneg A]
  have hSc_open : IsOpen Sᶜ := by
    rw [Metric.isOpen_iff]
    intro z₀ hz₀
    have hrange : (A - z₀ • (1 : M →L[ℂ] M)).range = ⊤ :=
      LinearMap.range_eq_top.mpr (hsurj z₀)
    let R := (A - z₀ • (1 : M →L[ℂ] M)).nonlinearRightInverseOfSurjective hrange
    have hRpos : 0 < (R.nnNorm : ℝ) :=
      NNReal.coe_pos.mpr ((A - z₀ • (1 : M →L[ℂ] M)).nonlinearRightInverseOfSurjective_nnNorm_pos
        hrange)
    refine ⟨(2 * (R.nnNorm : ℝ))⁻¹, by positivity, fun z hz hzS ↦ hz₀ ?_⟩
    have hdist : ‖z - z₀‖ < (2 * (R.nnNorm : ℝ))⁻¹ := by rwa [mem_ball, dist_eq_norm] at hz
    have hbij_z : Function.Bijective (A - z • (1 : M →L[ℂ] M)) := by
      have hu : IsUnit (z • (1 : M →L[ℂ] M) - A) := by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact spectrum.notMem_iff.mp hzS
      have hu' : IsUnit (A - z • (1 : M →L[ℂ] M)) := by
        rw [← neg_sub]; exact hu.neg
      exact _root_.ContinuousLinearMap.isUnit_iff_bijective.mp hu'
    let Astar : StrongDual ℂ M →L[ℂ] StrongDual ℂ M := precomp ℂ A
    have hshift : ∀ w : ℂ, precomp ℂ (A - w • (1 : M →L[ℂ] M)) =
        Astar - w • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M) := fun w ↦ by
      ext φ m
      simp only [precomp_apply, comp_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub,
        map_smul, Astar]
    have hbij_dual_z : Function.Bijective
        (Astar - z • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) := by
      rw [← hshift z]
      exact (bijective_precomp_iff (A - z • (1 : M →L[ℂ] M))).mpr hbij_z
    have hlow_z₀ : ∀ φ : StrongDual ℂ M,
        ‖φ‖ ≤ (R.nnNorm : ℝ) * ‖(Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ‖ := by
      intro φ
      refine _root_.ContinuousLinearMap.opNorm_le_bound φ (by positivity) fun y ↦ ?_
      have hy : (A - z₀ • (1 : M →L[ℂ] M)) (R y) = y := R.right_inv y
      have hφ : φ y = ((Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ) (R y) := by
        rw [← hshift z₀, precomp_apply, comp_apply, hy]
      calc ‖φ y‖ = ‖((Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ) (R y)‖ := by
            rw [hφ]
        _ ≤ ‖(Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ‖ * ‖R y‖ :=
            _root_.ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖(Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ‖ *
            ((R.nnNorm : ℝ) * ‖y‖) := by gcongr; exact R.bound y
        _ = (R.nnNorm : ℝ) * ‖(Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ‖ *
            ‖y‖ := by ring
    have hlow_z : ∀ φ : StrongDual ℂ M,
        ‖φ‖ ≤ (2 * (R.nnNorm : ℝ)) *
          ‖(Astar - z • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ‖ := by
      intro φ
      have hdiff_eq : (Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ =
          (Astar - z • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ + (z - z₀) • φ := by
        ext m
        simp only [sub_apply, smul_apply, one_apply_eq_self, add_apply, sub_smul]
        abel
      have h1 := hlow_z₀ φ
      have h2 : ‖(Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ‖ ≤
          ‖(Astar - z • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) φ‖ + ‖z - z₀‖ * ‖φ‖ := by
        rw [hdiff_eq]
        exact (norm_add_le _ _).trans (by rw [norm_smul])
      have h3 : (R.nnNorm : ℝ) * ‖z - z₀‖ ≤ 1 / 2 := by
        have hlt_mul := mul_lt_mul_of_pos_left hdist hRpos
        have hcancel : (R.nnNorm : ℝ) * (2 * (R.nnNorm : ℝ))⁻¹ = 1 / 2 := by
          field_simp
        linarith
      nlinarith [norm_nonneg φ]
    have hpert_surj : Function.Surjective
        (Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) := by
      have heq_pert : (Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)).toLinearMap =
          (Astar - z • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)).toLinearMap +
            ((z - z₀) • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)).toLinearMap := by
        ext φ x
        simp only [coe_coe, sub_apply, smul_apply, one_apply_eq_self, LinearMap.add_apply,
          add_apply, sub_smul]
        abel
      change Function.Surjective
        (Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)).toLinearMap
      rw [heq_pert]
      refine LinearMap.surjective_add_of_norm_le _ _ hbij_dual_z.2
        (θ := 2 * (R.nnNorm : ℝ) * ‖z - z₀‖) ?_ fun φ ↦ ?_
      · have hpos2 : (0 : ℝ) < 2 * (R.nnNorm : ℝ) := by positivity
        have hlt2 := mul_lt_mul_of_pos_left hdist hpos2
        rwa [mul_inv_cancel₀ hpos2.ne'] at hlt2
      · simp only [coe_coe, smul_apply, one_apply_eq_self, norm_smul]
        have := mul_le_mul_of_nonneg_left (hlow_z φ) (norm_nonneg (z - z₀))
        linarith
    have hinj_z₀ : Function.Injective
        (Astar - z₀ • (1 : StrongDual ℂ M →L[ℂ] StrongDual ℂ M)) :=
      _root_.ContinuousLinearMap.injective_of_forall_norm_le hlow_z₀
    have hbij_z₀ : Function.Bijective (A - z₀ • (1 : M →L[ℂ] M)) := by
      rw [← bijective_precomp_iff, hshift z₀]
      exact ⟨hinj_z₀, hpert_surj⟩
    have hu₀ : IsUnit (A - z₀ • (1 : M →L[ℂ] M)) :=
      _root_.ContinuousLinearMap.isUnit_iff_bijective.mpr hbij_z₀
    have hu₀' : IsUnit (z₀ • (1 : M →L[ℂ] M) - A) := by
      rw [← neg_sub]; exact hu₀.neg
    exact spectrum.notMem_iff.mpr (by rwa [Algebra.algebraMap_eq_smul_one])
  have hS_closed : IsClosed S := by
    rw [← compl_compl S]
    exact hSc_open.isClosed_compl
  have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have hS_univ : S = Set.univ := hclopen.eq_univ hS_ne
  obtain ⟨z, hz⟩ := spectrum.nonempty A
  have hz_not : z ∉ S := fun hzS ↦ hzS hz
  rw [hS_univ] at hz_not
  exact hz_not (mem_univ z)

/-- **Dunford's property $(\mathrm{C})$ implies SVEP**: every bounded operator on a complex Banach
space whose analytic spectral subspaces $X_T(F)$ ($F$ closed) are closed satisfies `HasSVEP`. -/
theorem HasDunfordPropertyC.hasSVEP {T : X →L[ℂ] X} (hC : HasDunfordPropertyC T) :
    T.HasSVEP := by
  rw [hasSVEP_iff_forall_localSpectrum_eq_empty]
  let M : Submodule ℂ X := spectralSubspace T ∅
  have hM_closed : IsClosed (M : Set X) := hC ∅ isClosed_empty
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hM_inv : ∀ x ∈ M, T x ∈ M := fun _ hx ↦ apply_mem_spectralSubspace T hx
  let TM : M →L[ℂ] M := T.restrict hM_inv
  have hsurj : ∀ z : ℂ, Function.Surjective (TM - z • (1 : M →L[ℂ] M)) := by
    intro z ⟨m, hm⟩
    have hm_res : localResolventSet T m = Set.univ := by
      have hm_sp : localSpectrum T m = ∅ := subset_empty_iff.mp hm
      rw [← compl_localSpectrum, hm_sp, compl_empty]
    have hz_mem : z ∈ localResolventSet T m := by rw [hm_res]; trivial
    obtain ⟨U, hU, hzU, f, hf, hsol⟩ := mem_localResolventSet_iff.mp hz_mem
    have hfz_M : f z ∈ M := by
      change localSpectrum T (f z) ⊆ ∅
      rw [subset_empty_iff, localSpectrum_def, compl_empty_iff]
      refine eq_univ_iff_forall.mpr fun w ↦ ?_
      by_cases hw : w = z
      · subst hw
        exact subset_localResolventSet_apply_of_sub_smul_const hU hzU hf hsol hzU
      · have hw_mem : w ∈ localResolventSet T m := by rw [hm_res]; trivial
        obtain ⟨V, hV, hwV, g, hg, hsol_g⟩ := mem_localResolventSet_iff.mp hw_mem
        let W : Set ℂ := V ∩ {z}ᶜ
        have hW_open : IsOpen W := hV.inter isClosed_singleton.isOpen_compl
        have hwW : w ∈ W := ⟨hwV, hw⟩
        refine subset_localResolventSet_of_differentiableOn hW_open
          (f := fun u ↦ (u - z)⁻¹ • (g u - f z)) ?_ ?_ hwW
        · have hinv : DifferentiableOn ℂ (fun u : ℂ ↦ (u - z)⁻¹) W :=
            (differentiableOn_id.sub (differentiableOn_const z)).inv fun u hu ↦
              sub_ne_zero.mpr (mem_compl_singleton_iff.mp hu.2)
          exact hinv.smul ((hg.mono inter_subset_left).sub (differentiableOn_const (f z)))
        · intro u hu
          have hne : u - z ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hu.2)
          rw [map_smul, map_sub, hsol_g u hu.1, ← hsol z hzU]
          simp only [sub_apply, smul_apply, one_apply_eq_self]
          calc (u - z)⁻¹ • (T (f z) - z • f z - (T (f z) - u • f z))
              = (u - z)⁻¹ • ((u - z) • f z) := by
                congr 1; rw [sub_sub_sub_cancel_left, ← sub_smul]
            _ = f z := inv_smul_smul₀ hne (f z)
    refine ⟨⟨f z, hfz_M⟩, Subtype.ext ?_⟩
    change (T (f z) - z • f z) = m
    simpa [sub_apply] using hsol z hzU
  have hsub : Subsingleton M := subsingleton_of_forall_surjective_sub_smul TM hsurj
  intro x hx
  have hxM : x ∈ M := by change localSpectrum T x ⊆ ∅; rw [hx]
  exact congrArg Subtype.val (hsub.elim (⟨x, hxM⟩ : M) (0 : M))

/-! ### 4. Local Spectral Radius Bounds and the Laursen--Neumann Formula -/

/-- The local spectral radius at any vector is bounded above by the global spectral radius:
$r_T(x) \le r(T)$. -/
theorem localSpectralRadius_le_spectralRadius (T : X →L[ℂ] X) (x : X) :
    localSpectralRadius T x ≤ spectralRadius ℂ T := by
  calc localSpectralRadius T x
      ≤ limsup (fun n : ℕ ↦ (‖T ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop :=
        limsup_nnnorm_rpow_one_div_le_of_le (C := ‖x‖₊) fun n ↦ by
          rw [mul_comm]; exact (T ^ n).le_opNNNorm x
    _ = spectralRadius ℂ T :=
        (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius T).limsup_eq

private lemma hasFPowerSeriesOnBall_localNeumannSeries (T : X →L[ℂ] X) (x : X) :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ Ring.inverse (1 - w • T) x)
      (localNeumannSeries T x) 0 ‖T‖₊⁻¹ := by
  have hcomp := (_root_.ContinuousLinearMap.apply ℂ X x).comp_hasFPowerSeriesOnBall
    (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ T)
  have heq : (_root_.ContinuousLinearMap.apply ℂ X x).compFormalMultilinearSeries
      (fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (T ^ n)) = localNeumannSeries T x := by
    funext n
    apply ContinuousMultilinearMap.ext; intro m
    change (_root_.ContinuousLinearMap.apply ℂ X x)
      (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (T ^ n) m) =
      ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((T ^ n) x) m
    rw [ContinuousMultilinearMap.mkPiRing_apply, ContinuousMultilinearMap.mkPiRing_apply]
    simp
  rwa [heq] at hcomp

/-- Unconditional lower bound on the local spectral radius: every $\lambda \in \sigma_T(x)$
satisfies $\|\lambda\|_+ \le r_T(x)$, i.e.\
$\sup_{\lambda \in \sigma_T(x)} \|\lambda\|_+ \le r_T(x)$ without assuming SVEP. -/
theorem iSup_localSpectrum_le_localSpectralRadius (T : X →L[ℂ] X) (x : X) :
    (⨆ z ∈ localSpectrum T x, (‖z‖₊ : ℝ≥0∞)) ≤ localSpectralRadius T x := by
  rw [iSup₂_le_iff]
  intro z₀ hz₀
  by_contra hlt
  push Not at hlt
  set p := localNeumannSeries T x
  have hz₀_pos : (0 : ℝ≥0∞) < ‖z₀‖₊ := bot_le.trans_lt hlt
  have hz₀_ne : z₀ ≠ 0 := by rintro rfl; simp at hz₀_pos
  have hz₀_nn_ne : ‖z₀‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hz₀_ne
  have hr_pos : 0 < p.radius := by
    rw [← ENNReal.inv_lt_top, radius_inv_localNeumannSeries]
    exact hlt.trans ENNReal.coe_lt_top
  let hp : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hr_pos
  have hball_open : IsOpen (Metric.eball (0 : ℂ) p.radius) := Metric.isOpen_eball
  have hball_conn : IsPreconnected (Metric.eball (0 : ℂ) p.radius) := by
    rcases eq_or_ne p.radius ⊤ with hr_top | hr_fin
    · rw [hr_top, Metric.eball_top]; exact isPreconnected_univ
    · lift p.radius to ℝ≥0 using hr_fin with r₀ hr₀
      rw [Metric.eball_coe]; exact (convex_ball 0 _).isPreconnected
  have hsum_an : AnalyticOnNhd ℂ p.sum (Metric.eball (0 : ℂ) p.radius) := hp.analyticOnNhd
  let Φ : ℂ → X := fun w ↦ p.sum w - w • T (p.sum w) - x
  have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.eball (0 : ℂ) p.radius) :=
    (hsum_an.sub (analyticOnNhd_id.smul (T.comp_analyticOnNhd hsum_an))).sub analyticOnNhd_const
  have hΦ_ev : Φ =ᶠ[𝓝 0] 0 := by
    have hp0 := hasFPowerSeriesOnBall_localNeumannSeries T x
    have hmem0 : Metric.eball (0 : ℂ) ‖T‖₊⁻¹ ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hp0.r_pos)
    have hunit : ∀ᶠ w : ℂ in 𝓝 0, ‖w • T‖ < 1 := by
      have hcont : Continuous fun w : ℂ ↦ ‖w • T‖ := (continuous_id.smul continuous_const).norm
      exact hcont.tendsto' 0 0 (by simp) (Iio_mem_nhds zero_lt_one)
    filter_upwards [Filter.eventually_of_mem hmem0 fun w hw ↦ hp0.sum hw, hunit] with w hw hnorm
    rw [zero_add] at hw
    have hu : IsUnit (1 - w • T) := isUnit_one_sub_of_norm_lt_one hnorm
    have happ : (1 - w • T) (p.sum w) = x := by
      rw [← hw]; exact apply_ringInverse_apply hu x
    simp only [Φ, Pi.zero_apply]
    rw [← happ]; simp [sub_apply]
  have hΦ_zero : Set.EqOn Φ 0 (Metric.eball (0 : ℂ) p.radius) :=
    hΦ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hball_conn (Metric.mem_eball_self hr_pos)
      hΦ_ev
  let Ω : Set ℂ := {w : ℂ | w ≠ 0 ∧ w⁻¹ ∈ Metric.eball (0 : ℂ) p.radius}
  have hΩ_open : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun w ⟨hw_ne, hw_mem⟩ ↦ ?_
    have hinv_cont : ContinuousAt (Inv.inv : ℂ → ℂ) w := continuousAt_inv₀ hw_ne
    exact Filter.inter_mem (isOpen_ne.mem_nhds hw_ne) (hinv_cont (hball_open.mem_nhds hw_mem))
  have hz₀_Ω : z₀ ∈ Ω := by
    refine ⟨hz₀_ne, ?_⟩
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, nnNorm_inv,
      ENNReal.coe_inv hz₀_nn_ne]
    have hlt' : p.radius⁻¹ < (‖z₀‖₊ : ℝ≥0∞) := by
      rwa [radius_inv_localNeumannSeries]
    simpa only [inv_inv] using ENNReal.inv_lt_inv.mpr hlt'
  have hf_diff : DifferentiableOn ℂ (fun w : ℂ ↦ -(w⁻¹ • p.sum w⁻¹)) Ω := by
    have hinv : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) Ω :=
      differentiableOn_inv.mono fun w hw ↦ hw.1
    have hcomp : DifferentiableOn ℂ (fun w : ℂ ↦ p.sum w⁻¹) Ω :=
      hsum_an.differentiableOn.comp hinv fun w hw ↦ hw.2
    exact (hinv.smul hcomp).neg
  have hf_sol : ∀ w ∈ Ω, (T - w • (1 : X →L[ℂ] X)) (-(w⁻¹ • p.sum w⁻¹)) = x := by
    intro w ⟨hw_ne, hw_mem⟩
    have hΦw : p.sum w⁻¹ - w⁻¹ • T (p.sum w⁻¹) = x := sub_eq_zero.mp (hΦ_zero hw_mem)
    rw [map_neg, map_smul, sub_apply, smul_apply, one_apply_eq_self, smul_sub,
      inv_smul_smul₀ hw_ne, neg_sub]
    exact hΦw
  exact hz₀ (subset_localResolventSet_of_differentiableOn hΩ_open hf_diff hf_sol hz₀_Ω)

/-- **Laursen--Neumann local spectral radius formula**: under `HasSVEP`, the local spectral radius
equals the supremum of the modulus over the local spectrum:
\[
  r_T(x) = \sup_{z \in \sigma_T(x)} \|z\|_+.
\] -/
theorem HasSVEP.localSpectralRadius_eq_iSup_localSpectrum {T : X →L[ℂ] X} (hT : T.HasSVEP)
    (x : X) :
    localSpectralRadius T x = ⨆ z ∈ localSpectrum T x, (‖z‖₊ : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup_localSpectrum_le_localSpectralRadius T x)
  set R : ℝ≥0∞ := ⨆ z ∈ localSpectrum T x, (‖z‖₊ : ℝ≥0∞)
  set p := localNeumannSeries T x
  rw [← radius_inv_localNeumannSeries]
  refine ENNReal.inv_le_inv.mp ?_
  rw [inv_inv]
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr_pos hr_lt ↦ ?_
  let G : ℂ → X := fun w ↦ if w = 0 then x else -(w⁻¹ • localResolventFun T x w⁻¹)
  have hp0 := hasFPowerSeriesOnBall_localNeumannSeries T x
  have hG_ev : G =ᶠ[𝓝 0] fun w : ℂ ↦ Ring.inverse (1 - w • T) x := by
    have hsmall : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ * ‖T‖ < 1 := by
      have hcont : Continuous fun w : ℂ ↦ ‖w‖ * ‖T‖ := continuous_norm.mul continuous_const
      exact hcont.tendsto' 0 0 (by simp) (Iio_mem_nhds zero_lt_one)
    filter_upwards [hsmall] with w hw
    by_cases hw0 : w = 0
    · subst hw0
      simp [G]
    · simp only [G, hw0, ↓reduceIte]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hT_lt : ‖T‖ < ‖w⁻¹‖ := by
        rw [norm_inv, ← one_div, lt_div_iff₀' hw_pos]
        exact hw
      have hres : w⁻¹ ∈ resolventSet ℂ T := by
        refine spectrum.mem_resolventSet_of_spectralRadius_lt ?_
        calc spectralRadius ℂ T ≤ ‖T‖₊ := spectralRadius_le_nnNorm (𝕜 := ℂ) T
          _ < ‖w⁻¹‖₊ := ENNReal.coe_lt_coe.mpr hT_lt
      rw [localResolventFun_eq_neg_resolvent T x hres, smul_neg, neg_neg]
      have hnorm_smul : ‖w • T‖ < 1 := by rwa [norm_smul]
      have hu : IsUnit (1 - w • T) := isUnit_one_sub_of_norm_lt_one hnorm_smul
      calc w⁻¹ • resolvent T w⁻¹ x
          = Ring.inverse (1 - w • T) ((1 - w • T) (w⁻¹ • resolvent T w⁻¹ x)) :=
            (ringInverse_apply_apply hu _).symm
        _ = Ring.inverse (1 - w • T) x := by
            congr 1
            have hsub := sub_smul_neg_resolvent_apply T x hres
            rw [map_neg, sub_apply, smul_apply, one_apply_eq_self, neg_sub] at hsub
            rw [sub_apply, one_apply_eq_self, smul_apply, map_smul, smul_inv_smul₀ hw0]
            exact hsub
  have hG_diff : DifferentiableOn ℂ G (closedBall (0 : ℂ) r) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      have hdiff0 : DifferentiableAt ℂ (fun u : ℂ ↦ Ring.inverse (1 - u • T) x) 0 :=
        hp0.analyticAt.differentiableAt
      exact (hdiff0.congr_of_eventuallyEq hG_ev).differentiableWithinAt
    · have hw_inv_res : w⁻¹ ∈ localResolventSet T x := by
        by_contra hnot
        have hw_sp : w⁻¹ ∈ localSpectrum T x := hnot
        have hle_R : (‖w⁻¹‖₊ : ℝ≥0∞) ≤ R := le_iSup₂ (f := fun z _ ↦ (‖z‖₊ : ℝ≥0∞)) w⁻¹ hw_sp
        have hw_le_r : ‖w‖₊ ≤ r := NNReal.coe_le_coe.mp (mem_closedBall_zero_iff.mp hw)
        have hw_nn_ne : ‖w‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hw0
        have hr_le : R⁻¹ ≤ (‖w‖₊ : ℝ≥0∞) := by
          have := ENNReal.inv_le_inv.mpr hle_R
          rwa [nnNorm_inv, ENNReal.coe_inv hw_nn_ne, inv_inv] at this
        exact not_lt_of_ge (hr_le.trans (ENNReal.coe_le_coe.mpr hw_le_r)) hr_lt
      have hopen_pre : ∀ᶠ u : ℂ in 𝓝 w, u ≠ 0 ∧ u⁻¹ ∈ localResolventSet T x := by
        have hinv_cont : ContinuousAt (Inv.inv : ℂ → ℂ) w := continuousAt_inv₀ hw0
        exact Filter.inter_mem (isOpen_ne.mem_nhds hw0)
          (hinv_cont ((isOpen_localResolventSet T x).mem_nhds hw_inv_res))
      have hdiff_loc : DifferentiableAt ℂ
          (fun u : ℂ ↦ -(u⁻¹ • localResolventFun T x u⁻¹)) w := by
        have hf_at : DifferentiableAt ℂ (localResolventFun T x) w⁻¹ :=
          (HasSVEP.differentiableOn_localResolventFun hT x).differentiableAt
            ((isOpen_localResolventSet T x).mem_nhds hw_inv_res)
        exact ((differentiableAt_inv hw0).smul (hf_at.comp w (differentiableAt_inv hw0))).neg
      have heq_w : G =ᶠ[𝓝 w] fun u : ℂ ↦ -(u⁻¹ • localResolventFun T x u⁻¹) := by
        filter_upwards [hopen_pre] with u ⟨hu0, _⟩
        simp [G, hu0]
      exact (hdiff_loc.congr_of_eventuallyEq heq_w).differentiableWithinAt
  have hG_ps := hG_diff.hasFPowerSeriesOnBall hr_pos
  have hp_G : HasFPowerSeriesAt G p 0 := hp0.hasFPowerSeriesAt.congr hG_ev.symm
  have hp_eq : cauchyPowerSeries G 0 r = p :=
    hG_ps.hasFPowerSeriesAt.eq_formalMultilinearSeries hp_G
  change (r : ℝ≥0∞) ≤ p.radius
  rw [← hp_eq]
  exact hG_ps.r_le

/-- Combined nonemptiness and local spectral radius formula under `HasSVEP`: if $T$ has SVEP and
$x \ne 0$, then $\sigma_T(x)$ is nonempty and $r_T(x) = \sup_{z \in \sigma_T(x)} \|z\|_+$. -/
theorem HasSVEP.nonempty_and_localSpectralRadius_eq {T : X →L[ℂ] X} (hT : T.HasSVEP)
    {x : X} (hx : x ≠ 0) :
    (localSpectrum T x).Nonempty ∧
      localSpectralRadius T x = ⨆ z ∈ localSpectrum T x, (‖z‖₊ : ℝ≥0∞) :=
  ⟨HasSVEP.localSpectrum_nonempty_of_ne_zero hT hx,
    HasSVEP.localSpectralRadius_eq_iSup_localSpectrum hT x⟩

/-- Under `HasSVEP`, if $\sigma_T(x) = \sigma(T)$ and $x \ne 0$, then $r_T(x) = r(T)$. -/
theorem HasSVEP.localSpectralRadius_eq_spectralRadius_of_localSpectrum_eq {T : X →L[ℂ] X}
    (hT : T.HasSVEP) {x : X} (hx : x ≠ 0) (hsp : localSpectrum T x = spectrum ℂ T) :
    localSpectralRadius T x = spectralRadius ℂ T := by
  have : Nontrivial X := ⟨⟨x, 0, hx⟩⟩
  rw [HasSVEP.localSpectralRadius_eq_iSup_localSpectrum hT x, hsp, spectralRadius_eq_of_unital]

end Banach

end PaperLib.ContinuousLinearMap

end
