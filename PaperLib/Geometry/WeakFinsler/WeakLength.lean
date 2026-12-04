module

public import PaperLib.Geometry.WeakFinsler.MinkowskiFun
public import PaperLib.Geometry.WeakFinsler.PathLength
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Manifold.PiecewisePath

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Weak Finsler Structures, Lagrangians, and Piecewise-$C^1$ Weak Length

This module formalizes weak Finsler structures on $C^1$ manifolds, their fiberwise Minkowski
Lagrangians (`Manifold.weakFinslerLagrangian`), regularity and order-reversal properties, standard
constructions (minimal and maximal structures, intersections, fiberwise Minkowski sums, $1$-form
structures, pullbacks, and Randers structures), and the piecewise-$C^1$ weak length structure
(`Manifold.weakFinslerLength`) and induced weak Finsler distance (`Manifold.weakFinslerDist`).

## Main declarations

- `Manifold.weakFinslerFiber`, `Manifold.IsWeakFinslerStructure`, `Manifold.zeroSectionSet`,
  `Manifold.fiberMinkowskiSum`, `Manifold.oneFormWeakFinsler`, `Manifold.absOneFormWeakFinsler`,
  `Manifold.pullbackWeakFinsler`, `Manifold.dualRiemannianNorm`, `Manifold.randersWeakFinsler`:
  weak Finsler structures on $TM$ and standard constructions and examples, including Randers
  structures on continuous Riemannian metrics.
- `Manifold.IsExtendedWeakNorm`, `Manifold.weakFinslerLagrangian`,
  `Manifold.weakFinslerLagrangian_eq_minkowskiFun`,
  `Manifold.weakFinslerLagrangian_mk_eq_minkowskiFun`,
  `Manifold.isExtendedWeakNorm_weakFinslerLagrangian`, `Manifold.weakFinslerLagrangian_anti`,
  `Manifold.subset_of_weakFinslerLagrangian_le_of_isClosed`,
  `Manifold.subset_of_weakFinslerLagrangian_le_of_isOpen`,
  `Manifold.upperSemicontinuous_weakFinslerLagrangian_of_isOpen`,
  `Manifold.measurable_weakFinslerLagrangian_of_measurableSet`: the fiberwise Minkowski Lagrangian
  $p_{\widetilde{\Omega}} : TM \to \mathbb{R}_{\ge 0}^\infty$, its identification with
  `Convex.minkowskiFun`, and its extended weak norm, order reversal, upper semicontinuity, and Borel
  measurability properties.
- `Manifold.piecewiseC1Paths`, `Manifold.isPathGroupoid_piecewiseC1Paths`,
  `Manifold.weakFinslerLength`, `Manifold.weakFinslerDist`, `Manifold.weakFinslerLength_congr_Ioo`,
  `Manifold.weakFinslerLength_concat`, `Manifold.weakFinslerLength_reparam_of_monotoneOn`,
  `Manifold.isWeakLengthStructure_weakFinslerLength`, `Manifold.isWeakEMetric_weakFinslerDist`,
  `Manifold.isWeakEMetric_weakFinslerDist_of_measurableSet`,
  `Manifold.isWeakEMetric_weakFinslerDist_of_isOpen`: the piecewise-$C^1$ path groupoid, monotone
  reparametrization invariance and concatenation additivity of weak Finsler length, verification of
  the weak length structure axioms, and the induced extended weak metric on $M$.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal ContDiff Manifold Topology Pointwise

/-! ### 1. Weak Finsler Structures and Their Lagrangians -/

namespace Manifold

section ExtendedWeakNorm

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- A function $q : V \to \mathbb{R}_{\ge 0}^\infty$ on a real module $V$ is an *extended weak
norm* if $q(0) = 0$, $q(c \cdot \xi) = c \, q(\xi)$ for all $c \ge 0$ and $\xi \in V$, and
$q(\xi + \eta) \le q(\xi) + q(\eta)$ for all $\xi, \eta \in V$. -/
def IsExtendedWeakNorm (q : V → ℝ≥0∞) : Prop :=
  q 0 = 0 ∧
  (∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ξ : V, q (c • ξ) = ENNReal.ofReal c * q ξ) ∧
  (∀ ξ η : V, q (ξ + η) ≤ q ξ + q η)

lemma isExtendedWeakNorm_def (q : V → ℝ≥0∞) :
    IsExtendedWeakNorm q = (q 0 = 0 ∧
      (∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ξ : V, q (c • ξ) = ENNReal.ofReal c * q ξ) ∧
      (∀ ξ η : V, q (ξ + η) ≤ q ξ + q η)) := rfl

@[simp, grind =]
lemma isExtendedWeakNorm_iff {q : V → ℝ≥0∞} :
    IsExtendedWeakNorm q ↔ q 0 = 0 ∧
      (∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ξ : V, q (c • ξ) = ENNReal.ofReal c * q ξ) ∧
      (∀ ξ η : V, q (ξ + η) ≤ q ξ + q η) := Iff.rfl

end ExtendedWeakNorm

section WeakFinslerStructures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Fiber slice $\Omega_x = \{\xi \in T_x M \mid (x, \xi) \in \widetilde{\Omega}\}$ of a subset
$\widetilde{\Omega} \subseteq TM$ over $x \in M$. -/
def weakFinslerFiber (Ωt : Set (TangentBundle I M)) (x : M) : Set (TangentSpace I x) :=
  {ξ : TangentSpace I x | Bundle.TotalSpace.mk' E x ξ ∈ Ωt}

lemma weakFinslerFiber_def (Ωt : Set (TangentBundle I M)) (x : M) :
    weakFinslerFiber I Ωt x = {ξ : TangentSpace I x | Bundle.TotalSpace.mk' E x ξ ∈ Ωt} := rfl

@[simp, grind =]
lemma mem_weakFinslerFiber {Ωt : Set (TangentBundle I M)} {x : M} {ξ : TangentSpace I x} :
    ξ ∈ weakFinslerFiber I Ωt x ↔ Bundle.TotalSpace.mk' E x ξ ∈ Ωt := Iff.rfl

variable (I M) in
/-- A subset $\widetilde{\Omega} \subseteq TM$ is a *weak Finsler structure* on $M$ if for every
$x \in M$, its tangent fiber $\Omega_x \subseteq T_x M$ is convex and contains $0_x \in T_x M$. -/
def IsWeakFinslerStructure (Ωt : Set (TangentBundle I M)) : Prop :=
  ∀ x : M, Convex ℝ (weakFinslerFiber I Ωt x) ∧ (0 : TangentSpace I x) ∈ weakFinslerFiber I Ωt x

lemma isWeakFinslerStructure_def (Ωt : Set (TangentBundle I M)) :
    IsWeakFinslerStructure I M Ωt = ∀ x : M, Convex ℝ (weakFinslerFiber I Ωt x) ∧
      (0 : TangentSpace I x) ∈ weakFinslerFiber I Ωt x := rfl

@[simp, grind =]
lemma isWeakFinslerStructure_iff {Ωt : Set (TangentBundle I M)} :
    IsWeakFinslerStructure I M Ωt ↔ ∀ x : M, Convex ℝ (weakFinslerFiber I Ωt x) ∧
      (0 : TangentSpace I x) ∈ weakFinslerFiber I Ωt x := Iff.rfl

lemma IsWeakFinslerStructure.convex {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) (x : M) : Convex ℝ (weakFinslerFiber I Ωt x) := (hΩ x).1

lemma IsWeakFinslerStructure.zero_mem {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) (x : M) :
    (0 : TangentSpace I x) ∈ weakFinslerFiber I Ωt x := (hΩ x).2

lemma IsWeakFinslerStructure.smul_mem_of_mem {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) {x : M} {ξ : TangentSpace I x}
    (hξ : ξ ∈ weakFinslerFiber I Ωt x) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ • ξ ∈ weakFinslerFiber I Ωt x := by
  simpa using (hΩ.convex x) (hΩ.zero_mem x) hξ (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 θ)

/-- The minimal weak Finsler structure $\widetilde{\Omega}_{\min} = TM$ (`Set.univ`). -/
theorem isWeakFinslerStructure_univ :
    IsWeakFinslerStructure I M (Set.univ : Set (TangentBundle I M)) :=
  fun _ ↦ ⟨convex_univ, trivial⟩

variable (I M) in
/-- The zero section $\widetilde{\Omega}_{\max} = \{(x, 0_x) : x \in M\} \subseteq TM$. -/
def zeroSectionSet : Set (TangentBundle I M) := {v : TangentBundle I M | v.2 = 0}

lemma zeroSectionSet_def : zeroSectionSet I M = {v : TangentBundle I M | v.2 = 0} := rfl

@[simp, grind =]
lemma mem_zeroSectionSet {v : TangentBundle I M} : v ∈ zeroSectionSet I M ↔ v.2 = 0 := Iff.rfl

/-- The zero section is a weak Finsler structure on $M$, maximal under reverse inclusion. -/
theorem isWeakFinslerStructure_zeroSectionSet :
    IsWeakFinslerStructure I M (zeroSectionSet I M) := fun x ↦ by
  have hfib : weakFinslerFiber I (zeroSectionSet I M) x = {(0 : TangentSpace I x)} := by ext; simp
  exact hfib ▸ ⟨convex_singleton 0, rfl⟩

/-- Maximality of `zeroSectionSet` under reverse inclusion: every weak Finsler structure contains
the zero section. -/
theorem IsWeakFinslerStructure.zeroSectionSet_subset {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) : zeroSectionSet I M ⊆ Ωt := by
  rintro ⟨x, ξ⟩ hξ
  change ξ = 0 at hξ
  subst hξ
  exact hΩ.zero_mem x

/-- Binary intersection of weak Finsler structures is a weak Finsler structure. -/
theorem IsWeakFinslerStructure.inter {Ωt₁ Ωt₂ : Set (TangentBundle I M)}
    (h₁ : IsWeakFinslerStructure I M Ωt₁) (h₂ : IsWeakFinslerStructure I M Ωt₂) :
    IsWeakFinslerStructure I M (Ωt₁ ∩ Ωt₂) :=
  fun x ↦ ⟨(h₁.convex x).inter (h₂.convex x), ⟨h₁.zero_mem x, h₂.zero_mem x⟩⟩

/-- Arbitrary `sInter` of weak Finsler structures is a weak Finsler structure. -/
theorem isWeakFinslerStructure_sInter {𝒮 : Set (Set (TangentBundle I M))}
    (h𝒮 : ∀ Ωt ∈ 𝒮, IsWeakFinslerStructure I M Ωt) :
    IsWeakFinslerStructure I M (⋂₀ 𝒮) := fun x ↦ by
  have hfib : weakFinslerFiber I (⋂₀ 𝒮) x = ⋂ Ωt ∈ 𝒮, weakFinslerFiber I Ωt x := by ext; simp
  exact hfib ▸ ⟨convex_iInter₂ fun Ωt hΩt ↦ (h𝒮 Ωt hΩt).convex x,
    mem_iInter₂.mpr fun Ωt hΩt ↦ (h𝒮 Ωt hΩt).zero_mem x⟩

/-- Indexed intersection of weak Finsler structures is a weak Finsler structure. -/
theorem isWeakFinslerStructure_iInter {ι : Sort*} {Ωt : ι → Set (TangentBundle I M)}
    (hΩ : ∀ i, IsWeakFinslerStructure I M (Ωt i)) :
    IsWeakFinslerStructure I M (⋂ i, Ωt i) :=
  sInter_range Ωt ▸ isWeakFinslerStructure_sInter (by rintro _ ⟨i, rfl⟩; exact hΩ i)

variable (I) in
/-- Fiberwise Minkowski sum $\widetilde{\Omega}_1 + \widetilde{\Omega}_2 =
\{(x, \xi_1 + \xi_2) \in TM \mid (x, \xi_1) \in \widetilde{\Omega}_1 \wedge
(x, \xi_2) \in \widetilde{\Omega}_2\}$. -/
def fiberMinkowskiSum (Ωt₁ Ωt₂ : Set (TangentBundle I M)) : Set (TangentBundle I M) :=
  {v : TangentBundle I M | ∃ ξ₁ ∈ weakFinslerFiber I Ωt₁ v.proj,
    ∃ ξ₂ ∈ weakFinslerFiber I Ωt₂ v.proj, ξ₁ + ξ₂ = v.2}

lemma fiberMinkowskiSum_def (Ωt₁ Ωt₂ : Set (TangentBundle I M)) : fiberMinkowskiSum I Ωt₁ Ωt₂ =
    {v : TangentBundle I M | ∃ ξ₁ ∈ weakFinslerFiber I Ωt₁ v.proj,
      ∃ ξ₂ ∈ weakFinslerFiber I Ωt₂ v.proj, ξ₁ + ξ₂ = v.2} := rfl

@[simp, grind =]
lemma weakFinslerFiber_fiberMinkowskiSum (Ωt₁ Ωt₂ : Set (TangentBundle I M)) (x : M) :
    weakFinslerFiber I (fiberMinkowskiSum I Ωt₁ Ωt₂) x =
      weakFinslerFiber I Ωt₁ x + weakFinslerFiber I Ωt₂ x := by
  ext ξ; simp [fiberMinkowskiSum, Set.mem_add]

/-- The fiberwise Minkowski sum of two weak Finsler structures is a weak Finsler structure. -/
theorem IsWeakFinslerStructure.fiberMinkowskiSum {Ωt₁ Ωt₂ : Set (TangentBundle I M)}
    (h₁ : IsWeakFinslerStructure I M Ωt₁) (h₂ : IsWeakFinslerStructure I M Ωt₂) :
    IsWeakFinslerStructure I M (Manifold.fiberMinkowskiSum I Ωt₁ Ωt₂) := fun x ↦ by
  rw [weakFinslerFiber_fiberMinkowskiSum]
  exact ⟨(h₁.convex x).add (h₂.convex x), ⟨0, h₁.zero_mem x, 0, h₂.zero_mem x, add_zero 0⟩⟩

variable (I) in
/-- One-sided $1$-form weak Finsler structure
$\widetilde{\Omega}_\alpha = \{(x, \xi) \in TM \mid \alpha_x(\xi) \le 1\}$. -/
def oneFormWeakFinsler (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Set (TangentBundle I M) :=
  {v : TangentBundle I M | α v.proj v.2 ≤ 1}

lemma oneFormWeakFinsler_def (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    oneFormWeakFinsler I α = {v : TangentBundle I M | α v.proj v.2 ≤ 1} := rfl

@[simp, grind =]
lemma mem_oneFormWeakFinsler {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} {v : TangentBundle I M} :
    v ∈ oneFormWeakFinsler I α ↔ α v.proj v.2 ≤ 1 := Iff.rfl

variable (I) in
/-- Symmetric $1$-form weak Finsler structure
$\widetilde{\Omega}_{|\alpha|} = \{(x, \xi) \in TM \mid |\alpha_x(\xi)| \le 1\}$. -/
def absOneFormWeakFinsler (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Set (TangentBundle I M) :=
  {v : TangentBundle I M | |α v.proj v.2| ≤ 1}

lemma absOneFormWeakFinsler_def (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    absOneFormWeakFinsler I α = {v : TangentBundle I M | |α v.proj v.2| ≤ 1} := rfl

@[simp, grind =]
lemma mem_absOneFormWeakFinsler {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} {v : TangentBundle I M} :
    v ∈ absOneFormWeakFinsler I α ↔ |α v.proj v.2| ≤ 1 := Iff.rfl

/-- For any $1$-form $\alpha$, $\widetilde{\Omega}_\alpha$ is a weak Finsler structure. -/
theorem isWeakFinslerStructure_oneFormWeakFinsler (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsWeakFinslerStructure I M (oneFormWeakFinsler I α) := fun x ↦ by
  refine ⟨fun ξ hξ η hη a b ha hb hab ↦ ?_, by simp⟩
  simp only [mem_weakFinslerFiber, mem_oneFormWeakFinsler] at hξ hη ⊢
  change α x (a • ξ + b • η) ≤ 1
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith [mul_le_of_le_one_right ha hξ, mul_le_of_le_one_right hb hη]

/-- For any $1$-form $\alpha$, $\widetilde{\Omega}_{|\alpha|}$ is a weak Finsler structure. -/
theorem isWeakFinslerStructure_absOneFormWeakFinsler (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsWeakFinslerStructure I M (absOneFormWeakFinsler I α) := by
  have heq : absOneFormWeakFinsler I α = oneFormWeakFinsler I α ∩ oneFormWeakFinsler I (-α) := by
    ext v; simp [abs_le, neg_le, and_comm]
  exact heq ▸ (isWeakFinslerStructure_oneFormWeakFinsler α).inter
    (isWeakFinslerStructure_oneFormWeakFinsler (-α))

/-- The $\max(\alpha, \alpha') \le 1$ structure equals
$\widetilde{\Omega}_\alpha \cap \widetilde{\Omega}_{\alpha'}$ and is a weak Finsler structure. -/
theorem oneFormWeakFinsler_max_eq_inter (α α' : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    {v : TangentBundle I M | max (α v.proj v.2) (α' v.proj v.2) ≤ 1} =
      oneFormWeakFinsler I α ∩ oneFormWeakFinsler I α' := by ext v; simp [max_le_iff]

section Pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

variable (J I M N) in
/-- Pullback $f^* \widetilde{\Omega} = (Tf)^{-1}(\widetilde{\Omega}) \subseteq TN$ of a subset
$\widetilde{\Omega} \subseteq TM$ along a map $f : N \to M$ via `tangentMap`. -/
noncomputable def pullbackWeakFinsler (f : N → M) (Ωt : Set (TangentBundle I M)) :
    Set (TangentBundle J N) := tangentMap J I f ⁻¹' Ωt

lemma pullbackWeakFinsler_def (f : N → M) (Ωt : Set (TangentBundle I M)) :
    pullbackWeakFinsler I M J N f Ωt = tangentMap J I f ⁻¹' Ωt := rfl

@[simp, grind =]
lemma mem_pullbackWeakFinsler {f : N → M} {Ωt : Set (TangentBundle I M)} {v : TangentBundle J N} :
    v ∈ pullbackWeakFinsler I M J N f Ωt ↔ tangentMap J I f v ∈ Ωt := Iff.rfl

variable (J) in
/-- Pulling back a weak Finsler structure along any map $f : N \to M$ yields a weak Finsler
structure on $N$ (including submanifold inclusions $\iota : N \to M$). -/
theorem IsWeakFinslerStructure.pullback {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) (f : N → M) :
    IsWeakFinslerStructure J N (pullbackWeakFinsler I M J N f Ωt) := fun x ↦ by
  have hfib : weakFinslerFiber J (pullbackWeakFinsler I M J N f Ωt) x =
      (mfderiv J I f x : TangentSpace J x →ₗ[ℝ] TangentSpace I (f x)) ⁻¹'
        weakFinslerFiber I Ωt (f x) := rfl
  exact hfib ▸ ⟨(hΩ.convex (f x)).linear_preimage _, by simpa using hΩ.zero_mem (f x)⟩

/-- Pulling back an open subset $\widetilde{\Omega} \subseteq TM$ along a $C^1$ map $f : N \to M$
between $C^1$ manifolds produces an open subset of $TN$. -/
theorem isOpen_pullbackWeakFinsler [IsManifold J 1 N] [IsManifold I 1 M]
    {f : N → M} (hf : ContMDiff J I 1 f) {Ωt : Set (TangentBundle I M)} (hopen : IsOpen Ωt) :
    IsOpen (pullbackWeakFinsler I M J N f Ωt) :=
  hopen.preimage (hf.continuous_tangentMap le_rfl)

end Pullback

variable (I M) in
/-- The *Lagrangian* (or *Finsler weak norm*) $p_{\widetilde{\Omega}} : TM \to
\mathbb{R}_{\ge 0}^\infty$ of $\widetilde{\Omega} \subseteq TM$, defined on each fiber as the
reciprocal of the radial supremum $\sup \{t \ge 0 \mid t \cdot \xi \in \Omega_x\}$. -/
noncomputable def weakFinslerLagrangian (Ωt : Set (TangentBundle I M))
    (v : TangentBundle I M) : ℝ≥0∞ :=
  (sSup ((fun t : ℝ ↦ ENNReal.ofReal t) ''
    {t : ℝ | 0 ≤ t ∧ Bundle.TotalSpace.mk' E v.proj (t • v.2) ∈ Ωt}))⁻¹

lemma weakFinslerLagrangian_def (Ωt : Set (TangentBundle I M)) (v : TangentBundle I M) :
    weakFinslerLagrangian I M Ωt v = (sSup ((fun t : ℝ ↦ ENNReal.ofReal t) ''
      {t : ℝ | 0 ≤ t ∧ Bundle.TotalSpace.mk' E v.proj (t • v.2) ∈ Ωt}))⁻¹ := rfl

/-- Identification of `weakFinslerLagrangian` with the fiberwise Minkowski functional
`Convex.minkowskiFun (weakFinslerFiber I Ωt v.proj) 0 v.2`. -/
theorem weakFinslerLagrangian_eq_minkowskiFun (Ωt : Set (TangentBundle I M))
    (v : TangentBundle I M) : weakFinslerLagrangian I M Ωt v =
      Convex.minkowskiFun (weakFinslerFiber I Ωt v.proj) 0 v.2 := by
  rw [weakFinslerLagrangian_def, Convex.minkowskiFun_def, Convex.radialExtent_def]
  simp only [zero_add, mem_weakFinslerFiber]

/-- Identification of `weakFinslerLagrangian` on `Bundle.TotalSpace.mk' E x ξ` with
`Convex.minkowskiFun (weakFinslerFiber I Ωt x) 0 ξ`. -/
theorem weakFinslerLagrangian_mk_eq_minkowskiFun (Ωt : Set (TangentBundle I M)) (x : M)
    (ξ : TangentSpace I x) :
    weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E x ξ) =
      Convex.minkowskiFun (weakFinslerFiber I Ωt x) 0 ξ :=
  weakFinslerLagrangian_eq_minkowskiFun Ωt (Bundle.TotalSpace.mk' E x ξ)

/-- Equivalence of `weakFinslerLagrangian` with the Minkowski gauge infimum
$\inf \{t > 0 \mid t^{-1}\xi \in \Omega_x\}$. -/
theorem weakFinslerLagrangian_eq_sInf (Ωt : Set (TangentBundle I M)) (v : TangentBundle I M) :
    weakFinslerLagrangian I M Ωt v =
      sInf ((fun t : ℝ ↦ ENNReal.ofReal t) ''
        {t : ℝ | 0 < t ∧ Bundle.TotalSpace.mk' E v.proj (t⁻¹ • v.2) ∈ Ωt}) := by
  rw [weakFinslerLagrangian_eq_minkowskiFun, Convex.minkowskiFun_eq_sInf_pos]
  simp only [neg_zero, zero_vadd, mem_weakFinslerFiber]

/-- At the zero vector $0_x \in T_x M$, `weakFinslerLagrangian` vanishes whenever
$0_x \in \Omega_x$. -/
theorem weakFinslerLagrangian_zero {Ωt : Set (TangentBundle I M)} {x : M}
    (h0 : (0 : TangentSpace I x) ∈ weakFinslerFiber I Ωt x) :
    weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E x 0) = 0 := by
  rw [weakFinslerLagrangian_mk_eq_minkowskiFun, Convex.minkowskiFun_zero h0]

/-- Rational sublevel characterization: for any weak Finsler structure $\widetilde{\Omega}$ and
$a \in \mathbb{R}_{\ge 0}^\infty$, $p_{\widetilde{\Omega}}(v) < a$ iff there exists
$q \in \mathbb{Q}$ with $q > 0$, $\mathrm{ofReal}(q) < a$, and $q^{-1} v \in \Omega_x$. -/
theorem weakFinslerLagrangian_lt_iff_exists_rat {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) {v : TangentBundle I M} {a : ℝ≥0∞} :
    weakFinslerLagrangian I M Ωt v < a ↔
      ∃ q : ℚ, 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < a ∧
        Bundle.TotalSpace.mk' E v.proj ((q : ℝ)⁻¹ • v.2) ∈ Ωt := by
  rw [weakFinslerLagrangian_eq_sInf, sInf_lt_iff]
  refine ⟨?_, fun ⟨q, hq_pos, hqa, hmem⟩ ↦ ⟨ENNReal.ofReal (q : ℝ), ⟨q, ⟨hq_pos, hmem⟩, rfl⟩, hqa⟩⟩
  rintro ⟨_, ⟨t, ⟨ht_pos, hmem⟩, rfl⟩, hlt⟩
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    let q : ℚ := n + 1
    have hq_pos : 0 < (q : ℝ) := by positivity
    have htq : t < (q : ℝ) := hn.trans (by push_cast [q]; linarith)
    have hscaled := hΩ.smul_mem_of_mem hmem (by positivity) ((div_le_one hq_pos).mpr htq.le)
    rw [smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ ht_pos.ne', one_mul] at hscaled
    exact ⟨q, hq_pos, ENNReal.ofReal_lt_top, hscaled⟩
  · have ha_real_pos : 0 < a.toReal :=
      ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr ht_pos).trans hlt).ne' ha_top
    rw [← ENNReal.ofReal_toReal ha_top, ENNReal.ofReal_lt_ofReal_iff ha_real_pos] at hlt
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hlt
    have hq_pos : 0 < (q : ℝ) := ht_pos.trans hq_gt
    have hscaled := hΩ.smul_mem_of_mem hmem (by positivity) ((div_le_one hq_pos).mpr hq_gt.le)
    rw [smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ ht_pos.ne', one_mul] at hscaled
    exact ⟨q, hq_pos, ENNReal.ofReal_toReal ha_top ▸
      (ENNReal.ofReal_lt_ofReal_iff ha_real_pos).mpr hq_lt, hscaled⟩

/-- Real sublevel characterization of `weakFinslerLagrangian`. -/
theorem weakFinslerLagrangian_lt_iff_exists_real {Ωt : Set (TangentBundle I M)}
    {v : TangentBundle I M} {a : ℝ≥0∞} :
    weakFinslerLagrangian I M Ωt v < a ↔
      ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < a ∧
        Bundle.TotalSpace.mk' E v.proj (c⁻¹ • v.2) ∈ Ωt := by
  rw [weakFinslerLagrangian_eq_sInf, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨c, ⟨hc, hm⟩, rfl⟩, hca⟩; exact ⟨c, hc, hca, hm⟩
  · rintro ⟨c, hc, hca, hm⟩; exact ⟨ENNReal.ofReal c, ⟨c, ⟨hc, hm⟩, rfl⟩, hca⟩

/-- Positive $1$-homogeneity of `weakFinslerLagrangian`: for $c \ge 0$,
$p_{\widetilde{\Omega}}(x, c \cdot \xi) = c \, p_{\widetilde{\Omega}}(x, \xi)$. -/
theorem weakFinslerLagrangian_smul_of_nonneg {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) {x : M} {c : ℝ} (hc : 0 ≤ c) (ξ : TangentSpace I x) :
    weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E x (c • ξ)) =
      ENNReal.ofReal c * weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E x ξ) := by
  rw [weakFinslerLagrangian_mk_eq_minkowskiFun, weakFinslerLagrangian_mk_eq_minkowskiFun]
  exact Convex.minkowskiFun_smul_of_nonneg (hΩ.zero_mem x) ξ hc

/-- Subadditivity of `weakFinslerLagrangian` on each tangent fiber. -/
theorem weakFinslerLagrangian_add_le {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) {x : M} (ξ η : TangentSpace I x) :
    weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E x (ξ + η)) ≤
      weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E x ξ) +
        weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E x η) := by
  rw [weakFinslerLagrangian_mk_eq_minkowskiFun, weakFinslerLagrangian_mk_eq_minkowskiFun,
    weakFinslerLagrangian_mk_eq_minkowskiFun]
  exact Convex.minkowskiFun_add_le (hΩ.convex x) 0 ξ η

/-- For every $x \in M$, the fiber restriction $\xi \mapsto p_{\widetilde{\Omega}}(x, \xi)$ of a
weak Finsler structure is an extended weak norm on $T_x M$. -/
theorem isExtendedWeakNorm_weakFinslerLagrangian {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) (x : M) :
    IsExtendedWeakNorm (fun ξ : TangentSpace I x ↦
      weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E x ξ)) :=
  ⟨weakFinslerLagrangian_zero (hΩ.zero_mem x),
    fun _ hc ξ ↦ weakFinslerLagrangian_smul_of_nonneg hΩ hc ξ,
    weakFinslerLagrangian_add_le hΩ⟩

/-- Order reversal of `weakFinslerLagrangian`: if $\widetilde{\Omega}_2 \subseteq
\widetilde{\Omega}_1$ (i.e., $\widetilde{\Omega}_1 \preceq \widetilde{\Omega}_2$), then
$p_{\widetilde{\Omega}_1} \le p_{\widetilde{\Omega}_2}$. -/
theorem weakFinslerLagrangian_anti {Ωt₁ Ωt₂ : Set (TangentBundle I M)} (hsub : Ωt₂ ⊆ Ωt₁) :
    weakFinslerLagrangian I M Ωt₁ ≤ weakFinslerLagrangian I M Ωt₂ := fun _ ↦ by
  rw [weakFinslerLagrangian_def, weakFinslerLagrangian_def]
  exact ENNReal.inv_le_inv.mpr <| sSup_le_sSup <| image_mono fun _ ht ↦ ⟨ht.1, hsub ht.2⟩

/-- Converse of order reversal under fiberwise closedness: if $p_{\widetilde{\Omega}_1} \le
p_{\widetilde{\Omega}_2}$ and every fiber $\Omega_{1, x}$ is closed in $T_x M$, then
$\widetilde{\Omega}_2 \subseteq \widetilde{\Omega}_1$. -/
theorem subset_of_weakFinslerLagrangian_le_of_isClosed {Ωt₁ Ωt₂ : Set (TangentBundle I M)}
    (hΩ₁ : IsWeakFinslerStructure I M Ωt₁)
    (hle : weakFinslerLagrangian I M Ωt₁ ≤ weakFinslerLagrangian I M Ωt₂)
    (hclosed : ∀ x : M, IsClosed (weakFinslerFiber I Ωt₁ x)) : Ωt₂ ⊆ Ωt₁ := by
  rintro ⟨x, ξ⟩ hξ
  have hp₁ : weakFinslerLagrangian I M Ωt₁ (Bundle.TotalSpace.mk' E x ξ) ≤ 1 :=
    (hle _).trans (weakFinslerLagrangian_mk_eq_minkowskiFun Ωt₂ x ξ ▸ sub_zero ξ ▸
      Convex.minkowskiFun_sub_le_one_of_mem 0 hξ)
  have hmem_n : ∀ n : ℕ, (1 + 1 / ((n : ℝ) + 1))⁻¹ • ξ ∈ weakFinslerFiber I Ωt₁ x := fun n ↦ by
    have hpos : 0 < 1 + 1 / ((n : ℝ) + 1) := by positivity
    have hlt : weakFinslerLagrangian I M Ωt₁ (Bundle.TotalSpace.mk' E x ξ) <
        ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) :=
      hp₁.trans_lt (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
        (by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]))
    obtain ⟨c, hc_pos, hc_lt, hcmem⟩ := weakFinslerLagrangian_lt_iff_exists_real.mp hlt
    have hc_le : c / (1 + 1 / ((n : ℝ) + 1)) ≤ 1 :=
      (div_le_one hpos).mpr ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hc_lt).le
    have hsc := hΩ₁.smul_mem_of_mem hcmem (by positivity) hc_le
    rwa [smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hc_pos.ne', one_mul] at hsc
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h1
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1))⁻¹ • ξ)
      Filter.atTop (𝓝 ((1 : ℝ)⁻¹ • ξ)) := (h1.inv₀ one_ne_zero).smul tendsto_const_nhds
  rw [inv_one, one_smul] at htend
  exact (hclosed x).mem_of_tendsto htend (Filter.Eventually.of_forall hmem_n)

/-- Converse of order reversal under fiberwise openness: if $p_{\widetilde{\Omega}_1} \le
p_{\widetilde{\Omega}_2}$ and every fiber $\Omega_{2, x}$ is open in $T_x M$, then
$\widetilde{\Omega}_2 \subseteq \widetilde{\Omega}_1$. -/
theorem subset_of_weakFinslerLagrangian_le_of_isOpen {Ωt₁ Ωt₂ : Set (TangentBundle I M)}
    (hΩ₁ : IsWeakFinslerStructure I M Ωt₁)
    (hle : weakFinslerLagrangian I M Ωt₁ ≤ weakFinslerLagrangian I M Ωt₂)
    (hopen : ∀ x : M, IsOpen (weakFinslerFiber I Ωt₂ x)) :
    Ωt₂ ⊆ Ωt₁ := by
  rintro ⟨x, ξ⟩ hξ
  have hcont : Continuous (fun t : ℝ ↦ t • ξ) := continuous_id.smul continuous_const
  have h1mem : (1 : ℝ) ∈ (fun t : ℝ ↦ t • ξ) ⁻¹' weakFinslerFiber I Ωt₂ x := by
    simp [one_smul, mem_weakFinslerFiber, hξ]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (((hopen x).preimage hcont).mem_nhds h1mem)
  let t : ℝ := 1 + ε / 2
  have ht_gt : 1 < t := by dsimp [t]; linarith
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt
  have ht_mem : t • ξ ∈ weakFinslerFiber I Ωt₂ x := hball <| by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [t]
    rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
  have hp₂ : weakFinslerLagrangian I M Ωt₂ (Bundle.TotalSpace.mk' E x ξ) < 1 := by
    rw [weakFinslerLagrangian_def, ENNReal.inv_lt_one, lt_sSup_iff]
    exact ⟨ENNReal.ofReal t, ⟨t, ⟨ht_pos.le, ht_mem⟩, rfl⟩,
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr ht_gt⟩
  obtain ⟨c, hc_pos, hc_lt, hcmem⟩ :=
    weakFinslerLagrangian_lt_iff_exists_real.mp ((hle _).trans_lt hp₂)
  have hc_lt1 : c < 1 :=
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (ENNReal.ofReal_one.symm ▸ hc_lt)
  have hsc := hΩ₁.smul_mem_of_mem hcmem hc_pos.le hc_lt1.le
  rwa [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul] at hsc

section RegularityAndRanders

variable [IsManifold I 1 M]

private lemma continuous_fiberScale (c : ℝ) :
    Continuous (fun v : TangentBundle I M ↦ Bundle.TotalSpace.mk' E v.proj (c • v.2)) := by
  rw [continuous_iff_continuousAt]; intro v₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj E (TangentSpace I)).continuousAt, ?_⟩
  have hid : ContinuousAt (fun v : TangentBundle I M ↦
      (trivializationAt E (TangentSpace I) v₀.proj v).2) v₀ :=
    ((FiberBundle.continuousAt_totalSpace E id).mp continuousAt_id).2
  have heq : (fun v : TangentBundle I M ↦
      (trivializationAt E (TangentSpace I) v₀.proj (Bundle.TotalSpace.mk' E v.proj (c • v.2))).2) =
      fun v : TangentBundle I M ↦ c • (trivializationAt E (TangentSpace I) v₀.proj v).2 := by
    ext v; simp only [TangentBundle.trivializationAt_apply]
    exact (fderivWithin ℝ _ _ _).map_smul c v.2
  rw [heq]
  exact (continuous_const_smul c).continuousAt.comp hid

/-- When $\widetilde{\Omega} \subseteq TM$ is an open weak Finsler structure, its Lagrangian
$p_{\widetilde{\Omega}}$ is finite everywhere on $TM$. -/
theorem weakFinslerLagrangian_lt_top_of_isOpen {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) (hopen : IsOpen Ωt) (v : TangentBundle I M) :
    weakFinslerLagrangian I M Ωt v < ⊤ := by
  have hcont : Continuous (fun t : ℝ ↦ Bundle.TotalSpace.mk' E v.proj (t • v.2)) :=
    (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) v.proj).comp
      (continuous_id.smul continuous_const)
  have h0mem : (0 : ℝ) ∈ (fun t : ℝ ↦ Bundle.TotalSpace.mk' E v.proj (t • v.2)) ⁻¹' Ωt := by
    simpa [zero_smul] using hΩ.zero_mem v.proj
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hopen.preimage hcont).mem_nhds h0mem)
  have hmem : Bundle.TotalSpace.mk' E v.proj ((ε / 2) • v.2) ∈ Ωt := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  exact weakFinslerLagrangian_lt_iff_exists_real.mpr
    ⟨(ε / 2)⁻¹, by positivity, ENNReal.ofReal_lt_top, by simpa using hmem⟩

/-- Upper semicontinuity of `weakFinslerLagrangian` for an open weak Finsler structure
$\widetilde{\Omega} \subseteq TM$: every sublevel set
$\{v \in TM \mid p_{\widetilde{\Omega}}(v) < a\}$ is open in $TM$. -/
theorem isOpen_sublevel_weakFinslerLagrangian_of_isOpen {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) (hopen : IsOpen Ωt) (a : ℝ≥0∞) :
    IsOpen {v : TangentBundle I M | weakFinslerLagrangian I M Ωt v < a} := by
  have heq : {v : TangentBundle I M | weakFinslerLagrangian I M Ωt v < a} =
      ⋃ (q : ℚ) (_ : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < a),
        (fun v : TangentBundle I M ↦ Bundle.TotalSpace.mk' E v.proj ((q : ℝ)⁻¹ • v.2)) ⁻¹' Ωt := by
    ext v; simp [weakFinslerLagrangian_lt_iff_exists_rat hΩ, and_assoc]
  rw [heq]
  exact isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦ hopen.preimage (continuous_fiberScale (q : ℝ)⁻¹)

/-- When $\widetilde{\Omega} \subseteq TM$ is an open weak Finsler structure,
`weakFinslerLagrangian I M Ωt` is `UpperSemicontinuous` on $TM$. -/
theorem upperSemicontinuous_weakFinslerLagrangian_of_isOpen {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) (hopen : IsOpen Ωt) :
    UpperSemicontinuous (weakFinslerLagrangian I M Ωt) :=
  upperSemicontinuous_iff_isOpen_preimage.mpr
    (isOpen_sublevel_weakFinslerLagrangian_of_isOpen hΩ hopen)

/-- Borel measurability of `weakFinslerLagrangian`: if $\widetilde{\Omega}$ is a Borel subset of
$TM$, then $p_{\widetilde{\Omega}} : TM \to \mathbb{R}_{\ge 0}^\infty$ is Borel measurable. -/
theorem measurable_weakFinslerLagrangian_of_measurableSet
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    {Ωt : Set (TangentBundle I M)} (hΩ : IsWeakFinslerStructure I M Ωt)
    (hmeas : MeasurableSet Ωt) :
    Measurable (weakFinslerLagrangian I M Ωt) := by
  refine measurable_of_Iio fun a ↦ ?_
  have heq : weakFinslerLagrangian I M Ωt ⁻¹' Set.Iio a =
      ⋃ (q : ℚ) (_ : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < a),
        (fun v : TangentBundle I M ↦ Bundle.TotalSpace.mk' E v.proj ((q : ℝ)⁻¹ • v.2)) ⁻¹' Ωt := by
    ext v; simp [weakFinslerLagrangian_lt_iff_exists_rat hΩ, and_assoc]
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    hmeas.preimage (continuous_fiberScale (q : ℝ)⁻¹).measurable

/-- Dual Riemannian norm $\|\alpha_x\|_{g_x^*} = \sup \{|\alpha_x(\xi)| : \xi \in T_x M,\;
g_x(\xi, \xi) \le 1\}$ of a $1$-form $\alpha$ at $x \in M$ with respect to a continuous Riemannian
metric $g$ on $TM$. -/
noncomputable def dualRiemannianNorm
    (g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) : ℝ :=
  sSup ((fun ξ : TangentSpace I x ↦ |α x ξ|) '' {ξ : TangentSpace I x | g.inner x ξ ξ ≤ 1})

private lemma bddAbove_dualRiemannianNorm_image
    (g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    BddAbove ((fun ξ : TangentSpace I x ↦ |α x ξ|) ''
      {ξ : TangentSpace I x | g.inner x ξ ξ ≤ 1}) := by
  let e : TangentSpace I x ≃L[ℝ] E := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x
  have hvb : Bornology.IsVonNBounded ℝ (e '' {ξ : TangentSpace I x | g.inner x ξ ξ < 1}) :=
    (g.isVonNBounded x).image (e : TangentSpace I x →L[ℝ] E)
  obtain ⟨R, hR_pos, hR⟩ := ((NormedSpace.isVonNBounded_iff ℝ).mp hvb).exists_pos_norm_le
  let L : E →L[ℝ] ℝ := (α x).comp e.symm.toContinuousLinearMap
  refine ⟨‖L‖ * (2 * R), ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  have hhalf : g.inner x ((2⁻¹ : ℝ) • ξ) ((2⁻¹ : ℝ) • ξ) < 1 := by
    have hle : g.inner x ξ ξ ≤ 1 := hξ
    simp only [map_smul, smul_apply, smul_eq_mul]; linarith
  have hnorm_half : ‖e ((2⁻¹ : ℝ) • ξ)‖ ≤ R := hR _ ⟨(2⁻¹ : ℝ) • ξ, hhalf, rfl⟩
  have hnorm_e : ‖e ξ‖ ≤ 2 * R := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm_half; linarith
  have hL : |α x ξ| = ‖L (e ξ)‖ := by simp [L, Real.norm_eq_abs]
  dsimp only
  rw [hL]
  exact (L.le_opNorm (e ξ)).trans (mul_le_mul_of_nonneg_left hnorm_e (norm_nonneg L))

private lemma abs_apply_le_dualRiemannianNorm_mul_sqrt
    (g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) (ξ : TangentSpace I x) :
    |α x ξ| ≤ dualRiemannianNorm g α x * √(g.inner x ξ ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hpos : 0 < g.inner x ξ ξ := g.pos x ξ hξ
    let r : ℝ := √(g.inner x ξ ξ)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hunit : g.inner x (r⁻¹ • ξ) (r⁻¹ • ξ) ≤ 1 := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hsq : r * r = g.inner x ξ ξ := Real.mul_self_sqrt hpos.le
      rw [show r⁻¹ * (r⁻¹ * g.inner x ξ ξ) = (r * r)⁻¹ * g.inner x ξ ξ by ring,
        hsq, inv_mul_cancel₀ hpos.ne']
    have hle : |α x (r⁻¹ • ξ)| ≤ dualRiemannianNorm g α x :=
      le_csSup (bddAbove_dualRiemannianNorm_image g α x) ⟨r⁻¹ • ξ, hunit, rfl⟩
    rwa [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr_pos),
      inv_mul_le_iff₀ hr_pos, mul_comm] at hle

private lemma sqrt_inner_add_le
    (g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (x : M) (ξ η : TangentSpace I x) :
    √(g.inner x (ξ + η) (ξ + η)) ≤ √(g.inner x ξ ξ) + √(g.inner x η η) := by
  have hnn : ∀ ζ : TangentSpace I x, 0 ≤ g.inner x ζ ζ := fun ζ ↦ by
    rcases eq_or_ne ζ 0 with rfl | hζ; · simp
    exact (g.pos x ζ hζ).le
  have hcs : g.inner x ξ η ≤ √(g.inner x ξ ξ) * √(g.inner x η η) := by
    rcases eq_or_ne η 0 with rfl | hη; · simp
    have hη_pos : 0 < g.inner x η η := g.pos x η hη
    let t : ℝ := g.inner x ξ η / g.inner x η η
    have hquad : 0 ≤ g.inner x (ξ - t • η) (ξ - t • η) := hnn _
    have hexp : g.inner x (ξ - t • η) (ξ - t • η) =
        g.inner x ξ ξ - 2 * t * g.inner x ξ η + t ^ 2 * g.inner x η η := by
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, g.symm x η ξ]; ring
    rw [hexp] at hquad
    have hdiv : (g.inner x ξ η) ^ 2 ≤ g.inner x ξ ξ * g.inner x η η := by
      have hm := mul_le_mul_of_nonneg_right hquad hη_pos.le
      dsimp [t] at hm; field_simp [hη_pos.ne'] at hm; linarith
    rcases le_or_gt (g.inner x ξ η) 0 with hnp | hp
    · exact hnp.trans (by positivity)
    · rw [← Real.sqrt_sq hp.le, ← Real.sqrt_mul (hnn ξ)]
      exact Real.sqrt_le_sqrt hdiv
  rw [← Real.sqrt_sq (by positivity : 0 ≤ √(g.inner x ξ ξ) + √(g.inner x η η))]
  refine Real.sqrt_le_sqrt ?_
  have hexp : g.inner x (ξ + η) (ξ + η) =
      g.inner x ξ ξ + 2 * g.inner x ξ η + g.inner x η η := by
    simp only [map_add, add_apply, g.symm x η ξ]; ring
  rw [hexp, add_sq, Real.sq_sqrt (hnn ξ), Real.sq_sqrt (hnn η)]
  linarith

variable (I) in
/-- Randers weak Finsler structure
$\widetilde{\Omega}_{\mathrm{Ran}} =
\{(x, \xi) \in TM \mid \sqrt{g_x(\xi, \xi)} + \mu(x)\,\alpha_x(\xi) < 1\}$ associated to a
continuous Riemannian metric $g$ on $TM$, a $1$-form $\alpha$, and $\mu : M \to \mathbb{R}$. -/
noncomputable def randersWeakFinsler
    (g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (μ : M → ℝ) : Set (TangentBundle I M) :=
  {v : TangentBundle I M | √(g.inner v.proj v.2 v.2) + μ v.proj * α v.proj v.2 < 1}

lemma randersWeakFinsler_def
    (g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (μ : M → ℝ) :
    randersWeakFinsler I g α μ =
      {v : TangentBundle I M | √(g.inner v.proj v.2 v.2) + μ v.proj * α v.proj v.2 < 1} := rfl

@[simp, grind =]
lemma mem_randersWeakFinsler
    {g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _)}
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} {μ : M → ℝ} {v : TangentBundle I M} :
    v ∈ randersWeakFinsler I g α μ ↔
      √(g.inner v.proj v.2 v.2) + μ v.proj * α v.proj v.2 < 1 := Iff.rfl

/-- Every Randers subset $\widetilde{\Omega}_{\mathrm{Ran}}$ is a weak Finsler structure on $M$. -/
theorem isWeakFinslerStructure_randersWeakFinsler
    (g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (μ : M → ℝ) :
    IsWeakFinslerStructure I M (randersWeakFinsler I g α μ) := fun x ↦ by
  refine ⟨fun ξ hξ η hη a b ha hb hab ↦ ?_, by simp⟩
  simp only [mem_weakFinslerFiber, mem_randersWeakFinsler] at hξ hη ⊢
  change √(g.inner x (a • ξ + b • η) (a • ξ + b • η)) + μ x * α x (a • ξ + b • η) < 1
  have hsc : ∀ (c : ℝ), 0 ≤ c → ∀ ζ : TangentSpace I x,
      √(g.inner x (c • ζ) (c • ζ)) = c * √(g.inner x ζ ζ) := fun c hc ζ ↦ by
    simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
    rw [show c * c * g.inner x ζ ζ = c ^ 2 * g.inner x ζ ζ by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hsub := (sqrt_inner_add_le g x (a • ξ) (b • η)).trans_eq (by rw [hsc a ha, hsc b hb])
  have hlin : α x (a • ξ + b • η) = a * α x ξ + b * α x η := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using hη
  · linarith [mul_lt_mul_of_pos_left hξ ha_pos, mul_le_mul_of_nonneg_left hη.le hb]

/-- If the $1$-form $\alpha$ and function $\mu$ are continuous and satisfy
$|\mu(x)|\,\|\alpha_x\|_{g_x^*} < 1$ everywhere, then $\widetilde{\Omega}_{\mathrm{Ran}}$ is an
open weak Finsler structure on $M$ whose Lagrangian is the Randers norm
$p_{\widetilde{\Omega}_{\mathrm{Ran}}}(x, \xi) = \sqrt{g_x(\xi, \xi)} + \mu(x)\,\alpha_x(\xi)$. -/
theorem isOpen_and_lagrangian_randersWeakFinsler
    (g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} {μ : M → ℝ}
    (hα : Continuous (fun x : M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] ℝ) x (α x)))
    (hμ : Continuous μ) (hbound : ∀ x : M, |μ x| * dualRiemannianNorm g α x < 1) :
    IsOpen (randersWeakFinsler I g α μ) ∧ ∀ v : TangentBundle I M,
      weakFinslerLagrangian I M (randersWeakFinsler I g α μ) v =
        ENNReal.ofReal (√(g.inner v.proj v.2 v.2) + μ v.proj * α v.proj v.2) := by
  refine ⟨?_, fun ⟨x, ξ⟩ ↦ ?_⟩
  · have hg_sec : Continuous (fun v : TangentBundle I M ↦
        Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) v.proj (g.inner v.proj v.2 v.2)) :=
      (g.continuous.comp (FiberBundle.continuous_proj E (TangentSpace I))).clm_bundle_apply₂
        (F₁ := E) (F₂ := E) (F₃ := ℝ) continuous_id continuous_id
    have hg_cont : Continuous (fun v : TangentBundle I M ↦ √(g.inner v.proj v.2 v.2)) :=
      Real.continuous_sqrt.comp (continuous_iff_continuousAt.mpr fun v₀ ↦
        ((FiberBundle.continuousAt_totalSpace ℝ _).mp (hg_sec.continuousAt (x := v₀))).2)
    have hα_sec : Continuous (fun v : TangentBundle I M ↦
        Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) v.proj (α v.proj v.2)) :=
      (hα.comp (FiberBundle.continuous_proj E (TangentSpace I))).clm_bundle_apply
        (F₁ := E) (F₂ := ℝ) continuous_id
    have hα_cont : Continuous (fun v : TangentBundle I M ↦ α v.proj v.2) :=
      continuous_iff_continuousAt.mpr fun v₀ ↦
        ((FiberBundle.continuousAt_totalSpace ℝ _).mp (hα_sec.continuousAt (x := v₀))).2
    exact isOpen_Iio.preimage
      (hg_cont.add ((hμ.comp (FiberBundle.continuous_proj E (TangentSpace I))).mul hα_cont))
  · rcases eq_or_ne ξ 0 with rfl | hξ_ne
    · simp [weakFinslerLagrangian_zero
        ((isWeakFinslerStructure_randersWeakFinsler g α μ).zero_mem x)]
    · let q : ℝ := √(g.inner x ξ ξ) + μ x * α x ξ
      have hξ_pos : 0 < √(g.inner x ξ ξ) := Real.sqrt_pos.mpr (g.pos x ξ hξ_ne)
      have hq_pos : 0 < q := by
        have habs : |μ x * α x ξ| ≤ (|μ x| * dualRiemannianNorm g α x) * √(g.inner x ξ ξ) := by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (abs_apply_le_dualRiemannianNorm_mul_sqrt g α x ξ) (abs_nonneg _)
        have hlt := habs.trans_lt (mul_lt_mul_of_pos_right (hbound x) hξ_pos)
        dsimp [q]; linarith [neg_abs_le (μ x * α x ξ)]
      have hsc_inv : ∀ {s : ℝ}, 0 < s →
          √(g.inner x (s⁻¹ • ξ) (s⁻¹ • ξ)) + μ x * α x (s⁻¹ • ξ) = s⁻¹ * q := fun {s} hs ↦ by
        simp only [map_smul, smul_apply, smul_eq_mul]
        rw [← mul_assoc, show s⁻¹ * s⁻¹ = (s⁻¹) ^ 2 by ring, Real.sqrt_mul (sq_nonneg s⁻¹),
          Real.sqrt_sq (inv_nonneg.mpr hs.le)]; dsimp [q]; ring
      rw [weakFinslerLagrangian_eq_sInf]
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) (le_sInf ?_)
      · have hε_pos : 0 < (ε : ℝ) := by exact_mod_cast hε
        have ht_pos : 0 < q + (ε : ℝ) := add_pos hq_pos hε_pos
        have ht_mem : Bundle.TotalSpace.mk' E x ((q + (ε : ℝ))⁻¹ • ξ) ∈
            randersWeakFinsler I g α μ := by
          simp only [mem_randersWeakFinsler]
          change √(g.inner x ((q + (ε : ℝ))⁻¹ • ξ) ((q + (ε : ℝ))⁻¹ • ξ)) +
            μ x * α x ((q + (ε : ℝ))⁻¹ • ξ) < 1
          rw [hsc_inv ht_pos, inv_mul_lt_iff₀ ht_pos, mul_one]; linarith
        have hsle : sInf ((fun s : ℝ ↦ ENNReal.ofReal s) ''
            {s : ℝ | 0 < s ∧ Bundle.TotalSpace.mk' E x (s⁻¹ • ξ) ∈ randersWeakFinsler I g α μ}) ≤
            ENNReal.ofReal (q + (ε : ℝ)) := sInf_le ⟨q + (ε : ℝ), ⟨ht_pos, ht_mem⟩, rfl⟩
        exact hsle.trans_eq (by rw [ENNReal.ofReal_add hq_pos.le hε_pos.le,
          ENNReal.ofReal_coe_nnreal])
      · rintro _ ⟨t, ⟨ht_pos, ht_mem⟩, rfl⟩
        simp only [mem_randersWeakFinsler] at ht_mem
        change √(g.inner x (t⁻¹ • ξ) (t⁻¹ • ξ)) + μ x * α x (t⁻¹ • ξ) < 1 at ht_mem
        rw [hsc_inv ht_pos, inv_mul_lt_iff₀ ht_pos, mul_one] at ht_mem
        exact ENNReal.ofReal_le_ofReal ht_mem.le

end RegularityAndRanders

/-! ### 2. Piecewise-$C^1$ Path Groupoid and Weak Finsler Length -/

section PiecewiseC1Length

variable (I M) in
/-- The collection $\Gamma_{\mathrm{pw}}^{C^1}(M)$ of piecewise-$C^1$ interval paths in $M$:
either degenerate ($a = b$) or piecewise-$C^1$ (`TauCeti.Manifold.IsPiecewiseContMDiffOn I 1`)
on $[a, b]$. -/
def piecewiseC1Paths : Set (Metric.IntervalPath M) :=
  {γ : Metric.IntervalPath M |
    γ.a = γ.b ∨ TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ.toFun γ.a γ.b}

lemma piecewiseC1Paths_def : piecewiseC1Paths I M =
    {γ : Metric.IntervalPath M |
      γ.a = γ.b ∨ TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ.toFun γ.a γ.b} := rfl

@[simp, grind =]
lemma mem_piecewiseC1Paths {γ : Metric.IntervalPath M} :
    γ ∈ piecewiseC1Paths I M ↔
      γ.a = γ.b ∨ TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ.toFun γ.a γ.b := Iff.rfl

/-- Every path in `piecewiseC1Paths I M` is continuous on $[a, b]$. -/
theorem continuousOn_of_mem_piecewiseC1Paths {γ : Metric.IntervalPath M}
    (hγ : γ ∈ piecewiseC1Paths I M) : ContinuousOn γ.toFun (Set.Icc γ.a γ.b) := by
  rcases hγ with hab | hpw
  · rw [hab, Icc_self]; exact continuousOn_singleton _ _
  · exact hpw.continuousOn

private lemma isPiecewiseContMDiffOn_comp_add {γ : ℝ → M} {a b : ℝ} (c : ℝ)
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ (a + c) (b + c)) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 (fun t ↦ γ (t + c)) a b := by
  have hgen : ∀ u v : ℝ, TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ u v →
      TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 (fun t ↦ γ (t + c)) (u - c) (v - c) := by
    intro u v huv
    refine huv.induction_on (fun p q _ hpiece ↦ .of_contMDiffOn (by linarith) (hpiece.comp ?_ ?_))
      (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    · exact contMDiffOn_iff_contDiffOn.mpr (contDiff_id.add contDiff_const).contDiffOn
    · rintro t ⟨ht₁, ht₂⟩; exact ⟨by linarith, by linarith⟩
  simpa using hgen (a + c) (b + c) hγ

/-- `piecewiseC1Paths I M` is closed under path reversal. -/
theorem reverse_mem_piecewiseC1Paths {γ : Metric.IntervalPath M}
    (hγ : γ ∈ piecewiseC1Paths I M) : γ.reverse ∈ piecewiseC1Paths I M := by
  rcases hγ with hab | hpw
  · exact Or.inl hab
  · right
    have hgen : ∀ u v : ℝ, TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ.toFun u v →
        ∀ c : ℝ, TauCeti.Manifold.IsPiecewiseContMDiffOn I 1
          (fun t ↦ γ.toFun (c - t)) (c - v) (c - u) := fun u v huv ↦
      huv.induction_on
        (fun _ _ _ hpiece c ↦ .of_contMDiffOn (by linarith) (hpiece.comp
          (contMDiffOn_iff_contDiffOn.mpr (contDiff_const.sub contDiff_id).contDiffOn)
          fun _ ⟨ht₁, ht₂⟩ ↦ ⟨by linarith, by linarith⟩))
        (fun _ _ _ _ _ ih₁ ih₂ c ↦ (ih₂ c).trans (ih₁ c))
    simpa [sub_add_cancel_right, add_sub_cancel_left] using hgen γ.a γ.b hpw (γ.a + γ.b)

/-- The collection `piecewiseC1Paths I M` forms a path groupoid on $M$. -/
theorem isPathGroupoid_piecewiseC1Paths : Metric.IsPathGroupoid (piecewiseC1Paths I M) := by
  refine ⟨fun _ ↦ Or.inl rfl, fun γ₁ γ₂ h₁ h₂ hjoin ↦ ?_, fun γ c d hcd hac hdb hγ ↦ ?_,
    fun γ₁ γ₂ h₁ ha hb heq ↦ ?_⟩
  · have hshift : γ₂.a < γ₂.b →
        TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 (γ₁.concat γ₂).toFun
          γ₁.b (γ₁.b + γ₂.b - γ₂.a) := fun hlt₂ ↦ by
      have htr : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1
          (fun t ↦ γ₂.toFun (t + (γ₂.a - γ₁.b))) γ₁.b (γ₁.b + γ₂.b - γ₂.a) :=
        isPiecewiseContMDiffOn_comp_add (γ₂.a - γ₁.b)
          (by convert h₂.resolve_left hlt₂.ne using 1 <;> ring)
      exact htr.congr fun t ht ↦ by
        rw [Metric.IntervalPath.concat_apply_right hjoin ht.1]; congr 1; ring
    rcases γ₁.le.eq_or_lt with heq₁ | hlt₁
    · rcases γ₂.le.eq_or_lt with heq₂ | hlt₂
      · left; simp [heq₁, heq₂]
      · right; simpa [heq₁] using hshift hlt₂
    · have hpw₁ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 (γ₁.concat γ₂).toFun γ₁.a γ₁.b :=
        (h₁.resolve_left hlt₁.ne).congr fun t ht ↦ Metric.IntervalPath.concat_apply_left γ₁ γ₂ ht.2
      rcases γ₂.le.eq_or_lt with heq₂ | hlt₂
      · right; simpa [heq₂] using hpw₁
      · exact Or.inr (hpw₁.trans (hshift hlt₂))
  · rcases hcd.eq_or_lt with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ((hγ.resolve_left (hac.trans_lt (hlt.trans_le hdb)).ne).mono hac hlt hdb)
  · rcases h₁ with hab | hpw
    · exact Or.inl (ha.trans (hab.trans hb.symm))
    · right; rw [ha, hb]; exact hpw.congr heq

variable (I M) in
/-- Weak Finsler length $\ell_{\widetilde{\Omega}}(\gamma) = \int_a^b
p_{\widetilde{\Omega}}(\gamma(t), \dot{\gamma}(t))\,dt$ of an interval path $\gamma$ in $M$. -/
noncomputable def weakFinslerLength (Ωt : Set (TangentBundle I M))
    (γ : Metric.IntervalPath M) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc γ.a γ.b,
    weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E (γ.toFun t) (mfderiv% γ.toFun t 1))

lemma weakFinslerLength_def (Ωt : Set (TangentBundle I M)) (γ : Metric.IntervalPath M) :
    weakFinslerLength I M Ωt γ = ∫⁻ t in Set.Icc γ.a γ.b,
      weakFinslerLagrangian I M Ωt
        (Bundle.TotalSpace.mk' E (γ.toFun t) (mfderiv% γ.toFun t 1)) := rfl

lemma weakFinslerLength_eq_lintegral_Ioo (Ωt : Set (TangentBundle I M))
    (γ : Metric.IntervalPath M) :
    weakFinslerLength I M Ωt γ = ∫⁻ t in Set.Ioo γ.a γ.b,
      weakFinslerLagrangian I M Ωt
        (Bundle.TotalSpace.mk' E (γ.toFun t) (mfderiv% γ.toFun t 1)) := by
  rw [weakFinslerLength_def, restrict_Ioo_eq_restrict_Icc]

variable (I M) in
/-- Weak Finsler distance $d_{\widetilde{\Omega}}(x, y) = \inf \{\ell_{\widetilde{\Omega}}(\gamma) :
\gamma \in \Gamma_{\mathrm{pw}}^{C^1}(M)_{x, y}\}$ induced by $\widetilde{\Omega} \subseteq TM$. -/
noncomputable def weakFinslerDist (Ωt : Set (TangentBundle I M)) (x y : M) : ℝ≥0∞ :=
  Metric.weakLengthDist (piecewiseC1Paths I M) (weakFinslerLength I M Ωt) x y

lemma weakFinslerDist_def (Ωt : Set (TangentBundle I M)) (x y : M) :
    weakFinslerDist I M Ωt x y =
      Metric.weakLengthDist (piecewiseC1Paths I M) (weakFinslerLength I M Ωt) x y := rfl

private lemma continuous_unitTangentSection :
    Continuous (fun t : ℝ ↦
      (Bundle.TotalSpace.mk' ℝ t (1 : TangentSpace 𝓘(ℝ, ℝ) t) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have heq : (fun t : ℝ ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) t₀
      (Bundle.TotalSpace.mk' ℝ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))).2) = fun _ ↦ (1 : ℝ) := by
    ext t; rw [trivializationAt_model_space_apply]; rfl
  exact heq ▸ continuousAt_const

private lemma totalSpaceMk_mfderiv_eq_of_eventuallyEq {f g : ℝ → M} {t : ℝ} (hfg : f =ᶠ[𝓝 t] g) :
    (Bundle.TotalSpace.mk' E (f t) (mfderiv% f t 1) : TangentBundle I M) =
      Bundle.TotalSpace.mk' E (g t) (mfderiv% g t 1) := by
  obtain ⟨u, hu_sub, hu_open, htu⟩ := mem_nhds_iff.mp hfg
  have h1 : (Bundle.TotalSpace.mk' E (f t) (mfderiv% f t 1) : TangentBundle I M) =
      tangentMapWithin 𝓘(ℝ, ℝ) I f u (Bundle.TotalSpace.mk' ℝ t 1) := by
    simp [tangentMapWithin, mfderivWithin_of_mem_nhds (hu_open.mem_nhds htu)]
  have h2 : (Bundle.TotalSpace.mk' E (g t) (mfderiv% g t 1) : TangentBundle I M) =
      tangentMapWithin 𝓘(ℝ, ℝ) I g u (Bundle.TotalSpace.mk' ℝ t 1) := by
    simp [tangentMapWithin, mfderivWithin_of_mem_nhds (hu_open.mem_nhds htu)]
  exact (h1.trans (tangentMapWithin_congr (fun _ hx ↦ hu_sub hx) _ htu)).trans h2.symm

/-- When $p_{\widetilde{\Omega}}$ is Borel measurable on $TM$, the integrand
$t \mapsto p_{\widetilde{\Omega}}(\gamma(t), \dot{\gamma}(t))$ is a.e.-measurable along every
piecewise-$C^1$ path $\gamma \in \Gamma_{\mathrm{pw}}^{C^1}(M)$. -/
theorem aemeasurable_weakFinslerLagrangian_along_piecewiseC1Path [IsManifold I 1 M]
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    {Ωt : Set (TangentBundle I M)} (hp : Measurable (weakFinslerLagrangian I M Ωt))
    {γ : Metric.IntervalPath M} (hγ : γ ∈ piecewiseC1Paths I M) :
    AEMeasurable (fun t : ℝ ↦
      weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E (γ.toFun t) (mfderiv% γ.toFun t 1)))
      (volume.restrict (Set.Icc γ.a γ.b)) := by
  rcases hγ with hab | hpw
  · rw [← restrict_Ioo_eq_restrict_Icc, hab, Ioo_self, Measure.restrict_empty]
    exact aemeasurable_zero_measure
  · refine hpw.induction_on (fun u v huv hpiece ↦ ?_) (fun u v w huv hvw ih₁ ih₂ ↦ ?_)
    · rw [← restrict_Ioo_eq_restrict_Icc]
      have htm : ContinuousOn (tangentMapWithin 𝓘(ℝ, ℝ) I γ.toFun (Set.Icc u v))
          (Bundle.TotalSpace.proj ⁻¹' Set.Icc u v) :=
        hpiece.continuousOn_tangentMapWithin le_rfl (uniqueDiffOn_Icc huv).uniqueMDiffOn
      have hcomp : ContinuousOn
          (fun t : ℝ ↦ tangentMapWithin 𝓘(ℝ, ℝ) I γ.toFun (Set.Icc u v)
            (Bundle.TotalSpace.mk' ℝ t 1)) (Set.Ioo u v) :=
        htm.comp continuous_unitTangentSection.continuousOn fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩
      refine hp.comp_aemeasurable ((hcomp.aemeasurable measurableSet_Ioo).congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp [tangentMapWithin, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    · rw [← Icc_union_Icc_eq_Icc huv.le hvw.le, aemeasurable_union_iff]; exact ⟨ih₁, ih₂⟩

/-- Constant paths have weak Finsler length $0$. -/
theorem weakFinslerLength_isConstant {Ωt : Set (TangentBundle I M)}
    (hΩ : IsWeakFinslerStructure I M Ωt) {γ : Metric.IntervalPath M} (hc : γ.IsConstant) :
    weakFinslerLength I M Ωt γ = 0 := by
  rw [weakFinslerLength_eq_lintegral_Ioo]
  refine setLIntegral_eq_zero measurableSet_Ioo fun t ht ↦ ?_
  have hev : γ.toFun =ᶠ[𝓝 t] fun _ ↦ γ.toFun γ.a := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hc s hs
  have hmf : mfderiv% γ.toFun t 1 = 0 := by
    rw [hev.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero, zero_apply]
  rw [hmf]; exact weakFinslerLagrangian_zero (hΩ.zero_mem (γ.toFun t))

/-- Weak Finsler length depends only on the interval $[a, b]$ and the values of $\gamma$ on
$(a, b)$. -/
theorem weakFinslerLength_congr_Ioo {Ωt : Set (TangentBundle I M)}
    {γ₁ γ₂ : Metric.IntervalPath M} (ha : γ₂.a = γ₁.a) (hb : γ₂.b = γ₁.b)
    (heq : Set.EqOn γ₂.toFun γ₁.toFun (Set.Ioo γ₁.a γ₁.b)) :
    weakFinslerLength I M Ωt γ₂ = weakFinslerLength I M Ωt γ₁ := by
  rw [weakFinslerLength_eq_lintegral_Ioo, weakFinslerLength_eq_lintegral_Ioo, ha, hb]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hev : γ₂.toFun =ᶠ[𝓝 t] γ₁.toFun := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using heq hs
  rw [totalSpaceMk_mfderiv_eq_of_eventuallyEq hev]

/-- Subinterval domain additivity of `weakFinslerLength` along a single underlying curve. -/
private lemma weakFinslerLength_restrict_add (Ωt : Set (TangentBundle I M))
    (γ : Metric.IntervalPath M) {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    weakFinslerLength I M Ωt (γ.restrict (huv.trans hvw)) =
      weakFinslerLength I M Ωt (γ.restrict huv) + weakFinslerLength I M Ωt (γ.restrict hvw) := by
  simp only [weakFinslerLength_def, Metric.IntervalPath.restrict_a,
    Metric.IntervalPath.restrict_b, Metric.IntervalPath.restrict_toFun]
  rw [← Icc_union_Ioc_eq_Icc huv hvw, lintegral_union measurableSet_Ioc
    (disjoint_iff_forall_ne.mpr fun _ hx _ hy ↦ (hx.2.trans_lt hy.1).ne),
    restrict_Ioc_eq_restrict_Icc]
  rfl

/-- Additivity of `weakFinslerLength` under concatenation of endpoint-compatible interval paths. -/
theorem weakFinslerLength_concat (Ωt : Set (TangentBundle I M))
    {γ₁ γ₂ : Metric.IntervalPath M} (hjoin : γ₁.toFun γ₁.b = γ₂.toFun γ₂.a) :
    weakFinslerLength I M Ωt (γ₁.concat γ₂) =
      weakFinslerLength I M Ωt γ₁ + weakFinslerLength I M Ωt γ₂ := by
  have hb₂ : γ₁.b ≤ γ₁.b + γ₂.b - γ₂.a := by linarith [γ₂.le]
  have hcat : γ₁.concat γ₂ = (γ₁.concat γ₂).restrict (γ₁.le.trans hb₂) := by
    ext <;> simp
  rw [hcat, weakFinslerLength_restrict_add Ωt (γ₁.concat γ₂) γ₁.le hb₂]
  have hleft : weakFinslerLength I M Ωt ((γ₁.concat γ₂).restrict γ₁.le) =
      weakFinslerLength I M Ωt γ₁ :=
    weakFinslerLength_congr_Ioo rfl rfl fun t ht ↦
      Metric.IntervalPath.concat_apply_left γ₁ γ₂ ht.2.le
  let c : ℝ := γ₂.a - γ₁.b
  let γ₂_shift : Metric.IntervalPath M :=
    ⟨γ₁.b, γ₁.b + γ₂.b - γ₂.a, hb₂, fun t ↦ γ₂.toFun (t + c)⟩
  have hright_congr : weakFinslerLength I M Ωt ((γ₁.concat γ₂).restrict hb₂) =
      weakFinslerLength I M Ωt γ₂_shift :=
    weakFinslerLength_congr_Ioo rfl rfl fun t ht ↦ by
      rw [Metric.IntervalPath.restrict_toFun,
        Metric.IntervalPath.concat_apply_right hjoin ht.1.le]
      dsimp [γ₂_shift, c]; congr 1; ring
  have hright_shift : weakFinslerLength I M Ωt γ₂_shift = weakFinslerLength I M Ωt γ₂ := by
    rw [weakFinslerLength_eq_lintegral_Ioo, weakFinslerLength_eq_lintegral_Ioo]
    let F : ℝ → ℝ≥0∞ := fun s ↦
      weakFinslerLagrangian I M Ωt
        (Bundle.TotalSpace.mk' E (γ₂.toFun s) (mfderiv% γ₂.toFun s 1))
    have hpt : ∀ t : ℝ,
        weakFinslerLagrangian I M Ωt
            (Bundle.TotalSpace.mk' E (γ₂_shift.toFun t) (mfderiv% γ₂_shift.toFun t 1)) =
          F (t + c) := fun t ↦ by
      dsimp [γ₂_shift, F]
      congr 1; refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ γ₂.toFun (s + c)) t 1 =
        mfderiv 𝓘(ℝ, ℝ) I γ₂.toFun (t + c) 1
      have htr : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s + c) t :=
        (differentiableAt_id.add (differentiableAt_const c)).mdifferentiableAt
      have hderiv_tr : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s + c) t 1 = 1 := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun s : ℝ ↦ s + c) t (1 : ℝ) = (1 : ℝ)
        rw [fderiv_apply_one_eq_deriv, deriv_add_const, deriv_id'']
      by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ₂.toFun (t + c)
      · change mfderiv 𝓘(ℝ, ℝ) I (γ₂.toFun ∘ fun s ↦ s + c) t 1 = _
        rw [mfderiv_comp t hmd htr, ContinuousLinearMap.comp_apply, hderiv_tr]
      · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ γ₂.toFun (s + c)) t := by
          intro hcomp
          have hsub : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ u - c) (t + c) :=
            (differentiableAt_id.sub (differentiableAt_const c)).mdifferentiableAt
          have h1 := MDifferentiableAt.comp (t + c) (by simpa [add_sub_cancel_right] using hcomp)
            hsub
          exact hmd (by simpa [Function.comp_def, sub_add_cancel] using h1)
        rw [mfderiv_zero_of_not_mdifferentiableAt hnot,
          mfderiv_zero_of_not_mdifferentiableAt hmd, zero_apply, zero_apply]
    simp_rw [hpt]
    have hpre : (fun s : ℝ ↦ s + c) ⁻¹' Set.Ioo γ₂.a γ₂.b = Set.Ioo γ₂_shift.a γ₂_shift.b := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioo, γ₂_shift, c]; constructor <;>
        rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmeas : MeasurableSet ((fun s : ℝ ↦ s + c) ⁻¹' Set.Ioo γ₂.a γ₂.b) :=
      measurableSet_Ioo.preimage (measurable_id.add measurable_const)
    rw [← hpre, ← lintegral_indicator hmeas, ← lintegral_indicator measurableSet_Ioo]
    have hind : ∀ t : ℝ, Set.indicator ((fun s : ℝ ↦ s + c) ⁻¹' Set.Ioo γ₂.a γ₂.b)
        (fun t ↦ F (t + c)) t = Set.indicator (Set.Ioo γ₂.a γ₂.b) F (t + c) := fun t ↦
      Set.indicator_comp_right (fun s : ℝ ↦ s + c) (s := Set.Ioo γ₂.a γ₂.b) (g := F) (x := t)
    simp_rw [hind]
    exact lintegral_add_right_eq_self (Set.indicator (Set.Ioo γ₂.a γ₂.b) F) c
  rw [hleft, hright_congr, hright_shift]

private lemma isOpen_setOf_mfderiv_ne_zero [IsManifold I 1 M] {f : ℝ → M} {a b : ℝ}
    (hab : a < b) (hf : ContMDiffOn 𝓘(ℝ, ℝ) I 1 f (Set.Icc a b)) :
    IsOpen {t : ℝ | t ∈ Set.Ioo a b ∧ mfderiv% f t 1 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]; rintro t₀ ⟨ht₀, hne⟩
  have htm : ContinuousOn (tangentMapWithin 𝓘(ℝ, ℝ) I f (Set.Icc a b))
      (Bundle.TotalSpace.proj ⁻¹' Set.Icc a b) :=
    hf.continuousOn_tangentMapWithin le_rfl (uniqueDiffOn_Icc hab).uniqueMDiffOn
  have hcomp : ContinuousOn
      (fun t : ℝ ↦ tangentMapWithin 𝓘(ℝ, ℝ) I f (Set.Icc a b) (Bundle.TotalSpace.mk' ℝ t 1))
      (Set.Ioo a b) :=
    htm.comp continuous_unitTangentSection.continuousOn fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩
  let g : ℝ → TangentBundle I M := fun t ↦
    tangentMapWithin 𝓘(ℝ, ℝ) I f (Set.Icc a b) (Bundle.TotalSpace.mk' ℝ t 1)
  have hg_contAt : ContinuousAt g t₀ := hcomp.continuousAt (Ioo_mem_nhds ht₀.1 ht₀.2)
  let e := trivializationAt E (TangentSpace I) (f t₀)
  have hmem_src : g t₀ ∈ e.source :=
    e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f t₀))
  have hsrc_ev : ∀ᶠ t in 𝓝 t₀, g t ∈ e.source :=
    hg_contAt.preimage_mem_nhds (e.open_source.mem_nhds hmem_src)
  have he_snd_contAt : ContinuousAt (fun t : ℝ ↦ (e (g t)).2) t₀ :=
    ((e.continuousOn.continuousAt (e.open_source.mem_nhds hmem_src)).comp hg_contAt).snd
  have hg_t₀_ne : (e (g t₀)).2 ≠ 0 := by
    have hgt₀ : g t₀ = Bundle.TotalSpace.mk' E (f t₀) (mfderiv% f t₀ 1) := by
      simp [g, tangentMapWithin, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht₀.1 ht₀.2)]
    have hsnd := congrArg Prod.snd (e.apply_eq_prod_continuousLinearEquivAt ℝ (f t₀)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f t₀)) (mfderiv% f t₀ 1))
    rw [hgt₀, hsnd]
    exact (map_ne_zero_iff _ (ContinuousLinearEquiv.injective _)).mpr hne
  have hev_ne : ∀ᶠ t in 𝓝 t₀, (e (g t)).2 ≠ 0 :=
    he_snd_contAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hg_t₀_ne)
  filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2, hsrc_ev, hev_ne] with t ht htsrc htne
  refine ⟨ht, fun hzero ↦ htne ?_⟩
  have hgt : g t = Bundle.TotalSpace.mk' E (f t) (mfderiv% f t 1) := by
    simp [g, tangentMapWithin, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  rw [hgt, hzero] at htsrc ⊢
  exact congrArg Prod.snd (e.zeroSection ℝ (e.mem_source.mp htsrc))

private lemma exists_coord_contDiffAt_deriv_ne_zero [IsManifold I 1 M]
    {f : ℝ → M} {a b t₀ : ℝ} (hf : ContMDiffOn 𝓘(ℝ, ℝ) I 1 f (Set.Icc a b))
    (ht₀ : t₀ ∈ Set.Ioo a b) (hne : mfderiv% f t₀ 1 ≠ 0) :
    ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) 1 ψ (f t₀) ∧
      ContDiffAt ℝ 1 (ψ ∘ f) t₀ ∧ deriv (ψ ∘ f) t₀ ≠ 0 := by
  have hf_at : ContMDiffAt 𝓘(ℝ, ℝ) I 1 f t₀ := hf.contMDiffAt (Icc_mem_nhds ht₀.1 ht₀.2)
  have hf_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I f t₀ := hf_at.mdifferentiableAt one_ne_zero
  let e := extChartAt I (f t₀)
  have he_at : ContMDiffAt I 𝓘(ℝ, E) 1 e (f t₀) := contMDiffAt_extChartAt
  have hv_ne : (mfderiv I 𝓘(ℝ, E) e (f t₀)) (mfderiv 𝓘(ℝ, ℝ) I f t₀ 1) ≠ 0 := fun h0 ↦
    hne (show (ContinuousLinearMap.id ℝ (TangentSpace I (f t₀))) (mfderiv 𝓘(ℝ, ℝ) I f t₀ 1) = 0 by
      rw [← mfderiv_extChartAt_self (I := I) (x := f t₀)]; exact h0)
  have hcomp_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ f) t₀ 1 =
      (mfderiv I 𝓘(ℝ, E) e (f t₀)) (mfderiv 𝓘(ℝ, ℝ) I f t₀ 1) := by
    rw [mfderiv_comp t₀ (he_at.mdifferentiableAt one_ne_zero) hf_mdiff,
      ContinuousLinearMap.comp_apply]
  have hderiv_ef_ne : deriv (e ∘ f) t₀ ≠ 0 := fun h0 ↦ hv_ne <| by
    have heq_fd : NormedSpace.fromTangentSpace (e (f t₀))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ f) t₀ 1) = deriv (e ∘ f) t₀ := by
      rw [mfderiv_eq_fderiv]; exact fderiv_apply_one_eq_deriv
    rw [← hcomp_mf]
    exact (NormedSpace.fromTangentSpace (e (f t₀))).injective (by rw [heq_fd, h0, map_zero])
  obtain ⟨L, -, hL_apply⟩ := exists_dual_vector ℝ (deriv (e ∘ f) t₀)
    (norm_ne_zero_iff.mpr hderiv_ef_ne)
  let ψ : M → ℝ := L ∘ e
  have hψ_at : ContMDiffAt I 𝓘(ℝ, ℝ) 1 ψ (f t₀) := L.contDiff.contMDiff.contMDiffAt.comp _ he_at
  have hef_cd : ContDiffAt ℝ 1 (e ∘ f) t₀ := contMDiffAt_iff_contDiffAt.mp (he_at.comp t₀ hf_at)
  have hderiv_L : deriv (ψ ∘ f) t₀ = L (deriv (e ∘ f) t₀) :=
    (L.hasFDerivAt.comp_hasDerivAt t₀ (hef_cd.differentiableAt one_ne_zero).hasDerivAt).deriv
  exact ⟨ψ, hψ_at, contMDiffAt_iff_contDiffAt.mp (hψ_at.comp t₀ hf_at),
    hderiv_L.trans hL_apply ▸ norm_ne_zero_iff.mpr hderiv_ef_ne⟩

private lemma hasDerivAt_and_mfderiv_reparam_at_pos [IsManifold I 1 M]
    {γ : ℝ → M} {φ : ℝ → ℝ} {a b c d s₀ : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b))
    (hφγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (γ ∘ φ) (Set.Icc c d))
    (hcont : ContinuousOn φ (Set.Icc c d)) (hmono : StrictMonoOn φ (Set.Icc c d))
    (hφ_maps : Set.MapsTo φ (Set.Ioo c d) (Set.Ioo a b)) (hs₀ : s₀ ∈ Set.Ioo c d)
    (hne : mfderiv% γ (φ s₀) 1 ≠ 0) :
    HasDerivAt φ (deriv φ s₀) s₀ ∧ 0 ≤ deriv φ s₀ ∧
      mfderiv% (γ ∘ φ) s₀ 1 = deriv φ s₀ • mfderiv% γ (φ s₀) 1 := by
  let t₀ := φ s₀
  have ht₀ : t₀ ∈ Set.Ioo a b := hφ_maps hs₀
  obtain ⟨ψ, hψ_at, hψγ_cd, hψγ_ne⟩ := exists_coord_contDiffAt_deriv_ne_zero hγ ht₀ hne
  have hstrict : HasStrictDerivAt (ψ ∘ γ) (deriv (ψ ∘ γ) t₀) t₀ :=
    hψγ_cd.hasStrictDerivAt_deriv one_ne_zero
  let R := (hstrict.hasStrictFDerivAt_equiv hψγ_ne).toOpenPartialHomeomorph (ψ ∘ γ)
  have hev_φ : R.symm ∘ (ψ ∘ (γ ∘ φ)) =ᶠ[𝓝 s₀] φ :=
    (hcont.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)).eventually <| R.eventually_left_inverse
      (hstrict.hasStrictFDerivAt_equiv hψγ_ne).mem_toOpenPartialHomeomorph_source
  have hR_symm_diff : DifferentiableAt ℝ R.symm ((ψ ∘ γ) t₀) :=
    ((hstrict.hasStrictFDerivAt_equiv hψγ_ne).to_localInverse).differentiableAt
  have hψφγ_cd : ContDiffAt ℝ 1 (ψ ∘ (γ ∘ φ)) s₀ :=
    contMDiffAt_iff_contDiffAt.mp (hψ_at.comp s₀ (hφγ.contMDiffAt (Icc_mem_nhds hs₀.1 hs₀.2)))
  have hφ_diffAt : DifferentiableAt ℝ φ s₀ :=
    (hR_symm_diff.comp s₀ (hψφγ_cd.differentiableAt one_ne_zero)).congr_of_eventuallyEq hev_φ.symm
  have hnonneg : 0 ≤ deriv φ s₀ := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs₀.1 hs₀.2)]
    exact hmono.monotoneOn.derivWithin_nonneg
  have hchain : mfderiv% (γ ∘ φ) s₀ 1 = deriv φ s₀ • mfderiv% γ t₀ 1 := by
    have hγ_md := (hγ.contMDiffAt (Icc_mem_nhds ht₀.1 ht₀.2)).mdifferentiableAt one_ne_zero
    rw [mfderiv_comp s₀ hγ_md hφ_diffAt.mdifferentiableAt, ContinuousLinearMap.comp_apply]
    have hmf_φ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s₀ 1 = deriv φ s₀ • (1 : TangentSpace 𝓘(ℝ, ℝ) t₀) := by
      rw [mfderiv_eq_fderiv]; change fderiv ℝ φ s₀ (1 : ℝ) = deriv φ s₀ • (1 : ℝ)
      rw [fderiv_apply_one_eq_deriv, smul_eq_mul, mul_one]
    rw [hmf_φ, map_smul]
  exact ⟨hφ_diffAt.hasDerivAt, hnonneg, hchain⟩

private lemma volume_zero_crit_pullback [IsManifold I 1 M]
    {γ : ℝ → M} {φ : ℝ → ℝ} {a b c d : ℝ} (hcd : c < d)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b))
    (hφγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (γ ∘ φ) (Set.Icc c d))
    (hcont : ContinuousOn φ (Set.Icc c d)) (hmono : StrictMonoOn φ (Set.Icc c d))
    (hφc : φ c = a) (hφd : φ d = b) :
    volume {s : ℝ | s ∈ Set.Ioo c d ∧ mfderiv% γ (φ s) 1 = 0 ∧ mfderiv% (γ ∘ φ) s 1 ≠ 0} = 0 := by
  let S : Set ℝ := {s : ℝ | s ∈ Set.Ioo c d ∧ mfderiv% γ (φ s) 1 = 0 ∧
    mfderiv% (γ ∘ φ) s 1 ≠ 0}
  refine measure_null_of_locally_null S fun s₀ hs₀ ↦ ?_
  have hs₀_Ioo : s₀ ∈ Set.Ioo c d := hs₀.1
  obtain ⟨ψ, hψ_at, hψφγ_cd, hψφγ_ne⟩ :=
    exists_coord_contDiffAt_deriv_ne_zero hφγ hs₀_Ioo hs₀.2.2
  let f_equiv := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv (ψ ∘ (γ ∘ φ)) s₀) hψφγ_ne)
  have hf'_at : HasFDerivAt (ψ ∘ (γ ∘ φ)) (f_equiv : ℝ →L[ℝ] ℝ) s₀ :=
    (hψφγ_cd.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt_equiv hψφγ_ne
  let R := hψφγ_cd.toOpenPartialHomeomorph (ψ ∘ (γ ∘ φ)) hf'_at one_ne_zero
  have hs₀_src : s₀ ∈ R.source :=
    hψφγ_cd.mem_toOpenPartialHomeomorph_source hf'_at one_ne_zero
  have hR_symm_cd : ContDiffAt ℝ 1 R.symm ((ψ ∘ (γ ∘ φ)) s₀) := by
    have hloc := hψφγ_cd.to_localInverse hf'_at one_ne_zero
    have heq_fn : hψφγ_cd.localInverse hf'_at one_ne_zero = R.symm := rfl
    rwa [heq_fn] at hloc
  obtain ⟨W_symm, hW_symm_nhds, hR_symm_cdOn⟩ :=
    hR_symm_cd.contDiffOn (m := 1) le_rfl (by simp)
  rw [mem_nhds_iff] at hW_symm_nhds
  obtain ⟨U_symm, hU_symm_sub, hU_symm_open, hy₀_U_symm⟩ := hW_symm_nhds
  have hφs₀_Ioo : φ s₀ ∈ Set.Ioo a b := by
    rw [← hφc, ← hφd]
    exact ⟨hmono ⟨le_rfl, hcd.le⟩ ⟨hs₀_Ioo.1.le, hs₀_Ioo.2.le⟩ hs₀_Ioo.1,
      hmono ⟨hs₀_Ioo.1.le, hs₀_Ioo.2.le⟩ ⟨hcd.le, le_rfl⟩ hs₀_Ioo.2⟩
  obtain ⟨Vψ, hVψ_mem, -, hψ_contOn⟩ := hψ_at.contMDiffOn (m := 1) le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ, mem_nhds_iff] at hVψ_mem
  obtain ⟨Uψ, hUψ_sub, hUψ_open, hφs₀_Uψ⟩ := hVψ_mem
  have hγ_contAt : ContinuousAt γ (φ s₀) :=
    (hγ.contMDiffAt (Icc_mem_nhds hφs₀_Ioo.1 hφs₀_Ioo.2)).continuousAt
  have hW_nhds : Set.Ioo a b ∩ γ ⁻¹' Uψ ∈ 𝓝 (φ s₀) :=
    Filter.inter_mem (Ioo_mem_nhds hφs₀_Ioo.1 hφs₀_Ioo.2)
      (hγ_contAt.preimage_mem_nhds (hUψ_open.mem_nhds hφs₀_Uψ))
  obtain ⟨δ₁, hδ₁_pos, hball_W⟩ := Metric.mem_nhds_iff.mp hW_nhds
  have hφ_contAt : ContinuousAt φ s₀ := hcont.continuousAt (Icc_mem_nhds hs₀_Ioo.1 hs₀_Ioo.2)
  have hI₀_nhds : Set.Ioo c d ∩ R.source ∩ (ψ ∘ (γ ∘ φ)) ⁻¹' U_symm ∩
      φ ⁻¹' Metric.ball (φ s₀) δ₁ ∈ 𝓝 s₀ :=
    Filter.inter_mem
      (Filter.inter_mem
        (Filter.inter_mem (Ioo_mem_nhds hs₀_Ioo.1 hs₀_Ioo.2) (R.open_source.mem_nhds hs₀_src))
        (hψφγ_cd.continuousAt.preimage_mem_nhds (hU_symm_open.mem_nhds hy₀_U_symm)))
      (hφ_contAt.preimage_mem_nhds (Metric.ball_mem_nhds (φ s₀) hδ₁_pos))
  obtain ⟨δ₀, hδ₀_pos, hball_I₀⟩ := Metric.mem_nhds_iff.mp hI₀_nhds
  let I₀ : Set ℝ := Set.Ioo (s₀ - δ₀) (s₀ + δ₀)
  have hs₀_I₀ : s₀ ∈ I₀ := ⟨by linarith, by linarith⟩
  have hsub : I₀ ⊆ Set.Ioo c d ∩ R.source ∩ (ψ ∘ (γ ∘ φ)) ⁻¹' U_symm ∩
      φ ⁻¹' Metric.ball (φ s₀) δ₁ := fun s (hs : s ∈ I₀) ↦
    hball_I₀ (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1],
      by linarith [hs.2]⟩))
  let Z : Set ℝ := {t : ℝ | t ∈ φ '' I₀ ∧ mfderiv% γ t 1 = 0}
  have hderiv_zero_on_Z : ∀ t ∈ Z,
      HasFDerivWithinAt (ψ ∘ γ) (0 : ℝ →L[ℝ] ℝ) Z t := by
    rintro t ⟨⟨s, hsI₀, rfl⟩, hmf0⟩
    have ht_W := hball_W (hsub hsI₀).2
    have hγ_md_t : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ s) :=
      (hγ.contMDiffAt (Icc_mem_nhds ht_W.1.1 ht_W.1.2)).mdifferentiableAt one_ne_zero
    have hψ_md_t : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ (γ (φ s)) :=
      ((hψ_contOn.mono hUψ_sub).contMDiffAt (hUψ_open.mem_nhds ht_W.2)).mdifferentiableAt
        one_ne_zero
    have hcomp_diff : DifferentiableAt ℝ (ψ ∘ γ) (φ s) :=
      mdifferentiableAt_iff_differentiableAt.mp (hψ_md_t.comp (φ s) hγ_md_t)
    have hderiv0 : deriv (ψ ∘ γ) (φ s) = 0 := by
      have hmfeq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ψ ∘ γ) (φ s) 1 = 0 := by
        rw [mfderiv_comp (φ s) hψ_md_t hγ_md_t, ContinuousLinearMap.comp_apply, hmf0, map_zero]
      have hfeq : NormedSpace.fromTangentSpace ((ψ ∘ γ) (φ s))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ψ ∘ γ) (φ s) 1) = deriv (ψ ∘ γ) (φ s) := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (ψ ∘ γ) (φ s) (1 : ℝ) = deriv (ψ ∘ γ) (φ s)
        exact fderiv_apply_one_eq_deriv
      rw [← hfeq, hmfeq, map_zero]
    have hd : HasDerivAt (ψ ∘ γ) 0 (φ s) := hderiv0 ▸ hcomp_diff.hasDerivAt
    exact (by simpa using hd.hasFDerivAt : HasFDerivAt (ψ ∘ γ) 0 (φ s)).hasFDerivWithinAt
  have hdet0 : ((0 : ℝ →L[ℝ] ℝ)).det = 0 := by
    rw [show (0 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) by ext; simp,
      ContinuousLinearMap.det_toSpanSingleton]
  have hvol_imZ : volume ((ψ ∘ γ) '' Z) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hderiv_zero_on_Z (fun _ _ ↦ hdet0)
  have hR_symm_diffOn : DifferentiableOn ℝ R.symm ((ψ ∘ γ) '' Z) :=
    ((hR_symm_cdOn.differentiableOn one_ne_zero).mono hU_symm_sub).mono
      (by rintro _ ⟨_, ⟨⟨s, hsI₀, rfl⟩, -⟩, rfl⟩; exact (hsub hsI₀).1.2)
  have hvol_Rsymm : volume (R.symm '' ((ψ ∘ γ) '' Z)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hR_symm_diffOn hvol_imZ
  refine ⟨S ∩ I₀, inter_mem_nhdsWithin S (isOpen_Ioo.mem_nhds hs₀_I₀),
    measure_mono_null (fun s ⟨hsS, hsI₀⟩ ↦ ?_) hvol_Rsymm⟩
  exact ⟨(ψ ∘ γ) (φ s), ⟨φ s, ⟨⟨s, hsI₀, rfl⟩, hsS.2.1⟩, rfl⟩, R.left_inv (hsub hsI₀).1.1.2⟩

private lemma weakFinslerLength_reparam_of_contMDiffOn [IsManifold I 1 M]
    {Ωt : Set (TangentBundle I M)} (hΩ : IsWeakFinslerStructure I M Ωt)
    {γ : Metric.IntervalPath M} {c d : ℝ} {φ : ℝ → ℝ} (hab : γ.a < γ.b) (hcd : c < d)
    (hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ.toFun (Set.Icc γ.a γ.b))
    (hφγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (γ.toFun ∘ φ) (Set.Icc c d))
    (hcont : ContinuousOn φ (Set.Icc c d)) (hmono : StrictMonoOn φ (Set.Icc c d))
    (hφc : φ c = γ.a) (hφd : φ d = γ.b) :
    weakFinslerLength I M Ωt (γ.reparam hcd.le φ) = weakFinslerLength I M Ωt γ := by
  let u : ℝ → ℝ≥0∞ := fun t ↦
    weakFinslerLagrangian I M Ωt (Bundle.TotalSpace.mk' E (γ.toFun t) (mfderiv% γ.toFun t 1))
  let w : ℝ → ℝ≥0∞ := fun s ↦
    weakFinslerLagrangian I M Ωt
      (Bundle.TotalSpace.mk' E ((γ.toFun ∘ φ) s) (mfderiv% (γ.toFun ∘ φ) s 1))
  rw [weakFinslerLength_eq_lintegral_Ioo, weakFinslerLength_eq_lintegral_Ioo,
    Metric.IntervalPath.reparam_a, Metric.IntervalPath.reparam_b,
    Metric.IntervalPath.reparam_toFun]
  change ∫⁻ s in Set.Ioo c d, w s = ∫⁻ t in Set.Ioo γ.a γ.b, u t
  let U : Set ℝ := {t : ℝ | t ∈ Set.Ioo γ.a γ.b ∧ mfderiv% γ.toFun t 1 ≠ 0}
  have hU_open : IsOpen U := isOpen_setOf_mfderiv_ne_zero hab hγ_c1
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_sub : U ⊆ Set.Ioo γ.a γ.b := fun _ ht ↦ ht.1
  have hφ_im_Ioo : φ '' Set.Ioo c d = Set.Ioo γ.a γ.b := by
    rw [← hφc, ← hφd]; exact hcont.image_Ioo_of_strictMonoOn hcd.le hmono
  have hφ_maps : Set.MapsTo φ (Set.Ioo c d) (Set.Ioo γ.a γ.b) :=
    fun _ hs ↦ hφ_im_Ioo ▸ Set.mem_image_of_mem φ hs
  let U' : Set ℝ := Set.Ioo c d ∩ φ ⁻¹' U
  have hU'_meas : MeasurableSet U' :=
    ((hcont.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hU_open).measurableSet
  have hU'_im : φ '' U' = U := Subset.antisymm (by rintro _ ⟨_, hs, rfl⟩; exact hs.2) fun t ht ↦ by
    obtain ⟨s, hs, rfl⟩ := hφ_im_Ioo.symm ▸ ht.1; exact ⟨s, ⟨hs, ht⟩, rfl⟩
  have hU_int : ∫⁻ t in U, u t = ∫⁻ s in U', w s := by
    rw [← hU'_im]
    have hderiv_U' : ∀ s ∈ U', HasDerivWithinAt φ (deriv φ s) U' s := fun s hs ↦
      (hasDerivAt_and_mfderiv_reparam_at_pos hγ_c1 hφγ_c1 hcont hmono hφ_maps hs.1 hs.2.2).1
        |>.hasDerivWithinAt
    rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hU'_meas hderiv_U'
      (hmono.monotoneOn.mono (inter_subset_left.trans Ioo_subset_Icc_self)) u]
    refine setLIntegral_congr_fun hU'_meas fun s hs ↦ ?_
    obtain ⟨-, hnn, hch⟩ :=
      hasDerivAt_and_mfderiv_reparam_at_pos hγ_c1 hφγ_c1 hcont hmono hφ_maps hs.1 hs.2.2
    dsimp only [u, w, Function.comp_apply]
    rw [hch, weakFinslerLagrangian_smul_of_nonneg hΩ hnn]
  have hK_int : ∫⁻ t in Set.Ioo γ.a γ.b \ U, u t = 0 := by
    refine setLIntegral_eq_zero (measurableSet_Ioo.diff hU_meas) fun t ht ↦ ?_
    have hmf0 : mfderiv% γ.toFun t 1 = 0 := by by_contra hne; exact ht.2 ⟨ht.1, hne⟩
    dsimp only [u]; rw [hmf0]; exact weakFinslerLagrangian_zero (hΩ.zero_mem (γ.toFun t))
  have hK'_int : ∫⁻ s in Set.Ioo c d \ U', w s = 0 := by
    let S : Set ℝ := {s : ℝ | s ∈ Set.Ioo c d ∧ mfderiv% γ.toFun (φ s) 1 = 0 ∧
      mfderiv% (γ.toFun ∘ φ) s 1 ≠ 0}
    have hvolS : volume S = 0 :=
      volume_zero_crit_pullback hcd hγ_c1 hφγ_c1 hcont hmono hφc hφd
    have hae : w =ᵐ[volume.restrict (Set.Ioo c d \ U')] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioo.diff hU'_meas)]
      refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hvolS) fun s hsS hsK' ↦ ?_
      have hmf_γ : mfderiv% γ.toFun (φ s) 1 = 0 := by
        by_contra hne; exact hsK'.2 ⟨hsK'.1, hφ_maps hsK'.1, hne⟩
      have hmf_comp : mfderiv% (γ.toFun ∘ φ) s 1 = 0 := by
        by_contra hne_c; exact hsS ⟨hsK'.1, hmf_γ, hne_c⟩
      dsimp only [w, Pi.zero_apply]; rw [hmf_comp]
      exact weakFinslerLagrangian_zero (hΩ.zero_mem ((γ.toFun ∘ φ) s))
    exact lintegral_eq_zero_of_ae_eq_zero hae
  have hsplit_t : ∫⁻ t in Set.Ioo γ.a γ.b, u t =
      (∫⁻ t in U, u t) + ∫⁻ t in Set.Ioo γ.a γ.b \ U, u t := by
    conv_lhs => rw [← union_sdiff_cancel hU_sub]
    exact lintegral_union (measurableSet_Ioo.diff hU_meas) disjoint_sdiff_self_right
  have hsplit_s : ∫⁻ s in Set.Ioo c d, w s =
      (∫⁻ s in U', w s) + ∫⁻ s in Set.Ioo c d \ U', w s := by
    conv_lhs => rw [← union_sdiff_cancel (inter_subset_left : U' ⊆ Set.Ioo c d)]
    exact lintegral_union (measurableSet_Ioo.diff hU'_meas) disjoint_sdiff_self_right
  rw [hsplit_s, hsplit_t, hK_int, hK'_int, add_zero, add_zero, hU_int]

private lemma weakFinslerLength_reparam_of_single_left [IsManifold I 1 M]
    {Ωt : Set (TangentBundle I M)} (hΩ : IsWeakFinslerStructure I M Ωt)
    {f : ℝ → M} {φ : ℝ → ℝ} {c d : ℝ}
    (hpw_φ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 (f ∘ φ) c d)
    {a b : ℝ} (hab : a ≤ b) (hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 f (Set.Icc a b))
    (hcont : ContinuousOn φ (Set.Icc c d)) (hmono : StrictMonoOn φ (Set.Icc c d))
    (hφc : φ c = a) (hφd : φ d = b) :
    weakFinslerLength I M Ωt ⟨c, d, hpw_φ.lt.le, f ∘ φ⟩ =
      weakFinslerLength I M Ωt ⟨a, b, hab, f⟩ := by
  refine hpw_φ.induction_on
    (P := fun u v ↦ ∀ ⦃a' b' : ℝ⦄ (ha'b' : a' ≤ b') (huv : u < v),
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 f (Set.Icc a' b') →
      ContinuousOn φ (Set.Icc u v) → StrictMonoOn φ (Set.Icc u v) →
      φ u = a' → φ v = b' →
      weakFinslerLength I M Ωt ⟨u, v, huv.le, f ∘ φ⟩ =
        weakFinslerLength I M Ωt ⟨a', b', ha'b', f⟩)
    (fun u v huv hpiece a' b' ha'b' _ hc1 hcont' hmono' hφu hφv ↦ ?_)
    (fun u v w huv hvw ih₁ ih₂ a' b' ha'b' _ hc1 hcont' hmono' hφu hφw ↦ ?_)
    hab hpw_φ.lt hγ_c1 hcont hmono hφc hφd
  · have ha'b'_lt : a' < b' := by
      rw [← hφu, ← hφv]; exact hmono' ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv
    exact weakFinslerLength_reparam_of_contMDiffOn hΩ
      (γ := ⟨a', b', ha'b', f⟩) ha'b'_lt huv hc1 hpiece hcont' hmono' hφu hφv
  · have hφuv : a' < φ v := by
      rw [← hφu]; exact hmono' ⟨le_rfl, (huv.trans hvw).le⟩ ⟨huv.le, hvw.le⟩ huv
    have hφvw : φ v < b' := by
      rw [← hφw]; exact hmono' ⟨huv.le, hvw.le⟩ ⟨(huv.trans hvw).le, le_rfl⟩ hvw
    have h₁ := ih₁ hφuv.le huv (hc1.mono (Icc_subset_Icc le_rfl hφvw.le))
      (hcont'.mono (Icc_subset_Icc le_rfl hvw.le))
      (hmono'.mono (Icc_subset_Icc le_rfl hvw.le)) hφu rfl
    have h₂ := ih₂ hφvw.le hvw (hc1.mono (Icc_subset_Icc hφuv.le le_rfl))
      (hcont'.mono (Icc_subset_Icc huv.le le_rfl))
      (hmono'.mono (Icc_subset_Icc huv.le le_rfl)) rfl hφw
    let γ_φ : Metric.IntervalPath M := ⟨u, w, (huv.trans hvw).le, f ∘ φ⟩
    let γ_f : Metric.IntervalPath M := ⟨a', b', ha'b', f⟩
    have hlhs := weakFinslerLength_restrict_add Ωt γ_φ huv.le hvw.le
    have hrhs := weakFinslerLength_restrict_add Ωt γ_f hφuv.le hφvw.le
    exact hlhs.trans ((congrArg₂ (· + ·) h₁ h₂).trans hrhs.symm)

/-- Monotone reparametrization invariance of `weakFinslerLength`: on a $C^1$ manifold,
for every weak Finsler structure $\widetilde{\Omega}$, path
$\gamma \in \Gamma_{\mathrm{pw}}^{C^1}(M)$, and continuous strictly increasing bijection
$\varphi : [c, d] \to [a, b]$ keeping $\gamma \circ \varphi \in \Gamma_{\mathrm{pw}}^{C^1}(M)$, one
has $\ell_{\widetilde{\Omega}}(\gamma \circ \varphi) = \ell_{\widetilde{\Omega}}(\gamma)$. -/
theorem weakFinslerLength_reparam_of_monotoneOn [IsManifold I 1 M]
    {Ωt : Set (TangentBundle I M)} (hΩ : IsWeakFinslerStructure I M Ωt)
    {γ : Metric.IntervalPath M} {c d : ℝ} {φ : ℝ → ℝ} (hcd : c ≤ d)
    (hγ : γ ∈ piecewiseC1Paths I M) (hφγ : γ.reparam hcd φ ∈ piecewiseC1Paths I M)
    (hcont : ContinuousOn φ (Set.Icc c d)) (hmono : StrictMonoOn φ (Set.Icc c d))
    (hφc : φ c = γ.a) (hφd : φ d = γ.b) :
    weakFinslerLength I M Ωt (γ.reparam hcd φ) = weakFinslerLength I M Ωt γ := by
  rcases hcd.eq_or_lt with rfl | hcd_lt
  · have hab : γ.a = γ.b := hφc.symm.trans hφd
    rw [weakFinslerLength_isConstant hΩ (Metric.IntervalPath.isConstant_of_eq rfl),
      weakFinslerLength_isConstant hΩ (Metric.IntervalPath.isConstant_of_eq hab)]
  · have hab_lt : γ.a < γ.b := by
      rw [← hφc, ← hφd]; exact hmono ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd_lt
    have hpw_γ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ.toFun γ.a γ.b :=
      hγ.resolve_left hab_lt.ne
    have hpw_φγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 (γ.toFun ∘ φ) c d :=
      hφγ.resolve_left hcd_lt.ne
    refine hpw_γ.induction_on
      (P := fun a' b' ↦ ∀ (ha'b' : a' ≤ b') ⦃c' d' : ℝ⦄ (hc'd' : c' < d'),
        TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 (γ.toFun ∘ φ) c' d' →
        ContinuousOn φ (Set.Icc c' d') → StrictMonoOn φ (Set.Icc c' d') →
        φ c' = a' → φ d' = b' →
        weakFinslerLength I M Ωt ⟨c', d', hc'd'.le, γ.toFun ∘ φ⟩ =
          weakFinslerLength I M Ωt ⟨a', b', ha'b', γ.toFun⟩)
      (fun a' b' _ hpiece ha'b' c' d' _ hpw' hcont' hmono' hφc' hφd' ↦
        weakFinslerLength_reparam_of_single_left hΩ hpw' ha'b' hpiece hcont' hmono' hφc' hφd')
      (fun a' m' b' ham' hm'b' ih₁ ih₂ ha'b' c' d' hc'd' hpw' hcont' hmono' hφc' hφd' ↦ ?_)
      γ.le hcd_lt hpw_φγ hcont hmono hφc hφd
    have hm'_im : m' ∈ φ '' Set.Ioo c' d' := by
      rw [hcont'.image_Ioo_of_strictMonoOn hc'd'.le hmono', hφc', hφd']
      exact ⟨ham', hm'b'⟩
    obtain ⟨s', hs', hφs'⟩ := hm'_im
    have h₁ := ih₁ ham'.le hs'.1 (hpw'.mono le_rfl hs'.1 hs'.2.le)
      (hcont'.mono (Icc_subset_Icc le_rfl hs'.2.le))
      (hmono'.mono (Icc_subset_Icc le_rfl hs'.2.le)) hφc' hφs'
    have h₂ := ih₂ hm'b'.le hs'.2 (hpw'.mono hs'.1.le hs'.2 le_rfl)
      (hcont'.mono (Icc_subset_Icc hs'.1.le le_rfl))
      (hmono'.mono (Icc_subset_Icc hs'.1.le le_rfl)) hφs' hφd'
    let γ_φ : Metric.IntervalPath M := ⟨c', d', hc'd'.le, γ.toFun ∘ φ⟩
    let γ_f : Metric.IntervalPath M := ⟨a', b', ha'b', γ.toFun⟩
    have hlhs := weakFinslerLength_restrict_add Ωt γ_φ hs'.1.le hs'.2.le
    have hrhs := weakFinslerLength_restrict_add Ωt γ_f ham'.le hm'b'.le
    exact hlhs.trans ((congrArg₂ (· + ·) h₁ h₂).trans hrhs.symm)

/-- On any $C^1$ manifold $M$, the weak Finsler length functional
`weakFinslerLength I M Ωt` of a weak Finsler structure $\widetilde{\Omega} \subseteq TM$ forms a
`Metric.IsWeakLengthStructure` on `piecewiseC1Paths I M`. -/
theorem isWeakLengthStructure_weakFinslerLength [IsManifold I 1 M]
    {Ωt : Set (TangentBundle I M)} (hΩ : IsWeakFinslerStructure I M Ωt) :
    Metric.IsWeakLengthStructure (piecewiseC1Paths I M) (weakFinslerLength I M Ωt) :=
  ⟨fun _ _ hc ↦ weakFinslerLength_isConstant hΩ hc,
    fun _ _ _ _ hcd hγ hφγ hcont hmono hφc hφd ↦
      weakFinslerLength_reparam_of_monotoneOn hΩ hcd hγ hφγ hcont hmono hφc hφd,
    fun _ _ _ _ hjoin ↦ weakFinslerLength_concat Ωt hjoin,
    fun _ _ _ ha hb heq ↦
      weakFinslerLength_congr_Ioo ha hb (heq.mono Ioo_subset_Icc_self)⟩

/-- On any $C^1$ manifold $M$, the weak Finsler distance `weakFinslerDist I M Ωt`
induced by a weak Finsler structure $\widetilde{\Omega} \subseteq TM$ is an extended weak metric
(`Metric.IsWeakEMetric`) on $M$. -/
theorem isWeakEMetric_weakFinslerDist [IsManifold I 1 M]
    {Ωt : Set (TangentBundle I M)} (hΩ : IsWeakFinslerStructure I M Ωt) :
    Metric.IsWeakEMetric (weakFinslerDist I M Ωt) := by
  rw [funext₂ (weakFinslerDist_def Ωt)]
  exact Metric.isWeakEMetric_weakLengthDist isPathGroupoid_piecewiseC1Paths
    (isWeakLengthStructure_weakFinslerLength hΩ)

/-- Specialization of `isWeakEMetric_weakFinslerDist` when $\widetilde{\Omega} \subseteq TM$ is a
Borel-measurable weak Finsler structure, bundling both Borel measurability of the Lagrangian along
piecewise-$C^1$ paths and the extended weak metric property of `weakFinslerDist`. -/
theorem isWeakEMetric_weakFinslerDist_of_measurableSet [IsManifold I 1 M]
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    {Ωt : Set (TangentBundle I M)} (hΩ : IsWeakFinslerStructure I M Ωt)
    (hmeas : MeasurableSet Ωt) :
    Measurable (weakFinslerLagrangian I M Ωt) ∧
      Metric.IsWeakLengthStructure (piecewiseC1Paths I M) (weakFinslerLength I M Ωt) ∧
      Metric.IsWeakEMetric (weakFinslerDist I M Ωt) :=
  ⟨measurable_weakFinslerLagrangian_of_measurableSet hΩ hmeas,
    isWeakLengthStructure_weakFinslerLength hΩ,
    isWeakEMetric_weakFinslerDist hΩ⟩

/-- Specialization of `isWeakEMetric_weakFinslerDist` when $\widetilde{\Omega} \subseteq TM$ is an
open weak Finsler structure, bundling upper semicontinuity, finiteness, weak length structure, and
extended weak metric properties. -/
theorem isWeakEMetric_weakFinslerDist_of_isOpen [IsManifold I 1 M]
    {Ωt : Set (TangentBundle I M)} (hΩ : IsWeakFinslerStructure I M Ωt) (hopen : IsOpen Ωt) :
    UpperSemicontinuous (weakFinslerLagrangian I M Ωt) ∧
      (∀ v : TangentBundle I M, weakFinslerLagrangian I M Ωt v < ⊤) ∧
      Metric.IsWeakLengthStructure (piecewiseC1Paths I M) (weakFinslerLength I M Ωt) ∧
      Metric.IsWeakEMetric (weakFinslerDist I M Ωt) :=
  ⟨upperSemicontinuous_weakFinslerLagrangian_of_isOpen hΩ hopen,
    weakFinslerLagrangian_lt_top_of_isOpen hΩ hopen,
    isWeakLengthStructure_weakFinslerLength hΩ,
    isWeakEMetric_weakFinslerDist hΩ⟩

end PiecewiseC1Length

end WeakFinslerStructures

section RealWitness

/-- Concrete asymmetric open weak Finsler structure on $M = \mathbb{R}$ (`𝓘(ℝ, ℝ)`):
$\widetilde{\Omega} = \{(x, \xi) \in T\mathbb{R} \mid -1 < \xi < 2\}$, witnessing joint
inhabitation and non-vacuity of `IsWeakFinslerStructure`, `IsOpen`, `MeasurableSet`,
`isWeakLengthStructure_weakFinslerLength`, and `isWeakEMetric_weakFinslerDist`. -/
def realAsymmetricWeakFinsler : Set (TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
  {v : TangentBundle 𝓘(ℝ, ℝ) ℝ | NormedSpace.fromTangentSpace v.proj v.2 ∈ Set.Ioo (-1 : ℝ) 2}

lemma realAsymmetricWeakFinsler_def : realAsymmetricWeakFinsler =
    {v : TangentBundle 𝓘(ℝ, ℝ) ℝ |
      NormedSpace.fromTangentSpace v.proj v.2 ∈ Set.Ioo (-1 : ℝ) 2} := rfl

@[simp, grind =]
lemma mem_realAsymmetricWeakFinsler {v : TangentBundle 𝓘(ℝ, ℝ) ℝ} :
    v ∈ realAsymmetricWeakFinsler ↔
      NormedSpace.fromTangentSpace v.proj v.2 ∈ Set.Ioo (-1 : ℝ) 2 := Iff.rfl

/-- Non-vacuity witness on $\mathbb{R}$: `realAsymmetricWeakFinsler` is an open weak Finsler
structure whose induced `weakFinslerLength` and `weakFinslerDist` satisfy all hypotheses of
`isWeakLengthStructure_weakFinslerLength` and `isWeakEMetric_weakFinslerDist_of_isOpen`. -/
theorem isOpen_and_isWeakEMetric_realAsymmetricWeakFinsler :
    IsWeakFinslerStructure 𝓘(ℝ, ℝ) ℝ realAsymmetricWeakFinsler ∧
      IsOpen realAsymmetricWeakFinsler ∧
      Metric.IsWeakLengthStructure (piecewiseC1Paths 𝓘(ℝ, ℝ) ℝ)
        (weakFinslerLength 𝓘(ℝ, ℝ) ℝ realAsymmetricWeakFinsler) ∧
      Metric.IsWeakEMetric (weakFinslerDist 𝓘(ℝ, ℝ) ℝ realAsymmetricWeakFinsler) := by
  have hΩ : IsWeakFinslerStructure 𝓘(ℝ, ℝ) ℝ realAsymmetricWeakFinsler := fun x ↦ by
    have hfib : weakFinslerFiber 𝓘(ℝ, ℝ) realAsymmetricWeakFinsler x =
        ((NormedSpace.fromTangentSpace x).toLinearMap ⁻¹' Set.Ioo (-1 : ℝ) 2) := by ext; simp
    exact hfib ▸ ⟨(convex_Ioo (-1 : ℝ) 2).linear_preimage _,
      by simp [show (-1 : ℝ) < 0 by norm_num]⟩
  have hopen : IsOpen realAsymmetricWeakFinsler := by
    refine isOpen_Ioo.preimage (continuous_iff_continuousAt.mpr fun v₀ ↦ ?_)
    have hid := ((FiberBundle.continuousAt_totalSpace ℝ id).mp (continuousAt_id (x := v₀))).2
    have heq : (fun v : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ NormedSpace.fromTangentSpace v.proj v.2) =
        fun v ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) v₀.proj v).2 := by
      ext v; rw [trivializationAt_model_space_apply]; rfl
    rwa [heq]
  exact ⟨hΩ, hopen, isWeakLengthStructure_weakFinslerLength hΩ, isWeakEMetric_weakFinslerDist hΩ⟩

end RealWitness

end Manifold

end
