module

public import PaperLib.Dynamics.LinearDynamics.Chaos.Devaney
public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Lower
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.OpenPos

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Frequent Hypercyclicity, Linear Devaney Chaos, and Criteria

This module develops continuous-linear-operator Devaney chaos bridges and criteria (reusing the
canonical `Dynamics.IsDevaneyChaotic`), frequent hypercyclicity
(`Dynamics.IsFrequentlyHypercyclicVector`, `Dynamics.IsFrequentlyHypercyclic`), conjugacy
invariance, the subset-map Hypercyclicity Criterion, the TVS Godefroy--Shapiro Criterion, the
Frequent Hypercyclicity Criterion via a pairwise-disjoint positive-lower-density separation lemma,
the ergodic implication for full-support Borel probability measures, and concrete Banach-space and
real witnesses.

## Main declarations

- `Dynamics.isDevaneyChaotic_clm_iff_isHypercyclic`,
  `Dynamics.IsDevaneyChaotic.of_continuousLinearEquiv`,
  `Dynamics.span_rootOfUnity_eigenvectors_subset_periodicPts`,
  `Dynamics.isDevaneyChaotic_of_isHypercyclic_of_dense_span_rootOfUnity_eigenvectors`.
- `Dynamics.IsFrequentlyHypercyclicVector`, `Dynamics.isFrequentlyHypercyclicVector_def`,
  `Dynamics.isFrequentlyHypercyclicVector_iff`, `Dynamics.IsFrequentlyHypercyclic`,
  `Dynamics.isFrequentlyHypercyclic_def`, `Dynamics.isFrequentlyHypercyclic_iff`,
  `Dynamics.isFrequentlyHypercyclicVector_iff_liminf_prefixCard_succ`,
  `Dynamics.IsFrequentlyHypercyclicVector.isHypercyclicVector`,
  `Dynamics.IsFrequentlyHypercyclic.isHypercyclic`,
  `Dynamics.IsHypercyclicVector.of_continuousLinearEquiv`,
  `Dynamics.IsHypercyclic.of_continuousLinearEquiv`,
  `Dynamics.IsFrequentlyHypercyclicVector.of_continuousLinearEquiv`,
  `Dynamics.IsFrequentlyHypercyclic.of_continuousLinearEquiv`.
- `Dynamics.isHypercyclic_of_dense_tendsto_zero_on`,
  `Dynamics.isTopologicallyMixing_of_dense_span_eigenspaces`,
  `Dynamics.isHypercyclic_of_dense_span_eigenspaces`,
  `Dynamics.span_iUnion_ker_eq_span_eigenvectors`,
  `Dynamics.isTopologicallyMixing_of_dense_span_ker`, `Dynamics.isHypercyclic_of_dense_span_ker`.
- `Dynamics.exists_pairwise_disjoint_lowerNaturalDensity_pos_sep`,
  `Dynamics.isFrequentlyHypercyclic_of_criterion`,
  `Dynamics.ae_isFrequentlyHypercyclicVector_of_ergodic`,
  `Dynamics.isFrequentlyHypercyclic_of_ergodic`.
- `Dynamics.exists_isFrequentlyHypercyclic_and_isDevaneyChaotic_lp`,
  `Dynamics.not_isFrequentlyHypercyclic_two_smul_id`,
  `Dynamics.not_isDevaneyChaotic_two_smul_id`.
-/

@[expose] public section

namespace Dynamics

section DevaneyAndFrequentHypercyclicity

/-- On a second-countable Baire $T_1$ topological vector space $X$ over a nontrivially normed
field $\mathbb{K}$, a continuous linear operator $T : X \to_L[\mathbb{K}] X$ is Devaney chaotic
if and only if it is hypercyclic and has a dense set of periodic points in $X$. -/
theorem isDevaneyChaotic_clm_iff_isHypercyclic {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [SecondCountableTopology X] [BaireSpace X] (T : X →L[𝕜] X) :
    IsDevaneyChaotic (⇑T) ↔ IsHypercyclic T ∧ Dense (Function.periodicPts (⇑T)) := by
  rw [isDevaneyChaotic_iff, isHypercyclic_iff_isTopologicallyTransitive]

section PeriodicSpan

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

private lemma clm_pow_apply_of_eigen {T : X →L[𝕜] X} {μ : 𝕜} {x : X}
    (hx : T x = μ • x) (n : ℕ) : (T ^ n) x = μ ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ]

private def periodicPtsSubmodule (T : X →L[𝕜] X) : Submodule 𝕜 X where
  carrier := Function.periodicPts (⇑T)
  zero_mem' := Function.mem_periodicPts.mpr
    ⟨1, Nat.one_pos, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩
  add_mem' := fun {y z} hy hz ↦ by
    obtain ⟨k₁, hk₁, hy₁⟩ := Function.mem_periodicPts.mp hy
    obtain ⟨k₂, hk₂, hz₂⟩ := Function.mem_periodicPts.mp hz
    refine Function.mem_periodicPts.mpr ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate, map_add,
      clm_pow_apply_eq_iterate, clm_pow_apply_eq_iterate]
    exact congrArg₂ (· + ·) (hy₁.mul_const k₂) (hz₂.const_mul k₁)
  smul_mem' := fun c {y} hy ↦ by
    obtain ⟨k, hk, hyk⟩ := Function.mem_periodicPts.mp hy
    refine Function.mem_periodicPts.mpr ⟨k, hk, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate, map_smul,
      clm_pow_apply_eq_iterate]
    exact congrArg (c • ·) hyk

/-- Every vector in the linear span of eigenvectors of $T$ whose eigenvalues are roots of unity
(i.e. $\mu^k = 1$ for some $k > 0$) is a periodic point of $T$. -/
theorem span_rootOfUnity_eigenvectors_subset_periodicPts (T : X →L[𝕜] X) :
    (Submodule.span 𝕜
      {x : X | ∃ (μ : 𝕜) (k : ℕ), 0 < k ∧ μ ^ k = 1 ∧ T x = μ • x} : Set X) ⊆
      Function.periodicPts (⇑T) := by
  refine SetLike.coe_subset_coe.mpr ((Submodule.span_le (p := periodicPtsSubmodule T)).mpr ?_)
  rintro y ⟨μ, k, hk, hμk, hTy⟩
  refine Function.mem_periodicPts.mpr ⟨k, hk, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate,
    clm_pow_apply_of_eigen hTy, hμk, one_smul]

end PeriodicSpan

/-- On a $T_1$ topological vector space $X$ over a nontrivially normed field $\mathbb{K}$, a
hypercyclic continuous linear operator whose root-of-unity eigenvectors span a dense submodule
is Devaney chaotic. -/
theorem isDevaneyChaotic_of_isHypercyclic_of_dense_span_rootOfUnity_eigenvectors
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} (hT : IsHypercyclic T)
    (hdense : Dense (Submodule.span 𝕜
      {x : X | ∃ (μ : 𝕜) (k : ℕ), 0 < k ∧ μ ^ k = 1 ∧ T x = μ • x} : Set X)) :
    IsDevaneyChaotic (⇑T) :=
  isDevaneyChaotic_iff.mpr
    ⟨hT.isTopologicallyTransitive,
      hdense.mono (span_rootOfUnity_eigenvectors_subset_periodicPts T)⟩

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- A vector $x \in X$ in a topological module $X$ is frequently hypercyclic for
$T : X \to_L[\mathbb{K}] X$ if for every nonempty open $U \subseteq X$, the return-time set
$\{n \in \mathbb{N} \mid T^n x \in U\}$ has strictly positive lower natural density. -/
def IsFrequentlyHypercyclicVector (T : X →L[𝕜] X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → 0 < lowerNaturalDensity {n : ℕ | (T ^ n) x ∈ U}

/-- Definitional equality for `Dynamics.IsFrequentlyHypercyclicVector`. -/
lemma isFrequentlyHypercyclicVector_def (T : X →L[𝕜] X) (x : X) :
    IsFrequentlyHypercyclicVector T x =
      (∀ U : Set X, IsOpen U → U.Nonempty → 0 < lowerNaturalDensity {n : ℕ | (T ^ n) x ∈ U}) := rfl

/-- Equivalence characterizing `Dynamics.IsFrequentlyHypercyclicVector`. -/
@[simp, grind =]
lemma isFrequentlyHypercyclicVector_iff {T : X →L[𝕜] X} {x : X} :
    IsFrequentlyHypercyclicVector T x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → 0 < lowerNaturalDensity {n : ℕ | (T ^ n) x ∈ U} :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ is
frequently hypercyclic if it admits at least one frequently hypercyclic vector in $X$. -/
def IsFrequentlyHypercyclic (T : X →L[𝕜] X) : Prop := ∃ x : X, IsFrequentlyHypercyclicVector T x

/-- Definitional equality for `Dynamics.IsFrequentlyHypercyclic`. -/
lemma isFrequentlyHypercyclic_def (T : X →L[𝕜] X) :
    IsFrequentlyHypercyclic T = (∃ x : X, IsFrequentlyHypercyclicVector T x) := rfl

/-- Equivalence characterizing `Dynamics.IsFrequentlyHypercyclic`. -/
@[simp, grind =]
lemma isFrequentlyHypercyclic_iff {T : X →L[𝕜] X} :
    IsFrequentlyHypercyclic T ↔ ∃ x : X, IsFrequentlyHypercyclicVector T x := Iff.rfl

/-- Frequent hypercyclicity of a vector $x$ expressed directly via the lower limit of the
zero-based prefix ratios $|\{0 \le n \le N \mid T^n x \in U\}| / (N + 1)$. -/
theorem isFrequentlyHypercyclicVector_iff_liminf_prefixCard_succ (T : X →L[𝕜] X) (x : X) :
    IsFrequentlyHypercyclicVector T x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        0 < Filter.liminf
          (fun N : ℕ ↦ (prefixCard {n : ℕ | (T ^ n) x ∈ U} (N + 1) : ℝ) / ((N : ℝ) + 1))
          Filter.atTop := by
  have hshift (A : Set ℕ) : lowerNaturalDensity A =
      Filter.liminf (fun N : ℕ ↦ (prefixCard A (N + 1) : ℝ) / ((N : ℝ) + 1)) Filter.atTop := by
    rw [lowerNaturalDensity_eq_liminf_prefixCard,
      ← Filter.liminf_nat_add (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) 1]
    simp only [Nat.cast_add, Nat.cast_one]
  simp_rw [isFrequentlyHypercyclicVector_iff, hshift]

/-- Every frequently hypercyclic vector is a hypercyclic vector. -/
theorem IsFrequentlyHypercyclicVector.isHypercyclicVector {T : X →L[𝕜] X} {x : X}
    (hx : IsFrequentlyHypercyclicVector T x) : IsHypercyclicVector T x := by
  rw [isHypercyclicVector_iff, dense_iff_inter_open]; intro U hU hUne
  obtain ⟨n, hn⟩ := (infinite_of_lowerNaturalDensity_pos (hx U hU hUne)).nonempty
  exact ⟨(T ^ n) x, hn, n, rfl⟩

/-- Every frequently hypercyclic continuous linear operator is hypercyclic. -/
theorem IsFrequentlyHypercyclic.isHypercyclic {T : X →L[𝕜] X} (hT : IsFrequentlyHypercyclic T) :
    IsHypercyclic T :=
  let ⟨x, hx⟩ := isFrequentlyHypercyclic_iff.mp hT
  isHypercyclic_iff.mpr ⟨x, hx.isHypercyclicVector⟩

end DevaneyAndFrequentHypercyclicity

section ConjugacyInvariance

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]

private lemma cle_pow_conj {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} (e : X ≃L[𝕜] Y)
    (hconj : ∀ x : X, e (T x) = S (e x)) (n : ℕ) (x : X) : e ((T ^ n) x) = (S ^ n) (e x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, hconj, ih, pow_succ', mul_apply_eq_comp]

/-- Hypercyclic vectors are preserved under topological linear conjugacy. -/
theorem IsHypercyclicVector.of_continuousLinearEquiv {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} {x : X}
    (hx : IsHypercyclicVector T x) (e : X ≃L[𝕜] Y) (hconj : ∀ z : X, e (T z) = S (e z)) :
    IsHypercyclicVector S (e x) := by
  rw [isHypercyclicVector_iff] at hx ⊢
  have hrange : (Set.range fun n : ℕ ↦ (S ^ n) (e x)) = ⇑e '' Set.range fun n : ℕ ↦ (T ^ n) x := by
    ext y; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨(T ^ n) x, ⟨n, rfl⟩, (cle_pow_conj e hconj n x).trans hn⟩,
      fun ⟨_, ⟨n, rfl⟩, hy⟩ ↦ ⟨n, (cle_pow_conj e hconj n x).symm.trans hy⟩⟩
  rw [hrange]; exact e.surjective.denseRange.dense_image e.continuous hx

/-- Hypercyclicity is preserved under topological linear conjugacy. -/
theorem IsHypercyclic.of_continuousLinearEquiv {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hT : IsHypercyclic T) (e : X ≃L[𝕜] Y) (hconj : ∀ x : X, e (T x) = S (e x)) :
    IsHypercyclic S :=
  let ⟨x, hx⟩ := isHypercyclic_iff.mp hT
  isHypercyclic_iff.mpr ⟨e x, hx.of_continuousLinearEquiv e hconj⟩

/-- Linear Devaney chaos is preserved under topological linear conjugacy. -/
theorem IsDevaneyChaotic.of_continuousLinearEquiv {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hT : IsDevaneyChaotic (⇑T)) (e : X ≃L[𝕜] Y) (hconj : ∀ x : X, e (T x) = S (e x)) :
    IsDevaneyChaotic (⇑S) := by
  refine isDevaneyChaotic_iff.mpr ⟨?_, ?_⟩
  · rw [isTopologicallyTransitive_iff]
    intro U V hU ⟨y₁, hy₁⟩ hV ⟨y₂, hy₂⟩
    obtain ⟨n, _, ⟨x, hxU, rfl⟩, hxV⟩ :=
      (isTopologicallyTransitive_iff.mp hT.isTopologicallyTransitive)
        (⇑e ⁻¹' U) (⇑e ⁻¹' V) (hU.preimage e.continuous) ⟨e.symm y₁, by simpa using hy₁⟩
        (hV.preimage e.continuous) ⟨e.symm y₂, by simpa using hy₂⟩
    refine ⟨n, e ((⇑T)^[n] x), ⟨e x, hxU, ?_⟩, hxV⟩
    rw [← clm_pow_apply_eq_iterate, ← clm_pow_apply_eq_iterate, cle_pow_conj e hconj n x]
  · exact (e.surjective.denseRange.dense_image e.continuous hT.dense_periodicPts).mono
      (Set.mapsTo_iff_image_subset.mp (Function.Semiconj.mapsTo_periodicPts hconj))

/-- Frequently hypercyclic vectors are preserved under topological linear conjugacy. -/
theorem IsFrequentlyHypercyclicVector.of_continuousLinearEquiv {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    {x : X} (hx : IsFrequentlyHypercyclicVector T x) (e : X ≃L[𝕜] Y)
    (hconj : ∀ z : X, e (T z) = S (e z)) : IsFrequentlyHypercyclicVector S (e x) := by
  rw [isFrequentlyHypercyclicVector_iff] at hx ⊢; intro V hV ⟨y, hy⟩
  have hpre : {n : ℕ | (S ^ n) (e x) ∈ V} = {n : ℕ | (T ^ n) x ∈ ⇑e ⁻¹' V} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_preimage, cle_pow_conj e hconj n x]
  rw [hpre]; exact hx (⇑e ⁻¹' V) (hV.preimage e.continuous) ⟨e.symm y, by simpa using hy⟩

/-- Frequent hypercyclicity is preserved under topological linear conjugacy. -/
theorem IsFrequentlyHypercyclic.of_continuousLinearEquiv {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hT : IsFrequentlyHypercyclic T) (e : X ≃L[𝕜] Y) (hconj : ∀ x : X, e (T x) = S (e x)) :
    IsFrequentlyHypercyclic S :=
  let ⟨x, hx⟩ := isFrequentlyHypercyclic_iff.mp hT
  isFrequentlyHypercyclic_iff.mpr ⟨e x, hx.of_continuousLinearEquiv e hconj⟩

end ConjugacyInvariance

section SubsetAndGodefroyShapiroCriteria

/-- Hypercyclicity Criterion with right-inverse maps defined only on a dense subset $Y_0$:
if $T^{n_k} x \to 0$ on a dense set $X_0$, while $S_k(y) \to 0$ and $T^{n_k}(S_k(y)) \to y$
for every $y \in Y_0$ on a dense set $Y_0$, then $T$ is hypercyclic on any second-countable
Baire topological module with continuous addition. -/
theorem isHypercyclic_of_dense_tendsto_zero_on {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [SecondCountableTopology X] [BaireSpace X] [ContinuousAdd X]
    {T : X →L[𝕜] X} {X₀ Y₀ : Set X} (hX₀ : Dense X₀) (hY₀ : Dense Y₀)
    {n : ℕ → ℕ} {S : ℕ → Y₀ → X}
    (hT0 : ∀ x ∈ X₀, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x) Filter.atTop (nhds 0))
    (hS0 : ∀ y : Y₀, Filter.Tendsto (fun k : ℕ ↦ S k y) Filter.atTop (nhds 0))
    (hTS : ∀ y : Y₀, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) (S k y)) Filter.atTop (nhds (y : X))) :
    IsHypercyclic T := by
  classical
  let S' : ℕ → X → X := fun k y ↦ if hy : y ∈ Y₀ then S k ⟨y, hy⟩ else 0
  exact isHypercyclic_of_dense_tendsto_zero (n := n) (S := S') hX₀ hY₀ hT0
    (fun y hy ↦ by simpa [S', hy] using hS0 ⟨y, hy⟩)
    (fun y hy ↦ by simpa [S', hy] using hTS ⟨y, hy⟩)

/-- The span of the union of eigenspaces $\ker(T - \mu I)$ over scalars satisfying a predicate $P$
equals the span of the corresponding eigenvector set. -/
theorem span_iUnion_ker_eq_span_eigenvectors {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) (P : 𝕜 → Prop) :
    Submodule.span 𝕜 (⋃ (μ : 𝕜) (_ : P μ),
        (LinearMap.ker (T.toLinearMap - μ • LinearMap.id) : Set X)) =
      Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, P μ ∧ T x = μ • x} := by
  congr 1; ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
    ContinuousLinearMap.coe_coe, LinearMap.smul_apply, LinearMap.id_coe, id_eq, sub_eq_zero,
    Set.mem_ofPred_eq, exists_prop]

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [ContinuousAdd X] [ContinuousSMul 𝕜 X]

/-- **Godefroy--Shapiro Topological Mixing Criterion**: on a topological vector space $X$ over a
normed field $\mathbb{K}$, if both the eigenvectors of $T$ with eigenvalues of norm $< 1$ and the
eigenvectors of $T$ with eigenvalues of norm $> 1$ span dense subspaces of $X$, then $T$ is
topologically mixing. -/
theorem isTopologicallyMixing_of_dense_span_eigenspaces {T : X →L[𝕜] X}
    (hlt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, ‖μ‖ < 1 ∧ T x = μ • x} : Set X))
    (hgt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T x = μ • x} : Set X)) :
    IsTopologicallyMixing (⇑T) := by
  classical
  have hT0 : ∀ x ∈ (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, ‖μ‖ < 1 ∧ T x = μ • x} : Set X),
      Filter.Tendsto (fun k : ℕ ↦ (T ^ k) x) Filter.atTop (nhds 0) := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨μ, hμ, hTy⟩ := hy
      simpa only [zero_smul] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ).smul
        (tendsto_const_nhds (x := y))).congr fun k ↦ (clm_pow_apply_of_eigen hTy k).symm
    | zero => exact tendsto_const_nhds.congr fun k ↦ (map_zero (T ^ k)).symm
    | add y z _ _ hy hz =>
      simpa only [add_zero] using (hy.add hz).congr fun k ↦ (map_add (T ^ k) y z).symm
    | smul c y _ hy =>
      simpa only [smul_zero] using
        ((tendsto_const_nhds (x := c)).smul hy).congr fun k ↦ (map_smul (T ^ k) c y).symm
  have hex : ∀ y ∈ (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T x = μ • x} : Set X),
      ∃ u : ℕ → X, Filter.Tendsto u Filter.atTop (nhds 0) ∧ ∀ k : ℕ, (T ^ k) (u k) = y :=
    fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨μ, hμ, hTz⟩ := hz
        have hinv : ‖μ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hμ
        exact ⟨fun k ↦ (μ⁻¹) ^ k • z,
          by simpa only [zero_smul] using
            (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hinv).smul (tendsto_const_nhds (x := z)),
          fun k ↦ by rw [map_smul, clm_pow_apply_of_eigen hTz, smul_smul, ← mul_pow,
            inv_mul_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans hμ)), one_pow, one_smul]⟩
      | zero => exact ⟨fun _ ↦ 0, tendsto_const_nhds, fun k ↦ map_zero (T ^ k)⟩
      | add y₁ y₂ _ _ hy₁ hy₂ =>
        obtain ⟨u₁, hu₁0, hu₁T⟩ := hy₁; obtain ⟨u₂, hu₂0, hu₂T⟩ := hy₂
        exact ⟨fun k ↦ u₁ k + u₂ k, by simpa only [add_zero] using hu₁0.add hu₂0,
          fun k ↦ by rw [map_add, hu₁T k, hu₂T k]⟩
      | smul c z _ hz =>
        obtain ⟨u, hu0, huT⟩ := hz
        exact ⟨fun k ↦ c • u k,
          by simpa only [smul_zero] using (tendsto_const_nhds (x := c)).smul hu0,
          fun k ↦ by rw [map_smul, huT k]⟩
  let D₂ : Set X := (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T x = μ • x} : Set X)
  let S : ℕ → X → X := fun k y ↦ if hy : y ∈ D₂ then Classical.choose (hex y hy) k else 0
  exact isTopologicallyMixing_clm_of_dense_tendsto_zero (S := S) hlt hgt hT0
    (fun y hy ↦ (Classical.choose_spec (hex y hy)).1.congr fun k ↦ by
      dsimp only [S]; rw [dite_eq_left hy])
    (fun y hy ↦ tendsto_const_nhds.congr fun k ↦ by
      dsimp only [S]; rw [dite_eq_left hy, (Classical.choose_spec (hex y hy)).2 k])

/-- **Godefroy--Shapiro Hypercyclicity Criterion**: on a second-countable Baire topological vector
space $X$ over a normed field $\mathbb{K}$, if both the eigenvectors of $T$ with eigenvalues of
norm $< 1$ and the eigenvectors of $T$ with eigenvalues of norm $> 1$ span dense subspaces of $X$,
then $T$ is hypercyclic. -/
theorem isHypercyclic_of_dense_span_eigenspaces [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[𝕜] X}
    (hlt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, ‖μ‖ < 1 ∧ T x = μ • x} : Set X))
    (hgt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T x = μ • x} : Set X)) :
    IsHypercyclic T :=
  (isTopologicallyMixing_of_dense_span_eigenspaces hlt hgt).isTopologicallyTransitive.isHypercyclic

/-- Kernel-form Godefroy--Shapiro Topological Mixing Criterion. -/
theorem isTopologicallyMixing_of_dense_span_ker {T : X →L[𝕜] X}
    (hlt : Dense (Submodule.span 𝕜 (⋃ (μ : 𝕜) (_ : ‖μ‖ < 1),
      (LinearMap.ker (T.toLinearMap - μ • LinearMap.id) : Set X)) : Set X))
    (hgt : Dense (Submodule.span 𝕜 (⋃ (μ : 𝕜) (_ : 1 < ‖μ‖),
      (LinearMap.ker (T.toLinearMap - μ • LinearMap.id) : Set X)) : Set X)) :
    IsTopologicallyMixing (⇑T) := by
  rw [span_iUnion_ker_eq_span_eigenvectors] at hlt hgt
  exact isTopologicallyMixing_of_dense_span_eigenspaces hlt hgt

/-- Kernel-form Godefroy--Shapiro Hypercyclicity Criterion. -/
theorem isHypercyclic_of_dense_span_ker [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[𝕜] X}
    (hlt : Dense (Submodule.span 𝕜 (⋃ (μ : 𝕜) (_ : ‖μ‖ < 1),
      (LinearMap.ker (T.toLinearMap - μ • LinearMap.id) : Set X)) : Set X))
    (hgt : Dense (Submodule.span 𝕜 (⋃ (μ : 𝕜) (_ : 1 < ‖μ‖),
      (LinearMap.ker (T.toLinearMap - μ • LinearMap.id) : Set X)) : Set X)) :
    IsHypercyclic T :=
  (isTopologicallyMixing_of_dense_span_ker hlt hgt).isTopologicallyTransitive.isHypercyclic

end SubsetAndGodefroyShapiroCriteria

section FrequentHypercyclicityCriterion

private lemma geom_half_sum_le (s : Finset ℕ) (a : ℕ) (hs : ∀ q ∈ s, a < q) :
    ∑ q ∈ s, (1 / (2 : ℝ)) ^ q ≤ 1 / (2 : ℝ) ^ a := by
  have hsum : Summable fun j : ℕ ↦ (1 / (2 : ℝ)) ^ (a + 1 + j) :=
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _).congr
      fun j ↦ (pow_add _ _ _).symm
  calc ∑ q ∈ s, (1 / (2 : ℝ)) ^ q
      = ∑ j ∈ s.image (· - (a + 1)), (1 / (2 : ℝ)) ^ (a + 1 + j) := by
        rw [Finset.sum_image fun x hx y hy h ↦ by have := hs x hx; have := hs y hy; omega]
        exact Finset.sum_congr rfl fun q hq ↦ by have := hs q hq; congr 1; omega
    _ ≤ ∑' j : ℕ, (1 / (2 : ℝ)) ^ (a + 1 + j) := hsum.sum_le_tsum _ fun _ _ ↦ by positivity
    _ = 1 / (2 : ℝ) ^ a := by
        simp_rw [pow_add]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
          (by norm_num), pow_succ, one_div_pow]; ring

private def sepRadius (N : ℕ → ℕ) (q : ℕ) : ℕ := 2 * (∑ j ∈ Finset.range (q + 1), N j) + 1

private def sepStep (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2 * sepRadius N 0 + 1
  | q + 1 => 36 * sepStep N q * 2 ^ (q + 1) * sepRadius N (q + 1)

private lemma sepRadius_pos (N : ℕ → ℕ) (q : ℕ) : 1 ≤ sepRadius N q := by unfold sepRadius; omega

private lemma add_lt_sepRadius (N : ℕ → ℕ) {p q : ℕ} (hpq : p ≤ q) :
    N p + N q < sepRadius N q := by
  unfold sepRadius
  have := Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (by omega : p < q + 1))
  have := Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (by omega : q < q + 1)); omega

private lemma sepStep_props (N : ℕ → ℕ) :
    (∀ q, 2 * sepRadius N q ≤ sepStep N q) ∧ StrictMono (sepStep N) := by
  have h2R : ∀ q, 2 * sepRadius N q ≤ sepStep N q := fun q ↦ by
    induction q with
    | zero => unfold sepStep; omega
    | succ q ih =>
      unfold sepStep
      have hpos : 1 ≤ sepStep N q := by have := sepRadius_pos N q; omega
      exact Nat.mul_le_mul_right _ <| (by norm_num : 2 ≤ 36 * 1 * 1).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left 36 hpos) Nat.one_le_two_pow)
  refine ⟨h2R, strictMono_nat_of_lt_succ fun q ↦ ?_⟩
  change sepStep N q < 36 * sepStep N q * 2 ^ (q + 1) * sepRadius N (q + 1)
  have hs : 1 ≤ sepStep N q := by have := h2R q; have := sepRadius_pos N q; omega
  have hm : 1 ≤ 2 ^ (q + 1) * sepRadius N (q + 1) :=
    Nat.mul_pos Nat.one_le_two_pow (sepRadius_pos N (q + 1))
  calc sepStep N q < 36 * sepStep N q := by omega
    _ = 36 * sepStep N q * 1 := (Nat.mul_one _).symm
    _ ≤ 36 * sepStep N q * (2 ^ (q + 1) * sepRadius N (q + 1)) := Nat.mul_le_mul_left _ hm
    _ = 36 * sepStep N q * 2 ^ (q + 1) * sepRadius N (q + 1) := by ring

private lemma prefixCardIcc_sepBad_le (N : ℕ → ℕ) {p q L : ℕ} (hpq : p < q) (hL_pos : 0 < L) :
    (prefixCardIcc {n : ℕ | ∃ m ∈ {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ n = k * sepStep N q},
        Int.natAbs ((n : ℤ) - (m : ℤ)) < sepRadius N q} L : ℝ) ≤
      (L : ℝ) / (4 * (sepStep N p : ℝ) * (2 : ℝ) ^ q) := by
  classical
  let Wq : Set ℕ := {n : ℕ | ∃ m ∈ {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ n = k * sepStep N q},
    Int.natAbs ((n : ℤ) - (m : ℤ)) < sepRadius N q}
  have h2R := (sepStep_props N).1 q; have hRq_pos := sepRadius_pos N q
  have hMq_pos : 1 ≤ sepStep N q := by omega
  have hMp_pos : 1 ≤ sepStep N p := by
    have := (sepStep_props N).1 p; have := sepRadius_pos N p; omega
  rw [prefixCardIcc_eq_card_filter]
  by_cases hMq_lt : sepStep N q < 2 * L
  · have hcard_nat : ((Finset.Icc 1 L).filter (· ∈ Wq)).card ≤
        (L / sepStep N q + 1) * (3 * sepRadius N q) := by
      have hsub : (Finset.Icc 1 L).filter (· ∈ Wq) ⊆ (Finset.Icc 1 (L / sepStep N q + 1)).biUnion
          fun k ↦ Finset.Icc (k * sepStep N q - sepRadius N q)
            (k * sepStep N q + sepRadius N q) := by
        intro n hn; obtain ⟨hnIcc, _, ⟨k, hk1, rfl⟩, hdist⟩ := Finset.mem_filter.mp hn
        have hnL := (Finset.mem_Icc.mp hnIcc).2
        refine Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_Icc.mpr ⟨hk1, ?_⟩, Finset.mem_Icc.mpr (by omega)⟩
        have hkm_lt : k * sepStep N q < L + sepStep N q := by omega
        by_contra hk_gt
        have := Nat.mul_le_mul_right (sepStep N q) (show L / sepStep N q + 2 ≤ k by omega)
        have := Nat.lt_div_mul_add (a := L) hMq_pos; nlinarith
      calc ((Finset.Icc 1 L).filter (· ∈ Wq)).card
          ≤ ∑ k ∈ Finset.Icc 1 (L / sepStep N q + 1), (3 * sepRadius N q) :=
            ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
              Finset.sum_le_sum fun k hk ↦ by
                rw [Nat.card_Icc]
                have := h2R.trans (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hk).1); omega
        _ = (L / sepStep N q + 1) * (3 * sepRadius N q) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
    have hMq_r : (0 : ℝ) < (sepStep N q : ℝ) := Nat.cast_pos.mpr hMq_pos
    have hMp_r : (0 : ℝ) < (sepStep N p : ℝ) := Nat.cast_pos.mpr hMp_pos
    have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hdiv_r : ((L / sepStep N q : ℕ) : ℝ) ≤ (L : ℝ) / (sepStep N q : ℝ) := by
      rw [le_div_iff₀ hMq_r]; exact_mod_cast Nat.div_mul_le_self L (sepStep N q)
    have hone_le : (1 : ℝ) ≤ 2 * (L : ℝ) / (sepStep N q : ℝ) := by
      rw [le_div_iff₀ hMq_r, one_mul]; exact_mod_cast hMq_lt.le
    have hstep_r : (36 : ℝ) * (sepStep N p : ℝ) * (2 : ℝ) ^ q * (sepRadius N q : ℝ) ≤
        (sepStep N q : ℝ) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      have := (sepStep_props N).2.monotone (by omega : p ≤ r)
      exact_mod_cast (show 36 * sepStep N p * 2 ^ (r + 1) * sepRadius N (r + 1) ≤
          sepStep N (r + 1) by
        change _ ≤ 36 * sepStep N r * 2 ^ (r + 1) * sepRadius N (r + 1); gcongr)
    calc (((Finset.Icc 1 L).filter (· ∈ Wq)).card : ℝ)
        ≤ ((L / sepStep N q + 1 : ℕ) : ℝ) * (3 * (sepRadius N q : ℝ)) := by exact_mod_cast hcard_nat
      _ ≤ (3 * (L : ℝ) / (sepStep N q : ℝ)) * (3 * (sepRadius N q : ℝ)) :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith [show (L : ℝ) / (sepStep N q : ℝ) +
            2 * (L : ℝ) / (sepStep N q : ℝ) = 3 * (L : ℝ) / (sepStep N q : ℝ) by ring])
            (by positivity)
      _ = (9 * (sepRadius N q : ℝ) * (L : ℝ)) / (sepStep N q : ℝ) := by ring
      _ ≤ (L : ℝ) / (4 * (sepStep N p : ℝ) * (2 : ℝ) ^ q) := by
          rw [div_le_div_iff₀ hMq_r (by positivity)]; nlinarith
  · have hemp : (Finset.Icc 1 L).filter (· ∈ Wq) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro n hn ⟨_, ⟨k, hk1, rfl⟩, hdist⟩
      have := (Finset.mem_Icc.mp hn).2; have := Nat.le_mul_of_pos_left (sepStep N q) hk1; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

/-- **Combinatorial Separation Lemma** for the Frequent Hypercyclicity Criterion: for every sequence
$N : \mathbb{N} \to \mathbb{N}$, there exists a pairwise disjoint family $(A_p)_{p \in \mathbb{N}}$
of subsets of $\mathbb{N}$ such that each $A_p$ has strictly positive lower natural density,
every $n \in A_p$ satisfies $n \ge N_p$, and any two distinct elements $n \in A_p$ and $m \in A_q$
satisfy $|n - m| \ge N_p + N_q$. -/
theorem exists_pairwise_disjoint_lowerNaturalDensity_pos_sep (N : ℕ → ℕ) :
    ∃ A : ℕ → Set ℕ,
      Pairwise (fun p q ↦ Disjoint (A p) (A q)) ∧
      (∀ p : ℕ, 0 < lowerNaturalDensity (A p)) ∧
      (∀ p : ℕ, ∀ n ∈ A p, N p ≤ n) ∧
      (∀ p q : ℕ, ∀ n ∈ A p, ∀ m ∈ A q, n ≠ m →
        N p + N q ≤ Int.natAbs ((n : ℤ) - (m : ℤ))) := by
  classical
  let B : ℕ → Set ℕ := fun p ↦ {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ n = k * sepStep N p}
  let W : ℕ → Set ℕ := fun q ↦ {n : ℕ | ∃ m ∈ B q, Int.natAbs ((n : ℤ) - (m : ℤ)) < sepRadius N q}
  let A : ℕ → Set ℕ := fun p ↦ {n : ℕ | n ∈ B p ∧ ∀ q > p, n ∉ W q}
  have hM_ge_2N : ∀ q, 2 * N q ≤ sepStep N q := fun q ↦ by
    have := add_lt_sepRadius N (le_refl q); have := (sepStep_props N).1 q; omega
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro p q hpq; rw [Set.disjoint_left]; intro n hnp hnq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact hnp.2 q hlt ⟨n, hnq.1, by have := sepRadius_pos N q; simp; omega⟩
    · exact hnq.2 p hgt ⟨n, hnp.1, by have := sepRadius_pos N p; simp; omega⟩
  · intro p
    have hMp_pos : 1 ≤ sepStep N p := by
      have := (sepStep_props N).1 p; have := sepRadius_pos N p; omega
    have hMp_r : (0 : ℝ) < (sepStep N p : ℝ) := by positivity
    refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (4 * (sepStep N p : ℝ)))
      (le_lowerNaturalDensity_of_eventually_le_const_Icc <|
        (Filter.eventually_ge_atTop (sepStep N p)).mono fun L hL ↦ ?_)
    have hL_pos : 0 < L := lt_of_lt_of_le hMp_pos hL
    have hBp_lower : (L : ℝ) / (2 * (sepStep N p : ℝ)) ≤ (prefixCardIcc (B p) L : ℝ) := by
      have hBp_card : prefixCardIcc (B p) L = L / sepStep N p := by
        rw [prefixCardIcc_eq_card_filter, show (Finset.Icc 1 L).filter (· ∈ B p) =
            (Finset.Icc 1 (L / sepStep N p)).image (· * sepStep N p) by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, B,
            Set.mem_ofPred_eq]
          exact ⟨fun ⟨⟨_, hnL⟩, k, hk1, hkn⟩ ↦
              ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hMp_pos).mpr (hkn ▸ hnL)⟩, hkn.symm⟩,
            fun ⟨k, ⟨hk1, hkL⟩, hkn⟩ ↦ ⟨⟨hkn ▸ Nat.mul_pos hk1 hMp_pos,
              hkn ▸ (Nat.le_div_iff_mul_le hMp_pos).mp hkL⟩, k, hk1, hkn.symm⟩⟩,
          Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hMp_pos h),
          Nat.card_Icc, Nat.add_sub_cancel]
      rw [hBp_card, div_le_iff₀ (by positivity)]
      have : 1 ≤ L / sepStep N p := (Nat.le_div_iff_mul_le hMp_pos).mpr (by simpa using hL)
      have := Nat.lt_div_mul_add (a := L) hMp_pos
      exact_mod_cast (by nlinarith : L ≤ (L / sepStep N p) * (2 * sepStep N p))
    have hcard_split : prefixCardIcc (B p) L ≤
        prefixCardIcc (A p) L + ∑ q ∈ Finset.Ioo p (2 * L), prefixCardIcc (W q) L := by
      simp_rw [prefixCardIcc_eq_card_filter]
      refine (Finset.card_le_card (t := (Finset.Icc 1 L).filter (· ∈ A p) ∪
          (Finset.Ioo p (2 * L)).biUnion fun q ↦ (Finset.Icc 1 L).filter (· ∈ W q))
        fun n hn ↦ ?_).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
      obtain ⟨hnIcc, hnB⟩ := Finset.mem_filter.mp hn
      by_cases hnA : n ∈ A p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnIcc, hnA⟩)
      · have hex : ∃ q > p, n ∈ W q := by by_contra hnot; push Not at hnot; exact hnA ⟨hnB, hnot⟩
        obtain ⟨q, hqp, _, ⟨k, hk1, rfl⟩, hdist⟩ := hex
        have := Nat.le_mul_of_pos_left (sepStep N q) hk1
        have := (sepStep_props N).1 q; have := (Finset.mem_Icc.mp hnIcc).2
        exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨q, Finset.mem_Ioo.mpr
          ⟨hqp, lt_of_le_of_lt ((sepStep_props N).2.id_le q) (by omega)⟩,
          Finset.mem_filter.mpr ⟨hnIcc, k * sepStep N q, ⟨k, hk1, rfl⟩, hdist⟩⟩
    have hsum_W : (∑ q ∈ Finset.Ioo p (2 * L), (prefixCardIcc (W q) L : ℝ)) ≤
        (L : ℝ) / (4 * (sepStep N p : ℝ)) := by
      calc ∑ q ∈ Finset.Ioo p (2 * L), (prefixCardIcc (W q) L : ℝ)
          ≤ ((L : ℝ) / (4 * (sepStep N p : ℝ))) *
              ∑ q ∈ Finset.Ioo p (2 * L), (1 / (2 : ℝ)) ^ q := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q hq ↦
              (prefixCardIcc_sepBad_le N (Finset.mem_Ioo.mp hq).1 hL_pos).trans_eq
                (by rw [one_div_pow]; ring)
        _ ≤ ((L : ℝ) / (4 * (sepStep N p : ℝ))) * 1 := mul_le_mul_of_nonneg_left
            ((geom_half_sum_le _ 0 fun q hq ↦ by have := (Finset.mem_Ioo.mp hq).1; omega).trans_eq
              (by norm_num)) (by positivity)
        _ = (L : ℝ) / (4 * (sepStep N p : ℝ)) := mul_one _
    have hsplit_r : (prefixCardIcc (B p) L : ℝ) ≤ (prefixCardIcc (A p) L : ℝ) +
        ∑ q ∈ Finset.Ioo p (2 * L), (prefixCardIcc (W q) L : ℝ) := by exact_mod_cast hcard_split
    rw [le_div_iff₀ (Nat.cast_pos.mpr hL_pos)]
    linarith [show (L : ℝ) / (2 * (sepStep N p : ℝ)) - (L : ℝ) / (4 * (sepStep N p : ℝ)) =
      1 / (4 * (sepStep N p : ℝ)) * (L : ℝ) by ring]
  · rintro p n ⟨⟨k, hk1, rfl⟩, _⟩
    exact (show N p ≤ sepStep N p by have := hM_ge_2N p; omega).trans (Nat.le_mul_of_pos_left _ hk1)
  · intro p q n hn m hm hne
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact (add_lt_sepRadius N hlt.le).le.trans
        (by by_contra h; exact hn.2 q hlt ⟨m, hm.1, Nat.lt_of_not_ge h⟩)
    · obtain ⟨k₁, _, rfl⟩ := hn.1; obtain ⟨k₂, _, rfl⟩ := hm.1
      have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg (· * sepStep N p) h)
      rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul, Int.natAbs_mul, Int.natAbs_natCast]
      calc N p + N p = 2 * N p := by ring
        _ ≤ sepStep N p := hM_ge_2N p
        _ ≤ Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ)) * sepStep N p := Nat.le_mul_of_pos_left _ (by omega)
    · have hge : sepRadius N p ≤ Int.natAbs ((m : ℤ) - (n : ℤ)) := by
        by_contra h; exact hm.2 p hgt ⟨n, hn.1, Nat.lt_of_not_ge h⟩
      rw [← Int.natAbs_neg, neg_sub] at hge
      rw [Nat.add_comm]; exact (add_lt_sepRadius N hgt.le).le.trans hge

section CriterionHelpers

private lemma clm_pow_iterate_of_le {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} {X₀ : Set X} {S : X → X}
    (hSX₀ : ∀ x ∈ X₀, S x ∈ X₀) (hTS : ∀ x ∈ X₀, T (S x) = x)
    {x : X} (hx : x ∈ X₀) {n m : ℕ} (hnm : n ≤ m) :
    (T ^ n) ((S^[m]) x) = (S^[m - n]) x := by
  have hmem (k : ℕ) : (S^[k]) x ∈ X₀ := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hSX₀ _ ih
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ, mul_apply_eq_comp, Function.iterate_succ_apply', hTS _ (hmem m'),
      ih (by omega), Nat.succ_sub_succ]

private lemma clm_pow_iterate_of_ge {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} {X₀ : Set X} {S : X → X}
    (hSX₀ : ∀ x ∈ X₀, S x ∈ X₀) (hTS : ∀ x ∈ X₀, T (S x) = x)
    {x : X} (hx : x ∈ X₀) {n m : ℕ} (hmn : m ≤ n) :
    (T ^ n) ((S^[m]) x) = (T ^ (n - m)) x := by
  conv_lhs => rw [← Nat.sub_add_cancel hmn]
  rw [pow_add, mul_apply_eq_comp, clm_pow_iterate_of_le hSX₀ hTS hx le_rfl, Nat.sub_self]; rfl

private lemma exists_tail_norm_lt_of_summable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {f : ℕ → X} (hf : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ t : Finset ℕ, (∀ k ∈ t, K ≤ k) → ‖∑ k ∈ t, f k‖ < ε := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hf ε hε
  refine ⟨s.sup (fun n ↦ n) + 1, fun t ht ↦ hs t (Finset.disjoint_left.mpr fun k hkt hks ↦ ?_)⟩
  have := ht k hkt; have := Finset.le_sup (f := fun n : ℕ ↦ n) hks; omega

private lemma norm_sum_split_le {X : Type*} [NormedAddCommGroup X]
    {A : ℕ → Set ℕ} [∀ q, DecidablePred (· ∈ A q)]
    (hA_disj : Pairwise fun p q ↦ Disjoint (A p) (A q))
    {G : Finset ℕ} {f : ℕ → X} {p : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hf0 : ∀ m ∈ G, (∀ q, m ∉ A q) → f m = 0)
    (hG_lt : ∀ q < p, ‖∑ m ∈ G.filter (· ∈ A q), f m‖ ≤ c / ((p : ℝ) + 1))
    (hG_ge : ∀ q ≥ p, ‖∑ m ∈ G.filter (· ∈ A q), f m‖ ≤ (1 / (2 : ℝ)) ^ (q + 3)) :
    ‖∑ m ∈ G, f m‖ ≤ c + 1 / (2 : ℝ) ^ (p + 2) := by
  classical
  let G_in := G.filter (fun m ↦ ∃ q : ℕ, m ∈ A q)
  let idx : ℕ → ℕ := fun m ↦ if h : ∃ q : ℕ, m ∈ A q then Classical.choose h else 0
  let Q := G_in.image idx
  have hQ : ∑ m ∈ G, f m = ∑ q ∈ Q, ∑ m ∈ G.filter (· ∈ A q), f m := by
    have hzero : ∑ m ∈ G.filter (fun m ↦ ¬ ∃ q : ℕ, m ∈ A q), f m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        obtain ⟨hmG, hnot⟩ := Finset.mem_filter.mp hm; exact hf0 m hmG fun q hq ↦ hnot ⟨q, hq⟩
    rw [← Finset.sum_filter_add_sum_filter_not G (fun m ↦ ∃ q : ℕ, m ∈ A q), hzero, add_zero,
      ← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Q)
        (fun m hm ↦ Finset.mem_image_of_mem idx hm)]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_filter, G_in]
    refine ⟨fun ⟨⟨hmG, hex⟩, hidx⟩ ↦ ⟨hmG, (show Classical.choose hex = q by
        simpa [idx, hex] using hidx) ▸ Classical.choose_spec hex⟩, fun ⟨hmG, hmAq⟩ ↦ ?_⟩
    have hex : ∃ r : ℕ, m ∈ A r := ⟨q, hmAq⟩
    have hq : Classical.choose hex = q := by
      by_contra hne; exact Set.disjoint_left.mp (hA_disj hne) (Classical.choose_spec hex) hmAq
    exact ⟨⟨hmG, hex⟩, by simp [idx, hex, hq]⟩
  have hnot : Q.filter (fun q ↦ ¬ q < p) = Q.filter (p ≤ ·) := by ext q; simp [not_lt]
  rw [hQ]
  calc ‖∑ q ∈ Q, ∑ m ∈ G.filter (· ∈ A q), f m‖
      ≤ (∑ q ∈ Q.filter (· < p), ‖∑ m ∈ G.filter (· ∈ A q), f m‖) +
          (∑ q ∈ Q.filter (p ≤ ·), ‖∑ m ∈ G.filter (· ∈ A q), f m‖) := by
        rw [← hnot, Finset.sum_filter_add_sum_filter_not]; exact norm_sum_le _ _
    _ ≤ c + 1 / (2 : ℝ) ^ (p + 2) := by
        refine add_le_add ?_ ?_
        · calc ∑ q ∈ Q.filter (· < p), ‖∑ m ∈ G.filter (· ∈ A q), f m‖
              ≤ ((Q.filter (· < p)).card : ℝ) * (c / ((p : ℝ) + 1)) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                exact Finset.sum_le_sum fun q hq ↦ hG_lt q (Finset.mem_filter.mp hq).2
            _ ≤ (p : ℝ) * (c / ((p : ℝ) + 1)) := mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_card fun q hq ↦ Finset.mem_range.mpr
                  (Finset.mem_filter.mp hq).2).trans_eq (Finset.card_range p)) (by positivity)
            _ ≤ c := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        · calc ∑ q ∈ Q.filter (p ≤ ·), ‖∑ m ∈ G.filter (· ∈ A q), f m‖
              ≤ ∑ r ∈ (Q.filter (p ≤ ·)).image (· + 3), (1 / (2 : ℝ)) ^ r := by
                rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
                exact Finset.sum_le_sum fun q hq ↦ hG_ge q (Finset.mem_filter.mp hq).2
            _ ≤ 1 / (2 : ℝ) ^ (p + 2) := geom_half_sum_le _ (p + 2) fun r hr ↦ by
                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
                have := (Finset.mem_filter.mp hq).2; omega

private lemma norm_dir_tail_le {X : Type*} [NormedAddCommGroup X] {A : ℕ → Set ℕ}
    (hA_disj : Pairwise fun p q ↦ Disjoint (A p) (A q)) {N : ℕ → ℕ} {p : ℕ}
    {G : Finset ℕ} {f : ℕ → X} {φ : ℕ → ℕ} {g : ℕ → ℕ → X}
    (hf0 : ∀ m ∈ G, (∀ q, m ∉ A q) → f m = 0)
    (hinj : ∀ m₁ ∈ G, ∀ m₂ ∈ G, φ m₁ = φ m₂ → m₁ = m₂)
    (hstep : ∀ q : ℕ, ∀ m ∈ G, m ∈ A q → f m = g q (φ m) ∧ N p + N q ≤ φ m)
    (hg : ∀ r q : ℕ, q ≤ r → ∀ t : Finset ℕ, (∀ k ∈ t, N r ≤ k) →
      ‖∑ k ∈ t, g q k‖ ≤ 1 / (((r : ℝ) + 1) * (2 : ℝ) ^ (r + 3))) :
    ‖∑ m ∈ G, f m‖ ≤ 1 / (2 : ℝ) ^ (p + 3) + 1 / (2 : ℝ) ^ (p + 2) := by
  classical
  have himg (q : ℕ) :
      ∑ m ∈ G.filter (· ∈ A q), f m = ∑ k ∈ (G.filter (· ∈ A q)).image φ, g q k := by
    rw [Finset.sum_image fun m₁ hm₁ m₂ hm₂ h ↦
      hinj m₁ (Finset.mem_filter.mp hm₁).1 m₂ (Finset.mem_filter.mp hm₂).1 h]
    exact Finset.sum_congr rfl fun m hm ↦
      (hstep q m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2).1
  refine norm_sum_split_le hA_disj (p := p) (c := 1 / (2 : ℝ) ^ (p + 3)) (by positivity) hf0
    (fun q hq ↦ ?_) (fun q _ ↦ ?_)
  · rw [himg q, div_div, mul_comm ((2 : ℝ) ^ (p + 3))]
    exact hg p q hq.le _ fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have := (hstep q m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2).2; omega
  · rw [himg q]
    refine (hg q q le_rfl _ fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have := (hstep q m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2).2; omega).trans ?_
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (q + 3) by positivity])

end CriterionHelpers

section CriterionTheorem

variable {𝕜 X : Type*} [Semiring 𝕜] [NormedAddCommGroup X] [Module 𝕜 X]
  [CompleteSpace X] [TopologicalSpace.SeparableSpace X]

/-- **Frequent Hypercyclicity Criterion**: on a separable Banach space (or complete separable
normed module) $X$, if there exist a dense subset $X_0 \subseteq X$ and a map $S : X \to X$
preserving $X_0$ such that for every $x \in X_0$ the series $\sum_{n=0}^\infty T^n x$ and
$\sum_{n=0}^\infty S^{[n]} x$ converge unconditionally in $X$ and $T(S(x)) = x$, then $T$ is
frequently hypercyclic. -/
theorem isFrequentlyHypercyclic_of_criterion {T : X →L[𝕜] X} {X₀ : Set X} (hX₀ : Dense X₀)
    {S : X → X} (hSX₀ : ∀ x ∈ X₀, S x ∈ X₀)
    (hT_sum : ∀ x ∈ X₀, Summable fun n : ℕ ↦ (T ^ n) x)
    (hS_sum : ∀ x ∈ X₀, Summable fun n : ℕ ↦ (S^[n]) x)
    (hTS : ∀ x ∈ X₀, T (S x) = x) :
    IsFrequentlyHypercyclic T := by
  classical
  have : Nonempty X₀ := hX₀.nonempty.to_subtype
  let d : ℕ → X := fun k ↦ (TopologicalSpace.denseSeq X₀ k : X)
  have hd_dense : DenseRange d := by
    rw [DenseRange, dense_iff_inter_open]; intro U hU hUne
    obtain ⟨u, huU, huX₀⟩ := hX₀.inter_open_nonempty U hU hUne
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq X₀).exists_mem_open
      (hU.preimage continuous_subtype_val) ⟨⟨u, huX₀⟩, huU⟩
    exact ⟨d k, hk, k, rfl⟩
  let y : ℕ → X := fun p ↦ d (Nat.unpair p).1
  have hy_mem (p : ℕ) : y p ∈ X₀ := (TopologicalSpace.denseSeq X₀ (Nat.unpair p).1).2
  have hN_ex : ∀ p : ℕ, ∃ Np : ℕ, ∀ q ≤ p, ∀ t : Finset ℕ, (∀ k ∈ t, Np ≤ k) →
      ‖∑ k ∈ t, (T ^ k) (y q)‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) ∧
      ‖∑ k ∈ t, (S^[k]) (y q)‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) := fun p ↦ by
    have hεp : (0 : ℝ) < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) := by positivity
    have hq_ex (q : ℕ) : ∃ Kq : ℕ, ∀ t : Finset ℕ, (∀ k ∈ t, Kq ≤ k) →
        ‖∑ k ∈ t, (T ^ k) (y q)‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) ∧
        ‖∑ k ∈ t, (S^[k]) (y q)‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) := by
      obtain ⟨K₁, hK₁⟩ := exists_tail_norm_lt_of_summable (hT_sum (y q) (hy_mem q)) hεp
      obtain ⟨K₂, hK₂⟩ := exists_tail_norm_lt_of_summable (hS_sum (y q) (hy_mem q)) hεp
      exact ⟨max K₁ K₂, fun t ht ↦ ⟨hK₁ t fun k hk ↦ (le_max_left _ _).trans (ht k hk),
        hK₂ t fun k hk ↦ (le_max_right _ _).trans (ht k hk)⟩⟩
    exact ⟨(Finset.range (p + 1)).sup fun q ↦ Classical.choose (hq_ex q), fun q hqp t ht ↦
      Classical.choose_spec (hq_ex q) t fun k hk ↦
        (Finset.le_sup (f := fun r ↦ Classical.choose (hq_ex r))
          (Finset.mem_range.mpr (by omega))).trans (ht k hk)⟩
  let N : ℕ → ℕ := fun p ↦ Classical.choose (hN_ex p)
  have hN_spec : ∀ p q, q ≤ p → ∀ t : Finset ℕ, (∀ k ∈ t, N p ≤ k) →
      ‖∑ k ∈ t, (T ^ k) (y q)‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) ∧
      ‖∑ k ∈ t, (S^[k]) (y q)‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) :=
    fun p ↦ Classical.choose_spec (hN_ex p)
  obtain ⟨A, hA_disj, hA_dens, hA_ge, hA_sep⟩ :=
    exists_pairwise_disjoint_lowerNaturalDensity_pos_sep N
  let z : ℕ → X := fun m ↦ if h : ∃ q : ℕ, m ∈ A q then (S^[m]) (y (Classical.choose h)) else 0
  have hz_mem : ∀ {q m : ℕ}, m ∈ A q → z m = (S^[m]) (y q) := fun {q m} hm ↦ by
    have hex : ∃ r : ℕ, m ∈ A r := ⟨q, hm⟩
    have heq : Classical.choose hex = q := by
      by_contra hne; exact Set.disjoint_left.mp (hA_disj hne) (Classical.choose_spec hex) hm
    dsimp only [z]; rw [dite_eq_left hex, heq]
  have hz_notMem : ∀ {m : ℕ}, (∀ q, m ∉ A q) → z m = 0 := fun hm ↦ by
    dsimp only [z]; exact dite_eq_right fun ⟨q, hq⟩ ↦ hm q hq
  have hz_sum : Summable z := by
    rw [summable_iff_vanishing_norm]; intro ε hε
    obtain ⟨P, hP⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).exists
    have hP_lt : 1 / (2 : ℝ) ^ (P + 2) < ε / 2 := (show 1 / (2 : ℝ) ^ (P + 2) ≤ (1 / (2 : ℝ)) ^ P by
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega))).trans_lt hP
    have hK_ex (q : ℕ) : ∃ Kq : ℕ, ∀ t : Finset ℕ, (∀ m ∈ t, Kq ≤ m) →
        ‖∑ m ∈ t, (S^[m]) (y q)‖ < (ε / 2) / ((P : ℝ) + 1) :=
      exists_tail_norm_lt_of_summable (hS_sum (y q) (hy_mem q)) (by positivity)
    refine ⟨Finset.range ((Finset.range P).sup fun q ↦ Classical.choose (hK_ex q)), fun F hF ↦
      lt_of_le_of_lt (norm_sum_split_le hA_disj (p := P) (c := ε / 2) (by positivity)
        (fun _ _ hm ↦ hz_notMem hm) (fun q hq ↦ ?_) (fun q _ ↦ ?_)) (by linarith)⟩
    · rw [Finset.sum_congr rfl fun m hm ↦ hz_mem (Finset.mem_filter.mp hm).2]
      exact (Classical.choose_spec (hK_ex q) _ fun m hm ↦
        (Finset.le_sup (f := fun r ↦ Classical.choose (hK_ex r)) (Finset.mem_range.mpr hq)).trans
          (not_lt.mp (Finset.mem_range.not.mp
            (Finset.disjoint_left.mp hF (Finset.mem_filter.mp hm).1)))).le
    · rw [Finset.sum_congr rfl fun m hm ↦ hz_mem (Finset.mem_filter.mp hm).2]
      refine (hN_spec q q le_rfl _ fun m hm ↦ hA_ge q m (Finset.mem_filter.mp hm).2).2.le.trans ?_
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity)
        (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (q + 3) by positivity])
  let x : X := ∑' m : ℕ, z m
  have happrox : ∀ p : ℕ, ∀ n ∈ A p, ‖(T ^ n) x - y p‖ ≤ 1 / (2 : ℝ) ^ p := fun p n hn ↦ by
    have hlim : Filter.Tendsto (fun F : Finset ℕ ↦ ‖(∑ m ∈ F, (T ^ n) (z m)) - y p‖)
        Filter.atTop (nhds ‖(T ^ n) x - y p‖) :=
      (Filter.Tendsto.sub (hz_sum.hasSum.map (T ^ n).toAddMonoidHom (T ^ n).continuous)
        tendsto_const_nhds).norm
    refine le_of_tendsto hlim <| (Filter.eventually_ge_atTop {n}).mono fun F hFn ↦ ?_
    have hzn : (T ^ n) (z n) = y p := by
      rw [hz_mem hn, clm_pow_iterate_of_le hSX₀ hTS (hy_mem p) le_rfl, Nat.sub_self]; rfl
    rw [← Finset.add_sum_erase F _ (Finset.singleton_subset_iff.mp hFn), hzn, add_sub_cancel_left]
    let F' := F.erase n
    have hsplit : ∑ m ∈ F', (T ^ n) (z m) =
        (∑ m ∈ F'.filter (· < n), (T ^ n) (z m)) + (∑ m ∈ F'.filter (n < ·), (T ^ n) (z m)) := by
      rw [← Finset.sum_filter_add_sum_filter_not F' (· < n)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_filter, F', Finset.mem_erase]
      exact ⟨fun ⟨⟨hne, hm⟩, _⟩ ↦ ⟨⟨hne, hm⟩, by omega⟩, fun ⟨⟨hne, hm⟩, _⟩ ↦ ⟨⟨hne, hm⟩, by omega⟩⟩
    have hlt_b := norm_dir_tail_le hA_disj (N := N) (p := p) (G := F'.filter (· < n))
      (f := fun m ↦ (T ^ n) (z m)) (φ := (n - ·)) (g := fun q k ↦ (T ^ k) (y q))
      (fun m _ hm ↦ by rw [hz_notMem hm, map_zero])
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        have := (Finset.mem_filter.mp hm₁).2; have := (Finset.mem_filter.mp hm₂).2; omega)
      (fun q m hm hmAq ↦ by
        have hlt := (Finset.mem_filter.mp hm).2; have := hA_sep p q n hn m hmAq hlt.ne'
        exact ⟨by rw [hz_mem hmAq, clm_pow_iterate_of_ge hSX₀ hTS (hy_mem q) hlt.le], by omega⟩)
      (fun r q hqr t ht ↦ (hN_spec r q hqr t ht).1.le)
    have hgt_b := norm_dir_tail_le hA_disj (N := N) (p := p) (G := F'.filter (n < ·))
      (f := fun m ↦ (T ^ n) (z m)) (φ := (· - n)) (g := fun q k ↦ (S^[k]) (y q))
      (fun m _ hm ↦ by rw [hz_notMem hm, map_zero])
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        have := (Finset.mem_filter.mp hm₁).2; have := (Finset.mem_filter.mp hm₂).2; omega)
      (fun q m hm hmAq ↦ by
        have hgt := (Finset.mem_filter.mp hm).2; have := hA_sep p q n hn m hmAq hgt.ne
        exact ⟨by rw [hz_mem hmAq, clm_pow_iterate_of_le hSX₀ hTS (hy_mem q) hgt.le], by omega⟩)
      (fun r q hqr t ht ↦ (hN_spec r q hqr t ht).2.le)
    rw [hsplit]
    calc ‖_ + _‖ ≤ (1 / (2 : ℝ) ^ (p + 3) + 1 / (2 : ℝ) ^ (p + 2)) +
            (1 / (2 : ℝ) ^ (p + 3) + 1 / (2 : ℝ) ^ (p + 2)) :=
          (norm_add_le _ _).trans (add_le_add hlt_b hgt_b)
      _ ≤ 1 / (2 : ℝ) ^ p := by
          have hp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
          rw [show (2 : ℝ) ^ (p + 3) = 8 * (2 : ℝ) ^ p by rw [pow_add]; ring,
            show (2 : ℝ) ^ (p + 2) = 4 * (2 : ℝ) ^ p by rw [pow_add]; ring]
          field_simp [hp.ne']; linarith
  refine isFrequentlyHypercyclic_iff.mpr ⟨x, isFrequentlyHypercyclicVector_iff.mpr ?_⟩
  intro U hU ⟨u, hu⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨k, hk⟩ := hd_dense.exists_mem_open Metric.isOpen_ball
    ⟨u, Metric.mem_ball_self (by positivity : 0 < r / 2)⟩
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).eventually (gt_mem_nhds (by positivity : 0 < r / 2))).exists
  let p := Nat.pair k j
  refine lt_of_lt_of_le (hA_dens p) (lowerNaturalDensity_mono fun n hn ↦ hball <|
    Metric.mem_ball.mpr <| by
      have hyp : y p = d k := by simp [y, p, Nat.unpair_pair]
      calc dist ((T ^ n) x) u ≤ ‖(T ^ n) x - y p‖ + dist (d k) u := by
            rw [← dist_eq_norm, ← hyp]; exact dist_triangle _ _ _
        _ ≤ 1 / (2 : ℝ) ^ p + dist (d k) u := add_le_add (happrox p n hn) le_rfl
        _ < r / 2 + r / 2 := add_lt_add ((show 1 / (2 : ℝ) ^ p ≤ (1 / (2 : ℝ)) ^ j by
            rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.right_le_pair k j))
            ).trans_lt hj) (Metric.mem_ball.mp hk)
        _ = r := add_halves r)

end CriterionTheorem

end FrequentHypercyclicityCriterion

section ErgodicFrequentHypercyclicity

private lemma birkhoffAverage_indicator_eq_prefixCard_div {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) (U : Set X) (n : ℕ)
    (x : X) :
    birkhoffAverage ℝ (⇑T) (U.indicator (1 : X → ℝ)) n x =
      (prefixCard {k : ℕ | (T ^ k) x ∈ U} n : ℝ) / (n : ℝ) := by
  classical
  rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div, birkhoffSum]; congr 1
  rw [prefixCard_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← clm_pow_apply_eq_iterate, Set.indicator_apply]
  simp only [Pi.one_apply, Set.mem_ofPred_eq, Nat.cast_one]

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
  [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- If a continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a second-countable Borel
topological module is ergodic with respect to a full-support Borel probability measure $m$, then
$m$-almost every vector $x \in X$ is frequently hypercyclic for $T$. -/
theorem ae_isFrequentlyHypercyclicVector_of_ergodic {T : X →L[𝕜] X} {m : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure m] [m.IsOpenPosMeasure] (hT : Ergodic (⇑T) m) :
    ∀ᵐ x ∂m, IsFrequentlyHypercyclicVector T x := by
  let B : Set (Set X) := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype
  have hae : ∀ᵐ x ∂m, ∀ b : B,
      Filter.Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ (⇑T) (b.1.indicator 1) n x)
        Filter.atTop (nhds (m.real b.1)) :=
    MeasureTheory.ae_all_iff.mpr fun b ↦
      hT.ae_tendsto_birkhoffAverage_indicator_prob
        ((TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1).measurableSet
  filter_upwards [hae] with x hx
  rw [isFrequentlyHypercyclicVector_iff]; intro U hU ⟨u, hu⟩
  obtain ⟨V, hV_basis, huV, hVU⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hu hU
  have hdens_V : lowerNaturalDensity {k : ℕ | (T ^ k) x ∈ V} = m.real V :=
    lowerNaturalDensity_eq_of_tendsto_prefixCard
      ((hx ⟨V, hV_basis, ⟨u, huV⟩⟩).congr fun n ↦
        birkhoffAverage_indicator_eq_prefixCard_div T V n x)
  have hmV_pos : 0 < m.real V := ENNReal.toReal_pos
    (((TopologicalSpace.isBasis_countableBasis X).isOpen hV_basis).measure_ne_zero m ⟨u, huV⟩)
    (MeasureTheory.measure_ne_top m V)
  exact lt_of_lt_of_le (hdens_V ▸ hmV_pos) (lowerNaturalDensity_mono fun _ hk ↦ hVU hk)

/-- If a continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a second-countable Borel
topological module is ergodic with respect to a full-support Borel probability measure $m$, then
$T$ is frequently hypercyclic. -/
theorem isFrequentlyHypercyclic_of_ergodic {T : X →L[𝕜] X} {m : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure m] [m.IsOpenPosMeasure] (hT : Ergodic (⇑T) m) :
    IsFrequentlyHypercyclic T :=
  isFrequentlyHypercyclic_iff.mpr (ae_isFrequentlyHypercyclicVector_of_ergodic hT).exists

end ErgodicFrequentHypercyclicity

section NontrivialWitnesses

open scoped ENNReal

private noncomputable abbrev ComplexL2 := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def lpForwardShift : ComplexL2 →L[ℂ] ComplexL2 :=
  let f : ComplexL2 → ℕ → ℂ := fun x n ↦ match n with | 0 => 0 | k + 1 => x k
  let hf : ∀ x, Memℓp (f x) 2 := fun x ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff h2, ← summable_nat_add_iff 1]; simpa [f] using (lp.memℓp x).summable h2
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨f x, hf x⟩
      map_add' := fun x y ↦ by
        ext n; rw [lp.coeFn_add, Pi.add_apply]
        cases n with | zero => exact (add_zero (0 : ℂ)).symm | succ k => rfl
      map_smul' := fun c x ↦ by
        ext n; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        cases n with | zero => exact (mul_zero c).symm | succ k => rfl }
    1 fun x ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [one_mul]; change ‖(⟨f x, hf x⟩ : ComplexL2)‖ ≤ ‖x‖
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      refine le_of_eq (congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) ?_)
      rw [((hf x).summable h2).tsum_eq_zero_add]; simp [f]

private noncomputable def lpBackwardShift : ComplexL2 →L[ℂ] ComplexL2 :=
  let hf : ∀ x : ComplexL2, Memℓp (fun n : ℕ ↦ x (n + 1)) 2 := fun x ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff h2]; exact ((lp.memℓp x).summable h2).comp_injective Nat.succ_injective
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1), hf x⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1 fun x ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [one_mul]; change ‖(⟨fun n ↦ x (n + 1), hf x⟩ : ComplexL2)‖ ≤ ‖x‖
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
        (by positivity)
      rw [((lp.memℓp x).summable h2).tsum_eq_zero_add]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

private noncomputable def twoBackwardShift : ComplexL2 →L[ℂ] ComplexL2 :=
  (2 : ℂ) • lpBackwardShift

private noncomputable def halfForwardShift : ComplexL2 →L[ℂ] ComplexL2 :=
  (2 : ℂ)⁻¹ • lpForwardShift

private lemma twoBackwardShift_pow_apply (n : ℕ) (x : ComplexL2) (k : ℕ) :
    (twoBackwardShift ^ n) x k = (2 : ℂ) ^ n * x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (2 : ℂ) * ((twoBackwardShift ^ n) x (k + 1)) = _
    rw [ih, pow_succ', mul_assoc, show k + 1 + n = k + (n + 1) by omega]

private lemma isFrequentlyHypercyclic_twoBackwardShift :
    IsFrequentlyHypercyclic twoBackwardShift := by
  have : TopologicalSpace.SeparableSpace ComplexL2 :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hnorm_F (x : ComplexL2) : ‖lpForwardShift x‖ ≤ ‖x‖ := by
    have h1 : ‖lpForwardShift‖ ≤ 1 := by
      unfold lpForwardShift; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    simpa only [one_mul] using (lpForwardShift.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg x))
  have hnorm_S : ∀ n (x : ComplexL2), ‖((⇑halfForwardShift)^[n]) x‖ ≤ (1 / (2 : ℝ)) ^ n * ‖x‖ := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x; rw [Function.iterate_succ_apply']
      change ‖(2 : ℂ)⁻¹ • lpForwardShift (((⇑halfForwardShift)^[n]) x)‖ ≤ _
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      calc (2 : ℝ)⁻¹ * ‖lpForwardShift (((⇑halfForwardShift)^[n]) x)‖
          ≤ (2 : ℝ)⁻¹ * ((1 / (2 : ℝ)) ^ n * ‖x‖) :=
            mul_le_mul_of_nonneg_left ((hnorm_F _).trans (ih x)) (by positivity)
        _ = (1 / (2 : ℝ)) ^ (n + 1) * ‖x‖ := by rw [pow_succ']; ring
  let X₀ : Set ComplexL2 := {x | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
  have hX₀_dense : Dense X₀ := fun x ↦
    mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
      (Filter.Eventually.of_forall fun s ↦ ⟨s.sup (fun n ↦ n) + 1, fun n hn ↦ by
        rw [lp.coeFn_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i hi ↦ lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 i (x i)
          (lt_of_le_of_lt (Finset.le_sup (f := fun j : ℕ ↦ j) hi) hn).ne'⟩)
  refine isFrequentlyHypercyclic_of_criterion (S := ⇑halfForwardShift) hX₀_dense ?_ ?_ ?_ ?_
  · rintro x ⟨N, hxN⟩; refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change (2 : ℂ)⁻¹ * x m = 0; rw [hxN m (by omega), mul_zero]
  · rintro x ⟨N, hxN⟩
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
      ext k; rw [twoBackwardShift_pow_apply, lp.coeFn_zero, Pi.zero_apply,
        hxN (k + n) (by simp only [Finset.mem_range, not_lt] at hn; omega), mul_zero]
  · intro x _
    exact Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right ‖x‖) (hnorm_S · x)
  · intro x _; ext n; change (2 : ℂ) * ((2 : ℂ)⁻¹ * x n) = x n
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

private lemma dense_periodicPts_twoBackwardShift :
    Dense (Function.periodicPts (⇑twoBackwardShift)) := by
  let P := periodicPtsSubmodule twoBackwardShift
  let eVec : ℕ → ComplexL2 := fun m ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1
  have hsingle : ∀ m : ℕ, eVec m ∈ P.topologicalClosure := fun m ↦ by
    change eVec m ∈ closure (P : Set ComplexL2); rw [Metric.mem_closure_iff]; intro ε hε
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ m * (2 / (3 : ℝ)) ^ k * (1 - 3 / (4 : ℝ))⁻¹)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2 / 3)
          (by norm_num))).mul tendsto_const_nhds
    obtain ⟨k, hk_gt, hk_lt⟩ :=
      ((Filter.eventually_gt_atTop m).and (hlim.eventually (gt_mem_nhds hε))).exists
    let wf : ℕ → ℂ := fun n ↦ if n % k = m then (1 / (2 : ℂ)) ^ (n - m) else 0
    have hwf_norm : ∀ n : ℕ, ‖wf n‖ ≤ (2 : ℝ) ^ m * (1 / (2 : ℝ)) ^ n := fun n ↦ by
      dsimp only [wf]; split_ifs with hmod
      · have hmn : m ≤ n := hmod ▸ Nat.mod_le n k
        simp only [norm_pow, norm_div, norm_one, Complex.norm_ofNat]
        refine le_of_eq ?_
        conv_rhs => rw [← Nat.sub_add_cancel hmn, pow_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ m),
          mul_assoc, ← mul_pow]
        norm_num
      · simp only [norm_zero]; positivity
    let w : ComplexL2 := ⟨wf, Memℓp.of_norm_le_geometric (by positivity) (by norm_num)
      hwf_norm (by norm_num)⟩
    have hw_per : w ∈ P := Function.mem_periodicPts.mpr ⟨k, by omega, by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate]
      ext n; rw [twoBackwardShift_pow_apply]; change (2 : ℂ) ^ k * wf (n + k) = wf n
      dsimp only [wf]; rw [Nat.add_mod_right]; split_ifs with hmod
      · have hmn : m ≤ n := hmod ▸ Nat.mod_le n k
        rw [show n + k - m = (n - m) + k by omega, pow_add, ← mul_assoc,
          mul_comm ((2 : ℂ) ^ k), mul_assoc, ← mul_pow]; norm_num
      · simp⟩
    have hbound : ∀ n : ℕ, ‖(w - eVec m) n‖ ≤
        ((2 : ℝ) ^ m * (2 / (3 : ℝ)) ^ k) * (3 / (4 : ℝ)) ^ n := fun n ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply]
        by_cases hnk : n < k
        · change ‖wf n - eVec m n‖ ≤ _; dsimp only [wf]; rw [Nat.mod_eq_of_lt hnk]
          by_cases hnm : n = m
          · subst hnm
            rw [ite_eq_left rfl, tsub_self, pow_zero,
              show eVec n n = 1 from lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 n 1,
              sub_self, norm_zero]
            positivity
          · rw [ite_eq_right hnm,
              show eVec m n = 0 from lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 m 1 hnm,
              sub_self, norm_zero]
            positivity
        · rw [show eVec m n = 0 from lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 m 1 (by omega),
            sub_zero]
          calc ‖wf n‖ ≤ (2 : ℝ) ^ m * (1 / (2 : ℝ)) ^ n := hwf_norm n
            _ = (2 : ℝ) ^ m * ((2 / (3 : ℝ)) ^ n * (3 / (4 : ℝ)) ^ n) := by
                rw [← mul_pow]; norm_num
            _ ≤ ((2 : ℝ) ^ m * (2 / (3 : ℝ)) ^ k) * (3 / (4 : ℝ)) ^ n := by
                rw [mul_assoc]
                have hpow : (2 / (3 : ℝ)) ^ n ≤ (2 / (3 : ℝ)) ^ k :=
                  pow_le_pow_of_le_one (by positivity) (by norm_num) (not_lt.mp hnk)
                gcongr
    refine ⟨w, hw_per, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (lp.norm_le_of_norm_le_geometric (by positivity) (by norm_num) hbound).trans_lt hk_lt
  change Dense (P : Set ComplexL2)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.eq_top_iff']
  intro x
  refine P.isClosed_topologicalClosure.mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x) (Filter.Eventually.of_forall fun s ↦ ?_)
  refine P.topologicalClosure.sum_mem fun m _ ↦ ?_
  rw [show lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (x m) = x m • eVec m by
    dsimp only [eVec]; rw [← lp.single_smul, smul_eq_mul, mul_one]]
  exact P.topologicalClosure.smul_mem (x m) (hsingle m)

/-- Positive Banach-space witness: the scaled backward shift `2 • backwardShift` on the
separable Hilbert space `ℓ²(ℕ, ℂ)` is both frequently hypercyclic and Devaney chaotic. -/
theorem exists_isFrequentlyHypercyclic_and_isDevaneyChaotic_lp :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsFrequentlyHypercyclic T ∧ IsDevaneyChaotic (⇑T) :=
  ⟨twoBackwardShift, isFrequentlyHypercyclic_twoBackwardShift,
    isDevaneyChaotic_iff.mpr
      ⟨isFrequentlyHypercyclic_twoBackwardShift.isHypercyclic.isTopologicallyTransitive,
        dense_periodicPts_twoBackwardShift⟩⟩

private lemma not_isHypercyclic_two_smul_id :
    ¬ IsHypercyclic ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  intro h; obtain ⟨x, hx⟩ := isHypercyclic_iff.mp h
  have hpow (n : ℕ) : (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ^ n) x = (2 : ℝ) ^ n * x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih]; simp [pow_succ', mul_assoc]
  rcases le_or_gt 0 x with hx0 | hx0
  · obtain ⟨_, hlt, n, rfl⟩ := (isHypercyclicVector_iff.mp hx).inter_open_nonempty
      (Set.Iio (0 : ℝ)) isOpen_Iio ⟨-1, by norm_num⟩
    dsimp only at hlt; rw [Set.mem_Iio, hpow] at hlt
    exact not_lt_of_ge (mul_nonneg (by positivity) hx0) hlt
  · obtain ⟨_, hgt, n, rfl⟩ := (isHypercyclicVector_iff.mp hx).inter_open_nonempty
      (Set.Ioi (0 : ℝ)) isOpen_Ioi ⟨1, by norm_num⟩
    dsimp only at hgt; rw [Set.mem_Ioi, hpow] at hgt
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx0.le) hgt

/-- Negative witness: `2 • id` on `ℝ` is not frequently hypercyclic. -/
theorem not_isFrequentlyHypercyclic_two_smul_id :
    ¬ IsFrequentlyHypercyclic ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) :=
  fun h ↦ not_isHypercyclic_two_smul_id h.isHypercyclic

/-- Negative witness: `2 • id` on `ℝ` is not Devaney chaotic. -/
theorem not_isDevaneyChaotic_two_smul_id :
    ¬ IsDevaneyChaotic (⇑((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) :=
  fun h ↦ not_isHypercyclic_two_smul_id h.isHypercyclic

end NontrivialWitnesses

end Dynamics
