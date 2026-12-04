module

public import PaperLib.Dynamics.LinearDynamics.Chaos.Universality
public import PaperLib.Dynamics.LinearDynamics.Cyclicity

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Supercyclicity, Birkhoff's Theorem, and the Gethner--Shapiro-Type Equivalence

This module develops projective transitivity, Birkhoff's supercyclicity theorem, dense-subset
supercyclicity criteria, the finite-dimensional obstruction over $\mathbb{C}$, and the equivalence
between the Supercyclicity Criterion and the Gethner--Shapiro-type Supercyclicity Criterion on
second-countable complete Hausdorff complex topological vector spaces, building on
`Dynamics.IsSupercyclicVector` and `Dynamics.IsSupercyclic` from
`PaperLib.Dynamics.LinearDynamics.Cyclicity`.

## Main declarations

- `Dynamics.IsProjectivelyTransitive`, `Dynamics.isSupercyclicVector_iff_ne_zero`,
  `Dynamics.IsSupercyclicVector.isProjectivelyTransitive`, `Dynamics.isGδ_supercyclicVectors`,
  `Dynamics.IsProjectivelyTransitive.residual_supercyclicVectors`,
  `Dynamics.isSupercyclic_iff_isProjectivelyTransitive`: projective transitivity and Birkhoff's
  supercyclicity theorem.
- `Dynamics.SatisfiesSupercyclicityCriterion`, `Dynamics.SatisfiesGSSupercyclicityCriterion`,
  `Dynamics.SatisfiesGSSupercyclicityCriterion.satisfiesSupercyclicityCriterion`,
  `Dynamics.SatisfiesSupercyclicityCriterion.isProjectivelyTransitive`,
  `Dynamics.SatisfiesSupercyclicityCriterion.isSupercyclic`,
  `Dynamics.SatisfiesSupercyclicityCriterion.denseRange`: dense-subset supercyclicity criteria.
- `Dynamics.not_satisfiesSupercyclicityCriterion_of_finiteDimensional`,
  `Dynamics.satisfiesSupercyclicityCriterion_iff_satisfiesGSSupercyclicityCriterion`,
  `Dynamics.exists_nontrivial_satisfiesGSSupercyclicityCriterion`: finite-dimensional obstruction,
  Gethner--Shapiro-type supercyclicity equivalence, and nontrivial witness on
  $\mathbb{C}^{\mathbb{N}}$.
-/

open Filter Set Topology

namespace Dynamics

/-! ### Section 1: Projective Transitivity and Birkhoff's Supercyclicity Theorem -/

section SupercyclicityDefs

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ is projectively transitive if for every
pair of nonempty open subsets $U, V \subseteq X$, there exist $n \in \mathbb{N}$ and
$c \in \mathbb{K}$ such that $(c \cdot T^n)(U) \cap V$ is nonempty. -/
@[expose] public def IsProjectivelyTransitive (T : X →L[𝕜] X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ (n : ℕ) (c : 𝕜), ((fun u ↦ c • (T ^ n) u) '' U ∩ V).Nonempty

/-- Definitional equality for `Dynamics.IsProjectivelyTransitive`. -/
public lemma isProjectivelyTransitive_def (T : X →L[𝕜] X) :
    IsProjectivelyTransitive T = (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ (n : ℕ) (c : 𝕜), ((fun u ↦ c • (T ^ n) u) '' U ∩ V).Nonempty) := rfl

/-- Equivalence characterizing `Dynamics.IsProjectivelyTransitive`. -/
public lemma isProjectivelyTransitive_iff {T : X →L[𝕜] X} :
    IsProjectivelyTransitive T ↔ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ (n : ℕ) (c : 𝕜), ((fun u ↦ c • (T ^ n) u) '' U ∩ V).Nonempty := Iff.rfl

private lemma supercyclicVectors_eq_universalPoints (T : X →L[𝕜] X) :
    {x : X | IsSupercyclicVector T x} =
      {x : X | IsUniversalPoint (fun p : ℕ × 𝕜 ↦ fun x ↦ p.2 • (T ^ p.1) x) x} := by
  ext x
  simp only [mem_ofPred_eq, isSupercyclicVector_iff, isUniversalPoint_iff]
  suffices {y : X | ∃ (c : 𝕜) (n : ℕ), y = c • (T ^ n) x} =
      range fun p : ℕ × 𝕜 ↦ p.2 • (T ^ p.1) x by rw [this]
  ext y
  exact ⟨fun ⟨c, n, h⟩ ↦ ⟨⟨n, c⟩, h.symm⟩, fun ⟨⟨n, c⟩, h⟩ ↦ ⟨c, n, h.symm⟩⟩

/-- On a second-countable topological module $X$ with continuous scalar multiplications, the set of
supercyclic vectors of $T : X \to_L[\mathbb{K}] X$ is a $G_\delta$ subset of $X$. -/
public theorem isGδ_supercyclicVectors [ContinuousConstSMul 𝕜 X] [SecondCountableTopology X]
    (T : X →L[𝕜] X) : IsGδ {x : X | IsSupercyclicVector T x} := by
  rw [supercyclicVectors_eq_universalPoints T]
  exact isGδ_universalPoints fun p ↦ (T ^ p.1).continuous.const_smul p.2

/-- On a second-countable topological module $X$ with continuous scalar multiplications, if
$T : X \to_L[\mathbb{K}] X$ is projectively transitive, then `{x : X | IsSupercyclicVector T x}` is
residual in $X$. -/
public theorem IsProjectivelyTransitive.residual_supercyclicVectors [ContinuousConstSMul 𝕜 X]
    [SecondCountableTopology X] {T : X →L[𝕜] X} (hT : IsProjectivelyTransitive T) :
    {x : X | IsSupercyclicVector T x} ∈ residual X := by
  rw [supercyclicVectors_eq_universalPoints T]
  refine IsTopologicallyTransitiveFamily.residual_universalPoints
    (fun p ↦ (T ^ p.1).continuous.const_smul p.2) fun U V hU hUne hV hVne ↦ ?_
  obtain ⟨n, c, h⟩ := isProjectivelyTransitive_iff.mp hT U V hU hUne hV hVne
  exact ⟨⟨n, c⟩, h⟩

/-- On a second-countable Baire topological module $X$ with continuous scalar multiplications, if
$T : X \to_L[\mathbb{K}] X$ is projectively transitive, then `{x : X | IsSupercyclicVector T x}` is
dense in $X$. -/
public theorem IsProjectivelyTransitive.dense_supercyclicVectors [ContinuousConstSMul 𝕜 X]
    [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X} (hT : IsProjectivelyTransitive T) :
    Dense {x : X | IsSupercyclicVector T x} :=
  dense_of_mem_residual hT.residual_supercyclicVectors

/-- On a second-countable Baire topological module $X$ with continuous scalar multiplications, every
projectively transitive continuous linear operator $T : X \to_L[\mathbb{K}] X$ is supercyclic. -/
public theorem IsProjectivelyTransitive.isSupercyclic [ContinuousConstSMul 𝕜 X]
    [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X} (hT : IsProjectivelyTransitive T) :
    IsSupercyclic T :=
  have : Nonempty X := ⟨0⟩
  let ⟨x, hx⟩ := hT.dense_supercyclicVectors.nonempty
  isSupercyclic_iff.mpr ⟨x, hx⟩

end SupercyclicityDefs

section BirkhoffSupercyclicity

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace X] [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]

include 𝕜 in
omit [T1Space X] in
private lemma nonempty_sdiff_zero_of_isOpen [Nontrivial X] {W : Set X} (hW : IsOpen W)
    (hWne : W.Nonempty) : (W \ {0}).Nonempty := by
  have : PerfectSpace X := perfectSpace_of_module 𝕜 X
  obtain ⟨w, hwW⟩ := hWne
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨z, ⟨hzW, _⟩, hz0⟩ := preperfect_iff_nhds.mp hW.preperfect 0 hwW W (hW.mem_nhds hwW)
    exact ⟨z, hzW, hz0⟩
  · exact ⟨w, hwW, hw0⟩

/-- On any $T_1$ topological vector space $X$ over a nontrivially normed field $\mathbb{K}$, a
vector $x \in X$ is supercyclic for $T : X \to_L[\mathbb{K}] X$ if and only if
$\{c \cdot (T^n)(x) \mid c \in \mathbb{K} \setminus \{0\},\; n \in \mathbb{N}\}$ is dense in $X$. -/
public theorem isSupercyclicVector_iff_ne_zero {T : X →L[𝕜] X} {x : X} :
    IsSupercyclicVector T x ↔ Dense {y : X | ∃ (c : 𝕜) (n : ℕ), c ≠ 0 ∧ c • (T ^ n) x = y} := by
  rw [isSupercyclicVector_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.mono ?_⟩
  · by_cases hnt : Nontrivial X
    · refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
      obtain ⟨_, ⟨hyU, hy0⟩, c, n, rfl⟩ := hx.inter_open_nonempty (U \ {0})
        (hU.sdiff isClosed_singleton) (nonempty_sdiff_zero_of_isOpen (𝕜 := 𝕜) hU hUne)
      exact ⟨c • (T ^ n) x, hyU, c, n, by rintro rfl; exact hy0 (by simp), rfl⟩
    · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
      exact dense_iff_inter_open.mpr fun U _ ⟨u, hu⟩ ↦
        ⟨u, hu, 1, 0, one_ne_zero, Subsingleton.elim _ _⟩
  · rintro _ ⟨c, n, _, rfl⟩
    exact ⟨c, n, rfl⟩

omit [T1Space X] in
private lemma interior_closure_span_singleton_eq_empty {w : X}
    (hw : closure (Submodule.span 𝕜 {w} : Set X) ≠ univ) :
    interior (closure (Submodule.span 𝕜 {w} : Set X)) = ∅ := by
  let L : Submodule 𝕜 X := (Submodule.span 𝕜 {w}).topologicalClosure
  have hL_coe : (L : Set X) = closure (Submodule.span 𝕜 {w} : Set X) :=
    Submodule.topologicalClosure_coe _
  rw [← hL_coe, eq_empty_iff_forall_notMem]
  intro y₀ hy₀
  have hy₀L : y₀ ∈ L := interior_subset hy₀
  have hpre : (fun z : X ↦ y₀ + z) ⁻¹' (L : Set X) ∈ 𝓝 (0 : X) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp hy₀)
  have hnhds0 : (L : Set X) ∈ 𝓝 (0 : X) := mem_of_superset hpre fun z hz ↦ by
    simpa using L.add_mem (L.smul_mem (-1) hy₀L) hz
  refine hw (hL_coe ▸ eq_univ_of_forall fun v ↦ ?_)
  have hball_nhds : (fun c : 𝕜 ↦ c • v) ⁻¹' (L : Set X) ∈ 𝓝 (0 : 𝕜) :=
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds (by simpa using hnhds0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hball_nhds
  obtain ⟨c, hc0, hcδ⟩ := NormedField.exists_norm_lt 𝕜 hδ
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp hc0.ne'
  have hcv : c • v ∈ L := hball (by simpa using hcδ)
  have hv_mem := L.smul_mem c⁻¹ hcv
  rwa [inv_smul_smul₀ hc_ne] at hv_mem

private lemma interior_biUnion_eq_empty_of_isClosed {Y : Type*} [TopologicalSpace Y] (s : Finset ℕ)
    {C : ℕ → Set Y} (hcl : ∀ k ∈ s, IsClosed (C k)) (hint : ∀ k ∈ s, interior (C k) = ∅) :
    IsClosed (⋃ k ∈ s, C k) ∧ interior (⋃ k ∈ s, C k) = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    obtain ⟨hcl_s, hint_s⟩ := ih (fun k hk ↦ hcl k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hint k (Finset.mem_insert_of_mem hk))
    have hcl_a : IsClosed (C a) := hcl a (Finset.mem_insert_self a s)
    have hint_a : interior (C a) = ∅ := hint a (Finset.mem_insert_self a s)
    have hu : (⋃ k ∈ insert a s, C k) = C a ∪ ⋃ k ∈ s, C k := by ext; simp
    rw [hu]
    refine ⟨hcl_a.union hcl_s, eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
    let W : Set Y := interior (C a ∪ ⋃ x ∈ s, C x)
    have hW_not : ¬ W ⊆ C a := fun hsub ↦ by
      have hy_a : y ∈ interior (C a) := interior_maximal hsub isOpen_interior hy
      rw [hint_a] at hy_a; exact hy_a
    obtain ⟨z, hzW, hza⟩ := not_subset.mp hW_not
    have hz_int : z ∈ interior (⋃ x ∈ s, C x) :=
      interior_maximal (by rintro u ⟨huW, hua⟩; exact (interior_subset huW).resolve_left hua)
        (isOpen_interior.sdiff hcl_a) ⟨hzW, hza⟩
    rw [hint_s] at hz_int; exact hz_int

/-- On any $T_1$ topological vector space $X$ over a nontrivially normed field $\mathbb{K}$, if
$T : X \to_L[\mathbb{K}] X$ admits a supercyclic vector $x$, then $T$ is projectively
transitive. -/
public theorem IsSupercyclicVector.isProjectivelyTransitive {T : X →L[𝕜] X} {x : X}
    (hx : IsSupercyclicVector T x) : IsProjectivelyTransitive T := by
  rw [isProjectivelyTransitive_iff]
  intro U V hU hUne hV hVne
  by_cases hw : ∃ w : X, closure (Submodule.span 𝕜 {w} : Set X) = univ
  · obtain ⟨w, hw⟩ := hw
    by_cases hnt : Nontrivial X
    · have hdense : Dense (Submodule.span 𝕜 {w} : Set X) := dense_iff_closure_eq.mpr hw
      obtain ⟨_, ⟨huU, hu0⟩, hu_span⟩ := hdense.inter_open_nonempty (U \ {0})
        (hU.sdiff isClosed_singleton) (nonempty_sdiff_zero_of_isOpen (𝕜 := 𝕜) hU hUne)
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu_span
      have hc₁ : c₁ ≠ 0 := by rintro rfl; exact hu0 (by simp)
      obtain ⟨_, hvV, hv_span⟩ := hdense.inter_open_nonempty V hV hVne
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
      refine ⟨0, c₂ * c₁⁻¹, c₂ • w, ⟨c₁ • w, huU, ?_⟩, hvV⟩
      dsimp only
      rw [pow_zero, one_apply_eq_self, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁, mul_one]
    · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
      obtain ⟨u, huU⟩ := hUne; obtain ⟨v, hvV⟩ := hVne
      exact ⟨0, 1, v, ⟨u, huU, Subsingleton.elim _ _⟩, hvV⟩
  · push Not at hw
    have hx' := isSupercyclicVector_iff_ne_zero.mp hx
    obtain ⟨_, huU, c₁, n₁, hc₁, rfl⟩ := hx'.inter_open_nonempty U hU hUne
    let C : ℕ → Set X := fun k ↦ closure (Submodule.span 𝕜 {(T ^ k) x} : Set X)
    obtain ⟨hF_cl, hF_int⟩ := interior_biUnion_eq_empty_of_isClosed (Finset.range (n₁ + 1))
      (C := C) (fun _ _ ↦ isClosed_closure)
      (fun _ _ ↦ interior_closure_span_singleton_eq_empty (hw _))
    have hVF_ne : (V \ ⋃ k ∈ Finset.range (n₁ + 1), C k).Nonempty := by
      by_contra h_empty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h_empty
      obtain ⟨v, hvV⟩ := hVne
      have hv_int := interior_maximal h_empty hV hvV
      rw [hF_int] at hv_int; exact hv_int
    obtain ⟨_, ⟨hvV, hvF⟩, c₂, n₂, _, rfl⟩ := hx'.inter_open_nonempty _ (hV.sdiff hF_cl) hVF_ne
    have hlt : n₁ < n₂ := by
      by_contra hle
      refine hvF (mem_biUnion (Finset.mem_range.mpr (by omega : n₂ < n₁ + 1)) ?_)
      exact subset_closure (Submodule.mem_span_singleton.mpr ⟨c₂, rfl⟩)
    refine ⟨n₂ - n₁, c₂ * c₁⁻¹, c₂ • (T ^ n₂) x, ⟨c₁ • (T ^ n₁) x, huU, ?_⟩, hvV⟩
    dsimp only
    have hpow : (T ^ (n₂ - n₁)) ((T ^ n₁) x) = (T ^ n₂) x := by
      rw [clm_pow_apply_eq_iterate, clm_pow_apply_eq_iterate, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hlt.le, ← clm_pow_apply_eq_iterate]
    rw [map_smul, hpow, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁, mul_one]

/-- On any $T_1$ topological vector space $X$ over a nontrivially normed field $\mathbb{K}$, every
supercyclic continuous linear operator $T : X \to_L[\mathbb{K}] X$ is projectively transitive. -/
public theorem IsSupercyclic.isProjectivelyTransitive {T : X →L[𝕜] X} (hT : IsSupercyclic T) :
    IsProjectivelyTransitive T :=
  let ⟨_, hx⟩ := isSupercyclic_iff.mp hT
  hx.isProjectivelyTransitive

/-- Birkhoff's supercyclicity theorem on a second-countable Baire $T_1$ topological vector space
over a nontrivially normed field $\mathbb{K}$: $T : X \to_L[\mathbb{K}] X$ is supercyclic if and
only if $T$ is projectively transitive. -/
public theorem isSupercyclic_iff_isProjectivelyTransitive [SecondCountableTopology X]
    [BaireSpace X] (T : X →L[𝕜] X) : IsSupercyclic T ↔ IsProjectivelyTransitive T :=
  ⟨IsSupercyclic.isProjectivelyTransitive, IsProjectivelyTransitive.isSupercyclic⟩

end BirkhoffSupercyclicity

/-! ### Section 2: Supercyclicity Criterion and GS-Supercyclicity Criterion -/

section SupercyclicityCriterion

variable {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ over a division ring $\mathbb{K}$
satisfies the Supercyclicity Criterion if there exist dense subsets $X_0, Y_0 \subseteq X$, a
strictly increasing sequence $n_k \in \mathbb{N}$, nonzero scalars $c_k \in \mathbb{K}$, and maps
$S_k : Y_0 \to X$ with $c_k (T^{n_k})(x) \to 0$ on $X_0$, $c_k^{-1} S_k(y) \to 0$ on $Y_0$, and
$(T^{n_k})(S_k(y)) \to y$ on $Y_0$. -/
def SatisfiesSupercyclicityCriterion (T : X →L[𝕜] X) : Prop :=
  ∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (c : ℕ → 𝕜) (S : ℕ → Y₀ → X),
    Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧ (∀ k, c k ≠ 0) ∧
      (∀ x ∈ X₀, Tendsto (fun k ↦ c k • (T ^ n k) x) atTop (𝓝 0)) ∧
      (∀ y : Y₀, Tendsto (fun k ↦ (c k)⁻¹ • S k y) atTop (𝓝 0)) ∧
      (∀ y : Y₀, Tendsto (fun k ↦ (T ^ n k) (S k y)) atTop (𝓝 (y : X)))

/-- Definitional equality for `Dynamics.SatisfiesSupercyclicityCriterion`. -/
lemma satisfiesSupercyclicityCriterion_def (T : X →L[𝕜] X) :
    SatisfiesSupercyclicityCriterion T =
      (∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (c : ℕ → 𝕜) (S : ℕ → Y₀ → X),
        Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧ (∀ k, c k ≠ 0) ∧
          (∀ x ∈ X₀, Tendsto (fun k ↦ c k • (T ^ n k) x) atTop (𝓝 0)) ∧
          (∀ y : Y₀, Tendsto (fun k ↦ (c k)⁻¹ • S k y) atTop (𝓝 0)) ∧
          (∀ y : Y₀, Tendsto (fun k ↦ (T ^ n k) (S k y)) atTop (𝓝 (y : X)))) := rfl

/-- Equivalence characterizing `Dynamics.SatisfiesSupercyclicityCriterion`. -/
@[simp, grind =]
lemma satisfiesSupercyclicityCriterion_iff {T : X →L[𝕜] X} :
    SatisfiesSupercyclicityCriterion T ↔
      ∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (c : ℕ → 𝕜) (S : ℕ → Y₀ → X),
        Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧ (∀ k, c k ≠ 0) ∧
          (∀ x ∈ X₀, Tendsto (fun k ↦ c k • (T ^ n k) x) atTop (𝓝 0)) ∧
          (∀ y : Y₀, Tendsto (fun k ↦ (c k)⁻¹ • S k y) atTop (𝓝 0)) ∧
          (∀ y : Y₀, Tendsto (fun k ↦ (T ^ n k) (S k y)) atTop (𝓝 (y : X))) :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ over a division ring $\mathbb{K}$
satisfies the Gethner--Shapiro-type Supercyclicity Criterion if there exist dense subsets
$X_0, Y_0 \subseteq X$, a strictly increasing sequence $n_k \in \mathbb{N}$, nonzero scalars
$c_k \in \mathbb{K}$, and a map $S : Y_0 \to Y_0$ with $T(S(y)) = y$ such that
$c_k (T^{n_k})(x) \to 0$ on $X_0$ and $c_k^{-1} (S^{[n_k]}(y)) \to 0$ on $Y_0$. -/
def SatisfiesGSSupercyclicityCriterion (T : X →L[𝕜] X) : Prop :=
  ∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (c : ℕ → 𝕜) (S : Y₀ → Y₀),
    Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧ (∀ k, c k ≠ 0) ∧
      (∀ x ∈ X₀, Tendsto (fun k ↦ c k • (T ^ n k) x) atTop (𝓝 0)) ∧
      (∀ y : Y₀, Tendsto (fun k ↦ (c k)⁻¹ • ((S^[n k] y) : X)) atTop (𝓝 0)) ∧
      (∀ y : Y₀, T (S y) = y)

/-- Definitional equality for `Dynamics.SatisfiesGSSupercyclicityCriterion`. -/
lemma satisfiesGSSupercyclicityCriterion_def (T : X →L[𝕜] X) :
    SatisfiesGSSupercyclicityCriterion T =
      (∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (c : ℕ → 𝕜) (S : Y₀ → Y₀),
        Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧ (∀ k, c k ≠ 0) ∧
          (∀ x ∈ X₀, Tendsto (fun k ↦ c k • (T ^ n k) x) atTop (𝓝 0)) ∧
          (∀ y : Y₀, Tendsto (fun k ↦ (c k)⁻¹ • ((S^[n k] y) : X)) atTop (𝓝 0)) ∧
          (∀ y : Y₀, T (S y) = y)) := rfl

/-- Equivalence characterizing `Dynamics.SatisfiesGSSupercyclicityCriterion`. -/
@[simp, grind =]
lemma satisfiesGSSupercyclicityCriterion_iff {T : X →L[𝕜] X} :
    SatisfiesGSSupercyclicityCriterion T ↔
      ∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (c : ℕ → 𝕜) (S : Y₀ → Y₀),
        Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧ (∀ k, c k ≠ 0) ∧
          (∀ x ∈ X₀, Tendsto (fun k ↦ c k • (T ^ n k) x) atTop (𝓝 0)) ∧
          (∀ y : Y₀, Tendsto (fun k ↦ (c k)⁻¹ • ((S^[n k] y) : X)) atTop (𝓝 0)) ∧
          (∀ y : Y₀, T (S y) = y) := Iff.rfl

/-- Every operator satisfying the Gethner--Shapiro-type Supercyclicity Criterion satisfies the
Supercyclicity Criterion via $S_k(y) := S^{[n_k]}(y)$. -/
theorem SatisfiesGSSupercyclicityCriterion.satisfiesSupercyclicityCriterion {T : X →L[𝕜] X}
    (h : SatisfiesGSSupercyclicityCriterion T) : SatisfiesSupercyclicityCriterion T := by
  obtain ⟨X₀, Y₀, n, c, S, hX₀, hY₀, hn, hc, hT0, hS0, hTS⟩ :=
    satisfiesGSSupercyclicityCriterion_iff.mp h
  have hpow_iter : ∀ (m : ℕ) (y : Y₀), (T ^ m) ((S^[m] y) : X) = (y : X) := by
    intro m; induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, Function.iterate_succ_apply',
        hTS (S^[m] y), ← clm_pow_apply_eq_iterate]
      exact ih y
  exact satisfiesSupercyclicityCriterion_iff.mpr
    ⟨X₀, Y₀, n, c, fun k y ↦ (S^[n k] y : X), hX₀, hY₀, hn, hc, hT0, hS0, fun y ↦
      tendsto_const_nhds.congr fun k ↦ (hpow_iter (n k) y).symm⟩

/-- Every operator over a division ring $\mathbb{K}$ satisfying the Hypercyclicity Criterion
satisfies the Supercyclicity Criterion with constant unit scalars $c_k = 1$. -/
theorem SatisfiesHypercyclicityCriterion.satisfiesSupercyclicityCriterion {T : X →L[𝕜] X}
    (h : SatisfiesHypercyclicityCriterion T) : SatisfiesSupercyclicityCriterion T := by
  obtain ⟨X₀, Y₀, n, S, hX₀, hY₀, hn, hT0, hS0, hTS⟩ := satisfiesHypercyclicityCriterion_iff.mp h
  exact satisfiesSupercyclicityCriterion_iff.mpr ⟨X₀, Y₀, n, fun _ ↦ 1, S, hX₀, hY₀, hn,
    fun _ ↦ one_ne_zero, fun x hx ↦ (hT0 x hx).congr fun _ ↦ (one_smul 𝕜 _).symm,
    fun y ↦ (hS0 y).congr fun _ ↦ by simp, hTS⟩

/-- Every operator over a division ring $\mathbb{K}$ satisfying the Gethner--Shapiro Criterion
satisfies the Gethner--Shapiro-type Supercyclicity Criterion with constant unit scalars
$c_k = 1$. -/
theorem SatisfiesGethnerShapiroCriterion.satisfiesGSSupercyclicityCriterion {T : X →L[𝕜] X}
    (h : SatisfiesGethnerShapiroCriterion T) : SatisfiesGSSupercyclicityCriterion T := by
  obtain ⟨X₀, Y₀, n, S, hX₀, hY₀, hn, hT0, hS0, hTS⟩ := satisfiesGethnerShapiroCriterion_iff.mp h
  exact satisfiesGSSupercyclicityCriterion_iff.mpr ⟨X₀, Y₀, n, fun _ ↦ 1, S, hX₀, hY₀, hn,
    fun _ ↦ one_ne_zero, fun x hx ↦ (hT0 x hx).congr fun _ ↦ (one_smul 𝕜 _).symm,
    fun y ↦ (hS0 y).congr fun _ ↦ by simp, hTS⟩

private lemma isTopologicallyTransitiveFamily_of_supercyclicityCriterion_data [ContinuousAdd X]
    {T : X →L[𝕜] X} {X₀ Y₀ : Set X} {n : ℕ → ℕ} {c : ℕ → 𝕜} {S : ℕ → Y₀ → X}
    (hX₀ : Dense X₀) (hY₀ : Dense Y₀) (hc : ∀ k, c k ≠ 0)
    (hT0 : ∀ x ∈ X₀, Tendsto (fun k ↦ c k • (T ^ n k) x) atTop (𝓝 0))
    (hS0 : ∀ y : Y₀, Tendsto (fun k ↦ (c k)⁻¹ • S k y) atTop (𝓝 0))
    (hTS : ∀ y : Y₀, Tendsto (fun k ↦ (T ^ n k) (S k y)) atTop (𝓝 (y : X))) :
    IsTopologicallyTransitiveFamily (fun k : ℕ ↦ fun u : X ↦ c k • (T ^ n k) u) := by
  intro U V hU hUne hV hVne
  obtain ⟨x, hxU, hxX₀⟩ := hX₀.inter_open_nonempty U hU hUne
  obtain ⟨y₀, hyV, hyY₀⟩ := hY₀.inter_open_nonempty V hV hVne
  let y : Y₀ := ⟨y₀, hyY₀⟩
  have hlimU : Tendsto (fun k ↦ x + (c k)⁻¹ • S k y) atTop (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hS0 y)
  have hlimV : Tendsto (fun k ↦ c k • (T ^ n k) (x + (c k)⁻¹ • S k y)) atTop (𝓝 y₀) := by
    refine ((by simpa only [zero_add] using (hT0 x hxX₀).add (hTS y)) :
      Tendsto (fun k ↦ c k • (T ^ n k) x + (T ^ n k) (S k y)) _ _).congr fun k ↦ ?_
    rw [map_add, map_smul, smul_add, smul_inv_smul₀ (hc k)]
  obtain ⟨k, hkU, hkV⟩ :=
    ((hlimU.eventually (hU.mem_nhds hxU)).and (hlimV.eventually (hV.mem_nhds hyV))).exists
  exact ⟨k, c k • (T ^ n k) (x + (c k)⁻¹ • S k y), ⟨x + (c k)⁻¹ • S k y, hkU, rfl⟩, hkV⟩

/-- Any continuous linear operator $T : X \to_L[\mathbb{K}] X$ satisfying the Supercyclicity
Criterion on a topological module with continuous addition is projectively transitive. -/
theorem SatisfiesSupercyclicityCriterion.isProjectivelyTransitive [ContinuousAdd X] {T : X →L[𝕜] X}
    (h : SatisfiesSupercyclicityCriterion T) : IsProjectivelyTransitive T := by
  obtain ⟨X₀, Y₀, n, c, S, hX₀, hY₀, _, hc, hT0, hS0, hTS⟩ :=
    satisfiesSupercyclicityCriterion_iff.mp h
  rw [isProjectivelyTransitive_iff]
  intro U V hU hUne hV hVne
  obtain ⟨k, hk⟩ := isTopologicallyTransitiveFamily_of_supercyclicityCriterion_data
    hX₀ hY₀ hc hT0 hS0 hTS U V hU hUne hV hVne
  exact ⟨n k, c k, hk⟩

/-- Any continuous linear operator $T : X \to_L[\mathbb{K}] X$ satisfying the Supercyclicity
Criterion on a second-countable Baire topological module with continuous addition and continuous
scalar multiplications is supercyclic. -/
theorem SatisfiesSupercyclicityCriterion.isSupercyclic [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X}
    (h : SatisfiesSupercyclicityCriterion T) : IsSupercyclic T :=
  h.isProjectivelyTransitive.isSupercyclic

/-- Any continuous linear operator $T : X \to_L[\mathbb{K}] X$ satisfying the Gethner--Shapiro-type
Supercyclicity Criterion on a second-countable Baire topological module with continuous addition
and continuous scalar multiplications is supercyclic. -/
theorem SatisfiesGSSupercyclicityCriterion.isSupercyclic [ContinuousAdd X]
    [ContinuousConstSMul 𝕜 X] [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X}
    (h : SatisfiesGSSupercyclicityCriterion T) : IsSupercyclic T :=
  h.satisfiesSupercyclicityCriterion.isSupercyclic

/-- Every continuous linear operator $T : X \to_L[\mathbb{K}] X$ satisfying the Supercyclicity
Criterion has dense range. -/
theorem SatisfiesSupercyclicityCriterion.denseRange {T : X →L[𝕜] X}
    (h : SatisfiesSupercyclicityCriterion T) : DenseRange T := by
  obtain ⟨_, Y₀, n, _, S, _, hY₀, hn, _, _, _, hTS⟩ := satisfiesSupercyclicityCriterion_iff.mp h
  have hsub : Y₀ ⊆ closure (range T) := fun y hy ↦ by
    have hlim : Tendsto (fun k : ℕ ↦ (T ^ n (k + 1)) (S (k + 1) ⟨y, hy⟩)) atTop (𝓝 y) :=
      (hTS ⟨y, hy⟩).comp (tendsto_add_atTop_nat 1)
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have hpos : 1 ≤ n (k + 1) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hn k.zero_lt_succ))
    exact ⟨(T ^ (n (k + 1) - 1)) (S (k + 1) ⟨y, hy⟩),
      by rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hpos]⟩
  have hcl : closure Y₀ ⊆ closure (closure (range T)) := closure_mono hsub
  rw [hY₀.closure_eq, closure_closure] at hcl
  exact dense_iff_closure_eq.mpr (eq_univ_of_univ_subset hcl)

end SupercyclicityCriterion

section GSSupercyclicityEquivalence

/-- On a nontrivial finite-dimensional Hausdorff complex topological vector space $X$ with
continuous addition and continuous scalar multiplication, no continuous linear operator
$T : X \to_L[\mathbb{C}] X$ satisfies `Dynamics.SatisfiesSupercyclicityCriterion`. -/
theorem not_satisfiesSupercyclicityCriterion_of_finiteDimensional {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [T2Space X] [ContinuousAdd X] [ContinuousSMul ℂ X]
    [FiniteDimensional ℂ X] [Nontrivial X] (T : X →L[ℂ] X) :
    ¬ SatisfiesSupercyclicityCriterion T := by
  have : ContinuousNeg X := ⟨(continuous_const_smul (-1 : ℂ)).congr fun z ↦ neg_one_smul ℂ z⟩
  have : IsTopologicalAddGroup X := {}
  rintro ⟨X₀, Y₀, n, c, S, hX₀, hY₀, _, hc, hT0, hS0, hTS⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Module.Dual.transpose T.toLinearMap)
  obtain ⟨φ, hφ⟩ := hμ.exists_hasEigenvector
  have hφ_cont : Continuous φ := φ.continuous_of_finiteDimensional
  have hφT : ∀ (m : ℕ) (z : X), φ ((T ^ m) z) = μ ^ m * φ z := fun m ↦ by
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      have h1 : φ (T z) = μ * φ z := by
        simpa only [Module.Dual.transpose_apply, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, LinearMap.smul_apply, smul_eq_mul] using
          LinearMap.congr_fun hφ.apply_eq_smul z
      rw [pow_succ, mul_apply_eq_comp, ih, h1, ← mul_assoc, pow_succ]
  have hopen : IsOpen (φ ⁻¹' ({0}ᶜ : Set ℂ)) := isOpen_compl_singleton.preimage hφ_cont
  have hne : (φ ⁻¹' ({0}ᶜ : Set ℂ)).Nonempty := by
    by_contra hempty; apply hφ.2; ext z; by_contra hz; exact hempty ⟨z, hz⟩
  obtain ⟨x, hx_ne, hxD⟩ := hX₀.inter_open_nonempty _ hopen hne
  obtain ⟨y, hy_ne, hyD⟩ := hY₀.inter_open_nonempty _ hopen hne
  have hc_lim : Tendsto (fun k ↦ c k * μ ^ n k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (c k * μ ^ n k) * φ x) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero, map_smul, smul_eq_mul, hφT, mul_assoc] using
        (hφ_cont.tendsto 0).comp (hT0 x hxD)
    simpa only [zero_mul] using (h1.mul_const (φ x)⁻¹).congr fun k ↦
      mul_inv_cancel_right₀ (hx_ne : φ x ≠ 0) _
  have hS_lim : Tendsto (fun k ↦ (c k)⁻¹ * φ (S k ⟨y, hyD⟩)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, map_smul, smul_eq_mul] using
      (hφ_cont.tendsto 0).comp (hS0 ⟨y, hyD⟩)
  have hprod0 : Tendsto (fun k ↦ μ ^ n k * φ (S k ⟨y, hyD⟩)) atTop (𝓝 0) := by
    refine (by simpa only [zero_mul] using hc_lim.mul hS_lim :
      Tendsto (fun k ↦ (c k * μ ^ n k) * ((c k)⁻¹ * φ (S k ⟨y, hyD⟩))) _ _).congr fun k ↦ ?_
    calc (c k * μ ^ n k) * ((c k)⁻¹ * φ (S k ⟨y, hyD⟩))
      _ = (c k * (c k)⁻¹) * (μ ^ n k * φ (S k ⟨y, hyD⟩)) := by ring
      _ = μ ^ n k * φ (S k ⟨y, hyD⟩) := by rw [mul_inv_cancel₀ (hc k), one_mul]
  have hprody : Tendsto (fun k ↦ μ ^ n k * φ (S k ⟨y, hyD⟩)) atTop (𝓝 (φ y)) :=
    ((hφ_cont.tendsto y).comp (hTS ⟨y, hyD⟩)).congr fun k ↦ hφT (n k) (S k ⟨y, hyD⟩)
  exact (hy_ne : φ y ≠ 0) (tendsto_nhds_unique hprody hprod0)

private lemma denseRange_eval_inverseLimitSubmodule {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [T2Space X]
    [(uniformity X).IsCountablyGenerated] [CompleteSpace X] {T : X →L[𝕜] X} (hT : DenseRange T)
    (m : ℕ) : DenseRange (fun u : inverseLimitSubmodule T ↦ u.1 m) := by
  refine (dense_eval_zero_inverseLimitSubmodule hT).mono ?_; rintro _ ⟨w, rfl⟩
  refine ⟨((inverseLimitEquiv T).toContinuousLinearMap ^ m) w, ?_⟩
  change (((inverseLimitEquiv T).toContinuousLinearMap ^ m) w : ℕ → X) m = w.1 0
  rw [inverseLimitEquiv_pow_apply_coe]
  simpa only [Nat.zero_add] using pow_apply_of_mem_inverseLimitSubmodule w.2 m 0

section InfiniteDimensionalHelpers

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [T2Space X]

private lemma isTopologicallyTransitiveFamily_smul_inverseLimitEquiv_pow [ContinuousSMul ℂ X]
    [(uniformity X).IsCountablyGenerated] [CompleteSpace X] {T : X →L[ℂ] X} {n : ℕ → ℕ}
    {c : ℕ → ℂ} (hT_dense : DenseRange T)
    (hT_trans : IsTopologicallyTransitiveFamily (fun k : ℕ ↦ ⇑(c k • (T ^ n k)))) :
    IsTopologicallyTransitiveFamily
      (fun k : ℕ ↦ ⇑(c k • ((inverseLimitEquiv T).toContinuousLinearMap ^ n k))) := by
  let 𝒳 := inverseLimitSubmodule T; let 𝒯 := (inverseLimitEquiv T).toContinuousLinearMap
  intro 𝒰₀ 𝒱₀ h𝒰₀ ⟨x, hx₀⟩ h𝒱₀ ⟨y, hy₀⟩
  obtain ⟨U_pi, hU_pi, rfl⟩ := isOpen_induced_iff.mp h𝒰₀
  obtain ⟨V_pi, hV_pi, rfl⟩ := isOpen_induced_iff.mp h𝒱₀
  obtain ⟨I_U, U_c, hU_c, hU_sub⟩ := isOpen_pi_iff.mp hU_pi x.1 hx₀
  obtain ⟨I_V, V_c, hV_c, hV_sub⟩ := isOpen_pi_iff.mp hV_pi y.1 hy₀
  classical
  let N : ℕ := (I_U ∪ I_V).sup id
  have hle_U : ∀ i ∈ I_U, i ≤ N := fun i hi ↦ Finset.le_sup (f := id) (Finset.mem_union_left _ hi)
  have hle_V : ∀ i ∈ I_V, i ≤ N := fun i hi ↦ Finset.le_sup (f := id) (Finset.mem_union_right _ hi)
  let U_N' : Set X := ⋂ i ∈ I_U, ⇑(T ^ (N - i)) ⁻¹' U_c i
  let V_N' : Set X := ⋂ i ∈ I_V, ⇑(T ^ (N - i)) ⁻¹' V_c i
  have hUN'_open : IsOpen U_N' := isOpen_biInter_finset fun i hi ↦
    (hU_c i hi).1.preimage (T ^ (N - i)).continuous
  have hVN'_open : IsOpen V_N' := isOpen_biInter_finset fun i hi ↦
    (hV_c i hi).1.preimage (T ^ (N - i)).continuous
  have hUN'_ne : U_N'.Nonempty := ⟨x.1 N, mem_biInter fun i hi ↦ by
    have hpow := pow_apply_of_mem_inverseLimitSubmodule x.2 (N - i) i
    rw [Nat.add_sub_of_le (hle_U i hi)] at hpow
    simpa only [mem_preimage, hpow] using (hU_c i hi).2⟩
  have hVN'_ne : V_N'.Nonempty := ⟨y.1 N, mem_biInter fun i hi ↦ by
    have hpow := pow_apply_of_mem_inverseLimitSubmodule y.2 (N - i) i
    rw [Nat.add_sub_of_le (hle_V i hi)] at hpow
    simpa only [mem_preimage, hpow] using (hV_c i hi).2⟩
  obtain ⟨k, hk_ne⟩ := (isTopologicallyTransitiveFamily_iff_preimage.mp hT_trans) U_N' V_N'
    hUN'_open hUN'_ne hVN'_open hVN'_ne
  obtain ⟨_, hw0_mem, w, rfl⟩ :=
    (dense_eval_zero_inverseLimitSubmodule hT_dense).inter_open_nonempty
      (U_N' ∩ ⇑(c k • (T ^ n k)) ⁻¹' V_N')
      (hUN'_open.inter (hVN'_open.preimage (c k • (T ^ n k)).continuous)) hk_ne
  let u_fun : ℕ → X := fun j ↦ if j ≤ N then (T ^ (N - j)) (w.1 0) else w.1 (j - N)
  have hu_mem : u_fun ∈ inverseLimitSubmodule T := fun j ↦ by
    by_cases hj1 : j + 1 ≤ N
    · have hj : j ≤ N := by omega
      have hsub : N - j = (N - (j + 1)) + 1 := by omega
      simp only [u_fun, hj1, hj, ↓reduceIte, hsub, pow_succ', mul_apply_eq_comp]
    · by_cases hj : j ≤ N
      · have hjN : j = N := by omega
        subst hjN; simpa only [u_fun, hj1, le_rfl, ↓reduceIte, Nat.add_sub_cancel_left,
          Nat.sub_self, pow_zero, one_apply_eq_self] using w.2 0
      · have hsub : j + 1 - N = (j - N) + 1 := by omega
        simpa only [u_fun, hj1, hj, ↓reduceIte, hsub] using w.2 (j - N)
  let u : 𝒳 := ⟨u_fun, hu_mem⟩
  have huU : u ∈ Subtype.val ⁻¹' U_pi := hU_sub fun i hi ↦ by
    change u_fun i ∈ U_c i
    simpa only [u_fun, hle_U i hi, ↓reduceIte, mem_preimage] using mem_iInter₂.mp hw0_mem.1 i hi
  have huV : (c k • (𝒯 ^ n k)) u ∈ Subtype.val ⁻¹' V_pi := hV_sub fun i hi ↦ by
    have hcomm : c k • (T ^ n k) ((T ^ (N - i)) (w.1 0)) =
        (T ^ (N - i)) ((c k • (T ^ n k)) (w.1 0)) := by
      rw [smul_apply, map_smul, ← mul_apply_eq_comp, ← pow_add, Nat.add_comm, pow_add,
        mul_apply_eq_comp]
    rw [smul_apply, Submodule.coe_smul, Pi.smul_apply]
    dsimp only [𝒯]; rw [inverseLimitEquiv_pow_apply_coe]
    change c k • (T ^ n k) (u_fun i) ∈ V_c i
    simpa only [u_fun, hle_V i hi, ↓reduceIte, hcomm, mem_preimage] using
      mem_iInter₂.mp hw0_mem.2 i hi
  exact ⟨k, (c k • (𝒯 ^ n k)) u, ⟨u, huU, rfl⟩, huV⟩

private lemma injective_smul_universal_backwardOrbit [ContinuousSMul ℂ X] [Nontrivial X]
    (hinf : ¬ FiniteDimensional ℂ X) {T : X →L[ℂ] X} {n : ℕ → ℕ} {c : ℕ → ℂ}
    {y : inverseLimitSubmodule T}
    (hdense : ∀ m : ℕ, Dense (range fun k : ℕ ↦ c k • (T ^ n k) (y.1 m))) :
    (∀ m : ℕ, y.1 m ≠ 0) ∧ Function.Injective (fun p : ℂˣ × ℕ ↦ (p.1 : ℂ) • y.1 p.2) := by
  classical
  have hy_ne : ∀ m : ℕ, y.1 m ≠ 0 := fun m hm0 ↦ by
    have hsub : range (fun k : ℕ ↦ c k • (T ^ n k) (y.1 m)) ⊆ ({0} : Set X) := by
      rintro _ ⟨k, rfl⟩; simp [hm0]
    have hcl := closure_mono hsub
    rw [(hdense m).closure_eq, isClosed_singleton.closure_eq] at hcl
    obtain ⟨z, hz⟩ := exists_ne (0 : X)
    exact hz (hcl (mem_univ z))
  have hlt : ∀ {a₁ a₂ : ℂˣ} {m₁ m₂ : ℕ}, m₁ < m₂ → (a₁ : ℂ) • y.1 m₁ ≠ (a₂ : ℂ) • y.1 m₂ :=
      fun {a₁ a₂ m₁ m₂} hm heq ↦ by
    let d : ℕ := m₂ - m₁
    let μ : ℂ := (a₁ : ℂ)⁻¹ * (a₂ : ℂ)
    have hym₁ : y.1 m₁ = μ • y.1 m₂ := by
      simpa only [inv_smul_smul₀ a₁.ne_zero, smul_smul, μ] using congrArg ((a₁ : ℂ)⁻¹ • ·) heq
    have hfix : (T ^ d) (y.1 m₂) = μ • y.1 m₂ := by
      have hpow := pow_apply_of_mem_inverseLimitSubmodule y.2 d m₁
      rwa [Nat.add_sub_of_le hm.le, hym₁] at hpow
    have hmul : ∀ q : ℕ, (T ^ (d * q)) (y.1 m₂) = (μ ^ q) • y.1 m₂ := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, mul_apply_eq_comp, hfix, map_smul, ih, smul_smul, ← pow_succ']
    have hmod : ∀ r : ℕ, (T ^ r) (y.1 m₂) = (μ ^ (r / d)) • (T ^ (r % d)) (y.1 m₂) := fun r ↦ by
      conv_lhs => rw [← Nat.mod_add_div r d, pow_add, mul_apply_eq_comp, hmul, map_smul]
    let F : Finset X := (Finset.range d).image fun j : ℕ ↦ (T ^ j) (y.1 m₂)
    let W : Submodule ℂ X := Submodule.span ℂ (F : Set X)
    have hW_fin : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ F.finite_toSet
    have hsub : range (fun k : ℕ ↦ c k • (T ^ n k) (y.1 m₂)) ⊆ (W : Set X) := by
      rintro _ ⟨k, rfl⟩; dsimp only; rw [hmod (n k), smul_smul]
      exact W.smul_mem _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨n k % d, Finset.mem_range.mpr (Nat.mod_lt _ (Nat.sub_pos_of_lt hm)), rfl⟩)))
    have hcl := closure_mono hsub
    rw [(hdense m₂).closure_eq, W.isClosed_of_finiteDimensional.closure_eq] at hcl
    have hW_top : W = ⊤ := Submodule.coe_eq_univ.mp (eq_univ_of_univ_subset hcl)
    rw [hW_top] at hW_fin
    exact hinf (Module.Finite.equiv Submodule.topEquiv)
  refine ⟨hy_ne, fun ⟨a₁, m₁⟩ ⟨a₂, m₂⟩ heq ↦ ?_⟩
  dsimp only at heq
  rcases lt_trichotomy m₁ m₂ with h | rfl | h
  · exact absurd heq (hlt h)
  · have hsub0 : ((a₁ : ℂ) - (a₂ : ℂ)) • y.1 m₁ = 0 := by rw [sub_smul, heq, sub_self]
    have ha_eq : (a₁ : ℂ) = (a₂ : ℂ) :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right (hy_ne m₁))
    exact Prod.ext (Units.ext ha_eq) rfl
  · exact absurd heq.symm (hlt h)

/-- Equivalence of the Supercyclicity Criterion and the Gethner--Shapiro-type Supercyclicity
Criterion on a second-countable complete Hausdorff complex topological vector space $X$ with
countably generated uniformity. -/
theorem satisfiesSupercyclicityCriterion_iff_satisfiesGSSupercyclicityCriterion
    [ContinuousSMul ℂ X] [(uniformity X).IsCountablyGenerated] [CompleteSpace X]
    [SecondCountableTopology X] (T : X →L[ℂ] X) :
    SatisfiesSupercyclicityCriterion T ↔ SatisfiesGSSupercyclicityCriterion T := by
  refine ⟨fun h ↦ ?_, SatisfiesGSSupercyclicityCriterion.satisfiesSupercyclicityCriterion⟩
  by_cases hsub : Subsingleton X
  · exact ⟨univ, univ, id, fun _ ↦ 1, id, dense_univ, dense_univ, strictMono_id,
      fun _ ↦ one_ne_zero,
      fun _ _ ↦ tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  by_cases hfin : FiniteDimensional ℂ X
  · exact absurd h (not_satisfiesSupercyclicityCriterion_of_finiteDimensional T)
  classical
  have hT_dense : DenseRange T := h.denseRange
  obtain ⟨X₀, Y₀, n, c, S₀, hX₀, hY₀, hn, hc, hT0, hS0, hTS⟩ :=
    satisfiesSupercyclicityCriterion_iff.mp h
  let 𝒳 := inverseLimitSubmodule T
  let 𝒯 := (inverseLimitEquiv T).toContinuousLinearMap
  let ℬ := (inverseLimitEquiv T).symm.toContinuousLinearMap
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace 𝒳 :=
    (isClosed_inverseLimitSubmodule T).isCompletelyPseudoMetrizableSpace
  have : BaireSpace 𝒳 := BaireSpace.of_completelyPseudoMetrizable
  have h𝒯_trans : IsTopologicallyTransitiveFamily (fun k : ℕ ↦ ⇑(c k • (𝒯 ^ n k))) :=
    isTopologicallyTransitiveFamily_smul_inverseLimitEquiv_pow hT_dense
      (isTopologicallyTransitiveFamily_of_supercyclicityCriterion_data hX₀ hY₀ hc hT0 hS0 hTS)
  have hℬ𝒯_inv : ∀ (k : ℕ) (z : 𝒳), ((c k)⁻¹ • (ℬ ^ n k)) ((c k • (𝒯 ^ n k)) z) = z :=
      fun k z ↦ by
    have hpow : (ℬ ^ n k) ((𝒯 ^ n k) z) = z := by
      ext j; dsimp only [ℬ, 𝒯]
      rw [inverseLimitEquiv_symm_pow_apply_coe, inverseLimitEquiv_pow_apply_coe]
      exact pow_apply_of_mem_inverseLimitSubmodule z.2 (n k) j
    rw [smul_apply, smul_apply, map_smul, inv_smul_smul₀ (hc k), hpow]
  have hℬ_trans : IsTopologicallyTransitiveFamily (fun k : ℕ ↦ ⇑((c k)⁻¹ • (ℬ ^ n k))) :=
    fun U V hU hUne hV hVne ↦ by
      obtain ⟨k, _, ⟨z, hzV, rfl⟩, hzU⟩ := h𝒯_trans V U hV hVne hU hUne
      exact ⟨k, z, ⟨(c k • (𝒯 ^ n k)) z, hzU, hℬ𝒯_inv k z⟩, hzV⟩
  have : Nonempty 𝒳 := ⟨0⟩
  obtain ⟨y, hy𝒯, hyℬ⟩ := (dense_of_mem_residual (inter_mem
    (h𝒯_trans.residual_universalPoints fun k ↦ (c k • (𝒯 ^ n k)).continuous)
    (hℬ_trans.residual_universalPoints fun k ↦ ((c k)⁻¹ • (ℬ ^ n k)).continuous))).nonempty
  have hproj_cont : ∀ m : ℕ, Continuous (fun u : 𝒳 ↦ u.1 m) := fun m ↦
    (continuous_apply (A := fun _ : ℕ ↦ X) m).comp continuous_subtype_val
  have hproj_dense : ∀ m : ℕ, DenseRange (fun u : 𝒳 ↦ u.1 m) :=
    denseRange_eval_inverseLimitSubmodule hT_dense
  have hy𝒯_coord : ∀ m : ℕ, Dense (range fun k : ℕ ↦ c k • (T ^ n k) (y.1 m)) := fun m ↦ by
    have hd := (hproj_dense m).dense_image (hproj_cont m) hy𝒯; rw [← range_comp] at hd
    refine hd.mono ?_; rintro _ ⟨k, rfl⟩; refine ⟨k, ?_⟩
    simp only [Function.comp_apply, smul_apply, Submodule.coe_smul, Pi.smul_apply, 𝒯]
    rw [inverseLimitEquiv_pow_apply_coe]
  let ψ : ℂˣ × ℕ → X := fun p ↦ (p.1 : ℂ) • y.1 p.2
  obtain ⟨hy_ne, hψ_inj⟩ := injective_smul_universal_backwardOrbit hfin hy𝒯_coord
  let Y₀' : Set X := range ψ
  have hY₀'_dense : Dense Y₀' := by
    have hd := (hproj_dense 0).dense_image (hproj_cont 0) hyℬ; rw [← range_comp] at hd
    refine hd.mono ?_; rintro _ ⟨k, rfl⟩
    refine ⟨((Units.mk0 (c k) (hc k))⁻¹, n k), ?_⟩
    simp only [Function.comp_apply, smul_apply, Submodule.coe_smul, Pi.smul_apply, ℬ, ψ,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [inverseLimitEquiv_symm_pow_apply_coe, Nat.zero_add]
  let e : ℂˣ × ℕ ≃ Y₀' := Equiv.ofInjective ψ hψ_inj
  let S : Y₀' → Y₀' := fun z ↦ e ((e.symm z).1, (e.symm z).2 + 1)
  have hS_iter : ∀ (r : ℕ) (a : ℂˣ) (m : ℕ), S^[r] (e (a, m)) = e (a, m + r) := fun r ↦ by
    induction r with
    | zero => intro a m; simp
    | succ r ih => intro a m; simp [Function.iterate_succ_apply', ih, S, Nat.add_assoc]
  have hTS' : ∀ z : Y₀', T (S z) = z := fun z ↦ by
    have hez : (e (e.symm z) : X) = (z : X) := congrArg Subtype.val (e.apply_symm_apply z)
    change T ((e.symm z).1 • y.1 ((e.symm z).2 + 1)) = (z : X)
    rw [Units.smul_def, map_smul, y.2 (e.symm z).2]
    exact hez
  let b : ℕ → 𝒳 := fun k ↦ ((c k)⁻¹ • (ℬ ^ n k)) y
  have hb_ne_zero : ∀ k : ℕ, b k ≠ 0 := fun k hk0 ↦ by
    have h0 : (c k)⁻¹ • y.1 (n k) = 0 := by
      have hc0 := congrFun (congrArg Subtype.val hk0) 0
      simpa only [b, smul_apply, Submodule.coe_smul, Pi.smul_apply, ℬ,
        inverseLimitEquiv_symm_pow_apply_coe, Nat.zero_add, Submodule.coe_zero,
        Pi.zero_apply] using hc0
    exact hy_ne (n k) ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero (hc k)))
  obtain ⟨V_b, hVb_basis, hVb_anti⟩ := (𝓝 (0 : 𝒳)).exists_antitone_basis
  have hex_after : ∀ (k M : ℕ), ∃ j : ℕ, M < j ∧ b j ∈ V_b k := fun k M ↦ by
    let F : Finset 𝒳 := (Finset.range (M + 1)).image b
    have h0_notMem : (0 : 𝒳) ∉ (F : Set 𝒳) := fun h0F ↦ by
      obtain ⟨j, _, hj0⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h0F); exact hb_ne_zero j hj0
    obtain ⟨O, hO_sub, hO_open, h0O⟩ := mem_nhds_iff.mp (hVb_basis.mem_of_mem trivial)
    obtain ⟨_, ⟨hjO, hjF⟩, j, rfl⟩ := hyℬ.inter_open_nonempty _
      (hO_open.sdiff F.finite_toSet.isClosed) ⟨0, h0O, h0_notMem⟩
    refine ⟨j, ?_, hO_sub hjO⟩; by_contra hle
    exact hjF (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩))
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (hex_after 0 0).choose fun j m ↦ (hex_after (j + 1) m).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (hex_after (k + 1) (φ k)).choose_spec.1
  have hφ_mem : ∀ k : ℕ, b (φ k) ∈ V_b k := fun k ↦ by
    cases k with
    | zero => exact (hex_after 0 0).choose_spec.2
    | succ k => exact (hex_after (k + 1) (φ k)).choose_spec.2
  have hb_lim : Tendsto (fun k ↦ b (φ k)) atTop (𝓝 0) := hVb_basis.tendsto_right_iff.mpr fun i _ ↦
    eventually_atTop.mpr ⟨i, fun k hk ↦ hVb_anti hk (hφ_mem k)⟩
  refine ⟨X₀, Y₀', n ∘ φ, c ∘ φ, S, hX₀, hY₀'_dense, hn.comp hφ_mono, fun k ↦ hc (φ k),
    fun x hx ↦ (hT0 x hx).comp hφ_mono.tendsto_atTop, fun z ↦ ?_, hTS'⟩
  let a : ℂˣ := (e.symm z).1
  let m : ℕ := (e.symm z).2
  have hcoord : ∀ k : ℕ, ((c ∘ φ) k)⁻¹ • ((S^[(n ∘ φ) k] z) : X) =
      (a : ℂ) • (b (φ k)).1 m := fun k ↦ by
    have hz : S^[(n ∘ φ) k] z = e (a, m + n (φ k)) := by
      conv_lhs => rw [← e.apply_symm_apply z]
      exact hS_iter (n (φ k)) a m
    rw [hz]
    change (c (φ k))⁻¹ • ((a : ℂ) • y.1 (m + n (φ k))) = (a : ℂ) • (b (φ k)).1 m
    rw [smul_comm]
    simp only [b, smul_apply, Submodule.coe_smul, Pi.smul_apply, ℬ,
      inverseLimitEquiv_symm_pow_apply_coe]
  have hm_lim : Tendsto (fun k ↦ (b (φ k)).1 m) atTop (𝓝 0) :=
    ((hproj_cont m).tendsto (0 : 𝒳)).comp hb_lim
  have ham_lim : Tendsto (fun k ↦ (a : ℂ) • (b (φ k)).1 m) atTop (𝓝 0) := by
    simpa only [smul_zero] using hm_lim.const_smul (a : ℂ)
  exact ham_lim.congr fun k ↦ (hcoord k).symm

end InfiniteDimensionalHelpers

/-- Joint `[Nontrivial]` infinite-dimensional witness on $\mathbb{C}^{\mathbb{N}}$ realizing
`Dynamics.SatisfiesGSSupercyclicityCriterion`. -/
theorem exists_nontrivial_satisfiesGSSupercyclicityCriterion :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℂ X)
      (_ : UniformSpace X) (_ : IsUniformAddGroup X) (_ : ContinuousSMul ℂ X)
      (_ : T2Space X) (_ : (uniformity X).IsCountablyGenerated) (_ : CompleteSpace X)
      (_ : SecondCountableTopology X) (_ : ¬ FiniteDimensional ℂ X) (T : X →L[ℂ] X),
      SatisfiesGSSupercyclicityCriterion T := by
  obtain ⟨X, hnt, hadd, hmod, hunif, huag, hsmul, ht2, hcg, hcomp, hsc, hinf, T, hGS⟩ :=
    exists_nontrivial_satisfiesGethnerShapiroCriterion
  exact ⟨X, hnt, hadd, hmod, hunif, huag, hsmul, ht2, hcg, hcomp, hsc, hinf, T,
    hGS.satisfiesGSSupercyclicityCriterion⟩

end GSSupercyclicityEquivalence

end Dynamics
