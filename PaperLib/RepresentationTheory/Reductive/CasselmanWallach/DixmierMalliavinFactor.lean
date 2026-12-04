/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Reductive.CasselmanWallach.SmoothVectorAction
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup

import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin.Factorization
import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin.LieChart
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Dixmier–Malliavin Convolution Factorization and Smooth-Vector Action on Lie Groups

This module establishes the Dixmier–Malliavin smooth factorization theorem on real Lie groups
(Dixmier–Malliavin, *Bull. Sci. Math.* 102 (1978), Theorems 3.1 and 3.3; Wallach,
*Real Reductive Groups II*, Chapter 11) unconditionally under standard Lean axioms:

1. **Smooth compactly supported convolution factorization**: on every $d$-dimensional Hausdorff
   smooth real Lie group $G$ with Borel left Haar measure $\mu$, every $f \in C_c^\infty(G,
   \mathbb{C})$ factors as a finite sum of Haar convolutions
   $f = \sum_{i=1}^m \varphi_i \star_\mu \psi_i$ with $\varphi_i, \psi_i \in C_c^\infty(G,
   \mathbb{C})$ (`dixmierMalliavin_convolution_factor`), together with algebraic closure,
   unimodular $*$-convolution factorization, and sharpness against the zero measure and
   non-compactly supported smooth functions.
2. **Vector-valued Dixmier–Malliavin factorization (`C_c^\infty(G) · V^\infty = V^\infty`)**:
   for every jointly continuous complex Banach representation $\pi$ of $G$, every Lie smooth
   vector $v \in V^\infty$ is a finite sum $v = \sum_{i=1}^m \pi_\mu(\varphi_i) w_i$ with
   $\varphi_i \in C_c^\infty(G, \mathbb{C})$ and $w_i \in V^\infty$
   (`dixmierMalliavin_smoothVector_factor`), establishing the exact equalities
   `smoothCcActionSubmodule = lieSmoothVectorsSubmodule` and
   `gardingSubmodule = lieSmoothVectorsSubmodule`.
3. **Concrete Lie group realizations**: explicit smooth Euclidean real Lie structures, smooth
   convolution factorization, and $C_c^\infty(G) \cdot V^\infty = V^\infty$ on
   `Multiplicative ℝ`, `Circle` ($S^1$), `Matrix.unitaryGroup (Fin 1) ℂ` ($U(1)$), and
   `Matrix.SpecialLinearGroup (Fin 2) ℝ` ($SL_2(\mathbb{R})$).

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, MR517765, Zbl 0394.43004.
* N. R. Wallach, *Real Reductive Groups II*, Pure and Applied Mathematics 132-II, Academic Press,
  Boston, 1992, Chapter 11, ISBN 0-12-732961-7, MR1170566.
* W. Casselman, *Canonical extensions of Harish-Chandra modules to representations of $G$*,
  Canad. J. Math. 41 (1989), 385–438, MR1013462.
-/

public section

open Filter Manifold MeasureTheory Set TopologicalGroup Topology
open scoped BigOperators CompactlySupported ContDiff NNReal Pointwise

namespace PaperLib.RepresentationTheory.Reductive.CasselmanWallach

universe u v

/-! ### 1. Smooth Compactly Supported Functions and Convolution Factorization -/

section SmoothConvolutionFactor

variable {d : ℕ} {G : Type u} [TopologicalSpace G]

/-- The complex vector space $C_c^\infty(G, \mathbb{C})$ of smooth compactly supported functions
on a charted space `(G, cs)` modeled on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def smoothCcSubmodule (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) :
    Submodule ℂ (G → ℂ) where
  carrier := {f | IsSmoothCompactlySupported cs f}
  zero_mem' := isSmoothCompactlySupported_zero cs
  add_mem' hf₁ hf₂ := hf₁.add hf₂
  smul_mem' c _ hf := hf.const_smul c

/-- Membership in `smoothCcSubmodule` is `TopologicalGroup.IsSmoothCompactlySupported`. -/
theorem mem_smoothCcSubmodule (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) {f : G → ℂ} :
    f ∈ smoothCcSubmodule cs ↔ IsSmoothCompactlySupported cs f :=
  Iff.rfl

/-- Negation preserves smooth compactly supported functions. -/
theorem isSmoothCompactlySupported_neg {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) :
    IsSmoothCompactlySupported cs (-f) := by
  simpa using hf.const_smul (-1 : ℂ)

/-- Pointwise subtraction preserves smooth compactly supported functions. -/
theorem isSmoothCompactlySupported_sub {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    {f₁ f₂ : G → ℂ} (hf₁ : IsSmoothCompactlySupported cs f₁)
    (hf₂ : IsSmoothCompactlySupported cs f₂) :
    IsSmoothCompactlySupported cs (f₁ - f₂) :=
  sub_eq_add_neg f₁ f₂ ▸ hf₁.add (isSmoothCompactlySupported_neg hf₂)

/-- Predicate that $f : G \to \mathbb{C}$ is a finite sum of Haar convolutions
$\sum_{i=1}^m \varphi_i \star_\mu \psi_i$ with $\varphi_i, \psi_i \in C_c^\infty(G, \mathbb{C})$. -/
@[expose] def IsSmoothConvFactorizable [Group G] [IsTopologicalGroup G]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : G → ℂ) : Prop :=
  ∃ (m : ℕ) (φ ψ : Fin m → G → ℂ)
    (hφ : ∀ i : Fin m, IsSmoothCompactlySupported cs (φ i))
    (hψ : ∀ i : Fin m, IsSmoothCompactlySupported cs (ψ i)),
    ∀ x : G, f x = ∑ i : Fin m, MeasureTheory.haarConv μ (hφ i).toCc (hψ i).toCc x

/-- Characterization of `IsSmoothConvFactorizable`. -/
theorem isSmoothConvFactorizable_iff [Group G] [IsTopologicalGroup G]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : G → ℂ) :
    IsSmoothConvFactorizable cs μ f ↔
      ∃ (m : ℕ) (φ ψ : Fin m → G → ℂ)
        (hφ : ∀ i : Fin m, IsSmoothCompactlySupported cs (φ i))
        (hψ : ∀ i : Fin m, IsSmoothCompactlySupported cs (ψ i)),
        ∀ x : G, f x = ∑ i : Fin m, MeasureTheory.haarConv μ (hφ i).toCc (hψ i).toCc x :=
  Iff.rfl

/-- Zero is smooth convolution-factorizable ($m = 0$). -/
theorem isSmoothConvFactorizable_zero [Group G] [IsTopologicalGroup G]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] :
    IsSmoothConvFactorizable cs μ (0 : G → ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩

/-- Closure of `IsSmoothConvFactorizable` under pointwise addition. -/
theorem IsSmoothConvFactorizable.add [Group G] [IsTopologicalGroup G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {f₁ f₂ : G → ℂ}
    (hf₁ : IsSmoothConvFactorizable cs μ f₁) (hf₂ : IsSmoothConvFactorizable cs μ f₂) :
    IsSmoothConvFactorizable cs μ (f₁ + f₂) := by
  obtain ⟨m₁, φ₁, ψ₁, hφ₁, hψ₁, heq₁⟩ := hf₁
  obtain ⟨m₂, φ₂, ψ₂, hφ₂, hψ₂, heq₂⟩ := hf₂
  refine ⟨m₁ + m₂, Fin.addCases φ₁ φ₂, Fin.addCases ψ₁ ψ₂,
    fun i ↦ Fin.addCases
      (motive := fun j ↦ IsSmoothCompactlySupported cs (Fin.addCases φ₁ φ₂ j))
      (fun j ↦ by simpa using hφ₁ j) (fun j ↦ by simpa using hφ₂ j) i,
    fun i ↦ Fin.addCases
      (motive := fun j ↦ IsSmoothCompactlySupported cs (Fin.addCases ψ₁ ψ₂ j))
      (fun j ↦ by simpa using hψ₁ j) (fun j ↦ by simpa using hψ₂ j) i,
    fun x ↦ ?_⟩
  change f₁ x + f₂ x = _
  rw [heq₁ x, heq₂ x, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
  · congr 2 <;> ext <;> simp
  · congr 2 <;> ext <;> simp

/-- Closure of `IsSmoothConvFactorizable` under complex scalar multiplication. -/
theorem IsSmoothConvFactorizable.const_smul [Group G] [IsTopologicalGroup G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {f : G → ℂ}
    (hf : IsSmoothConvFactorizable cs μ f) (c : ℂ) :
    IsSmoothConvFactorizable cs μ (c • f) := by
  obtain ⟨m, φ, ψ, hφ, hψ, heq⟩ := hf
  refine ⟨m, fun i ↦ c • φ i, ψ, fun i ↦ (hφ i).const_smul c, hψ, fun x ↦ ?_⟩
  change c * f x = _
  rw [heq x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcc : ((hφ i).const_smul c).toCc = c • (hφ i).toCc :=
    CompactlySupportedContinuousMap.ext fun _ ↦ rfl
  rw [hcc, MeasureTheory.smul_haarConv]
  rfl

/-- Smooth compactly supported functions are closed under left translation on a Lie group. -/
theorem isSmoothCompactlySupported_translate_left [Group G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) (g : G) :
    IsSmoothCompactlySupported cs (fun x ↦ f (g⁻¹ * x)) := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hG
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  exact ⟨hf.1.comp (contMDiff_const.mul contMDiff_id),
    hf.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩

/-- Smooth compactly supported functions are closed under right translation on a Lie group. -/
theorem isSmoothCompactlySupported_translate_right [Group G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) (g : G) :
    IsSmoothCompactlySupported cs (fun x ↦ f (x * g⁻¹)) := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hG
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  exact ⟨hf.1.comp (contMDiff_id.mul contMDiff_const),
    hf.2.comp_homeomorph (Homeomorph.mulRight g⁻¹)⟩

/-- Smooth compactly supported functions are closed under `MeasureTheory.haarStar` on a
unimodular smooth real Lie group. -/
theorem isSmoothCompactlySupported_haarStar_of_unimodular [Group G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    (huni : let _ := hG.isTopologicalGroup
      have _ : LocallyCompactSpace G := by
        let _ := cs; exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
      MeasureTheory.IsUnimodularGroup G)
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) :
    IsSmoothCompactlySupported cs
      (let _ := hG.isTopologicalGroup
       have _ : LocallyCompactSpace G := by
         let _ := cs; exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
       (MeasureTheory.haarStar hf.toCc : G → ℂ)) := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hG
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : LocallyCompactSpace G :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have hstar_eq : (MeasureTheory.haarStar hf.toCc : G → ℂ) = fun x ↦ star (f x⁻¹) :=
    funext fun x ↦ huni.haarStar_apply hf.toCc x
  rw [hstar_eq]
  exact IsSmoothCompactlySupported.star
    ⟨hf.1.comp (contMDiff_inv (𝓡 d) ∞), hf.2.comp_homeomorph (Homeomorph.inv G)⟩

/-- **Dixmier–Malliavin Smooth Convolution Factorization Theorem** (Dixmier–Malliavin 1978,
Theorem 3.1): on every $d$-dimensional Hausdorff smooth real Lie group $G$ equipped with its Borel
$\sigma$-algebra and a left Haar measure $\mu$, every $f \in C_c^\infty(G, \mathbb{C})$ is a finite
sum of Haar convolutions $f = \sum_{i=1}^m \varphi_i \star_\mu \psi_i$ in $C_c(G, \mathbb{C})$
with $\varphi_i, \psi_i \in C_c^\infty(G, \mathbb{C})$. -/
theorem dixmierMalliavin_convolution_factor [Group G] [T2Space G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [let _ := hG.isTopologicalGroup; μ.IsHaarMeasure]
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) :
    ∃ (m : ℕ) (φ ψ : Fin m → G → ℂ)
      (hφ : ∀ i : Fin m, IsSmoothCompactlySupported cs (φ i))
      (hψ : ∀ i : Fin m, IsSmoothCompactlySupported cs (ψ i)),
      hf.toCc = ∑ i : Fin m,
        let _ := hG.isTopologicalGroup
        MeasureTheory.haarConv μ (hφ i).toCc (hψ i).toCc := by
  let _ := hG.isTopologicalGroup
  obtain ⟨m, φ, ψ, hφ, hψ, hfac⟩ := exists_smoothCompactlySupported_conv_factorization hG μ hf
  refine ⟨m, φ, ψ, hφ, hψ, ?_⟩
  ext x
  rw [IsSmoothCompactlySupported.toCc_apply, hfac x]
  have hsum : (∑ i : Fin m, MeasureTheory.haarConv μ (hφ i).toCc (hψ i).toCc) x =
      ∑ i : Fin m, MeasureTheory.haarConv μ (hφ i).toCc (hψ i).toCc x :=
    map_sum (AddMonoidHom.mk' (fun u : C_c(G, ℂ) ↦ u x) fun _ _ ↦ rfl) _ _
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [MeasureTheory.haarConv_apply]

/-- Pointwise form of `dixmierMalliavin_convolution_factor`: every $f \in C_c^\infty(G, \mathbb{C})$
satisfies `IsSmoothConvFactorizable cs μ f`. -/
theorem isSmoothConvFactorizable_of_isSmoothCompactlySupported [Group G] [T2Space G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [let _ := hG.isTopologicalGroup; μ.IsHaarMeasure]
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) :
    let _ := hG.isTopologicalGroup
    IsSmoothConvFactorizable cs μ f := by
  let _ := hG.isTopologicalGroup
  obtain ⟨m, φ, ψ, hφ, hψ, hcc⟩ := dixmierMalliavin_convolution_factor hG μ hf
  refine ⟨m, φ, ψ, hφ, hψ, fun x ↦ ?_⟩
  have hx := congrArg (fun u : C_c(G, ℂ) ↦ u x) hcc
  simpa [IsSmoothCompactlySupported.toCc_apply,
    map_sum (AddMonoidHom.mk' (fun u : C_c(G, ℂ) ↦ u x) fun _ _ ↦ rfl)] using hx

/-- Unimodular $*$-convolution form of `dixmierMalliavin_convolution_factor`: on every unimodular
Hausdorff smooth real Lie group, every $f \in C_c^\infty(G, \mathbb{C})$ factors as
$\sum_{i=1}^m \varphi_i^* \star_\mu \psi_i$ with $\varphi_i, \psi_i \in C_c^\infty(G, \mathbb{C})$.
-/
theorem dixmierMalliavin_star_convolution_factor_of_unimodular [Group G] [T2Space G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [let _ := hG.isTopologicalGroup; μ.IsHaarMeasure]
    (huni : let _ := hG.isTopologicalGroup
      have _ : LocallyCompactSpace G := by
        let _ := cs; exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
      MeasureTheory.IsUnimodularGroup G)
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) :
    let _ := hG.isTopologicalGroup
    have _ : LocallyCompactSpace G := by
      let _ := cs; exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
    ∃ (m : ℕ) (φ ψ : Fin m → G → ℂ)
      (hφ : ∀ i : Fin m, IsSmoothCompactlySupported cs (φ i))
      (hψ : ∀ i : Fin m, IsSmoothCompactlySupported cs (ψ i)),
      hf.toCc = ∑ i : Fin m,
        MeasureTheory.haarConv μ (MeasureTheory.haarStar (hφ i).toCc) (hψ i).toCc := by
  let _ := hG.isTopologicalGroup
  have _ : LocallyCompactSpace G := by
    let _ := cs; exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  obtain ⟨m, φ₀, ψ, hφ₀, hψ, hcc⟩ := dixmierMalliavin_convolution_factor hG μ hf
  refine ⟨m, fun i ↦ (MeasureTheory.haarStar (hφ₀ i).toCc : G → ℂ), ψ,
    fun i ↦ isSmoothCompactlySupported_haarStar_of_unimodular hG huni (hφ₀ i), hψ, ?_⟩
  rw [hcc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htoCc : (isSmoothCompactlySupported_haarStar_of_unimodular hG huni (hφ₀ i)).toCc =
      MeasureTheory.haarStar (hφ₀ i).toCc :=
    CompactlySupportedContinuousMap.ext fun _ ↦ rfl
  rw [htoCc, MeasureTheory.haarStar_haarStar]

/-- Sharpness for the Haar-measure hypothesis: with respect to the zero measure, no nonzero
function is smooth convolution-factorizable. -/
theorem not_isSmoothConvFactorizable_zero_measure [Group G] [IsTopologicalGroup G]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) [MeasurableSpace G] [OpensMeasurableSpace G]
    {f : G → ℂ} (hf : f ≠ 0) :
    ¬ IsSmoothConvFactorizable cs (0 : Measure G) f := by
  rintro ⟨_, _, _, _, _, heq⟩
  apply hf
  ext x
  simpa [MeasureTheory.haarConv_apply] using heq x

end SmoothConvolutionFactor

/-! ### 2. Vector-Valued Dixmier–Malliavin Theorem ($C_c^\infty(G) \cdot V^\infty = V^\infty$) -/

section SmoothVectorFactorization

variable {d : ℕ} {G : Type u} {V : Type v}
  [Group G] [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- **Dixmier–Malliavin Smooth-Vector Factorization Theorem** (Dixmier–Malliavin 1978,
Theorem 3.3, Banach-space case): for every jointly continuous representation $\pi$ of a
$d$-dimensional Hausdorff smooth real Lie group $G$ with Borel left Haar measure $\mu$ on a complex
Banach space $V$, every Lie smooth vector $v \in V^\infty$ is a finite sum
$v = \sum_{i=1}^m \pi_\mu(\varphi_i) w_i$ with $\varphi_i \in C_c^\infty(G, \mathbb{C})$ and
$w_i \in V^\infty$. -/
theorem dixmierMalliavin_smoothVector_factor {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : HasSmoothRealLieStructure d G cs) [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [let _ := hG.isTopologicalGroup; μ.IsHaarMeasure]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous) {v : V}
    (hv : let _ := cs; PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    let _ := cs
    ∃ (m : ℕ) (φ : Fin m → G → ℂ) (hφ : ∀ i : Fin m, IsSmoothCompactlySupported cs (φ i))
      (w : Fin m → V),
      (∀ i : Fin m, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π (w i)) ∧
      v = ∑ i : Fin m, smoothIntegratedApply π μ (hφ i).toCc (w i) := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hG
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  obtain ⟨r, hr, hkern⟩ := exists_convExpFin_eq_haarConv_integral (d := d) (L := G) μ
  obtain ⟨m, ψ, w, hψ_cd, hψ_supp, hw_sm, hv_eq⟩ :=
    exists_vecConvExpFin_factorization (π := π) hr (lieBasis (d := d) (L := G)) hv
  have hk_ex : ∀ i : Fin m, ∃ kG : G → ℂ, IsSmoothCompactlySupported cs kG ∧
      ∀ (h : G → ℂ), Continuous h → ∀ x : G,
        convExpFin (lieBasis (L := G)) (ψ i) h x = ∫ y : G, kG y * h (y⁻¹ * x) ∂μ := fun i ↦ by
    obtain ⟨kG, hk_md, hk_supp, hk_eq⟩ := hkern (ψ i) (hψ_cd i) (hψ_supp i)
    exact ⟨kG, ⟨hk_md, hk_supp⟩, hk_eq⟩
  let k : Fin m → G → ℂ := fun i ↦ (hk_ex i).choose
  have hk_sm : ∀ i : Fin m, IsSmoothCompactlySupported cs (k i) := fun i ↦ (hk_ex i).choose_spec.1
  refine ⟨m, k, hk_sm, w, hw_sm, ?_⟩
  rw [hv_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_contra hne
  obtain ⟨φ, _, hφ_eq⟩ := exists_dual_vector'' (𝕜 := ℂ)
    (vecConvExpFin π (lieBasis (L := G)) (ψ i) (w i) -
      smoothIntegratedApply π μ (hk_sm i).toCc (w i))
  have hzero : φ (vecConvExpFin π (lieBasis (L := G)) (ψ i) (w i) -
      smoothIntegratedApply π μ (hk_sm i).toCc (w i)) = 0 := by
    rw [map_sub, sub_eq_zero]
    have h1 := dual_apply_vecConvExpFin (π := π) (r := r) φ (lieBasis (L := G)) (ψ i)
      (hψ_cd i) (hψ_supp i) (hw_sm i) 1
    simp only [inv_one, map_one, one_apply_eq_self] at h1
    rw [h1]
    have hh_cont : Continuous (fun g : G ↦ φ (π g⁻¹ (w i))) :=
      φ.continuous.comp ((hπ.continuous_apply (w i)).comp continuous_inv)
    rw [(hk_ex i).choose_spec.2 _ hh_cont 1]
    change (∫ y : G, k i y * φ (π (y⁻¹ * 1)⁻¹ (w i)) ∂μ) =
      φ (∫ y : G, (hk_sm i).toCc y • π y (w i) ∂μ)
    rw [← φ.integral_comp_comm (integrable_smoothIntegratedApply hπ μ (hk_sm i).toCc (w i))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change k i y * φ (π (y⁻¹ * 1)⁻¹ (w i)) = φ ((hk_sm i).toCc y • π y (w i))
    simp [mul_one, inv_inv, map_smul, smul_eq_mul, k]
  rw [hzero] at hφ_eq
  have hnorm0 :
      ‖vecConvExpFin π (lieBasis (L := G)) (ψ i) (w i) -
        smoothIntegratedApply π μ (hk_sm i).toCc (w i)‖ = 0 :=
    Complex.ofReal_eq_zero.mp hφ_eq.symm
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))

/-- **Dixmier–Malliavin Equality $C_c^\infty(G) \cdot V^\infty = V^\infty$**: for every jointly
continuous complex Banach representation $\pi$ of a $d$-dimensional Hausdorff smooth real Lie group
$G$ with Borel left Haar measure $\mu$, the integrated action of $C_c^\infty(G, \mathbb{C})$ on
$V^\infty$ equals $V^\infty$. -/
theorem smoothCcActionSubmodule_eq_lieSmoothVectorsSubmodule
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [let _ := hG.isTopologicalGroup; μ.IsHaarMeasure]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous) :
    let _ := cs
    smoothCcActionSubmodule cs π μ =
      PaperLib.ContRepresentation.lieSmoothVectorsSubmodule (𝓡 d) π := by
  let _ := cs
  refine le_antisymm
    ((smoothCcActionSubmodule_le_gardingSubmodule cs π μ).trans
      (gardingSubmodule_le_lieSmoothVectorsSubmodule hG μ hπ)) ?_
  intro v hv
  have hv' : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v :=
    (PaperLib.ContRepresentation.mem_lieSmoothVectorsSubmodule (𝓡 d) π).mp hv
  obtain ⟨m, φ, hφ, w, hw, hv_eq⟩ := dixmierMalliavin_smoothVector_factor hG μ hπ hv'
  rw [hv_eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨φ i, hφ i, w i, hw i, rfl⟩

/-- **Equality of the Gårding and Smooth-Vector Subspaces $\mathcal{G}(\pi) = V^\infty$**
(Dixmier–Malliavin 1978, Theorem 3.3). -/
theorem gardingSubmodule_eq_lieSmoothVectorsSubmodule
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [let _ := hG.isTopologicalGroup; μ.IsHaarMeasure]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous) :
    let _ := cs
    gardingSubmodule cs π μ = PaperLib.ContRepresentation.lieSmoothVectorsSubmodule (𝓡 d) π :=
  le_antisymm (gardingSubmodule_le_lieSmoothVectorsSubmodule hG μ hπ)
    ((smoothCcActionSubmodule_eq_lieSmoothVectorsSubmodule hG μ hπ).symm ▸
      smoothCcActionSubmodule_le_gardingSubmodule cs π μ)

end SmoothVectorFactorization

/-! ### 3. Concrete Lie Group Realizations: $\mathbb{R}$, $S^1$, $U(1)$, and $SL_2(\mathbb{R})$ -/

section ConcreteLieGroups

/-- The canonical `1`-dimensional Euclidean charted space on `Multiplicative ℝ`. -/
@[expose, instance_reducible] noncomputable def realAddChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Multiplicative ℝ) :=
  chartedSpaceOfCLE ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm)

/-- `Multiplicative ℝ` carries a `1`-dimensional smooth real Lie group structure. -/
theorem hasSmoothRealLieStructure_realAdd :
    HasSmoothRealLieStructure 1 (Multiplicative ℝ) realAddChartedSpace :=
  hasSmoothRealLieStructure_of_CLE _

/-- Dixmier–Malliavin convolution factorization on `Multiplicative ℝ`. -/
theorem dixmierMalliavin_realAdd_factor
    {mG : MeasurableSpace (Multiplicative ℝ)} [@BorelSpace (Multiplicative ℝ) _ mG]
    (μ : @Measure (Multiplicative ℝ) mG)
    [@Measure.IsHaarMeasure (Multiplicative ℝ) _ _ mG μ]
    {f : Multiplicative ℝ → ℂ} (hf : IsSmoothCompactlySupported realAddChartedSpace f) :
    let _ : MeasurableSpace (Multiplicative ℝ) := mG
    ∃ (m : ℕ) (φ ψ : Fin m → Multiplicative ℝ → ℂ)
      (hφ : ∀ i : Fin m, IsSmoothCompactlySupported realAddChartedSpace (φ i))
      (hψ : ∀ i : Fin m, IsSmoothCompactlySupported realAddChartedSpace (ψ i)),
      hf.toCc = ∑ i : Fin m, MeasureTheory.haarConv μ (hφ i).toCc (hψ i).toCc := by
  let _ : MeasurableSpace (Multiplicative ℝ) := mG
  exact dixmierMalliavin_convolution_factor hasSmoothRealLieStructure_realAdd μ hf

/-- Sharpness on `Multiplicative ℝ`: the smooth constant function `1` fails compact support and
is not smooth convolution-factorizable. -/
theorem not_isSmoothConvFactorizable_const_one_realAdd
    {mG : MeasurableSpace (Multiplicative ℝ)} [@BorelSpace (Multiplicative ℝ) _ mG]
    (μ : @Measure (Multiplicative ℝ) mG)
    [@IsFiniteMeasureOnCompacts (Multiplicative ℝ) mG _ μ] :
    let _ : MeasurableSpace (Multiplicative ℝ) := mG
    ¬ IsSmoothConvFactorizable realAddChartedSpace μ (fun _ : Multiplicative ℝ ↦ (1 : ℂ)) := by
  dsimp only
  let _ : MeasurableSpace (Multiplicative ℝ) := mG
  intro hfac
  obtain ⟨m, φ, ψ, hφ, hψ, heq⟩ := hfac
  let S : C_c(Multiplicative ℝ, ℂ) := ∑ i : Fin m, MeasureTheory.haarConv μ (hφ i).toCc (hψ i).toCc
  have hS_eq : (S : Multiplicative ℝ → ℂ) = fun _ ↦ 1 := funext fun g ↦
    (map_sum (AddMonoidHom.mk' (fun u : C_c(Multiplicative ℝ, ℂ) ↦ u g) fun _ _ ↦ rfl) _ _).trans
      (heq g).symm
  have hcomp : IsCompact (Set.univ : Set (Multiplicative ℝ)) := by
    have hsupp : Function.support (S : Multiplicative ℝ → ℂ) = Set.univ := by
      ext g; simp [hS_eq]
    simpa [HasCompactSupport, tsupport, hsupp] using S.hasCompactSupport
  have hcomp_R : IsCompact (Set.univ : Set ℝ) := hcomp
  exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp hcomp_R)

/-- Complex exponential character representation of `Multiplicative ℝ` on `ℂ` with complex rate
`a : ℂ`, acting by `x ↦ (z ↦ exp (a * x) * z)` (covering both real exponential and unitary
characters). -/
@[expose] noncomputable def expCharComplexRep (a : ℂ) :
    ContRepresentation ℂ (Multiplicative ℝ) ℂ where
  toMonoidHom :=
    { toFun := fun g ↦
        (Complex.exp (a * ((Multiplicative.toAdd g : ℝ) : ℂ))) •
          ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp
      map_mul' := fun g h ↦ by
        ext
        simp [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm] }

/-- Evaluation formula for `expCharComplexRep`. -/
@[simp]
theorem expCharComplexRep_apply (a : ℂ) (g : Multiplicative ℝ) (z : ℂ) :
    expCharComplexRep a g z =
      Complex.exp (a * ((Multiplicative.toAdd g : ℝ) : ℂ)) * z :=
  rfl

/-- Every complex exponential character of `Multiplicative ℝ` (`a : ℂ`) satisfies
`C_c^\infty(ℝ) · V^∞ = V^∞ = ⊤`. -/
theorem smoothCcActionSubmodule_expCharComplexRep_eq_top (a : ℂ)
    {mG : MeasurableSpace (Multiplicative ℝ)} [@BorelSpace (Multiplicative ℝ) _ mG]
    (μ : @Measure (Multiplicative ℝ) mG)
    [@Measure.IsHaarMeasure (Multiplicative ℝ) _ _ mG μ] :
    let _ : MeasurableSpace (Multiplicative ℝ) := mG
    smoothCcActionSubmodule realAddChartedSpace (expCharComplexRep a) μ = ⊤ := by
  let _ : MeasurableSpace (Multiplicative ℝ) := mG
  have hjc : (expCharComplexRep a).IsJointlyContinuous := by
    rw [ContRepresentation.isJointlyContinuous_iff]
    have h1 : Continuous fun p : Multiplicative ℝ × ℂ ↦ ((Multiplicative.toAdd p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact (Complex.continuous_exp.comp (continuous_const.mul h1)).mul continuous_snd
  rw [smoothCcActionSubmodule_eq_lieSmoothVectorsSubmodule hasSmoothRealLieStructure_realAdd μ hjc]
  let _ := realAddChartedSpace
  rw [Submodule.eq_top_iff']
  intro z
  rw [PaperLib.ContRepresentation.mem_lieSmoothVectorsSubmodule,
    PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex]
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  have hcd : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) * z) :=
    (((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul contDiff_const
  intro g₀
  rw [contMDiffAt_iff]
  refine ⟨(hjc.continuous_apply z).continuousAt, ?_⟩
  have hcomp : ContDiff ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin 1) ↦
        expCharComplexRep a (Multiplicative.ofAdd (e.symm u)) z) :=
    hcd.comp e.symm.contDiff
  have hchart : (extChartAt 𝓘(ℝ, ℂ) (expCharComplexRep a g₀ z) ∘
      (fun g : Multiplicative ℝ ↦ expCharComplexRep a g z) ∘
      (extChartAt (𝓡 1) g₀).symm) =
      fun u : EuclideanSpace ℝ (Fin 1) ↦
        expCharComplexRep a (Multiplicative.ofAdd (e.symm u)) z := by
    ext u
    change expCharComplexRep a ((chartAt ℝ g₀).symm (e.symm u)) z =
      expCharComplexRep a (Multiplicative.ofAdd (e.symm u)) z
    rfl
  rw [hchart]
  exact hcomp.contDiffAt.contDiffWithinAt

/-- Every winding character $z \mapsto (z : \mathbb{C})^n$ on `Circle` ($S^1$) is smooth and
compactly supported. -/
theorem isSmoothCompactlySupported_circle_zpow (n : ℤ) :
    have _ := finrank_real_complex_fact'
    IsSmoothCompactlySupported (d := 1) inferInstance (fun z : Circle ↦ (z : ℂ) ^ n) := by
  have _ := finrank_real_complex_fact'
  have hpow : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle ↦ z ^ n) := TauCeti.contMDiff_zpow n
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ ((z ^ n : Circle) : ℂ)) :=
    contMDiff_coe_sphere.comp hpow
  exact ⟨hcoe.congr fun z ↦ by simp, HasCompactSupport.of_compactSpace _⟩

/-- Dixmier–Malliavin convolution factorization on `Circle` ($S^1$) for every winding character
$z \mapsto (z : \mathbb{C})^n$. -/
theorem dixmierMalliavin_circle_factor (n : ℤ)
    {mG : MeasurableSpace Circle} [@BorelSpace Circle _ mG]
    (μ : @Measure Circle mG) [@Measure.IsHaarMeasure Circle _ _ mG μ] :
    let _ : MeasurableSpace Circle := mG
    have _ := finrank_real_complex_fact'
    ∃ (m : ℕ) (φ ψ : Fin m → Circle → ℂ)
      (hφ : ∀ i : Fin m, IsSmoothCompactlySupported (d := 1) inferInstance (φ i))
      (hψ : ∀ i : Fin m, IsSmoothCompactlySupported (d := 1) inferInstance (ψ i)),
      (isSmoothCompactlySupported_circle_zpow n).toCc =
        ∑ i : Fin m, MeasureTheory.haarConv μ (hφ i).toCc (hψ i).toCc := by
  let _ : MeasurableSpace Circle := mG
  have _ := finrank_real_complex_fact'
  have hlie : HasSmoothRealLieStructure 1 Circle inferInstance :=
    (hasSmoothRealLieStructure_iff 1 Circle inferInstance).mpr inferInstance
  exact dixmierMalliavin_convolution_factor hlie μ (isSmoothCompactlySupported_circle_zpow n)

/-- On `Circle` ($S^1$), the winding character representation `circleWindingRep n` satisfies
`C_c^\infty(S^1) · V^∞ = V^∞ = ⊤`. -/
theorem smoothCcActionSubmodule_circleWindingRep_eq_top (n : ℤ)
    {mG : MeasurableSpace Circle} [@BorelSpace Circle _ mG]
    (μ : @Measure Circle mG) [@Measure.IsHaarMeasure Circle _ _ mG μ] :
    let _ : MeasurableSpace Circle := mG
    have _ := finrank_real_complex_fact'
    smoothCcActionSubmodule (d := 1) inferInstance
      (PaperLib.ContRepresentation.circleWindingRep n) μ = ⊤ := by
  let _ : MeasurableSpace Circle := mG
  have _ := finrank_real_complex_fact'
  have hlie : HasSmoothRealLieStructure 1 Circle inferInstance :=
    (hasSmoothRealLieStructure_iff 1 Circle inferInstance).mpr inferInstance
  have hcw := PaperLib.ContRepresentation.isCasselmanWallach_circleWindingRep n
  rw [smoothCcActionSubmodule_eq_lieSmoothVectorsSubmodule hlie μ hcw.isJointlyContinuous]
  rw [Submodule.eq_top_iff']
  intro z
  exact (PaperLib.ContRepresentation.mem_lieSmoothVectorsSubmodule _ _).mpr
    (hcw.isLieSmoothVector z)

/-- Canonical continuous group isomorphism
$U(1) = \mathrm{unitaryGroup}\ (\mathrm{Fin}\ 1)\ \mathbb{C} \simeq_{t*} \mathrm{Circle}$. -/
@[expose] noncomputable def unitaryOneEquivCircle :
    Matrix.unitaryGroup (Fin 1) ℂ ≃ₜ* Circle where
  toFun u :=
    ⟨u.1 0 0, by
      have hu : star u.1 * u.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp u.2
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hu
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.one_apply_eq] at h00
      have hre := congrArg Complex.re h00
      have hsq : ‖u.1 0 0‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simpa [Complex.mul_re, mul_comm] using hre
      have hnn : 0 ≤ ‖u.1 0 0‖ := norm_nonneg _
      have h1 : ‖u.1 0 0‖ = 1 := by nlinarith
      exact mem_sphere_zero_iff_norm.mpr h1⟩
  invFun z :=
    ⟨Matrix.of fun _ _ ↦ (z : ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.of_apply,
        Matrix.one_apply_eq, Complex.star_def, Complex.mul_conj]
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num⟩
  left_inv u := by
    apply Subtype.ext
    ext i j
    fin_cases i; fin_cases j
    rfl
  right_inv z := by
    apply Subtype.ext
    rfl
  map_mul' u v := by
    apply Subtype.ext
    change (u.1 * v.1) 0 0 = u.1 0 0 * v.1 0 0
    simp [Matrix.mul_apply]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply (0 : Fin 1)).comp
      ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val)
  continuous_invFun :=
    continuous_induced_rng.mpr (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_subtype_val)

/-- The canonical `1`-dimensional smooth charted space on
$U(1) = \mathrm{unitaryGroup}\ (\mathrm{Fin}\ 1)\ \mathbb{C}$. -/
@[expose, instance_reducible] noncomputable def unitaryOneChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Matrix.unitaryGroup (Fin 1) ℂ) :=
  have _ := finrank_real_complex_fact'
  unitaryOneEquivCircle.toHomeomorph.pullbackChartedSpace

/-- $U(1) = \mathrm{unitaryGroup}\ (\mathrm{Fin}\ 1)\ \mathbb{C}$ carries a `1`-dimensional smooth
real Lie group structure. -/
theorem hasSmoothRealLieStructure_unitaryOne :
    HasSmoothRealLieStructure 1 (Matrix.unitaryGroup (Fin 1) ℂ) unitaryOneChartedSpace := by
  have _ := finrank_real_complex_fact'
  have hlie : HasSmoothRealLieStructure 1 Circle inferInstance :=
    (hasSmoothRealLieStructure_iff 1 Circle inferInstance).mpr inferInstance
  exact hlie.of_continuousMulEquiv unitaryOneEquivCircle

/-- Dixmier–Malliavin convolution factorization on
$U(1) = \mathrm{unitaryGroup}\ (\mathrm{Fin}\ 1)\ \mathbb{C}$. -/
theorem dixmierMalliavin_unitaryOne_factor
    {mG : MeasurableSpace (Matrix.unitaryGroup (Fin 1) ℂ)}
    [@BorelSpace (Matrix.unitaryGroup (Fin 1) ℂ) _ mG]
    (μ : @Measure (Matrix.unitaryGroup (Fin 1) ℂ) mG)
    [let _ := hasSmoothRealLieStructure_unitaryOne.isTopologicalGroup
     @Measure.IsHaarMeasure (Matrix.unitaryGroup (Fin 1) ℂ) _ _ mG μ]
    {f : Matrix.unitaryGroup (Fin 1) ℂ → ℂ}
    (hf : IsSmoothCompactlySupported unitaryOneChartedSpace f) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin 1) ℂ) := mG
    let _ := hasSmoothRealLieStructure_unitaryOne.isTopologicalGroup
    ∃ (m : ℕ) (φ ψ : Fin m → Matrix.unitaryGroup (Fin 1) ℂ → ℂ)
      (hφ : ∀ i : Fin m, IsSmoothCompactlySupported unitaryOneChartedSpace (φ i))
      (hψ : ∀ i : Fin m, IsSmoothCompactlySupported unitaryOneChartedSpace (ψ i)),
      hf.toCc = ∑ i : Fin m, MeasureTheory.haarConv μ (hφ i).toCc (hψ i).toCc := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin 1) ℂ) := mG
  exact dixmierMalliavin_convolution_factor hasSmoothRealLieStructure_unitaryOne μ hf

/-- The canonical `3`-dimensional Euclidean charted space on $SL_2(\mathbb{R})$. -/
@[expose, instance_reducible] noncomputable def slTwoRealChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  @chartedSpaceOfCLE 3 (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
    (Matrix.SpecialLinearGroup (Fin 2) ℝ) _ _ _
    (Matrix.SpecialLinearGroup.instChartedSpace (n := Fin 2) (𝕜 := ℝ))
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm

/-- $SL_2(\mathbb{R})$ carries a `3`-dimensional smooth real Lie group structure. -/
theorem hasSmoothRealLieStructure_slTwoReal :
    HasSmoothRealLieStructure 3 (Matrix.SpecialLinearGroup (Fin 2) ℝ) slTwoRealChartedSpace := by
  let _ := Matrix.SpecialLinearGroup.instChartedSpace (n := Fin 2) (𝕜 := ℝ)
  have _ : LieGroup 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) ∞
      (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    LieGroup.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  exact hasSmoothRealLieStructure_of_CLE
    (E := Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
    (G := Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm

/-- Dixmier–Malliavin convolution factorization on $SL_2(\mathbb{R})$. -/
theorem dixmierMalliavin_slTwoReal_factor
    {mG : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    [@BorelSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) _ mG]
    (μ : @Measure (Matrix.SpecialLinearGroup (Fin 2) ℝ) mG)
    [@Measure.IsHaarMeasure (Matrix.SpecialLinearGroup (Fin 2) ℝ) _ _ mG μ]
    {f : Matrix.SpecialLinearGroup (Fin 2) ℝ → ℂ}
    (hf : IsSmoothCompactlySupported slTwoRealChartedSpace f) :
    let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) := mG
    ∃ (m : ℕ) (φ ψ : Fin m → Matrix.SpecialLinearGroup (Fin 2) ℝ → ℂ)
      (hφ : ∀ i : Fin m, IsSmoothCompactlySupported slTwoRealChartedSpace (φ i))
      (hψ : ∀ i : Fin m, IsSmoothCompactlySupported slTwoRealChartedSpace (ψ i)),
      hf.toCc = ∑ i : Fin m, MeasureTheory.haarConv μ (hφ i).toCc (hψ i).toCc := by
  let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) := mG
  exact dixmierMalliavin_convolution_factor hasSmoothRealLieStructure_slTwoReal μ hf

/-- Non-vacuous existence of a nonzero smooth compactly supported convolution-factorizable
function on $SL_2(\mathbb{R})$. -/
theorem exists_nonzero_dixmierMalliavin_slTwoReal
    {mG : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    [@BorelSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) _ mG]
    (μ : @Measure (Matrix.SpecialLinearGroup (Fin 2) ℝ) mG)
    [@Measure.IsHaarMeasure (Matrix.SpecialLinearGroup (Fin 2) ℝ) _ _ mG μ] :
    let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) := mG
    ∃ f : Matrix.SpecialLinearGroup (Fin 2) ℝ → ℂ,
      f ≠ 0 ∧ IsSmoothCompactlySupported slTwoRealChartedSpace f ∧
      IsSmoothConvFactorizable slTwoRealChartedSpace μ f := by
  let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) := mG
  obtain ⟨ψ, hψ_md, _, hψ_int, _⟩ :=
    exists_smooth_cc_nonneg_integral_one_tsupport_subset hasSmoothRealLieStructure_slTwoReal μ
      (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ))
  let f : Matrix.SpecialLinearGroup (Fin 2) ℝ → ℂ := fun g ↦ (ψ g : ℂ)
  have hf_sm : IsSmoothCompactlySupported slTwoRealChartedSpace f := by
    let _ := slTwoRealChartedSpace
    exact ⟨Complex.ofRealCLM.contDiff.contMDiff.comp hψ_md,
      ψ.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hψ0 : ∀ s : Matrix.SpecialLinearGroup (Fin 2) ℝ, ψ s = 0 := fun s ↦
      Complex.ofReal_eq_zero.mp (congrFun h0 s)
    simp only [hψ0, integral_zero] at hψ_int
    exact zero_ne_one hψ_int
  exact ⟨f, hf_ne, hf_sm,
    isSmoothConvFactorizable_of_isSmoothCompactlySupported hasSmoothRealLieStructure_slTwoReal μ
      hf_sm⟩

/-- Standard `2`-dimensional complex representation of $SL_2(\mathbb{R})$ on `Fin 2 → ℂ`. -/
@[expose] noncomputable def slTwoRealStdRep :
    ContRepresentation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℝ) (Fin 2 → ℂ) where
  toMonoidHom :=
    { toFun := fun g ↦
        LinearMap.toContinuousLinearMap (Matrix.toLin' (g.1.map Complex.ofReal))
      map_one' := by
        ext v i
        simp
      map_mul' := fun g h ↦ by
        ext v i
        have hmap : (g.1 * h.1).map Complex.ofReal =
            g.1.map Complex.ofReal * h.1.map Complex.ofReal :=
          (RingHom.mapMatrix Complex.ofRealHom).map_mul g.1 h.1
        change ((g.1 * h.1).map Complex.ofReal).mulVec v i =
          (g.1.map Complex.ofReal).mulVec ((h.1.map Complex.ofReal).mulVec v) i
        rw [hmap, Matrix.mulVec_mulVec] }

/-- Evaluation formula for `slTwoRealStdRep`. -/
@[simp]
theorem slTwoRealStdRep_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℂ)
    (i : Fin 2) :
    slTwoRealStdRep g v i = ∑ j : Fin 2, (g.1 i j : ℂ) * v j := by
  change (g.1.map Complex.ofReal).mulVec v i = _
  simp [Matrix.mulVec, dotProduct]

/-- On $SL_2(\mathbb{R})$, the defining representation `slTwoRealStdRep` satisfies
`C_c^\infty(SL_2(ℝ)) · V^∞ = V^∞ = ⊤`. -/
theorem smoothCcActionSubmodule_slTwoRealStdRep_eq_top
    {mG : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    [@BorelSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) _ mG]
    (μ : @Measure (Matrix.SpecialLinearGroup (Fin 2) ℝ) mG)
    [@Measure.IsHaarMeasure (Matrix.SpecialLinearGroup (Fin 2) ℝ) _ _ mG μ] :
    let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) := mG
    smoothCcActionSubmodule slTwoRealChartedSpace slTwoRealStdRep μ = ⊤ := by
  let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) := mG
  have hjc : slTwoRealStdRep.IsJointlyContinuous := by
    rw [ContRepresentation.isJointlyContinuous_iff]
    refine continuous_pi fun i ↦ ?_
    have heq : (fun p : Matrix.SpecialLinearGroup (Fin 2) ℝ × (Fin 2 → ℂ) ↦
        slTwoRealStdRep p.1 p.2 i) =
        fun p ↦ (p.1.1 i 0 : ℂ) * p.2 0 + (p.1.1 i 1 : ℂ) * p.2 1 :=
      funext fun p ↦ by rw [slTwoRealStdRep_apply, Fin.sum_univ_two]
    rw [heq]
    have hcoe : Continuous
        (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) :=
      continuous_subtype_val
    have hent : ∀ j : Fin 2,
        Continuous fun p : Matrix.SpecialLinearGroup (Fin 2) ℝ × (Fin 2 → ℂ) ↦
          (p.1.1 i j : ℂ) * p.2 j := fun j ↦
      (Complex.continuous_ofReal.comp
        ((continuous_apply j).comp ((continuous_apply i).comp (hcoe.comp continuous_fst)))).mul
        ((continuous_apply j).comp continuous_snd)
    exact (hent 0).add (hent 1)
  rw [smoothCcActionSubmodule_eq_lieSmoothVectorsSubmodule
    hasSmoothRealLieStructure_slTwoReal μ hjc]
  let _ := slTwoRealChartedSpace
  rw [Submodule.eq_top_iff']
  intro v
  rw [PaperLib.ContRepresentation.mem_lieSmoothVectorsSubmodule,
    PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex]
  let e : Matrix.SpecialLinearGroup.Model (Fin 2) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  let _ := Matrix.SpecialLinearGroup.instChartedSpace (n := Fin 2) (𝕜 := ℝ)
  have h_native : ContMDiff 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ slTwoRealStdRep g v) := by
    let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
    let _ := Matrix.linftyOpNormedSpace (m := Fin 2) (n := Fin 2) (R := ℝ) (α := ℝ)
    let _ := Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℝ
    have hsub := Matrix.SpecialLinearGroup.contMDiff_subtypeVal (n := Fin 2) (𝕜 := ℝ) (k := ∞)
    let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] (Fin 2 → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M i ↦ ∑ j : Fin 2, (M i j : ℂ) * v j
          map_add' := fun M₁ M₂ ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r M ↦ by
            ext i; simp [mul_assoc, Complex.real_smul] }
    exact L.contDiff.contMDiff.comp hsub
  have hid_from :
      ContMDiff (𝓡 3) 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) ∞
        (id : Matrix.SpecialLinearGroup (Fin 2) ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ) := by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) :=
      e.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    intro g₀
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    have hev : (extChartAt 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) g₀ ∘
        (id : Matrix.SpecialLinearGroup (Fin 2) ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ) ∘
        (extChartAt (𝓡 3) g₀).symm) =ᶠ[
        𝓝 (e (chartAt (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) g₀ g₀))] e.symm := by
      have hopen : IsOpen
          (e.symm ⁻¹' (chartAt (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) g₀).target) :=
        (chartAt (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) g₀).open_target.preimage
          e.symm.continuous
      filter_upwards [hopen.mem_nhds
        (by simp [mem_chart_target (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) g₀])] with u hu
      have hu' : e.symm u ∈ (chartAt (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) g₀).target := hu
      change (chartAt (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) g₀)
        ((chartAt (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) g₀).symm (e.symm u)) = e.symm u
      exact (chartAt (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) g₀).right_inv hu'
    have hpt : extChartAt (𝓡 3) g₀ g₀ =
        e (chartAt (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) g₀ g₀) := rfl
    rw [hpt]
    exact (e.symm.contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  exact h_native.comp hid_from

end ConcreteLieGroups

end PaperLib.RepresentationTheory.Reductive.CasselmanWallach
