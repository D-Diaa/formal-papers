/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Action.FellWeakContainmentDual.WeakContainmentOps
public import PaperLib.RepresentationTheory.Continuous.WeakContainment.SpectralGap
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

import PaperLib.Analysis.CStarAlgebra.MatrixCoeffPosDefGNS.RaikovTopology
import PaperLib.Topology.TopologicalGroup.FellAmenableKazhdanIsol.FellAbsorption
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Hulanicki--Reiter Characterization, Almost-Invariant Vectors, and Reiter's $(P_2)$ Property

This module develops $(K, \varepsilon)$-almost-invariant unit vectors for unitary representations
of topological groups, proves the exact equivalence
$$
  1_G \prec \pi \;\Longleftrightarrow\; \pi \text{ has compactly almost-invariant unit vectors}
$$
for every strongly continuous unitary representation $\pi$ of a locally compact Hausdorff group $G$
(using the Milman--Raikov extreme-point approximation theorem), establishes Reiter's $(P_2)$
property and its equivalence with the existence of compactly almost-invariant unit vectors in the
left-regular representation $\lambda_G$, and combines this with Fell's absorption principle to
obtain the Hulanicki--Reiter theorem:
$$
  (P_2) \;\Longleftrightarrow\; \lambda_G \text{ has almost-invariant unit vectors}
  \;\Longleftrightarrow\; 1_G \prec \lambda_G
  \;\Longleftrightarrow\; \forall \pi,\; \pi \prec \lambda_G.
$$

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Topology.TopologicalGroup.IsAlmostInvariantVec`: $(K, \varepsilon)$-almost-invariant
  unit vectors for a continuous linear representation.
* `PaperLib.Topology.TopologicalGroup.HasCompactAlmostInvariantVectors`: existence of
  $(K, \varepsilon)$-almost-invariant unit vectors for compact $K \subseteq G$ and
  $\varepsilon > 0$ (delegating to `ContRepresentation.HasCompactAlmostInvariantVectors`).
* `PaperLib.Topology.TopologicalGroup.HasReiterP2`: Reiter's $(P_2)$ property for a left-invariant
  measure $\mu$ on $G$.

## Main results

* `PaperLib.Topology.TopologicalGroup.norm_rep_sub_self_sq`,
  `PaperLib.Topology.TopologicalGroup.norm_rep_sub_self_sq_of_norm_eq_one`: displacement-norm
  identities via diagonal matrix coefficients.
* `PaperLib.Topology.TopologicalGroup.weaklyContained_trivial_of_hasCompactAlmostInvariantVectors`,
  `exists_isAlmostInvariantVec_of_finite_of_weaklyContained_trivial`,
  `PaperLib.Topology.TopologicalGroup.weaklyContained_trivial_iff_hasCompactAlmostInvariantVectors`,
  `PaperLib.Topology.TopologicalGroup.HasCompactAlmostInvariantVectors.of_weaklyContained_left`:
  exact equivalence $1_G \prec \pi \iff$ compactly almost-invariant unit vectors and forward
  transfer along weak containment.
* `PaperLib.Topology.TopologicalGroup.hasReiterP2_iff_realLp`,
  `PaperLib.Topology.TopologicalGroup.hasReiterP2_iff_hasCompactAlmostInvariantVectors_leftRegular`,
  `PaperLib.Topology.TopologicalGroup.hulanickiReiter_trivialWeaklyInRegular_iff`: real-$L^2$
  formulation, modulus-contraction equivalence, and the Hulanicki--Reiter theorem.
* `PaperLib.Topology.TopologicalGroup.hasReiterP2_of_compactSpace`,
  `PaperLib.Topology.TopologicalGroup.weaklyContained_trivial_leftRegular_of_compactSpace`:
  Reiter's $(P_2)$ property and $1_G \prec \lambda_G$ for compact Hausdorff topological groups.

## References

* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs, vol. 11, Cambridge University Press, 2008, Appendix F and Appendix G,
  ISBN 978-0-521-88720-5.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2016, Chapter 7,
  ISBN 978-1-4987-2713-6.
* A. Hulanicki, *Groups whose regular representation weakly contains all unitary representations*,
  Studia Math. 24 (1964), 37--59.
* H. Reiter, *Classical Harmonic Analysis and Locally Compact Groups*, Oxford Mathematical
  Monographs, Oxford University Press, 1968.

## Tags

almost-invariant vectors, Reiter P2, Hulanicki-Reiter theorem, weak containment,
left-regular representation
-/

public section

universe u

open Filter MeasureTheory Set Topology
open RepresentationTheory.FellUnitaryDualTop
open PaperLib.RepresentationTheory.FellUnitaryDualTop
open scoped ENNReal InnerProductSpace

namespace PaperLib.Topology.TopologicalGroup

/-! ### $(K, \varepsilon)$-almost-invariant unit vectors -/

section AlmostInvariantVectors

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A vector $\xi \in H$ is $(K, \varepsilon)$-almost-invariant for a representation $\pi$ of $G$
if $\|\xi\| = 1$ and $\|\pi(g)\xi - \xi\| < \varepsilon$ for all $g \in K$. -/
def IsAlmostInvariantVec (π : ContRepresentation ℂ G H) (K : Set G) (ε : ℝ) (ξ : H) : Prop :=
  ‖ξ‖ = 1 ∧ ∀ g ∈ K, ‖π g ξ - ξ‖ < ε

/-- Characterization of `(K, ε)`-almost-invariance in terms of unit norm and displacement bound. -/
theorem isAlmostInvariantVec_iff (π : ContRepresentation ℂ G H) (K : Set G) (ε : ℝ) (ξ : H) :
    IsAlmostInvariantVec π K ε ξ ↔ ‖ξ‖ = 1 ∧ ∀ g ∈ K, ‖π g ξ - ξ‖ < ε :=
  Iff.rfl

/-- Every `(∅, ε)`-almost-invariant vector is simply a unit vector. -/
@[simp]
theorem isAlmostInvariantVec_empty (π : ContRepresentation ℂ G H) (ε : ℝ) (ξ : H) :
    IsAlmostInvariantVec π ∅ ε ξ ↔ ‖ξ‖ = 1 := by
  simp [isAlmostInvariantVec_iff]

/-- A `(K, ε)`-almost-invariant vector has unit norm. -/
theorem IsAlmostInvariantVec.norm_eq_one {π : ContRepresentation ℂ G H} {K : Set G}
    {ε : ℝ} {ξ : H} (h : IsAlmostInvariantVec π K ε ξ) : ‖ξ‖ = 1 :=
  h.1

/-- A `(K, ε)`-almost-invariant vector moves by strictly less than `ε` under every `g ∈ K`. -/
theorem IsAlmostInvariantVec.norm_sub_lt {π : ContRepresentation ℂ G H} {K : Set G}
    {ε : ℝ} {ξ : H} (h : IsAlmostInvariantVec π K ε ξ) {g : G} (hg : g ∈ K) :
    ‖π g ξ - ξ‖ < ε :=
  h.2 g hg

/-- Shrinking the subset `K₁ ⊆ K₂` preserves `(K, ε)`-almost-invariance. -/
theorem IsAlmostInvariantVec.mono_set {π : ContRepresentation ℂ G H} {K₁ K₂ : Set G}
    {ε : ℝ} {ξ : H} (h : IsAlmostInvariantVec π K₂ ε ξ) (hsub : K₁ ⊆ K₂) :
    IsAlmostInvariantVec π K₁ ε ξ :=
  ⟨h.1, fun g hg ↦ h.2 g (hsub hg)⟩

/-- Relaxing the tolerance `ε₁ ≤ ε₂` preserves `(K, ε)`-almost-invariance. -/
theorem IsAlmostInvariantVec.mono_eps {π : ContRepresentation ℂ G H} {K : Set G}
    {ε₁ ε₂ : ℝ} {ξ : H} (h : IsAlmostInvariantVec π K ε₁ ξ) (hle : ε₁ ≤ ε₂) :
    IsAlmostInvariantVec π K ε₂ ξ :=
  ⟨h.1, fun g hg ↦ (h.2 g hg).trans_le hle⟩

/-- A representation $\pi$ of a topological group $G$ has compactly almost-invariant unit vectors if
for every compact $K \subseteq G$ and every $\varepsilon > 0$ there exists a
$(K, \varepsilon)$-almost-invariant unit vector $\xi \in H$. Implemented as an abbreviation for
`ContRepresentation.HasCompactAlmostInvariantVectors`. -/
abbrev HasCompactAlmostInvariantVectors [TopologicalSpace G]
    (π : ContRepresentation ℂ G H) : Prop :=
  ContRepresentation.HasCompactAlmostInvariantVectors π

/-- Characterization of having compactly almost-invariant unit vectors. -/
theorem hasCompactAlmostInvariantVectors_iff [TopologicalSpace G]
    (π : ContRepresentation ℂ G H) :
    HasCompactAlmostInvariantVectors π ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ ξ : H, IsAlmostInvariantVec π K ε ξ :=
  ContRepresentation.hasCompactAlmostInvariantVectors_iff π

/-- Projecting a `(K, ε)`-almost-invariant unit vector from `HasCompactAlmostInvariantVectors`. -/
theorem HasCompactAlmostInvariantVectors.exists_isAlmostInvariantVec [TopologicalSpace G]
    {π : ContRepresentation ℂ G H} (h : HasCompactAlmostInvariantVectors π)
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : H, IsAlmostInvariantVec π K ε ξ :=
  (hasCompactAlmostInvariantVectors_iff π).mp h K hK ε hε

/-- Hilbert-space identity linking displacement norm to diagonal matrix coefficients for a unitary
representation: $\|\pi(g)\xi - \xi\|^2 =
  2(\|\xi\|^2 - \mathrm{Re}\,\langle\pi(g)\xi,\xi\rangle)$. -/
theorem norm_rep_sub_self_sq {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (ξ : H) (g : G) :
    ‖π g ξ - ξ‖ ^ 2 = 2 * (‖ξ‖ ^ 2 - (diagMatrixCoeff π ξ g).re) := by
  rw [norm_sub_sq (𝕜 := ℂ), hπ.norm_map g ξ, diagMatrixCoeff_apply]
  change ‖ξ‖ ^ 2 - 2 * (⟪π g ξ, ξ⟫_ℂ).re + ‖ξ‖ ^ 2 = 2 * (‖ξ‖ ^ 2 - (⟪π g ξ, ξ⟫_ℂ).re)
  ring

/-- Unit-vector specialization of `norm_rep_sub_self_sq`:
$\|\pi(g)\xi - \xi\|^2 = 2(1 - \mathrm{Re}\,\varphi_{\pi,\xi}(g))$ when $\|\xi\| = 1$. -/
theorem norm_rep_sub_self_sq_of_norm_eq_one {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    {ξ : H} (hξ : ‖ξ‖ = 1) (g : G) :
    ‖π g ξ - ξ‖ ^ 2 = 2 * (1 - (diagMatrixCoeff π ξ g).re) := by
  rw [norm_rep_sub_self_sq hπ ξ g, hξ, one_pow]

/-- Any representation admitting a nonzero $G$-invariant vector has compactly almost-invariant unit
vectors. -/
theorem hasCompactAlmostInvariantVectors_of_exists_invariant_ne_zero [TopologicalSpace G]
    {π : ContRepresentation ℂ G H} (hinv : ∃ ξ : H, ξ ≠ 0 ∧ ∀ g : G, π g ξ = ξ) :
    HasCompactAlmostInvariantVectors π := by
  rw [hasCompactAlmostInvariantVectors_iff]
  rcases hinv with ⟨ξ, hξ, hfix⟩
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let u : H := ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  have hu_fix : ∀ g : G, π g u = u := fun g ↦ by
    simp only [u, map_smul, hfix g]
  intro K _ ε hε
  refine ⟨u, hu_norm, fun g _ ↦ ?_⟩
  rw [hu_fix g, sub_self, norm_zero]
  exact hε

/-- The trivial representation on any nontrivial complex inner product space has compactly
almost-invariant unit vectors. -/
theorem hasCompactAlmostInvariantVectors_trivial [TopologicalSpace G] [Nontrivial H] :
    HasCompactAlmostInvariantVectors (ContRepresentation.trivial ℂ G H) := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  exact hasCompactAlmostInvariantVectors_of_exists_invariant_ne_zero
    ⟨ξ, hξ, fun _ ↦ ContRepresentation.trivial_apply _ _⟩

private lemma hasCompactAlmostInvariantVectors_of_isUnitarilyEquivRep [TopologicalSpace G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (heq : IsUnitarilyEquivRep π₁ π₂) (h1 : HasCompactAlmostInvariantVectors π₁) :
    HasCompactAlmostInvariantVectors π₂ := by
  rw [hasCompactAlmostInvariantVectors_iff]
  intro K hK ε hε
  rcases (isUnitarilyEquivRep_iff π₁ π₂).mp heq with ⟨U, hU_int⟩
  obtain ⟨ξ, hξ_norm, hξ_lt⟩ := (hasCompactAlmostInvariantVectors_iff π₁).mp h1 K hK ε hε
  refine ⟨U ξ, by rw [U.norm_map, hξ_norm], fun g hg ↦ ?_⟩
  rw [← hU_int g ξ, ← map_sub, U.norm_map]
  exact hξ_lt g hg

/-- Existence of compactly almost-invariant unit vectors is invariant under unitary equivalence. -/
theorem IsUnitarilyEquivRep.hasCompactAlmostInvariantVectors_iff [TopologicalSpace G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (heq : IsUnitarilyEquivRep π₁ π₂) :
    HasCompactAlmostInvariantVectors π₁ ↔ HasCompactAlmostInvariantVectors π₂ :=
  ⟨hasCompactAlmostInvariantVectors_of_isUnitarilyEquivRep heq,
    hasCompactAlmostInvariantVectors_of_isUnitarilyEquivRep heq.symm⟩

/-- If a subrepresentation of $\pi$ has compactly almost-invariant unit vectors, then so does $\pi$.
-/
theorem HasCompactAlmostInvariantVectors.of_subrepresentation [TopologicalSpace G]
    {π : ContRepresentation ℂ G H} {W : Submodule ℂ H} (hW : ∀ g, ∀ v ∈ W, π g v ∈ W)
    (h : HasCompactAlmostInvariantVectors (ContRepresentation.subrepresentation π W hW)) :
    HasCompactAlmostInvariantVectors π := by
  rw [hasCompactAlmostInvariantVectors_iff]
  intro K hK ε hε
  obtain ⟨ξ, hξ_norm, hξ_lt⟩ := (hasCompactAlmostInvariantVectors_iff _).mp h K hK ε hε
  refine ⟨(ξ : H), by simpa using hξ_norm, fun g hg ↦ ?_⟩
  simpa using hξ_lt g hg

/-- If one summand $\pi_i$ has compactly almost-invariant unit vectors, then so does the Hilbert
direct sum $\bigoplus_j \pi_j$. -/
theorem HasCompactAlmostInvariantVectors.hilbertSum_of_mem [TopologicalSpace G]
    {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)]
    (π : ∀ i, ContRepresentation ℂ G (E i)) (hπ : ∀ i, (π i).IsUnitary) (i : ι)
    (h : HasCompactAlmostInvariantVectors (π i)) :
    HasCompactAlmostInvariantVectors (ContRepresentation.hilbertSum π hπ) := by
  classical
  rw [hasCompactAlmostInvariantVectors_iff]
  intro K hK ε hε
  obtain ⟨ξ, hξ_norm, hξ_lt⟩ := (hasCompactAlmostInvariantVectors_iff (π i)).mp h K hK ε hε
  refine ⟨lp.single 2 i ξ, by rw [lp.norm_single (by norm_num), hξ_norm], fun g hg ↦ ?_⟩
  rw [ContRepresentation.hilbertSum_apply_single, ← lp.single_sub, lp.norm_single (by norm_num)]
  exact hξ_lt g hg

end AlmostInvariantVectors

/-! ### Exact equivalence $1_G \prec \pi \iff$ compactly almost-invariant unit vectors -/

section WeakContainmentTrivialEquiv

/-- Elementary direction (valid for any topological group and any representation): compactly
almost-invariant unit vectors imply weak containment of the trivial representation $1_G \prec \pi$.
-/
theorem weaklyContained_trivial_of_hasCompactAlmostInvariantVectors {G H : Type*} [Group G]
    [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (h : HasCompactAlmostInvariantVectors π) :
    WeaklyContained (ContRepresentation.trivial ℂ G ℂ) π :=
  WeaklyContained.of_contRepresentation
    (ContRepresentation.HasCompactAlmostInvariantVectors.weaklyContained_trivial h)

/-- Finite-set converse (valid on any topological group without local compactness): if $1_G \prec
\pi$ for a unitary representation $\pi$, then every finite subset $F \subseteq G$ and $\varepsilon
> 0$ admit an $(F, \varepsilon)$-almost-invariant unit vector. -/
theorem exists_isAlmostInvariantVec_of_finite_of_weaklyContained_trivial {G H : Type*} [Group G]
    [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hw : WeaklyContained (ContRepresentation.trivial ℂ G ℂ) π)
    (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : H, IsAlmostInvariantVec π (F : Set G) ε ξ := by
  -- Step 1: Approximate `1` on `F` by convex combinations of unit matrix coefficients.
  let δ : ℝ := ε ^ 2 / (2 * (F.card + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨n, c, u, hc_nn, hc_sum, hu_norm, happrox⟩ :=
    (weaklyContained_iff_convexCombo ContRepresentation.isUnitary_trivial).mp hw
      (1 : ℂ) (by simp) (F : Set G) F.finite_toSet.isCompact δ hδ
  -- Step 2: Bound the weighted average of squared displacements over `(i, g) ∈ Fin n × F`.
  have havg_lt : ∑ i : Fin n, c i * (∑ g ∈ F, ‖π g (u i) - u i‖ ^ 2) < ε ^ 2 := by
    have hswap : ∑ i : Fin n, c i * (∑ g ∈ F, ‖π g (u i) - u i‖ ^ 2) =
        ∑ g ∈ F, 2 * (1 - (∑ i : Fin n, c i • diagMatrixCoeff π (u i) g).re) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hre : (∑ i : Fin n, c i • diagMatrixCoeff π (u i) g).re =
          ∑ i : Fin n, c i * (diagMatrixCoeff π (u i) g).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Complex.real_smul]
      rw [hre]
      calc ∑ i : Fin n, c i * ‖π g (u i) - u i‖ ^ 2
          = ∑ i : Fin n, c i * (2 * (1 - (diagMatrixCoeff π (u i) g).re)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [norm_rep_sub_self_sq_of_norm_eq_one hπ (hu_norm i) g]
        _ = 2 * ((∑ i : Fin n, c i) - ∑ i : Fin n, c i * (diagMatrixCoeff π (u i) g).re) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 2 * (1 - ∑ i : Fin n, c i * (diagMatrixCoeff π (u i) g).re) := by rw [hc_sum]
    rw [hswap]
    have hterm : ∀ g ∈ F, 2 * (1 - (∑ i : Fin n, c i • diagMatrixCoeff π (u i) g).re) ≤ 2 * δ := by
      intro g hg
      have h1 := happrox g hg
      have htriv : diagMatrixCoeff (ContRepresentation.trivial ℂ G ℂ) (1 : ℂ) g = 1 := by
        simp [diagMatrixCoeff_apply]
      rw [htriv] at h1
      have hre_le : 1 - (∑ i : Fin n, c i • diagMatrixCoeff π (u i) g).re ≤
          ‖(1 : ℂ) - ∑ i : Fin n, c i • diagMatrixCoeff π (u i) g‖ := by
        have hsub : 1 - (∑ i : Fin n, c i • diagMatrixCoeff π (u i) g).re =
            ((1 : ℂ) - ∑ i : Fin n, c i • diagMatrixCoeff π (u i) g).re := by simp
        rw [hsub]
        exact Complex.re_le_norm _
      linarith
    calc ∑ g ∈ F, 2 * (1 - (∑ i : Fin n, c i • diagMatrixCoeff π (u i) g).re)
        ≤ ∑ _g ∈ F, (2 * δ) := Finset.sum_le_sum hterm
      _ = (F.card : ℝ) * (2 * δ) := by simp
      _ < ε ^ 2 := by
        have hpos : (0 : ℝ) < F.card + 1 := by positivity
        dsimp only [δ]
        rw [show (F.card : ℝ) * (2 * (ε ^ 2 / (2 * (F.card + 1)))) =
            ((F.card : ℝ) / (F.card + 1)) * ε ^ 2 by field_simp]
        have hlt1 : (F.card : ℝ) / (F.card + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
        nlinarith [sq_pos_of_pos hε]
  -- Step 3: Extract a single unit vector `u i` with displacement `< ε` on `F`.
  have hex : ∃ i : Fin n, ∑ g ∈ F, ‖π g (u i) - u i‖ ^ 2 < ε ^ 2 := by
    by_contra hall
    push Not at hall
    have hge : ε ^ 2 ≤ ∑ i : Fin n, c i * (∑ g ∈ F, ‖π g (u i) - u i‖ ^ 2) := by
      calc ε ^ 2 = (∑ i : Fin n, c i) * ε ^ 2 := by rw [hc_sum, one_mul]
        _ = ∑ i : Fin n, c i * ε ^ 2 := Finset.sum_mul ..
        _ ≤ ∑ i : Fin n, c i * (∑ g ∈ F, ‖π g (u i) - u i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hall i) (hc_nn i)
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨u i, hu_norm i, fun g hg ↦ ?_⟩
  have hsq : ‖π g (u i) - u i‖ ^ 2 < ε ^ 2 :=
    (Finset.single_le_sum (f := fun x ↦ ‖π x (u i) - u i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hg).trans_lt hi
  nlinarith [norm_nonneg (π g (u i) - u i)]

/-- **Exact characterization of $1_G \prec \pi$**: for a strongly continuous unitary representation
$\pi$ of a locally compact Hausdorff topological group $G$, the trivial representation $1_G$ is
weakly contained in $\pi$ if and only if $\pi$ has compactly almost-invariant unit vectors. -/
theorem weaklyContained_trivial_iff_hasCompactAlmostInvariantVectors {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π) :
    WeaklyContained (ContRepresentation.trivial ℂ G ℂ) π ↔
      HasCompactAlmostInvariantVectors π := by
  refine ⟨fun hw ↦ ?_, weaklyContained_trivial_of_hasCompactAlmostInvariantVectors⟩
  -- Step 1: Equip `G` with Borel Haar measure `μ` and map unit matrix coeffs to `P_{≤ 1}(G)`.
  let mG : MeasurableSpace G := borel G
  have instBorel : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have instHaar : μ.IsHaarMeasure := inferInstance
  have instIR : μ.InnerRegularCompactLTTop := inferInstance
  let S : Set (G → ℂ) := {φ | ∃ u : H, ‖u‖ = 1 ∧ φ = diagMatrixCoeff π u}
  have hS_sub : S ⊆ ContinuousPosDefLeOne G := by
    rintro φ ⟨u, hu, rfl⟩
    rw [mem_continuousPosDefLeOne_iff]
    refine ⟨continuous_diagMatrixCoeff hc u, isGroupPosDef_diagMatrixCoeff hπ u, ?_⟩
    rw [diagMatrixCoeff_one, hu, one_pow, Complex.ofReal_one, Complex.one_re]
  have hSconv_sub : convexHull ℝ S ⊆ ContinuousPosDefLeOne G :=
    convexHull_min hS_sub convex_continuousPosDefLeOne
  have h1_ext : (fun _ : G ↦ (1 : ℂ)) ∈ (NormalizedContinuousPosDef G).extremePoints ℝ :=
    (const_one_mem_extremePoints_normalizedContinuousPosDef G).1
  have h1_le1 : (fun _ : G ↦ (1 : ℂ)) ∈ ContinuousPosDefLeOne G :=
    mem_continuousPosDefLeOne_of_mem_normalized h1_ext.1
  -- Step 2: Deduce compact-uniform approximation of `1` by `convexHull ℝ S` from `1_G ≺ π`.
  have happrox : ∀ (K : Set G), IsCompact K → ∀ ε > 0,
      ∃ ψ ∈ convexHull ℝ S, ∀ g ∈ K, ‖ψ g - (1 : ℂ)‖ < ε := by
    intro K hK ε hε
    obtain ⟨n, c, u, hc_nn, hc_sum, hu_norm, hclose⟩ :=
      (weaklyContained_iff_convexCombo ContRepresentation.isUnitary_trivial).mp hw
        (1 : ℂ) (by simp) K hK ε hε
    refine ⟨∑ i : Fin n, c i • diagMatrixCoeff π (u i), ?_, fun g hg ↦ ?_⟩
    · exact (convex_convexHull ℝ S).sum_mem (fun i _ ↦ hc_nn i) hc_sum
        (fun i _ ↦ subset_convexHull ℝ S ⟨u i, hu_norm i, rfl⟩)
    · have htriv : diagMatrixCoeff (ContRepresentation.trivial ℂ G ℂ) (1 : ℂ) g = 1 := by
        simp [diagMatrixCoeff_apply]
      have hpt : (∑ i : Fin n, c i • diagMatrixCoeff π (u i)) g =
          ∑ i : Fin n, c i • diagMatrixCoeff π (u i) g := by
        simp [Finset.sum_apply]
      rw [hpt, norm_sub_rev, ← htriv]
      exact hclose g hg
  -- Step 3: Push forward into the weak-* closure of `convexHull ℝ D` in `(L¹(G, μ))^*`.
  have hmem_cl_conv := mem_closure_posDefToWeakDual_of_compactUniform μ hSconv_sub h1_le1 happrox
  let D : Set (WeakDual ℂ (Lp ℂ 1 μ)) :=
    {L | ∃ (ψ : G → ℂ) (_ : ψ ∈ S) (hψ : ψ ∈ ContinuousPosDefLeOne G), posDefToWeakDual μ ψ hψ = L}
  have hconv_img : {L | ∃ (ψ : G → ℂ) (_ : ψ ∈ convexHull ℝ S) (hψ : ψ ∈ ContinuousPosDefLeOne G),
      posDefToWeakDual μ ψ hψ = L} ⊆ convexHull ℝ D := by
    let T : Set (G → ℂ) :=
      {ψ | ∃ hψ : ψ ∈ ContinuousPosDefLeOne G, posDefToWeakDual μ ψ hψ ∈ convexHull ℝ D}
    have hST : S ⊆ T := fun ψ hψS ↦
      ⟨hS_sub hψS, subset_convexHull ℝ D ⟨ψ, hψS, hS_sub hψS, rfl⟩⟩
    have hT_conv : Convex ℝ T := by
      rintro ψ₁ ⟨h₁, hL₁⟩ ψ₂ ⟨h₂, hL₂⟩ a b ha hb hab
      refine ⟨convex_continuousPosDefLeOne h₁ h₂ ha hb hab, ?_⟩
      rw [posDefToWeakDual_convex_combo μ h₁ h₂ ha hb hab]
      exact convex_convexHull ℝ D hL₁ hL₂ ha hb hab
    have hsub : convexHull ℝ S ⊆ T := convexHull_min hST hT_conv
    rintro L ⟨ψ, hψ_conv, hψ_le1, rfl⟩
    rcases hsub hψ_conv with ⟨_, hL'⟩
    exact hL'
  have hmem : posDefToWeakDual μ (fun _ : G ↦ (1 : ℂ)) h1_le1 ∈ closure (convexHull ℝ D) :=
    closure_mono hconv_img hmem_cl_conv
  -- Step 4: Apply Milman--Raikov extreme-point approximation to extract a single unit vector `u`.
  rw [hasCompactAlmostInvariantVectors_iff]
  intro K hK ε hε
  obtain ⟨ψ, ⟨u, hu_norm, rfl⟩, hψ_close⟩ :=
    purePosDef_compactUniform_of_mem_closure_convexHull μ h1_ext hmem hK (ε := ε ^ 2 / 2)
      (by positivity)
  refine ⟨u, hu_norm, fun g hg ↦ ?_⟩
  have hsq : ‖π g u - u‖ ^ 2 < ε ^ 2 := by
    rw [norm_rep_sub_self_sq_of_norm_eq_one hπ hu_norm g]
    have hre : 1 - (diagMatrixCoeff π u g).re ≤ ‖diagMatrixCoeff π u g - 1‖ := by
      have h1 : 1 - (diagMatrixCoeff π u g).re = (-(diagMatrixCoeff π u g - 1)).re := by simp
      rw [h1]
      exact (Complex.re_le_norm _).trans_eq (norm_neg _)
    linarith [hψ_close g hg]
  nlinarith [norm_nonneg (π g u - u)]

/-- Compactly almost-invariant unit vectors transfer forward along weak containment into any
strongly continuous unitary representation of a locally compact Hausdorff group. -/
theorem HasCompactAlmostInvariantVectors.of_weaklyContained_left {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (hσ : σ.IsUnitary) (hcσ : IsStronglyContinuousRep σ)
    (hπ : HasCompactAlmostInvariantVectors π) (hw : WeaklyContained π σ) :
    HasCompactAlmostInvariantVectors σ :=
  (weaklyContained_trivial_iff_hasCompactAlmostInvariantVectors hσ hcσ).mp
    ((weaklyContained_trivial_of_hasCompactAlmostInvariantVectors hπ).trans hw)

end WeakContainmentTrivialEquiv

/-! ### Reiter's $(P_2)$ property and the Hulanicki--Reiter theorem -/

section ReiterP2AndHulanicki

/-- **Reiter's $(P_2)$ property** for a left-invariant measure $\mu$ on a topological group $G$:
for every compact $K \subseteq G$ and every $\varepsilon > 0$, there exists a unit vector
$f \in L^2(G, \mu)$ which is $\mu$-almost everywhere real-valued and nonnegative such that
$\|\lambda_G(g)f - f\|_2 < \varepsilon$ for all $g \in K$. -/
def HasReiterP2 {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] : Prop :=
  ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ f : Lp ℂ 2 μ, ‖f‖ = 1 ∧ (∀ᵐ x ∂μ, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
      ∀ g ∈ K, ‖μ.leftRegular ℂ ℂ 2 g f - f‖ < ε

/-- Characterization of Reiter's $(P_2)$ property. -/
theorem hasReiterP2_iff {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    HasReiterP2 μ ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ f : Lp ℂ 2 μ, ‖f‖ = 1 ∧ (∀ᵐ x ∂μ, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
          ∀ g ∈ K, ‖μ.leftRegular ℂ ℂ 2 g f - f‖ < ε :=
  Iff.rfl

private lemma lp_norm_eq_of_ae_norm_eq {G E₁ E₂ : Type*} [MeasurableSpace G] {μ : Measure G}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (f : Lp E₁ 2 μ) (h : Lp E₂ 2 μ)
    (hae : ∀ᵐ x ∂μ, ‖f x‖ = ‖h x‖) : ‖f‖ = ‖h‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable h) hae

private lemma lp_norm_le_of_ae_norm_le {G E₁ E₂ : Type*} [MeasurableSpace G] {μ : Measure G}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (f : Lp E₁ 2 μ) (h : Lp E₂ 2 μ)
    (hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖h x‖) : ‖f‖ ≤ ‖h‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top h).ne
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable f) hae)

private lemma norm_leftRegular_sub_le_of_ae {G 𝕜₁ 𝕜₂ E₁ E₂ : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [NormedRing 𝕜₁] [NormedAddCommGroup E₁] [Module 𝕜₁ E₁] [IsBoundedSMul 𝕜₁ E₁]
    [NormedRing 𝕜₂] [NormedAddCommGroup E₂] [Module 𝕜₂ E₂] [IsBoundedSMul 𝕜₂ E₂]
    {f₁ : Lp E₁ 2 μ} {f₂ : Lp E₂ 2 μ} {φ₁ : G → E₁} {φ₂ : G → E₂}
    (h₁ : (f₁ : G → E₁) =ᵐ[μ] φ₁) (h₂ : (f₂ : G → E₂) =ᵐ[μ] φ₂) (g : G)
    (hpt : ∀ᵐ x ∂μ, ‖φ₁ (g⁻¹ * x) - φ₁ x‖ ≤ ‖φ₂ (g⁻¹ * x) - φ₂ x‖) :
    ‖μ.leftRegular 𝕜₁ E₁ 2 g f₁ - f₁‖ ≤ ‖μ.leftRegular 𝕜₂ E₂ 2 g f₂ - f₂‖ := by
  refine lp_norm_le_of_ae_norm_le _ _ ?_
  have hqmp := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub (μ.leftRegular 𝕜₁ E₁ 2 g f₁) f₁,
    Lp.coeFn_sub (μ.leftRegular 𝕜₂ E₂ 2 g f₂) f₂,
    μ.coeFn_leftRegular (𝕜 := 𝕜₁) (E := E₁) (p := 2) g f₁,
    μ.coeFn_leftRegular (𝕜 := 𝕜₂) (E := E₂) (p := 2) g f₂,
    h₁, h₂, hqmp.ae_eq_comp h₁, hqmp.ae_eq_comp h₂, hpt] with
      x hx1 hx2 hx3 hx4 hfx1 hfx2 hsh1 hsh2 hle
  change (f₁ : G → E₁) (g⁻¹ * x) = φ₁ (g⁻¹ * x) at hsh1
  change (f₂ : G → E₂) (g⁻¹ * x) = φ₂ (g⁻¹ * x) at hsh2
  rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply, hx3, hx4, hfx1, hfx2, hsh1, hsh2]
  exact hle

/-- Real-valued $L^2(G, \mathbb{R}, \mu)$ characterization of Reiter's $(P_2)$ property. -/
theorem hasReiterP2_iff_realLp {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    HasReiterP2 μ ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ f : Lp ℝ 2 μ, ‖f‖ = 1 ∧ (0 ≤ᵐ[μ] f) ∧
          ∀ g ∈ K, ‖μ.leftRegular ℝ ℝ 2 g f - f‖ < ε := by
  constructor
  · intro hP2 K hK ε hε
    obtain ⟨f, hf_norm, hf_real, hf_lt⟩ := hP2 K hK ε hε
    have hr_mem : MemLp (fun x ↦ (f x).re) 2 μ := Complex.reCLM.comp_memLp f
    let r : Lp ℝ 2 μ := hr_mem.toLp (fun x ↦ (f x).re)
    have hr_ae : (r : G → ℝ) =ᵐ[μ] fun x ↦ (f x).re := MemLp.coeFn_toLp hr_mem
    have hf_ae_re : (f : G → ℂ) =ᵐ[μ] fun x ↦ ((f x).re : ℂ) := by
      filter_upwards [hf_real] with x ⟨him, _⟩
      exact Complex.ext rfl (by simp [him])
    have hr_norm : ‖r‖ = 1 := by
      rw [← hf_norm]
      refine lp_norm_eq_of_ae_norm_eq r f ?_
      filter_upwards [hr_ae, hf_ae_re] with x hrx hfx
      rw [hrx]
      conv_rhs => rw [hfx]
      rw [Complex.norm_real]
    have hr_nn : 0 ≤ᵐ[μ] r := by
      filter_upwards [hr_ae, hf_real] with x hrx ⟨_, hre⟩
      simpa [hrx] using hre
    refine ⟨r, hr_norm, hr_nn, fun g hg ↦ ?_⟩
    have hle : ‖μ.leftRegular ℝ ℝ 2 g r - r‖ ≤ ‖μ.leftRegular ℂ ℂ 2 g f - f‖ :=
      norm_leftRegular_sub_le_of_ae hr_ae hf_ae_re g <| Filter.Eventually.of_forall fun x ↦ by
        rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hle.trans_lt (hf_lt g hg)
  · intro hReal K hK ε hε
    obtain ⟨r, hr_norm, hr_nn, hr_lt⟩ := hReal K hK ε hε
    have hf_mem : MemLp (fun x ↦ ((r x : ℝ) : ℂ)) 2 μ :=
      Complex.ofRealCLM.comp_memLp r
    let f : Lp ℂ 2 μ := hf_mem.toLp (fun x ↦ ((r x : ℝ) : ℂ))
    have hf_ae : (f : G → ℂ) =ᵐ[μ] fun x ↦ ((r x : ℝ) : ℂ) := MemLp.coeFn_toLp hf_mem
    have hf_norm : ‖f‖ = 1 := by
      rw [← hr_norm]
      refine lp_norm_eq_of_ae_norm_eq f r ?_
      filter_upwards [hf_ae] with x hfx
      rw [hfx, Complex.norm_real]
    have hf_real : ∀ᵐ x ∂μ, (f x).im = 0 ∧ 0 ≤ (f x).re := by
      filter_upwards [hf_ae, hr_nn] with x hfx hnn
      rw [hfx]
      exact ⟨Complex.ofReal_im _, by simpa using hnn⟩
    refine ⟨f, hf_norm, hf_real, fun g hg ↦ ?_⟩
    have hle : ‖μ.leftRegular ℂ ℂ 2 g f - f‖ ≤ ‖μ.leftRegular ℝ ℝ 2 g r - r‖ :=
      norm_leftRegular_sub_le_of_ae hf_ae Filter.EventuallyEq.rfl g <|
        Filter.Eventually.of_forall fun x ↦ by
          rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hle.trans_lt (hr_lt g hg)

/-- **Modulus-contraction equivalence**: Reiter's $(P_2)$ property holds for $\mu$ if and only if
the left-regular representation $\lambda_G$ on $L^2(G, \mu)$ has compactly almost-invariant unit
vectors. -/
theorem hasReiterP2_iff_hasCompactAlmostInvariantVectors_leftRegular {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
    [μ.IsMulLeftInvariant] :
    HasReiterP2 μ ↔ HasCompactAlmostInvariantVectors (μ.leftRegular ℂ ℂ 2) := by
  rw [hasCompactAlmostInvariantVectors_iff]
  constructor
  · intro hP2 K hK ε hε
    obtain ⟨f, hf_norm, _, hf_lt⟩ := hP2 K hK ε hε
    exact ⟨f, hf_norm, hf_lt⟩
  · intro hAIV K hK ε hε
    obtain ⟨f, hf_norm, hf_lt⟩ := hAIV K hK ε hε
    have haf_mem : MemLp (fun x ↦ (‖f x‖ : ℂ)) 2 μ :=
      Complex.ofRealCLM.comp_memLp' (Lp.memLp f).norm
    let af : Lp ℂ 2 μ := haf_mem.toLp (fun x ↦ (‖f x‖ : ℂ))
    have haf_ae : (af : G → ℂ) =ᵐ[μ] fun x ↦ (‖f x‖ : ℂ) := MemLp.coeFn_toLp haf_mem
    have haf_norm : ‖af‖ = 1 := by
      rw [← hf_norm]
      refine lp_norm_eq_of_ae_norm_eq af f ?_
      filter_upwards [haf_ae] with x hax
      rw [hax, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have haf_real : ∀ᵐ x ∂μ, (af x).im = 0 ∧ 0 ≤ (af x).re := by
      filter_upwards [haf_ae] with x hax
      rw [hax]
      exact ⟨Complex.ofReal_im _, by simp⟩
    refine ⟨af, haf_norm, haf_real, fun g hg ↦ ?_⟩
    have hle : ‖μ.leftRegular ℂ ℂ 2 g af - af‖ ≤ ‖μ.leftRegular ℂ ℂ 2 g f - f‖ :=
      norm_leftRegular_sub_le_of_ae haf_ae Filter.EventuallyEq.rfl g <|
        Filter.Eventually.of_forall fun x ↦ by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact abs_norm_sub_norm_le (f (g⁻¹ * x)) (f x)
    exact hle.trans_lt (hf_lt g hg)

/-- Reiter's $(P_2)$ property directly implies compactly almost-invariant unit vectors for
`μ.leftRegular ℂ ℂ 2`. -/
theorem HasReiterP2.hasCompactAlmostInvariantVectors_leftRegular {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] (h : HasReiterP2 μ) :
    HasCompactAlmostInvariantVectors (μ.leftRegular ℂ ℂ 2) :=
  (hasReiterP2_iff_hasCompactAlmostInvariantVectors_leftRegular μ).mp h

private lemma isUnitarilyEquivRep_trivial_punitLp (G : Type u) [Group G] :
    IsUnitarilyEquivRep (ContRepresentation.trivial ℂ G ℂ)
      (ContRepresentation.trivial ℂ G (lp (fun _ : PUnit.{u + 1} ↦ ℂ) 2)) := by
  let e : ℂ ≃ₗ[ℂ] lp (fun _ : PUnit.{u + 1} ↦ ℂ) 2 :=
    { toFun := fun c ↦ lp.single 2 PUnit.unit c
      invFun := fun x ↦ x PUnit.unit
      left_inv := fun c ↦ by simp [lp.single_apply]
      right_inv := fun x ↦ by
        apply lp.ext; funext p; cases p; simp [lp.single_apply]
      map_add' := fun a b ↦ by
        apply lp.ext; funext p; cases p; simp [lp.single_apply]
      map_smul' := fun c a ↦ by
        apply lp.ext; funext p; cases p; simp [lp.single_apply] }
  let U : ℂ ≃ₗᵢ[ℂ] lp (fun _ : PUnit.{u + 1} ↦ ℂ) 2 :=
    { toLinearEquiv := e
      norm_map' := fun c ↦ by
        change ‖lp.single (E := fun _ : PUnit.{u + 1} ↦ ℂ) (2 : ℝ≥0∞) PUnit.unit c‖ = ‖c‖
        rw [lp.norm_single (by norm_num)] }
  rw [isUnitarilyEquivRep_iff]
  exact ⟨U, fun _ _ ↦ rfl⟩

/-- **Hulanicki--Reiter equivalence theorem**: for a locally compact Hausdorff topological group $G$
with left Haar measure $\mu$ (inner regular on sets of finite measure), the following four
properties are mutually equivalent:
1. Reiter's $(P_2)$ property `HasReiterP2 μ`;
2. the left-regular representation $\lambda_G$ has compactly almost-invariant unit vectors;
3. the trivial representation $1_G$ is weakly contained in $\lambda_G$;
4. every strongly continuous unitary representation $\pi$ of $G$ on a Hilbert space in `Type u`
   is weakly contained in $\lambda_G$. -/
theorem hulanickiReiter_trivialWeaklyInRegular_iff {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] :
    (HasReiterP2 μ ↔ HasCompactAlmostInvariantVectors (μ.leftRegular ℂ ℂ 2)) ∧
    (HasCompactAlmostInvariantVectors (μ.leftRegular ℂ ℂ 2) ↔
      WeaklyContained (ContRepresentation.trivial ℂ G ℂ) (μ.leftRegular ℂ ℂ 2)) ∧
    (WeaklyContained (ContRepresentation.trivial ℂ G ℂ) (μ.leftRegular ℂ ℂ 2) ↔
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : ContRepresentation ℂ G H),
        π.IsUnitary → IsStronglyContinuousRep π →
          WeaklyContained π (μ.leftRegular ℂ ℂ 2)) := by
  refine ⟨hasReiterP2_iff_hasCompactAlmostInvariantVectors_leftRegular μ,
    (weaklyContained_trivial_iff_hasCompactAlmostInvariantVectors (isUnitary_leftRegular μ)
      (isStronglyContinuousRep_leftRegular μ)).symm, ?_⟩
  constructor
  · intro h1 H _ _ _ π hπ hc
    exact weaklyContained_leftRegular_of_trivialWeaklyInRegular μ h1 hπ hc
  · intro hall
    have htriv := hall (ContRepresentation.trivial ℂ G (lp (fun _ : PUnit.{u + 1} ↦ ℂ) 2))
      ContRepresentation.isUnitary_trivial isStronglyContinuousRep_trivial
    exact (IsUnitarilyEquivRep.weaklyContained_left_iff
      (isUnitarilyEquivRep_trivial_punitLp G)).mpr htriv

end ReiterP2AndHulanicki

/-! ### Compact group amenability and witnesses -/

section CompactAmenabilityAndWitnesses

/-- Every compact Hausdorff topological group with left Haar measure satisfies Reiter's $(P_2)$
property, witnessed by the normalized constant function $\mu(G)^{-1/2} \mathbf{1}_G$. -/
theorem hasReiterP2_of_compactSpace {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    HasReiterP2 μ := by
  have hfin : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  have huniv_pos : 0 < μ Set.univ := isOpen_univ.measure_pos μ ⟨1, trivial⟩
  have hne : NeZero μ := ⟨fun h0 ↦ by simp [h0] at huniv_pos⟩
  have hreal_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos huniv_pos.ne' (measure_lt_top μ Set.univ).ne
  let r : ℝ := ((μ Set.univ).toReal.sqrt)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hreal_pos)
  let c : ℂ := (r : ℂ)
  let f₀ : Lp ℂ 2 μ := Lp.const 2 μ c
  have hf₀_ae : (f₀ : G → ℂ) =ᵐ[μ] fun _ ↦ c := Lp.coeFn_const 2 μ c
  have hf₀_inv : ∀ g : G, μ.leftRegular ℂ ℂ 2 g f₀ = f₀ := fun g ↦ by
    apply Lp.ext
    have h1 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) (p := 2) g f₀
    have h2 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp hf₀_ae
    filter_upwards [h1, h2, hf₀_ae] with x hx1 hx2 hx3
    change (f₀ : G → ℂ) (g⁻¹ * x) = c at hx2
    rw [hx1, hx2, hx3]
  have hf₀_norm : ‖f₀‖ = 1 := by
    rw [Lp.norm_const 2 μ c (by norm_num)]
    have hcn : ‖c‖ = r := by
      simp only [c, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have h2 : (1 : ℝ) / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [hcn, h2, Measure.real_def, ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hreal_pos).ne'
  have hf₀_real : ∀ᵐ x ∂μ, (f₀ x).im = 0 ∧ 0 ≤ (f₀ x).re := by
    filter_upwards [hf₀_ae] with x hx
    rw [hx]
    exact ⟨Complex.ofReal_im r, by simpa [c] using hr_pos.le⟩
  intro K _ ε hε
  refine ⟨f₀, hf₀_norm, hf₀_real, fun g _ ↦ ?_⟩
  rw [hf₀_inv g, sub_self, norm_zero]
  exact hε

/-- On any compact Hausdorff topological group, the trivial representation $1_G$ is weakly
contained in the left-regular representation $\lambda_G$. -/
theorem weaklyContained_trivial_leftRegular_of_compactSpace {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    WeaklyContained (ContRepresentation.trivial ℂ G ℂ) (μ.leftRegular ℂ ℂ 2) :=
  weaklyContained_trivial_of_hasCompactAlmostInvariantVectors
    (hasReiterP2_of_compactSpace μ).hasCompactAlmostInvariantVectors_leftRegular

private theorem hulanickiReiter_zmodTwo_witness :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : MeasurableSpace G := ⊤
    let _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
    let μ : Measure G := Measure.count
    let χ : G → ℂ := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
    ∃ (_ : μ.IsMulLeftInvariant) (signRep : ContRepresentation ℂ G ℂ) (_ : signRep.IsUnitary),
      (∀ g : G, signRep g 1 = χ g) ∧
      HasReiterP2 μ ∧
      HasCompactAlmostInvariantVectors (μ.leftRegular ℂ ℂ 2) ∧
      WeaklyContained (ContRepresentation.trivial ℂ G ℂ) (μ.leftRegular ℂ ℂ 2) ∧
      ¬ HasCompactAlmostInvariantVectors signRep ∧
      ¬ WeaklyContained (ContRepresentation.trivial ℂ G ℂ) signRep := by
  classical
  intro G mTop mMeas mDisc μ χ
  have instDisc : DiscreteTopology G := ⟨rfl⟩
  have instBorel : BorelSpace G :=
    ⟨(eq_top_iff.mpr fun s _ ↦ MeasurableSpace.measurableSet_generateFrom trivial).symm⟩
  have instTopGrp : IsTopologicalGroup G := {}
  have instComp : CompactSpace G := inferInstance
  have hcount_inv : μ.IsMulLeftInvariant := inferInstance
  have hcount_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.count_apply_finite Set.univ (Set.toFinite _)]
    exact ENNReal.natCast_lt_top _⟩
  have hcount_openpos : μ.IsOpenPosMeasure := ⟨fun U _ ⟨x, hx⟩ ↦ by
    rw [Measure.count_apply_finite _ (Set.toFinite _)]
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩)⟩
  have hcount_haar : μ.IsHaarMeasure := {}
  have hχ_mul : ∀ g h : G, χ (g * h) = χ g * χ h := fun g h ↦ by
    change (if Multiplicative.toAdd g + Multiplicative.toAdd h = 0 then (1 : ℂ) else -1) =
      (if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1) *
      (if Multiplicative.toAdd h = 0 then (1 : ℂ) else -1)
    have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hval (Multiplicative.toAdd g) with ha | ha <;>
      rcases hval (Multiplicative.toAdd h) with hb | hb <;> simp [ha, hb, h10, h11]
  have hχ_norm : ∀ g : G, ‖χ g‖ = 1 := fun g ↦ by dsimp [χ]; split_ifs <;> simp
  let signRep : ContRepresentation ℂ G ℂ := ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ χ g • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp [χ]
      map_mul' := fun g h ↦ by
        ext; change χ (g * h) * 1 = χ g * (χ h * 1); rw [hχ_mul]; ring }
  have hsign : signRep.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g z ↦ by
      change ‖χ g • z‖ = ‖z‖
      rw [norm_smul, hχ_norm, one_mul]
  have hP2 : HasReiterP2 μ := hasReiterP2_of_compactSpace μ
  have hAIV : HasCompactAlmostInvariantVectors (μ.leftRegular ℂ ℂ 2) :=
    hP2.hasCompactAlmostInvariantVectors_leftRegular
  have hWeak : WeaklyContained (ContRepresentation.trivial ℂ G ℂ) (μ.leftRegular ℂ ℂ 2) :=
    weaklyContained_trivial_of_hasCompactAlmostInvariantVectors hAIV
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hχ_g₁ : χ g₁ = -1 := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [χ, g₁, h10]
  have hno_aiv : ¬ HasCompactAlmostInvariantVectors signRep := fun h ↦ by
    obtain ⟨ξ, hξ_norm, hξ_lt⟩ :=
      (hasCompactAlmostInvariantVectors_iff signRep).mp h {g₁} isCompact_singleton 1 zero_lt_one
    have hlt := hξ_lt g₁ (Set.mem_singleton g₁)
    have hact : signRep g₁ ξ - ξ = -(2 : ℂ) * ξ := by
      change χ g₁ * ξ - ξ = -(2 : ℂ) * ξ
      rw [hχ_g₁]; ring
    rw [hact, norm_mul, norm_neg, Complex.norm_ofNat, hξ_norm, mul_one] at hlt
    linarith
  have hno_weak : ¬ WeaklyContained (ContRepresentation.trivial ℂ G ℂ) signRep := fun hw ↦ by
    obtain ⟨ξ, hξ_norm, hξ_lt⟩ :=
      exists_isAlmostInvariantVec_of_finite_of_weaklyContained_trivial hsign hw {g₁} zero_lt_one
    have hlt := hξ_lt g₁ (by simp)
    have hact : signRep g₁ ξ - ξ = -(2 : ℂ) * ξ := by
      change χ g₁ * ξ - ξ = -(2 : ℂ) * ξ
      rw [hχ_g₁]; ring
    rw [hact, norm_mul, norm_neg, Complex.norm_ofNat, hξ_norm, mul_one] at hlt
    linarith
  exact ⟨hcount_inv, signRep, hsign, fun g ↦ by change χ g * 1 = χ g; ring,
    hP2, hAIV, hWeak, hno_aiv, hno_weak⟩

example :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : MeasurableSpace G := ⊤
    let _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
    let μ : Measure G := Measure.count
    let χ : G → ℂ := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
    ∃ (_ : μ.IsMulLeftInvariant) (signRep : ContRepresentation ℂ G ℂ) (_ : signRep.IsUnitary),
      (∀ g : G, signRep g 1 = χ g) ∧
      HasReiterP2 μ ∧
      HasCompactAlmostInvariantVectors (μ.leftRegular ℂ ℂ 2) ∧
      WeaklyContained (ContRepresentation.trivial ℂ G ℂ) (μ.leftRegular ℂ ℂ 2) ∧
      ¬ HasCompactAlmostInvariantVectors signRep ∧
      ¬ WeaklyContained (ContRepresentation.trivial ℂ G ℂ) signRep :=
  hulanickiReiter_zmodTwo_witness

end CompactAmenabilityAndWitnesses

end PaperLib.Topology.TopologicalGroup
