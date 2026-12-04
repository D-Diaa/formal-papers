module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Basic

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Affine Kolmogorov Widths, Weak Greedy Convergence, and Real-Analytic Width Decay

This module develops three pillars of reduced-basis approximation theory:

1. **Affine Kolmogorov $n$-widths (`namespace PaperLib.Metric`)**: worst-case affine approximation
   error `PaperLib.Metric.worstAffineApproxError`, translation identification with
   `AffineSubspace.mk'`, the affine Kolmogorov $n$-width `PaperLib.Metric.affineKolmogorovWidth`,
   basic calculus, and the linear–affine width equivalence sandwich
   `d_{n+1}(S) ≤ d_n^{\mathrm{aff}}(S) ≤ d_n(S)`.
2. **Weak greedy convergence rates in real Hilbert spaces (`namespace PaperLib.ReducedOrder`)**:
   orthogonal-complement reduction for arbitrary initial subspaces admitting orthogonal projection,
   stability of `Submodule.HasOrthogonalProjection` under finite-dimensional enrichment, the
   DeVore–Petrova–Wojtaszczyk (2013, Corollary 3.3) direct width-to-greedy bound and
   sub-exponential/exponential rate preservation in both `0`-based and `1`-based indexing, and the
   a posteriori error-indicator equivalence lemma.
3. **Sub-exponential Kolmogorov width decay of real-analytic maps**
   (`namespace PaperLib.ReducedOrder`): multinomial grouping of convergent formal multilinear power
   series on compact subsets of `EuclideanSpace ℝ (Fin d)` yielding
   `d_n(F '' K) ≤ α₀ exp(-α₁ n^{1/d})`, compact axis-aligned hyperrectangles
   `PaperLib.ReducedOrder.hyperrectangle`, analytic parametric manifold width decay, and concrete
   benchmark witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `PaperLib.Metric.worstAffineApproxError`, `PaperLib.Metric.worstAffineApproxError_def`,
  `PaperLib.Metric.worstAffineApproxError_zero_left`,
  `PaperLib.Metric.bddAbove_image_infDist_sub_of_isBounded`,
  `PaperLib.Metric.worstAffineApproxError_nonneg`, `PaperLib.Metric.worstAffineApproxError_le`,
  `PaperLib.Metric.infDist_affineSubspace_mk'_eq`,
  `PaperLib.Metric.worstAffineApproxError_eq_sSup_infDist_mk'`,
  `PaperLib.Metric.affineKolmogorovWidth`, `PaperLib.Metric.affineKolmogorovWidth_def`,
  `PaperLib.Metric.affineKolmogorovWidth_nonneg`, `PaperLib.Metric.affineKolmogorovWidth_empty`,
  `PaperLib.Metric.affineKolmogorovWidth_antitone`,
  `PaperLib.Metric.affineKolmogorovWidth_mono_set`,
  `PaperLib.Metric.affineKolmogorovWidth_le_kolmogorovWidth`,
  `PaperLib.Metric.kolmogorovWidth_succ_le_affineKolmogorovWidth`: affine widths and sandwich.
* `PaperLib.ReducedOrder.hasOrthogonalProjection_sup_finite`,
  `PaperLib.ReducedOrder.infDist_eq_infDist_orthogonal_starProjection`,
  `PaperLib.ReducedOrder.worstApproxError_eq_worstApproxError_orthogonal_starProjection`,
  `PaperLib.ReducedOrder.kolmogorovWidth_image_orthogonal_starProjection_le`,
  `PaperLib.ReducedOrder.worstApproxError_two_mul_sub_one_le_of_weakGreedy_zero`,
  `PaperLib.ReducedOrder.worstApproxError_two_mul_le_of_weakGreedy_zero`,
  `PaperLib.ReducedOrder.worstApproxError_le_exp_of_weakGreedy_zero`,
  `PaperLib.ReducedOrder.worstApproxError_two_mul_le_of_weakGreedy`,
  `PaperLib.ReducedOrder.worstApproxError_le_exp_of_weakGreedy`,
  `PaperLib.ReducedOrder.weakGreedyStep_of_indicator_equiv`: Hilbert-space weak greedy rates.
* `PaperLib.ReducedOrder.exists_kolmogorovWidth_le_exp_of_analyticOnNhd`,
  `PaperLib.ReducedOrder.exists_kolmogorovWidth_le_exp_of_analyticOn_open`,
  `PaperLib.ReducedOrder.hyperrectangle`, `PaperLib.ReducedOrder.isCompact_hyperrectangle`,
  `PaperLib.ReducedOrder.convex_hyperrectangle`, `PaperLib.ReducedOrder.nonempty_hyperrectangle`,
  `PaperLib.ReducedOrder.uniqueDiffOn_hyperrectangle`,
  `PaperLib.ReducedOrder.exists_kolmogorovWidth_le_exp_of_analyticOnNhd_hyperrectangle`,
  `PaperLib.ReducedOrder.exists_kolmogorovWidth_le_exp_of_param_hyperrectangle`: analytic decay.
* `PaperLib.ReducedOrder.kolmogorovWidth_translatedUnitSegment_zero`,
  `PaperLib.ReducedOrder.affineKolmogorovWidth_translatedUnitSegment_zero`,
  `PaperLib.ReducedOrder.affineKolmogorovWidth_translatedUnitSegment_one`,
  `PaperLib.ReducedOrder.affineKolmogorovWidth_lt_kolmogorovWidth_translatedUnitSegment`,
  `PaperLib.ReducedOrder.exists_kolmogorovWidth_le_exp_expMap_unitSquare`,
  `PaperLib.ReducedOrder.exists_weakGreedy_witness_euclideanTwo`: `EuclideanSpace ℝ (Fin 2)`
  witnesses.
-/

public section

open scoped NNReal ENNReal RealInnerProductSpace Matrix Cardinal

private lemma infDist_le_infDist_of_forall {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {x : α} {s : Set α} {y : β} {t : Set β} (ht : t.Nonempty)
    (h : ∀ z ∈ t, Metric.infDist x s ≤ dist y z) :
    Metric.infDist x s ≤ Metric.infDist y t := by
  have : Nonempty t := ht.to_subtype
  conv_rhs => rw [Metric.infDist_eq_iInf]
  exact le_ciInf fun z ↦ h z.1 z.2

/-! ### Part 1: Affine Kolmogorov $n$-Widths -/

namespace PaperLib.Metric

open _root_.Metric

section WorstAffineApproxErrorSemiring

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Worst-case affine approximation error of a subset `S : Set E` by the translated submodule
`x₀ + V`, defined as `sSup ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S)`. -/
noncomputable def worstAffineApproxError (S : Set E) (x₀ : E) (V : Submodule 𝕜 E) : ℝ :=
  sSup ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S)

/-- Definitional formula for `PaperLib.Metric.worstAffineApproxError`. -/
theorem worstAffineApproxError_def (S : Set E) (x₀ : E) (V : Submodule 𝕜 E) :
    worstAffineApproxError S x₀ V =
      sSup ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S) := by
  rfl

@[simp, grind =]
theorem worstAffineApproxError_zero_left (S : Set E) (V : Submodule 𝕜 E) :
    worstAffineApproxError S 0 V = worstApproxError S V := by
  simp [worstAffineApproxError_def, worstApproxError_def]

/-- On any bounded subset `S : Set E`, the shifted distances `Metric.infDist (x - x₀) (V : Set E)`
are bounded above for every anchor `x₀ : E` and submodule `V : Submodule 𝕜 E`. -/
theorem bddAbove_image_infDist_sub_of_isBounded {S : Set E} (hS : Bornology.IsBounded S)
    (x₀ : E) (V : Submodule 𝕜 E) :
    BddAbove ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S) := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall x₀
  refine ⟨C, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ ?_⟩
  have hxC : dist (x - x₀) 0 ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hx
  exact (Metric.infDist_le_dist_of_mem (V.zero_mem : (0 : E) ∈ (V : Set E))).trans hxC

/-- The worst-case affine approximation error is always nonnegative. -/
theorem worstAffineApproxError_nonneg (S : Set E) (x₀ : E) (V : Submodule 𝕜 E) :
    0 ≤ worstAffineApproxError S x₀ V :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Metric.infDist_nonneg

/-- A nonnegative uniform bound on shifted point-to-subspace distances over `S` bounds
`PaperLib.Metric.worstAffineApproxError S x₀ V`. -/
theorem worstAffineApproxError_le {S : Set E} {x₀ : E} {V : Submodule 𝕜 E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, Metric.infDist (x - x₀) (V : Set E) ≤ r) :
    worstAffineApproxError S x₀ V ≤ r :=
  Real.sSup_le (fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h x hx) hr

/-- Every `x ∈ S` has shifted distance `Metric.infDist (x - x₀) V` at most
`PaperLib.Metric.worstAffineApproxError S x₀ V`, provided the distance image is bounded above. -/
theorem infDist_sub_le_worstAffineApproxError {S : Set E} {x₀ : E} {V : Submodule 𝕜 E}
    (hbdd : BddAbove ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S))
    {x : E} (hx : x ∈ S) :
    Metric.infDist (x - x₀) (V : Set E) ≤ worstAffineApproxError S x₀ V :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Characterization of upper bounds on `PaperLib.Metric.worstAffineApproxError S x₀ V` for nonempty
subsets with bounded shifted distance image. -/
theorem worstAffineApproxError_le_iff {S : Set E} {x₀ : E} {V : Submodule 𝕜 E} (hS : S.Nonempty)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S)) {r : ℝ} :
    worstAffineApproxError S x₀ V ≤ r ↔
      ∀ x ∈ S, Metric.infDist (x - x₀) (V : Set E) ≤ r := by
  rw [worstAffineApproxError_def, csSup_le_iff hbdd (hS.image _), Set.forall_mem_image]

@[simp]
theorem worstAffineApproxError_empty (x₀ : E) (V : Submodule 𝕜 E) :
    worstAffineApproxError (∅ : Set E) x₀ V = 0 := by
  simp [worstAffineApproxError_def]

/-- Worst-case affine approximation error is monotone in `S` when the larger set has bounded
shifted distance image. -/
theorem worstAffineApproxError_mono_set {S₁ S₂ : Set E} {x₀ : E} {V : Submodule 𝕜 E}
    (hsub : S₁ ⊆ S₂)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S₂)) :
    worstAffineApproxError S₁ x₀ V ≤ worstAffineApproxError S₂ x₀ V :=
  worstAffineApproxError_le (worstAffineApproxError_nonneg S₂ x₀ V) fun _ hx ↦
    infDist_sub_le_worstAffineApproxError hbdd (hsub hx)

/-- Worst-case affine approximation error is antitone in the direction submodule `V` when the
smaller submodule has bounded shifted distance image. -/
theorem worstAffineApproxError_anti_subspace {S : Set E} {x₀ : E} {V₁ V₂ : Submodule 𝕜 E}
    (hV : V₁ ≤ V₂)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist (x - x₀) (V₁ : Set E)) '' S)) :
    worstAffineApproxError S x₀ V₂ ≤ worstAffineApproxError S x₀ V₁ :=
  worstAffineApproxError_le (worstAffineApproxError_nonneg S x₀ V₁) fun _ hx ↦
    (Metric.infDist_le_infDist_of_subset hV ⟨0, V₁.zero_mem⟩).trans
      (infDist_sub_le_worstAffineApproxError hbdd hx)

end WorstAffineApproxErrorSemiring

section WorstAffineApproxErrorRing

variable {𝕜 E : Type*} [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Translation invariance identifies the distance from `x` to the affine subspace
`AffineSubspace.mk' x₀ V` with `Metric.infDist (x - x₀) (V : Set E)`. -/
theorem infDist_affineSubspace_mk'_eq (x x₀ : E) (V : Submodule 𝕜 E) :
    Metric.infDist x ((AffineSubspace.mk' x₀ V : AffineSubspace 𝕜 E) : Set E) =
      Metric.infDist (x - x₀) (V : Set E) := by
  refine le_antisymm (infDist_le_infDist_of_forall ⟨0, V.zero_mem⟩ fun v hv ↦ ?_)
    (infDist_le_infDist_of_forall (AffineSubspace.mk'_nonempty x₀ V) fun q hq ↦ ?_)
  · have hmem : x₀ + v ∈ ((AffineSubspace.mk' x₀ V : AffineSubspace 𝕜 E) : Set E) := by
      simpa [AffineSubspace.mem_mk'] using hv
    exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (by simp [dist_eq_norm, sub_sub])
  · have hqV : q - x₀ ∈ V := by simpa [AffineSubspace.mem_mk'] using hq
    exact (Metric.infDist_le_dist_of_mem hqV).trans_eq
      (by simp [dist_eq_norm, sub_sub_sub_cancel_right])

/-- `PaperLib.Metric.worstAffineApproxError S x₀ V` coincides with the supremum of
point-to-affine-subspace distances `Metric.infDist x (AffineSubspace.mk' x₀ V)` over `x ∈ S`. -/
theorem worstAffineApproxError_eq_sSup_infDist_mk' (S : Set E) (x₀ : E) (V : Submodule 𝕜 E) :
    worstAffineApproxError S x₀ V =
      sSup ((fun x ↦
        Metric.infDist x ((AffineSubspace.mk' x₀ V : AffineSubspace 𝕜 E) : Set E)) '' S) := by
  simp_rw [worstAffineApproxError_def, infDist_affineSubspace_mk'_eq]

end WorstAffineApproxErrorRing

section AffineKolmogorovWidthSemiring

/-- The affine Kolmogorov $n$-width of a subset `S : Set E` over a scalar semiring `𝕜`: the infimum
of `PaperLib.Metric.worstAffineApproxError S x₀ V` over all anchors `x₀ : E` and `𝕜`-submodules
`V ≤ E` of rank at most `n` with bounded shifted distance image. -/
noncomputable def affineKolmogorovWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (x₀ : E) (V : Submodule 𝕜 E), Module.rank 𝕜 V ≤ n ∧
    BddAbove ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S) ∧
    worstAffineApproxError S x₀ V = r }

/-- Definitional formula for `PaperLib.Metric.affineKolmogorovWidth`. -/
theorem affineKolmogorovWidth_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    affineKolmogorovWidth 𝕜 S n =
      sInf { r : ℝ | ∃ (x₀ : E) (V : Submodule 𝕜 E), Module.rank 𝕜 V ≤ n ∧
        BddAbove ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S) ∧
        worstAffineApproxError S x₀ V = r } := by
  rfl

private lemma bddBelow_affineKolmogorovWidthSet (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ (x₀ : E) (V : Submodule 𝕜 E), Module.rank 𝕜 V ≤ n ∧
      BddAbove ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S) ∧
      worstAffineApproxError S x₀ V = r } :=
  ⟨0, fun _ ⟨x₀, V, _, _, h⟩ ↦ h ▸ worstAffineApproxError_nonneg S x₀ V⟩

/-- The affine Kolmogorov $n$-width is always nonnegative. -/
theorem affineKolmogorovWidth_nonneg (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    0 ≤ affineKolmogorovWidth 𝕜 S n :=
  Real.sInf_nonneg fun _ ⟨x₀, V, _, _, h⟩ ↦ h ▸ worstAffineApproxError_nonneg S x₀ V

section ImplicitScalar

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Every anchor `x₀ : E` and direction submodule `V` of rank at most `n` with bounded shifted
distance image yields an upper bound on `PaperLib.Metric.affineKolmogorovWidth 𝕜 S n`. -/
theorem affineKolmogorovWidth_le_worstAffineApproxError {S : Set E} {n : ℕ} (x₀ : E)
    {V : Submodule 𝕜 E} (hV : Module.rank 𝕜 V ≤ n)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S)) :
    affineKolmogorovWidth 𝕜 S n ≤ worstAffineApproxError S x₀ V :=
  csInf_le (bddBelow_affineKolmogorovWidthSet 𝕜 S n) ⟨x₀, V, hV, hbdd, rfl⟩

/-- If `x₀ + V` with `Module.rank 𝕜 V ≤ n` approximates every `x ∈ S` within a nonnegative
tolerance `r`, then `PaperLib.Metric.affineKolmogorovWidth 𝕜 S n ≤ r`. -/
theorem affineKolmogorovWidth_le_of_forall_infDist_sub_le {S : Set E} {n : ℕ} (x₀ : E)
    {V : Submodule 𝕜 E} (hV : Module.rank 𝕜 V ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, Metric.infDist (x - x₀) (V : Set E) ≤ r) :
    affineKolmogorovWidth 𝕜 S n ≤ r :=
  (affineKolmogorovWidth_le_worstAffineApproxError x₀ hV
    ⟨r, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h x hx⟩).trans (worstAffineApproxError_le hr h)

end ImplicitScalar

end AffineKolmogorovWidthSemiring

section AffineKolmogorovWidthNontrivialSemiring

private lemma nonempty_affineKolmogorovWidthSet_of_isBounded (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [Nontrivial 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    { r : ℝ | ∃ (x₀ : E) (V : Submodule 𝕜 E), Module.rank 𝕜 V ≤ n ∧
      BddAbove ((fun x ↦ Metric.infDist (x - x₀) (V : Set E)) '' S) ∧
      worstAffineApproxError S x₀ V = r }.Nonempty :=
  ⟨worstAffineApproxError S 0 (⊥ : Submodule 𝕜 E), 0, ⊥, by simp,
    bddAbove_image_infDist_sub_of_isBounded hS 0 ⊥, rfl⟩

/-- Lower-bound characterization of `PaperLib.Metric.affineKolmogorovWidth 𝕜 S n` on bounded `S`. -/
theorem le_affineKolmogorovWidth_iff {𝕜 E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    {n : ℕ} {r : ℝ} :
    r ≤ affineKolmogorovWidth 𝕜 S n ↔
      ∀ (x₀ : E) (V : Submodule 𝕜 E), Module.rank 𝕜 V ≤ n →
        r ≤ worstAffineApproxError S x₀ V := by
  rw [affineKolmogorovWidth_def, le_csInf_iff (bddBelow_affineKolmogorovWidthSet 𝕜 S n)
    (nonempty_affineKolmogorovWidthSet_of_isBounded 𝕜 hS n)]
  exact ⟨fun h x₀ V hV ↦ h _ ⟨x₀, V, hV, bddAbove_image_infDist_sub_of_isBounded hS x₀ V, rfl⟩,
    fun h _ ⟨x₀, V, hV, _, hEq⟩ ↦ hEq ▸ h x₀ V hV⟩

@[simp]
theorem affineKolmogorovWidth_empty (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    affineKolmogorovWidth 𝕜 (∅ : Set E) n = 0 :=
  le_antisymm
    (affineKolmogorovWidth_le_of_forall_infDist_sub_le (0 : E)
      (V := (⊥ : Submodule 𝕜 E)) (by simp) le_rfl (by simp))
    (affineKolmogorovWidth_nonneg 𝕜 ∅ n)

/-- On any bounded subset `S`, the affine Kolmogorov $n$-width is antitone in `n`. -/
theorem affineKolmogorovWidth_antitone (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    Antitone (affineKolmogorovWidth 𝕜 S) := fun _ _ hmn ↦
  (le_affineKolmogorovWidth_iff hS).mpr fun x₀ V hV ↦
    affineKolmogorovWidth_le_worstAffineApproxError x₀ (hV.trans (by exact_mod_cast hmn))
      (bddAbove_image_infDist_sub_of_isBounded hS x₀ V)

/-- Affine Kolmogorov $n$-width is monotone under subset inclusion when the larger set is
bounded. -/
theorem affineKolmogorovWidth_mono_set (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S₁ S₂ : Set E} (hsub : S₁ ⊆ S₂)
    (hS₂ : Bornology.IsBounded S₂) (n : ℕ) :
    affineKolmogorovWidth 𝕜 S₁ n ≤ affineKolmogorovWidth 𝕜 S₂ n :=
  (le_affineKolmogorovWidth_iff hS₂).mpr fun x₀ V hV ↦
    (affineKolmogorovWidth_le_worstAffineApproxError x₀ hV
      (bddAbove_image_infDist_sub_of_isBounded (hS₂.subset hsub) x₀ V)).trans
      (worstAffineApproxError_mono_set hsub (bddAbove_image_infDist_sub_of_isBounded hS₂ x₀ V))

/-- Upper half of the linear–affine width equivalence sandwich: on any bounded subset `S`,
`PaperLib.Metric.affineKolmogorovWidth 𝕜 S n ≤ PaperLib.Metric.kolmogorovWidth 𝕜 S n`. -/
theorem affineKolmogorovWidth_le_kolmogorovWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [Nontrivial 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    affineKolmogorovWidth 𝕜 S n ≤ kolmogorovWidth 𝕜 S n :=
  (le_kolmogorovWidth_iff hS).mpr fun V hV ↦ by
    simpa only [worstAffineApproxError_zero_left] using
      affineKolmogorovWidth_le_worstAffineApproxError (0 : E) hV
        (bddAbove_image_infDist_sub_of_isBounded hS 0 V)

end AffineKolmogorovWidthNontrivialSemiring

section AffineKolmogorovWidthDivisionRing

/-- Lower half of the linear–affine width equivalence sandwich: over any division ring `𝕜` and on
any bounded subset `S`,
`PaperLib.Metric.kolmogorovWidth 𝕜 S (n + 1) ≤ PaperLib.Metric.affineKolmogorovWidth 𝕜 S n`. -/
theorem kolmogorovWidth_succ_le_affineKolmogorovWidth (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    kolmogorovWidth 𝕜 S (n + 1) ≤ affineKolmogorovWidth 𝕜 S n := by
  refine (le_affineKolmogorovWidth_iff hS).mpr fun x₀ V hV ↦ ?_
  let W : Submodule 𝕜 E := (𝕜 ∙ x₀) ⊔ V
  have hW : Module.rank 𝕜 W ≤ (n + 1 : ℕ) := by
    calc
      Module.rank 𝕜 W ≤ Module.rank 𝕜 (𝕜 ∙ x₀) + Module.rank 𝕜 V :=
        Submodule.rank_add_le_rank_add_rank (𝕜 ∙ x₀) V
      _ ≤ 1 + (n : Cardinal) := add_le_add (by simpa using rank_span_le ({x₀} : Set E)) hV
      _ = ((n + 1 : ℕ) : Cardinal) := by push_cast; rw [add_comm]
  refine (kolmogorovWidth_le_worstApproxError hW
    (bddAbove_image_infDist_of_isBounded hS W)).trans
      (worstApproxError_le (worstAffineApproxError_nonneg S x₀ V) fun x hx ↦ ?_)
  refine (infDist_le_infDist_of_forall ⟨0, V.zero_mem⟩ fun v hv ↦ ?_).trans
    (infDist_sub_le_worstAffineApproxError (bddAbove_image_infDist_sub_of_isBounded hS x₀ V) hx)
  have hmem : x₀ + v ∈ (W : Set E) :=
    Submodule.add_mem_sup (Submodule.mem_span_singleton_self x₀) hv
  exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (by simp [dist_eq_norm, sub_sub])

end AffineKolmogorovWidthDivisionRing

end PaperLib.Metric

/-! ### Part 2: Weak Greedy Convergence Rates in Real Hilbert Spaces -/

namespace PaperLib.ReducedOrder

section OrthogonalReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `V₀` admits an orthogonal projection in a real inner product space `H` and `W` is a
finite-dimensional submodule of `H`, then `V₀ ⊔ W` also admits an orthogonal projection. -/
theorem hasOrthogonalProjection_sup_finite (V₀ W : Submodule ℝ H) [V₀.HasOrthogonalProjection]
    [Module.Finite ℝ W] : (V₀ ⊔ W).HasOrthogonalProjection := by
  let P_orth := V₀ᗮ.starProjection
  let W' : Submodule ℝ H := W.map P_orth.toLinearMap
  have : Module.Finite ℝ W' := Module.Finite.map W P_orth.toLinearMap
  have : CompleteSpace W' := FiniteDimensional.completeSpace ℝ W'
  refine ⟨fun v ↦ ?_⟩
  let w' : H := W'.starProjection (P_orth v)
  obtain ⟨w₁, hw₁W, hw₁_eq⟩ := Submodule.mem_map.mp (Submodule.starProjection_apply_mem W' _)
  change P_orth w₁ = w' at hw₁_eq
  have hw'_sup : w' ∈ V₀ ⊔ W := by
    have hsub : P_orth w₁ = w₁ - V₀.starProjection w₁ :=
      eq_sub_of_add_eq' (V₀.starProjection_add_starProjection_orthogonal w₁)
    rw [← hw₁_eq, hsub]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hw₁W)
      (Submodule.mem_sup_left (Submodule.starProjection_apply_mem V₀ w₁))
  refine ⟨V₀.starProjection v + w', Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.starProjection_apply_mem V₀ v)) hw'_sup, ?_⟩
  have hres : v - (V₀.starProjection v + w') = P_orth v - w' := by
    calc
      v - (V₀.starProjection v + w') =
          (V₀.starProjection v + P_orth v) - (V₀.starProjection v + w') := by
        rw [V₀.starProjection_add_starProjection_orthogonal v]
      _ = P_orth v - w' := add_sub_add_left_eq_sub _ _ _
  rw [hres, Submodule.mem_orthogonal]
  intro z hz
  obtain ⟨a, haV₀, b, hbW, rfl⟩ := Submodule.mem_sup.mp hz
  have hres_V₀orth : P_orth v - w' ∈ V₀ᗮ := V₀ᗮ.sub_mem (Submodule.starProjection_apply_mem V₀ᗮ v)
    (hw₁_eq ▸ Submodule.starProjection_apply_mem V₀ᗮ w₁)
  have hres_W'orth : P_orth v - w' ∈ W'ᗮ := by
    rw [← W'.starProjection_orthogonal_val (P_orth v)]
    exact Submodule.starProjection_apply_mem W'ᗮ (P_orth v)
  have hb_eq : a + b = (a + V₀.starProjection b) + P_orth b := by
    rw [add_assoc, V₀.starProjection_add_starProjection_orthogonal b]
  have h1 : ⟪a + V₀.starProjection b, P_orth v - w'⟫ = 0 :=
    (Submodule.mem_orthogonal V₀ _).mp hres_V₀orth _
      (V₀.add_mem haV₀ (Submodule.starProjection_apply_mem V₀ b))
  have h2 : ⟪P_orth b, P_orth v - w'⟫ = 0 :=
    (Submodule.mem_orthogonal W' _).mp hres_W'orth _ (Submodule.mem_map_of_mem hbW)
  rw [hb_eq, inner_add_left, h1, h2, add_zero]

/-- Orthogonal-complement distance reduction: if `V₀ ≤ V` and `V₀` admits an orthogonal projection,
then `Metric.infDist x V` equals the distance from `V₀ᗮ.starProjection x` to the projected subspace
`V.map V₀ᗮ.starProjection.toLinearMap`. -/
theorem infDist_eq_infDist_orthogonal_starProjection {V₀ V : Submodule ℝ H}
    [V₀.HasOrthogonalProjection] (hV₀ : V₀ ≤ V) (x : H) :
    Metric.infDist x (V : Set H) =
      Metric.infDist (V₀ᗮ.starProjection x)
        ((V.map V₀ᗮ.starProjection.toLinearMap) : Set H) := by
  let P_orth := V₀ᗮ.starProjection
  refine le_antisymm
    (infDist_le_infDist_of_forall ⟨0, (V.map P_orth.toLinearMap).zero_mem⟩ fun w hw ↦ ?_)
    (infDist_le_infDist_of_forall ⟨0, V.zero_mem⟩ fun v hv ↦ ?_)
  · obtain ⟨v, hvV, hv_eq⟩ := Submodule.mem_map.mp hw
    change P_orth v = w at hv_eq
    have hPv_mem : P_orth v ∈ V := by
      rw [eq_sub_of_add_eq' (V₀.starProjection_add_starProjection_orthogonal v)]
      exact V.sub_mem hvV (hV₀ (Submodule.starProjection_apply_mem V₀ v))
    have hv'_mem : V₀.starProjection x + w ∈ V :=
      V.add_mem (hV₀ (Submodule.starProjection_apply_mem V₀ x)) (hv_eq ▸ hPv_mem)
    refine (Metric.infDist_le_dist_of_mem hv'_mem).trans_eq ?_
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    calc
      x - (V₀.starProjection x + w) =
          (V₀.starProjection x + P_orth x) - (V₀.starProjection x + w) := by
        rw [V₀.starProjection_add_starProjection_orthogonal x]
      _ = P_orth x - w := add_sub_add_left_eq_sub _ _ _
  · have hmem : P_orth v ∈ ((V.map P_orth.toLinearMap) : Set H) := Submodule.mem_map_of_mem hv
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact Submodule.norm_starProjection_apply_le V₀ᗮ (x - v)

/-- Orthogonal-complement worst-case error reduction for `V₀ ≤ V` when `V₀` admits an orthogonal
projection. -/
theorem worstApproxError_eq_worstApproxError_orthogonal_starProjection (S : Set H)
    {V₀ V : Submodule ℝ H} [V₀.HasOrthogonalProjection] (hV₀ : V₀ ≤ V) :
    Metric.worstApproxError S V =
      Metric.worstApproxError (V₀ᗮ.starProjection '' S)
        (V.map V₀ᗮ.starProjection.toLinearMap) := by
  rw [Metric.worstApproxError_def, Metric.worstApproxError_def, Set.image_image]
  simp_rw [infDist_eq_infDist_orthogonal_starProjection hV₀]

/-- Orthogonal projection onto `V₀ᗮ` does not increase Kolmogorov $n$-widths of bounded sets. -/
theorem kolmogorovWidth_image_orthogonal_starProjection_le (V₀ : Submodule ℝ H)
    [V₀.HasOrthogonalProjection] {S : Set H} (hS : Bornology.IsBounded S) (n : ℕ) :
    Metric.kolmogorovWidth ℝ (V₀ᗮ.starProjection '' S) n ≤ Metric.kolmogorovWidth ℝ S n := by
  have hnorm : ‖V₀ᗮ.starProjection‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ by simpa only [one_mul] using Submodule.norm_starProjection_apply_le V₀ᗮ x
  exact (Metric.kolmogorovWidth_image_clm_le V₀ᗮ.starProjection hS n).trans
    ((mul_le_mul_of_nonneg_right hnorm (Metric.kolmogorovWidth_nonneg ℝ S n)).trans_eq (one_mul _))

end OrthogonalReduction

section WeakGreedy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Arithmetic–geometric mean determinant bound for positive semidefinite real matrices. -/
private lemma posSemidef_det_le_of_trace_le {M : ℕ} (hM : 0 < M) {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P.PosSemidef) {c : ℝ} (htr : P.trace ≤ (M : ℝ) * c) :
    P.det ≤ c ^ M := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let lam : Fin M → ℝ := hP.isHermitian.eigenvalues
  have hlam_nn : ∀ l : Fin M, 0 ≤ lam l := fun l ↦ hP.eigenvalues_nonneg l
  have hdet : P.det = ∏ l : Fin M, lam l := by
    simpa [lam] using hP.isHermitian.det_eq_prod_eigenvalues
  have hsum : ∑ l : Fin M, lam l ≤ (M : ℝ) * c := by
    have htr_eq : P.trace = ∑ l : Fin M, lam l := by
      simpa [lam] using hP.isHermitian.trace_eq_sum_eigenvalues
    linarith
  have hamgm : ∏ l ∈ (Finset.univ : Finset (Fin M)), (lam l) ^ (M : ℝ)⁻¹ ≤ c :=
    (Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (M : ℝ)⁻¹) lam
      (fun _ _ ↦ inv_nonneg.mpr hM_pos.le) (by simp [hM_pos.ne']) (fun l _ ↦ hlam_nn l)).trans
      ((Finset.mul_sum _ _ _).symm.trans_le
        ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM_pos.le)).trans_eq
          (inv_mul_cancel_left₀ hM_pos.ne' c)))
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun l _ ↦ Real.rpow_nonneg (hlam_nn l) _) hamgm M
  rw [← Finset.prod_pow] at hpow
  have hprod_eq : (∏ l ∈ (Finset.univ : Finset (Fin M)), ((lam l) ^ (M : ℝ)⁻¹) ^ M) =
      ∏ l : Fin M, lam l := Finset.prod_congr rfl fun l _ ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam_nn l), inv_mul_cancel₀ hM_pos.ne', Real.rpow_one]
  rwa [hdet, ← hprod_eq]

/-- Rescaled orthogonal-column Gram determinant upper bound: if `e : Fin (2 * K) → H` is
orthonormal (`1 ≤ K`), `‖f i‖ ≤ 1`, and `Y ≤ H` (`Module.rank ℝ Y ≤ K`) approximates every `f i`
within `ε > 0`, then the matrix `G i j = ⟪f i, e j⟫` satisfies `G.det ^ 2 ≤ (2 * ε) ^ (2 * K)`. -/
private lemma det_sq_le_pow_two_mul_of_orthonormal {K : ℕ} (hK : 1 ≤ K)
    {e : Fin (2 * K) → H} (he : Orthonormal ℝ e) {f : Fin (2 * K) → H} (hf : ∀ i, ‖f i‖ ≤ 1)
    {Y : Submodule ℝ H} (hY : Module.rank ℝ Y ≤ K) {ε : ℝ} (hε : 0 < ε)
    {y : Fin (2 * K) → H} (hy_mem : ∀ i, y i ∈ Y) (hy_err : ∀ i, ‖f i - y i‖ ≤ ε) :
    (Matrix.of fun i j : Fin (2 * K) ↦ ⟪f i, e j⟫).det ^ 2 ≤ (2 * ε) ^ (2 * K) := by
  let M : ℕ := 2 * K
  have hM_pos : 0 < M := by omega
  let G : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ ⟪f i, e j⟫
  let φ : H →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
    (EuclideanSpace.equiv (Fin M) ℝ).symm.toLinearMap.comp
      (LinearMap.pi fun j : Fin M ↦ (innerSL ℝ (e j)).toLinearMap)
  have hφ_apply : ∀ (x : H) (j : Fin M), (φ x) j = ⟪x, e j⟫ :=
    fun x j ↦ real_inner_comm x (e j)
  have hφ_norm_sq : ∀ x : H, ‖φ x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le (he.sum_inner_products_le x)
    rw [hφ_apply, real_inner_comm]
  let Z : Submodule ℝ (EuclideanSpace ℝ (Fin M)) := Y.map φ
  let d : ℕ := Module.finrank ℝ Z
  have hd_le_K : d ≤ K := by
    have hlift := (lift_rank_map_le φ Y).trans (Cardinal.lift_le.mpr hY)
    rw [← Module.finrank_eq_rank ℝ Z, Cardinal.lift_natCast, Cardinal.lift_natCast] at hlift
    exact Nat.cast_le.mp hlift
  let bZ : OrthonormalBasis (Fin d) ℝ Z := stdOrthonormalBasis ℝ Z
  let s : Set (Fin M) := {l : Fin M | l.val < d}
  let v : Fin M → EuclideanSpace ℝ (Fin M) := fun l ↦
    if hl : l.val < d then (bZ ⟨l.val, hl⟩ : EuclideanSpace ℝ (Fin M)) else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha_lt : a.1.val < d := a.2
    have hb_lt : b.1.val < d := b.2
    have ha : s.domRestrict v a = (bZ ⟨a.1.val, ha_lt⟩ : EuclideanSpace ℝ (Fin M)) := by
      simp [v, ha_lt]
    have hb : s.domRestrict v b = (bZ ⟨b.1.val, hb_lt⟩ : EuclideanSpace ℝ (Fin M)) := by
      simp [v, hb_lt]
    rw [ha, hb, ← Z.coe_inner]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨a.1.val, ha_lt⟩ : Fin d) ≠ ⟨b.1.val, hb_lt⟩ := fun h ↦
        hab (Subtype.ext (Fin.ext (Fin.mk.inj_iff.mp h)))
      simp [hab, bZ.orthonormal.2 hne]
  obtain ⟨w, hw_ext⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hw_orth_Z : ∀ z ∈ Z, ∀ l : Fin M, K ≤ l.val → ⟪z, w l⟫ = 0 := by
    intro z hz l hlK
    have hz_sum : z = ∑ m : Fin d, (bZ.repr ⟨z, hz⟩ m) • (bZ m : EuclideanSpace ℝ (Fin M)) := by
      simpa using congrArg Subtype.val (bZ.sum_repr ⟨z, hz⟩).symm
    rw [hz_sum, sum_inner]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm_lt : m.val < M := (m.isLt.trans_le hd_le_K).trans_le (by omega)
    let lm : Fin M := ⟨m.val, hm_lt⟩
    have hw_lm : w lm = (bZ m : EuclideanSpace ℝ (Fin M)) := by
      simpa [v, lm, m.isLt] using hw_ext lm m.isLt
    have hne : lm ≠ l := fun heq ↦ by
      have : m.val = l.val := congrArg Fin.val heq
      have := m.isLt
      omega
    rw [inner_smul_left, ← hw_lm, w.orthonormal.2 hne, mul_zero]
  let Q : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun j l ↦ (w l) j
  have hQTQ : Qᵀ * Q = 1 := by
    ext l₁ l₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
    have hinner : (∑ j : Fin M, (w l₁) j * (w l₂) j) = ⟪w l₁, w l₂⟫ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
    rw [hinner]; exact orthonormal_iff_ite.mp w.orthonormal l₁ l₂
  have hQ_det_sq : Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hQTQ
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
  let B : Matrix (Fin M) (Fin M) ℝ := G * Q
  have hB_apply : ∀ i l : Fin M, B i l = ⟪φ (f i), w l⟫ := fun i l ↦ by
    simp only [B, Matrix.mul_apply, G, Q, Matrix.of_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hφ_apply]; simp [mul_comm]
  let diagFn : Fin M → ℝ := fun l ↦ if l.val < K then 1 else ε⁻¹
  let Btilde : Matrix (Fin M) (Fin M) ℝ := B * Matrix.diagonal diagFn
  let esplit : Fin K ⊕ Fin K ≃ Fin M := finSumFinEquiv.trans (finCongr (by omega : K + K = M))
  have hesplit_inl : ∀ a : Fin K, (esplit (Sum.inl a)).val = a.val := fun _ ↦ rfl
  have hesplit_inr : ∀ b : Fin K, (esplit (Sum.inr b)).val = K + b.val := fun _ ↦ rfl
  have hD_det : (Matrix.diagonal diagFn).det = (ε⁻¹) ^ K := by
    rw [Matrix.det_diagonal, ← esplit.prod_comp, Fintype.prod_sum_type,
      Finset.prod_eq_one fun a _ ↦ by simp [diagFn, hesplit_inl, a.isLt], one_mul]
    exact (Finset.prod_congr rfl (g := fun _ ↦ ε⁻¹)
      fun b _ ↦ by simp [diagFn, hesplit_inr]).trans (by simp)
  have hdet_rel : G.det ^ 2 = ε ^ M * Btilde.det ^ 2 := by
    have hBt_sq : Btilde.det ^ 2 = G.det ^ 2 * ((ε⁻¹) ^ K) ^ 2 := by
      simp only [Btilde, B, Matrix.det_mul, hD_det]
      calc
        (G.det * Q.det * (ε⁻¹) ^ K) ^ 2 = G.det ^ 2 * Q.det ^ 2 * ((ε⁻¹) ^ K) ^ 2 := by ring
        _ = G.det ^ 2 * ((ε⁻¹) ^ K) ^ 2 := by rw [hQ_det_sq, mul_one]
    rw [hBt_sq, ← pow_mul, show K * 2 = M by omega, inv_pow, mul_comm (ε ^ M),
      mul_assoc, inv_mul_cancel₀ (pow_ne_zero M hε.ne'), mul_one]
  let Pmat : Matrix (Fin M) (Fin M) ℝ := Btildeᵀ * Btilde
  have hPmat_psd : Pmat.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Pmat, Matrix.mul_apply, mul_comm], fun u ↦ ?_⟩
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hrow_le : ∀ i : Fin M, (∑ l : Fin M, (Btilde i l) ^ 2) ≤ 2 := fun i ↦ by
    have hBt_entry : ∀ l : Fin M, Btilde i l = B i l * diagFn l := fun l ↦ by
      simp [Btilde, Matrix.mul_diagonal]
    simp_rw [hBt_entry]
    rw [← esplit.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ a : Fin K, (B i (esplit (Sum.inl a)) * diagFn (esplit (Sum.inl a))) ^ 2) ≤ 1 := by
      have hw_inl : Orthonormal ℝ (fun a : Fin K ↦ w (esplit (Sum.inl a))) :=
        w.orthonormal.comp _ (esplit.injective.comp Sum.inl_injective)
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans_le
        ((hw_inl.sum_inner_products_le (φ (f i))).trans
          ((hφ_norm_sq (f i)).trans (by nlinarith [hf i, norm_nonneg (f i)])))
      simp [diagFn, hesplit_inl, a.isLt, hB_apply, real_inner_comm]
    have h2 : (∑ b : Fin K, (B i (esplit (Sum.inr b)) * diagFn (esplit (Sum.inr b))) ^ 2) ≤ 1 := by
      have hsimp : (∑ b : Fin K, (B i (esplit (Sum.inr b)) * diagFn (esplit (Sum.inr b))) ^ 2) =
          (ε⁻¹) ^ 2 * ∑ b : Fin K, ‖⟪w (esplit (Sum.inr b)), φ (f i - y i)⟫‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have horth_yi : ⟪φ (y i), w (esplit (Sum.inr b))⟫ = 0 :=
          hw_orth_Z (φ (y i)) (Submodule.mem_map_of_mem (hy_mem i)) _ (by rw [hesplit_inr]; omega)
        have hB_diff : B i (esplit (Sum.inr b)) = ⟪w (esplit (Sum.inr b)), φ (f i - y i)⟫ := by
          rw [real_inner_comm, map_sub, inner_sub_left, horth_yi, sub_zero, ← hB_apply]
        simp only [diagFn, hesplit_inr, show ¬ K + b.val < K by omega, ↓reduceIte, hB_diff,
          Real.norm_eq_abs, sq_abs]
        ring
      rw [hsimp]
      have hw_inr : Orthonormal ℝ (fun b : Fin K ↦ w (esplit (Sum.inr b))) :=
        w.orthonormal.comp _ (esplit.injective.comp Sum.inr_injective)
      have hsum_le : (∑ b : Fin K, ‖⟪w (esplit (Sum.inr b)), φ (f i - y i)⟫‖ ^ 2) ≤ ε ^ 2 :=
        (hw_inr.sum_inner_products_le _).trans
          ((hφ_norm_sq _).trans (pow_le_pow_left₀ (norm_nonneg _) (hy_err i) 2))
      exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq
        (by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hε.ne')])
    linarith
  have hPmat_tr : Pmat.trace ≤ (M : ℝ) * 2 := by
    have htr_eq : Pmat.trace = ∑ i : Fin M, ∑ l : Fin M, (Btilde i l) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Pmat, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    rw [htr_eq]
    exact (Finset.sum_le_sum fun i _ ↦ hrow_le i).trans_eq (by simp)
  have hPmat_det_le : Btilde.det ^ 2 ≤ 2 ^ M := by
    have hdet_eq : Pmat.det = Btilde.det ^ 2 := by
      simp [Pmat, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [← hdet_eq]
    exact posSemidef_det_le_of_trace_le hM_pos hPmat_psd hPmat_tr
  calc
    G.det ^ 2 = ε ^ M * Btilde.det ^ 2 := hdet_rel
    _ ≤ ε ^ M * 2 ^ M := mul_le_mul_of_nonneg_left hPmat_det_le (pow_nonneg hε.le M)
    _ = (2 * ε) ^ M := by rw [mul_comm, mul_pow]

/-- Recursive span sequence `W 0 = ⊥`, `W (j + 1) = W j ⊔ (ℝ ∙ f j)`. -/
private noncomputable def greedySpanSeq (f : ℕ → H) : ℕ → Submodule ℝ H
  | 0 => ⊥
  | j + 1 => greedySpanSeq f j ⊔ (ℝ ∙ f j)

/-- Core `2K × 2K` Gram–Schmidt determinant inequality on `greedySpanSeq f`. -/
private lemma sq_le_two_mul_kolmogorovWidth_of_greedy_bot {S' : Set H}
    (hS'_norm : ∀ z ∈ S', ‖z‖ ≤ 1) {f : ℕ → H} {K : ℕ} (hK : 1 ≤ K) {γ : ℝ} (hγ : 0 < γ)
    (hf_mem : ∀ j < 2 * K, f j ∈ S')
    (hdist : ∀ j < 2 * K, γ ≤ Metric.infDist (f j) ((greedySpanSeq f j) : Set H)) :
    γ ^ 2 ≤ 2 * Metric.kolmogorovWidth ℝ S' K := by
  have hS'_bdd : Bornology.IsBounded S' :=
    (Metric.isBounded_closedBall (x := (0 : H)) (r := 1)).subset fun z hz ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS'_norm z hz
  have hW_mono : Monotone (greedySpanSeq f) := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have hW_fin : ∀ j, Module.Finite ℝ (greedySpanSeq f j) := fun j ↦ by
    induction j with
    | zero => change Module.Finite ℝ (⊥ : Submodule ℝ H); infer_instance
    | succ j ih =>
      change Module.Finite ℝ ↥(greedySpanSeq f j ⊔ (ℝ ∙ f j)); infer_instance
  have hW_orth : ∀ j, (greedySpanSeq f j).HasOrthogonalProjection := fun j ↦ by
    have : Module.Finite ℝ (greedySpanSeq f j) := hW_fin j
    have : CompleteSpace (greedySpanSeq f j) :=
      FiniteDimensional.completeSpace ℝ (greedySpanSeq f j)
    infer_instance
  let M : ℕ := 2 * K
  have hM_pos : 0 < M := by omega
  let g : ℕ → H := fun j ↦
    let _ := hW_orth j
    (greedySpanSeq f j)ᗮ.starProjection (f j)
  have hg_norm : ∀ j < M, γ ≤ ‖g j‖ := fun j hj ↦ by
    let _ := hW_orth j
    rw [← Metric.infDist_eq_norm_orthogonal_starProjection (greedySpanSeq f j) (f j)]
    exact hdist j hj
  have hg_pos : ∀ j < M, 0 < ‖g j‖ := fun j hj ↦ hγ.trans_le (hg_norm j hj)
  have hg_mem_succ : ∀ j, g j ∈ greedySpanSeq f (j + 1) := fun j ↦ by
    let _ := hW_orth j
    have hdecomp : g j = f j - (greedySpanSeq f j).starProjection (f j) :=
      (greedySpanSeq f j).starProjection_orthogonal_val (f j)
    rw [hdecomp]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (f j)))
      (Submodule.mem_sup_left (Submodule.starProjection_apply_mem (greedySpanSeq f j) (f j)))
  let e : Fin M → H := fun i ↦ ‖g i.val‖⁻¹ • g i.val
  have he_orth_lt : ∀ {i j : Fin M}, i < j → ⟪e i, e j⟫ = 0 := fun {i j} hij ↦ by
    let _ := hW_orth j.val
    exact (Submodule.mem_orthogonal (greedySpanSeq f j.val) (e j)).mp
      ((greedySpanSeq f j.val)ᗮ.smul_mem _
        (Submodule.starProjection_apply_mem (greedySpanSeq f j.val)ᗮ (f j.val))) (e i)
      ((greedySpanSeq f j.val).smul_mem _ (hW_mono (Nat.succ_le_of_lt hij) (hg_mem_succ i.val)))
  have he_orthonormal : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, he_orth_lt hij]
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq, e, norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ (hg_pos i.val i.isLt).ne', one_pow]
    · simp only [ne_of_gt hji, ↓reduceIte]
      rw [real_inner_comm]; exact he_orth_lt hji
  let G : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ ⟪f i.val, e j⟫
  have hG_lower : G.IsLowerTriangular := fun i j hij ↦ by
    let _ := hW_orth j.val
    exact (Submodule.mem_orthogonal (greedySpanSeq f j.val) (e j)).mp
      ((greedySpanSeq f j.val)ᗮ.smul_mem _
        (Submodule.starProjection_apply_mem (greedySpanSeq f j.val)ᗮ (f j.val))) (f i.val)
      (hW_mono (Nat.succ_le_of_lt hij)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (f i.val))))
  have hG_diag : ∀ i : Fin M, G i i = ‖g i.val‖ := fun i ↦ by
    let _ := hW_orth i.val
    have hfi : f i.val = (greedySpanSeq f i.val).starProjection (f i.val) + g i.val :=
      ((greedySpanSeq f i.val).starProjection_add_starProjection_orthogonal (f i.val)).symm
    have h0 : ⟪(greedySpanSeq f i.val).starProjection (f i.val), e i⟫ = 0 :=
      (Submodule.mem_orthogonal (greedySpanSeq f i.val) (e i)).mp
        ((greedySpanSeq f i.val)ᗮ.smul_mem _
          (Submodule.starProjection_apply_mem (greedySpanSeq f i.val)ᗮ (f i.val))) _
        (Submodule.starProjection_apply_mem (greedySpanSeq f i.val) (f i.val))
    change ⟪f i.val, e i⟫ = ‖g i.val‖
    rw [hfi, inner_add_left, h0, zero_add]
    change ⟪g i.val, ‖g i.val‖⁻¹ • g i.val⟫ = ‖g i.val‖
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (hg_pos i.val i.isLt).ne', one_mul]
  have hG_det_sq_ge : (γ ^ 2) ^ M ≤ G.det ^ 2 := by
    have hG_det_ge : γ ^ M ≤ G.det := by
      rw [Matrix.det_of_isLowerTriangular G hG_lower, show γ ^ M = ∏ _i : Fin M, γ by simp [M]]
      have := hγ.le
      gcongr with i _
      exact (hg_norm i.val i.isLt).trans_eq (hG_diag i).symm
    calc
      (γ ^ 2) ^ M = (γ ^ M) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ G.det ^ 2 := pow_le_pow_left₀ (pow_nonneg hγ.le M) hG_det_ge 2
  suffices hforallY : ∀ Y : Submodule ℝ H, Module.rank ℝ Y ≤ K →
      γ ^ 2 ≤ 2 * Metric.worstApproxError S' Y by
    have hkw := (Metric.le_kolmogorovWidth_iff hS'_bdd).mpr
      fun Y hY ↦ (by linarith [hforallY Y hY] : γ ^ 2 / 2 ≤ Metric.worstApproxError S' Y)
    linarith
  intro Y hY
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set ε : ℝ := Metric.worstApproxError S' Y + δ / 3 with hε_def
  have hε_lt : Metric.worstApproxError S' Y < ε := by linarith
  have hε_pos : 0 < ε := (Metric.worstApproxError_nonneg S' Y).trans_lt hε_lt
  have hex_y : ∀ i : Fin M, ∃ y ∈ Y, ‖f i.val - y‖ ≤ ε := fun i ↦ by
    have hlt := (Metric.infDist_le_worstApproxError
      (Metric.bddAbove_image_infDist_of_isBounded hS'_bdd Y) (hf_mem i.val i.isLt)).trans_lt hε_lt
    obtain ⟨y, hyY, hdist_y⟩ := (Metric.infDist_lt_iff ⟨0, Y.zero_mem⟩).mp hlt
    exact ⟨y, hyY, (dist_eq_norm (f i.val) y ▸ hdist_y).le⟩
  choose y hy_mem hy_err using hex_y
  have hdet_le := det_sq_le_pow_two_mul_of_orthonormal hK he_orthonormal
    (fun i ↦ hS'_norm (f i.val) (hf_mem i.val i.isLt)) hY hε_pos hy_mem hy_err
  have hle : γ ^ 2 ≤ 2 * ε :=
    le_of_pow_le_pow_left₀ hM_pos.ne' (by positivity) (hG_det_sq_ge.trans hdet_le)
  linarith

/-- **DeVore–Petrova–Wojtaszczyk direct width-to-greedy bound (`0`-based indexing)**: if `V 0`
admits an orthogonal projection, `‖u μ‖ ≤ 1` on `P`, and `(V k, μ_seq k)` satisfies the `ϑ`-weak
greedy step (`0 < ϑ`) for all `k : ℕ`, then for every `K ≥ 1`:
`Metric.worstApproxError (u '' P) (V (2 * K - 1)) ≤ (Real.sqrt 2 / ϑ) * Real.sqrt (d_K(u '' P))`. -/
theorem worstApproxError_two_mul_sub_one_le_of_weakGreedy_zero {α : Type*} {P : Set α}
    {u : α → H} (hball : ∀ μ ∈ P, ‖u μ‖ ≤ 1) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {μ_seq : ℕ → α} {V : ℕ → Submodule ℝ H} [(V 0).HasOrthogonalProjection]
    (hμ : ∀ k : ℕ, μ_seq k ∈ P)
    (hV : ∀ k : ℕ, V (k + 1) = V k ⊔ (ℝ ∙ u (μ_seq k)))
    (hgreedy : ∀ k : ℕ,
      ϑ * Metric.worstApproxError (u '' P) (V k) ≤ Metric.infDist (u (μ_seq k)) (V k : Set H))
    {K : ℕ} (hK : 1 ≤ K) :
    Metric.worstApproxError (u '' P) (V (2 * K - 1)) ≤
      (Real.sqrt 2 / ϑ) * Real.sqrt (Metric.kolmogorovWidth ℝ (u '' P) K) := by
  have hS_bdd : Bornology.IsBounded (u '' P) :=
    (Metric.isBounded_closedBall (x := (0 : H)) (r := 1)).subset fun _ ⟨μ, hμP, hEq⟩ ↦ by
      simpa [← hEq, Metric.mem_closedBall, dist_zero_right] using hball μ hμP
  have hV_mono : Monotone V := monotone_nat_of_le_succ fun k ↦ (hV k).symm ▸ le_sup_left
  set σ : ℝ := Metric.worstApproxError (u '' P) (V (2 * K - 1))
  have hσ_nn : 0 ≤ σ := Metric.worstApproxError_nonneg _ _
  rcases hσ_nn.eq_or_lt with hσ0 | hσ_pos
  · rw [← hσ0]; positivity
  · let P_orth := (V 0)ᗮ.starProjection
    let S' : Set H := P_orth '' (u '' P)
    let f : ℕ → H := fun j ↦ P_orth (u (μ_seq j))
    have hVW : ∀ j : ℕ, (V j).map P_orth.toLinearMap = greedySpanSeq f j := fun j ↦ by
      induction j with
      | zero =>
        ext y; simp only [Submodule.mem_map, greedySpanSeq, Submodule.mem_bot]
        refine ⟨?_, fun hy ↦ ⟨0, (V 0).zero_mem, by simp [hy]⟩⟩
        rintro ⟨v, hv, rfl⟩
        exact (Submodule.starProjection_apply_eq_zero_iff (K := (V 0)ᗮ)).mpr
          (Submodule.le_orthogonal_orthogonal (V 0) hv)
      | succ j ih =>
        have hspan : (ℝ ∙ u (μ_seq j)).map P_orth.toLinearMap = (ℝ ∙ f j) := by
          simpa [f] using (Submodule.map_span P_orth.toLinearMap {u (μ_seq j)})
        rw [hV j, Submodule.map_sup, ih, hspan, greedySpanSeq]
    have hS'_norm : ∀ z ∈ S', ‖z‖ ≤ 1 := by
      rintro _ ⟨_, ⟨μ, hμP, rfl⟩, rfl⟩
      exact (Submodule.norm_starProjection_apply_le (V 0)ᗮ _).trans (hball μ hμP)
    have hf_mem : ∀ j < 2 * K, f j ∈ S' := fun j _ ↦ ⟨u (μ_seq j), ⟨μ_seq j, hμ j, rfl⟩, rfl⟩
    have hdist_W : ∀ j < 2 * K,
        ϑ * σ ≤ Metric.infDist (f j) ((greedySpanSeq f j) : Set H) := fun j hj ↦ by
      have hσ_le := Metric.worstApproxError_anti_subspace (hV_mono (by omega : j ≤ 2 * K - 1))
        (Metric.bddAbove_image_infDist_of_isBounded hS_bdd (V j))
      have heq : Metric.infDist (u (μ_seq j)) (V j : Set H) =
          Metric.infDist (f j) ((greedySpanSeq f j) : Set H) := by
        rw [infDist_eq_infDist_orthogonal_starProjection (hV_mono (Nat.zero_le j)), hVW j]
      exact (mul_le_mul_of_nonneg_left hσ_le hϑ.le).trans ((hgreedy j).trans_eq heq)
    have hsq : (ϑ * σ) ^ 2 ≤ 2 * Metric.kolmogorovWidth ℝ (u '' P) K :=
      (sq_le_two_mul_kolmogorovWidth_of_greedy_bot hS'_norm hK (mul_pos hϑ hσ_pos) hf_mem
        hdist_W).trans (mul_le_mul_of_nonneg_left
          (kolmogorovWidth_image_orthogonal_starProjection_le (V 0) hS_bdd K) zero_le_two)
    have hsqrt : ϑ * σ ≤ Real.sqrt 2 * Real.sqrt (Metric.kolmogorovWidth ℝ (u '' P) K) := by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (mul_pos hϑ hσ_pos).le, Real.sqrt_mul zero_le_two] at h1
    rw [div_mul_eq_mul_div]; exact (le_div_iff₀' hϑ).mpr hsqrt

/-- **DeVore–Petrova–Wojtaszczyk direct `2K` width-to-greedy bound (`0`-based indexing)**. -/
theorem worstApproxError_two_mul_le_of_weakGreedy_zero {α : Type*} {P : Set α}
    {u : α → H} (hball : ∀ μ ∈ P, ‖u μ‖ ≤ 1) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {μ_seq : ℕ → α} {V : ℕ → Submodule ℝ H} [(V 0).HasOrthogonalProjection]
    (hμ : ∀ k : ℕ, μ_seq k ∈ P)
    (hV : ∀ k : ℕ, V (k + 1) = V k ⊔ (ℝ ∙ u (μ_seq k)))
    (hgreedy : ∀ k : ℕ,
      ϑ * Metric.worstApproxError (u '' P) (V k) ≤ Metric.infDist (u (μ_seq k)) (V k : Set H))
    {K : ℕ} (hK : 1 ≤ K) :
    Metric.worstApproxError (u '' P) (V (2 * K)) ≤
      (Real.sqrt 2 / ϑ) * Real.sqrt (Metric.kolmogorovWidth ℝ (u '' P) K) := by
  have hS_bdd : Bornology.IsBounded (u '' P) :=
    (Metric.isBounded_closedBall (x := (0 : H)) (r := 1)).subset fun _ ⟨μ, hμP, hEq⟩ ↦ by
      simpa [← hEq, Metric.mem_closedBall, dist_zero_right] using hball μ hμP
  have hV_le : V (2 * K - 1) ≤ V (2 * K) := by
    rw [show 2 * K = (2 * K - 1) + 1 by omega, hV (2 * K - 1)]; exact le_sup_left
  exact (Metric.worstApproxError_anti_subspace hV_le
    (Metric.bddAbove_image_infDist_of_isBounded hS_bdd (V (2 * K - 1)))).trans
    (worstApproxError_two_mul_sub_one_le_of_weakGreedy_zero hball hϑ hμ hV hgreedy hK)

/-- **Sub-exponential / exponential weak greedy convergence (`0`-based indexing)**: if
`d_n(u '' P) ≤ α₀ exp(-α₁ n^{α₂})` for all `n ≥ 1` (`α₀, α₁, α₂ > 0`), then for every `r ≥ 1`:
`worstApproxError (u '' P) (V r) ≤ (√(2 α₀) / ϑ) exp(-2^{-(1 + 2 α₂)} α₁ r^{α₂})`. -/
theorem worstApproxError_le_exp_of_weakGreedy_zero {α : Type*} {P : Set α}
    {u : α → H} (hball : ∀ μ ∈ P, ‖u μ‖ ≤ 1) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {μ_seq : ℕ → α} {V : ℕ → Submodule ℝ H} [(V 0).HasOrthogonalProjection]
    (hμ : ∀ k : ℕ, μ_seq k ∈ P)
    (hV : ∀ k : ℕ, V (k + 1) = V k ⊔ (ℝ ∙ u (μ_seq k)))
    (hgreedy : ∀ k : ℕ,
      ϑ * Metric.worstApproxError (u '' P) (V k) ≤ Metric.infDist (u (μ_seq k)) (V k : Set H))
    {α₀ α₁ α₂ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hwidth : ∀ n : ℕ, 1 ≤ n →
      Metric.kolmogorovWidth ℝ (u '' P) n ≤ α₀ * Real.exp (-α₁ * (n : ℝ) ^ α₂))
    {r : ℕ} (hr : 1 ≤ r) :
    Metric.worstApproxError (u '' P) (V r) ≤
      (Real.sqrt (2 * α₀) / ϑ) *
        Real.exp (-((2 : ℝ) ^ (-(1 + 2 * α₂)) * α₁) * (r : ℝ) ^ α₂) := by
  have hS_bdd : Bornology.IsBounded (u '' P) :=
    (Metric.isBounded_closedBall (x := (0 : H)) (r := 1)).subset fun _ ⟨μ, hμP, hEq⟩ ↦ by
      simpa [← hEq, Metric.mem_closedBall, dist_zero_right] using hball μ hμP
  have hV_mono : Monotone V := monotone_nat_of_le_succ fun k ↦ (hV k).symm ▸ le_sup_left
  let K : ℕ := (r + 1) / 2
  have hK : 1 ≤ K := by omega
  have hr_half_le_K : (r : ℝ) / 2 ≤ (K : ℝ) := by
    have : (r : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (show r ≤ 2 * K by omega)
    linarith
  have hstep1 : Metric.worstApproxError (u '' P) (V r) ≤
      (Real.sqrt 2 / ϑ) * Real.sqrt (Metric.kolmogorovWidth ℝ (u '' P) K) :=
    (Metric.worstApproxError_anti_subspace (hV_mono (by omega : 2 * K - 1 ≤ r))
      (Metric.bddAbove_image_infDist_of_isBounded hS_bdd (V (2 * K - 1)))).trans
      (worstApproxError_two_mul_sub_one_le_of_weakGreedy_zero hball hϑ hμ hV hgreedy hK)
  have hstep2 : Real.sqrt (Metric.kolmogorovWidth ℝ (u '' P) K) ≤
      Real.sqrt α₀ * Real.exp (-(1 / 2) * α₁ * (K : ℝ) ^ α₂) := by
    have h := Real.sqrt_le_sqrt (hwidth K hK)
    rwa [Real.sqrt_mul hα₀.le, show Real.exp (-α₁ * (K : ℝ) ^ α₂) =
      (Real.exp (-(1 / 2) * α₁ * (K : ℝ) ^ α₂)) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le] at h
  have hexp_le : Real.exp (-(1 / 2) * α₁ * (K : ℝ) ^ α₂) ≤
      Real.exp (-((2 : ℝ) ^ (-(1 + 2 * α₂)) * α₁) * (r : ℝ) ^ α₂) := by
    apply Real.exp_le_exp.mpr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hK_rpow : ((r : ℝ) / 2) ^ α₂ ≤ (K : ℝ) ^ α₂ :=
      Real.rpow_le_rpow (by positivity) hr_half_le_K hα₂.le
    have hdiv_rpow : ((r : ℝ) / 2) ^ α₂ = (2 : ℝ) ^ (-α₂) * (r : ℝ) ^ α₂ := by
      rw [Real.div_rpow hr_pos.le zero_le_two, div_eq_mul_inv, mul_comm, Real.rpow_neg zero_le_two]
    have hpow2 : (2 : ℝ) ^ (-(1 + 2 * α₂)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-α₂) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hmul1 : (2 : ℝ) ^ (-(1 + 2 * α₂)) * α₁ * (r : ℝ) ^ α₂ ≤
        (1 / 2 : ℝ) * α₁ * ((r : ℝ) / 2) ^ α₂ := by
      rw [hdiv_rpow]
      exact (by gcongr : (2 : ℝ) ^ (-(1 + 2 * α₂)) * α₁ * (r : ℝ) ^ α₂ ≤
        ((1 / 2 : ℝ) * (2 : ℝ) ^ (-α₂)) * α₁ * (r : ℝ) ^ α₂).trans_eq (by ring)
    have hmul2 : (1 / 2 : ℝ) * α₁ * ((r : ℝ) / 2) ^ α₂ ≤ (1 / 2 : ℝ) * α₁ * (K : ℝ) ^ α₂ := by
      gcongr
    linarith
  calc
    Metric.worstApproxError (u '' P) (V r)
        ≤ (Real.sqrt 2 / ϑ) * Real.sqrt (Metric.kolmogorovWidth ℝ (u '' P) K) := hstep1
    _ ≤ (Real.sqrt 2 / ϑ) * (Real.sqrt α₀ * Real.exp (-(1 / 2) * α₁ * (K : ℝ) ^ α₂)) :=
      mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (Real.sqrt (2 * α₀) / ϑ) * Real.exp (-(1 / 2) * α₁ * (K : ℝ) ^ α₂) := by
      rw [Real.sqrt_mul zero_le_two]; ring
    _ ≤ (Real.sqrt (2 * α₀) / ϑ) *
          Real.exp (-((2 : ℝ) ^ (-(1 + 2 * α₂)) * α₁) * (r : ℝ) ^ α₂) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- **DeVore–Petrova–Wojtaszczyk direct width-to-greedy bound (`1`-based indexing, Corollary 3.3)**:
for `V 1` admitting an orthogonal projection and `r ≥ 1` greedy steps (`0 < ϑ`),
`Metric.worstApproxError (u '' P) (V (2 * K)) ≤ (Real.sqrt 2 / ϑ) * Real.sqrt (d_K(u '' P))`. -/
theorem worstApproxError_two_mul_le_of_weakGreedy {α : Type*} {P : Set α}
    {u : α → H} (hball : ∀ μ ∈ P, ‖u μ‖ ≤ 1) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {μ_seq : ℕ → α} {V : ℕ → Submodule ℝ H} [(V 1).HasOrthogonalProjection]
    (hμ : ∀ r : ℕ, 1 ≤ r → μ_seq r ∈ P)
    (hV : ∀ r : ℕ, 1 ≤ r → V (r + 1) = V r ⊔ (ℝ ∙ u (μ_seq r)))
    (hgreedy : ∀ r : ℕ, 1 ≤ r →
      ϑ * Metric.worstApproxError (u '' P) (V r) ≤ Metric.infDist (u (μ_seq r)) (V r : Set H))
    {K : ℕ} (hK : 1 ≤ K) :
    Metric.worstApproxError (u '' P) (V (2 * K)) ≤
      (Real.sqrt 2 / ϑ) * Real.sqrt (Metric.kolmogorovWidth ℝ (u '' P) K) := by
  let V' : ℕ → Submodule ℝ H := fun k ↦ V (1 + k)
  have : (V' 0).HasOrthogonalProjection := ‹(V 1).HasOrthogonalProjection›
  have hV' : ∀ k : ℕ, V' (k + 1) = V' k ⊔ (ℝ ∙ u (μ_seq (1 + k))) := fun k ↦ by
    simpa [V', Nat.add_assoc] using hV (1 + k) (by omega)
  simpa only [V', show 1 + (2 * K - 1) = 2 * K by omega] using
    worstApproxError_two_mul_sub_one_le_of_weakGreedy_zero hball hϑ
      (fun k ↦ hμ (1 + k) (by omega)) hV' (fun k ↦ hgreedy (1 + k) (by omega)) hK

/-- **Sub-exponential / exponential weak greedy convergence (`1`-based indexing, Corollary 3.3)**.
-/
theorem worstApproxError_le_exp_of_weakGreedy {α : Type*} {P : Set α}
    {u : α → H} (hball : ∀ μ ∈ P, ‖u μ‖ ≤ 1) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {μ_seq : ℕ → α} {V : ℕ → Submodule ℝ H} [(V 1).HasOrthogonalProjection]
    (hμ : ∀ r : ℕ, 1 ≤ r → μ_seq r ∈ P)
    (hV : ∀ r : ℕ, 1 ≤ r → V (r + 1) = V r ⊔ (ℝ ∙ u (μ_seq r)))
    (hgreedy : ∀ r : ℕ, 1 ≤ r →
      ϑ * Metric.worstApproxError (u '' P) (V r) ≤ Metric.infDist (u (μ_seq r)) (V r : Set H))
    {α₀ α₁ α₂ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hwidth : ∀ n : ℕ, 1 ≤ n →
      Metric.kolmogorovWidth ℝ (u '' P) n ≤ α₀ * Real.exp (-α₁ * (n : ℝ) ^ α₂))
    {r : ℕ} (hr : 1 ≤ r) :
    Metric.worstApproxError (u '' P) (V (1 + r)) ≤
      (Real.sqrt (2 * α₀) / ϑ) *
        Real.exp (-((2 : ℝ) ^ (-(1 + 2 * α₂)) * α₁) * (r : ℝ) ^ α₂) := by
  let V' : ℕ → Submodule ℝ H := fun k ↦ V (1 + k)
  have : (V' 0).HasOrthogonalProjection := ‹(V 1).HasOrthogonalProjection›
  have hV' : ∀ k : ℕ, V' (k + 1) = V' k ⊔ (ℝ ∙ u (μ_seq (1 + k))) := fun k ↦ by
    simpa [V', Nat.add_assoc] using hV (1 + k) (by omega)
  exact worstApproxError_le_exp_of_weakGreedy_zero hball hϑ (fun k ↦ hμ (1 + k) (by omega))
    hV' (fun k ↦ hgreedy (1 + k) (by omega)) hα₀ hα₁ hα₂ hwidth hr

end WeakGreedy

section IndicatorEquiv

/-- **A posteriori error indicator equivalence lemma**: if `0 < c`, `0 < C`, and `Δ : α → ℝ`
satisfies `c * Δ μ ≤ infDist (u μ) V ^ 2 ≤ C * Δ μ` on `P`, then any maximizer `μ_next ∈ P` of `Δ`
satisfies the `√(c / C)`-weak greedy step condition. -/
theorem weakGreedyStep_of_indicator_equiv {𝕜 H α : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup H] [Module 𝕜 H] {P : Set α} {u : α → H} {V : Submodule 𝕜 H}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {Δ : α → ℝ}
    (hΔ : ∀ μ ∈ P, c * Δ μ ≤ Metric.infDist (u μ) (V : Set H) ^ 2 ∧
      Metric.infDist (u μ) (V : Set H) ^ 2 ≤ C * Δ μ)
    {μ_next : α} (hmem : μ_next ∈ P) (hmax : ∀ μ ∈ P, Δ μ ≤ Δ μ_next) :
    Real.sqrt (c / C) * Metric.worstApproxError (u '' P) V ≤
      Metric.infDist (u μ_next) (V : Set H) := by
  have hupper : Metric.worstApproxError (u '' P) V ≤
      Real.sqrt (C / c) * Metric.infDist (u μ_next) (V : Set H) := by
    refine Metric.worstApproxError_le (mul_nonneg (Real.sqrt_nonneg _) Metric.infDist_nonneg) ?_
    rintro _ ⟨μ, hμP, rfl⟩
    have hsq : Metric.infDist (u μ) (V : Set H) ^ 2 ≤
        (C / c) * Metric.infDist (u μ_next) (V : Set H) ^ 2 :=
      ((hΔ μ hμP).2.trans (mul_le_mul_of_nonneg_left (hmax μ hμP) hC.le)).trans
        ((by field_simp [hc.ne'] : C * Δ μ_next = (C / c) * (c * Δ μ_next)).trans_le
          (mul_le_mul_of_nonneg_left (hΔ μ_next hmem).1 (div_nonneg hC.le hc.le)))
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_mul (div_nonneg hC.le hc.le),
      Real.sqrt_sq Metric.infDist_nonneg] at hrt
  refine (mul_le_mul_of_nonneg_left hupper (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hc.le hC.le),
    show (c / C) * (C / c) = 1 by field_simp [hc.ne', hC.ne'], Real.sqrt_one, one_mul]

end IndicatorEquiv

/-! ### Part 3: Sub-Exponential Kolmogorov Width Decay of Real-Analytic Maps -/

section AnalyticWidthDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multi-index occupancy vector recording how many entries of `idx : Fin k.val → Fin d` equal each
coordinate `j : Fin d`. -/
private def countVec {d m : ℕ} (k : Fin (m + 1)) (idx : Fin k.val → Fin d) :
    Fin d → Fin (m + 1) := fun j ↦
  ⟨(Finset.univ.filter (fun s : Fin k.val ↦ idx s = j)).card,
    lt_of_le_of_lt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k.val)) k.isLt⟩

/-- Grouped multinomial Taylor coefficient vector of `p.partialSum (m + 1)` indexed by
`α : Fin d → Fin (m + 1)`. -/
private noncomputable def coeffVec {d : ℕ}
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) E) (m : ℕ)
    (α : Fin d → Fin (m + 1)) : E :=
  ∑ k : Fin (m + 1),
    ∑ idx ∈ Finset.univ.filter (fun idx : Fin k.val → Fin d ↦ countVec k idx = α),
      p k.val (fun s ↦ EuclideanSpace.single (idx s) (1 : ℝ))

private lemma partialSum_eq_sum_coeffVec {d : ℕ}
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) E) (m : ℕ)
    (h : EuclideanSpace ℝ (Fin d)) :
    p.partialSum (m + 1) h =
      ∑ α : Fin d → Fin (m + 1), (∏ j : Fin d, (h j) ^ (α j).val) • coeffVec p m α := by
  have hh_sum : h = ∑ j : Fin d, h j • EuclideanSpace.single j (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h).symm
  have hterm : ∀ k : Fin (m + 1),
      p k.val (fun _ : Fin k.val ↦ h) =
        ∑ α : Fin d → Fin (m + 1),
          (∏ j : Fin d, (h j) ^ (α j).val) •
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin k.val → Fin d ↦ countVec k idx = α),
              p k.val (fun s ↦ EuclideanSpace.single (idx s) (1 : ℝ)) := by
    intro k
    have hexpand : p k.val (fun _ : Fin k.val ↦ h) =
        ∑ idx : Fin k.val → Fin d,
          (∏ s : Fin k.val, h (idx s)) •
            p k.val (fun s ↦ EuclideanSpace.single (idx s) (1 : ℝ)) := by
      conv_lhs => rw [hh_sum]
      change (p k.val).toMultilinearMap
        (fun _ : Fin k.val ↦ ∑ j : Fin d, h j • EuclideanSpace.single j (1 : ℝ)) = _
      rw [MultilinearMap.map_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ by
        simpa using (p k.val).toMultilinearMap.map_smul_univ (fun s ↦ h (idx s))
          (fun s ↦ EuclideanSpace.single (idx s) (1 : ℝ))
    have hprod_eq : ∀ idx : Fin k.val → Fin d,
        (∏ s : Fin k.val, h (idx s)) = ∏ j : Fin d, (h j) ^ (countVec k idx j).val := fun idx ↦ by
      rw [← Finset.prod_fiberwise_of_maps_to (g := idx) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact (Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]).trans
        (by rw [Finset.prod_const]; rfl)
    rw [hexpand]
    simp_rw [hprod_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := countVec k) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]
  change (∑ k ∈ Finset.range (m + 1), p k (fun _ : Fin k ↦ h)) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [← Finset.smul_sum]; rfl

/-- Interpolation from a polynomial-degree grid `n_m = L * (m + 1) ^ d` to all `n : ℕ`. -/
private lemma exists_exp_bound_of_grid_width {S : Set E} (hS : Bornology.IsBounded S)
    {d L : ℕ} (hd : 0 < d) (hL : 1 ≤ L) {Cmax β : ℝ} (hCmax : 0 < Cmax) (hβ : 0 < β)
    (hgrid : ∀ m : ℕ,
      Metric.kolmogorovWidth ℝ S (L * (m + 1) ^ d) ≤ Cmax * Real.exp (-β * (m : ℝ))) :
    ∃ α₀ > 0, ∃ α₁ > 0, ∀ n : ℕ,
      Metric.kolmogorovWidth ℝ S n ≤ α₀ * Real.exp (-α₁ * (n : ℝ) ^ (1 / (d : ℝ))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let B₀ : ℝ := max Cmax (Metric.kolmogorovWidth ℝ S 0)
  have hB₀_pos : 0 < B₀ := hCmax.trans_le (le_max_left _ _)
  let α₁ : ℝ := β / (L : ℝ) ^ (1 / (d : ℝ))
  let α₀ : ℝ := B₀ * Real.exp (2 * β)
  refine ⟨α₀, mul_pos hB₀_pos (Real.exp_pos _),
    α₁, div_pos hβ (Real.rpow_pos_of_pos hL_pos _), fun n ↦ ?_⟩
  let r : ℝ := ((n : ℝ) / (L : ℝ)) ^ (1 / (d : ℝ))
  have hβr_eq : -α₁ * (n : ℝ) ^ (1 / (d : ℝ)) = -β * r := by
    simp only [α₁, r, Real.div_rpow (Nat.cast_nonneg n) hL_pos.le]; ring
  rw [hβr_eq]
  by_cases hnL : n < L
  · have hr_le1 : r ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_one hL_pos).mpr (Nat.cast_le.mpr hnL.le)) (by positivity)
    have hexp_ge : 1 ≤ Real.exp (2 * β) * Real.exp (-β * r) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc
      Metric.kolmogorovWidth ℝ S n ≤ Metric.kolmogorovWidth ℝ S 0 :=
        Metric.kolmogorovWidth_antitone ℝ hS (Nat.zero_le n)
      _ ≤ B₀ := le_max_right _ _
      _ ≤ B₀ * (Real.exp (2 * β) * Real.exp (-β * r)) := le_mul_of_one_le_right hB₀_pos.le hexp_ge
      _ = α₀ * Real.exp (-β * r) := by rw [← mul_assoc]
  · push Not at hnL
    have hr_ge1 : 1 ≤ r := Real.one_le_rpow
      ((one_le_div hL_pos).mpr (Nat.cast_le.mpr hnL)) (by positivity)
    let k : ℕ := Nat.floor r
    have hk_ge1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hr_ge1)
    let m : ℕ := k - 1
    have hmk : m + 1 = k := by omega
    have hmk_le_r : ((m + 1 : ℕ) : ℝ) ≤ r := hmk ▸ Nat.floor_le (by positivity)
    have hgrid_le_n : L * (m + 1) ^ d ≤ n := by
      have hrd : r ^ d = (n : ℝ) / (L : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have hpow_le : (((m + 1) ^ d : ℕ) : ℝ) ≤ (n : ℝ) / (L : ℝ) := by
        rw [Nat.cast_pow]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hmk_le_r d).trans_eq hrd
      have hmul_le : ((L * (m + 1) ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left hpow_le hL_pos.le).trans_eq (mul_div_cancel₀ _ hL_pos.ne')
      exact Nat.cast_le.mp hmul_le
    have hr_lt : r < (m : ℝ) + 2 := by
      have hk_eq : (k : ℝ) = (m : ℝ) + 1 := by
        have : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hmk
        push_cast at this; linarith
      linarith [Nat.lt_floor_add_one r]
    calc
      Metric.kolmogorovWidth ℝ S n ≤ Metric.kolmogorovWidth ℝ S (L * (m + 1) ^ d) :=
        Metric.kolmogorovWidth_antitone ℝ hS hgrid_le_n
      _ ≤ Cmax * Real.exp (-β * (m : ℝ)) := hgrid m
      _ ≤ B₀ * Real.exp (-β * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ B₀ * Real.exp (2 * β + (-β * r)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hB₀_pos.le
      _ = α₀ * Real.exp (-β * r) := by rw [Real.exp_add, ← mul_assoc]

/-- **Sub-exponential Kolmogorov width decay of real-analytic maps**: if `0 < d`, `K` is a compact
subset of `EuclideanSpace ℝ (Fin d)`, and `F : EuclideanSpace ℝ (Fin d) → E` is real-analytic at
every point of `K` (`AnalyticOnNhd ℝ F K`), then there exist `α₀ > 0` and `α₁ > 0` such that
`Metric.kolmogorovWidth ℝ (F '' K) n ≤ α₀ * Real.exp (-α₁ * (n : ℝ) ^ (1 / (d : ℝ)))` for all
`n : ℕ`. -/
theorem exists_kolmogorovWidth_le_exp_of_analyticOnNhd {d : ℕ} (hd : 0 < d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {F : EuclideanSpace ℝ (Fin d) → E} (hF : AnalyticOnNhd ℝ F K) :
    ∃ α₀ > 0, ∃ α₁ > 0, ∀ n : ℕ,
      Metric.kolmogorovWidth ℝ (F '' K) n ≤
        α₀ * Real.exp (-α₁ * (n : ℝ) ^ (1 / (d : ℝ))) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n ↦ ?_⟩
    simp only [Set.image_empty, Metric.kolmogorovWidth_empty]; positivity
  · have hlocal : ∀ x : K, ∃ (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) E)
        (ρ : ℝ≥0) (q C : ℝ), 0 < (ρ : ℝ) ∧ 0 < q ∧ q < 1 ∧ 0 < C ∧
        ∀ y ∈ Metric.ball x.1 (ρ : ℝ), ∀ m : ℕ,
          ‖F y - p.partialSum (m + 1) (y - x.1)‖ ≤ C * q ^ m := fun x ↦ by
      obtain ⟨p, R, hpR⟩ := hF x.1 x.2
      obtain ⟨ρ, hρ0, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpR.r_pos
      have hρ_pos : 0 < (ρ : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hρ0)
      obtain ⟨q, hqIoo, C, hC_pos, hgeom⟩ := hpR.uniform_geometric_approx hρR
      refine ⟨p, ρ, q, C, hρ_pos, hqIoo.1, hqIoo.2, hC_pos, fun y hy m ↦ ?_⟩
      have hy0 : y - x.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      have h1 := hgeom (y - x.1) hy0 (m + 1)
      rw [add_sub_cancel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hqIoo.1.le hqIoo.2.le (Nat.le_succ m)) hC_pos.le)
    choose p ρ q C hρ_pos hq_pos hq_lt1 hC_pos happrox using hlocal
    obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (ρ x : ℝ))
      (fun _ ↦ Metric.isOpen_ball)
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hρ_pos ⟨y, hy⟩)⟩)
    have ht_ne : t.Nonempty := by
      rcases hK_ne with ⟨y₀, hy₀⟩
      rcases Set.mem_iUnion₂.mp (ht_cover hy₀) with ⟨x, hxt, -⟩
      exact ⟨x, hxt⟩
    let L : ℕ := t.card
    let Cmax : ℝ := t.sup' ht_ne C
    let qmax : ℝ := t.sup' ht_ne q
    have hCmax_pos : 0 < Cmax := by
      rcases ht_ne with ⟨x₀, hx₀⟩; exact (hC_pos x₀).trans_le (Finset.le_sup' C hx₀)
    have hqmax_pos : 0 < qmax := by
      rcases ht_ne with ⟨x₀, hx₀⟩; exact (hq_pos x₀).trans_le (Finset.le_sup' q hx₀)
    have hqmax_lt1 : qmax < 1 := (Finset.sup'_lt_iff ht_ne).mpr fun x _ ↦ hq_lt1 x
    let β : ℝ := -Real.log qmax
    refine exists_exp_bound_of_grid_width
      (hK.image_of_continuousOn hF.continuousOn).isBounded hd (Finset.one_le_card.mpr ht_ne)
      hCmax_pos (neg_pos.mpr (Real.log_neg hqmax_pos hqmax_lt1)) fun m ↦ ?_
    let Sgen : Finset E := (t ×ˢ (Finset.univ : Finset (Fin d → Fin (m + 1)))).image
      fun ⟨x, α⟩ ↦ coeffVec (p x) m α
    let Vm : Submodule ℝ E := Submodule.span ℝ (Sgen : Set E)
    have hVm_rank : Module.rank ℝ Vm ≤ (L * (m + 1) ^ d : ℕ) := by
      have hcard_le : Sgen.card ≤ L * (m + 1) ^ d :=
        Finset.card_image_le.trans_eq (by simp [L, Finset.card_product])
      calc
        Module.rank ℝ Vm ≤ #(Sgen : Set E) := rank_span_le (Sgen : Set E)
        _ = (Sgen.card : Cardinal) := Cardinal.mk_coe_finset
        _ ≤ ((L * (m + 1) ^ d : ℕ) : Cardinal) := Nat.cast_le.mpr hcard_le
    refine Metric.kolmogorovWidth_le_of_forall_infDist_le hVm_rank (by positivity) ?_
    rintro _ ⟨y, hyK, rfl⟩
    rcases Set.mem_iUnion₂.mp (ht_cover hyK) with ⟨x, hxt, hy_ball⟩
    have hpart_mem : (p x).partialSum (m + 1) (y - x.1) ∈ Vm := by
      rw [partialSum_eq_sum_coeffVec]
      exact Vm.sum_mem fun α _ ↦ Vm.smul_mem _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨x, α⟩, Finset.mem_product.mpr ⟨hxt, Finset.mem_univ α⟩, rfl⟩)))
    calc
      Metric.infDist (F y) (Vm : Set E)
          ≤ dist (F y) ((p x).partialSum (m + 1) (y - x.1)) :=
            Metric.infDist_le_dist_of_mem hpart_mem
      _ = ‖F y - (p x).partialSum (m + 1) (y - x.1)‖ := dist_eq_norm _ _
      _ ≤ C x * (q x) ^ m := happrox x y hy_ball m
      _ ≤ Cmax * qmax ^ m := mul_le_mul (Finset.le_sup' C hxt)
          (pow_le_pow_left₀ (hq_pos x).le (Finset.le_sup' q hxt) m)
          (pow_nonneg (hq_pos x).le m) hCmax_pos.le
      _ = Cmax * Real.exp (-β * (m : ℝ)) := by
        rw [show qmax = Real.exp (-β) by simp [β, Real.exp_log hqmax_pos], ← Real.exp_nat_mul]
        ring_nf

/-- Open-neighborhood `AnalyticOn` version of `exists_kolmogorovWidth_le_exp_of_analyticOnNhd`. -/
theorem exists_kolmogorovWidth_le_exp_of_analyticOn_open {d : ℕ} (hd : 0 < d)
    {K Ω : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {F : EuclideanSpace ℝ (Fin d) → E} (hF : AnalyticOn ℝ F Ω) :
    ∃ α₀ > 0, ∃ α₁ > 0, ∀ n : ℕ,
      Metric.kolmogorovWidth ℝ (F '' K) n ≤
        α₀ * Real.exp (-α₁ * (n : ℝ) ^ (1 / (d : ℝ))) :=
  exists_kolmogorovWidth_le_exp_of_analyticOnNhd hd hK fun _ hx ↦
    hF.analyticAt (hΩ.mem_nhds (hKΩ hx))

end AnalyticWidthDecay

section Hyperrectangle

/-- Closed axis-aligned hyperrectangle `{x | ∀ j, x j ∈ Set.Icc (a j) (b j)}` in
`EuclideanSpace ℝ (Fin d)`. -/
def hyperrectangle {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, x j ∈ Set.Icc (a j) (b j)}

/-- Definitional formula for `PaperLib.ReducedOrder.hyperrectangle`. -/
theorem hyperrectangle_def {d : ℕ} (a b : Fin d → ℝ) :
    hyperrectangle a b = {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Icc (a j) (b j)} := by
  rfl

@[grind =]
theorem mem_hyperrectangle_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hyperrectangle a b ↔ ∀ j, x j ∈ Set.Icc (a j) (b j) := by
  rfl

/-- Every closed axis-aligned hyperrectangle in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_hyperrectangle {d : ℕ} (a b : Fin d → ℝ) : IsCompact (hyperrectangle a b) := by
  have heq : hyperrectangle a b =
      (EuclideanSpace.equiv (Fin d) ℝ).symm '' Set.pi Set.univ (fun j ↦ Set.Icc (a j) (b j)) := by
    ext x; exact ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin d) ℝ x, fun j _ ↦ hx j,
      (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply x⟩, fun ⟨_, hy, hEq⟩ j ↦ hEq ▸ hy j trivial⟩
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- Every closed axis-aligned hyperrectangle in `EuclideanSpace ℝ (Fin d)` is convex. -/
theorem convex_hyperrectangle {d : ℕ} (a b : Fin d → ℝ) :
    Convex ℝ (hyperrectangle a b) :=
  fun _ hx _ hy _ _ hu hv huv j ↦ convex_Icc (a j) (b j) (hx j) (hy j) hu hv huv

/-- `PaperLib.ReducedOrder.hyperrectangle a b` is nonempty whenever `a j ≤ b j` for all `j`. -/
theorem nonempty_hyperrectangle {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j) :
    (hyperrectangle a b).Nonempty :=
  ⟨WithLp.toLp 2 a, fun j ↦ ⟨le_rfl, hab j⟩⟩

/-- When `a j < b j` for all `j`, `PaperLib.ReducedOrder.hyperrectangle a b` has nonempty interior
and hence satisfies `UniqueDiffOn ℝ (hyperrectangle a b)`. -/
theorem uniqueDiffOn_hyperrectangle {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    UniqueDiffOn ℝ (hyperrectangle a b) := by
  apply uniqueDiffOn_convex (convex_hyperrectangle a b)
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ j : Fin d, (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) ⁻¹' Set.Ioo (a j) (b j)
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
    isOpen_Ioo.preimage (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).continuous
  have hU_sub : U ⊆ interior (hyperrectangle a b) := interior_maximal
    (fun x hx j ↦ Set.Ioo_subset_Icc_self (by
      simpa [EuclideanSpace.inner_single_left] using Set.mem_iInter.mp hx j)) hU_open
  refine ⟨WithLp.toLp 2 (fun j ↦ (a j + b j) / 2), hU_sub (Set.mem_iInter.mpr fun j ↦ ?_)⟩
  have hj := hab j
  simp only [Set.mem_preimage, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul]
  exact ⟨by linarith, by linarith⟩

/-- Real-analytic maps on a compact hyperrectangle in `EuclideanSpace ℝ (Fin d)` (`0 < d`) exhibit
`O(exp(-α₁ n^{1/d}))` Kolmogorov width decay. -/
theorem exists_kolmogorovWidth_le_exp_of_analyticOnNhd_hyperrectangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} (hd : 0 < d)
    (a b : Fin d → ℝ) {F : EuclideanSpace ℝ (Fin d) → E}
    (hF : AnalyticOnNhd ℝ F (hyperrectangle a b)) :
    ∃ α₀ > 0, ∃ α₁ > 0, ∀ n : ℕ,
      Metric.kolmogorovWidth ℝ (F '' hyperrectangle a b) n ≤
        α₀ * Real.exp (-α₁ * (n : ℝ) ^ (1 / (d : ℝ))) :=
  exists_kolmogorovWidth_le_exp_of_analyticOnNhd hd (isCompact_hyperrectangle a b) hF

/-- **Real-analytic parametric manifold width decay**: if `0 < ℓ`, a chart
`Φ : EuclideanSpace ℝ (Fin ℓ) → α` maps `hyperrectangle a b` onto `P`, and `u ∘ Φ` agrees on
`hyperrectangle a b` with a map `G` analytic on an open neighborhood `Ω ⊇ hyperrectangle a b`, then
`Metric.kolmogorovWidth ℝ (u '' P) n ≤ α₀ exp(-α₁ n^{1/ℓ})`. -/
theorem exists_kolmogorovWidth_le_exp_of_param_hyperrectangle
    {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {a b : Fin ℓ → ℝ} {P : Set α} {u : α → E} {Φ : EuclideanSpace ℝ (Fin ℓ) → α}
    (hΦ : Φ '' hyperrectangle a b = P)
    {Ω : Set (EuclideanSpace ℝ (Fin ℓ))} (hΩ : IsOpen Ω) (hQΩ : hyperrectangle a b ⊆ Ω)
    {G : EuclideanSpace ℝ (Fin ℓ) → E} (hG : AnalyticOn ℝ G Ω)
    (heq : Set.EqOn G (u ∘ Φ) (hyperrectangle a b)) :
    ∃ α₀ > 0, ∃ α₁ > 0, ∀ n : ℕ,
      Metric.kolmogorovWidth ℝ (u '' P) n ≤
        α₀ * Real.exp (-α₁ * (n : ℝ) ^ (1 / (ℓ : ℝ))) := by
  have himg : u '' P = G '' hyperrectangle a b := by rw [← hΦ, ← Set.image_comp, heq.image_eq]
  rw [himg]
  exact exists_kolmogorovWidth_le_exp_of_analyticOn_open hℓ
    (isCompact_hyperrectangle a b) hΩ hQΩ hG

end Hyperrectangle

/-! ### Concrete Benchmark Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanTwoWitnesses

/-- The translated horizontal unit segment `[0, 1] × {1}` in `EuclideanSpace ℝ (Fin 2)` has linear
$0$-width equal to `√2`. -/
theorem kolmogorovWidth_translatedUnitSegment_zero :
    Metric.kolmogorovWidth ℝ (hyperrectangle ![0, 1] ![1, 1]) 0 = Real.sqrt 2 := by
  let S := hyperrectangle ![0, 1] ![1, 1]
  have hS_bdd : Bornology.IsBounded S := (isCompact_hyperrectangle ![0, 1] ![1, 1]).isBounded
  rw [Metric.kolmogorovWidth_zero ℝ hS_bdd]
  have hnorm_le : ∀ x ∈ S, ‖x‖ ≤ Real.sqrt 2 := fun x hx ↦ by
    have hx0 := hx 0
    have hx1 : x 1 = 1 := le_antisymm (hx 1).2 (hx 1).1
    simp only [Matrix.cons_val_zero, Set.mem_Icc] at hx0
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt ?_
    rw [hx1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [hx0.1, hx0.2]
  refine le_antisymm (Real.sSup_le (fun _ ⟨x, hx, h⟩ ↦ h ▸ hnorm_le x hx) (by positivity)) ?_
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hp₁_mem : p₁ ∈ S := fun j ↦ by fin_cases j <;> simp [p₁]
  have hp₁_norm : ‖p₁‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [p₁]; norm_num
  exact hp₁_norm.symm.le.trans
    (le_csSup ⟨Real.sqrt 2, fun _ ⟨x, hx, h⟩ ↦ h ▸ hnorm_le x hx⟩ ⟨p₁, hp₁_mem, rfl⟩)

/-- The translated horizontal unit segment `[0, 1] × {1}` in `EuclideanSpace ℝ (Fin 2)` has affine
$0$-width equal to `1 / 2`. -/
theorem affineKolmogorovWidth_translatedUnitSegment_zero :
    Metric.affineKolmogorovWidth ℝ (hyperrectangle ![0, 1] ![1, 1]) 0 = 1 / 2 := by
  let S := hyperrectangle ![0, 1] ![1, 1]
  have hS_bdd : Bornology.IsBounded S := (isCompact_hyperrectangle ![0, 1] ![1, 1]).isBounded
  refine le_antisymm ?_ ?_
  · let mid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
    refine Metric.affineKolmogorovWidth_le_of_forall_infDist_sub_le mid
      (V := (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))) (by simp) (by norm_num) fun x hx ↦ ?_
    rw [Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right]
    have hx0 := hx 0
    have hx1 : x 1 = 1 := le_antisymm (hx 1).2 (hx 1).1
    simp only [Matrix.cons_val_zero, Set.mem_Icc] at hx0
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hdiff1 : (x - mid) 1 = 0 := by simp [mid, hx1]
    have hdiff0 : |(x - mid) 0| ≤ 1 / 2 :=
      abs_le.mpr ⟨by change -(1 / 2) ≤ x 0 - 1 / 2; linarith [hx0.1],
        by change x 0 - 1 / 2 ≤ 1 / 2; linarith [hx0.2]⟩
    have hsq : ‖(x - mid) 0‖ ^ 2 + ‖(x - mid) 1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [hdiff1, Real.norm_eq_abs]
      have := sq_le_sq' (by linarith [abs_nonneg ((x - mid) 0)]) hdiff0
      norm_num at this ⊢; linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
  · refine (Metric.le_affineKolmogorovWidth_iff hS_bdd).mpr fun x₀ V hV ↦ ?_
    have hbot : V = ⊥ := Submodule.rank_eq_zero.mp (by simpa using hV)
    subst hbot
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hp₀ : p₀ ∈ S := fun j ↦ by fin_cases j <;> simp [p₀]
    have hp₁ : p₁ ∈ S := fun j ↦ by fin_cases j <;> simp [p₁]
    have hbdd := Metric.bddAbove_image_infDist_sub_of_isBounded hS_bdd x₀
      (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
    have hd₀ := Metric.infDist_sub_le_worstAffineApproxError hbdd hp₀
    have hd₁ := Metric.infDist_sub_le_worstAffineApproxError hbdd hp₁
    rw [Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right] at hd₀ hd₁
    have hdist01 : (1 : ℝ) ≤ ‖p₁ - p₀‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [p₀, p₁]
    have htri : ‖p₁ - p₀‖ ≤ ‖p₁ - x₀‖ + ‖p₀ - x₀‖ :=
      (by abel_nf : ‖p₁ - p₀‖ = ‖(p₁ - x₀) - (p₀ - x₀)‖).trans_le (norm_sub_le _ _)
    linarith

/-- The translated horizontal unit segment `[0, 1] × {1}` in `EuclideanSpace ℝ (Fin 2)` has
vanishing affine $1$-width. -/
theorem affineKolmogorovWidth_translatedUnitSegment_one :
    Metric.affineKolmogorovWidth ℝ (hyperrectangle ![0, 1] ![1, 1]) 1 = 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  have hV : Module.rank ℝ V ≤ 1 := by
    simpa [V] using (rank_span_le (R := ℝ) ({e₀} : Set (EuclideanSpace ℝ (Fin 2))))
  refine le_antisymm
    (Metric.affineKolmogorovWidth_le_of_forall_infDist_sub_le p₀ hV le_rfl fun x hx ↦ ?_)
    (Metric.affineKolmogorovWidth_nonneg ℝ _ 1)
  have hx1 : x 1 = 1 := le_antisymm (hx 1).2 (hx 1).1
  have hmem : x - p₀ ∈ V := by
    have heq : x - p₀ = (x 0) • e₀ := by ext j; fin_cases j <;> simp [p₀, e₀, hx1]
    exact heq ▸ Submodule.smul_mem V (x 0) (Submodule.mem_span_singleton_self e₀)
  exact (Metric.infDist_zero_of_mem hmem).le

/-- Strict separation between `PaperLib.Metric.affineKolmogorovWidth` and `Metric.kolmogorovWidth`
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem affineKolmogorovWidth_lt_kolmogorovWidth_translatedUnitSegment :
    Metric.affineKolmogorovWidth ℝ (hyperrectangle ![0, 1] ![1, 1]) 0 <
      Metric.kolmogorovWidth ℝ (hyperrectangle ![0, 1] ![1, 1]) 0 := by
  rw [affineKolmogorovWidth_translatedUnitSegment_zero, kolmogorovWidth_translatedUnitSegment_zero]
  exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

/-- Concrete nonlinear real-analytic benchmark on `EuclideanSpace ℝ (Fin 2)`: the componentwise
exponential map `x ↦ (exp (x 0), exp (x 1))` on the unit square `[0, 1]²` has strictly positive
$0$-width and sub-exponential `O(exp(-α₁ √n))` Kolmogorov $n$-width decay. -/
theorem exists_kolmogorovWidth_le_exp_expMap_unitSquare :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      Real.exp (x 0) • EuclideanSpace.single 0 (1 : ℝ) +
        Real.exp (x 1) • EuclideanSpace.single 1 (1 : ℝ)
    let Q := hyperrectangle (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
    0 < Metric.kolmogorovWidth ℝ (F '' Q) 0 ∧
      ∃ α₀ > 0, ∃ α₁ > 0, ∀ n : ℕ,
        Metric.kolmogorovWidth ℝ (F '' Q) n ≤
          α₀ * Real.exp (-α₁ * (n : ℝ) ^ (1 / ((2 : ℕ) : ℝ))) := by
  intro F Q
  have hF_ana : AnalyticOnNhd ℝ F Q := fun x _ ↦ by
    have hcoord : ∀ i : Fin 2, AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) x := fun i ↦ by
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) =
          ⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := by
        ext y; simp [EuclideanSpace.inner_single_left]
      rw [heq]; exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).analyticAt x
    let L0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    let L1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    exact ((L0.analyticAt _).comp (analyticAt_rexp.comp (hcoord 0))).add
      ((L1.analyticAt _).comp (analyticAt_rexp.comp (hcoord 1)))
  refine ⟨?_, exists_kolmogorovWidth_le_exp_of_analyticOnNhd_hyperrectangle
    (by norm_num : 0 < 2) (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) hF_ana⟩
  have hFQ_bdd : Bornology.IsBounded (F '' Q) :=
    ((isCompact_hyperrectangle 0 1).image_of_continuousOn hF_ana.continuousOn).isBounded
  rw [Metric.kolmogorovWidth_zero ℝ hFQ_bdd]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hF0_pos : 0 < ‖F 0‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [F]
  obtain ⟨C, hC⟩ := hFQ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  exact hF0_pos.trans_le (le_csSup ⟨C, fun _ ⟨y, hy, h⟩ ↦ by
    simpa [← h, Metric.mem_closedBall, dist_zero_right] using hC hy⟩
    ⟨F 0, ⟨0, h0_mem, rfl⟩, rfl⟩)

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the `1`-based DeVore–Petrova–
Wojtaszczyk weak greedy theorem starting from a nontrivial initial subspace `V 1 = ℝ ∙ e₀`. -/
theorem exists_weakGreedy_witness_euclideanTwo :
    ∃ (P : Set (Fin 2)) (u : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (μ_seq : ℕ → Fin 2) (V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      V 1 ≠ ⊥ ∧ ∃ (_ : (V 1).HasOrthogonalProjection),
        (∀ μ ∈ P, ‖u μ‖ ≤ 1) ∧ (∀ r : ℕ, 1 ≤ r → μ_seq r ∈ P) ∧
        (∀ r : ℕ, 1 ≤ r → V (r + 1) = V r ⊔ (ℝ ∙ u (μ_seq r))) ∧
        (∀ r : ℕ, 1 ≤ r → 1 * Metric.worstApproxError (u '' P) (V r) ≤
          Metric.infDist (u (μ_seq r)) (V r : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        Metric.worstApproxError (u '' P) (V 1) = 1 ∧
        Metric.worstApproxError (u '' P) (V 2) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let P : Set (Fin 2) := Set.univ
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
  let μ_seq : ℕ → Fin 2 := fun _ ↦ 1
  let V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun r ↦
    if r ≤ 1 then (ℝ ∙ e₀) else (ℝ ∙ e₀) ⊔ (ℝ ∙ e₁)
  have hV1_ne : V 1 ≠ ⊥ := by
    simp only [V, le_rfl, ↓reduceIte, ne_eq, Submodule.span_singleton_eq_bot]
    intro h; have : e₀ 0 = 0 := by simp [h]
    simp [e₀] at this
  have hV1_orth : (V 1).HasOrthogonalProjection := by
    change (ℝ ∙ e₀).HasOrthogonalProjection
    have : CompleteSpace (ℝ ∙ e₀) := FiniteDimensional.completeSpace ℝ (ℝ ∙ e₀); infer_instance
  have hV_step : ∀ r : ℕ, 1 ≤ r → V (r + 1) = V r ⊔ (ℝ ∙ u (μ_seq r)) := fun r _ ↦ by
    by_cases hr1 : r = 1
    · subst hr1; simp [V, u, μ_seq]
    · simp [V, show ¬ r ≤ 1 by omega, show ¬ r + 1 ≤ 1 by omega, u, μ_seq]
  have hd1 : Metric.infDist (u 1) (V 1 : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
    let _ := hV1_orth
    rw [Metric.infDist_eq_norm_sub_starProjection (V 1) (u 1)]
    have h01 : ⟪e₀, e₁⟫ = 0 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)
    have horth : u 1 ∈ (V 1)ᗮ := (Submodule.mem_orthogonal (V 1) (u 1)).mpr fun z hz ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (by simpa [V] using hz)
      simp [u, inner_smul_left, h01]
    rw [(Submodule.starProjection_apply_eq_zero_iff (K := V 1)).mpr horth, sub_zero]
    simp [u, e₁]
  have herr1 : Metric.worstApproxError (u '' P) (V 1) = 1 := by
    have hd0 : Metric.infDist (u 0) (V 1 : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      Metric.infDist_zero_of_mem (by simp [V, u, Submodule.mem_span_singleton_self])
    refine le_antisymm (Metric.worstApproxError_le zero_le_one ?_) (hd1.symm.le.trans
      (Metric.infDist_le_worstApproxError
        (Metric.bddAbove_image_infDist_of_isBounded (Set.toFinite (u '' P)).isBounded (V 1))
        ⟨1, trivial, rfl⟩))
    rintro _ ⟨μ, -, rfl⟩; fin_cases μ <;> simp [hd0, hd1]
  have herr_ge2 : ∀ r : ℕ, 2 ≤ r → Metric.worstApproxError (u '' P) (V r) = 0 := fun r hr ↦ by
    refine Metric.worstApproxError_eq_zero_of_subset fun _ ⟨μ, _, hEq⟩ ↦ hEq ▸ ?_
    simp only [V, show ¬ r ≤ 1 by omega, ↓reduceIte, SetLike.mem_coe]
    fin_cases μ
    · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self e₀)
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₁)
  refine ⟨P, u, μ_seq, V, hV1_ne, hV1_orth, fun μ _ ↦ by fin_cases μ <;> simp [u, e₀, e₁],
    fun _ _ ↦ trivial, hV_step, fun r hr ↦ ?_, herr1, herr_ge2 2 le_rfl⟩
  by_cases hr1 : r = 1
  · subst hr1; simp [μ_seq, herr1, hd1]
  · rw [herr_ge2 r (by omega), mul_zero]; exact Metric.infDist_nonneg

end EuclideanTwoWitnesses

end PaperLib.ReducedOrder
