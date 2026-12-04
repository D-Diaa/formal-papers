module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Convex.CoordinateSimplex
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.MongeAmpere.Affine

/-!
# Tropical Support Potentials and Normalized Tropical Monge–Ampère Measures

On the algebraic torus $\mathbb{G}_m^n$, canonical and model metrics pull back along the
tropicalization map to piecewise-affine convex functions on $\mathbb{R}^n$. Comparing the
algebraic intersection degree of toric line bundles with the real Aleksandrov Monge–Ampère
measure of their tropical potentials introduces the universal dimensional factor $n!$ matching
the Euclidean volume $(n!)^{-1}$ of the unimodular $n$-simplex.

Given a real inner product space `E`, a nonempty finite slope set `S : Finset E`, and a weight
function `c : E → ℝ`, we define the tropical support potential
`ψ_{S, c}(x) = max_{m ∈ S} (⟪x, m⟫_ℝ - c m)` and its active slope subset `M_{S, c}(x)`, prove its
convexity, explicit Lipschitz bound, and exact active-polytope subdifferential formula
`∂ψ_{S, c}(x) = convexHull ℝ (M_{S, c}(x))` in arbitrary (not necessarily complete or
finite-dimensional) real inner product spaces. On finite-dimensional real inner product spaces, we
define the normalized tropical Monge–Ampère measure `MA^trop_μ(f) = n! • MA_μ(f)` built on
`TauCeti.mongeAmpereMeasure`, establish its affine invariance, degree-`n` homogeneity, and atomic
vertex concentration when non-vertex active polytopes have Haar measure zero, and evaluate the
Fubini–Study tropical potential `ψ_FS(x) = max (0, max_i x_i)` on `EuclideanSpace ℝ (Fin n)` to
obtain `MA^trop_vol(d • ψ_FS) = d^n • δ_0`.

## Main declarations

- `AlgebraicGeometry.tropicalSupportPotential`: piecewise-affine tropical support potential
  `S.sup' hs (fun m ↦ ⟪x, m⟫_ℝ - c m)` on a real inner product space `E`.
- `AlgebraicGeometry.activeSlopeFinset`: finite subset of slopes `m ∈ S` attaining
  `tropicalSupportPotential S hs c x`.
- `AlgebraicGeometry.tropicalMongeAmpereMeasure`: normalized tropical Monge–Ampère measure
  `((Module.finrank ℝ E).factorial : ℝ≥0∞) • TauCeti.mongeAmpereMeasure μ f`.
- `AlgebraicGeometry.fubiniStudySlopeFinset`: standard Fubini–Study slope set
  `{0} ∪ {e_i | i : Fin n}` in `EuclideanSpace ℝ (Fin n)`.
- `AlgebraicGeometry.fubiniStudyTropicalPotential`: Fubini–Study tropical potential on
  `EuclideanSpace ℝ (Fin n)`.
- `AlgebraicGeometry.subdifferential_tropicalSupportPotential`: exact subdifferential formula
  `∂ψ_{S, c}(x) = convexHull ℝ (activeSlopeFinset S hs c x)`.
- `AlgebraicGeometry.mongeAmpereMeasure_tropicalSupportPotential_eq_dirac`: vertex concentration of
  the Aleksandrov Monge–Ampère measure when all other active polytopes are Haar-null.
- `AlgebraicGeometry.tropicalMongeAmpereMeasure_tropicalSupportPotential_eq_dirac`: vertex
  concentration of the normalized tropical Monge–Ampère measure.
- `AlgebraicGeometry.volume_euclideanCoordinateSimplex`: exact Lebesgue volume `(n!)⁻¹` of the
  unimodular coordinate `n`-simplex in `EuclideanSpace ℝ (Fin n)`.
- `AlgebraicGeometry.tropicalMongeAmpereMeasure_mul_fubiniStudyTropicalPotential`: exact identity
  `MA^trop_vol(d • ψ_FS) = d^n • δ_0` for `d > 0` in every dimension `n : ℕ`.
- `AlgebraicGeometry.tropicalMongeAmpereMeasure_fubiniStudyTropicalPotential`: unit Dirac mass
  `MA^trop_vol(ψ_FS) = δ_0` at the origin in `EuclideanSpace ℝ (Fin n)`.
-/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry

open MeasureTheory Measure Set Affine Module
open scoped ENNReal Pointwise

/-! ### Tropical support potentials and active slope sets -/

section Potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **tropical support potential** associated to a nonempty finite slope set `S : Finset E`
and weight function `c : E → ℝ`, defined by `ψ_{S, c}(x) = max_{m ∈ S} (⟪x, m⟫_ℝ - c m)`. -/
def tropicalSupportPotential (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) (x : E) : ℝ :=
  S.sup' hs (fun m ↦ inner ℝ x m - c m)

/-- Function-level unfolding of `tropicalSupportPotential`. -/
theorem tropicalSupportPotential_def (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) :
    tropicalSupportPotential S hs c = fun x ↦ S.sup' hs (fun m ↦ inner ℝ x m - c m) :=
  rfl

/-- Pointwise evaluation of `tropicalSupportPotential` as the finite supremum
`S.sup' hs (fun m ↦ ⟪x, m⟫_ℝ - c m)`. -/
@[grind =]
theorem tropicalSupportPotential_apply (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) (x : E) :
    tropicalSupportPotential S hs c x = S.sup' hs (fun m ↦ inner ℝ x m - c m) :=
  rfl

/-- Every slope `m ∈ S` gives an affine minorant `⟪x, m⟫_ℝ - c m ≤ ψ_{S, c}(x)`. -/
theorem le_tropicalSupportPotential {S : Finset E} (hs : S.Nonempty) (c : E → ℝ) (x : E)
    {m : E} (hm : m ∈ S) :
    inner ℝ x m - c m ≤ tropicalSupportPotential S hs c x :=
  Finset.le_sup' (fun m' ↦ inner ℝ x m' - c m') hm

/-- Universal upper-bound characterization of `tropicalSupportPotential`. -/
theorem tropicalSupportPotential_le_iff {S : Finset E} (hs : S.Nonempty) {c : E → ℝ} {x : E}
    {r : ℝ} :
    tropicalSupportPotential S hs c x ≤ r ↔ ∀ m ∈ S, inner ℝ x m - c m ≤ r :=
  Finset.sup'_le_iff hs (fun m ↦ inner ℝ x m - c m)

/-- Evaluation of a singleton tropical support potential `{m₀}`. -/
@[simp]
theorem tropicalSupportPotential_singleton (m₀ : E) (c : E → ℝ) (x : E) :
    tropicalSupportPotential {m₀} (Finset.singleton_nonempty m₀) c x = inner ℝ x m₀ - c m₀ := by
  simp [tropicalSupportPotential_apply]

/-- The **active slope finset** `M_{S, c}(x)` of slopes `m ∈ S` attaining the maximum in
`tropicalSupportPotential S hs c x`. -/
def activeSlopeFinset (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) (x : E) : Finset E :=
  have := Classical.decEq E
  S.filter (fun m ↦ inner ℝ x m - c m = tropicalSupportPotential S hs c x)

/-- Definition of `activeSlopeFinset` as a filtered `Finset`. -/
theorem activeSlopeFinset_def (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) (x : E) :
    activeSlopeFinset S hs c x =
      have := Classical.decEq E
      S.filter (fun m ↦ inner ℝ x m - c m = tropicalSupportPotential S hs c x) :=
  rfl

/-- A slope `m` belongs to `activeSlopeFinset S hs c x` iff `m ∈ S` and `⟪x, m⟫_ℝ - c m` attains
`tropicalSupportPotential S hs c x`. -/
@[simp, grind =]
theorem mem_activeSlopeFinset_iff {S : Finset E} (hs : S.Nonempty) {c : E → ℝ} {x m : E} :
    m ∈ activeSlopeFinset S hs c x ↔
      m ∈ S ∧ inner ℝ x m - c m = tropicalSupportPotential S hs c x := by
  rw [activeSlopeFinset_def]
  exact Finset.mem_filter

/-- Every active slope belongs to the ambient finite slope set `S`. -/
theorem activeSlopeFinset_subset (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) (x : E) :
    activeSlopeFinset S hs c x ⊆ S := by
  intro m hm
  exact ((mem_activeSlopeFinset_iff hs).1 hm).1

/-- At every point `x : E`, the active slope set `activeSlopeFinset S hs c x` is nonempty. -/
theorem activeSlopeFinset_nonempty (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) (x : E) :
    (activeSlopeFinset S hs c x).Nonempty := by
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun m' ↦ inner ℝ x m' - c m')
  exact ⟨m, (mem_activeSlopeFinset_iff hs).2 ⟨hmS, hmax.symm⟩⟩

/-- For a singleton slope set `{m₀}`, the active slope finset is `{m₀}` everywhere. -/
@[simp]
theorem activeSlopeFinset_singleton (m₀ : E) (c : E → ℝ) (x : E) :
    activeSlopeFinset {m₀} (Finset.singleton_nonempty m₀) c x = {m₀} := by
  ext m
  simp only [mem_activeSlopeFinset_iff, Finset.mem_singleton, tropicalSupportPotential_singleton,
    and_iff_left_iff_imp]
  rintro rfl
  rfl

/-! ### Convexity, Lipschitz continuity, and subdifferential of tropical support potentials -/

/-- The tropical support potential `tropicalSupportPotential S hs c` is convex on `Set.univ`. -/
theorem convexOn_univ_tropicalSupportPotential (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) :
    ConvexOn ℝ univ (tropicalSupportPotential S hs c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [tropicalSupportPotential_le_iff hs]
  intro m hm
  have hx := le_tropicalSupportPotential hs c x hm
  have hy := le_tropicalSupportPotential hs c y hm
  have hlin : inner ℝ (a • x + b • y) m - c m =
      a * (inner ℝ x m - c m) + b * (inner ℝ y m - c m) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc
      a * inner ℝ x m + b * inner ℝ y m - c m
        = a * inner ℝ x m + b * inner ℝ y m - (a + b) * c m := by rw [hab, one_mul]
      _ = a * (inner ℝ x m - c m) + b * (inner ℝ y m - c m) := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- The real epigraph `{p : E × ℝ | (ψ_{S, c}(p.1) : EReal) ≤ p.2}` of `tropicalSupportPotential`
is convex over `ℝ`. -/
theorem convex_epigraph_tropicalSupportPotential (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) :
    Convex ℝ {p : E × ℝ | ((tropicalSupportPotential S hs c p.1 : ℝ) : EReal) ≤ p.2} := by
  simpa only [EReal.coe_le_coe_iff, mem_univ, true_and] using
    (convexOn_univ_tropicalSupportPotential S hs c).convex_epigraph

/-- Explicit Cauchy–Schwarz Lipschitz estimate
`|ψ_{S, c}(x) - ψ_{S, c}(y)| ≤ (max_{m ∈ S} ‖m‖) * ‖x - y‖` for tropical support potentials. -/
theorem abs_tropicalSupportPotential_sub_le (S : Finset E) (hs : S.Nonempty) (c : E → ℝ)
    (x y : E) :
    |tropicalSupportPotential S hs c x - tropicalSupportPotential S hs c y| ≤
      S.sup' hs (fun m ↦ ‖m‖) * ‖x - y‖ := by
  have hbound (u v : E) :
      tropicalSupportPotential S hs c u - tropicalSupportPotential S hs c v ≤
        S.sup' hs (fun m ↦ ‖m‖) * ‖u - v‖ := by
    rw [sub_le_iff_le_add, tropicalSupportPotential_le_iff hs]
    intro m hm
    have hv := le_tropicalSupportPotential hs c v hm
    have hcs : inner ℝ (u - v) m ≤ S.sup' hs (fun m' ↦ ‖m'‖) * ‖u - v‖ := by
      calc
        inner ℝ (u - v) m ≤ ‖u - v‖ * ‖m‖ := real_inner_le_norm (u - v) m
        _ = ‖m‖ * ‖u - v‖ := mul_comm _ _
        _ ≤ S.sup' hs (fun m' ↦ ‖m'‖) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right (Finset.le_sup' (fun m' ↦ ‖m'‖) hm) (norm_nonneg _)
    have hdiff : inner ℝ u m - c m = (inner ℝ v m - c m) + inner ℝ (u - v) m := by
      rw [inner_sub_left]
      ring
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hbound x y, ?_⟩
  simpa only [norm_sub_rev] using hbound y x

/-- `tropicalSupportPotential S hs c` is Lipschitz continuous with constant `max_{m ∈ S} ‖m‖`. -/
theorem lipschitzWith_tropicalSupportPotential (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) :
    LipschitzWith (Real.toNNReal (S.sup' hs (fun m ↦ ‖m‖))) (tropicalSupportPotential S hs c) := by
  rcases hs with ⟨m₀, hm₀⟩
  have hL : 0 ≤ S.sup' ⟨m₀, hm₀⟩ (fun m ↦ ‖m‖) :=
    (norm_nonneg m₀).trans (Finset.le_sup' (fun m ↦ ‖m‖) hm₀)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hL, Real.dist_eq, dist_eq_norm]
  exact abs_tropicalSupportPotential_sub_le S ⟨m₀, hm₀⟩ c x y

/-- Every tropical support potential is continuous on `E`. -/
theorem continuous_tropicalSupportPotential (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) :
    Continuous (tropicalSupportPotential S hs c) :=
  (lipschitzWith_tropicalSupportPotential S hs c).continuous

/-- Finite-dimensional geometric Hahn–Banach separation in an arbitrary real inner product space:
if `p ∉ convexHull ℝ ↑M` for a subset `M ⊆ S` of a finite set `S`, there exist `v : E` and
`α : ℝ` strictly separating `M` from `p` in inner product. -/
private theorem exists_inner_strict_sep_of_notMem_convexHull {S M : Finset E} (hMS : M ⊆ S)
    {p : E} (hp : p ∉ convexHull ℝ (M : Set E)) :
    ∃ (v : E) (α : ℝ), (∀ m ∈ M, inner ℝ v m ≤ α) ∧ α < inner ℝ v p := by
  let A : Set E := insert p (S : Set E)
  have hAfin : A.Finite := S.finite_toSet.insert p
  let W : Submodule ℝ E := Submodule.span ℝ A
  have hWfd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ hAfin
  have hpW : p ∈ W := Submodule.subset_span (mem_insert p _)
  have hMW : (M : Set E) ⊆ range ((↑) : W → E) := by
    rw [Subtype.range_coe]
    exact fun m hm ↦ Submodule.subset_span (mem_insert_of_mem p (hMS hm))
  let p' : W := ⟨p, hpW⟩
  let M' : Set W := ((↑) : W → E) ⁻¹' (M : Set E)
  have hM'fin : M'.Finite := M.finite_toSet.preimage Subtype.val_injective.injOn
  have hM'img : ((↑) : W → E) '' M' = (M : Set E) := image_preimage_eq_of_subset hMW
  have hp' : p' ∉ convexHull ℝ M' := by
    intro hmem
    apply hp
    have himg := W.subtype.image_convexHull M'
    rw [Submodule.coe_subtype, hM'img] at himg
    rw [← himg]
    exact ⟨p', hmem, rfl⟩
  have hKclosed : IsClosed (convexHull ℝ M') := (hM'fin.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, hfu, hub⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ M') hKclosed hp'
  let w : W := (InnerProductSpace.toDual ℝ W).symm (-f)
  refine ⟨w.1, -u, fun m hm ↦ ?_, ?_⟩
  · have hmW : m ∈ W := Submodule.subset_span (mem_insert_of_mem p (hMS hm))
    let m' : W := ⟨m, hmW⟩
    have hm' : m' ∈ convexHull ℝ M' := subset_convexHull ℝ M' hm
    have hfm := hub m' hm'
    have hw : inner ℝ w m' = (-f) m' := InnerProductSpace.toDual_symm_apply
    have hcoe : inner ℝ w.1 m = inner ℝ w m' := rfl
    rw [hcoe, hw, _root_.neg_apply]
    linarith
  · have hw : inner ℝ w p' = (-f) p' := InnerProductSpace.toDual_symm_apply
    have hcoe : inner ℝ w.1 p = inner ℝ w p' := rfl
    rw [hcoe, hw, _root_.neg_apply]
    linarith

/-- **Active-polytope subdifferential formula.** At every point `x` of any real inner product space
`E`, the convex subdifferential of `tropicalSupportPotential S hs c` coincides with the convex hull
of its active slopes `activeSlopeFinset S hs c x`. -/
theorem subdifferential_tropicalSupportPotential (S : Finset E) (hs : S.Nonempty) (c : E → ℝ)
    (x : E) :
    TauCeti.subdifferential (innerₗ E)
        (fun y ↦ ((tropicalSupportPotential S hs c y : ℝ) : EReal)) x =
      convexHull ℝ (activeSlopeFinset S hs c x : Set E) := by
  classical
  set M := activeSlopeFinset S hs c x
  refine Subset.antisymm (fun p hp ↦ ?_) ?_
  · by_contra hpnot
    obtain ⟨v, α, hvM, hαp⟩ :=
      exists_inner_strict_sep_of_notMem_convexHull (activeSlopeFinset_subset S hs c x) hpnot
    have hsub :=
      (TauCeti.mem_subdifferential_coe_iff (innerₗ E) (tropicalSupportPotential S hs c)).1 hp
    by_cases hrem : (S \ M).Nonempty
    · let g : E → ℝ := fun m ↦
        (tropicalSupportPotential S hs c x - (inner ℝ x m - c m)) /
          (max 1 (inner ℝ v m - inner ℝ v p) * 2)
      have hgpos : ∀ m ∈ S \ M, 0 < g m := by
        intro m hm
        obtain ⟨hmS, hmnot⟩ := Finset.mem_sdiff.1 hm
        have hle := le_tropicalSupportPotential hs c x hmS
        have hne : inner ℝ x m - c m ≠ tropicalSupportPotential S hs c x := fun heq ↦
          hmnot ((mem_activeSlopeFinset_iff hs).2 ⟨hmS, heq⟩)
        have hgap : 0 < tropicalSupportPotential S hs c x - (inner ℝ x m - c m) :=
          sub_pos.2 (lt_of_le_of_ne hle hne)
        have hden : 0 < max (1 : ℝ) (inner ℝ v m - inner ℝ v p) * 2 := by positivity
        exact div_pos hgap hden
      let t : ℝ := (S \ M).inf' hrem g
      have htpos : 0 < t := (Finset.lt_inf'_iff hrem).2 hgpos
      have hineq := hsub (x + t • v)
      simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left] at hineq
      have hstrict : tropicalSupportPotential S hs c (x + t • v) <
          tropicalSupportPotential S hs c x + t * inner ℝ v p := by
        obtain ⟨m, hmS, hmax⟩ :=
          Finset.exists_mem_eq_sup' hs (fun m' ↦ inner ℝ (x + t • v) m' - c m')
        rw [tropicalSupportPotential_apply, hmax, inner_add_left, real_inner_smul_left]
        by_cases hmM : m ∈ M
        · have heq := ((mem_activeSlopeFinset_iff hs).1 hmM).2
          have hvm := hvM m hmM
          have h1 : inner ℝ x m - c m + t * inner ℝ v m =
              tropicalSupportPotential S hs c x + t * inner ℝ v m := by linarith
          have h2 : t * inner ℝ v m ≤ t * α := mul_le_mul_of_nonneg_left hvm htpos.le
          have h3 : t * α < t * inner ℝ v p := mul_lt_mul_of_pos_left hαp htpos
          linarith
        · have hmSM : m ∈ S \ M := Finset.mem_sdiff.2 ⟨hmS, hmM⟩
          have htle : t ≤ g m := Finset.inf'_le g hmSM
          have hle := le_tropicalSupportPotential hs c x hmS
          have hmnot : inner ℝ x m - c m ≠ tropicalSupportPotential S hs c x := fun heq ↦
            hmM ((mem_activeSlopeFinset_iff hs).2 ⟨hmS, heq⟩)
          have hgap : 0 < tropicalSupportPotential S hs c x - (inner ℝ x m - c m) :=
            sub_pos.2 (lt_of_le_of_ne hle hmnot)
          set D := max (1 : ℝ) (inner ℝ v m - inner ℝ v p)
          have hD1 : 1 ≤ D := le_max_left _ _
          have hDpos : 0 < D * 2 := by positivity
          have htD : t * (D * 2) ≤ tropicalSupportPotential S hs c x - (inner ℝ x m - c m) :=
            (le_div_iff₀ hDpos).1 htle
          have hvm : inner ℝ v m - inner ℝ v p ≤ D := le_max_right _ _
          have htv : t * (inner ℝ v m - inner ℝ v p) ≤ t * D :=
            mul_le_mul_of_nonneg_left hvm htpos.le
          have htD_strict : t * D < t * (D * 2) := by nlinarith
          linarith
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hrem
      have hineq := hsub (x + v)
      simp only [innerₗ_apply_apply, add_sub_cancel_left] at hineq
      obtain ⟨m, hmS, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun m' ↦ inner ℝ (x + v) m' - c m')
      have hmM : m ∈ M := by
        by_contra hmnot
        have hmSM : m ∈ S \ M := Finset.mem_sdiff.2 ⟨hmS, hmnot⟩
        rw [hrem] at hmSM
        exact Finset.notMem_empty m hmSM
      have heq := ((mem_activeSlopeFinset_iff hs).1 hmM).2
      have hvm := hvM m hmM
      rw [tropicalSupportPotential_apply (x := x + v), hmax, inner_add_left] at hineq
      linarith
  · refine convexHull_min (fun m hm ↦ ?_) (TauCeti.convex_subdifferential (innerₗ E) _ x)
    obtain ⟨hmS, hmeq⟩ := (mem_activeSlopeFinset_iff hs).1 hm
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    simp only [innerₗ_apply_apply, inner_sub_left]
    have hy := le_tropicalSupportPotential hs c y hmS
    linarith

end Potential

/-! ### Normalized tropical Monge–Ampère measure, scaling, and vertex concentration -/

section TropicalMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The **normalized tropical Monge–Ampère measure** on a finite-dimensional real inner product
space `E` of dimension `n = Module.finrank ℝ E`, defined by
`MA^trop_μ(f) = n! • TauCeti.mongeAmpereMeasure μ f`. -/
def tropicalMongeAmpereMeasure (μ : Measure E) (f : E → EReal) : Measure E :=
  ((finrank ℝ E).factorial : ℝ≥0∞) • TauCeti.mongeAmpereMeasure μ f

/-- Definition of `tropicalMongeAmpereMeasure` as `n!`-rescaled Aleksandrov Monge–Ampère measure. -/
theorem tropicalMongeAmpereMeasure_def (μ : Measure E) (f : E → EReal) :
    tropicalMongeAmpereMeasure μ f =
      ((finrank ℝ E).factorial : ℝ≥0∞) • TauCeti.mongeAmpereMeasure μ f :=
  rfl

/-- Evaluation of `tropicalMongeAmpereMeasure μ f` on a set `s : Set E` as
`((Module.finrank ℝ E).factorial : ℝ≥0∞) * TauCeti.mongeAmpereMeasure μ f s`. -/
@[simp, grind =]
theorem tropicalMongeAmpereMeasure_apply (μ : Measure E) (f : E → EReal) (s : Set E) :
    tropicalMongeAmpereMeasure μ f s =
      ((finrank ℝ E).factorial : ℝ≥0∞) * TauCeti.mongeAmpereMeasure μ f s :=
  rfl

/-- **Affine invariance of the normalized tropical Monge–Ampère measure.** Adding an affine
function `x ↦ ⟪x, q⟫_ℝ + b` preserves `tropicalMongeAmpereMeasure` for any additive Haar measure
`μ`. -/
theorem tropicalMongeAmpereMeasure_add_affine (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → EReal) (q : E) (b : ℝ) :
    tropicalMongeAmpereMeasure μ (fun x ↦ f x + ((inner ℝ x q + b : ℝ) : EReal)) =
      tropicalMongeAmpereMeasure μ f := by
  rw [tropicalMongeAmpereMeasure_def, TauCeti.mongeAmpereMeasure_add_affine μ f q b,
    ← tropicalMongeAmpereMeasure_def]

/-- **Degree-`n` homogeneity of the normalized tropical Monge–Ampère measure** for extended-real
potentials scaled by `d > 0`. -/
theorem tropicalMongeAmpereMeasure_mul_of_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → EReal) {d : ℝ} (hd : 0 < d) :
    tropicalMongeAmpereMeasure μ (fun x ↦ (d : EReal) * f x) =
      ENNReal.ofReal (d ^ finrank ℝ E) • tropicalMongeAmpereMeasure μ f := by
  rw [tropicalMongeAmpereMeasure_def, TauCeti.mongeAmpereMeasure_mul_of_pos μ f hd, smul_comm,
    ← tropicalMongeAmpereMeasure_def]

/-- **Degree-`n` homogeneity of the normalized tropical Monge–Ampère measure** for real-valued
potentials `u : E → ℝ` scaled by `d > 0`. -/
theorem tropicalMongeAmpereMeasure_coe_mul_of_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (u : E → ℝ) {d : ℝ} (hd : 0 < d) :
    tropicalMongeAmpereMeasure μ (fun x ↦ ((d * u x : ℝ) : EReal)) =
      ENNReal.ofReal (d ^ finrank ℝ E) •
        tropicalMongeAmpereMeasure μ (fun x ↦ (u x : EReal)) := by
  have hfun : (fun x ↦ ((d * u x : ℝ) : EReal)) = fun x ↦ (d : EReal) * (u x : EReal) := by
    funext x
    simp [EReal.coe_mul]
  rw [hfun, tropicalMongeAmpereMeasure_mul_of_pos μ _ hd]

/-- **Vertex concentration of the Aleksandrov Monge–Ampère measure.** If every non-vertex active
polytope `convexHull ℝ (activeSlopeFinset S hs c x)` for `x ≠ x₀` has `μ`-measure zero under an
additive Haar measure `μ`, then `MA_μ(ψ_{S, c})` is concentrated at `x₀` with mass
`μ(convexHull ℝ (activeSlopeFinset S hs c x₀))`. -/
theorem mongeAmpereMeasure_tropicalSupportPotential_eq_dirac (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) (x₀ : E)
    (hnull : ∀ x ≠ x₀, μ (convexHull ℝ (activeSlopeFinset S hs c x : Set E)) = 0) :
    TauCeti.mongeAmpereMeasure μ
        (fun x ↦ ((tropicalSupportPotential S hs c x : ℝ) : EReal)) =
      μ (convexHull ℝ (activeSlopeFinset S hs c x₀ : Set E)) • Measure.dirac x₀ := by
  classical
  set f : E → EReal := fun x ↦ ((tropicalSupportPotential S hs c x : ℝ) : EReal)
  have hfconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} :=
    convex_epigraph_tropicalSupportPotential S hs c
  have hfbot : ∀ x, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hdom : interior {x : E | f x ≠ ⊤} = univ := by
    simp [f]
  -- Collect the finitely many null active subsets arising away from `x₀`.
  let N : Finset (Finset E) :=
    S.powerset.filter (fun T ↦ μ (convexHull ℝ (T : Set E)) = 0)
  have hcompl_null : μ (TauCeti.subgradientImage (innerₗ E) f ({x₀}ᶜ)) = 0 := by
    have hsub : TauCeti.subgradientImage (innerₗ E) f ({x₀}ᶜ) ⊆
        ⋃ T ∈ N, convexHull ℝ (T : Set E) := by
      intro y hy
      obtain ⟨x, hxne, hyx⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ E)).1 hy
      rw [subdifferential_tropicalSupportPotential S hs c x] at hyx
      refine mem_biUnion (Finset.mem_coe.2 ?_) hyx
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨activeSlopeFinset_subset S hs c x, hnull x hxne⟩
    refine measure_mono_null hsub ?_
    exact (measure_biUnion_finset_le N (fun T ↦ convexHull ℝ (T : Set E))).trans_eq
      (Finset.sum_eq_zero fun T hT ↦ (Finset.mem_filter.1 hT).2) |>.antisymm bot_le
  ext B hB
  rw [TauCeti.mongeAmpereMeasure_apply μ hfconv hfbot AbsolutelyContinuous.rfl hB,
    hdom, inter_univ, _root_.smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]
  by_cases hx₀ : x₀ ∈ B
  · rw [indicator_of_mem hx₀, Pi.one_apply, mul_one]
    have hle1 : μ (convexHull ℝ (activeSlopeFinset S hs c x₀ : Set E)) ≤
        μ (TauCeti.subgradientImage (innerₗ E) f B) := by
      refine measure_mono fun y hy ↦ (TauCeti.mem_subgradientImage_iff (innerₗ E)).2 ?_
      refine ⟨x₀, hx₀, ?_⟩
      rwa [subdifferential_tropicalSupportPotential S hs c x₀]
    have hle2 : μ (TauCeti.subgradientImage (innerₗ E) f B) ≤
        μ (convexHull ℝ (activeSlopeFinset S hs c x₀ : Set E)) := by
      have hcov : TauCeti.subgradientImage (innerₗ E) f B ⊆
          convexHull ℝ (activeSlopeFinset S hs c x₀ : Set E) ∪
            TauCeti.subgradientImage (innerₗ E) f ({x₀}ᶜ) := by
        intro y hy
        obtain ⟨x, hxB, hyx⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ E)).1 hy
        by_cases hxx₀ : x = x₀
        · subst hxx₀
          rw [subdifferential_tropicalSupportPotential S hs c x] at hyx
          exact Or.inl hyx
        · exact Or.inr ((TauCeti.mem_subgradientImage_iff (innerₗ E)).2 ⟨x, hxx₀, hyx⟩)
      calc
        μ (TauCeti.subgradientImage (innerₗ E) f B)
          ≤ μ (convexHull ℝ (activeSlopeFinset S hs c x₀ : Set E) ∪
              TauCeti.subgradientImage (innerₗ E) f ({x₀}ᶜ)) := measure_mono hcov
        _ ≤ μ (convexHull ℝ (activeSlopeFinset S hs c x₀ : Set E)) +
              μ (TauCeti.subgradientImage (innerₗ E) f ({x₀}ᶜ)) := measure_union_le _ _
        _ = μ (convexHull ℝ (activeSlopeFinset S hs c x₀ : Set E)) := by rw [hcompl_null, add_zero]
    exact le_antisymm hle2 hle1
  · rw [indicator_of_notMem hx₀, mul_zero]
    refine measure_mono_null (TauCeti.subgradientImage_mono (innerₗ E) fun x hx ↦ ?_) hcompl_null
    exact fun h ↦ hx₀ (h ▸ hx)

/-- **Vertex concentration of the normalized tropical Monge–Ampère measure.** Under an additive
Haar measure `μ`, if `μ(convexHull ℝ (activeSlopeFinset S hs c x)) = 0` for all `x ≠ x₀`, then
`MA^trop_μ(ψ_{S, c}) = (n! * μ(convexHull ℝ (activeSlopeFinset S hs c x₀))) • δ_{x₀}`. -/
theorem tropicalMongeAmpereMeasure_tropicalSupportPotential_eq_dirac
    (μ : Measure E) [μ.IsAddHaarMeasure] (S : Finset E) (hs : S.Nonempty) (c : E → ℝ) (x₀ : E)
    (hnull : ∀ x ≠ x₀, μ (convexHull ℝ (activeSlopeFinset S hs c x : Set E)) = 0) :
    tropicalMongeAmpereMeasure μ
        (fun x ↦ ((tropicalSupportPotential S hs c x : ℝ) : EReal)) =
      (((finrank ℝ E).factorial : ℝ≥0∞) *
        μ (convexHull ℝ (activeSlopeFinset S hs c x₀ : Set E))) • Measure.dirac x₀ := by
  rw [tropicalMongeAmpereMeasure_def,
    mongeAmpereMeasure_tropicalSupportPotential_eq_dirac μ S hs c x₀ hnull, smul_smul]

end TropicalMeasure

/-! ### Fubini–Study tropical potential and simplex volume on `EuclideanSpace ℝ (Fin n)` -/

section FubiniStudy

/-- The **Fubini–Study slope finset** `S_FS = {0, e_1, …, e_n}` in `EuclideanSpace ℝ (Fin n)`. -/
def fubiniStudySlopeFinset (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  have := Classical.decEq (EuclideanSpace ℝ (Fin n))
  insert 0 (Finset.univ.image (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)))

/-- Explicit characterization of `fubiniStudySlopeFinset` as an insert-image `Finset`. -/
theorem fubiniStudySlopeFinset_def (n : ℕ) :
    fubiniStudySlopeFinset n =
      have := Classical.decEq (EuclideanSpace ℝ (Fin n))
      insert 0 (Finset.univ.image (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))) :=
  rfl

/-- A vector `m : EuclideanSpace ℝ (Fin n)` belongs to `fubiniStudySlopeFinset n` iff `m = 0`
or `m` is a standard basis vector `EuclideanSpace.single i 1`. -/
@[simp, grind =]
theorem mem_fubiniStudySlopeFinset_iff {n : ℕ} {m : EuclideanSpace ℝ (Fin n)} :
    m ∈ fubiniStudySlopeFinset n ↔
      m = 0 ∨ ∃ i : Fin n, EuclideanSpace.single i (1 : ℝ) = m := by
  classical
  simp [fubiniStudySlopeFinset]

/-- The origin `0` belongs to `fubiniStudySlopeFinset n`. -/
theorem zero_mem_fubiniStudySlopeFinset (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ fubiniStudySlopeFinset n := by
  simp

/-- Each standard basis vector `EuclideanSpace.single i 1` belongs to `fubiniStudySlopeFinset n`. -/
theorem single_mem_fubiniStudySlopeFinset {n : ℕ} (i : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ∈ fubiniStudySlopeFinset n := by
  simp

/-- `fubiniStudySlopeFinset n` is nonempty for every `n : ℕ` (since it contains `0`). -/
theorem fubiniStudySlopeFinset_nonempty (n : ℕ) : (fubiniStudySlopeFinset n).Nonempty :=
  ⟨0, zero_mem_fubiniStudySlopeFinset n⟩

/-- The cardinality of `fubiniStudySlopeFinset n` is `n + 1`. -/
@[simp]
theorem card_fubiniStudySlopeFinset (n : ℕ) : (fubiniStudySlopeFinset n).card = n + 1 := by
  classical
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉
      Finset.univ.image (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hi
    simp at h1
  have hinj : Function.Injective (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
    intro i j hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hij
    by_contra hne
    simp [hne] at h1
  rw [fubiniStudySlopeFinset]
  convert (Finset.card_insert_of_notMem h0).trans
    (congrArg (· + 1) ((Finset.card_image_of_injective _ hinj).trans (Finset.card_fin n)))

/-- Coercion of `fubiniStudySlopeFinset n` to `Set (EuclideanSpace ℝ (Fin n))`. -/
theorem coe_fubiniStudySlopeFinset (n : ℕ) :
    (fubiniStudySlopeFinset n : Set (EuclideanSpace ℝ (Fin n))) =
      insert 0 (range (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))) := by
  ext m
  simp

/-- The **Fubini–Study tropical potential** `ψ_FS(x) = max_{m ∈ S_FS} ⟪x, m⟫_ℝ` on
`EuclideanSpace ℝ (Fin n)`. -/
def fubiniStudyTropicalPotential (n : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  tropicalSupportPotential (fubiniStudySlopeFinset n) (fubiniStudySlopeFinset_nonempty n) 0

/-- Function-level unfolding of `fubiniStudyTropicalPotential`. -/
theorem fubiniStudyTropicalPotential_def (n : ℕ) :
    fubiniStudyTropicalPotential n =
      tropicalSupportPotential (fubiniStudySlopeFinset n) (fubiniStudySlopeFinset_nonempty n) 0 :=
  rfl

/-- Pointwise evaluation of `fubiniStudyTropicalPotential n` as the supremum of `⟪x, m⟫_ℝ` over
`m ∈ fubiniStudySlopeFinset n`. -/
@[grind =]
theorem fubiniStudyTropicalPotential_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    fubiniStudyTropicalPotential n x =
      (fubiniStudySlopeFinset n).sup' (fubiniStudySlopeFinset_nonempty n)
        (fun m ↦ inner ℝ x m) := by
  rw [fubiniStudyTropicalPotential_def, tropicalSupportPotential_apply]
  simp

/-- The Fubini–Study tropical potential vanishes at the origin. -/
@[simp, grind =]
theorem fubiniStudyTropicalPotential_zero (n : ℕ) :
    fubiniStudyTropicalPotential n 0 = 0 := by
  apply le_antisymm
  · rw [fubiniStudyTropicalPotential, tropicalSupportPotential_le_iff]
    intro m _
    simp
  · have h := le_tropicalSupportPotential (fubiniStudySlopeFinset_nonempty n)
      (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 (zero_mem_fubiniStudySlopeFinset n)
    rw [fubiniStudyTropicalPotential_def]
    simpa only [inner_zero_left, Pi.zero_apply, sub_zero] using h

/-- Every Fubini–Study tropical potential is nonnegative (`0 ≤ ψ_FS(x)`). -/
theorem fubiniStudyTropicalPotential_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fubiniStudyTropicalPotential n x := by
  have h := le_tropicalSupportPotential (fubiniStudySlopeFinset_nonempty n)
    (0 : EuclideanSpace ℝ (Fin n) → ℝ) x (zero_mem_fubiniStudySlopeFinset n)
  rw [fubiniStudyTropicalPotential_def]
  simpa only [inner_zero_right, Pi.zero_apply, sub_zero] using h

/-- Every coordinate `x i` is bounded above by `fubiniStudyTropicalPotential n x`. -/
theorem coord_le_fubiniStudyTropicalPotential {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    x i ≤ fubiniStudyTropicalPotential n x := by
  have h := le_tropicalSupportPotential (fubiniStudySlopeFinset_nonempty n)
    (0 : EuclideanSpace ℝ (Fin n) → ℝ) x (single_mem_fubiniStudySlopeFinset i)
  simpa [fubiniStudyTropicalPotential_def, EuclideanSpace.inner_single_right] using h

/-- Explicit coordinate formula `ψ_FS(x) = max 0 (max_{i : Fin n} x_i)` in positive dimension. -/
theorem fubiniStudyTropicalPotential_eq_max_sup {n : ℕ}
    (hn : (Finset.univ : Finset (Fin n)).Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    fubiniStudyTropicalPotential n x = max 0 (Finset.univ.sup' hn (fun i ↦ x i)) := by
  apply le_antisymm
  · rw [fubiniStudyTropicalPotential, tropicalSupportPotential_le_iff]
    intro m hm
    rcases (mem_fubiniStudySlopeFinset_iff.1 hm) with rfl | ⟨i, rfl⟩
    · simp
    · simp only [Pi.zero_apply, sub_zero, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
        one_mul]
      exact (Finset.le_sup' (fun j : Fin n ↦ x j) (Finset.mem_univ i)).trans (le_max_right _ _)
  · refine max_le (fubiniStudyTropicalPotential_nonneg x) ?_
    rw [Finset.sup'_le_iff]
    intro i _
    exact coord_le_fubiniStudyTropicalPotential x i

/-- At `x = 0`, every slope in `fubiniStudySlopeFinset n` is active. -/
@[simp]
theorem activeSlopeFinset_fubiniStudy_zero (n : ℕ) :
    activeSlopeFinset (fubiniStudySlopeFinset n) (fubiniStudySlopeFinset_nonempty n) 0 0 =
      fubiniStudySlopeFinset n := by
  ext m
  rw [mem_activeSlopeFinset_iff, ← fubiniStudyTropicalPotential_def,
    fubiniStudyTropicalPotential_zero]
  simp

/-- Bridge between the Euclidean coordinate `n`-simplex and `TauCeti.coordinateSimplex (Fin n)`. -/
theorem preimage_equiv_coordinateSimplex (n : ℕ) :
    (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' TauCeti.coordinateSimplex (Fin n) =
      {y : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
  ext y
  simp [TauCeti.mem_coordinateSimplex]

/-- The convex hull of `{0, e_1, …, e_n}` in `EuclideanSpace ℝ (Fin n)` is the unimodular
coordinate `n`-simplex `{y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}`. -/
theorem convexHull_fubiniStudySlopeFinset (n : ℕ) :
    convexHull ℝ (fubiniStudySlopeFinset n : Set (EuclideanSpace ℝ (Fin n))) =
      {y : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
  rw [coe_fubiniStudySlopeFinset]
  refine Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ ?_
    · rintro y (rfl | ⟨i, rfl⟩)
      · simp
      · refine ⟨fun j ↦ ?_, ?_⟩
        · by_cases h : j = i <;> simp [h]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [hji]
          · simp
    · rw [← preimage_equiv_coordinateSimplex]
      exact (TauCeti.convex_coordinateSimplex (Fin n)).linear_preimage
        (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  · intro y ⟨hy0, hysum⟩
    have hy_eq : y = (1 - ∑ i, y i) • (0 : EuclideanSpace ℝ (Fin n)) +
        ∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ) := by
      apply (EuclideanSpace.equiv (Fin n) ℝ).injective
      ext j
      simp [Pi.single_apply]
    rw [hy_eq]
    have h0mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
        convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin n))
          (range (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)))) :=
      subset_convexHull ℝ _ (mem_insert _ _)
    have himem (i : Fin n) : EuclideanSpace.single i (1 : ℝ) ∈
        convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin n))
          (range (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)))) :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ ⟨i, rfl⟩)
    let w : Option (Fin n) → ℝ := fun o ↦ o.elim (1 - ∑ i, y i) y
    let z : Option (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun o ↦ o.elim 0 (fun i ↦ EuclideanSpace.single i 1)
    have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w o := by
      rintro (_ | i) _
      · exact sub_nonneg.2 hysum
      · exact hy0 i
    have hw1 : ∑ o ∈ (Finset.univ : Finset (Option (Fin n))), w o = 1 := by
      simp [w, Fintype.sum_option]
    have hzmem : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), z o ∈
        convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin n))
          (range (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)))) := by
      rintro (_ | i) _
      · exact h0mem
      · exact himem i
    have hcomb := (convex_convexHull ℝ _).sum_mem hw0 hw1 hzmem
    simpa [w, z, Fintype.sum_option] using hcomb

/-- **Subdifferential of the Fubini–Study tropical potential at the origin.** At `x = 0`,
`∂ψ_FS(0)` is the unimodular coordinate `n`-simplex `{y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}`. -/
theorem subdifferential_fubiniStudyTropicalPotential_zero (n : ℕ) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ ((fubiniStudyTropicalPotential n x : ℝ) : EReal)) 0 =
      {y : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
  rw [fubiniStudyTropicalPotential_def, subdifferential_tropicalSupportPotential,
    activeSlopeFinset_fubiniStudy_zero, convexHull_fubiniStudySlopeFinset]

/-- **Lebesgue volume of `TauCeti.coordinateSimplex (Fin n)`.** For every `n : ℕ`, the unimodular
coordinate simplex in `Fin n → ℝ` has Lebesgue volume `(n!)⁻¹`. -/
theorem volume_coordinateSimplex_fin (n : ℕ) :
    volume (TauCeti.coordinateSimplex (Fin n)) = ((n.factorial : ℝ≥0∞))⁻¹ := by
  induction n with
  | zero =>
    have h0 : TauCeti.coordinateSimplex (Fin 0) = univ := by
      ext x
      simp [TauCeti.mem_coordinateSimplex]
    rw [h0]
    simp [volume_pi]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    rw [← hmp.measure_preimage
      (TauCeti.isClosed_coordinateSimplex _).measurableSet.nullMeasurableSet]
    have hmeas : MeasurableSet (e ⁻¹' TauCeti.coordinateSimplex (Fin (n + 1))) :=
      (TauCeti.isClosed_coordinateSimplex _).measurableSet.preimage e.measurable
    rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
      Measure.prod_apply hmeas]
    have hne : (TauCeti.coordinateSimplex (Fin n)).Nonempty :=
      ⟨0, by simp [TauCeti.mem_coordinateSimplex]⟩
    have he0 (t : ℝ) (y : Fin n → ℝ) : e (t, y) 0 = t := by simp [e]
    have hes (t : ℝ) (y : Fin n → ℝ) (i : Fin n) : e (t, y) i.succ = y i := by simp [e]
    have hslice (t : ℝ) :
        Prod.mk t ⁻¹' (e ⁻¹' TauCeti.coordinateSimplex (Fin (n + 1))) =
          if t ∈ Icc (0 : ℝ) 1 then (1 - t) • TauCeti.coordinateSimplex (Fin n) else ∅ := by
      ext y
      simp only [mem_preimage, TauCeti.mem_coordinateSimplex, Fin.forall_fin_succ,
        Fin.sum_univ_succ, he0, hes, mem_Icc]
      by_cases ht : 0 ≤ t ∧ t ≤ 1
      · rw [ite_eq_left ht]
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · rw [sub_self, zero_smul_set hne, Set.mem_zero]
          constructor
          · rintro ⟨⟨-, hy0⟩, hsum⟩
            ext i
            rw [Pi.zero_apply]
            have hle := Finset.single_le_sum (fun j _ ↦ hy0 j) (Finset.mem_univ i)
            linarith [hy0 i]
          · rintro rfl
            simp
        · have hpos : 0 < 1 - t := sub_pos.2 hlt
          rw [mem_smul_set_iff_inv_smul_mem₀ hpos.ne', TauCeti.mem_coordinateSimplex]
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          constructor
          · rintro ⟨⟨-, hy0⟩, hsum⟩
            refine ⟨fun i ↦ mul_nonneg (inv_nonneg.2 hpos.le) (hy0 i), ?_⟩
            rw [inv_mul_le_iff₀ hpos]
            linarith
          · rintro ⟨hy0, hsum⟩
            refine ⟨⟨ht.1, fun i ↦ ?_⟩, ?_⟩
            · have hnn := mul_nonneg hpos.le (hy0 i)
              rwa [mul_inv_cancel_left₀ hpos.ne'] at hnn
            · rw [inv_mul_le_iff₀ hpos, mul_one] at hsum
              linarith
      · rw [ite_eq_right ht]
        simp only [mem_empty_iff_false, iff_false, not_and]
        rintro ⟨ht0, hy0⟩ hsum
        exact ht ⟨ht0, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hy0 i]⟩
    have hlint : (∫⁻ t : ℝ,
        volume (Prod.mk t ⁻¹' (e ⁻¹' TauCeti.coordinateSimplex (Fin (n + 1)))) ∂volume) =
        ∫⁻ t in Icc (0 : ℝ) 1,
          ENNReal.ofReal ((1 - t) ^ n) * ((n.factorial : ℝ≥0∞))⁻¹ ∂volume := by
      rw [← lintegral_indicator measurableSet_Icc]
      congr 1
      ext t
      rw [hslice]
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · rw [ite_eq_left ht, indicator_of_mem ht]
        have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
        rw [addHaar_smul_of_nonneg volume h1t, Module.finrank_fin_fun, ih]
      · simp [ht]
    rw [hlint, lintegral_mul_const _ (by fun_prop)]
    have hint : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ n) ∂volume =
        ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      have hcont : Continuous (fun t : ℝ ↦ (1 - t) ^ n) := by fun_prop
      rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ pow_nonneg (sub_nonneg.2 ht.2) n)]
      congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n), sub_self, sub_zero, integral_pow]
      simp
    rw [hint]
    have hpos : (0 : ℝ) < n + 1 := by positivity
    rw [one_div, ENNReal.ofReal_inv_of_pos hpos]
    have hcast : ENNReal.ofReal (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ≥0∞) := by
      simpa using ENNReal.ofReal_natCast (n + 1)
    rw [hcast, ← ENNReal.mul_inv (.inl (by positivity)) (.inl (ENNReal.natCast_ne_top _))]
    congr 1
    norm_cast

/-- **Lebesgue volume of the Euclidean coordinate `n`-simplex.** For every `n : ℕ`,
`volume {y : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} = (n!)⁻¹`. -/
theorem volume_euclideanCoordinateSimplex (n : ℕ) :
    volume {y : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} =
      ((n.factorial : ℝ≥0∞))⁻¹ := by
  rw [← preimage_equiv_coordinateSimplex]
  have hpre : (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' TauCeti.coordinateSimplex (Fin n) =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' TauCeti.coordinateSimplex (Fin n) := rfl
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (TauCeti.isClosed_coordinateSimplex _).measurableSet.nullMeasurableSet,
    volume_coordinateSimplex_fin]

/-- The subdifferential `∂ψ_FS(0)` at the origin has Lebesgue volume `(n!)⁻¹`. -/
theorem volume_subdifferential_fubiniStudyTropicalPotential_zero (n : ℕ) :
    volume (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ ((fubiniStudyTropicalPotential n x : ℝ) : EReal)) 0) =
      ((n.factorial : ℝ≥0∞))⁻¹ := by
  rw [subdifferential_fubiniStudyTropicalPotential_zero, volume_euclideanCoordinateSimplex]

/-- Any finite subset `M` of `EuclideanSpace ℝ (Fin n)` of cardinality at most `n` spans a proper
affine subspace and hence its convex hull has Lebesgue volume `0`. -/
private theorem volume_convexHull_eq_zero_of_card_le {n : ℕ}
    {M : Finset (EuclideanSpace ℝ (Fin n))} (hcard : M.card ≤ n) :
    volume (convexHull ℝ (M : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
  refine measure_mono_null (convexHull_subset_affineSpan _) (addHaar_affineSubspace volume _ ?_)
  have heq : (M : Set (EuclideanSpace ℝ (Fin n))) = id '' (M : Set (EuclideanSpace ℝ (Fin n))) :=
    (image_id _).symm
  rw [heq]
  refine affineSpan_image_ne_top_of_encard_le_finrank ℝ ?_ id
  rw [Set.encard_coe_eq_coe_finsetCard, finrank_euclideanSpace_fin]
  exact Nat.cast_le.2 hcard

/-- Away from the origin (`x ≠ 0`), `activeSlopeFinset` of the Fubini–Study tropical potential is a
proper subset of `fubiniStudySlopeFinset n` and its convex hull has Lebesgue volume `0`. -/
theorem volume_convexHull_activeSlopeFinset_fubiniStudy_eq_zero {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    volume (convexHull ℝ
      (activeSlopeFinset (fubiniStudySlopeFinset n) (fubiniStudySlopeFinset_nonempty n) 0 x :
        Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
  set M := activeSlopeFinset (fubiniStudySlopeFinset n) (fubiniStudySlopeFinset_nonempty n) 0 x
  have hssub : M ⊂ fubiniStudySlopeFinset n := by
    refine ssubset_iff_subset_ne.2 ⟨activeSlopeFinset_subset _ _ _ _, fun heq ↦ ?_⟩
    have h0mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ M := heq ▸ zero_mem_fubiniStudySlopeFinset n
    have hψ0 : fubiniStudyTropicalPotential n x = 0 := by
      have h := ((mem_activeSlopeFinset_iff (fubiniStudySlopeFinset_nonempty n)).1 h0mem).2
      simpa [fubiniStudyTropicalPotential_def] using h.symm
    apply hx
    ext i
    have himem : EuclideanSpace.single i (1 : ℝ) ∈ M := heq ▸ single_mem_fubiniStudySlopeFinset i
    have hi := ((mem_activeSlopeFinset_iff (fubiniStudySlopeFinset_nonempty n)).1 himem).2
    rw [← fubiniStudyTropicalPotential_def, hψ0] at hi
    simpa [EuclideanSpace.inner_single_right] using hi
  have hlt : M.card < n + 1 :=
    card_fubiniStudySlopeFinset n ▸ Finset.card_lt_card hssub
  exact volume_convexHull_eq_zero_of_card_le (Nat.lt_succ_iff.1 hlt)

/-- Away from the origin (`x ≠ 0`), the subdifferential `∂ψ_FS(x)` has Lebesgue volume `0`. -/
theorem volume_subdifferential_fubiniStudyTropicalPotential_eq_zero {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    volume (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun y ↦ ((fubiniStudyTropicalPotential n y : ℝ) : EReal)) x) = 0 := by
  rw [fubiniStudyTropicalPotential_def, subdifferential_tropicalSupportPotential]
  exact volume_convexHull_activeSlopeFinset_fubiniStudy_eq_zero hx

/-- **Aleksandrov Monge–Ampère measure of the Fubini–Study tropical potential.** On
`EuclideanSpace ℝ (Fin n)` with Lebesgue volume, `MA_vol(ψ_FS) = (n!)⁻¹ • δ_0`. -/
theorem mongeAmpereMeasure_fubiniStudyTropicalPotential (n : ℕ) :
    TauCeti.mongeAmpereMeasure volume
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ((fubiniStudyTropicalPotential n x : ℝ) : EReal)) =
      ((n.factorial : ℝ≥0∞))⁻¹ • Measure.dirac 0 := by
  rw [fubiniStudyTropicalPotential_def,
    mongeAmpereMeasure_tropicalSupportPotential_eq_dirac volume
      (fubiniStudySlopeFinset n) (fubiniStudySlopeFinset_nonempty n) 0 0
      (fun _ hx ↦ volume_convexHull_activeSlopeFinset_fubiniStudy_eq_zero hx),
    activeSlopeFinset_fubiniStudy_zero, convexHull_fubiniStudySlopeFinset,
    volume_euclideanCoordinateSimplex]

/-- **Normalized tropical Monge–Ampère measure of the Fubini–Study tropical potential.** For every
`n : ℕ`, `MA^trop_vol(ψ_FS) = δ_0` is the unit Dirac probability measure at the origin of
`EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem tropicalMongeAmpereMeasure_fubiniStudyTropicalPotential (n : ℕ) :
    tropicalMongeAmpereMeasure volume
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ((fubiniStudyTropicalPotential n x : ℝ) : EReal)) =
      Measure.dirac 0 := by
  rw [tropicalMongeAmpereMeasure_def, mongeAmpereMeasure_fubiniStudyTropicalPotential,
    finrank_euclideanSpace_fin, smul_smul]
  have hne0 : ((n.factorial : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hnetop : ((n.factorial : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv_cancel hne0 hnetop, one_smul]

/-- **Degree-scaled Fubini–Study tropical Monge–Ampère comparison.** For every `n : ℕ` and positive
degree scalar `d > 0`, `MA^trop_vol(d • ψ_FS) = d^n • δ_0` on `EuclideanSpace ℝ (Fin n)`. -/
theorem tropicalMongeAmpereMeasure_mul_fubiniStudyTropicalPotential (n : ℕ) {d : ℝ} (hd : 0 < d) :
    tropicalMongeAmpereMeasure volume
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ((d * fubiniStudyTropicalPotential n x : ℝ) : EReal)) =
      ENNReal.ofReal (d ^ n) • Measure.dirac 0 := by
  rw [tropicalMongeAmpereMeasure_coe_mul_of_pos volume (fubiniStudyTropicalPotential n) hd,
    finrank_euclideanSpace_fin, tropicalMongeAmpereMeasure_fubiniStudyTropicalPotential]

end FubiniStudy

/-! ### Non-vacuity and non-tautology witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity witness on the nontrivial carrier `EuclideanSpace ℝ (Fin 2)`: the subdifferential
of `fubiniStudyTropicalPotential 2` at `0` has Lebesgue volume `1 / 2` and its normalized tropical
Monge–Ampère measure is the nonzero atomic measure `Measure.dirac 0`. -/
theorem tropicalMongeAmpereMeasure_fubiniStudy_fin_two_ne_zero :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      volume (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ ((fubiniStudyTropicalPotential 2 x : ℝ) : EReal)) 0) = (2 : ℝ≥0∞)⁻¹ ∧
      tropicalMongeAmpereMeasure volume
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((fubiniStudyTropicalPotential 2 x : ℝ) : EReal)) ≠
        0 := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [volume_subdifferential_fubiniStudyTropicalPotential_zero]
    norm_num [Nat.factorial]
  · rw [tropicalMongeAmpereMeasure_fubiniStudyTropicalPotential]
    intro h
    have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ univ) h
    simp at h1

/-- Non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: a single-slope tropical support potential
`S = {0}` is affine everywhere and has vanishing normalized tropical Monge–Ampère measure. -/
theorem tropicalMongeAmpereMeasure_singleton_zero_fin_two :
    tropicalMongeAmpereMeasure volume
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((tropicalSupportPotential {0} (Finset.singleton_nonempty 0) 0 x : ℝ) : EReal)) = 0 := by
  have hsingle : ∀ x : EuclideanSpace ℝ (Fin 2),
      volume (convexHull ℝ
        (activeSlopeFinset ({0} : Finset (EuclideanSpace ℝ (Fin 2)))
          (Finset.singleton_nonempty 0) 0 x : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    intro x
    rw [activeSlopeFinset_singleton, Finset.coe_singleton, convexHull_singleton]
    exact measure_singleton 0
  rw [tropicalMongeAmpereMeasure_tropicalSupportPotential_eq_dirac volume
    {0} (Finset.singleton_nonempty 0) 0 0 (fun x _ ↦ hsingle x), hsingle 0, mul_zero, zero_smul]

end Witnesses

end AlgebraicGeometry

end
