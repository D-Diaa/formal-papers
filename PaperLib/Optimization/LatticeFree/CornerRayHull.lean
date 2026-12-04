module

public import PaperLib.Optimization.LatticeFree.Gauge

import Mathlib.Analysis.Convex.Caratheodory

/-!
# Corner-Ray Simplicial Cone Decomposition and Bounded Cut-Facet Equivalence

Polyhedral corner-ray decomposition of Minkowski gauges on maximal affine-lattice-free convex sets
$K = P + L \subseteq \mathbb{R}^n$ ($L = \mathrm{lin}(K)$, $P = K \cap L^\perp$) and cut-facet
equivalence for bounded corner-ray feasible sets:

1. **Orthogonal-slice vertices and simplicial corner-ray decomposition**: every extreme point of
   $P = K \cap L^\perp$ lies outside $\mathrm{int}(K)$ and satisfies $\gamma_K(v) = 1$; every
   $x \in \mathbb{R}^n$ decomposes as a nonnegative conic combination of extreme points of $P$ and
   signed basis vectors $\pm l_j$ of $L$ supported on an active-facet simplicial cone where
   $\gamma_K$ is linear (`notMem_interior_of_mem_extremePoints_orthogonalSlice`,
   `gauge_eq_one_of_mem_extremePoints_orthogonalSlice`,
   `exists_orthogonal_conic_rep_gauge_eq`,
   `exists_conic_decomp_orthogonalSlice_add_lineality`,
   `exists_simplicialCone_gauge_linear_decomp`).
2. **Cut-facet convex-hull invariance and bounded equivalence**: `IsCutFacet (convexHull ℝ P) c ↔
   IsCutFacet P c` unconditionally for any $P \subseteq \mathbb{R}^k$, and for every bounded
   maximal $(b + \mathbb{Z}^n)$-free convex set $K$ with $0 \in \mathrm{int}(K)$ and vertices
   $r : \mathrm{Fin}\,k \to \mathbb{R}^n$, extremality of $\sum_{i=1}^k s_i \ge 1$ on
   $C_{b + \mathbb{Z}^n}(r)$ is equivalent to defining a cut facet
   (`isCutFacet_convexHull_iff`,
   `isExtremeCutIneq_continuousFeasibleSet_iff_isCutFacet_of_isBounded`).

## Main declarations

- `Optimization.LatticeFree.notMem_interior_of_mem_extremePoints_orthogonalSlice`,
  `Optimization.LatticeFree.gauge_eq_one_of_mem_extremePoints_orthogonalSlice`,
  `Optimization.LatticeFree.exists_orthogonal_conic_rep_gauge_eq`,
  `Optimization.LatticeFree.exists_conic_decomp_orthogonalSlice_add_lineality`,
  `Optimization.LatticeFree.exists_simplicialCone_gauge_linear_decomp`.
- `Optimization.LatticeFree.isCutFacet_convexHull_iff`,
  `Optimization.LatticeFree.isExtremeCutIneq_continuousFeasibleSet_iff_isCutFacet_of_isBounded`.
-/

@[expose] public section

open Set Filter Topology PaperLib.Optimization.CutGenerating
open scoped Pointwise Matrix

namespace Optimization.LatticeFree

/-! ### Private algebraic and conic helpers -/

section Helpers

private lemma mem_convexHull_range_iff {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r : Fin k → E} {q : E} :
    q ∈ convexHull ℝ (Set.range r) ↔
      ∃ α : Fin k → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ ∑ i, α i • r i = q := by
  let C : Set E := {x | ∃ α : Fin k → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ ∑ i, α i • r i = x}
  have hC_conv : Convex ℝ C := by
    rintro x₁ ⟨α₁, hα₁, hs₁, rfl⟩ x₂ ⟨α₂, hα₂, hs₂, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * α₁ i + b * α₂ i,
      fun i ↦ add_nonneg (mul_nonneg ha (hα₁ i)) (mul_nonneg hb (hα₂ i)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs₁, hs₂]; linarith
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hr_sub : Set.range r ⊆ C := by
    classical
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i (1 : ℝ), fun j ↦ by by_cases hj : j = i <;> simp [hj], ?_, ?_⟩
    · simp
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  refine ⟨fun hq ↦ convexHull_min hr_sub hC_conv hq, fun ⟨α, hα, hsum, hcomb⟩ ↦ ?_⟩
  rw [← hcomb]
  exact (convex_convexHull ℝ (Set.range r)).sum_mem (fun i _ ↦ hα i) hsum
    fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

private lemma sub_decompose_orthogonal_lineality {n : ℕ} (K : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ p v : Fin n → ℝ, p ∈ dotOrthogonal (linealitySubmodule K) ∧
      v ∈ linealitySubmodule K ∧ x = p + v := by
  have htop := (isCompl_linealitySubmodule_dotOrthogonal K).codisjoint.eq_top
  obtain ⟨v, hv, p, hp, hvp⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := x))
  exact ⟨p, v, hp, hv, by rw [← hvp, add_comm]⟩

private lemma exists_nonneg_signed_sum_eq {h : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : Fin h → E) (y : Fin h → ℝ) :
    ∃ μPos μNeg : Fin h → ℝ, (∀ j, 0 ≤ μPos j) ∧ (∀ j, 0 ≤ μNeg j) ∧
      (∑ j, μPos j • l j) + (∑ j, μNeg j • (-l j)) = ∑ j, y j • l j := by
  refine ⟨fun j ↦ max (y j) 0, fun j ↦ max (-y j) 0,
    fun j ↦ le_max_right _ _, fun j ↦ le_max_right _ _, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
  congr 1; dsimp only
  rcases le_total 0 (y j) with hy | hy
  · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
  · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_sub, neg_neg]

private lemma sum_smul_sublinear_le {ι κ : Type*} [Fintype κ] {ψ : (ι → ℝ) → ℝ}
    (hsub : Subadditive.IsSublinear ψ) (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (u : κ → ι → ℝ) :
    ψ (∑ i, w i • u i) ≤ ∑ i, w i * ψ (u i) := by
  have haux : ∀ s : Finset κ, ψ (∑ i ∈ s, w i • u i) ≤ ∑ i ∈ s, w i * ψ (u i) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [hsub.map_zero]
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      calc ψ (w a • u a + ∑ i ∈ s, w i • u i)
          ≤ ψ (w a • u a) + ψ (∑ i ∈ s, w i • u i) := hsub.subadditive _ _
        _ = w a * ψ (u a) + ψ (∑ i ∈ s, w i • u i) := by rw [hsub.map_smul_of_nonneg (hw a)]
        _ ≤ w a * ψ (u a) + ∑ i ∈ s, w i * ψ (u i) := add_le_add le_rfl ih
  exact haux Finset.univ

end Helpers

/-! ### 1. Orthogonal-slice vertices and simplicial corner-ray decomposition -/

section SimplicialConeDecomposition

/-- For any `(affineLattice b)`-free set `K ⊆ (Fin n → ℝ)`, no extreme point of the orthogonal
slice `K ∩ (linealitySubmodule K)⊥` lies in `interior K`. -/
theorem notMem_interior_of_mem_extremePoints_orthogonalSlice {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hlf : IsLatticeFreeOn (affineLattice b) K) {v : Fin n → ℝ}
    (hv : v ∈ (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))).extremePoints ℝ) :
    v ∉ interior K := by
  intro hv_int
  set L := linealitySubmodule K
  have hO_ne_bot : dotOrthogonal L ≠ ⊥ := by
    intro hbot
    have hL_top : L = ⊤ := by
      have hcod := (isCompl_linealitySubmodule_dotOrthogonal K).codisjoint.eq_top
      rwa [hbot, sup_bot_eq] at hcod
    have hK_univ : K = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      have hxv : x - v ∈ L := hL_top.symm ▸ Submodule.mem_top
      simpa [one_smul, add_sub_cancel] using
        mem_linealitySubmodule_iff_forall_add_smul.mp hxv v hv.1.1 1
    exact Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hlf)
      (by rw [hK_univ, interior_univ]; trivial) (self_mem_affineLattice b)
  obtain ⟨u, huO, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hO_ne_bot
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hv_int
  let ε : ℝ := ρ / (2 * (‖u‖ + 1))
  have hε_pos : 0 < ε := div_pos hρ_pos (by positivity)
  have hεu_lt : ‖ε • u‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
    dsimp only [ε]
    calc (ρ / (2 * (‖u‖ + 1))) * ‖u‖ < (ρ / (2 * (‖u‖ + 1))) * (‖u‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hε_pos
      _ = ρ / 2 := by field_simp
      _ < ρ := half_lt_self hρ_pos
  have hplus : v + ε • u ∈ K ∩ (dotOrthogonal L : Set (Fin n → ℝ)) :=
    ⟨interior_subset (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hεu_lt)),
      (dotOrthogonal L).add_mem hv.1.2 ((dotOrthogonal L).smul_mem ε huO)⟩
  have hminus : v - ε • u ∈ K ∩ (dotOrthogonal L : Set (Fin n → ℝ)) :=
    ⟨interior_subset (hball (by
        simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hεu_lt)),
      (dotOrthogonal L).sub_mem hv.1.2 ((dotOrthogonal L).smul_mem ε huO)⟩
  have hseg : v ∈ openSegment ℝ (v + ε • u) (v - ε • u) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have heq := (mem_extremePoints_iff_left.mp hv).2 (v + ε • u) hplus (v - ε • u) hminus hseg
  have hεu0 : ε • u = 0 := by
    have := congrArg (· - v) heq; simpa using this
  exact hu0 ((smul_eq_zero.mp hεu0).resolve_left hε_pos.ne')

/-- For a maximal `(affineLattice b)`-free convex set `K ⊆ (Fin n → ℝ)` with `0 ∈ interior K`,
`gauge K v = 1` for every extreme point `v` of `K ∩ (linealitySubmodule K)⊥`. -/
theorem gauge_eq_one_of_mem_extremePoints_orthogonalSlice {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) {v : Fin n → ℝ}
    (hv : v ∈ (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))).extremePoints ℝ) :
    gauge K v = 1 := by
  have hnot_int := notMem_interior_of_mem_extremePoints_orthogonalSlice hmax.isLatticeFreeOn hv
  have hge : 1 ≤ gauge K v := by
    by_contra hlt; push Not at hlt
    exact hnot_int ((gauge_lt_one_iff_mem_interior hmax.convex
      (mem_interior_iff_mem_nhds.mp h0)).mp hlt)
  exact le_antisymm (gauge_le_one_of_mem hv.1.1) hge

/-- Every vector `p ∈ (linealitySubmodule K)⊥` admits a nonnegative conic representation over any
finite generating family `r : Fin k → Fin n → ℝ` of `K ∩ (linealitySubmodule K)⊥` whose weights sum
exactly to `gauge K p`. -/
theorem exists_orthogonal_conic_rep_gauge_eq {n k : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) {r : Fin k → Fin n → ℝ}
    (hr_hull : convexHull ℝ (Set.range r) =
      K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)))
    {p : Fin n → ℝ} (hpO : p ∈ dotOrthogonal (linealitySubmodule K)) :
    ∃ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i • r i = p) ∧ ∑ i, lam i = gauge K p := by
  by_cases hp0 : p = 0
  · subst hp0; exact ⟨0, fun _ ↦ le_rfl, by simp, by simp⟩
  · have hp_notL : p ∉ linealitySubmodule K := fun hpL ↦
      hp0 (Submodule.disjoint_def.mp
        (isCompl_linealitySubmodule_dotOrthogonal K).disjoint p hpL hpO)
    have ht_pos : 0 < gauge K p :=
      (gauge_nonneg p).lt_of_ne' fun h0g ↦
        hp_notL ((gauge_eq_zero_iff_mem_linealitySubmodule hmax h0).mp h0g)
    set t := gauge K p
    let q : Fin n → ℝ := t⁻¹ • p
    have hqK : q ∈ K := (gauge_le_one_iff_mem hmax.isClosed hmax.convex h0).mp <| by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht_pos.le), smul_eq_mul, inv_mul_cancel₀ ht_pos.ne']
    have hqP : q ∈ convexHull ℝ (Set.range r) :=
      hr_hull.symm ▸ ⟨hqK, (dotOrthogonal (linealitySubmodule K)).smul_mem t⁻¹ hpO⟩
    obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := mem_convexHull_range_iff.mp hqP
    refine ⟨fun i ↦ t * α i, fun i ↦ mul_nonneg ht_pos.le (hα_nn i), ?_, ?_⟩
    · simp only [mul_smul, ← Finset.smul_sum, hα_eq, q, smul_inv_smul₀ ht_pos.ne']
    · rw [← Finset.mul_sum, hα_sum, mul_one]

/-- **Corner-ray conic decomposition**: for a maximal `(affineLattice b)`-free convex set
`K ⊆ (Fin n → ℝ)` with `0 ∈ interior K`, `r : Fin k → Fin n → ℝ` enumerating the extreme points of
`K ∩ (linealitySubmodule K)⊥`, and `l : Fin h → Fin n → ℝ` spanning `linealitySubmodule K`, every
`x : Fin n → ℝ` is a nonnegative conic combination of `r`, `l`, and `-l` whose `r`-weights sum
exactly to `gauge K x`. -/
theorem exists_conic_decomp_orthogonalSlice_add_lineality {n k h : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hr : Set.range r =
      (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))).extremePoints ℝ)
    (hl_span : Submodule.span ℝ (Set.range l) = linealitySubmodule K) (x : Fin n → ℝ) :
    ∃ (lam : Fin k → ℝ) (μPos μNeg : Fin h → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ μPos j) ∧ (∀ j, 0 ≤ μNeg j) ∧
      x = (∑ i, lam i • r i) + (∑ j, μPos j • l j) + (∑ j, μNeg j • (-l j)) ∧
      ∑ i, lam i = gauge K x := by
  have hpoly_P := isPolytope_orthogonalSlice_of_maximalLatticeFree hmax ⟨0, h0⟩
  have hr_hull : convexHull ℝ (Set.range r) =
      K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)) := by
    rw [hr, ← hpoly_P.convexHull_extremePoints]
  obtain ⟨p, v, hpO, hvL, rfl⟩ := sub_decompose_orthogonal_lineality K x
  obtain ⟨lam, hlam_nn, hlam_eq, hlam_sum⟩ :=
    exists_orthogonal_conic_rep_gauge_eq hmax h0 hr_hull hpO
  obtain ⟨y, hy_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hl_span.symm ▸ hvL)
  obtain ⟨μPos, μNeg, hPos, hNeg, hμ_eq⟩ := exists_nonneg_signed_sum_eq l y
  refine ⟨lam, μPos, μNeg, hlam_nn, hPos, hNeg, ?_, ?_⟩
  · rw [add_assoc, hlam_eq, hμ_eq, hy_eq]
  · rw [hlam_sum, gauge_add_of_mem_linealitySubmodule hmax.convex h0 hvL p]

/-- **Active-facet simplicial cone decomposition of `gauge K`**: under the hypotheses of
`exists_conic_decomp_orthogonalSlice_add_lineality`, every `x : Fin n → ℝ` lies in a simplicial
corner-ray cone generated by a linearly independent subset `{r i | i ∈ I}` of extreme points of
`K ∩ (linealitySubmodule K)⊥` together with `± l_j`, on which `gauge K` is linear and agrees with
an active facet linear functional `a₀ ⬝ᵥ ·`. -/
theorem exists_simplicialCone_gauge_linear_decomp {n k h : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hr : Set.range r =
      (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))).extremePoints ℝ)
    (hl_span : Submodule.span ℝ (Set.range l) = linealitySubmodule K) (x : Fin n → ℝ) :
    ∃ (I : Finset (Fin k)) (a₀ : Fin n → ℝ) (lam : I → ℝ) (μPos μNeg : Fin h → ℝ),
      LinearIndependent ℝ (fun i : I ↦ r i.1) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ μPos j) ∧ (∀ j, 0 ≤ μNeg j) ∧
      x = (∑ i : I, lam i • r i.1) + (∑ j, μPos j • l j) + (∑ j, μNeg j • (-l j)) ∧
      ∀ (w : I → ℝ) (v : Fin n → ℝ), (∀ i, 0 ≤ w i) → v ∈ linealitySubmodule K →
        gauge K ((∑ i : I, w i • r i.1) + v) = ∑ i : I, w i ∧
        gauge K ((∑ i : I, w i • r i.1) + v) = a₀ ⬝ᵥ ((∑ i : I, w i • r i.1) + v) := by
  classical
  set L := linealitySubmodule K
  set P := K ∩ (dotOrthogonal L : Set (Fin n → ℝ))
  have hpoly_P : Convex.IsPolytope P :=
    isPolytope_orthogonalSlice_of_maximalLatticeFree hmax ⟨0, h0⟩
  obtain ⟨p, v, hpO, hvL, rfl⟩ := sub_decompose_orthogonal_lineality K x
  have hvL' : v ∈ Submodule.span ℝ (Set.range l) := hl_span.symm ▸ (hvL : v ∈ L)
  obtain ⟨y, hy_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hvL'
  obtain ⟨μPos, μNeg, hPos, hNeg, hμ_eq⟩ := exists_nonneg_signed_sum_eq l y
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨∅, 0, fun i ↦ False.elim (Finset.notMem_empty i.1 i.2), μPos, μNeg,
      linearIndependent_empty_type, fun i ↦ False.elim (Finset.notMem_empty i.1 i.2),
      hPos, hNeg, by rw [add_assoc, hμ_eq, hy_eq]; simp, fun w v' _ hv'L ↦ ?_⟩
    have hg0 : gauge K v' = 0 := (gauge_eq_zero_iff_mem_linealitySubmodule hmax h0).mpr hv'L
    simp [hg0]
  · obtain ⟨m, a, hirr, hKeq, _⟩ :=
      exists_isIrredundantHalfspaceRep_one_of_isMaximalLatticeFreeConvex hmax h0
    have hlf_h : IsLatticeFreeOn (affineLattice b) (halfspaceInter a (fun _ ↦ 1)) :=
      hKeq ▸ hmax.isLatticeFreeOn
    have hm : (Finset.univ : Finset (Fin m)).Nonempty :=
      nonempty_univ_of_isLatticeFreeOn_halfspaceInter_one hlf_h
    have hp_notL : p ∉ L := fun hpL ↦
      hp0 (Submodule.disjoint_def.mp
        (isCompl_linealitySubmodule_dotOrthogonal K).disjoint p hpL hpO)
    have ht_pos : 0 < gauge K p :=
      (gauge_nonneg p).lt_of_ne' fun h0g ↦
        hp_notL ((gauge_eq_zero_iff_mem_linealitySubmodule hmax h0).mp h0g)
    set t := gauge K p
    let q : Fin n → ℝ := t⁻¹ • p
    have hq_gauge : gauge K q = 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht_pos.le), smul_eq_mul, inv_mul_cancel₀ ht_pos.ne']
    have hqP : q ∈ P :=
      ⟨(gauge_le_one_iff_mem hmax.isClosed hmax.convex h0).mp hq_gauge.le,
        (dotOrthogonal L).smul_mem t⁻¹ hpO⟩
    have hsup_q : Finset.univ.sup' hm (fun i ↦ a i ⬝ᵥ q) = 1 := by
      rw [← gauge_halfspaceInter_one_eq_sup'_of_isLatticeFreeOn hlf_h hm q, ← hKeq, hq_gauge]
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hm (fun i ↦ a i ⬝ᵥ q)
    have ha₀_q : a i₀ ⬝ᵥ q = 1 := hi₀_eq.symm.trans hsup_q
    let f : StrongDual ℝ (Fin n → ℝ) := ∑ j : Fin n, a i₀ j • ContinuousLinearMap.proj j
    have hf_apply : ∀ u : Fin n → ℝ, f u = a i₀ ⬝ᵥ u := fun u ↦ by simp [f, dotProduct]
    let F : Set (Fin n → ℝ) := {u ∈ P | a i₀ ⬝ᵥ u = 1}
    have hF_face : Convex.IsFace P F := by
      rw [Convex.isFace_iff]; intro _; refine ⟨f, ?_⟩
      ext u; simp only [F, mem_ofPred_eq, hf_apply]
      refine and_congr_right fun huP ↦ ⟨fun heq y hyP ↦ ?_, fun hmax_u ↦ ?_⟩
      · rw [heq]; exact mem_halfspaceInter_iff.mp (hKeq ▸ hyP.1) i₀
      · exact le_antisymm (mem_halfspaceInter_iff.mp (hKeq ▸ huP.1) i₀) (ha₀_q ▸ hmax_u q hqP)
    have hF_eq : F = convexHull ℝ (P.extremePoints ℝ ∩ F) :=
      hF_face.eq_convexHull_extremePoints hpoly_P
    have hq_hull : q ∈ convexHull ℝ (P.extremePoints ℝ ∩ F) := hF_eq ▸ ⟨hqP, ha₀_q⟩
    rw [convexHull_eq_union] at hq_hull
    simp only [mem_iUnion, exists_prop] at hq_hull
    obtain ⟨T, hT_sub, hT_aff, hq_T⟩ := hq_hull
    rw [Finset.convexHull_eq] at hq_T
    obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := hq_T
    have hT_mem_range : ∀ u : T, ∃ i : Fin k, r i = u.1 := fun u ↦ by
      rw [← Set.mem_range, hr]; exact (hT_sub u.2).1
    choose idx hidx using hT_mem_range
    have hidx_inj : Function.Injective idx := fun u₁ u₂ h ↦ Subtype.ext <| by
      rw [← hidx u₁, ← hidx u₂, h]
    let I : Finset (Fin k) := Finset.univ.image idx
    have heq_equiv : ∃ e : T ≃ I, ∀ u : T, (e u).1 = idx u := by
      refine ⟨Equiv.ofBijective (fun u ↦ ⟨idx u, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩)
        ⟨fun u₁ u₂ h ↦ hidx_inj (congrArg Subtype.val h), fun ⟨i, hi⟩ ↦ ?_⟩, fun _ ↦ rfl⟩
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hi
      exact ⟨u, Subtype.ext hu⟩
    obtain ⟨e, he⟩ := heq_equiv
    have ha₀_r : ∀ i : I, a i₀ ⬝ᵥ r i.1 = 1 := fun i ↦ by
      have hri : r i.1 = (e.symm i).1 := by
        rw [← hidx (e.symm i), ← he (e.symm i), e.apply_symm_apply]
      rw [hri]; exact (hT_sub (e.symm i).2).2.2
    have hI_aff : AffineIndependent ℝ (fun i : I ↦ r i.1) := by
      have hcomp : (fun i : I ↦ r i.1) = (fun u : T ↦ u.1) ∘ e.symm := funext fun i ↦ by
        simp only [Function.comp_apply]
        rw [← hidx (e.symm i), ← he (e.symm i), e.apply_symm_apply]
      rw [hcomp]
      exact hT_aff.comp_embedding e.symm.toEmbedding
    have hI_lin : LinearIndependent ℝ (fun i : I ↦ r i.1) :=
      (linearIndependent_iff_affineIndependent_of_dotProduct_eq_one ha₀_r).mpr hI_aff
    let lam : I → ℝ := fun i ↦ t * α (e.symm i).1
    have hlam_nn : ∀ i : I, 0 ≤ lam i := fun i ↦ mul_nonneg ht_pos.le (hα_nn _ (e.symm i).2)
    have hsum_lam : ∑ i : I, lam i • r i.1 = p := by
      have hq_sum : ∑ i : I, α (e.symm i).1 • r i.1 = q := by
        have h1 : ∑ i : I, α (e.symm i).1 • r i.1 = ∑ u : T, α u.1 • u.1 := by
          refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
          rw [← hidx (e.symm i), ← he (e.symm i), e.apply_symm_apply]
        rw [h1, Finset.sum_coe_sort T (fun u ↦ α u • u)]
        rwa [Finset.centerMass_eq_of_sum_1 _ id hα_sum] at hα_eq
      calc ∑ i : I, lam i • r i.1 = t • ∑ i : I, α (e.symm i).1 • r i.1 := by
            simp only [lam, mul_smul, Finset.smul_sum]
        _ = t • q := by rw [hq_sum]
        _ = p := smul_inv_smul₀ ht_pos.ne' p
    have ha₀_L : ∀ v' ∈ L, a i₀ ⬝ᵥ v' = 0 := fun v' hv' ↦ by
      have hv'_h : v' ∈ (linealitySubmodule (halfspaceInter a (fun _ ↦ 1)) : Set (Fin n → ℝ)) :=
        hKeq ▸ hv'
      rw [linealitySubmodule_halfspaceInter hirr.nonempty] at hv'_h
      exact hv'_h i₀
    refine ⟨I, a i₀, lam, μPos, μNeg, hI_lin, hlam_nn, hPos, hNeg,
      by rw [add_assoc, hsum_lam, hμ_eq, hy_eq], fun w v' hw hv'L ↦ ?_⟩
    have hsub_g := isSublinear_gauge hmax.convex
      (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0))
    have hle : gauge K ((∑ i : I, w i • r i.1) + v') ≤ ∑ i : I, w i := by
      rw [gauge_add_of_mem_linealitySubmodule hmax.convex h0 hv'L]
      calc gauge K (∑ i : I, w i • r i.1) ≤ ∑ i : I, w i * gauge K (r i.1) :=
            sum_smul_sublinear_le hsub_g w hw (fun i ↦ r i.1)
        _ = ∑ i : I, w i := Finset.sum_congr rfl fun i _ ↦ by
            rw [gauge_eq_one_of_mem_extremePoints_orthogonalSlice hmax h0 (hr ▸ ⟨i.1, rfl⟩),
              mul_one]
    have hdot : a i₀ ⬝ᵥ ((∑ i : I, w i • r i.1) + v') = ∑ i : I, w i := by
      rw [dotProduct_add, dotProduct_sum, ha₀_L v' hv'L, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [dotProduct_smul, smul_eq_mul, ha₀_r i, mul_one]
    have hge : ∑ i : I, w i ≤ gauge K ((∑ i : I, w i • r i.1) + v') := by
      rw [← hdot, hKeq, gauge_halfspaceInter_one_eq_sup'_of_isLatticeFreeOn hlf_h hm]
      exact Finset.le_sup' (fun j ↦ a j ⬝ᵥ _) (Finset.mem_univ i₀)
    exact ⟨le_antisymm hle hge, (le_antisymm hle hge).trans hdot.symm⟩

end SimplicialConeDecomposition

/-! ### 2. Cut-facet convex-hull invariance and bounded equivalence -/

section BoundedCutFacet

/-- A cut inequality `c ⬝ᵥ s ≥ 1` defines a cut facet on `convexHull ℝ P` if and only if it defines
a cut facet on `P`. -/
theorem isCutFacet_convexHull_iff {k : ℕ} {P : Set (Fin k → ℝ)} {c : Fin k → ℝ} :
    IsCutFacet (convexHull ℝ P) c ↔ IsCutFacet P c := by
  classical
  refine ⟨fun hf ↦ ?_, isCutFacet_convexHull_of_isCutFacet⟩
  obtain ⟨hc_hull, s, hs, hlin⟩ := isCutFacet_iff.mp hf
  have hcP : IsCutIneq P c := isCutIneq_convexHull_iff.mp hc_hull
  let F : Set (Fin k → ℝ) := {x ∈ P | c ⬝ᵥ x = 1}
  have hs_span : ∀ j : Fin k, s j ∈ Submodule.span ℝ F := fun j ↦ by
    have hmem := (hs j).1
    rw [convexHull_eq_union_convexHull_finite_subsets] at hmem
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨t, htP, hst⟩ := hmem
    rw [Finset.convexHull_eq] at hst
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hst
    rw [Finset.centerMass_eq_of_sum_1 _ id hw_sum] at hw_eq
    simp only [id] at hw_eq
    have hdot_sum : ∑ y ∈ t, w y * (c ⬝ᵥ y - 1) = 0 := by
      have h1 : ∑ y ∈ t, w y * (c ⬝ᵥ y) = 1 := by
        calc ∑ y ∈ t, w y * (c ⬝ᵥ y) = c ⬝ᵥ (∑ y ∈ t, w y • y) := by
              rw [dotProduct_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
                rw [dotProduct_smul, smul_eq_mul]
          _ = c ⬝ᵥ s j := by rw [hw_eq]
          _ = 1 := (hs j).2
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h1, hw_sum, sub_self]
    have hterm_nn : ∀ y ∈ t, 0 ≤ w y * (c ⬝ᵥ y - 1) := fun y hy ↦
      mul_nonneg (hw_nn y hy) (sub_nonneg.mpr (isCutIneq_iff.mp hcP y (htP hy)))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdot_sum
    rw [← hw_eq]
    refine (Submodule.span ℝ F).sum_mem fun y hy ↦ ?_
    rcases mul_eq_zero.mp (hterm_zero y hy) with hw0 | hc1
    · rw [hw0, zero_smul]; exact (Submodule.span ℝ F).zero_mem
    · exact (Submodule.span ℝ F).smul_mem (w y) (Submodule.subset_span ⟨htP hy, sub_eq_zero.mp hc1⟩)
  have hF_span : Submodule.span ℝ F = ⊤ := by
    have hs_top : Submodule.span ℝ (Set.range s) = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| by
        rw [finrank_span_eq_card hlin, Fintype.card_fin, Module.finrank_fin_fun]
    refine top_unique ?_
    rw [← hs_top]
    exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hs_span j)
  obtain ⟨B, hBF, hspanB, hlinB⟩ := exists_linearIndependent ℝ F
  have hspanB_top : Submodule.span ℝ B = ⊤ := hspanB.trans hF_span
  have hfinB : B.Finite := hlinB.setFinite
  let _ := hfinB.fintype
  have hcardB : Fintype.card B = k := by
    have h1 := (Module.finrank_eq_card_basis
      (Module.Basis.mk hlinB (by rw [Subtype.range_coe]; exact hspanB_top.ge))).symm
    simpa [Module.finrank_fin_fun] using h1
  let e : Fin k ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
  exact isCutFacet_iff.mpr ⟨hcP, fun j ↦ (e j).1, fun j ↦ hBF (e j).2,
    hlinB.comp e e.injective⟩

private lemma finite_inter_affineLattice_of_isBounded {n : ℕ} {b : Fin n → ℝ}
    {B : Set (Fin n → ℝ)} (hB : Bornology.IsBounded B) :
    (B ∩ affineLattice b).Finite := by
  obtain ⟨F, hF_cov⟩ := hB.isCompact_closure.elim_finite_subcover
    (fun c : Fin n → ℝ ↦ Metric.ball c (1 / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  have hsub : B ∩ affineLattice b ⊆ ⋃ c ∈ F, Metric.ball c (1 / 2) ∩ affineLattice b :=
    fun x ⟨hxB, hxS⟩ ↦ by
      obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hF_cov (subset_closure hxB))
      exact Set.mem_iUnion₂.mpr ⟨c, hcF, hxc, hxS⟩
  refine (F.finite_toSet.biUnion (t := fun c ↦ Metric.ball c (1 / 2) ∩ affineLattice b) fun c _ ↦
    Set.Subsingleton.finite fun x ⟨hxc, hxS⟩ y ⟨hyc, hyS⟩ ↦ ?_).subset hsub
  by_contra hxy
  obtain ⟨z₁, rfl⟩ := mem_affineLattice_iff.mp hxS
  obtain ⟨z₂, rfl⟩ := mem_affineLattice_iff.mp hyS
  obtain ⟨j, hj⟩ : ∃ j : Fin n, z₁ j ≠ z₂ j :=
    by_contra fun hall ↦ by push Not at hall; exact hxy (by rw [funext hall])
  have hge1 : (1 : ℝ) ≤ dist (b + intCastVec z₁) (b + intCastVec z₂) := by
    have h1 : (1 : ℝ) ≤ |(z₁ j : ℝ) - (z₂ j : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj)
    calc (1 : ℝ) ≤ |(z₁ j : ℝ) - (z₂ j : ℝ)| := h1
      _ = ‖((b + intCastVec z₁) - (b + intCastVec z₂)) j‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖(b + intCastVec z₁) - (b + intCastVec z₂)‖ := norm_le_pi_norm _ j
      _ = dist (b + intCastVec z₁) (b + intCastVec z₂) := (dist_eq_norm _ _).symm
  have hlt1 : dist (b + intCastVec z₁) (b + intCastVec z₂) < 1 :=
    (dist_triangle _ c _).trans_lt (by
      rw [dist_comm c]; linarith [Metric.mem_ball.mp hxc, Metric.mem_ball.mp hyc])
  linarith

private lemma isConvexPolyhedron_fiber_le_two {n k : ℕ} (r : Fin k → Fin n → ℝ)
    (z : Fin n → ℝ) :
    TauCeti.IsConvexPolyhedron
      {s : Fin k → ℝ | (∀ i, 0 ≤ s i) ∧ (∑ i, s i • r i = z) ∧ ∑ i, s i ≤ 2} := by
  let a1 : Fin k → Fin k → ℝ := fun i ↦ -Pi.single i (1 : ℝ)
  let b1 : Fin k → ℝ := fun _ ↦ 0
  let a2 : Fin n → Fin k → ℝ := fun j i ↦ r i j
  let b2 : Fin n → ℝ := fun j ↦ z j
  let a3 : Fin n → Fin k → ℝ := fun j i ↦ -r i j
  let b3 : Fin n → ℝ := fun j ↦ -z j
  let a4 : Fin 1 → Fin k → ℝ := fun _ _ ↦ 1
  let b4 : Fin 1 → ℝ := fun _ ↦ 2
  have ha1 : ∀ (s : Fin k → ℝ) (i : Fin k), a1 i ⬝ᵥ s ≤ b1 i ↔ 0 ≤ s i := fun s i ↦ by
    dsimp only [a1, b1]; rw [neg_dotProduct, single_dotProduct, one_mul, neg_nonpos]
  have ha2 : ∀ (s : Fin k → ℝ) (j : Fin n), a2 j ⬝ᵥ s = (∑ i : Fin k, s i • r i) j :=
    fun s j ↦ by simp [a2, dotProduct, Finset.sum_apply, mul_comm]
  have ha3 : ∀ (s : Fin k → ℝ) (j : Fin n), a3 j ⬝ᵥ s = -((∑ i : Fin k, s i • r i) j) :=
    fun s j ↦ by simp [a3, dotProduct, Finset.sum_apply, mul_comm, Finset.sum_neg_distrib]
  have ha4 : ∀ s : Fin k → ℝ, (∀ i : Fin 1, a4 i ⬝ᵥ s ≤ b4 i) ↔ ∑ i : Fin k, s i ≤ 2 := fun s ↦ by
    simp [a4, b4, dotProduct]
  have heq : {s : Fin k → ℝ | (∀ i, 0 ≤ s i) ∧ (∑ i, s i • r i = z) ∧ ∑ i, s i ≤ 2} =
      halfspaceInter a1 b1 ∩ halfspaceInter a2 b2 ∩
        halfspaceInter a3 b3 ∩ halfspaceInter a4 b4 := by
    ext s
    simp only [mem_ofPred_eq, Set.mem_inter_iff, mem_halfspaceInter_iff, ha1, ha2, ha3, ha4, b2,
      b3, neg_le_neg_iff]
    exact ⟨fun ⟨hnn, heqz, hle2⟩ ↦ ⟨⟨⟨hnn, fun j ↦ (congrFun heqz j).le⟩,
        fun j ↦ (congrFun heqz j).ge⟩, hle2⟩,
      fun ⟨⟨⟨hnn, hle⟩, hge⟩, hle2⟩ ↦ ⟨hnn, funext fun j ↦ le_antisymm (hle j) (hge j), hle2⟩⟩
  rw [heq]
  exact (((isConvexPolyhedron_halfspaceInter a1 b1).inter
    (isConvexPolyhedron_halfspaceInter a2 b2)).inter
    (isConvexPolyhedron_halfspaceInter a3 b3)).inter
    (isConvexPolyhedron_halfspaceInter a4 b4)

private lemma exists_gauge_gap_two_smul_sdiff {n : ℕ} {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) (hbdd : Bornology.IsBounded K) :
    ∃ η : ℝ, 1 < η ∧ η ≤ 2 ∧
      ∀ z ∈ (((2 : ℝ) • K) ∩ affineLattice b) \ K, η ≤ gauge K z := by
  classical
  have h2K_bdd : Bornology.IsBounded ((2 : ℝ) • K) := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → ℝ)).mp hbdd
    refine Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → ℝ)).mpr ⟨2 * R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx) zero_le_two
  set B1 : Set (Fin n → ℝ) := (((2 : ℝ) • K) ∩ affineLattice b) \ K
  have hB1_fin : B1.Finite := (finite_inter_affineLattice_of_isBounded h2K_bdd).sdiff
  rcases B1.eq_empty_or_nonempty with hB1e | hB1ne
  · exact ⟨2, by norm_num, le_rfl, fun z hz ↦ (Set.eq_empty_iff_forall_notMem.mp hB1e z hz).elim⟩
  · let _ := hB1_fin.fintype
    have hne_u : (Finset.univ : Finset B1).Nonempty :=
      let ⟨z, hz⟩ := hB1ne; ⟨⟨z, hz⟩, Finset.mem_univ _⟩
    obtain ⟨z₀, _, hz₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset B1)
      (fun z : B1 ↦ gauge K z.1) hne_u
    have hgt1 : 1 < gauge K z₀.1 := by
      by_contra hle; push Not at hle
      exact z₀.2.2 ((gauge_le_one_iff_mem hmax.isClosed hmax.convex h0).mp hle)
    exact ⟨min 2 (gauge K z₀.1), lt_min (by norm_num) hgt1, min_le_left _ _, fun z hz ↦
      (min_le_right _ _).trans (hz₀_min ⟨z, hz⟩ (Finset.mem_univ _))⟩

private lemma exists_fiber_perturbation_bound {n k : ℕ} {S : Set (Fin n → ℝ)}
    {r : Fin k → Fin n → ℝ} {d : Fin k → ℝ}
    (hc1_valid : IsCutIneq (continuousFeasibleSet S r) (fun _ ↦ 1))
    (hdF : ∀ s ∈ continuousFeasibleSet S r, (fun _ ↦ 1) ⬝ᵥ s = 1 → d ⬝ᵥ s = 0)
    {z : Fin n → ℝ} (hzS : z ∈ S) :
    ∃ εz : ℝ, 0 < εz ∧
      ∀ s : Fin k → ℝ, (∀ i, 0 ≤ s i) → (∑ i, s i • r i = z) → ∑ i, s i ≤ 2 →
        εz * |d ⬝ᵥ s| ≤ (fun _ ↦ 1) ⬝ᵥ s - 1 := by
  classical
  set c1 : Fin k → ℝ := fun _ ↦ 1
  let Qz : Set (Fin k → ℝ) :=
    {s | (∀ i, 0 ≤ s i) ∧ (∑ i, s i • r i = z) ∧ ∑ i, s i ≤ 2}
  rcases Qz.eq_empty_or_nonempty with hQe | hQne
  · exact ⟨1, zero_lt_one, fun s h1 h2 h3 ↦ by
      have : s ∈ Qz := ⟨h1, h2, h3⟩; rw [hQe] at this; exact False.elim this⟩
  · have hQz_poly : TauCeti.IsConvexPolyhedron Qz := isConvexPolyhedron_fiber_le_two r z
    have hQz_bdd : Bornology.IsBounded Qz :=
      Metric.isBounded_iff_subset_closedBall (c := (0 : Fin k → ℝ)).mpr ⟨2, fun s hs ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hs.1 i)]
        exact (Finset.single_le_sum (fun j _ ↦ hs.1 j) (Finset.mem_univ i)).trans hs.2.2⟩
    have hQz_comp : IsCompact Qz :=
      Metric.isCompact_of_isClosed_isBounded hQz_poly.isClosed hQz_bdd
    have hQz_tope : Convex.IsPolytope Qz :=
      (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hQne, hQz_comp, hQz_poly⟩).2
    let Vz : Set (Fin k → ℝ) := Qz.extremePoints ℝ
    have hVz_fin : Vz.Finite := hQz_tope.extremePoints_finite
    have hVz_sub_P : ∀ v ∈ Vz, v ∈ continuousFeasibleSet S r := fun v hv ↦
      mem_continuousFeasibleSet_iff.mpr ⟨hv.1.1, hv.1.2.1.symm ▸ hzS⟩
    let VzStrict : Set (Fin k → ℝ) := {v ∈ Vz | 1 < c1 ⬝ᵥ v}
    have hVzS_fin : VzStrict.Finite := hVz_fin.subset fun _ h ↦ h.1
    have hεz_ex : ∃ εz : ℝ, 0 < εz ∧ ∀ v ∈ Vz, εz * |d ⬝ᵥ v| ≤ c1 ⬝ᵥ v - 1 := by
      rcases VzStrict.eq_empty_or_nonempty with hVe | hVne
      · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
        have hge1 : 1 ≤ c1 ⬝ᵥ v := isCutIneq_iff.mp hc1_valid v (hVz_sub_P v hv)
        have heq1 : c1 ⬝ᵥ v = 1 := le_antisymm (by_contra fun hgt ↦ by
          push Not at hgt; have : v ∈ VzStrict := ⟨hv, hgt⟩; rw [hVe] at this; exact this) hge1
        rw [hdF v (hVz_sub_P v hv) heq1, abs_zero, mul_zero, heq1, sub_self]
      · let _ := hVzS_fin.fintype
        have hne_v : (Finset.univ : Finset VzStrict).Nonempty :=
          let ⟨v, hv⟩ := hVne; ⟨⟨v, hv⟩, Finset.mem_univ _⟩
        obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset VzStrict)
          (fun v : VzStrict ↦ (c1 ⬝ᵥ v.1 - 1) / (|d ⬝ᵥ v.1| + 1)) hne_v
        let εz : ℝ := (c1 ⬝ᵥ v₀.1 - 1) / (|d ⬝ᵥ v₀.1| + 1)
        have hεz_pos : 0 < εz := div_pos (sub_pos.mpr v₀.2.2) (by positivity)
        refine ⟨εz, hεz_pos, fun v hv ↦ ?_⟩
        have hge1 : 1 ≤ c1 ⬝ᵥ v := isCutIneq_iff.mp hc1_valid v (hVz_sub_P v hv)
        rcases hge1.eq_or_lt with heq1 | hlt1
        · rw [hdF v (hVz_sub_P v hv) heq1.symm, abs_zero, mul_zero, ← heq1, sub_self]
        · have hle_v : εz ≤ (c1 ⬝ᵥ v - 1) / (|d ⬝ᵥ v| + 1) :=
            hv₀_min ⟨v, ⟨hv, hlt1⟩⟩ (Finset.mem_univ _)
          have hmul : εz * (|d ⬝ᵥ v| + 1) ≤ c1 ⬝ᵥ v - 1 :=
            (le_div_iff₀ (by positivity)).mp hle_v
          nlinarith
    obtain ⟨εz, hεz_pos, hεz_V⟩ := hεz_ex
    refine ⟨εz, hεz_pos, fun s h1 h2 h3 ↦ ?_⟩
    let G : Set (Fin k → ℝ) := {s | εz * |d ⬝ᵥ s| ≤ c1 ⬝ᵥ s - 1}
    have hconv_good : Convex ℝ G := by
      intro x hx y hy a b ha hb hab
      have hx' : εz * |d ⬝ᵥ x| ≤ c1 ⬝ᵥ x - 1 := hx
      have hy' : εz * |d ⬝ᵥ y| ≤ c1 ⬝ᵥ y - 1 := hy
      change εz * |d ⬝ᵥ (a • x + b • y)| ≤ c1 ⬝ᵥ (a • x + b • y) - 1
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have habs : |a * (d ⬝ᵥ x) + b * (d ⬝ᵥ y)| ≤ a * |d ⬝ᵥ x| + b * |d ⬝ᵥ y| := by
        calc |a * (d ⬝ᵥ x) + b * (d ⬝ᵥ y)|
            ≤ |a * (d ⬝ᵥ x)| + |b * (d ⬝ᵥ y)| := abs_add_le _ _
          _ = a * |d ⬝ᵥ x| + b * |d ⬝ᵥ y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith [mul_le_mul_of_nonneg_left habs hεz_pos.le]
    have hsQz : s ∈ convexHull ℝ Vz :=
      hQz_tope.convexHull_extremePoints ▸ (⟨h1, h2, h3⟩ : s ∈ Qz)
    exact convexHull_min (fun v hv ↦ hεz_V v hv) hconv_good hsQz

/-- For a bounded maximal `(affineLattice b)`-free convex set `K ⊆ (Fin n → ℝ)` with
`0 ∈ interior K` and `r : Fin k → Fin n → ℝ` enumerating `K.extremePoints ℝ`, the all-ones cut
inequality `∑ i, s i ≥ 1` is extreme on `continuousFeasibleSet (affineLattice b) r` if and only if
it defines a cut facet (`IsCutFacet`). -/
theorem isExtremeCutIneq_continuousFeasibleSet_iff_isCutFacet_of_isBounded {n k : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    (hbdd : Bornology.IsBounded K)
    {r : Fin k → Fin n → ℝ} (hr : Set.range r = K.extremePoints ℝ) :
    IsExtremeCutIneq (continuousFeasibleSet (affineLattice b) r) (fun _ ↦ 1) ↔
      IsCutFacet (continuousFeasibleSet (affineLattice b) r) (fun _ ↦ 1) := by
  classical
  refine ⟨fun hext ↦ ?_, IsCutFacet.isExtremeCutIneq⟩
  set S := affineLattice b
  set P := continuousFeasibleSet S r
  set c1 : Fin k → ℝ := fun _ ↦ 1
  have hc1_valid : IsCutIneq P c1 := hext.isCutIneq
  let F : Set (Fin k → ℝ) := {s ∈ P | c1 ⬝ᵥ s = 1}
  suffices hspan : Submodule.span ℝ F = ⊤ by
    obtain ⟨B, hBF, hspanB, hlinB⟩ := exists_linearIndependent ℝ F
    have hspanB_top : Submodule.span ℝ B = ⊤ := hspanB.trans hspan
    have hfinB : B.Finite := hlinB.setFinite
    let _ := hfinB.fintype
    have hcardB : Fintype.card B = k := by
      have h1 := (Module.finrank_eq_card_basis
        (Module.Basis.mk hlinB (by rw [Subtype.range_coe]; exact hspanB_top.ge))).symm
      simpa [Module.finrank_fin_fun] using h1
    let e : Fin k ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
    exact isCutFacet_iff.mpr ⟨hc1_valid, fun j ↦ (e j).1, fun j ↦ hBF (e j).2,
      hlinB.comp e e.injective⟩
  by_contra hspan_ne
  have hO_ne : dotOrthogonal (Submodule.span ℝ F) ≠ ⊥ := fun hbot ↦ hspan_ne <| by
    have hcod := (isCompl_dotOrthogonal (Submodule.span ℝ F)).codisjoint.eq_top
    rwa [hbot, sup_bot_eq] at hcod
  obtain ⟨d, hdO, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hO_ne
  have hdF : ∀ s ∈ F, d ⬝ᵥ s = 0 := fun s hs ↦ by
    have h0' := mem_dotOrthogonal_iff.mp hdO s (Submodule.subset_span hs)
    rwa [dotProduct_comm] at h0'
  have hL : linealitySubmodule K = ⊥ :=
    linealitySubmodule_eq_bot_of_isBounded hbdd ⟨0, interior_subset h0⟩
  have hgr : ∀ i : Fin k, gauge K (r i) = 1 := fun i ↦ by
    have hslice : K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)) = K := by
      ext x; simp [hL]
    exact gauge_eq_one_of_mem_extremePoints_orthogonalSlice hmax h0 (hslice.symm ▸ hr ▸ ⟨i, rfl⟩)
  obtain ⟨η, hη_gt1, hη_le2, hη_le⟩ := exists_gauge_gap_two_smul_sdiff hmax h0 hbdd
  have hKS_fin : (K ∩ S).Finite := finite_inter_affineLattice_of_isBounded hbdd
  have hex_fiber : ∀ z : (K ∩ S : Set (Fin n → ℝ)), ∃ εz : ℝ, 0 < εz ∧
      ∀ s : Fin k → ℝ, (∀ i, 0 ≤ s i) → (∑ i, s i • r i = z.1) → ∑ i, s i ≤ 2 →
        εz * |d ⬝ᵥ s| ≤ c1 ⬝ᵥ s - 1 := fun z ↦
    exists_fiber_perturbation_bound hc1_valid (fun s hs h1 ↦ hdF s ⟨hs, h1⟩) z.2.2
  choose εz hεz_pos hεz_le using hex_fiber
  let ε0 : ℝ := (η - 1) / (‖d‖ * η + 1)
  have hε0_pos : 0 < ε0 := div_pos (sub_pos.mpr hη_gt1) (by positivity)
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε0 ∧ ∀ z : (K ∩ S : Set (Fin n → ℝ)), ε ≤ εz z := by
    rcases (K ∩ S).eq_empty_or_nonempty with hKe | hKne
    · exact ⟨ε0, hε0_pos, le_rfl, fun z ↦ False.elim (by simpa [hKe] using z.2)⟩
    · let _ := hKS_fin.fintype
      have hne_z : (Finset.univ : Finset (K ∩ S : Set (Fin n → ℝ))).Nonempty :=
        let ⟨z, hz⟩ := hKne; ⟨⟨z, hz⟩, Finset.mem_univ _⟩
      obtain ⟨z₀, _, hz₀_min⟩ := Finset.exists_min_image
        (Finset.univ : Finset (K ∩ S : Set (Fin n → ℝ))) εz hne_z
      exact ⟨min ε0 (εz z₀), lt_min hε0_pos (hεz_pos z₀), min_le_left _ _, fun z ↦
        (min_le_right _ _).trans (hz₀_min z (Finset.mem_univ _))⟩
  obtain ⟨ε, hε_pos, hε_le0, hε_lez⟩ := hε_ex
  have hbound : ∀ s ∈ P, ε * |d ⬝ᵥ s| ≤ c1 ⬝ᵥ s - 1 := fun s hs ↦ by
    have hs_nn := (mem_continuousFeasibleSet_iff.mp hs).1
    have hc1_eq : c1 ⬝ᵥ s = ∑ i, s i := by simp [c1, dotProduct]
    by_cases hgeη : η ≤ c1 ⬝ᵥ s
    · have hds : |d ⬝ᵥ s| ≤ ‖d‖ * (c1 ⬝ᵥ s) := by
        have hl1 : l1Norm s = c1 ⬝ᵥ s := by
          rw [l1Norm_def, hc1_eq]
          exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hs_nn i)
        simpa only [hl1] using abs_dotProduct_le_norm_mul_l1Norm d s
      have hε_mul : ε * (‖d‖ * η + 1) ≤ η - 1 :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < ‖d‖ * η + 1)).mp hε_le0
      have h1 : ε * ‖d‖ * η ≤ η - 1 := by nlinarith
      have h2 : ε * ‖d‖ * (c1 ⬝ᵥ s) ≤ c1 ⬝ᵥ s - 1 := by
        have hη_pos : 0 < η := by linarith
        have hprod := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ c1 ⬝ᵥ s)
        nlinarith [mul_le_mul_of_nonneg_left hgeη (by linarith : 0 ≤ (1 : ℝ))]
      nlinarith [mul_le_mul_of_nonneg_left hds hε_pos.le]
    · push Not at hgeη
      set z : Fin n → ℝ := ∑ i, s i • r i
      have hzS : z ∈ S := (mem_continuousFeasibleSet_iff.mp hs).2
      have hsub_g := isSublinear_gauge hmax.convex
        (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0))
      have hgz_le : gauge K z ≤ c1 ⬝ᵥ s := by
        rw [hc1_eq]
        calc gauge K z ≤ ∑ i, s i * gauge K (r i) := sum_smul_sublinear_le hsub_g s hs_nn r
          _ = ∑ i, s i := Finset.sum_congr rfl fun i _ ↦ by rw [hgr i, mul_one]
      have hz2K : z ∈ (2 : ℝ) • K := by
        rw [← setOf_gauge_le_eq_smul hmax.isClosed hmax.convex h0 two_pos]
        change gauge K z ≤ 2; linarith
      have hzK : z ∈ K := by_contra fun hz_notK ↦ by
        have := hη_le z ⟨⟨hz2K, hzS⟩, hz_notK⟩; linarith
      have hstep := hεz_le ⟨z, hzK, hzS⟩ s hs_nn rfl (by linarith)
      exact (mul_le_mul_of_nonneg_right (hε_lez ⟨z, hzK, hzS⟩) (abs_nonneg _)).trans hstep
  have hvalid_pos : IsCutIneq P (c1 + ε • d) := isCutIneq_iff.mpr fun s hs ↦ by
    have hb := hbound s hs
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have := neg_abs_le (d ⬝ᵥ s); nlinarith
  have hvalid_neg : IsCutIneq P (c1 - ε • d) := isCutIneq_iff.mpr fun s hs ↦ by
    have hb := hbound s hs
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have := le_abs_self (d ⬝ᵥ s); nlinarith
  have heq_pm : c1 + ε • d = c1 - ε • d :=
    (isExtremeCutIneq_iff.mp hext).2 _ _ hvalid_pos hvalid_neg fun i ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2εd : (2 * ε) • d = 0 := by
    ext i; have hi := congrFun heq_pm i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  exact hd_ne ((smul_eq_zero.mp h2εd).resolve_left (by positivity))

end BoundedCutFacet

end Optimization.LatticeFree
