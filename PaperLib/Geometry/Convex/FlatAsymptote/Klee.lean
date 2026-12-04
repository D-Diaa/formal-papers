module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Flat Asymptotes, Klee's Intersection Theorem, and Minkowski Order Cancellation

This module develops Klee's theory of flat ($f$-)asymptotes of subsets of Euclidean and real
normed vector spaces, projection and affine-image closedness characterizations, Klee's
intersection theorem for closed convex sets without flat asymptotes, stability under finite
intersections, Cartesian products, and affine preimages, the Rådström /
Iusem–Martínez-Legaz–Todorov Minkowski order cancellation law, and planar benchmark witnesses.

## Main definitions

- `PaperLib.Geometry.Convex.IsFlatAsymptote`: flat asymptotes ($f$-asymptotes) of a subset of a
  real seminormed space, with `PaperLib.Geometry.Convex.isFlatAsymptote_def` and
  `PaperLib.Geometry.Convex.isFlatAsymptote_iff`.
- `PaperLib.Geometry.Convex.HasNoFlatAsymptotes`: subsets without flat asymptotes, with
  `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_def` and
  `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_iff`.
- `PaperLib.Geometry.Convex.planarParaboloidEpigraph`,
  `PaperLib.Geometry.Convex.planarParaboloidEpigraph_def`,
  `PaperLib.Geometry.Convex.mem_planarParaboloidEpigraph_iff`: planar paraboloid epigraph witness
  in $\mathbb{R}^2$.
- `PaperLib.Geometry.Convex.planarHyperbolaBranch`,
  `PaperLib.Geometry.Convex.planarHyperbolaBranch_def`,
  `PaperLib.Geometry.Convex.mem_planarHyperbolaBranch_iff`: planar hyperbola branch witness in
  $\mathbb{R}^2$.

## Main results

- `PaperLib.Geometry.Convex.IsFlatAsymptote.nonempty_affine`,
  `PaperLib.Geometry.Convex.IsFlatAsymptote.nonempty_set`,
  `PaperLib.Geometry.Convex.IsFlatAsymptote.disjoint`,
  `PaperLib.Geometry.Convex.IsFlatAsymptote.inter_eq_empty`,
  `PaperLib.Geometry.Convex.isFlatAsymptote_iff_exists_seq`,
  `PaperLib.Geometry.Convex.isFlatAsymptote_iff_sInf_dist_eq_zero`: basic properties and
  sequential / infimal-distance characterizations of flat asymptotes.
- `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_empty`,
  `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_univ`,
  `PaperLib.Geometry.Convex.HasNoFlatAsymptotes.isClosed`,
  `PaperLib.Geometry.Convex.HasNoFlatAsymptotes.preimage_affineMap`: closedness and affine
  preimage stability.
- `PaperLib.Geometry.Convex.forall_not_isFlatAsymptote_mk'_iff_isClosed_starProjection`,
  `PaperLib.Geometry.Convex.isClosed_starProjection_iff_isClosed_add_submodule`,
  `PaperLib.Geometry.Convex.HasNoFlatAsymptotes.isClosed_image_affineMap`,
  `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_iff_forall_isClosed_affineImage`,
  `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_iff_forall_isClosed_starProjection`: Klee's
  projection, subspace-sum, and affine-image characterizations.
- `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_inter`,
  `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_biInter`,
  `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_prod`,
  `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_pi`: Klee's intersection theorem and finite /
  Cartesian product stability.
- `PaperLib.Geometry.Convex.subset_of_add_subset_add_isCompact`: Minkowski order cancellation law.
- `PaperLib.Geometry.Convex.isClosed_planarParaboloidEpigraph`,
  `PaperLib.Geometry.Convex.convex_planarParaboloidEpigraph`,
  `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_planarParaboloidEpigraph`,
  `PaperLib.Geometry.Convex.isClosed_planarHyperbolaBranch`,
  `PaperLib.Geometry.Convex.convex_planarHyperbolaBranch`,
  `PaperLib.Geometry.Convex.isFlatAsymptote_xAxis_planarHyperbolaBranch`,
  `PaperLib.Geometry.Convex.not_hasNoFlatAsymptotes_planarHyperbolaBranch`: closedness, convexity,
  and flat-asymptote properties of the planar benchmark witnesses.

## References

- Victor Klee, *Some characterizations of convex polyhedra*, Acta Math. 102 (1959), 79–107,
  DOI `10.1007/bf02559569`.
- Victor Klee, *Asymptotes and projections of convex sets*, Math. Scand. 8 (1960), 356–362,
  DOI `10.7146/math.scand.a-10617`.
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
- Branko Grünbaum, *Convex Polytopes*, 2nd ed., Springer, 2003,
  DOI `10.1007/978-1-4613-0019-9`.
-/

public section

open scoped Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex

/-! ### 1. Flat asymptotes and sequential / infimal-distance characterizations -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonempty affine subspace $M \subseteq E$ is a *flat asymptote* (or *$f$-asymptote*) of a
subset $F \subseteq E$ if $F$ and $M$ are disjoint and points of $F$ and $M$ come arbitrarily
close in metric distance. -/
def IsFlatAsymptote (M : AffineSubspace ℝ E) (F : Set E) : Prop :=
  (M : Set E).Nonempty ∧ Disjoint F (M : Set E) ∧ ∀ ε > 0, ∃ x ∈ F, ∃ y ∈ M, dist x y < ε

/-- Definitional unfolding of `PaperLib.Geometry.Convex.IsFlatAsymptote`. -/
theorem isFlatAsymptote_def (M : AffineSubspace ℝ E) (F : Set E) :
    IsFlatAsymptote M F =
      ((M : Set E).Nonempty ∧ Disjoint F (M : Set E) ∧
        ∀ ε > 0, ∃ x ∈ F, ∃ y ∈ M, dist x y < ε) := by rfl

/-- Characterization of `PaperLib.Geometry.Convex.IsFlatAsymptote`. -/
@[grind =]
theorem isFlatAsymptote_iff {M : AffineSubspace ℝ E} {F : Set E} :
    IsFlatAsymptote M F ↔
      (M : Set E).Nonempty ∧ Disjoint F (M : Set E) ∧
        ∀ ε > 0, ∃ x ∈ F, ∃ y ∈ M, dist x y < ε := Iff.rfl

/-- Every flat asymptote of $F$ is nonempty as a subset of $E$. -/
theorem IsFlatAsymptote.nonempty_affine {M : AffineSubspace ℝ E} {F : Set E}
    (h : IsFlatAsymptote M F) : (M : Set E).Nonempty :=
  h.1

/-- Any subset $F \subseteq E$ admitting a flat asymptote is nonempty. -/
theorem IsFlatAsymptote.nonempty_set {M : AffineSubspace ℝ E} {F : Set E}
    (h : IsFlatAsymptote M F) : F.Nonempty := by
  obtain ⟨x, hx, _⟩ := h.2.2 1 one_pos
  exact ⟨x, hx⟩

/-- A flat asymptote $M$ of $F$ is disjoint from $F$. -/
theorem IsFlatAsymptote.disjoint {M : AffineSubspace ℝ E} {F : Set E}
    (h : IsFlatAsymptote M F) : Disjoint F (M : Set E) :=
  h.2.1

/-- The intersection $F \cap M$ is empty whenever $M$ is a flat asymptote of $F$. -/
theorem IsFlatAsymptote.inter_eq_empty {M : AffineSubspace ℝ E} {F : Set E}
    (h : IsFlatAsymptote M F) : F ∩ (M : Set E) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp h.2.1

/-- Sequential characterization of flat asymptotes via sequences $x_k \in F$ and $y_k \in M$
satisfying $\mathrm{dist}(x_k, y_k) \to 0$. -/
theorem isFlatAsymptote_iff_exists_seq {M : AffineSubspace ℝ E} {F : Set E} :
    IsFlatAsymptote M F ↔
      (M : Set E).Nonempty ∧ Disjoint F (M : Set E) ∧
        ∃ (x y : ℕ → E), (∀ k, x k ∈ F) ∧ (∀ k, y k ∈ M) ∧
          Filter.Tendsto (fun k ↦ dist (x k) (y k)) Filter.atTop (nhds 0) := by
  rw [isFlatAsymptote_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨x, y, hx, hy, ht⟩ ↦ ?_⟩
  · have hstep : ∀ k : ℕ, ∃ p : E × E, p.1 ∈ F ∧ p.2 ∈ M ∧ dist p.1 p.2 < 1 / ((k : ℝ) + 1) :=
      fun k ↦ by
        obtain ⟨xk, hxk, yk, hyk, hdist⟩ := h _ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
        exact ⟨(xk, yk), hxk, hyk, hdist⟩
    choose p hpF hpM hpdist using hstep
    refine ⟨fun k ↦ (p k).1, fun k ↦ (p k).2, hpF, hpM, ?_⟩
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hpdist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · intro ε hε
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ht ε hε
    refine ⟨x k, hx k, y k, hy k, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hk k le_rfl

/-- Infimal-distance characterization of flat asymptotes when both $F$ and $M$ are nonempty. -/
theorem isFlatAsymptote_iff_sInf_dist_eq_zero {M : AffineSubspace ℝ E} {F : Set E}
    (hF : F.Nonempty) (hM : (M : Set E).Nonempty) :
    IsFlatAsymptote M F ↔
      F ∩ (M : Set E) = ∅ ∧ sInf {r : ℝ | ∃ x ∈ F, ∃ y ∈ M, r = ‖x - y‖} = 0 := by
  rw [isFlatAsymptote_def, Set.disjoint_iff_inter_eq_empty]
  let S : Set ℝ := {r : ℝ | ∃ x ∈ F, ∃ y ∈ M, r = ‖x - y‖}
  have hSne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hF
    obtain ⟨y₀, hy₀⟩ := hM
    exact ⟨‖x₀ - y₀‖, x₀, hx₀, y₀, hy₀, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro r ⟨x, _, y, _, rfl⟩; exact norm_nonneg _⟩
  have hSnonneg : 0 ≤ sInf S := le_csInf hSne (by rintro r ⟨x, _, y, _, rfl⟩; exact norm_nonneg _)
  constructor
  · rintro ⟨_, hdisj, hε⟩
    refine ⟨hdisj, le_antisymm ?_ hSnonneg⟩
    refine le_of_forall_pos_lt_add fun ε hεpos ↦ ?_
    obtain ⟨x, hx, y, hy, hxy⟩ := hε ε hεpos
    calc sInf S ≤ ‖x - y‖ := csInf_le hSbdd ⟨x, hx, y, hy, rfl⟩
      _ < 0 + ε := by simpa [dist_eq_norm] using hxy
  · rintro ⟨hdisj, hinf⟩
    refine ⟨hM, hdisj, fun ε hεpos ↦ ?_⟩
    obtain ⟨r, ⟨x, hx, y, hy, rfl⟩, hr⟩ := (csInf_lt_iff hSbdd hSne).mp (by linarith : sInf S < ε)
    exact ⟨x, hx, y, hy, by simpa [dist_eq_norm] using hr⟩

end Seminormed

/-! ### 2. Sets without flat asymptotes, closedness, preimages, and projections -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset $F \subseteq E$ *has no flat asymptotes* if no affine subspace $M \subseteq E$ is a
flat asymptote of $F$. -/
def HasNoFlatAsymptotes (F : Set E) : Prop :=
  ∀ M : AffineSubspace ℝ E, ¬ IsFlatAsymptote M F

/-- Definitional unfolding of `PaperLib.Geometry.Convex.HasNoFlatAsymptotes`. -/
theorem hasNoFlatAsymptotes_def (F : Set E) :
    HasNoFlatAsymptotes F = ∀ M : AffineSubspace ℝ E, ¬ IsFlatAsymptote M F := by rfl

/-- Characterization of `PaperLib.Geometry.Convex.HasNoFlatAsymptotes`. -/
@[grind =]
theorem hasNoFlatAsymptotes_iff {F : Set E} :
    HasNoFlatAsymptotes F ↔ ∀ M : AffineSubspace ℝ E, ¬ IsFlatAsymptote M F := Iff.rfl

/-- The empty set has no flat asymptotes. -/
theorem hasNoFlatAsymptotes_empty : HasNoFlatAsymptotes (∅ : Set E) :=
  fun _ hM ↦ hM.nonempty_set.ne_empty rfl

/-- The whole space $E$ has no flat asymptotes. -/
theorem hasNoFlatAsymptotes_univ : HasNoFlatAsymptotes (Set.univ : Set E) := by
  intro M hM
  obtain ⟨y, hy⟩ := hM.nonempty_affine
  exact Set.disjoint_left.mp hM.disjoint (Set.mem_univ y) hy

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every subset $F \subseteq E$ without flat asymptotes in a real normed space is closed. -/
theorem HasNoFlatAsymptotes.isClosed {F : Set E} (hF : HasNoFlatAsymptotes F) :
    IsClosed F := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  by_contra hxF
  refine hF (AffineSubspace.mk' x ⊥) ?_
  rw [isFlatAsymptote_def]
  refine ⟨⟨x, AffineSubspace.self_mem_mk' x ⊥⟩, ?_, fun ε hε ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro z hzF hzM
    rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hzM
    exact hxF (sub_eq_zero.mp (by simpa using hzM) ▸ hzF)
  · obtain ⟨z, hzF, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact ⟨z, hzF, x, AffineSubspace.self_mem_mk' x ⊥, by rwa [dist_comm]⟩

/-- Affine preimages preserve absence of flat asymptotes when the domain is finite-dimensional. -/
theorem HasNoFlatAsymptotes.preimage_affineMap
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (T : E₁ →ᵃ[ℝ] E₂) {F : Set E₂} (hF : HasNoFlatAsymptotes F) :
    HasNoFlatAsymptotes (T ⁻¹' F) := by
  rw [hasNoFlatAsymptotes_def]
  intro M hM
  rw [isFlatAsymptote_iff_exists_seq] at hM
  obtain ⟨⟨m₀, hm₀⟩, hdisj, x, y, hx, hy, hxy⟩ := hM
  refine hF (M.map T) ?_
  rw [isFlatAsymptote_iff_exists_seq]
  refine ⟨⟨T m₀, AffineSubspace.mem_map.mpr ⟨m₀, hm₀, rfl⟩⟩, ?_,
    fun k ↦ T (x k), fun k ↦ T (y k), fun k ↦ hx k,
    fun k ↦ AffineSubspace.mem_map.mpr ⟨y k, hy k, rfl⟩, ?_⟩
  · rw [Set.disjoint_left]
    rintro z hzF ⟨m, hmM, rfl⟩
    exact Set.disjoint_left.mp hdisj hzF hmM
  · let L : E₁ →L[ℝ] E₂ := T.linear.toContinuousLinearMap
    have hdist : ∀ k, dist (T (x k)) (T (y k)) ≤ ‖L‖ * dist (x k) (y k) := fun k ↦ by
      rw [dist_eq_norm, dist_eq_norm, show T (x k) - T (y k) = L (x k - y k) by
        simpa [L] using (T.linear_apply_vsub (x k) (y k)).symm]
      exact L.le_opNorm (x k - y k)
    refine squeeze_zero (fun _ ↦ dist_nonneg) hdist ?_
    simpa [mul_zero] using hxy.const_mul ‖L‖

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- No translate $x + L$ of a submodule $L \subseteq E$ is a flat asymptote of $F$ if and only if
the orthogonal projection $P_{L^\perp}(F)$ onto $L^\perp$ is closed. -/
theorem forall_not_isFlatAsymptote_mk'_iff_isClosed_starProjection
    (F : Set E) (L : Submodule ℝ E) :
    (∀ x : E, ¬ IsFlatAsymptote (AffineSubspace.mk' x L) F) ↔
      IsClosed (Lᗮ.starProjection '' F) := by
  constructor
  · intro hno
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hz_orth : z ∈ Lᗮ := Lᗮ.isClosed_of_finiteDimensional.closure_subset_iff.mpr
      (by rintro _ ⟨x, _, rfl⟩; exact Lᗮ.starProjection_apply_mem x) hz
    have hz_proj : Lᗮ.starProjection z = z := Lᗮ.starProjection_eq_self_iff.mpr hz_orth
    by_contra hz_not
    refine hno z ?_
    rw [isFlatAsymptote_def]
    refine ⟨⟨z, AffineSubspace.self_mem_mk' z L⟩, ?_, fun ε hε ↦ ?_⟩
    · rw [Set.disjoint_left]
      intro x hxF hxM
      rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hxM
      have hsub_orth : Lᗮ.starProjection (x - z) = 0 :=
        Submodule.starProjection_orthogonal_apply_eq_zero hxM
      rw [map_sub, hz_proj, sub_eq_zero] at hsub_orth
      exact hz_not ⟨x, hxF, hsub_orth⟩
    · obtain ⟨_, ⟨x, hxF, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hz ε hε
      refine ⟨x, hxF, z + L.starProjection x, ?_, ?_⟩
      · rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
        exact L.starProjection_apply_mem x
      · have hsplit : x - (z + L.starProjection x) = Lᗮ.starProjection x - z := by
          have hsum := L.starProjection_add_starProjection_orthogonal x
          calc x - (z + L.starProjection x)
              = (L.starProjection x + Lᗮ.starProjection x) - (z + L.starProjection x) := by
                  rw [hsum]
            _ = Lᗮ.starProjection x - z := by abel
        rw [dist_eq_norm, hsplit, ← dist_eq_norm, dist_comm]
        exact hdist
  · intro hclosed x hflat
    rw [isFlatAsymptote_iff_exists_seq] at hflat
    obtain ⟨_, hdisj, u, y, huF, hyM, hdist⟩ := hflat
    have hy_proj : ∀ k, Lᗮ.starProjection (y k) = Lᗮ.starProjection x := fun k ↦ by
      have hyk := hyM k
      rw [AffineSubspace.mem_mk'] at hyk
      have hzero : Lᗮ.starProjection (y k - x) = 0 :=
        Submodule.starProjection_orthogonal_apply_eq_zero hyk
      rwa [map_sub, sub_eq_zero] at hzero
    have hlim : Filter.Tendsto (fun k ↦ Lᗮ.starProjection (u k))
        Filter.atTop (nhds (Lᗮ.starProjection x)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdist ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hle : dist (Lᗮ.starProjection (u k)) (Lᗮ.starProjection x) ≤ dist (u k) (y k) := by
        rw [← hy_proj k, dist_eq_norm, dist_eq_norm, ← map_sub]
        exact Lᗮ.norm_starProjection_apply_le (u k - y k)
      exact hle.trans_lt (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN k hk)
    have hmem_cl : Lᗮ.starProjection x ∈ closure (Lᗮ.starProjection '' F) :=
      mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ⟨u k, huF k, rfl⟩)
    rw [hclosed.closure_eq] at hmem_cl
    obtain ⟨u₀, hu₀F, hu₀_proj⟩ := hmem_cl
    refine Set.disjoint_left.mp hdisj hu₀F ?_
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    have hproj_sub : Lᗮ.starProjection (u₀ - x) = 0 := by rw [map_sub, hu₀_proj, sub_self]
    exact Submodule.orthogonal_orthogonal (K := L) ▸
      Lᗮ.starProjection_apply_eq_zero_iff.mp hproj_sub

/-- Closedness of the orthogonal projection $P_{L^\perp}(F)$ is equivalent to closedness of the
Minkowski sum $F + L$. -/
theorem isClosed_starProjection_iff_isClosed_add_submodule
    (F : Set E) (L : Submodule ℝ E) :
    IsClosed (Lᗮ.starProjection '' F) ↔ IsClosed (F + (L : Set E)) := by
  constructor
  · intro hclosed
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hz_proj : Lᗮ.starProjection z ∈ closure (Lᗮ.starProjection '' F) := by
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hz ε hε
      obtain ⟨u, huF, v, hvL, rfl⟩ := Set.mem_add.mp hw
      refine ⟨Lᗮ.starProjection u, ⟨u, huF, rfl⟩, ?_⟩
      have hzero : Lᗮ.starProjection v = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hvL
      rw [dist_eq_norm, ← map_sub]
      calc ‖Lᗮ.starProjection (z - u)‖
          = ‖Lᗮ.starProjection (z - (u + v))‖ := by
              rw [show z - u = z - (u + v) + v by abel, map_add, hzero, add_zero]
        _ ≤ ‖z - (u + v)‖ := Lᗮ.norm_starProjection_apply_le _
        _ < ε := by simpa [dist_eq_norm] using hdist
    rw [hclosed.closure_eq] at hz_proj
    obtain ⟨u₀, hu₀F, hu₀_proj⟩ := hz_proj
    refine Set.mem_add.mpr ⟨u₀, hu₀F, L.starProjection z - L.starProjection u₀,
      L.sub_mem (L.starProjection_apply_mem z) (L.starProjection_apply_mem u₀), ?_⟩
    calc u₀ + (L.starProjection z - L.starProjection u₀)
        = (L.starProjection u₀ + Lᗮ.starProjection u₀) +
            (L.starProjection z - L.starProjection u₀) := by
              rw [L.starProjection_add_starProjection_orthogonal u₀]
      _ = L.starProjection z + Lᗮ.starProjection z := by rw [hu₀_proj]; abel
      _ = z := L.starProjection_add_starProjection_orthogonal z
  · intro hclosed
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hz_orth : z ∈ Lᗮ := Lᗮ.isClosed_of_finiteDimensional.closure_subset_iff.mpr
      (by rintro _ ⟨x, _, rfl⟩; exact Lᗮ.starProjection_apply_mem x) hz
    have hz_cl : z ∈ closure (F + (L : Set E)) := by
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      obtain ⟨_, ⟨u, huF, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hz ε hε
      refine ⟨u + (-L.starProjection u),
        Set.add_mem_add huF (L.neg_mem (L.starProjection_apply_mem u)), ?_⟩
      have hsplit : u + (-L.starProjection u) = Lᗮ.starProjection u := by
        calc u + (-L.starProjection u)
            = (L.starProjection u + Lᗮ.starProjection u) + (-L.starProjection u) := by
                rw [L.starProjection_add_starProjection_orthogonal u]
          _ = Lᗮ.starProjection u := by abel
      rwa [hsplit]
    rw [hclosed.closure_eq] at hz_cl
    obtain ⟨u₀, hu₀F, v₀, hv₀L, huv⟩ := Set.mem_add.mp hz_cl
    refine ⟨u₀, hu₀F, ?_⟩
    have hzero : Lᗮ.starProjection v₀ = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hv₀L
    calc Lᗮ.starProjection u₀
        = Lᗮ.starProjection (u₀ + v₀) := by rw [map_add, hzero, add_zero]
      _ = Lᗮ.starProjection z := by rw [huv]
      _ = z := Lᗮ.starProjection_eq_self_iff.mpr hz_orth

/-- If $F \subseteq E$ has no flat asymptotes, then every affine image $T(F)$ in a real normed
space $V$ is closed. -/
theorem HasNoFlatAsymptotes.isClosed_image_affineMap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Set E} (hF : HasNoFlatAsymptotes F) (T : E →ᵃ[ℝ] V) :
    IsClosed (T '' F) := by
  have htrans : T '' F = (Homeomorph.vadd (T 0)) '' (T.linear '' F) := by
    ext y
    constructor
    · rintro ⟨x, hxF, rfl⟩
      refine ⟨T.linear x, ⟨x, hxF, rfl⟩, ?_⟩
      have h := T.linear_apply_vsub x 0
      simp only [vsub_eq_sub, sub_zero] at h
      rw [Homeomorph.vadd_apply, vadd_eq_add, h]
      abel
    · rintro ⟨_, ⟨x, hxF, rfl⟩, rfl⟩
      refine ⟨x, hxF, ?_⟩
      have h := T.linear_apply_vsub x 0
      simp only [vsub_eq_sub, sub_zero] at h
      rw [Homeomorph.vadd_apply, vadd_eq_add, h]
      abel
  rw [htrans]
  refine (Homeomorph.vadd (T 0)).isClosedMap _ ?_
  let K : Submodule ℝ E := LinearMap.ker T.linear
  have hKclosed : IsClosed (Kᗮ.starProjection '' F) :=
    (forall_not_isFlatAsymptote_mk'_iff_isClosed_starProjection F K).mp fun x ↦ hF _
  let f₀ : Kᗮ →ₗ[ℝ] LinearMap.range T.linear :=
    (T.linear.domRestrict Kᗮ).codRestrict (LinearMap.range T.linear) fun x ↦ ⟨x, rfl⟩
  let e₀ : Kᗮ ≃ₗ[ℝ] LinearMap.range T.linear :=
    LinearEquiv.ofBijective f₀
      ⟨fun u v huv ↦ Subtype.ext (sub_eq_zero.mp (by
          have hker : (u : E) - v ∈ K := by
            have : T.linear u = T.linear v := congrArg Subtype.val huv
            rw [LinearMap.mem_ker, map_sub, this, sub_self]
          have hmem : (u : E) - v ∈ K ⊓ Kᗮ := ⟨hker, Kᗮ.sub_mem u.2 v.2⟩
          rw [K.orthogonal_disjoint.eq_bot] at hmem
          exact hmem)),
      by
        rintro ⟨y, x, rfl⟩
        refine ⟨⟨Kᗮ.starProjection x, Kᗮ.starProjection_apply_mem x⟩, Subtype.ext ?_⟩
        have hker : T.linear (K.starProjection x) = 0 := K.starProjection_apply_mem x
        calc T.linear (Kᗮ.starProjection x)
            = T.linear (K.starProjection x) + T.linear (Kᗮ.starProjection x) := by
                rw [hker, zero_add]
          _ = T.linear (K.starProjection x + Kᗮ.starProjection x) := (map_add _ _ _).symm
          _ = T.linear x := by rw [K.starProjection_add_starProjection_orthogonal x]⟩
  have hrange_closed : IsClosed (LinearMap.range T.linear : Set V) :=
    (LinearMap.range T.linear).isClosed_of_finiteDimensional
  let eC : Kᗮ ≃L[ℝ] LinearMap.range T.linear := e₀.toContinuousLinearEquiv
  have hfull : IsClosed ((↑) '' (eC '' ((↑) ⁻¹' (Kᗮ.starProjection '' F) : Set Kᗮ)) : Set V) :=
    hrange_closed.isClosedEmbedding_subtypeVal.isClosedMap _
      (eC.toHomeomorph.isClosedMap _ (hKclosed.preimage continuous_subtype_val))
  convert hfull using 1
  ext y
  constructor
  · rintro ⟨x, hxF, rfl⟩
    refine ⟨eC ⟨Kᗮ.starProjection x, Kᗮ.starProjection_apply_mem x⟩,
      ⟨⟨Kᗮ.starProjection x, Kᗮ.starProjection_apply_mem x⟩, ⟨x, hxF, rfl⟩, rfl⟩, ?_⟩
    have hker : x - Kᗮ.starProjection x ∈ K := by
      rw [show x - Kᗮ.starProjection x = K.starProjection x by
        calc x - Kᗮ.starProjection x
            = (K.starProjection x + Kᗮ.starProjection x) - Kᗮ.starProjection x := by
                rw [K.starProjection_add_starProjection_orthogonal x]
          _ = K.starProjection x := by abel]
      exact K.starProjection_apply_mem x
    have hproj_eq : T.linear (Kᗮ.starProjection x) = T.linear x :=
      (sub_eq_zero.mp (by rw [← map_sub]; exact hker)).symm
    change (e₀ ⟨Kᗮ.starProjection x, Kᗮ.starProjection_apply_mem x⟩ : V) = T.linear x
    exact hproj_eq
  · rintro ⟨_, ⟨u, ⟨x, hxF, hxu⟩, rfl⟩, rfl⟩
    have hker : T.linear (K.starProjection x) = 0 := K.starProjection_apply_mem x
    have heq : T.linear (Kᗮ.starProjection x) = T.linear x := by
      calc T.linear (Kᗮ.starProjection x)
          = T.linear (K.starProjection x) + T.linear (Kᗮ.starProjection x) := by rw [hker, zero_add]
        _ = T.linear (K.starProjection x + Kᗮ.starProjection x) := (map_add _ _ _).symm
        _ = T.linear x := by rw [K.starProjection_add_starProjection_orthogonal x]
    refine ⟨x, hxF, ?_⟩
    change T.linear x = (e₀ u : V)
    rw [← heq, hxu]
    rfl

/-- A subset $F \subseteq E$ has no flat asymptotes if and only if every affine image of $F$ in
any Euclidean space $\mathbb{R}^m$ ($m \in \mathbb{N}$) is closed. -/
theorem hasNoFlatAsymptotes_iff_forall_isClosed_affineImage (F : Set E) :
    HasNoFlatAsymptotes F ↔
      ∀ (m : ℕ) (T : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)), IsClosed (T '' F) := by
  refine ⟨fun hF m T ↦ hF.isClosed_image_affineMap T, fun hclosed M hM ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hM.nonempty_affine
  rw [(AffineSubspace.mk'_eq hx₀).symm] at hM
  refine (forall_not_isFlatAsymptote_mk'_iff_isClosed_starProjection F M.direction).mpr ?_ x₀ hM
  let m := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := (stdOrthonormalBasis ℝ E).repr
  let T : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (e.toLinearIsometry.toLinearMap.comp M.directionᗮ.starProjection.toLinearMap).toAffineMap
  have himg : M.directionᗮ.starProjection '' F = e.symm '' (T '' F) := by
    ext z; simp [T, Set.mem_image]
  rw [himg]
  exact e.symm.toHomeomorph.isClosedMap _ (hclosed m T)

/-- A subset $F \subseteq E$ has no flat asymptotes if and only if every orthogonal projection
$P_W(F)$ onto a linear subspace $W \subseteq E$ is closed. -/
theorem hasNoFlatAsymptotes_iff_forall_isClosed_starProjection (F : Set E) :
    HasNoFlatAsymptotes F ↔ ∀ W : Submodule ℝ E, IsClosed (W.starProjection '' F) := by
  refine ⟨fun hF W ↦ hF.isClosed_image_affineMap W.starProjection.toLinearMap.toAffineMap,
    fun hproj M hM ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hM.nonempty_affine
  rw [(AffineSubspace.mk'_eq hx₀).symm] at hM
  exact (forall_not_isFlatAsymptote_mk'_iff_isClosed_starProjection F M.direction).mpr
    (hproj M.directionᗮ) x₀ hM

end InnerProduct

/-! ### 3. Klee's intersection theorem, product stability, and Minkowski order cancellation -/

section SeparationAndProjectionHelpers

private theorem exists_continuousLinear_nonneg_of_notMem
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : 0 < Module.finrank ℝ V) {C : Set V} (hC : Convex ℝ C) (h0 : (0 : V) ∉ C) :
    ∃ φ : StrongDual ℝ V, φ ≠ 0 ∧ ∀ v ∈ C, 0 ≤ φ v := by
  classical
  have hnt : Nontrivial V := Module.finrank_pos_iff.mp hV
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨φ, -, hφv⟩ := exists_dual_vector ℝ v₀ (norm_ne_zero_iff.mpr hv₀)
    refine ⟨φ, fun h ↦ ?_, fun _ hmem ↦ hmem.elim⟩
    have hnorm : ‖v₀‖ = 0 := by simpa [h] using hφv.symm
    exact hv₀ (norm_eq_zero.mp hnorm)
  · by_cases hspan : affineSpan ℝ C = ⊤
    · have hint : (interior C).Nonempty := hC.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
      obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior
        (fun h ↦ h0 (interior_subset h))
      obtain ⟨u₀, hu₀⟩ := hint
      have hφne : φ ≠ 0 := fun hzero ↦
        lt_irrefl (0 : ℝ) (by simpa [hzero] using hφ u₀ hu₀)
      refine ⟨-φ, neg_ne_zero.mpr hφne, fun v hvC ↦ ?_⟩
      have hcl : v ∈ closure (interior C) := by
        rw [hC.closure_interior_eq_closure_of_nonempty_interior ⟨u₀, hu₀⟩]
        exact subset_closure hvC
      have hle : ∀ x ∈ closure (interior C), 0 ≤ (-φ) x :=
        closure_minimal (fun x hx ↦ by
          have hlt : φ x < 0 := by simpa using hφ x hx
          simp only [Set.mem_preimage, Set.mem_Ici, neg_apply, neg_nonneg]
          exact hlt.le) (isClosed_Ici.preimage (-φ).continuous)
      exact hle v hcl
    · let S : AffineSubspace ℝ V := affineSpan ℝ C
      have hSne : (S : Set V).Nonempty := hCne.mono (subset_affineSpan ℝ C)
      have hSclosed : IsClosed (S : Set V) := S.isClosed_of_finiteDimensional
      by_cases h0S : (0 : V) ∈ S
      · have hdir_lt : S.direction < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          apply hspan
          rw [eq_top_iff]
          intro x _
          have hx := (AffineSubspace.vadd_mem_iff_mem_direction x h0S).mpr
            (by rw [htop]; trivial)
          simpa [vadd_eq_add] using hx
        obtain ⟨x₀, hx₀⟩ : ∃ x : V, x ∉ S.direction := by
          by_contra h; push Not at h; exact hdir_lt.ne (top_unique fun x _ ↦ h x)
        have h0x₀ : x₀ ∉ S := fun hxS ↦
          hx₀ (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxS h0S)
        obtain ⟨φ, c, hφS, hφc⟩ := geometric_hahn_banach_closed_point S.convex hSclosed h0x₀
        have hcpos : 0 < c := by simpa using hφS 0 h0S
        have hφ_dir : ∀ w ∈ S.direction, φ w = 0 := by
          intro w hw
          by_contra hne
          rcases lt_or_gt_of_ne hne with _hlt | _hgt
          · let t : ℝ := c / (-φ w)
            have htw : t • (-w) ∈ S := by
              have := (AffineSubspace.vadd_mem_iff_mem_direction (t • (-w)) h0S).mpr
                (S.direction.smul_mem t (S.direction.neg_mem hw))
              simpa [vadd_eq_add] using this
            have hltc := hφS (t • (-w)) htw
            have hval : φ (t • (-w)) = c := by
              simp only [t, map_smul, map_neg, smul_eq_mul]
              field_simp [hne]
            linarith
          · let t : ℝ := c / φ w
            have htw : t • w ∈ S := by
              have := (AffineSubspace.vadd_mem_iff_mem_direction (t • w) h0S).mpr
                (S.direction.smul_mem t hw)
              simpa [vadd_eq_add] using this
            have hltc := hφS (t • w) htw
            have hval : φ (t • w) = c := by
              simp only [t, map_smul, smul_eq_mul]
              exact div_mul_cancel₀ c hne
            linarith
        have hφne : φ ≠ 0 := fun hzero ↦ by
          have : (0 : ℝ) > c := by simpa [hzero] using hφc
          linarith
        refine ⟨φ, hφne, fun v hvC ↦ ?_⟩
        rw [hφ_dir v (by simpa [vsub_eq_sub] using
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hvC) h0S)]
      · obtain ⟨φ, c, hφ0, hφS⟩ := geometric_hahn_banach_point_closed S.convex hSclosed h0S
        have hcpos : 0 < c := by simpa using hφ0
        have hφne : φ ≠ 0 := fun hzero ↦ by
          obtain ⟨p₀, hp₀⟩ := hSne
          have : c < 0 := by simpa [hzero] using hφS p₀ hp₀
          linarith
        refine ⟨φ, hφne, fun v hvC ↦ ?_⟩
        have hlt : c < φ v := hφS v (subset_affineSpan ℝ C hvC)
        linarith

private theorem not_frequently_ge_of_projection_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} {M : AffineSubspace ℝ E} {P : E →L[ℝ] E} {q₀ v : E} {ℓ : E → ℝ}
    (hv : v ≠ 0) (hP_norm : ∀ u : E, ‖P u‖ ≤ ‖u‖)
    (hPF_closed : IsClosed (P '' F)) (hPF_conv : Convex ℝ (P '' F))
    (hP_M : ∀ {w : E}, w ∈ M → P w = P q₀ + ℓ w • v)
    (hP_mem_M : ∀ {z : E} {t : ℝ}, P z = P q₀ + t • v → z ∈ M)
    (hF_bound : ∀ u ∈ F, u ∈ M → ℓ u ≤ 0)
    {a₀ : E} (ha₀F : a₀ ∈ F) (ha₀M : a₀ ∈ M)
    {x y : ℕ → E} (hxF : ∀ m, x m ∈ F) (hyM : ∀ m, y m ∈ M)
    (hdist : Filter.Tendsto (fun m ↦ dist (x m) (y m)) Filter.atTop (nhds 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ (∀ N : ℕ, ∃ m ≥ N, δ ≤ ℓ (y m)) := by
  intro hfreq
  choose φ hφge hφδ using hfreq
  let mseq : ℕ → ℕ := Nat.rec (φ 0) (fun _ prev ↦ φ (prev + 1))
  have hm_ge : ∀ j, j ≤ mseq j := by
    intro j
    induction j with
    | zero => exact hφge 0
    | succ j ihj =>
      have h1 : mseq j + 1 ≤ φ (mseq j + 1) := hφge (mseq j + 1)
      change mseq j + 1 ≤ mseq (j + 1) at h1
      omega
  have hm_δ : ∀ j, δ ≤ ℓ (y (mseq j)) := fun j ↦ by
    cases j with
    | zero => exact hφδ 0
    | succ j => exact hφδ (mseq j + 1)
  let s₀ : ℝ := ℓ a₀
  have hs₀ : s₀ ≤ 0 := hF_bound a₀ ha₀F ha₀M
  have hPa₀ : P a₀ = P q₀ + s₀ • v := hP_M ha₀M
  let θ : ℕ → ℝ := fun j ↦ (δ - s₀) / (ℓ (y (mseq j)) - s₀)
  have hden_pos : ∀ j, 0 < ℓ (y (mseq j)) - s₀ := fun j ↦ by have := hm_δ j; linarith
  have hθ_pos : ∀ j, 0 < θ j := fun j ↦ div_pos (by linarith) (hden_pos j)
  have hθ_le : ∀ j, θ j ≤ 1 := fun j ↦ (div_le_one (hden_pos j)).mpr (by linarith [hm_δ j])
  let z : ℕ → E := fun j ↦ (1 - θ j) • P a₀ + θ j • P (x (mseq j))
  have hz_mem : ∀ j, z j ∈ P '' F := fun j ↦
    hPF_conv ⟨a₀, ha₀F, rfl⟩ ⟨x (mseq j), hxF (mseq j), rfl⟩
      (sub_nonneg.mpr (hθ_le j)) (hθ_pos j).le (by ring)
  have htarget : ∀ j, (1 - θ j) • P a₀ + θ j • P (y (mseq j)) = P q₀ + δ • v := fun j ↦ by
    rw [hPa₀, hP_M (hyM (mseq j))]
    have hden_ne : ℓ (y (mseq j)) - s₀ ≠ 0 := (hden_pos j).ne'
    have hcoeff : (1 - θ j) * s₀ + θ j * ℓ (y (mseq j)) = δ := by
      simp only [θ]; field_simp [hden_ne]; ring
    calc (1 - θ j) • (P q₀ + s₀ • v) + θ j • (P q₀ + ℓ (y (mseq j)) • v)
        = ((1 - θ j) + θ j) • P q₀ + ((1 - θ j) * s₀ + θ j * ℓ (y (mseq j))) • v := by module
      _ = P q₀ + δ • v := by rw [sub_add_cancel, one_smul, hcoeff]
  have hz_lim : Filter.Tendsto z Filter.atTop (nhds (P q₀ + δ • v)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdist ε hε
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [← htarget j, dist_eq_norm]
    have hdiff : z j - ((1 - θ j) • P a₀ + θ j • P (y (mseq j))) =
        θ j • P (x (mseq j) - y (mseq j)) := by
      simp only [z, map_sub]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (hθ_pos j).le]
    have hle1 : θ j * ‖P (x (mseq j) - y (mseq j))‖ ≤ 1 * ‖x (mseq j) - y (mseq j)‖ :=
      mul_le_mul (hθ_le j) (hP_norm _) (norm_nonneg _) zero_le_one
    have hlt : ‖x (mseq j) - y (mseq j)‖ < ε := by
      simpa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using
        hN (mseq j) (hj.trans (hm_ge j))
    linarith
  obtain ⟨u, huF, hu_eq⟩ := hPF_closed.mem_of_tendsto hz_lim (Filter.Eventually.of_forall hz_mem)
  have huM : u ∈ M := hP_mem_M hu_eq
  have hv_eq : (ℓ u - δ) • v = 0 := by
    have := (hP_M huM).symm.trans hu_eq
    rw [add_right_inj] at this
    rw [sub_smul, this, sub_self]
  rcases smul_eq_zero.mp hv_eq with hcoef | hv0
  · linarith [sub_eq_zero.mp hcoef, hF_bound u huF huM]
  · exact hv hv0

private theorem zero_dim_not_isFlatAsymptote_of_isClosed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Set E} (hFc : IsClosed F)
    {M : AffineSubspace ℝ E} (hM0 : Module.finrank ℝ M.direction = 0) :
    ¬ IsFlatAsymptote M F := by
  intro hflat
  obtain ⟨p, hp⟩ := hflat.nonempty_affine
  have hdir0 : M.direction = ⊥ := Submodule.finrank_eq_zero.mp hM0
  have hM_eq : (M : Set E) = {p} := by
    ext z
    rw [SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro hzM
      rw [(AffineSubspace.mk'_eq hp).symm, AffineSubspace.mem_mk', hdir0,
        Submodule.mem_bot, vsub_eq_zero_iff_eq] at hzM
      exact hzM
    · rintro rfl; exact hp
  rw [isFlatAsymptote_iff_exists_seq] at hflat
  obtain ⟨_, hdisj, x, y, hxF, hy, hdist⟩ := hflat
  have hy_eq : ∀ m, y m = p := fun m ↦ by
    have hm : y m ∈ (M : Set E) := hy m
    rwa [hM_eq, Set.mem_singleton_iff] at hm
  have hlim : Filter.Tendsto x Filter.atTop (nhds p) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdist ε hε
    exact ⟨N, fun m hm ↦ by
      rw [← hy_eq m]
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN m hm⟩
  exact Set.disjoint_left.mp hdisj
    (hFc.mem_of_tendsto hlim (Filter.Eventually.of_forall hxF)) hp

private theorem klee_intersection_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F₁ F₂ : Set E} (h₁ : Convex ℝ F₁) (h₁a : HasNoFlatAsymptotes F₁)
    (h₂ : Convex ℝ F₂) (h₂a : HasNoFlatAsymptotes F₂)
    {k : ℕ} (hkpos : 0 < k) {M : AffineSubspace ℝ E}
    (hk : Module.finrank ℝ M.direction = k) (hflat : IsFlatAsymptote M (F₁ ∩ F₂)) :
    ∃ H : AffineSubspace ℝ E,
      Module.finrank ℝ H.direction = k - 1 ∧ IsFlatAsymptote H (F₁ ∩ F₂) := by
  classical
  rw [isFlatAsymptote_iff_exists_seq] at hflat
  obtain ⟨⟨p₀, hp₀⟩, hdisj, x, y, hx, hy, hdist⟩ := hflat
  have hA₁ : (F₁ ∩ (M : Set E)).Nonempty := by
    by_contra h
    apply h₁a M
    rw [isFlatAsymptote_iff_exists_seq]
    exact ⟨⟨p₀, hp₀⟩, Set.disjoint_left.mpr fun z hzF₁ hzM ↦ h ⟨z, hzF₁, hzM⟩,
      x, y, fun m ↦ (hx m).1, hy, hdist⟩
  have hA₂ : (F₂ ∩ (M : Set E)).Nonempty := by
    by_contra h
    apply h₂a M
    rw [isFlatAsymptote_iff_exists_seq]
    exact ⟨⟨p₀, hp₀⟩, Set.disjoint_left.mpr fun z hzF₂ hzM ↦ h ⟨z, hzF₂, hzM⟩,
      x, y, fun m ↦ (hx m).2, hy, hdist⟩
  let A₁ : Set E := F₁ ∩ (M : Set E)
  let A₂ : Set E := F₂ ∩ (M : Set E)
  have hA₁₂disj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
    Set.disjoint_left.mp hdisj ⟨hz₁.1, hz₂.1⟩ hz₁.2
  let C : Set M.direction := {w : M.direction | ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, (w : E) = a₂ - a₁}
  have hCconv : Convex ℝ C := by
    rintro w₁ ⟨a₁, ha₁, a₂, ha₂, hw₁⟩ w₂ ⟨b₁, hb₁, b₂, hb₂, hw₂⟩ c d hc hd hcd
    refine ⟨c • a₁ + d • b₁, (h₁.inter M.convex) ha₁ hb₁ hc hd hcd,
      c • a₂ + d • b₂, (h₂.inter M.convex) ha₂ hb₂ hc hd hcd, ?_⟩
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, hw₁, hw₂]; module
  have hC0 : (0 : M.direction) ∉ C := by
    rintro ⟨a₁, ha₁, a₂, ha₂, h0⟩
    have heq : a₁ = a₂ := (sub_eq_zero.mp (by simpa using h0 : (0 : E) = a₂ - a₁).symm).symm
    exact Set.disjoint_left.mp hA₁₂disj ha₁ (heq ▸ ha₂)
  obtain ⟨ψ, hψne, hψnonneg⟩ := exists_continuousLinear_nonneg_of_notMem (hk ▸ hkpos) hCconv hC0
  let v₀_raw : M.direction := (InnerProductSpace.toDual ℝ M.direction).symm ψ
  have hv₀_raw_ne : v₀_raw ≠ 0 := fun hzero ↦ hψne (by
    have : ψ = InnerProductSpace.toDual ℝ M.direction v₀_raw :=
      ((InnerProductSpace.toDual ℝ M.direction).apply_symm_apply ψ).symm
    rw [this, hzero, map_zero])
  let v₀d : M.direction := ‖v₀_raw‖⁻¹ • v₀_raw
  have hv₀d_norm : ‖v₀d‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv₀_raw_ne
  have hv₀d_ne : (v₀d : E) ≠ 0 := fun h0 ↦ by
    have : v₀d = 0 := Subtype.ext h0
    exact one_ne_zero (by simpa [this] using hv₀d_norm.symm : (1 : ℝ) = 0)
  let ψ₁ : StrongDual ℝ M.direction := InnerProductSpace.toDual ℝ M.direction v₀d
  have hψ₁_nonneg : ∀ w ∈ C, 0 ≤ ψ₁ w := fun w hw ↦ by
    have hinner : ⟪v₀_raw, w⟫ = ψ w := InnerProductSpace.toDual_symm_apply
    have happly : ψ₁ w = ‖v₀_raw‖⁻¹ * ψ w := by
      simp only [ψ₁, v₀d, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, hinner]
    rw [happly]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hψnonneg w hw)
  have hψ₁_v₀ : ψ₁ v₀d = 1 := by
    simp only [ψ₁, InnerProductSpace.toDual_apply_apply]
    rw [real_inner_self_eq_norm_sq, hv₀d_norm, one_pow]
  have hψ₁_ne : ψ₁ ≠ 0 := fun h ↦ one_ne_zero (by simpa [h] using hψ₁_v₀.symm : (1 : ℝ) = 0)
  have hψ₁_sep : ∀ (a₁ : E) (ha₁ : a₁ ∈ A₁) (a₂ : E) (ha₂ : a₂ ∈ A₂),
      ψ₁ ⟨a₁ - p₀, by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction ha₁.2 hp₀⟩ ≤
        ψ₁ ⟨a₂ - p₀, by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction ha₂.2 hp₀⟩ :=
    fun a₁ ha₁ a₂ ha₂ ↦ by
      have h1 : a₁ - p₀ ∈ M.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction ha₁.2 hp₀
      have h2 : a₂ - p₀ ∈ M.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction ha₂.2 hp₀
      have hnn := hψ₁_nonneg ⟨a₂ - a₁, by simpa [vsub_eq_sub] using M.direction.sub_mem h2 h1⟩
        ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      have hdiff : ψ₁ ⟨a₂ - a₁, by simpa [vsub_eq_sub] using M.direction.sub_mem h2 h1⟩ =
          ψ₁ ⟨a₂ - p₀, h2⟩ - ψ₁ ⟨a₁ - p₀, h1⟩ := by
        rw [← map_sub]; congr 1; ext; simp [sub_sub_sub_cancel_right]
      linarith
  let S₁ : Set ℝ := {t : ℝ | ∃ (a₁ : E) (ha₁ : a₁ ∈ A₁),
    t = ψ₁ ⟨a₁ - p₀, by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction ha₁.2 hp₀⟩}
  obtain ⟨a₁₀, ha₁₀⟩ := hA₁
  obtain ⟨a₂₀, ha₂₀⟩ := hA₂
  let σ : ℝ := sSup S₁
  have hS₁ne : S₁.Nonempty := ⟨_, a₁₀, ha₁₀, rfl⟩
  have hS₁bdd : BddAbove S₁ := ⟨_, by rintro _ ⟨a₁, ha₁, rfl⟩; exact hψ₁_sep a₁ ha₁ a₂₀ ha₂₀⟩
  let ℓ : E → ℝ := fun w ↦ if hw : w ∈ M then
    ψ₁ ⟨w - p₀, by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hw hp₀⟩ - σ else 0
  have hℓ_mem : ∀ {w : E} (hw : w ∈ M),
      ℓ w = ψ₁ ⟨w - p₀, by simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction hw hp₀⟩ - σ := fun {w} hw ↦ by
    dsimp only [ℓ]; split_ifs; rfl
  have hℓ_A₁ : ∀ a₁ ∈ A₁, ℓ a₁ ≤ 0 := fun a₁ ha₁ ↦ by
    rw [hℓ_mem ha₁.2, sub_nonpos]; exact le_csSup hS₁bdd ⟨a₁, ha₁, rfl⟩
  have hℓ_A₂ : ∀ a₂ ∈ A₂, 0 ≤ ℓ a₂ := fun a₂ ha₂ ↦ by
    rw [hℓ_mem ha₂.2, sub_nonneg]
    exact csSup_le hS₁ne (by rintro _ ⟨a₁, ha₁, rfl⟩; exact hψ₁_sep a₁ ha₁ a₂ ha₂)
  let q₀ : E := p₀ + σ • (v₀d : E)
  have hq₀M : q₀ ∈ M := by
    rw [show q₀ = σ • (v₀d : E) +ᵥ p₀ by rw [vadd_eq_add, add_comm]]
    exact (AffineSubspace.vadd_mem_iff_mem_direction _ hp₀).mpr (M.direction.smul_mem σ v₀d.2)
  let VH : Submodule ℝ E := Submodule.map M.direction.subtype (LinearMap.ker ψ₁.toLinearMap)
  have hVH_le : VH ≤ M.direction := by rintro _ ⟨w, _, rfl⟩; exact w.2
  have hVH_finrank : Module.finrank ℝ VH = k - 1 := by
    rw [Submodule.finrank_map_subtype_eq]
    have hker_add := Module.Dual.finrank_ker_add_one_of_ne_zero (by
      intro h0; apply hψ₁_ne; ext w; exact congrArg (· w) h0 :
        (ψ₁ : Module.Dual ℝ M.direction) ≠ 0)
    omega
  have hv₀_orth : (v₀d : E) ∈ VHᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨w, hwker, rfl⟩
    have hinner : @inner ℝ M.direction _ v₀d w = ψ₁ w := rfl
    have hzero : ψ₁ w = 0 := hwker
    rw [← hzero, ← hinner]; rfl
  have hℓ_split : ∀ {w : E}, w ∈ M → w - q₀ - ℓ w • (v₀d : E) ∈ VH := fun {w} hw ↦ by
    let wd : M.direction :=
      ⟨w - q₀, by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hw hq₀M⟩
    have hwd_sub : wd - ℓ w • v₀d ∈ LinearMap.ker ψ₁.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul,
        hψ₁_v₀, smul_eq_mul, mul_one]
      have hψ₁_wd : ψ₁ wd = ℓ w := by
        rw [hℓ_mem hw]
        have hwd_eq : wd = ⟨w - p₀, by simpa [vsub_eq_sub] using
            AffineSubspace.vsub_mem_direction hw hp₀⟩ - σ • v₀d := by
          apply Subtype.ext; change w - (p₀ + σ • (v₀d : E)) = (w - p₀) - σ • (v₀d : E); abel
        rw [hwd_eq, map_sub, map_smul, hψ₁_v₀, smul_eq_mul, mul_one]
      rw [hψ₁_wd, sub_self]
    exact ⟨wd - ℓ w • v₀d, hwd_sub, by simp [wd]⟩
  let P := VHᗮ.starProjection
  have hP_M : ∀ {w : E}, w ∈ M → P w = P q₀ + ℓ w • (v₀d : E) := fun {w} hw ↦ by
    have hzero : P (w - q₀ - ℓ w • (v₀d : E)) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero (hℓ_split hw)
    have hPv : P (v₀d : E) = (v₀d : E) := VHᗮ.starProjection_eq_self_iff.mpr hv₀_orth
    rw [map_sub, map_sub, map_smul, hPv, sub_eq_zero, sub_eq_iff_eq_add] at hzero
    rw [hzero, add_comm]
  have hP_mem_M : ∀ {z : E} {t : ℝ}, P z = P q₀ + t • (v₀d : E) → z ∈ M := fun {z t} hPz ↦ by
    have hdiff : z - (q₀ + t • (v₀d : E)) ∈ VH := by
      have hz_sub : P (z - (q₀ + t • (v₀d : E))) = 0 := by
        have hPv : P (v₀d : E) = (v₀d : E) := VHᗮ.starProjection_eq_self_iff.mpr hv₀_orth
        rw [map_sub, map_add, map_smul, hPv, hPz, sub_self]
      exact Submodule.orthogonal_orthogonal (K := VH) ▸
        VHᗮ.starProjection_apply_eq_zero_iff.mp hz_sub
    have hqt : q₀ + t • (v₀d : E) ∈ M := by
      rw [show q₀ + t • (v₀d : E) = t • (v₀d : E) +ᵥ q₀ by rw [vadd_eq_add, add_comm]]
      exact (AffineSubspace.vadd_mem_iff_mem_direction _ hq₀M).mpr (M.direction.smul_mem t v₀d.2)
    rw [show z = (z - (q₀ + t • (v₀d : E))) +ᵥ (q₀ + t • (v₀d : E)) by rw [vadd_eq_add]; abel]
    exact (AffineSubspace.vadd_mem_iff_mem_direction _ hqt).mpr (hVH_le hdiff)
  have hno_pos : ∀ δ > 0, ¬ (∀ N : ℕ, ∃ m ≥ N, δ ≤ ℓ (y m)) := fun δ hδ ↦
    not_frequently_ge_of_projection_bound hv₀d_ne VHᗮ.norm_starProjection_apply_le
      (h₁a.isClosed_image_affineMap P.toLinearMap.toAffineMap) (h₁.linear_image P.toLinearMap)
      hP_M hP_mem_M (fun u huF huM ↦ hℓ_A₁ u ⟨huF, huM⟩) ha₁₀.1 ha₁₀.2
      (fun m ↦ (hx m).1) hy hdist hδ
  have hno_neg : ∀ δ > 0, ¬ (∀ N : ℕ, ∃ m ≥ N, ℓ (y m) ≤ -δ) := fun δ hδ hfreq ↦
    not_frequently_ge_of_projection_bound (neg_ne_zero.mpr hv₀d_ne)
      VHᗮ.norm_starProjection_apply_le (h₂a.isClosed_image_affineMap P.toLinearMap.toAffineMap)
      (h₂.linear_image P.toLinearMap)
      (fun {w} hw ↦ by rw [hP_M hw, smul_neg, neg_smul, neg_neg])
      (fun {z t} hPz ↦ hP_mem_M (t := -t) (by rwa [neg_smul, ← smul_neg]))
      (fun u huF huM ↦ by simp only [neg_nonpos]; exact hℓ_A₂ u ⟨huF, huM⟩)
      ha₂₀.1 ha₂₀.2 (fun m ↦ (hx m).2) hy hdist hδ
      (fun N ↦ by obtain ⟨m, hm, hle⟩ := hfreq N; exact ⟨m, hm, by linarith⟩)
  have hℓ_lim : Filter.Tendsto (fun m ↦ ℓ (y m)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 : ∃ N₁, ∀ m ≥ N₁, ℓ (y m) < ε := by
      by_contra h; push Not at h; exact hno_pos ε hε h
    have h2 : ∃ N₂, ∀ m ≥ N₂, -ε < ℓ (y m) := by
      by_contra h; push Not at h; exact hno_neg ε hε h
    obtain ⟨N₁, hN₁⟩ := h1; obtain ⟨N₂, hN₂⟩ := h2
    refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨hN₂ m ((le_max_right N₁ N₂).trans hm), hN₁ m ((le_max_left N₁ N₂).trans hm)⟩
  let H : AffineSubspace ℝ E := AffineSubspace.mk' q₀ VH
  let hseq : ℕ → E := fun m ↦ y m - ℓ (y m) • (v₀d : E)
  refine ⟨H, by rw [AffineSubspace.direction_mk']; exact hVH_finrank, ?_⟩
  rw [isFlatAsymptote_iff_exists_seq]
  refine ⟨⟨q₀, AffineSubspace.self_mem_mk' q₀ VH⟩, ?_, x, hseq, hx, fun m ↦ ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z hz hzh
    rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hzh
    have hzM : z ∈ M := by
      rw [show z = (z -ᵥ q₀) +ᵥ q₀ by rw [vsub_vadd]]
      exact (AffineSubspace.vadd_mem_iff_mem_direction _ hq₀M).mpr (hVH_le hzh)
    exact Set.disjoint_left.mp hdisj hz hzM
  · rw [AffineSubspace.mem_mk', vsub_eq_sub]
    have := hℓ_split (hy m)
    rwa [show y m - q₀ - ℓ (y m) • (v₀d : E) = y m - ℓ (y m) • (v₀d : E) - q₀ by abel] at this
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdist (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hℓ_lim (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
    have h1 : dist (x m) (y m) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₁ m ((le_max_left N₁ N₂).trans hm)
    have h2 : |ℓ (y m)| < ε / 2 := by
      simpa [Real.dist_eq] using hN₂ m ((le_max_right N₁ N₂).trans hm)
    have hnorm_v : ‖(v₀d : E)‖ = 1 := hv₀d_norm
    have hdist_y : dist (y m) (hseq m) = |ℓ (y m)| := by
      rw [dist_eq_norm, show y m - hseq m = ℓ (y m) • (v₀d : E) by simp [hseq],
        norm_smul, Real.norm_eq_abs, hnorm_v, mul_one]
    have htri : dist (x m) (hseq m) ≤ dist (x m) (y m) + dist (y m) (hseq m) :=
      dist_triangle (x m) (y m) (hseq m)
    have hlt : dist (x m) (hseq m) < ε := by linarith
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hlt

end SeparationAndProjectionHelpers

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Klee's Intersection Theorem (Klee 1960, Theorem 4)**: the intersection of two closed
convex sets without flat asymptotes has no flat asymptotes. -/
theorem hasNoFlatAsymptotes_inter {F₁ F₂ : Set E}
    (h₁c : IsClosed F₁) (h₁ : Convex ℝ F₁) (h₁a : HasNoFlatAsymptotes F₁)
    (h₂c : IsClosed F₂) (h₂ : Convex ℝ F₂) (h₂a : HasNoFlatAsymptotes F₂) :
    HasNoFlatAsymptotes (F₁ ∩ F₂) := by
  classical
  have hstrong : ∀ k : ℕ, ∀ M : AffineSubspace ℝ E,
      Module.finrank ℝ M.direction = k → ¬ IsFlatAsymptote M (F₁ ∩ F₂) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro M hk hflat
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact zero_dim_not_isFlatAsymptote_of_isClosed (h₁c.inter h₂c) hk hflat
      · obtain ⟨H, hHfin, hHflat⟩ :=
          klee_intersection_step h₁ h₁a h₂ h₂a hkpos hk hflat
        exact ih (k - 1) (Nat.sub_lt hkpos one_pos) H hHfin hHflat
  intro M hM
  exact hstrong (Module.finrank ℝ M.direction) M rfl hM

/-- A finite intersection of closed convex sets without flat asymptotes has no flat asymptotes. -/
theorem hasNoFlatAsymptotes_biInter {ι : Type*} (s : Finset ι) (F : ι → Set E)
    (hc : ∀ i ∈ s, IsClosed (F i)) (hconv : ∀ i ∈ s, Convex ℝ (F i))
    (ha : ∀ i ∈ s, HasNoFlatAsymptotes (F i)) :
    HasNoFlatAsymptotes (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasNoFlatAsymptotes_univ
  | @insert i s _hi ih =>
    simpa [Finset.set_biInter_insert] using hasNoFlatAsymptotes_inter
      (hc i (Finset.mem_insert_self i s)) (hconv i (Finset.mem_insert_self i s))
      (ha i (Finset.mem_insert_self i s))
      (isClosed_biInter fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
      (convex_iInter₂ fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj))
      (ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)))

/-- The Cartesian product of two closed convex sets without flat asymptotes has no flat asymptotes
in the $\ell^2$-product inner product space `WithLp 2 (E₁ × E₂)`. -/
theorem hasNoFlatAsymptotes_prod
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {F₁ : Set E₁} {F₂ : Set E₂}
    (h₁c : IsClosed F₁) (h₁ : Convex ℝ F₁) (h₁a : HasNoFlatAsymptotes F₁)
    (h₂c : IsClosed F₂) (h₂ : Convex ℝ F₂) (h₂a : HasNoFlatAsymptotes F₂) :
    HasNoFlatAsymptotes (WithLp.ofLp ⁻¹' (F₁ ×ˢ F₂) : Set (WithLp 2 (E₁ × E₂))) := by
  let π₁ : WithLp 2 (E₁ × E₂) →ᵃ[ℝ] E₁ := (WithLp.fstₗ 2 ℝ E₁ E₂).toAffineMap
  let π₂ : WithLp 2 (E₁ × E₂) →ᵃ[ℝ] E₂ := (WithLp.sndₗ 2 ℝ E₁ E₂).toAffineMap
  have hEq : (WithLp.ofLp ⁻¹' (F₁ ×ˢ F₂) : Set (WithLp 2 (E₁ × E₂))) = π₁ ⁻¹' F₁ ∩ π₂ ⁻¹' F₂ :=
    rfl
  rw [hEq]
  exact hasNoFlatAsymptotes_inter
    (h₁c.preimage (WithLp.fstL 2 ℝ E₁ E₂).continuous) (h₁.affine_preimage π₁)
    (h₁a.preimage_affineMap π₁)
    (h₂c.preimage (WithLp.sndL 2 ℝ E₁ E₂).continuous) (h₂.affine_preimage π₂)
    (h₂a.preimage_affineMap π₂)

/-- A finite Cartesian product of closed convex sets without flat asymptotes has no flat
asymptotes in the $\ell^2$-product space `PiLp 2 V`. -/
theorem hasNoFlatAsymptotes_pi {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] {F : ∀ i, Set (V i)}
    (hc : ∀ i, IsClosed (F i)) (hconv : ∀ i, Convex ℝ (F i))
    (ha : ∀ i, HasNoFlatAsymptotes (F i)) :
    HasNoFlatAsymptotes (WithLp.ofLp ⁻¹' (Set.univ.pi F) : Set (PiLp 2 V)) := by
  let π : ∀ i, PiLp 2 V →ᵃ[ℝ] V i := fun i ↦ (PiLp.projₗ 2 V i).toAffineMap
  have hEq : (WithLp.ofLp ⁻¹' (Set.univ.pi F) : Set (PiLp 2 V)) =
      ⋂ i ∈ Finset.univ, π i ⁻¹' F i := by ext x; simp [π]
  rw [hEq]
  exact hasNoFlatAsymptotes_biInter Finset.univ (fun i ↦ π i ⁻¹' F i)
    (fun i _ ↦ (hc i).preimage (PiLp.proj 2 V i).continuous)
    (fun i _ ↦ (hconv i).affine_preimage (π i))
    (fun i _ ↦ (ha i).preimage_affineMap (π i))

end InnerProduct

section OrderCancellation

private theorem zero_mem_of_compact_subset_add_aux :
    ∀ (n : ℕ) (E : Type _) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ (B K : Set E), Convex ℝ B → K.Nonempty → IsCompact K → K ⊆ B + K → (0 : E) ∈ B := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ hfin B K _ hKne _ hsub
    have : Subsingleton E := Module.finrank_zero_iff.mp hfin
    obtain ⟨x, hx⟩ := hKne
    obtain ⟨b, hbB, _⟩ := Set.mem_add.mp (hsub hx)
    exact Subsingleton.elim b 0 ▸ hbB
  | succ n ih =>
    intro E _ _ _ hfin B K hB hKne hK hsub
    by_contra h0B
    obtain ⟨φ, hφne, hφnonneg⟩ :=
      exists_continuousLinear_nonneg_of_notMem (by omega) hB h0B
    obtain ⟨x₀, hx₀K, hxmin⟩ := hK.exists_isMinOn hKne φ.continuous.continuousOn
    let K₀ : Set E := {x ∈ K | φ x = φ x₀}
    have hK₀_comp : IsCompact K₀ := by
      have : K₀ = K ∩ φ ⁻¹' {φ x₀} := by ext x; rfl
      rw [this]
      exact hK.inter_right (isClosed_singleton.preimage φ.continuous)
    let W : Submodule ℝ E := LinearMap.ker φ.toLinearMap
    have hWfin : Module.finrank ℝ W = n := by
      have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (by
        intro h0; apply hφne; ext v; exact congrArg (· v) h0 :
          (φ : Module.Dual ℝ E) ≠ 0)
      change Module.finrank ℝ W + 1 = Module.finrank ℝ E at hker
      omega
    let BW : Set W := {w : W | (w : E) ∈ B}
    let KW : Set W := {w : W | (w : E) + x₀ ∈ K₀}
    have hKW_comp : IsCompact KW := by
      let f : E → E := fun x ↦ x - x₀
      have hpre : ((↑) ⁻¹' (f '' K₀) : Set W) = KW := by
        ext w; simp only [Set.mem_preimage, Set.mem_image, f, KW, Set.mem_ofPred_eq]
        exact ⟨fun ⟨x, hxK₀, hxw⟩ ↦ by rwa [show (w : E) + x₀ = x by rw [← hxw]; abel],
          fun hw ↦ ⟨(w : E) + x₀, hw, by abel⟩⟩
      rw [← hpre]
      exact W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
        (hK₀_comp.image (continuous_id.sub continuous_const))
    have hKW_sub : KW ⊆ BW + KW := by
      intro w hw
      obtain ⟨b, hbB, y, hyK, hby⟩ := Set.mem_add.mp (hsub hw.1)
      have hφb : 0 ≤ φ b := hφnonneg b hbB
      have hφy : φ x₀ ≤ φ y := hxmin hyK
      have hφsum : φ b + φ y = φ x₀ := by
        have hwx : φ ((w : E) + x₀) = φ x₀ := hw.2
        have hbwy : φ (b + y) = φ ((w : E) + x₀) := congrArg φ hby
        rw [map_add] at hbwy; linarith
      have hb0 : φ b = 0 := by linarith
      have hy0 : φ y = φ x₀ := by linarith
      refine Set.mem_add.mpr ⟨⟨b, hb0⟩, hbB, ⟨y - x₀, ?_⟩, ?_, ?_⟩
      · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hy0, sub_self]
      · change (y - x₀) + x₀ ∈ K₀; simpa [sub_add_cancel] using ⟨hyK, hy0⟩
      · apply Subtype.ext; change b + (y - x₀) = (w : E)
        calc b + (y - x₀) = (b + y) - x₀ := by abel
          _ = ((w : E) + x₀) - x₀ := by rw [hby]
          _ = (w : E) := by abel
    exact h0B (ih W hWfin BW KW (fun _ h₁ _ h₂ _ _ ha hb hab ↦ hB h₁ h₂ ha hb hab)
      ⟨0, by change (0 : E) + x₀ ∈ K₀; simpa using ⟨hx₀K, rfl⟩⟩ hKW_comp hKW_sub)

/-- **Minkowski Order Cancellation Law (Rådström / Iusem–Martínez-Legaz–Todorov)**: in a
finite-dimensional real normed space $E$, if $B \subseteq E$ is convex, $K \subseteq E$ is
nonempty and compact, and $A + K \subseteq B + K$, then $A \subseteq B$. -/
theorem subset_of_add_subset_add_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B K : Set E} (hB : Convex ℝ B) (hKne : K.Nonempty) (hK : IsCompact K)
    (hsub : A + K ⊆ B + K) : A ⊆ B := by
  intro a haA
  let B' : Set E := {x : E | x + a ∈ B}
  have hB' : Convex ℝ B' := fun x₁ hx₁ x₂ hx₂ c d hc hd hcd ↦ by
    have heq : (c • x₁ + d • x₂) + a = c • (x₁ + a) + d • (x₂ + a) := by
      calc (c • x₁ + d • x₂) + a = (c • x₁ + d • x₂) + (c + d) • a := by rw [hcd, one_smul]
        _ = c • (x₁ + a) + d • (x₂ + a) := by module
    change (c • x₁ + d • x₂) + a ∈ B
    rw [heq]; exact hB hx₁ hx₂ hc hd hcd
  have hKsub : K ⊆ B' + K := fun x hxK ↦ by
    obtain ⟨b, hbB, y, hyK, hby⟩ := Set.mem_add.mp (hsub (Set.add_mem_add haA hxK))
    refine Set.mem_add.mpr ⟨b - a, ?_, y, hyK, ?_⟩
    · change (b - a) + a ∈ B; simpa using hbB
    · calc (b - a) + y = (b + y) - a := by abel
        _ = (a + x) - a := by rw [hby]
        _ = x := by abel
  have h0 : (0 : E) ∈ B' :=
    zero_mem_of_compact_subset_add_aux (Module.finrank ℝ E) E rfl B' K hB' hKne hK hKsub
  simpa using (show (0 : E) + a ∈ B from h0)

end OrderCancellation

/-! ### 4. Planar benchmark witnesses on `EuclideanSpace ℝ (Fin 2)` -/

/-- The planar paraboloid epigraph $\{(x_0, x_1) \in \mathbb{R}^2 \mid x_0^2 \le x_1\}$. -/
def planarParaboloidEpigraph : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ^ 2 ≤ x 1}

/-- Definitional unfolding of `PaperLib.Geometry.Convex.planarParaboloidEpigraph`. -/
theorem planarParaboloidEpigraph_def :
    planarParaboloidEpigraph = {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 ≤ x 1} := by rfl

/-- Membership characterization for `PaperLib.Geometry.Convex.planarParaboloidEpigraph`. -/
@[simp, grind =]
theorem mem_planarParaboloidEpigraph_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarParaboloidEpigraph ↔ x 0 ^ 2 ≤ x 1 := Iff.rfl

/-- The planar paraboloid epigraph is closed. -/
theorem isClosed_planarParaboloidEpigraph : IsClosed planarParaboloidEpigraph := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1 :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).sub
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have heq : planarParaboloidEpigraph = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1) ⁻¹'
      Set.Iic 0 := by ext x; simp [planarParaboloidEpigraph]
  rw [heq]
  exact isClosed_Iic.preimage hcont

/-- The planar paraboloid epigraph is convex. -/
theorem convex_planarParaboloidEpigraph : Convex ℝ planarParaboloidEpigraph := by
  intro x hx y hy a b ha hb hab
  have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have hdiff : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by
      calc a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2
          = (a + b) * (a * x 0 ^ 2 + b * y 0 ^ 2) - (a * x 0 + b * y 0) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (x 0 - y 0) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (x 0 - y 0) ^ 2 := by positivity
    linarith
  have hlin : a * x 0 ^ 2 + b * y 0 ^ 2 ≤ a * x 1 + b * y 1 := by
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    linarith
  simpa [planarParaboloidEpigraph] using hsq.trans hlin

private theorem isClosed_paraboloidRange (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsClosed {r : ℝ | ∃ t s : ℝ, t ^ 2 ≤ s ∧ r = a * t + b * s} := by
  by_cases hb0 : b = 0
  · have ha0 : a ≠ 0 := hab.resolve_right (not_not.mpr hb0)
    have hSuniv : {r : ℝ | ∃ t s : ℝ, t ^ 2 ≤ s ∧ r = a * t + b * s} = Set.univ := by
      ext r; simp only [Set.mem_univ, iff_true, Set.mem_ofPred_eq, hb0, zero_mul, add_zero]
      exact ⟨r / a, (r / a) ^ 2, le_rfl, by field_simp [ha0]⟩
    rw [hSuniv]; exact isClosed_univ
  · let m₀ : ℝ := -(a ^ 2) / (4 * b)
    rcases lt_or_gt_of_ne hb0 with hbneg | hbpos
    · have hS_eq : {r : ℝ | ∃ t s : ℝ, t ^ 2 ≤ s ∧ r = a * t + b * s} = Set.Iic m₀ := by
        ext r; constructor
        · rintro ⟨t, s, hts, rfl⟩
          have h1 : b * s ≤ b * t ^ 2 := mul_le_mul_of_nonpos_left hts hbneg.le
          have h2 : a * t + b * t ^ 2 = m₀ + b * (t + a / (2 * b)) ^ 2 := by
            simp only [m₀]; field_simp [hb0]; ring
          have h3 : b * (t + a / (2 * b)) ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hbneg.le (sq_nonneg _)
          change a * t + b * s ≤ m₀; linarith
        · intro hr
          refine ⟨-a / (2 * b), (r - a * (-a / (2 * b))) / b, ?_, by field_simp [hb0]; ring⟩
          have hid : a * (-a / (2 * b)) + b * (-a / (2 * b)) ^ 2 = m₀ := by
            simp only [m₀]; field_simp [hb0]; ring
          have hle : r ≤ m₀ := hr
          exact (le_div_iff_of_neg hbneg).mpr (by linarith)
      rw [hS_eq]; exact isClosed_Iic
    · have hS_eq : {r : ℝ | ∃ t s : ℝ, t ^ 2 ≤ s ∧ r = a * t + b * s} = Set.Ici m₀ := by
        ext r; constructor
        · rintro ⟨t, s, hts, rfl⟩
          have h1 : b * t ^ 2 ≤ b * s := mul_le_mul_of_nonneg_left hts hbpos.le
          have h2 : a * t + b * t ^ 2 = m₀ + b * (t + a / (2 * b)) ^ 2 := by
            simp only [m₀]; field_simp [hb0]; ring
          have h3 : 0 ≤ b * (t + a / (2 * b)) ^ 2 := mul_nonneg hbpos.le (sq_nonneg _)
          change m₀ ≤ a * t + b * s; linarith
        · intro hr
          refine ⟨-a / (2 * b), (r - a * (-a / (2 * b))) / b, ?_, by field_simp [hb0]; ring⟩
          have hid : a * (-a / (2 * b)) + b * (-a / (2 * b)) ^ 2 = m₀ := by
            simp only [m₀]; field_simp [hb0]; ring
          have hle : m₀ ≤ r := hr
          exact (le_div_iff₀ hbpos).mpr (by linarith)
      rw [hS_eq]; exact isClosed_Ici

/-- The planar paraboloid epigraph has no flat asymptotes. -/
theorem hasNoFlatAsymptotes_planarParaboloidEpigraph :
    HasNoFlatAsymptotes planarParaboloidEpigraph := by
  rw [hasNoFlatAsymptotes_iff_forall_isClosed_starProjection]
  intro W
  by_cases hW0 : W = ⊥
  · subst hW0
    have himg : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).starProjection ''
        planarParaboloidEpigraph = {0} := by
      ext y
      simp only [Submodule.starProjection_bot, zero_apply, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, by simp [planarParaboloidEpigraph], h.symm⟩⟩
    rw [himg]; exact isClosed_singleton
  · by_cases hWtop : W = ⊤
    · subst hWtop
      simpa [Submodule.starProjection_top] using isClosed_planarParaboloidEpigraph
    · obtain ⟨v, hvW, hvne⟩ : ∃ v ∈ W, v ≠ 0 := by
        by_contra h; push Not at h; exact hW0 ((Submodule.eq_bot_iff W).mpr h)
      have hW_dim : Module.finrank ℝ W = 1 := by
        have h1 : 0 < Module.finrank ℝ W :=
          Module.finrank_pos_iff.mpr ⟨⟨v, hvW⟩, ⟨0, fun h ↦ hvne (congrArg Subtype.val h)⟩⟩
        have hlt : Module.finrank ℝ W < 2 := by
          simpa using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hWtop)
        omega
      let a : ℝ := v 0
      let b : ℝ := v 1
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h; push Not at h
        exact hvne (by ext i; fin_cases i <;> simp [a, b, h.1, h.2])
      let S : Set ℝ := {r : ℝ | ∃ t s : ℝ, t ^ 2 ≤ s ∧ r = a * t + b * s}
      have hSclosed : IsClosed S := isClosed_paraboloidRange a b hab
      have hW_span : W = Submodule.span ℝ {v} := by
        refine (Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hvW) ?_).symm
        rw [finrank_span_singleton hvne, hW_dim]
      have himg : W.starProjection '' planarParaboloidEpigraph =
          (W : Set (EuclideanSpace ℝ (Fin 2))) ∩
            (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, y⟫) ⁻¹' S := by
        ext y; constructor
        · rintro ⟨x, hxF, rfl⟩
          refine ⟨W.starProjection_apply_mem x, ?_⟩
          have hproj_inner : ⟪v, W.starProjection x⟫ = ⟪v, x⟫ := by
            have := Submodule.starProjection_inner_eq_zero x v hvW
            rw [inner_sub_left, sub_eq_zero, real_inner_comm v, real_inner_comm v] at this
            exact this.symm
          rw [Set.mem_preimage, hproj_inner]
          exact ⟨x 0, x 1, hxF, by simp [a, b, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]⟩
        · rintro ⟨hyW, hyS⟩
          obtain ⟨t, s, hts, hts_eq⟩ := hyS
          let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, s]
          refine ⟨x, by simpa [planarParaboloidEpigraph, x] using hts, ?_⟩
          obtain ⟨cy, hcy⟩ := Submodule.mem_span_singleton.mp (by rwa [← hW_span])
          obtain ⟨cp, hcp⟩ := Submodule.mem_span_singleton.mp
            (by rw [← hW_span]; exact W.starProjection_apply_mem x)
          have hinner_eq : ⟪v, W.starProjection x⟫ = ⟪v, y⟫ := by
            have h1 : ⟪v, W.starProjection x⟫ = ⟪v, x⟫ := by
              have := Submodule.starProjection_inner_eq_zero x v hvW
              rw [inner_sub_left, sub_eq_zero, real_inner_comm v, real_inner_comm v] at this
              exact this.symm
            have h2 : ⟪v, x⟫ = a * t + b * s := by
              simp [x, a, b, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
            rw [h1, h2, ← hts_eq]
          have hinner_scaled : ⟪v, cp • v⟫ = ⟪v, cy • v⟫ := by
            simpa only [hcp, hcy] using hinner_eq
          rw [real_inner_smul_right, real_inner_smul_right] at hinner_scaled
          have hceq : cp = cy := mul_right_cancel₀ (inner_self_ne_zero.mpr hvne) hinner_scaled
          rw [← hcp, ← hcy, hceq]
      rw [himg]
      exact W.isClosed_of_finiteDimensional.inter
        (hSclosed.preimage (continuous_const.inner continuous_id))

/-- The planar hyperbola branch
$\{(x_0, x_1) \in \mathbb{R}^2 \mid 0 < x_0,\; 0 < x_1,\; 1 \le x_0 x_1\}$. -/
def planarHyperbolaBranch : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ 1 ≤ x 0 * x 1}

/-- Definitional unfolding of `PaperLib.Geometry.Convex.planarHyperbolaBranch`. -/
theorem planarHyperbolaBranch_def :
    planarHyperbolaBranch =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ 1 ≤ x 0 * x 1} := by rfl

/-- Membership characterization for `PaperLib.Geometry.Convex.planarHyperbolaBranch`. -/
@[grind =]
theorem mem_planarHyperbolaBranch_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarHyperbolaBranch ↔ 0 < x 0 ∧ 0 < x 1 ∧ 1 ≤ x 0 * x 1 := Iff.rfl

/-- The planar hyperbola branch is closed. -/
theorem isClosed_planarHyperbolaBranch : IsClosed planarHyperbolaBranch := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hc0 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hx0 : 0 ≤ x 0 :=
    (isClosed_le continuous_const hc0).closure_subset_iff.mpr
      (fun y hy ↦ by change 0 < y 0 ∧ 0 < y 1 ∧ 1 ≤ y 0 * y 1 at hy; exact hy.1.le) hx
  have hx1 : 0 ≤ x 1 :=
    (isClosed_le continuous_const hc1).closure_subset_iff.mpr
      (fun y hy ↦ by change 0 < y 0 ∧ 0 < y 1 ∧ 1 ≤ y 0 * y 1 at hy; exact hy.2.1.le) hx
  have hprod : 1 ≤ x 0 * x 1 :=
    (isClosed_le continuous_const (hc0.mul hc1)).closure_subset_iff.mpr
      (fun y hy ↦ by change 0 < y 0 ∧ 0 < y 1 ∧ 1 ≤ y 0 * y 1 at hy; exact hy.2.2) hx
  have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0 fun h ↦ by
    have : (1 : ℝ) ≤ 0 := by simpa [← h] using hprod
    linarith
  have hx1_pos : 0 < x 1 := lt_of_le_of_ne hx1 fun h ↦ by
    have : (1 : ℝ) ≤ 0 := by simpa [← h] using hprod
    linarith
  exact ⟨hx0_pos, hx1_pos, hprod⟩

/-- The planar hyperbola branch is convex. -/
theorem convex_planarHyperbolaBranch : Convex ℝ planarHyperbolaBranch := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hy
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa [show a = 1 by linarith] using hx
  have h0 : 0 < a * x 0 + b * y 0 := by positivity [hx.1, hy.1]
  have h1 : 0 < a * x 1 + b * y 1 := by positivity [hx.2.1, hy.2.1]
  have hmul : 1 ≤ (a * x 0 + b * y 0) * (a * x 1 + b * y 1) := by
    have hx_inv : (x 0)⁻¹ ≤ x 1 := (inv_le_iff_one_le_mul₀ hx.1).mpr (by linarith [hx.2.2])
    have hy_inv : (y 0)⁻¹ ≤ y 1 := (inv_le_iff_one_le_mul₀ hy.1).mpr (by linarith [hy.2.2])
    have hmono : (a * x 0 + b * y 0) * (a * (x 0)⁻¹ + b * (y 0)⁻¹) ≤
        (a * x 0 + b * y 0) * (a * x 1 + b * y 1) := by gcongr
    have hident : (a * x 0 + b * y 0) * (a * (x 0)⁻¹ + b * (y 0)⁻¹) =
        (a + b) ^ 2 + a * b * (x 0 - y 0) ^ 2 / (x 0 * y 0) := by
      have hxne : x 0 ≠ 0 := hx.1.ne'
      have hyne : y 0 ≠ 0 := hy.1.ne'
      field_simp [hxne, hyne]; ring
    have hnonneg : 0 ≤ a * b * (x 0 - y 0) ^ 2 / (x 0 * y 0) := by positivity [hx.1, hy.1]
    rw [hident, hab, one_pow] at hmono
    linarith
  exact ⟨h0, h1, hmul⟩

/-- The horizontal axis $\{ (x_0, x_1) \in \mathbb{R}^2 \mid x_1 = 0 \}$ is a flat asymptote
of the planar hyperbola branch. -/
theorem isFlatAsymptote_xAxis_planarHyperbolaBranch :
    IsFlatAsymptote
      (AffineSubspace.mk' (0 : EuclideanSpace ℝ (Fin 2))
        (Submodule.span ℝ {WithLp.toLp 2 ![1, 0]}))
      planarHyperbolaBranch := by
  rw [isFlatAsymptote_def]
  refine ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩, ?_, fun ε hε ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hxM
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hxM
    obtain ⟨t, ht⟩ := hxM
    have hx_eq : x = t • WithLp.toLp 2 ![1, 0] := by simpa [vsub_eq_sub] using ht.symm
    have hx1 : x 1 = 0 := by rw [hx_eq]; simp
    linarith [hx.2.1]
  · let t : ℝ := max 1 (2 / ε)
    have htpos : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t⁻¹]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    refine ⟨x, ⟨htpos, inv_pos.mpr htpos, by simp [x, mul_inv_cancel₀ htpos.ne']⟩, y, ?_, ?_⟩
    · rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
      exact ⟨t, by ext i; fin_cases i <;> simp [y]⟩
    · rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 2, ‖(x - y) i‖ ^ 2 = (t⁻¹) ^ 2 := by
        simp [Fin.sum_univ_two, x, y, Real.norm_eq_abs]
      rw [hsq, Real.sqrt_sq (inv_pos.mpr htpos).le]
      have hge : 2 / ε ≤ t := le_max_right _ _
      have hinv : t⁻¹ ≤ ε / 2 := (inv_le_iff_one_le_mul₀ htpos).mpr (by
        have : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
        nlinarith)
      linarith

/-- Consequently, the planar hyperbola branch fails to have no flat asymptotes. -/
theorem not_hasNoFlatAsymptotes_planarHyperbolaBranch :
    ¬ HasNoFlatAsymptotes planarHyperbolaBranch :=
  fun h ↦ h _ isFlatAsymptote_xAxis_planarHyperbolaBranch

end PaperLib.Geometry.Convex
