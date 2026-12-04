module

public import PaperLib.Geometry.Convex.LpMinkowski.Basic

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Translational Signed Distance, Penetration Depth, and Minimum-Support Calculus

This module develops the minimum-support (cost) function
$g_S(c) = \inf_{x \in S} \langle c, x \rangle$, translational Euclidean set distance
$\mathrm{dist}(C, D)$, translational penetration depth $\mathrm{pd}(C, D)$, and translational
signed distance $\mathrm{sd}(C, D) = \mathrm{dist}(C, D) - \mathrm{pd}(C, D)$ in real inner
product spaces:

- **Cost function (`Convex.costFun`)**: duality $g_S(c) = -h_S(-c)$ with `Convex.supportFun`,
  bounds, compactness attainment, adjoint linear pullback, positive homogeneity, translation
  equivariance, Minkowski additivity, and convex-hull / finite-union calculus.
- **Translational distances (`Convex.setDist`, `Convex.penetrationDepth`, `Convex.signedDist`)**:
  Euclidean separation distance, penetration depth via
  $(D - C) \setminus \partial(D - C) = \mathrm{int}(D - C)$, nonnegativity, disjointness /
  overlap boundary values, exact evaluation on opposing halfspaces, antitone inclusion
  monotonicity, and the universal dual lower bound $g_D(c) - h_C(c) \le \mathrm{sd}(C, D)$ for
  unit directions $\|c\| = 1$.

## Main declarations

- `Convex.costFun`, `Convex.costFun_def`, `Convex.costFun_eq_neg_supportFun_neg`,
  `Convex.supportFun_eq_neg_costFun_neg`
- `Convex.bddBelow_inner_image`, `Convex.inner_le_supportFun_of_bddAbove`,
  `Convex.costFun_le_inner_of_bddBelow`, `Convex.supportFun_le_iff_of_bddAbove`,
  `Convex.le_costFun_iff_of_bddBelow`, `Convex.costFun_anti`, `Convex.exists_mem_inner_eq_costFun`
- `Convex.costFun_image_linearMap`, `Convex.costFun_smul_of_nonneg`,
  `Convex.supportFun_add_singleton_of_bddAbove`, `Convex.costFun_add_singleton_of_bddBelow`,
  `Convex.supportFun_add_singleton`, `Convex.costFun_add_singleton`,
  `Convex.supportFun_add_of_bddAbove`, `Convex.costFun_add_of_bddBelow`, `Convex.costFun_add`,
  `Convex.costFun_convexHull`, `Convex.supportFun_convexHull_union`,
  `Convex.costFun_convexHull_union`, `Convex.supportFun_convexHull_iUnion`,
  `Convex.costFun_convexHull_iUnion`
- `Convex.setDist`, `Convex.setDist_def`, `Convex.diff_frontier_eq_interior`,
  `Convex.penetrationDepth`, `Convex.penetrationDepth_def`, `Convex.signedDist`,
  `Convex.signedDist_def`, `Convex.setDist_nonneg`, `Convex.penetrationDepth_nonneg`,
  `Convex.setDist_eq_zero_of_inter_nonempty`, `Convex.penetrationDepth_eq_zero_of_disjoint`
- `Convex.halfspaceGe`, `Convex.halfspaceLe`, `Convex.mem_halfspaceGe`, `Convex.mem_halfspaceLe`,
  `Convex.interior_halfspaceLe`, `Convex.signedDist_halfspaceGe_halfspaceLe`,
  `Convex.signedDist_antitone`, `Convex.costFun_sub_supportFun_le_signedDist_of_bdd`,
  `Convex.costFun_sub_supportFun_le_signedDist`
-/

public section

open Bornology Set
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic helpers -/

private lemma csSup_add_const_image {T : Set ℝ} (hTne : T.Nonempty) (hTbdd : BddAbove T)
    (a : ℝ) :
    sSup ((fun r : ℝ ↦ r + a) '' T) = sSup T + a := by
  have himg_ne : ((fun r : ℝ ↦ r + a) '' T).Nonempty := hTne.image _
  have himg_bdd : BddAbove ((fun r : ℝ ↦ r + a) '' T) :=
    ⟨sSup T + a, fun _ ⟨r, hr, h⟩ ↦ h ▸ add_le_add_left (le_csSup hTbdd hr) a⟩
  refine le_antisymm (csSup_le himg_ne fun _ ⟨r, hr, h⟩ ↦
      h ▸ add_le_add_left (le_csSup hTbdd hr) a) ?_
  rw [← le_sub_iff_add_le]
  refine csSup_le hTne fun r hr ↦ ?_
  rw [le_sub_iff_add_le]
  exact le_csSup himg_bdd ⟨r, hr, rfl⟩

/-! ### Cost function and support-function duality -/

section CostFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The minimum-support (cost) function $g_S(c) = \inf \{ \langle c, x \rangle \mid x \in S \}$
of a subset $S$ in a real inner product space $E$. -/
noncomputable def costFun (S : Set E) (c : E) : ℝ :=
  sInf ((fun x : E ↦ ⟪c, x⟫) '' S)

/-- Definitional unfolding of `Convex.costFun`. -/
theorem costFun_def (S : Set E) (c : E) :
    costFun S c = sInf ((fun x : E ↦ ⟪c, x⟫) '' S) := (rfl)

/-- Duality between the minimum-support function and the support function:
$g_S(c) = -h_S(-c)$. -/
theorem costFun_eq_neg_supportFun_neg (S : Set E) (c : E) :
    costFun S c = -supportFun S (-c) := by
  have himg : (fun x : E ↦ ⟪c, x⟫) '' S = Neg.neg '' ((fun x : E ↦ ⟪x, -c⟫) '' S) := by
    ext r
    simp only [mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ?_⟩⟩
    · rw [inner_neg_right, real_inner_comm, h, neg_neg]
    · rw [inner_neg_right, real_inner_comm] at h; linarith
  rw [costFun_def, supportFun_def, himg, Set.image_neg_eq_neg, Real.sInf_neg]

/-- Duality between the support function and the minimum-support function:
$h_S(c) = -g_S(-c)$. -/
theorem supportFun_eq_neg_costFun_neg (S : Set E) (c : E) :
    supportFun S c = -costFun S (-c) := by
  rw [costFun_eq_neg_supportFun_neg, neg_neg, neg_neg]

/-- For a bounded subset $S \subseteq E$ and $c \in E$, $\{\langle c, x \rangle \mid x \in S\}$
is bounded below. -/
theorem bddBelow_inner_image {S : Set E} (hSbdd : IsBounded S) (c : E) :
    BddBelow ((fun x : E ↦ ⟪c, x⟫) '' S) := by
  obtain ⟨M, hM⟩ := bddAbove_inner_image hSbdd (-c)
  refine ⟨-M, fun _ ⟨x, hx, h⟩ ↦ ?_⟩
  have hle : ⟪x, -c⟫ ≤ M := hM ⟨x, hx, rfl⟩
  rw [inner_neg_right, real_inner_comm] at hle
  linarith

/-- Every $x \in S$ satisfies $\langle x, c \rangle \le h_S(c)$ whenever the image is bounded
above. -/
theorem inner_le_supportFun_of_bddAbove {S : Set E} {c : E}
    (hSbdd : BddAbove ((fun x : E ↦ ⟪x, c⟫) '' S)) {x : E} (hx : x ∈ S) :
    ⟪x, c⟫ ≤ supportFun S c := by
  rw [supportFun_def]
  exact le_csSup hSbdd ⟨x, hx, rfl⟩

/-- Every $x \in S$ satisfies $g_S(c) \le \langle c, x \rangle$ whenever the image is bounded
below. -/
theorem costFun_le_inner_of_bddBelow {S : Set E} {c : E}
    (hSbdd : BddBelow ((fun x : E ↦ ⟪c, x⟫) '' S)) {x : E} (hx : x ∈ S) :
    costFun S c ≤ ⟪c, x⟫ :=
  csInf_le hSbdd ⟨x, hx, rfl⟩

/-- Characterization of upper bounds on `Convex.supportFun` for nonempty sets with bounded-above
linear images. -/
theorem supportFun_le_iff_of_bddAbove {S : Set E} (hSne : S.Nonempty) {c : E}
    (hSbdd : BddAbove ((fun x : E ↦ ⟪x, c⟫) '' S)) {a : ℝ} :
    supportFun S c ≤ a ↔ ∀ x ∈ S, ⟪x, c⟫ ≤ a := by
  refine ⟨fun ha _ hx ↦ (inner_le_supportFun_of_bddAbove hSbdd hx).trans ha, fun ha ↦ ?_⟩
  rw [supportFun_def]
  exact csSup_le (hSne.image _) fun _ ⟨x, hx, hxu⟩ ↦ hxu ▸ ha x hx

/-- Characterization of lower bounds on `Convex.costFun` for nonempty sets with bounded-below
linear images. -/
theorem le_costFun_iff_of_bddBelow {S : Set E} (hSne : S.Nonempty) {c : E}
    (hSbdd : BddBelow ((fun x : E ↦ ⟪c, x⟫) '' S)) {a : ℝ} :
    a ≤ costFun S c ↔ ∀ x ∈ S, a ≤ ⟪c, x⟫ :=
  ⟨fun ha _ hx ↦ ha.trans (costFun_le_inner_of_bddBelow hSbdd hx), fun ha ↦
    le_csInf (hSne.image _) fun _ ⟨x, hx, hxu⟩ ↦ hxu ▸ ha x hx⟩

/-- Antitonicity of `Convex.costFun` under set inclusion:
$S \subseteq T \implies g_T(c) \le g_S(c)$. -/
theorem costFun_anti {S T : Set E} (hSne : S.Nonempty) (hTbdd : IsBounded T) (hST : S ⊆ T)
    (c : E) :
    costFun T c ≤ costFun S c := by
  rw [costFun_eq_neg_supportFun_neg, costFun_eq_neg_supportFun_neg]
  exact neg_le_neg (supportFun_mono hSne hTbdd hST (-c))

/-- For nonempty compact $S$ and any $c \in E$, $g_S(c)$ is attained at some $x \in S$. -/
theorem exists_mem_inner_eq_costFun {S : Set E} (hScpt : IsCompact S) (hSne : S.Nonempty)
    (c : E) :
    ∃ x ∈ S, ⟪c, x⟫ = costFun S c := by
  obtain ⟨x, hx, hxc⟩ := exists_mem_inner_eq_supportFun hScpt hSne (-c)
  refine ⟨x, hx, ?_⟩
  rw [costFun_eq_neg_supportFun_neg, ← hxc, inner_neg_right, real_inner_comm, neg_neg]

/-- Adjoint pullback for a linear map between finite-dimensional inner product spaces:
$g_{T(S)}(c) = g_S(T^* c)$. -/
theorem costFun_image_linearMap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) (S : Set E) (c : F) :
    costFun (T '' S) c = costFun S (LinearMap.adjoint T c) := by
  rw [costFun_eq_neg_supportFun_neg, costFun_eq_neg_supportFun_neg,
    supportFun_image_linearMap, map_neg]

/-- Positive homogeneity in the set argument: $g_{\alpha S}(c) = \alpha \, g_S(c)$ for
$\alpha \ge 0$. -/
theorem costFun_smul_of_nonneg {S : Set E} (hSne : S.Nonempty) (hSbdd : IsBounded S)
    {α : ℝ} (hα : 0 ≤ α) (c : E) :
    costFun (α • S) c = α * costFun S c := by
  rw [costFun_eq_neg_supportFun_neg, costFun_eq_neg_supportFun_neg,
    supportFun_smul_set_of_nonneg hSne hSbdd hα (-c), mul_neg]

/-- Translation of `Convex.supportFun` by a singleton vector $p$:
$h_{S + \{p\}}(c) = h_S(c) + \langle p, c \rangle$. -/
theorem supportFun_add_singleton_of_bddAbove {S : Set E} (hSne : S.Nonempty) {c : E}
    (hSbdd : BddAbove ((fun x : E ↦ ⟪x, c⟫) '' S)) (p : E) :
    supportFun (S + {p}) c = supportFun S c + ⟪p, c⟫ := by
  have himg : (fun x : E ↦ ⟪x, c⟫) '' (S + {p}) =
      (fun r : ℝ ↦ r + ⟪p, c⟫) '' ((fun x : E ↦ ⟪x, c⟫) '' S) := by
    ext r
    simp only [add_singleton, image_image, mem_image, inner_add_left]
  rw [supportFun_def, supportFun_def, himg]
  exact csSup_add_const_image (hSne.image _) hSbdd ⟪p, c⟫

/-- Translation of `Convex.costFun` by a singleton vector $p$:
$g_{S + \{p\}}(c) = g_S(c) + \langle c, p \rangle$. -/
theorem costFun_add_singleton_of_bddBelow {S : Set E} (hSne : S.Nonempty) {c : E}
    (hSbdd : BddBelow ((fun x : E ↦ ⟪c, x⟫) '' S)) (p : E) :
    costFun (S + {p}) c = costFun S c + ⟪c, p⟫ := by
  have hSbdd' : BddAbove ((fun x : E ↦ ⟪x, -c⟫) '' S) := by
    obtain ⟨m, hm⟩ := hSbdd
    refine ⟨-m, fun _ ⟨x, hx, h⟩ ↦ ?_⟩
    dsimp only at h
    have hle : m ≤ ⟪c, x⟫ := hm ⟨x, hx, rfl⟩
    rw [← h, inner_neg_right, real_inner_comm]
    linarith
  rw [costFun_eq_neg_supportFun_neg, costFun_eq_neg_supportFun_neg,
    supportFun_add_singleton_of_bddAbove hSne hSbdd' p, inner_neg_right, real_inner_comm]
  ring

/-- Translation of `Convex.supportFun` for bounded $S$:
$h_{S + \{p\}}(c) = h_S(c) + \langle p, c \rangle$. -/
theorem supportFun_add_singleton {S : Set E} (hSne : S.Nonempty) (hSbdd : IsBounded S)
    (p : E) (c : E) :
    supportFun (S + {p}) c = supportFun S c + ⟪p, c⟫ :=
  supportFun_add_singleton_of_bddAbove hSne (bddAbove_inner_image hSbdd c) p

/-- Translation of `Convex.costFun` for bounded $S$:
$g_{S + \{p\}}(c) = g_S(c) + \langle c, p \rangle$. -/
theorem costFun_add_singleton {S : Set E} (hSne : S.Nonempty) (hSbdd : IsBounded S)
    (p : E) (c : E) :
    costFun (S + {p}) c = costFun S c + ⟪c, p⟫ :=
  costFun_add_singleton_of_bddBelow hSne (bddBelow_inner_image hSbdd c) p

/-- Minkowski additivity of `Convex.supportFun` assuming only boundedness above in direction $c$:
$h_{S + T}(c) = h_S(c) + h_T(c)$. -/
theorem supportFun_add_of_bddAbove {S T : Set E} (hSne : S.Nonempty) {c : E}
    (hSbdd : BddAbove ((fun x : E ↦ ⟪x, c⟫) '' S))
    (hTne : T.Nonempty) (hTbdd : BddAbove ((fun x : E ↦ ⟪x, c⟫) '' T)) :
    supportFun (S + T) c = supportFun S c + supportFun T c := by
  have hSTbdd : BddAbove ((fun x : E ↦ ⟪x, c⟫) '' (S + T)) := by
    refine ⟨supportFun S c + supportFun T c, ?_⟩
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    dsimp only
    rw [inner_add_left]
    exact add_le_add (inner_le_supportFun_of_bddAbove hSbdd hx)
      (inner_le_supportFun_of_bddAbove hTbdd hy)
  refine le_antisymm ?_ ?_
  · refine (supportFun_le_iff_of_bddAbove (hSne.add hTne) hSTbdd).mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left]
    exact add_le_add (inner_le_supportFun_of_bddAbove hSbdd hx)
      (inner_le_supportFun_of_bddAbove hTbdd hy)
  · rw [← le_sub_iff_add_le]
    refine (supportFun_le_iff_of_bddAbove hSne hSbdd).mpr fun x hx ↦ ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine (supportFun_le_iff_of_bddAbove hTne hTbdd).mpr fun y hy ↦ ?_
    rw [le_sub_iff_add_le']
    simpa [inner_add_left] using inner_le_supportFun_of_bddAbove hSTbdd (add_mem_add hx hy)

/-- Minkowski additivity of `Convex.costFun` assuming only boundedness below in direction $c$:
$g_{S + T}(c) = g_S(c) + g_T(c)$. -/
theorem costFun_add_of_bddBelow {S T : Set E} (hSne : S.Nonempty) {c : E}
    (hSbdd : BddBelow ((fun x : E ↦ ⟪c, x⟫) '' S))
    (hTne : T.Nonempty) (hTbdd : BddBelow ((fun x : E ↦ ⟪c, x⟫) '' T)) :
    costFun (S + T) c = costFun S c + costFun T c := by
  have hSbdd' : BddAbove ((fun x : E ↦ ⟪x, -c⟫) '' S) := by
    obtain ⟨m, hm⟩ := hSbdd
    refine ⟨-m, fun _ ⟨x, hx, h⟩ ↦ ?_⟩
    dsimp only at h
    have hle : m ≤ ⟪c, x⟫ := hm ⟨x, hx, rfl⟩
    rw [← h, inner_neg_right, real_inner_comm]; linarith
  have hTbdd' : BddAbove ((fun x : E ↦ ⟪x, -c⟫) '' T) := by
    obtain ⟨m, hm⟩ := hTbdd
    refine ⟨-m, fun _ ⟨x, hx, h⟩ ↦ ?_⟩
    dsimp only at h
    have hle : m ≤ ⟪c, x⟫ := hm ⟨x, hx, rfl⟩
    rw [← h, inner_neg_right, real_inner_comm]; linarith
  rw [costFun_eq_neg_supportFun_neg, costFun_eq_neg_supportFun_neg,
    costFun_eq_neg_supportFun_neg, supportFun_add_of_bddAbove hSne hSbdd' hTne hTbdd']
  ring

/-- Minkowski additivity of `Convex.costFun`: $g_{S + T}(c) = g_S(c) + g_T(c)$ for nonempty
bounded $S, T$. -/
theorem costFun_add {S T : Set E} (hSne : S.Nonempty) (hSbdd : IsBounded S)
    (hTne : T.Nonempty) (hTbdd : IsBounded T) (c : E) :
    costFun (S + T) c = costFun S c + costFun T c :=
  costFun_add_of_bddBelow hSne (bddBelow_inner_image hSbdd c) hTne (bddBelow_inner_image hTbdd c)

/-- Convex-hull invariance of `Convex.costFun`: $g_{\mathrm{conv}(S)}(c) = g_S(c)$ for nonempty
bounded $S$. -/
theorem costFun_convexHull {S : Set E} (hSne : S.Nonempty) (hSbdd : IsBounded S) (c : E) :
    costFun (convexHull ℝ S) c = costFun S c := by
  rw [costFun_eq_neg_supportFun_neg, costFun_eq_neg_supportFun_neg,
    supportFun_convexHull hSne hSbdd (-c)]

/-- Support function of the convex hull of a binary union:
$h_{\mathrm{conv}(S \cup T)}(c) = \max(h_S(c), h_T(c))$. -/
theorem supportFun_convexHull_union {S T : Set E} (hSne : S.Nonempty) (hSbdd : IsBounded S)
    (hTne : T.Nonempty) (hTbdd : IsBounded T) (c : E) :
    supportFun (convexHull ℝ (S ∪ T)) c = max (supportFun S c) (supportFun T c) := by
  rw [supportFun_convexHull (hSne.mono subset_union_left) (hSbdd.union hTbdd) c,
    supportFun_union hSne hSbdd hTne hTbdd c]

/-- Cost function of the convex hull of a binary union:
$g_{\mathrm{conv}(S \cup T)}(c) = \min(g_S(c), g_T(c))$. -/
theorem costFun_convexHull_union {S T : Set E} (hSne : S.Nonempty) (hSbdd : IsBounded S)
    (hTne : T.Nonempty) (hTbdd : IsBounded T) (c : E) :
    costFun (convexHull ℝ (S ∪ T)) c = min (costFun S c) (costFun T c) := by
  rw [costFun_convexHull (hSne.mono subset_union_left) (hSbdd.union hTbdd) c,
    costFun_eq_neg_supportFun_neg, costFun_eq_neg_supportFun_neg,
    costFun_eq_neg_supportFun_neg, supportFun_union hSne hSbdd hTne hTbdd (-c)]
  rcases le_total (supportFun S (-c)) (supportFun T (-c)) with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
  · rw [max_eq_left h, min_eq_left (neg_le_neg h)]

/-- Support function of the convex hull of a nonempty finite indexed union:
$h_{\mathrm{conv}(\bigcup_i S_i)}(c) = \sup_i h_{S_i}(c)$. -/
theorem supportFun_convexHull_iUnion {ι : Type*} [Nonempty ι] [Finite ι] {S : ι → Set E}
    (hne : ∀ i, (S i).Nonempty) (hbdd : ∀ i, IsBounded (S i)) (c : E) :
    supportFun (convexHull ℝ (⋃ i, S i)) c = sSup (range fun i ↦ supportFun (S i) c) := by
  cases nonempty_fintype ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hune : (⋃ i, S i).Nonempty := (hne i₀).mono (subset_iUnion S i₀)
  have hubdd : IsBounded (⋃ i, S i) := isBounded_iUnion.mpr hbdd
  rw [supportFun_convexHull hune hubdd c]
  have hrbdd : BddAbove (range fun i ↦ supportFun (S i) c) := (finite_range _).bddAbove
  refine le_antisymm ?_ ?_
  · rw [supportFun_def]
    refine csSup_le (hune.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact (inner_le_supportFun (hbdd i) hxi c).trans (le_csSup hrbdd ⟨i, rfl⟩)
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact supportFun_mono (hne i) hubdd (subset_iUnion S i) c

/-- Cost function of the convex hull of a nonempty finite indexed union:
$g_{\mathrm{conv}(\bigcup_i S_i)}(c) = \inf_i g_{S_i}(c)$. -/
theorem costFun_convexHull_iUnion {ι : Type*} [Nonempty ι] [Finite ι] {S : ι → Set E}
    (hne : ∀ i, (S i).Nonempty) (hbdd : ∀ i, IsBounded (S i)) (c : E) :
    costFun (convexHull ℝ (⋃ i, S i)) c = sInf (range fun i ↦ costFun (S i) c) := by
  have hrange : (range fun i ↦ costFun (S i) c) =
      Neg.neg '' (range fun i ↦ supportFun (S i) (-c)) := by
    ext r
    simp only [mem_range, mem_image, exists_exists_eq_and, costFun_eq_neg_supportFun_neg]
  rw [costFun_eq_neg_supportFun_neg, supportFun_convexHull_iUnion hne hbdd (-c),
    hrange, Set.image_neg_eq_neg, Real.sInf_neg]

end CostFun

/-! ### Translational set distance, penetration depth, and signed distance -/

section MetricDist

variable {E : Type*} [NormedAddCommGroup E]

/-- The translational Euclidean separation distance between two subsets $C, D \subseteq E$:
$\mathrm{dist}(C, D) = \inf \{ \|x - y\| \mid x \in C,\, y \in D \}$. -/
noncomputable def setDist (C D : Set E) : ℝ :=
  sInf ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (C ×ˢ D))

/-- Definitional unfolding of `Convex.setDist`. -/
theorem setDist_def (C D : Set E) :
    setDist C D = sInf ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (C ×ˢ D)) := (rfl)

/-- In any topological space, removing the frontier of a set $S$ recovers its interior:
$S \setminus \partial S = \mathrm{int}(S)$. -/
theorem diff_frontier_eq_interior {X : Type*} [TopologicalSpace X] (S : Set X) :
    S \ frontier S = interior S := by
  ext x
  simp only [mem_sdiff, frontier, not_and, not_not]
  exact ⟨fun ⟨hxS, h⟩ ↦ h (subset_closure hxS),
    fun hxI ↦ ⟨interior_subset hxI, fun _ ↦ hxI⟩⟩

/-- The translational penetration depth between two subsets $C, D \subseteq E$:
$\mathrm{pd}(C, D) = \inf \{ \|v\| \mid v \notin \mathrm{int}(D - C) \}$. -/
noncomputable def penetrationDepth (C D : Set E) : ℝ :=
  sInf ((‖·‖) '' (interior (D - C))ᶜ)

/-- Definitional unfolding of `Convex.penetrationDepth`. -/
theorem penetrationDepth_def (C D : Set E) :
    penetrationDepth C D = sInf ((‖·‖) '' (interior (D - C))ᶜ) := (rfl)

/-- The translational signed distance between two subsets $C, D \subseteq E$:
$\mathrm{sd}(C, D) = \mathrm{dist}(C, D) - \mathrm{pd}(C, D)$. -/
noncomputable def signedDist (C D : Set E) : ℝ :=
  setDist C D - penetrationDepth C D

/-- Definitional unfolding of `Convex.signedDist`. -/
theorem signedDist_def (C D : Set E) :
    signedDist C D = setDist C D - penetrationDepth C D := (rfl)

/-- Translational set distance is always nonnegative. -/
theorem setDist_nonneg (C D : Set E) : 0 ≤ setDist C D :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

/-- Translational penetration depth is always nonnegative. -/
theorem penetrationDepth_nonneg (C D : Set E) : 0 ≤ penetrationDepth C D :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

/-- If $C \cap D \neq \emptyset$, then $\mathrm{dist}(C, D) = 0$. -/
theorem setDist_eq_zero_of_inter_nonempty {C D : Set E} (h : (C ∩ D).Nonempty) :
    setDist C D = 0 := by
  obtain ⟨x, hxC, hxD⟩ := h
  refine le_antisymm ?_ (setDist_nonneg C D)
  have hle : setDist C D ≤ ‖x - x‖ :=
    csInf_le ⟨0, fun _ ⟨_, _, hp⟩ ↦ hp ▸ norm_nonneg _⟩ ⟨(x, x), ⟨hxC, hxD⟩, rfl⟩
  simpa using hle

/-- If $C$ and $D$ are disjoint, then $\mathrm{pd}(C, D) = 0$. -/
theorem penetrationDepth_eq_zero_of_disjoint {C D : Set E} (h : Disjoint C D) :
    penetrationDepth C D = 0 := by
  have h0_notMem : (0 : E) ∉ D - C := by
    rintro ⟨y, hy, x, hx, hsub⟩
    have hxy : y = x := sub_eq_zero.mp hsub
    exact Set.disjoint_left.mp h hx (hxy ▸ hy)
  have h0_compl : (0 : E) ∈ (interior (D - C))ᶜ := fun h0i ↦ h0_notMem (interior_subset h0i)
  refine le_antisymm ?_ (penetrationDepth_nonneg C D)
  have hle : penetrationDepth C D ≤ ‖(0 : E)‖ :=
    csInf_le ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ norm_nonneg _⟩ ⟨0, h0_compl, rfl⟩
  simpa using hle

/-- Antitonicity of `Convex.signedDist` under set enlargement:
$C_1 \subseteq C_2,\, D_1 \subseteq D_2 \implies \mathrm{sd}(C_2, D_2) \le \mathrm{sd}(C_1, D_1)$
whenever $D_2 - C_2 \neq E$. -/
theorem signedDist_antitone {C₁ C₂ D₁ D₂ : Set E} (hC₁ne : C₁.Nonempty) (hD₁ne : D₁.Nonempty)
    (hC : C₁ ⊆ C₂) (hD : D₁ ⊆ D₂) (hD₂C₂ : D₂ - C₂ ≠ univ) :
    signedDist C₂ D₂ ≤ signedDist C₁ D₁ := by
  have hsd_le : setDist C₂ D₂ ≤ setDist C₁ D₁ :=
    csInf_le_csInf ⟨0, fun _ ⟨_, _, hp⟩ ↦ hp ▸ norm_nonneg _⟩
      (Nonempty.image _ (hC₁ne.prod hD₁ne))
      (image_mono (prod_mono hC hD))
  have hcompl_sub : (interior (D₂ - C₂))ᶜ ⊆ (interior (D₁ - C₁))ᶜ :=
    compl_subset_compl.mpr (interior_mono (sub_subset_sub hD hC))
  have hcompl_ne : (interior (D₂ - C₂))ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro huniv
    exact hD₂C₂ (univ_subset_iff.mp (huniv ▸ interior_subset))
  have hpd_le : penetrationDepth C₁ D₁ ≤ penetrationDepth C₂ D₂ :=
    csInf_le_csInf ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ norm_nonneg _⟩
      (hcompl_ne.image _) (image_mono hcompl_sub)
  rw [signedDist_def, signedDist_def]
  exact sub_le_sub hsd_le hpd_le

end MetricDist

section SignedDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed upper halfspace $\{x \in E \mid b \le \langle c, x \rangle\}$. -/
def halfspaceGe (c : E) (b : ℝ) : Set E :=
  {x : E | b ≤ ⟪c, x⟫}

/-- Closed lower halfspace $\{x \in E \mid \langle c, x \rangle \le b\}$. -/
def halfspaceLe (c : E) (b : ℝ) : Set E :=
  {x : E | ⟪c, x⟫ ≤ b}

/-- Membership characterization for `Convex.halfspaceGe`. -/
@[simp]
theorem mem_halfspaceGe {c : E} {b : ℝ} {x : E} :
    x ∈ halfspaceGe c b ↔ b ≤ ⟪c, x⟫ := Iff.rfl

/-- Membership characterization for `Convex.halfspaceLe`. -/
@[simp]
theorem mem_halfspaceLe {c : E} {b : ℝ} {x : E} :
    x ∈ halfspaceLe c b ↔ ⟪c, x⟫ ≤ b := Iff.rfl

/-- For nonzero $c \in E$, the interior of $\{x \mid \langle c, x \rangle \le b\}$ is the strict
halfspace $\{x \mid \langle c, x \rangle < b\}$. -/
theorem interior_halfspaceLe {c : E} (hc : c ≠ 0) (b : ℝ) :
    interior (halfspaceLe c b) = {x : E | ⟪c, x⟫ < b} := by
  refine subset_antisymm ?_
    (interior_maximal (fun _ (hx : ⟪c, _⟫ < b) ↦ le_of_lt hx)
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const))
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let y : E := x + (ε / (2 * ‖c‖)) • c
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = (ε / (2 * ‖c‖)) • c := add_sub_cancel_left x _
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul : ε / (2 * ‖c‖) * ‖c‖ = ε / 2 := by field_simp [hcnorm.ne']
    linarith
  have hy_le : ⟪c, y⟫ ≤ b := interior_subset (hball hy_ball)
  change ⟪c, x + (ε / (2 * ‖c‖)) • c⟫ ≤ b at hy_le
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hy_le
  have hpos : 0 < ε / (2 * ‖c‖) * ‖c‖ ^ 2 := by positivity
  change ⟪c, x⟫ < b
  linarith

/-- Exact translational signed distance between opposing unit-normal halfspaces:
$\mathrm{sd}(\{x \mid b_1 \le \langle c, x \rangle\}, \{x \mid \langle c, x \rangle \le b_2\})
= b_1 - b_2$. -/
theorem signedDist_halfspaceGe_halfspaceLe {c : E} (hc : ‖c‖ = 1) (b₁ b₂ : ℝ) :
    signedDist (halfspaceGe c b₁) (halfspaceLe c b₂) = b₁ - b₂ := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hb1_mem : b₁ • c ∈ halfspaceGe c b₁ := by
    change b₁ ≤ ⟪c, b₁ • c⟫
    rw [real_inner_smul_right, hcc, mul_one]
  have hb2_mem : b₂ • c ∈ halfspaceLe c b₂ := by
    change ⟪c, b₂ • c⟫ ≤ b₂
    rw [real_inner_smul_right, hcc, mul_one]
  rcases le_or_gt b₂ b₁ with hle | hlt
  · have hsd : setDist (halfspaceGe c b₁) (halfspaceLe c b₂) = b₁ - b₂ := by
      refine le_antisymm ?_ ?_
      · have hle' : setDist (halfspaceGe c b₁) (halfspaceLe c b₂) ≤
            ‖b₁ • c - b₂ • c‖ :=
          csInf_le ⟨0, fun _ ⟨_, _, hp⟩ ↦ hp ▸ norm_nonneg _⟩
            ⟨(b₁ • c, b₂ • c), ⟨hb1_mem, hb2_mem⟩, rfl⟩
        rw [← sub_smul, norm_smul, hc, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hle)] at hle'
        exact hle'
      · refine le_csInf (Nonempty.image _
            (Set.Nonempty.prod ⟨b₁ • c, hb1_mem⟩ ⟨b₂ • c, hb2_mem⟩)) ?_
        rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        change b₁ ≤ ⟪c, x⟫ at hx
        change ⟪c, y⟫ ≤ b₂ at hy
        calc b₁ - b₂ ≤ ⟪c, x⟫ - ⟪c, y⟫ := sub_le_sub hx hy
          _ = ⟪c, x - y⟫ := (inner_sub_right c x y).symm
          _ ≤ ‖c‖ * ‖x - y‖ := real_inner_le_norm c (x - y)
          _ = ‖x - y‖ := by rw [hc, one_mul]
    have hpd : penetrationDepth (halfspaceGe c b₁) (halfspaceLe c b₂) = 0 := by
      have h0_compl : (0 : E) ∈ (interior (halfspaceLe c b₂ - halfspaceGe c b₁))ᶜ := by
        intro h0i
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0i
        have hmem : (ε / 2) • c ∈ Metric.ball (0 : E) ε := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, hc, mul_one,
            Real.norm_of_nonneg (by positivity)]
          linarith
        obtain ⟨y, hy, x, hx, hsub⟩ := interior_subset (hball hmem)
        change ⟪c, y⟫ ≤ b₂ at hy
        change b₁ ≤ ⟪c, x⟫ at hx
        have hval : ⟪c, (ε / 2) • c⟫ = ε / 2 := by rw [real_inner_smul_right, hcc, mul_one]
        rw [← hsub, inner_sub_right] at hval
        linarith
      refine le_antisymm ?_ (penetrationDepth_nonneg _ _)
      have hle' : penetrationDepth (halfspaceGe c b₁) (halfspaceLe c b₂) ≤ ‖(0 : E)‖ :=
        csInf_le ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ norm_nonneg _⟩ ⟨0, h0_compl, rfl⟩
      simpa using hle'
    rw [signedDist_def, hsd, hpd, sub_zero]
  · have hb1_mem_le : b₁ • c ∈ halfspaceLe c b₂ := by
      change ⟪c, b₁ • c⟫ ≤ b₂
      rw [real_inner_smul_right, hcc, mul_one]
      exact hlt.le
    have hsd : setDist (halfspaceGe c b₁) (halfspaceLe c b₂) = 0 :=
      setDist_eq_zero_of_inter_nonempty ⟨b₁ • c, hb1_mem, hb1_mem_le⟩
    have hdiff_eq : halfspaceLe c b₂ - halfspaceGe c b₁ = halfspaceLe c (b₂ - b₁) := by
      ext v
      simp only [mem_sub, halfspaceLe, halfspaceGe, mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, x, hx, rfl⟩
        rw [inner_sub_right]
        linarith
      · intro hv
        refine ⟨v + b₁ • c, ?_, b₁ • c, ?_, add_sub_cancel_right v (b₁ • c)⟩
        · rw [inner_add_right, real_inner_smul_right, hcc, mul_one]; linarith
        · rw [real_inner_smul_right, hcc, mul_one]
    have hpd : penetrationDepth (halfspaceGe c b₁) (halfspaceLe c b₂) = b₂ - b₁ := by
      have hv0_compl : (b₂ - b₁) • c ∈ (interior (halfspaceLe c b₂ - halfspaceGe c b₁))ᶜ := by
        rw [hdiff_eq, interior_halfspaceLe hc0 (b₂ - b₁), mem_compl_iff, mem_ofPred_eq,
          real_inner_smul_right, hcc, mul_one]
        exact lt_irrefl _
      refine le_antisymm ?_ ?_
      · have hle' : penetrationDepth (halfspaceGe c b₁) (halfspaceLe c b₂) ≤ ‖(b₂ - b₁) • c‖ :=
          csInf_le ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ norm_nonneg _⟩ ⟨(b₂ - b₁) • c, hv0_compl, rfl⟩
        rw [norm_smul, hc, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hlt.le)] at hle'
        exact hle'
      · refine le_csInf ⟨‖(b₂ - b₁) • c‖, ⟨(b₂ - b₁) • c, hv0_compl, rfl⟩⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        rw [hdiff_eq, interior_halfspaceLe hc0 (b₂ - b₁), mem_compl_iff, mem_ofPred_eq,
          not_lt] at hv
        calc b₂ - b₁ ≤ ⟪c, v⟫ := hv
          _ ≤ ‖c‖ * ‖v‖ := real_inner_le_norm c v
          _ = ‖v‖ := by rw [hc, one_mul]
    rw [signedDist_def, hsd, hpd, zero_sub, neg_sub]

/-- Universal dual lower bound on `Convex.signedDist` for any unit vector $c$ ($\|c\| = 1$):
$g_D(c) - h_C(c) \le \mathrm{sd}(C, D)$. -/
theorem costFun_sub_supportFun_le_signedDist_of_bdd {C D : Set E} (hCne : C.Nonempty)
    (hDne : D.Nonempty) {c : E} (hc : ‖c‖ = 1)
    (hCbdd : BddAbove ((fun x : E ↦ ⟪x, c⟫) '' C))
    (hDbdd : BddBelow ((fun x : E ↦ ⟪c, x⟫) '' D)) :
    costFun D c - supportFun C c ≤ signedDist C D := by
  by_cases h0 : (0 : E) ∈ interior (D - C)
  · obtain ⟨y₀, hy₀, x₀, hx₀, hsub0⟩ := interior_subset h0
    have hyx : y₀ = x₀ := sub_eq_zero.mp hsub0
    have hsd : setDist C D = 0 := setDist_eq_zero_of_inter_nonempty ⟨x₀, hx₀, hyx ▸ hy₀⟩
    have hg_le_h : costFun D c ≤ supportFun C c := by
      calc costFun D c ≤ ⟪c, y₀⟫ := costFun_le_inner_of_bddBelow hDbdd hy₀
        _ = ⟪x₀, c⟫ := by rw [hyx, real_inner_comm]
        _ ≤ supportFun C c := inner_le_supportFun_of_bddAbove hCbdd hx₀
    let r : ℝ := supportFun C c - costFun D c
    have hr : 0 ≤ r := sub_nonneg.mpr hg_le_h
    have hv_compl : (-r) • c ∈ (interior (D - C))ᶜ := by
      intro hv_int
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ((-r) • c) hv_int
      let w : E := (-r) • c - (ε / 2) • c
      have hw_ball : w ∈ Metric.ball ((-r) • c) ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : w - (-r) • c = -((ε / 2) • c) := sub_sub_cancel_left ((-r) • c) _
        rw [hsub, norm_neg, norm_smul, hc, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
      obtain ⟨y, hy, x, hx, hsub⟩ := interior_subset (hball hw_ball)
      have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
      have hval : ⟪c, w⟫ = -r - ε / 2 := by
        change ⟪c, (-r) • c - (ε / 2) • c⟫ = -r - ε / 2
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hcc]
        ring
      rw [← hsub, inner_sub_right] at hval
      have hcy : costFun D c ≤ ⟪c, y⟫ := costFun_le_inner_of_bddBelow hDbdd hy
      have hxc : ⟪c, x⟫ ≤ supportFun C c := by
        rw [real_inner_comm]
        exact inner_le_supportFun_of_bddAbove hCbdd hx
      have hε2 : 0 < ε / 2 := half_pos hε
      dsimp [r] at hval
      linarith
    have hpd_le : penetrationDepth C D ≤ r := by
      have hle' : penetrationDepth C D ≤ ‖(-r) • c‖ :=
        csInf_le ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ norm_nonneg _⟩ ⟨(-r) • c, hv_compl, rfl⟩
      rwa [norm_smul, norm_neg, hc, mul_one, Real.norm_of_nonneg hr] at hle'
    rw [signedDist_def, hsd, zero_sub]
    dsimp [r] at hpd_le
    linarith
  · have hpd : penetrationDepth C D = 0 := by
      refine le_antisymm ?_ (penetrationDepth_nonneg C D)
      have hle' : penetrationDepth C D ≤ ‖(0 : E)‖ :=
        csInf_le ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ norm_nonneg _⟩ ⟨0, h0, rfl⟩
      simpa using hle'
    have hsd_ge : costFun D c - supportFun C c ≤ setDist C D := by
      refine le_csInf (Nonempty.image _ (hCne.prod hDne)) ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hcy : costFun D c ≤ ⟪c, y⟫ := costFun_le_inner_of_bddBelow hDbdd hy
      have hxc : ⟪c, x⟫ ≤ supportFun C c := by
        rw [real_inner_comm]
        exact inner_le_supportFun_of_bddAbove hCbdd hx
      calc costFun D c - supportFun C c ≤ ⟪c, y⟫ - ⟪c, x⟫ := sub_le_sub hcy hxc
        _ = ⟪c, y - x⟫ := (inner_sub_right c y x).symm
        _ ≤ ‖c‖ * ‖y - x‖ := real_inner_le_norm c (y - x)
        _ = ‖x - y‖ := by rw [hc, one_mul, norm_sub_rev]
    rw [signedDist_def, hpd, sub_zero]
    exact hsd_ge

/-- Universal dual lower bound on `Convex.signedDist` for nonempty bounded sets $C, D$ and any
unit vector $c$ ($\|c\| = 1$): $g_D(c) - h_C(c) \le \mathrm{sd}(C, D)$. -/
theorem costFun_sub_supportFun_le_signedDist {C D : Set E} (hCne : C.Nonempty) (hCbdd : IsBounded C)
    (hDne : D.Nonempty) (hDbdd : IsBounded D) {c : E} (hc : ‖c‖ = 1) :
    costFun D c - supportFun C c ≤ signedDist C D :=
  costFun_sub_supportFun_le_signedDist_of_bdd hCne hDne hc
    (bddAbove_inner_image hCbdd c) (bddBelow_inner_image hDbdd c)

end SignedDist

end Convex
