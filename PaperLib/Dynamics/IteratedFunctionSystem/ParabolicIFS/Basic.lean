module

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parabolic Iterated Function Systems on Compact Intervals

Foundational theory of countable $C^1$ parabolic iterated function systems (PIFSs) on compact
intervals $X = [a, b] \subseteq \mathbb{R}$, following Mauldin–Urbański and Takahasi:
1. **Interval and parabolic IFS axioms**: `PaperLib.Dynamics.IsIntervalIFS`,
   `PaperLib.Dynamics.SatisfiesIntervalOSC`, `PaperLib.Dynamics.IsParabolicIndex`, and
   `PaperLib.Dynamics.IsParabolicIFS`, together with $C^1$ word-map regularity, Lipschitz-1
   contraction on $X$, and finiteness of parabolic indices.
2. **Diameter contraction, coding map, limit set, and unique-coding set**: cylinder diameter
   contraction `PaperLib.Dynamics.tendsto_diam_ifsCell_zero` for arbitrary infinite coding
   sequences, singleton intersection `PaperLib.Dynamics.iInter_ifsCell_eq_singleton`, canonical
   coding map `PaperLib.Dynamics.pifsCodingMap` (satisfying `Dynamics.IsCodingMap` on the limit
   set), limit set `PaperLib.Dynamics.pifsLimitSet` ($\Lambda(\Phi)$), unique-coding set
   `PaperLib.Dynamics.pifsUniqueLimitSet` ($\Lambda'(\Phi)$), countability of
   $\Lambda(\Phi) \setminus \Lambda'(\Phi)$, and equality of Hausdorff dimensions
   $\dim_{\mathrm{H}}(\Lambda'(\Phi)) = \dim_{\mathrm{H}}(\Lambda(\Phi))$.

Local distortion bounds and concrete genuine-carrier witnesses are established in
`PaperLib.Dynamics.IteratedFunctionSystem.ParabolicIFS.Distortion`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.IsIntervalIFS`, `PaperLib.Dynamics.SatisfiesIntervalOSC`,
  `PaperLib.Dynamics.IsParabolicIndex`, `PaperLib.Dynamics.IsParabolicIFS`: countable $C^1$
  interval IFS axioms, open set condition, parabolic indices, and parabolic IFS axioms.
- `PaperLib.Dynamics.pifsCodingMap`, `PaperLib.Dynamics.pifsLimitSet`,
  `PaperLib.Dynamics.pifsUniqueLimitSet`: canonical symbolic coding map, limit set, and
  unique-coding subset.

## Main results

- `PaperLib.Dynamics.isIntervalIFS_iff`, `PaperLib.Dynamics.IsIntervalIFS.lipschitzOnWith_one`,
  `PaperLib.Dynamics.isParabolicIFS_iff`, `PaperLib.Dynamics.IsParabolicIFS.finite_parabolicIndex`:
  logical characterizations, Lipschitz-1 regularity, and finiteness of parabolic indices.
- `PaperLib.Dynamics.tendsto_diam_ifsCell_zero`,
  `PaperLib.Dynamics.iInter_ifsCell_eq_singleton`,
  `PaperLib.Dynamics.isCodingMap_pifsCodingMap`,
  `PaperLib.Dynamics.tendsto_wordMap_seqRestrict_pifsCodingMap`,
  `PaperLib.Dynamics.continuous_pifsCodingMap`: cylinder diameter contraction, singleton
  intersection, and continuity/semiconjugacy of the symbolic coding map.
- `PaperLib.Dynamics.countable_pifsLimitSet_sdiff_unique`,
  `PaperLib.Dynamics.dimH_pifsLimitSet_sdiff_unique`,
  `PaperLib.Dynamics.dimH_pifsUniqueLimitSet`: countability and zero Hausdorff dimension of the
  non-uniquely coded points, and equality $\dim_{\mathrm{H}}(\Lambda'(\Phi)) =
  \dim_{\mathrm{H}}(\Lambda(\Phi))$.

## References

* R. D. Mauldin and M. Urbański, *Parabolic iterated function systems*, Ergodic Theory Dynam.
  Systems **20** (2000), no. 5, 1423–1447, doi:10.1017/S0143385700000778.
* R. D. Mauldin and M. Urbański, *Graph Directed Markov Systems: Geometry and Dynamics of Limit
  Sets*, Cambridge University Press, 2003, doi:10.1017/CBO9780511543050.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, doi:10.1017/CBO9780511623813.
* H. Takahasi, works on parabolic iterated function systems on compact intervals.
-/

public section

open Set Filter Metric MeasureTheory
open scoped NNReal ENNReal Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Section 1: Interval and Parabolic IFS Axioms -/

section Axioms

variable {ι : Type*}

/-- A countable $C^1$ iterated function system `φ : ι → ℝ → ℝ` on a nondegenerate compact interval
`X = Icc a b ⊆ ℝ` with at least two branches. -/
class IsIntervalIFS (φ : ι → ℝ → ℝ) (X : Set ℝ) : Prop where
  /-- The index set `ι` is countable. -/
  countable_index : Countable ι
  /-- The index set `ι` has at least two elements. -/
  nontrivial_index : Nontrivial ι
  /-- The seed set `X` is a nondegenerate compact interval `[a, b]` with `a < b`. -/
  exists_endpoints : ∃ a b : ℝ, a < b ∧ X = Icc a b
  /-- Every branch maps `X` into `X`. -/
  mapsTo_X : ∀ i : ι, MapsTo (φ i) X X
  /-- Every branch extends to a $C^1$ map on an open neighborhood of `X`. -/
  contDiffOn_X : ∀ i : ι, ∃ U : Set ℝ, IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ 1 (φ i) U

/-- Logical characterization of `PaperLib.Dynamics.IsIntervalIFS` as the conjunction of its
axioms. -/
@[grind =]
lemma isIntervalIFS_iff {φ : ι → ℝ → ℝ} {X : Set ℝ} :
    IsIntervalIFS φ X ↔
      Countable ι ∧ Nontrivial ι ∧ (∃ a b : ℝ, a < b ∧ X = Icc a b) ∧
        (∀ i : ι, MapsTo (φ i) X X) ∧
        (∀ i : ι, ∃ U : Set ℝ, IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ 1 (φ i) U) := by
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h1, h2, h3, h4, h5⟩

/-- The interval Open Set Condition: images of `interior X` under distinct branches are pairwise
disjoint. -/
def SatisfiesIntervalOSC (φ : ι → ℝ → ℝ) (X : Set ℝ) : Prop :=
  Pairwise fun i j ↦ Disjoint (φ i '' interior X) (φ j '' interior X)

lemma satisfiesIntervalOSC_def (φ : ι → ℝ → ℝ) (X : Set ℝ) :
    SatisfiesIntervalOSC φ X =
      Pairwise fun i j ↦ Disjoint (φ i '' interior X) (φ j '' interior X) := by rfl

@[simp, grind =]
lemma satisfiesIntervalOSC_iff {φ : ι → ℝ → ℝ} {X : Set ℝ} :
    SatisfiesIntervalOSC φ X ↔
      Pairwise fun i j ↦ Disjoint (φ i '' interior X) (φ j '' interior X) := by rfl

/-- An index `i : ι` is parabolic for `(φ, X)` if `φ i` has a neutral fixed point `x₀ ∈ X` with
`|deriv (φ i) x₀| = 1`. -/
def IsParabolicIndex (φ : ι → ℝ → ℝ) (X : Set ℝ) (i : ι) : Prop :=
  ∃ x₀ ∈ X, φ i x₀ = x₀ ∧ |deriv (φ i) x₀| = 1

lemma isParabolicIndex_def (φ : ι → ℝ → ℝ) (X : Set ℝ) (i : ι) :
    IsParabolicIndex φ X i = (∃ x₀ ∈ X, φ i x₀ = x₀ ∧ |deriv (φ i) x₀| = 1) := by rfl

@[grind =]
lemma isParabolicIndex_iff {φ : ι → ℝ → ℝ} {X : Set ℝ} {i : ι} :
    IsParabolicIndex φ X i ↔ ∃ x₀ ∈ X, φ i x₀ = x₀ ∧ |deriv (φ i) x₀| = 1 := by rfl

/-- A countable $C^1$ parabolic iterated function system on a compact interval `X ⊆ ℝ`: an interval
IFS satisfying the open set condition, non-uniform contraction (`|deriv (φ i) x| ≤ 1` with finitely
many neutral fixed points, each unique for its branch), and bounded distortion away from repeated
parabolic suffixes. -/
class IsParabolicIFS (φ : ι → ℝ → ℝ) (X : Set ℝ) : Prop extends IsIntervalIFS φ X where
  /-- The interval Open Set Condition holds. -/
  osc : SatisfiesIntervalOSC φ X
  /-- Non-expansion of derivatives on `X`: `|deriv (φ i) x| ≤ 1`. -/
  deriv_le_one : ∀ i : ι, ∀ x ∈ X, |deriv (φ i) x| ≤ 1
  /-- Any point of `X` with `|deriv (φ i) x| = 1` is the unique fixed point of `φ i` in `X`. -/
  unique_fixed_of_deriv_eq_one : ∀ i : ι, ∀ x ∈ X, |deriv (φ i) x| = 1 →
    φ i x = x ∧ ∀ y ∈ X, φ i y = y → y = x
  /-- Only finitely many parabolic pairs `(i, x)` exist. -/
  parabolic_finite :
    {p : ι × ℝ | p.2 ∈ X ∧ φ p.1 p.2 = p.2 ∧ |deriv (φ p.1) p.2| = 1}.Finite
  /-- Bounded distortion for prefixes of length `n ≥ 2` not ending in a repeated parabolic index. -/
  bounded_distortion : ∃ C ≥ 1, ∀ (ω : ℕ → ι) (n : ℕ), 2 ≤ n →
    (¬ IsParabolicIndex φ X (ω (n - 1)) ∨ ω (n - 2) ≠ ω (n - 1)) →
    ∀ x ∈ X, ∀ y ∈ X,
      |deriv (wordMap φ (seqRestrict ω n)) x| ≤ C * |deriv (wordMap φ (seqRestrict ω n)) y|

/-- Logical characterization of `PaperLib.Dynamics.IsParabolicIFS` as the conjunction of its
axioms. -/
@[grind =]
lemma isParabolicIFS_iff {φ : ι → ℝ → ℝ} {X : Set ℝ} :
    IsParabolicIFS φ X ↔
      IsIntervalIFS φ X ∧ SatisfiesIntervalOSC φ X ∧
        (∀ i : ι, ∀ x ∈ X, |deriv (φ i) x| ≤ 1) ∧
        (∀ i : ι, ∀ x ∈ X, |deriv (φ i) x| = 1 → φ i x = x ∧ ∀ y ∈ X, φ i y = y → y = x) ∧
        {p : ι × ℝ | p.2 ∈ X ∧ φ p.1 p.2 = p.2 ∧ |deriv (φ p.1) p.2| = 1}.Finite ∧
        (∃ C ≥ 1, ∀ (ω : ℕ → ι) (n : ℕ), 2 ≤ n →
          (¬ IsParabolicIndex φ X (ω (n - 1)) ∨ ω (n - 2) ≠ ω (n - 1)) →
          ∀ x ∈ X, ∀ y ∈ X,
            |deriv (wordMap φ (seqRestrict ω n)) x| ≤
              C * |deriv (wordMap φ (seqRestrict ω n)) y|) := by
  constructor
  · intro h
    exact ⟨h.toIsIntervalIFS, h.osc, h.deriv_le_one, h.unique_fixed_of_deriv_eq_one,
      h.parabolic_finite, h.bounded_distortion⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact @IsParabolicIFS.mk _ _ _ h1 h2 h3 h4 h5 h6

end Axioms

/-! ### Section 2: Basic Regularity, Lipschitz Bounds, and Word Maps -/

section IntervalRegularity

variable {ι : Type*} {φ : ι → ℝ → ℝ} {X : Set ℝ}

/-- The seed interval `X` of an interval IFS is compact. -/
lemma IsIntervalIFS.isCompact_X (h : IsIntervalIFS φ X) : IsCompact X := by
  obtain ⟨_, _, _, rfl⟩ := h.exists_endpoints; exact isCompact_Icc

/-- The seed interval `X` of an interval IFS is convex. -/
lemma IsIntervalIFS.convex_X (h : IsIntervalIFS φ X) : Convex ℝ X := by
  obtain ⟨_, _, _, rfl⟩ := h.exists_endpoints; exact convex_Icc _ _

/-- The seed interval `X` of an interval IFS is nonempty. -/
lemma IsIntervalIFS.nonempty_X (h : IsIntervalIFS φ X) : X.Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := h.exists_endpoints; exact ⟨a, left_mem_Icc.mpr hab.le⟩

/-- Every branch of an interval IFS is differentiable at every point of `X`. -/
lemma IsIntervalIFS.differentiableAt_X (h : IsIntervalIFS φ X) (i : ι) {x : ℝ} (hx : x ∈ X) :
    DifferentiableAt ℝ (φ i) x := by
  obtain ⟨U, hU, hXU, hcd⟩ := h.contDiffOn_X i
  exact (hcd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hXU hx))

/-- Every branch of an interval IFS is continuous on `X`. -/
lemma IsIntervalIFS.continuousOn_X (h : IsIntervalIFS φ X) (i : ι) : ContinuousOn (φ i) X := by
  obtain ⟨_, _, hXU, hcd⟩ := h.contDiffOn_X i; exact hcd.continuousOn.mono hXU

/-- The derivative of every branch of an interval IFS is continuous on `X`. -/
lemma IsIntervalIFS.continuousOn_deriv_X (h : IsIntervalIFS φ X) (i : ι) :
    ContinuousOn (deriv (φ i)) X := by
  obtain ⟨U, hU, hXU, hcd⟩ := h.contDiffOn_X i
  exact (hcd.continuousOn_deriv_of_isOpen hU le_rfl).mono hXU

/-- Every finite word map of an interval IFS preserves `X`. -/
lemma IsIntervalIFS.wordMap_mapsTo_X (h : IsIntervalIFS φ X) (w : Word ι) :
    MapsTo (wordMap φ w) X X := by
  induction w with
  | nil => exact mapsTo_id X
  | cons i _ ih => rw [wordMap_cons]; exact (h.mapsTo_X i).comp ih

/-- Every finite word map of an interval IFS is $C^1$ on an open neighborhood of `X`. -/
theorem IsIntervalIFS.wordMap_contDiffOn_X (h : IsIntervalIFS φ X) (w : Word ι) :
    ∃ U : Set ℝ, IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ 1 (wordMap φ w) U := by
  induction w with
  | nil => exact ⟨univ, isOpen_univ, subset_univ X, contDiffOn_id⟩
  | cons i u ih =>
      obtain ⟨U_u, hUu, hXUu, hcd_u⟩ := ih
      obtain ⟨U_i, hUi, hXUi, hcd_i⟩ := h.contDiffOn_X i
      refine ⟨U_u ∩ wordMap φ u ⁻¹' U_i, ?_,
        fun x hx ↦ ⟨hXUu hx, hXUi (h.wordMap_mapsTo_X u hx)⟩, ?_⟩
      · exact isOpen_iff_mem_nhds.mpr fun x ⟨hxU, hxf⟩ ↦
          Filter.inter_mem (hUu.mem_nhds hxU)
            ((hcd_u.continuousOn.continuousAt (hUu.mem_nhds hxU)).preimage_mem_nhds
              (hUi.mem_nhds hxf))
      · rw [wordMap_cons]
        exact hcd_i.comp (hcd_u.mono inter_subset_left) inter_subset_right

/-- Every finite word map of an interval IFS is continuous on `X`. -/
lemma IsIntervalIFS.wordMap_continuousOn_X (h : IsIntervalIFS φ X) (w : Word ι) :
    ContinuousOn (wordMap φ w) X := by
  obtain ⟨_, _, hXU, hcd⟩ := h.wordMap_contDiffOn_X w; exact hcd.continuousOn.mono hXU

/-- Every finite word cell `ifsCell φ X w` of an interval IFS is compact. -/
lemma IsIntervalIFS.isCompact_ifsCell (h : IsIntervalIFS φ X) (w : Word ι) :
    IsCompact (ifsCell φ X w) := by
  rw [ifsCell_def]; exact h.isCompact_X.image_of_continuousOn (h.wordMap_continuousOn_X w)

/-- Mean-value upper bound on convex subsets of `ℝ`: if `|deriv f x| ≤ C` on a convex set `s`,
then `|f x - f y| ≤ C * |x - y|` for all `x, y ∈ s`. -/
lemma abs_sub_image_le_of_abs_deriv_le {f : ℝ → ℝ} {s : Set ℝ} {C : ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hd : ∀ x ∈ s, |deriv f x| ≤ C) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ C * |x - y| := by
  have hlt : ∀ {u v : ℝ}, u ∈ s → v ∈ s → u < v → |f v - f u| ≤ C * (v - u) := by
    intro u v hu hv huv
    have hsub : Icc u v ⊆ s := hs.ordConnected.out hu hv
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f huv
      (fun z hz ↦ (hf z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hf z (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
    have hslope : f v - f u = deriv f c * (v - u) := by
      rw [hce, div_mul_cancel₀ _ (sub_pos.mpr huv).ne']
    rw [hslope, abs_mul, abs_of_pos (sub_pos.mpr huv)]
    exact mul_le_mul_of_nonneg_right (hd c (hsub (Ioo_subset_Icc_self hc))) (sub_pos.mpr huv).le
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm (f x), abs_sub_comm x, abs_of_pos (sub_pos.mpr hxy)]
    exact hlt hx hy hxy
  · simp
  · rw [abs_of_pos (sub_pos.mpr hyx)]; exact hlt hy hx hyx

/-- If a branch `φ i` of an interval IFS satisfies `|deriv (φ i) x| ≤ 1` on `X`, then `φ i` is
`1`-Lipschitz on `X`. -/
theorem IsIntervalIFS.lipschitzOnWith_one (h : IsIntervalIFS φ X) {i : ι}
    (hderiv : ∀ x ∈ X, |deriv (φ i) x| ≤ 1) : LipschitzOnWith 1 (φ i) X :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [Real.dist_eq] using
      abs_sub_image_le_of_abs_deriv_le h.convex_X (fun z hz ↦ h.differentiableAt_X i hz)
        hderiv hx hy

/-- Every finite word map of a parabolic IFS is `1`-Lipschitz on `X`. -/
lemma IsParabolicIFS.lipschitzOnWith_one_wordMap (h : IsParabolicIFS φ X) (w : Word ι) :
    LipschitzOnWith 1 (wordMap φ w) X := by
  induction w with
  | nil => rw [wordMap_nil]; exact LipschitzWith.id.lipschitzOnWith
  | cons i u ih =>
      rw [wordMap_cons]
      simpa using (h.toIsIntervalIFS.lipschitzOnWith_one (h.deriv_le_one i)).comp ih
        (h.wordMap_mapsTo_X u)

/-- Every parabolic IFS has only finitely many parabolic indices. -/
lemma IsParabolicIFS.finite_parabolicIndex (h : IsParabolicIFS φ X) :
    {i : ι | IsParabolicIndex φ X i}.Finite := by
  refine (h.parabolic_finite.image Prod.fst).subset ?_
  rintro i ⟨x₀, hx₀, hfix, hder⟩
  exact ⟨(i, x₀), ⟨hx₀, hfix, hder⟩, rfl⟩

/-- At any non-parabolic index `i`, every point of `X` has `|deriv (φ i) x| < 1`. -/
lemma IsParabolicIFS.deriv_lt_one_of_not_parabolic (h : IsParabolicIFS φ X) {i : ι}
    (hi : ¬ IsParabolicIndex φ X i) {x : ℝ} (hx : x ∈ X) : |deriv (φ i) x| < 1 := by
  refine lt_of_le_of_ne (h.deriv_le_one i x hx) fun heq ↦ hi ?_
  exact ⟨x, hx, (h.unique_fixed_of_deriv_eq_one i x hx heq).1, heq⟩

/-- At a parabolic index `i` with neutral fixed point `x₀ ∈ X`, every other point `y ∈ X` has
`|deriv (φ i) y| < 1`. -/
lemma IsParabolicIFS.deriv_lt_one_of_ne_fixed (h : IsParabolicIFS φ X) {i : ι} {x₀ y : ℝ}
    (hx₀ : x₀ ∈ X) (hder₀ : |deriv (φ i) x₀| = 1) (hy : y ∈ X) (hne : y ≠ x₀) :
    |deriv (φ i) y| < 1 := by
  refine lt_of_le_of_ne (h.deriv_le_one i y hy) fun heq ↦ hne ?_
  exact (h.unique_fixed_of_deriv_eq_one i x₀ hx₀ hder₀).2 y hy
    (h.unique_fixed_of_deriv_eq_one i y hy heq).1

end IntervalRegularity

/-! ### Section 3: Diameter Contraction, Coding Map, Limit Set, and Unique-Coding Set -/

section CodingAndLimitSet

variable {ι : Type*} {φ : ι → ℝ → ℝ} {X : Set ℝ}

private lemma wordMap_replicate (φ : ι → ℝ → ℝ) (i : ι) (m : ℕ) :
    wordMap φ (List.replicate m i) = (φ i)^[m] := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, wordMap_cons, ih, Function.iterate_succ']

private lemma diam_image_le_of_lipschitzOnWith_one {f : ℝ → ℝ} {s t : Set ℝ}
    (hf : LipschitzOnWith 1 f s) (hts : t ⊆ s) (ht : Bornology.IsBounded t) :
    diam (f '' t) ≤ diam t := by
  refine diam_le_of_forall_dist_le diam_nonneg ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h1 := hf.dist_le_mul x (hts hx) y (hts hy)
  simp only [NNReal.coe_one, one_mul] at h1
  exact h1.trans (dist_le_diam_of_mem ht hx hy)

private lemma tendsto_diam_iterate_zero (h : IsParabolicIFS φ X) (i : ι) :
    Tendsto (fun m : ℕ ↦ diam ((φ i)^[m] '' X)) atTop (𝓝 0) := by
  have hX_comp : IsCompact X := h.isCompact_X
  have hX_ne : X.Nonempty := h.nonempty_X
  have hmaps : ∀ m, MapsTo (φ i)^[m] X X := fun m ↦ (h.mapsTo_X i).iterate m
  have hcont : ∀ m, ContinuousOn (φ i)^[m] X := fun m ↦ by
    induction m with
    | zero => exact continuousOn_id
    | succ m ih => rw [Function.iterate_succ']; exact (h.continuousOn_X i).comp ih (hmaps m)
  by_cases hpar : IsParabolicIndex φ X i
  · obtain ⟨x₀, hx₀, hfix₀, hder₀⟩ := hpar
    have hstrict : ∀ y ∈ X, y ≠ x₀ → |φ i y - x₀| < |y - x₀| := by
      intro y hy hne
      have hsub : ∀ {u v : ℝ}, u ∈ X → v ∈ X → u < v → u = x₀ ∨ v = x₀ →
          |φ i v - φ i u| < v - u := by
        intro u v hu hv huv hEnd
        have hIcc : Icc u v ⊆ X := h.convex_X.ordConnected.out hu hv
        obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (φ i) huv
          (fun z hz ↦ (h.differentiableAt_X i (hIcc hz)).continuousAt.continuousWithinAt)
          (fun z hz ↦
            (h.differentiableAt_X i (hIcc (Ioo_subset_Icc_self hz))).differentiableWithinAt)
        have hcne : c ≠ x₀ := by rcases hEnd with rfl | rfl <;> linarith [hc.1, hc.2]
        have hslope : φ i v - φ i u = deriv (φ i) c * (v - u) := by
          rw [hce, div_mul_cancel₀ _ (sub_pos.mpr huv).ne']
        rw [hslope, abs_mul, abs_of_pos (sub_pos.mpr huv)]
        exact mul_lt_of_lt_one_left (sub_pos.mpr huv)
          (h.deriv_lt_one_of_ne_fixed hx₀ hder₀ (hIcc (Ioo_subset_Icc_self hc)) hcne)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hsub hy hx₀ hlt (Or.inr rfl)
        rw [hfix₀, abs_sub_comm] at h1
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        exact h1
      · have h1 := hsub hx₀ hy hgt (Or.inl rfl)
        rw [hfix₀] at h1
        rw [abs_of_pos (sub_pos.mpr hgt)]
        exact h1
    let K : ℕ → Set ℝ := fun m ↦ (φ i)^[m] '' X
    have hK_comp : ∀ m, IsCompact (K m) := fun m ↦ hX_comp.image_of_continuousOn (hcont m)
    have hK_anti : Antitone K := antitone_nat_of_succ_le fun m ↦ by
      dsimp only [K]; rw [Function.iterate_succ, image_comp]
      exact image_mono (h.mapsTo_X i).image_subset
    let L : Set ℝ := ⋂ m : ℕ, K m
    have hL_sub_X : L ⊆ X := (iInter_subset K 0).trans (by simp [K])
    have hL_comp : IsCompact L :=
      hX_comp.of_isClosed_subset (isClosed_iInter fun m ↦ (hK_comp m).isClosed) hL_sub_X
    have hx₀_L : x₀ ∈ L := mem_iInter.mpr fun m ↦ ⟨x₀, hx₀, Function.iterate_fixed hfix₀ m⟩
    have hL_surj : L ⊆ φ i '' L := by
      intro z hz
      have hseq_ne : ∀ m, (K m ∩ (X ∩ φ i ⁻¹' {z})).Nonempty := fun m ↦ by
        obtain ⟨y, hy, hyz⟩ := mem_iInter.mp hz (m + 1)
        refine ⟨(φ i)^[m] y, ⟨y, hy, rfl⟩, hmaps m hy, ?_⟩
        simpa [Function.iterate_succ_apply'] using hyz
      have hseq_comp : ∀ m, IsCompact (K m ∩ (X ∩ φ i ⁻¹' {z})) := fun m ↦ by
        have hcl : IsClosed (X ∩ φ i ⁻¹' {z}) :=
          (h.continuousOn_X i).preimage_isClosed_of_isClosed hX_comp.isClosed isClosed_singleton
        exact (hK_comp m).inter_right hcl
      obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun m ↦ K m ∩ (X ∩ φ i ⁻¹' {z}))
        (fun m ↦ inter_subset_inter_left _ (hK_anti (Nat.le_succ m)))
        hseq_ne (hseq_comp 0) (fun m ↦ (hseq_comp m).isClosed)
      exact ⟨y, mem_iInter.mpr fun m ↦ (mem_iInter.mp hy m).1, (mem_iInter.mp hy 0).2.2⟩
    have hL_eq : L = {x₀} := by
      obtain ⟨z, hzL, hzmax⟩ := hL_comp.exists_isMaxOn ⟨x₀, hx₀_L⟩
        (continuous_id.sub continuous_const).abs.continuousOn
      have hz0 : z = x₀ := by
        by_contra hzne
        obtain ⟨y, hyL, hyz⟩ := hL_surj hzL
        have hyne : y ≠ x₀ := fun h0 ↦ hzne (by rw [← hyz, h0, hfix₀])
        have hlt : |z - x₀| < |y - x₀| := hyz ▸ hstrict y (hL_sub_X hyL) hyne
        exact hlt.not_ge (hzmax hyL)
      refine Subset.antisymm (fun w hw ↦ mem_singleton_iff.mpr ?_) (singleton_subset_iff.mpr hx₀_L)
      have hw0 : |w - x₀| ≤ 0 := by simpa [hz0] using hzmax hw
      have hw_eq : w - x₀ = 0 := le_antisymm (abs_le.mp hw0).2 (by linarith [(abs_le.mp hw0).1])
      linarith
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hfin : ∃ N : ℕ, K N ⊆ ball x₀ (ε / 4) := by
      by_contra hnot; push Not at hnot
      have hne' : ∀ m, (K m \ ball x₀ (ε / 4)).Nonempty := fun m ↦ not_subset.mp (hnot m)
      obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun m ↦ K m \ ball x₀ (ε / 4))
        (fun m ↦ sdiff_subset_sdiff_left (hK_anti (Nat.le_succ m)))
        hne' ((hK_comp 0).diff isOpen_ball)
        (fun m ↦ ((hK_comp m).diff isOpen_ball).isClosed)
      have hyL : y ∈ L := mem_iInter.mpr fun m ↦ (mem_iInter.mp hy m).1
      rw [hL_eq, mem_singleton_iff] at hyL
      exact (mem_iInter.mp hy 0).2 (hyL ▸ mem_ball_self (by linarith))
    obtain ⟨N, hN⟩ := hfin
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
    refine (diam_mono (hK_anti hm) (hK_comp N).isBounded).trans_lt ?_
    have hdiam_le : diam (K N) ≤ ε / 2 :=
      diam_le_of_forall_dist_le (half_pos hε).le fun u hu v hv ↦ by
        have hdu := mem_ball.mp (hN hu)
        have hdv := mem_ball.mp (hN hv)
        rw [dist_comm] at hdv
        linarith [dist_triangle u x₀ v]
    linarith
  · obtain ⟨x₁, hx₁, hx₁_max⟩ := hX_comp.exists_isMaxOn hX_ne (h.continuousOn_deriv_X i).abs
    let r : ℝ := |deriv (φ i) x₁|
    have hr0 : 0 ≤ r := abs_nonneg _
    have hr1 : r < 1 := h.deriv_lt_one_of_not_parabolic hpar hx₁
    have hlip : LipschitzOnWith (Real.toNNReal r) (φ i) X :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [Real.coe_toNNReal _ hr0, Real.dist_eq, Real.dist_eq]
        exact abs_sub_image_le_of_abs_deriv_le h.convex_X (fun z hz ↦ h.differentiableAt_X i hz)
          (fun z hz ↦ hx₁_max hz) hx hy
    have hlip_m : ∀ m : ℕ, LipschitzOnWith ((Real.toNNReal r) ^ m) ((φ i)^[m]) X := fun m ↦ by
      induction m with
      | zero => simpa using LipschitzWith.id.lipschitzOnWith
      | succ m ih => rw [Function.iterate_succ', pow_succ']; exact hlip.comp ih (hmaps m)
    have hbound : ∀ m : ℕ, diam ((φ i)^[m] '' X) ≤ r ^ m * diam X := fun m ↦
      diam_le_of_forall_dist_le (mul_nonneg (pow_nonneg hr0 m) diam_nonneg) fun _ hx _ hy ↦ by
        rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
        have h1 := (hlip_m m).dist_le_mul u hu v hv
        rw [NNReal.coe_pow, Real.coe_toNNReal _ hr0] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hX_comp.isBounded hu hv)
          (pow_nonneg hr0 m))
    have htend : Tendsto (fun m : ℕ ↦ r ^ m * diam X) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (diam X)
    exact squeeze_zero (fun _ ↦ diam_nonneg) hbound htend

private lemma image_Icc_subset_closure_image_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) : f '' Icc a b ⊆ closure (f '' Ioo a b) := by
  rw [← closure_Ioo hab.ne]
  exact (closure_Ioo hab.ne ▸ hf).image_closure

/-- Under the interval open set condition, at most finitely many branches have image diameter at
least `ε > 0`. -/
lemma IsParabolicIFS.finite_diam_image_ge (h : IsParabolicIFS φ X) {ε : ℝ} (hε : 0 < ε) :
    {i : ι | ε ≤ diam (φ i '' X)}.Finite := by
  obtain ⟨a, b, hab, rfl⟩ := h.exists_endpoints
  let u : ι → ℝ := fun i ↦ sInf (φ i '' Ioo a b)
  let v : ι → ℝ := fun i ↦ sSup (φ i '' Ioo a b)
  have hS_ne : ∀ i, (φ i '' Ioo a b).Nonempty := fun i ↦
    ⟨φ i ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hS_sub : ∀ i, φ i '' Ioo a b ⊆ Icc a b := fun i ↦
    (image_mono Ioo_subset_Icc_self).trans (h.mapsTo_X i).image_subset
  have hS_bddB : ∀ i, BddBelow (φ i '' Ioo a b) := fun i ↦ ⟨a, fun _ hy ↦ (hS_sub i hy).1⟩
  have hS_bddA : ∀ i, BddAbove (φ i '' Ioo a b) := fun i ↦ ⟨b, fun _ hy ↦ (hS_sub i hy).2⟩
  have hIoo_sub : ∀ i, Ioo (u i) (v i) ⊆ φ i '' Ioo a b := fun i t ht ↦ by
    obtain ⟨y₁, hy₁, hy₁t⟩ := exists_lt_of_csInf_lt (hS_ne i) ht.1
    obtain ⟨y₂, hy₂, hty₂⟩ := exists_lt_of_lt_csSup (hS_ne i) ht.2
    have hconn : IsPreconnected (φ i '' Ioo a b) :=
      isPreconnected_Ioo.image (φ i) ((h.continuousOn_X i).mono Ioo_subset_Icc_self)
    exact hconn.ordConnected.out hy₁ hy₂ ⟨hy₁t.le, hty₂.le⟩
  have hdiam_le : ∀ i, diam (φ i '' Icc a b) ≤ v i - u i := fun i ↦ by
    have huv : u i ≤ v i := csInf_le_csSup (hS_ne i) (hS_bddB i) (hS_bddA i)
    have hcl_sub : φ i '' Icc a b ⊆ Icc (u i) (v i) :=
      (image_Icc_subset_closure_image_Ioo hab (h.continuousOn_X i)).trans
        (isClosed_Icc.closure_subset_iff.mpr fun y hy ↦
          ⟨csInf_le (hS_bddB i) hy, le_csSup (hS_bddA i) hy⟩)
    exact (diam_mono hcl_sub (isCompact_Icc.isBounded)).trans (by rw [Real.diam_Icc huv])
  have hsum_le : ∀ F : Finset ι, ∑ i ∈ F, diam (φ i '' Icc a b) ≤ b - a := fun F ↦ by
    have hle1 : ∑ i ∈ F, diam (φ i '' Icc a b) ≤ ∑ i ∈ F, (v i - u i) :=
      Finset.sum_le_sum fun i _ ↦ hdiam_le i
    have huv : ∀ i, 0 ≤ v i - u i := fun i ↦
      sub_nonneg.mpr (csInf_le_csSup (hS_ne i) (hS_bddB i) (hS_bddA i))
    have hvol : ∑ i ∈ F, ENNReal.ofReal (v i - u i) ≤ ENNReal.ofReal (b - a) := by
      calc ∑ i ∈ F, ENNReal.ofReal (v i - u i)
          = ∑ i ∈ F, volume (Ioo (u i) (v i)) :=
              Finset.sum_congr rfl fun i _ ↦ Real.volume_Ioo.symm
        _ = volume (⋃ i ∈ F, Ioo (u i) (v i)) := by
              rw [measure_biUnion_finset]
              · intro i _ j _ hij
                have hosc_ij : Disjoint (φ i '' Ioo a b) (φ j '' Ioo a b) := by
                  simpa [interior_Icc] using h.osc hij
                exact hosc_ij.mono (hIoo_sub i) (hIoo_sub j)
              · intro _ _; exact measurableSet_Ioo
        _ ≤ volume (Icc a b) :=
              measure_mono (iUnion₂_subset fun i _ ↦ (hIoo_sub i).trans (hS_sub i))
        _ = ENNReal.ofReal (b - a) := Real.volume_Icc
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ huv i] at hvol
    exact hle1.trans ((ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab.le)).mp hvol)
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
  obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have h1 : (F.card : ℝ) * ε ≤ ∑ i ∈ F, diam (φ i '' Icc a b) := by
    calc (F.card : ℝ) * ε = ∑ _i ∈ F, ε := by simp
      _ ≤ ∑ i ∈ F, diam (φ i '' Icc a b) := Finset.sum_le_sum fun i hi ↦ hF_sub hi
  have h2 := h1.trans (hsum_le F)
  rw [hF_card] at h2
  linarith [(div_lt_iff₀ hε).mp hN]

/-- For distinct branches `i ≠ j` of a parabolic IFS, if `φ i` has a neutral fixed point `x₀ ∈ X`,
then either `φ j '' X` has diameter `0` or `x₀ ∉ φ j '' X`. -/
lemma IsParabolicIFS.diam_zero_or_parabolic_notMem_image (h : IsParabolicIFS φ X) {i j : ι}
    (hij : i ≠ j) {x₀ : ℝ} (hx₀ : x₀ ∈ X) (hfix : φ i x₀ = x₀) (hder : |deriv (φ i) x₀| = 1) :
    diam (φ j '' X) = 0 ∨ x₀ ∉ φ j '' X := by
  obtain ⟨a, b, hab, rfl⟩ := h.exists_endpoints
  have hdisj : Disjoint (φ i '' Ioo a b) (φ j '' Ioo a b) := by
    simpa [interior_Icc] using h.osc hij
  obtain ⟨U, hU, hXU, hcd⟩ := h.contDiffOn_X i
  have hcont_d : ContinuousAt (deriv (φ i)) x₀ :=
    (hcd.continuousOn_deriv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds (hXU hx₀))
  have hS_conn : IsPreconnected (φ j '' Ioo a b) :=
    isPreconnected_Ioo.image (φ j) ((h.continuousOn_X j).mono Ioo_subset_Icc_self)
  have hcl_ge : ∀ {c : ℝ}, φ j '' Ioo a b ⊆ Ici c → φ j '' Icc a b ⊆ Ici c := fun hsub ↦
    (image_Icc_subset_closure_image_Ioo hab (h.continuousOn_X j)).trans
      (isClosed_Ici.closure_subset_iff.mpr hsub)
  have hcl_le : ∀ {c : ℝ}, φ j '' Ioo a b ⊆ Iic c → φ j '' Icc a b ⊆ Iic c := fun hsub ↦
    (image_Icc_subset_closure_image_Ioo hab (h.continuousOn_X j)).trans
      (isClosed_Iic.closure_subset_iff.mpr hsub)
  have hS_sub_X : φ j '' Ioo a b ⊆ Icc a b :=
    (image_mono Ioo_subset_Icc_self).trans (h.mapsTo_X j).image_subset
  rcases eq_or_lt_of_le hx₀.1 with hxa | hxa
  · subst a
    have hd1 : deriv (φ i) x₀ = 1 := by
      rcases eq_or_eq_neg_of_abs_eq hder with h1 | hm1
      · exact h1
      · exfalso
        have hev := hcont_d.eventually (Iio_mem_nhds (by linarith : deriv (φ i) x₀ < 0))
        obtain ⟨δ, hδ, hball⟩ :=
          Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds (hXU hx₀)) hev)
        let t : ℝ := min b (x₀ + δ / 2)
        have hxt : x₀ < t := lt_min hab (by linarith)
        have htIcc : Icc x₀ t ⊆ Icc x₀ b := Icc_subset_Icc_right (min_le_left _ _)
        obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (φ i) hxt
          (fun z hz ↦ (h.differentiableAt_X i (htIcc hz)).continuousAt.continuousWithinAt)
          (fun z hz ↦
            (h.differentiableAt_X i (htIcc (Ioo_subset_Icc_self hz))).differentiableWithinAt)
        have hcb : c ∈ ball x₀ δ := by
          rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
          linarith [hc.2, min_le_right b (x₀ + δ / 2)]
        have hdc : deriv (φ i) c < 0 := (hball hcb).2
        have hslope : φ i t - φ i x₀ = deriv (φ i) c * (t - x₀) := by
          rw [hce, div_mul_cancel₀ _ (sub_pos.mpr hxt).ne']
        rw [hfix] at hslope
        have hft : φ i t < x₀ := by nlinarith [sub_pos.mpr hxt]
        linarith [(h.mapsTo_X i (htIcc (right_mem_Icc.mpr hxt.le))).1]
    have hev := hcont_d.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < deriv (φ i) x₀))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds (hXU hx₀)) hev)
    let c : ℝ := min ((x₀ + b) / 2) (x₀ + δ / 2)
    have hxc : x₀ < c := lt_min (by linarith) (by linarith)
    have hcb : c < b := (min_le_left _ _).trans_lt (by linarith)
    have hmono : StrictMonoOn (φ i) (Icc x₀ c) := strictMonoOn_of_deriv_pos (convex_Icc x₀ c)
      ((h.continuousOn_X i).mono (Icc_subset_Icc_right hcb.le)) fun z hz ↦ by
        rw [interior_Icc] at hz
        have hzb : z ∈ ball x₀ δ := by
          rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
          linarith [hz.2, min_le_right ((x₀ + b) / 2) (x₀ + δ / 2)]
        have hgt : (1 / 2 : ℝ) < deriv (φ i) z := (hball hzb).2
        linarith
    have hfc : x₀ < φ i c := hfix ▸ hmono (left_mem_Icc.mpr hxc.le) (right_mem_Icc.mpr hxc.le) hxc
    have hIoo_in : Ioo x₀ (φ i c) ⊆ φ i '' Ioo x₀ b := fun y hy ↦ by
      have hy' : y ∈ Icc (φ i x₀) (φ i c) := ⟨hfix.symm ▸ hy.1.le, hy.2.le⟩
      obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc hxc.le
        ((h.continuousOn_X i).mono (Icc_subset_Icc_right hcb.le)) hy'
      have hzx : x₀ < z := lt_of_le_of_ne hz.1 fun h0 ↦ hy.1.ne (by rw [← hzy, ← h0, hfix])
      exact ⟨z, ⟨hzx, hz.2.trans_lt hcb⟩, hzy⟩
    by_cases hgt : ∃ y ∈ φ j '' Ioo x₀ b, x₀ < y
    · right
      have hsub : φ j '' Ioo x₀ b ⊆ Ici (φ i c) := by
        intro w hw
        refine le_of_not_gt fun hlt ↦ ?_
        obtain ⟨y, hy, hxy⟩ := hgt
        have hyge : φ i c ≤ y := le_of_not_gt fun hylt ↦
          disjoint_left.mp hdisj (hIoo_in ⟨hxy, hylt⟩) hy
        rcases eq_or_lt_of_le (hS_sub_X hw).1 with hwx | hwx
        · have hmid : (x₀ + φ i c) / 2 ∈ φ j '' Ioo x₀ b :=
            hS_conn.ordConnected.out hw hy ⟨by linarith, by linarith⟩
          exact disjoint_left.mp hdisj (hIoo_in ⟨by linarith, by linarith⟩) hmid
        · exact disjoint_left.mp hdisj (hIoo_in ⟨hwx, hlt⟩) hw
      intro hx_mem
      have hge : φ i c ≤ x₀ := hcl_ge hsub hx_mem
      linarith
    · left; push Not at hgt
      have hconst : φ j '' Icc x₀ b ⊆ {x₀} := fun w hw ↦ by
        have h1 : w ≤ x₀ := hcl_le hgt hw
        rcases hw with ⟨z, hz, rfl⟩
        exact mem_singleton_iff.mpr (le_antisymm h1 (h.mapsTo_X j hz).1)
      exact le_antisymm ((diam_mono hconst isCompact_singleton.isBounded).trans (by simp))
        diam_nonneg
  · rcases eq_or_lt_of_le hx₀.2 with hxb | hxb
    · subst b
      have hd1 : deriv (φ i) x₀ = 1 := by
        rcases eq_or_eq_neg_of_abs_eq hder with h1 | hm1
        · exact h1
        · exfalso
          have hev := hcont_d.eventually (Iio_mem_nhds (by linarith : deriv (φ i) x₀ < 0))
          obtain ⟨δ, hδ, hball⟩ :=
            Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds (hXU hx₀)) hev)
          let t : ℝ := max a (x₀ - δ / 2)
          have htx : t < x₀ := max_lt hab (by linarith)
          have htIcc : Icc t x₀ ⊆ Icc a x₀ := Icc_subset_Icc_left (le_max_left _ _)
          obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (φ i) htx
            (fun z hz ↦ (h.differentiableAt_X i (htIcc hz)).continuousAt.continuousWithinAt)
            (fun z hz ↦
              (h.differentiableAt_X i (htIcc (Ioo_subset_Icc_self hz))).differentiableWithinAt)
          have hcb : c ∈ ball x₀ δ := by
            rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hc.2)]
            linarith [hc.1, le_max_right a (x₀ - δ / 2)]
          have hdc : deriv (φ i) c < 0 := (hball hcb).2
          have hslope : φ i x₀ - φ i t = deriv (φ i) c * (x₀ - t) := by
            rw [hce, div_mul_cancel₀ _ (sub_pos.mpr htx).ne']
          rw [hfix] at hslope
          have hft : x₀ < φ i t := by nlinarith [sub_pos.mpr htx]
          linarith [(h.mapsTo_X i (htIcc (left_mem_Icc.mpr htx.le))).2]
      have hev := hcont_d.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < deriv (φ i) x₀))
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds (hXU hx₀)) hev)
      let c : ℝ := max ((a + x₀) / 2) (x₀ - δ / 2)
      have hcx : c < x₀ := max_lt (by linarith) (by linarith)
      have hac : a < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hmono : StrictMonoOn (φ i) (Icc c x₀) := strictMonoOn_of_deriv_pos (convex_Icc c x₀)
        ((h.continuousOn_X i).mono (Icc_subset_Icc_left hac.le)) fun z hz ↦ by
          rw [interior_Icc] at hz
          have hzb : z ∈ ball x₀ δ := by
            rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hz.2)]
            linarith [hz.1, le_max_right ((a + x₀) / 2) (x₀ - δ / 2)]
          have hgt : (1 / 2 : ℝ) < deriv (φ i) z := (hball hzb).2
          linarith
      have hfc : φ i c < x₀ := hfix ▸ hmono (left_mem_Icc.mpr hcx.le) (right_mem_Icc.mpr hcx.le) hcx
      have hIoo_in : Ioo (φ i c) x₀ ⊆ φ i '' Ioo a x₀ := fun y hy ↦ by
        have hy' : y ∈ Icc (φ i c) (φ i x₀) := ⟨hy.1.le, hfix.symm ▸ hy.2.le⟩
        obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc hcx.le
          ((h.continuousOn_X i).mono (Icc_subset_Icc_left hac.le)) hy'
        have hzx : z < x₀ := lt_of_le_of_ne hz.2 fun h0 ↦ hy.2.ne (by rw [← hzy, h0, hfix])
        exact ⟨z, ⟨hac.trans_le hz.1, hzx⟩, hzy⟩
      by_cases hlt : ∃ y ∈ φ j '' Ioo a x₀, y < x₀
      · right
        have hsub : φ j '' Ioo a x₀ ⊆ Iic (φ i c) := by
          intro w hw
          refine le_of_not_gt fun hgt ↦ ?_
          obtain ⟨y, hy, hyx⟩ := hlt
          have hyle : y ≤ φ i c := le_of_not_gt fun hygt ↦
            disjoint_left.mp hdisj (hIoo_in ⟨hygt, hyx⟩) hy
          rcases eq_or_lt_of_le (hS_sub_X hw).2 with hwx | hwx
          · have hmid : (φ i c + x₀) / 2 ∈ φ j '' Ioo a x₀ :=
              hS_conn.ordConnected.out hy hw ⟨by linarith, by linarith⟩
            exact disjoint_left.mp hdisj (hIoo_in ⟨by linarith, by linarith⟩) hmid
          · exact disjoint_left.mp hdisj (hIoo_in ⟨hgt, hwx⟩) hw
        intro hx_mem
        have hle : x₀ ≤ φ i c := hcl_le hsub hx_mem
        linarith
      · left; push Not at hlt
        have hconst : φ j '' Icc a x₀ ⊆ {x₀} := fun w hw ↦ by
          have h1 : x₀ ≤ w := hcl_ge hlt hw
          rcases hw with ⟨z, hz, rfl⟩
          exact mem_singleton_iff.mpr (le_antisymm (h.mapsTo_X j hz).2 h1)
        exact le_antisymm ((diam_mono hconst isCompact_singleton.isBounded).trans (by simp))
          diam_nonneg
    · right
      have hev : ∀ᶠ z in 𝓝 x₀, (1 / 2 : ℝ) < |deriv (φ i) z| :=
        hcont_d.abs.eventually (Ioi_mem_nhds (by change (1 / 2 : ℝ) < |deriv (φ i) x₀|; linarith))
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds (hXU hx₀)) hev)
      let η : ℝ := min (δ / 2) (min (x₀ - a) (b - x₀) / 2)
      have hη : 0 < η :=
        lt_min (half_pos hδ) (half_pos (lt_min (sub_pos.mpr hxa) (sub_pos.mpr hxb)))
      have hη_xa : η ≤ (x₀ - a) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
      have hη_bx : η ≤ (b - x₀) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
      have hIcc_sub : Icc (x₀ - η) (x₀ + η) ⊆ Ioo a b := fun z hz ↦
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hball_sub : Icc (x₀ - η) (x₀ + η) ⊆ ball x₀ δ := fun z hz ↦ by
        rw [mem_ball, Real.dist_eq, abs_lt]
        have hηδ : η ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hz.1, hz.2]
      have hno0 : ∀ z ∈ Icc (x₀ - η) (x₀ + η), deriv (φ i) z ≠ 0 := fun z hz h0 ↦ by
        have hgt : (1 / 2 : ℝ) < |deriv (φ i) z| := (hball (hball_sub hz)).2
        rw [h0, abs_zero] at hgt
        linarith
      have hIoo_in : ∃ ε₀ > 0, Ioo (x₀ - ε₀) (x₀ + ε₀) ⊆ φ i '' Ioo a b := by
        have hcont_sub : ContinuousOn (φ i) (Icc (x₀ - η) (x₀ + η)) :=
          (h.continuousOn_X i).mono (hIcc_sub.trans Ioo_subset_Icc_self)
        have hx0_mem : x₀ ∈ Icc (x₀ - η) (x₀ + η) := ⟨by linarith, by linarith⟩
        have hleft_mem : x₀ - η ∈ Icc (x₀ - η) (x₀ + η) := ⟨le_rfl, by linarith⟩
        have hright_mem : x₀ + η ∈ Icc (x₀ - η) (x₀ + η) := ⟨by linarith, le_rfl⟩
        rcases eq_or_eq_neg_of_abs_eq hder with hd1 | hdm1
        · have hd_pos : ∀ z ∈ Icc (x₀ - η) (x₀ + η), 0 < deriv (φ i) z := fun z hz ↦ by
            by_contra hle; push Not at hle
            have hlt : deriv (φ i) z < 0 := lt_of_le_of_ne hle (hno0 z hz)
            have hconn_d : IsPreconnected (deriv (φ i) '' Icc (x₀ - η) (x₀ + η)) :=
              isPreconnected_Icc.image _
                ((h.continuousOn_deriv_X i).mono (hIcc_sub.trans Ioo_subset_Icc_self))
            obtain ⟨w, hw, hw0⟩ := hconn_d.ordConnected.out ⟨z, hz, rfl⟩ ⟨x₀, hx0_mem, hd1⟩
              ⟨hlt.le, zero_le_one⟩
            exact hno0 w hw hw0
          have hmono := strictMonoOn_of_deriv_pos (convex_Icc (x₀ - η) (x₀ + η)) hcont_sub
            fun z hz ↦ hd_pos z (interior_subset hz)
          have hlt1 : φ i (x₀ - η) < x₀ := by
            have := hmono hleft_mem hx0_mem (by linarith); rwa [hfix] at this
          have hlt2 : x₀ < φ i (x₀ + η) := by
            have := hmono hx0_mem hright_mem (by linarith); rwa [hfix] at this
          refine ⟨min (x₀ - φ i (x₀ - η)) (φ i (x₀ + η) - x₀),
            lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), fun y hy ↦ ?_⟩
          have hyIcc : y ∈ Icc (φ i (x₀ - η)) (φ i (x₀ + η)) :=
            ⟨by linarith [hy.1, min_le_left (x₀ - φ i (x₀ - η)) (φ i (x₀ + η) - x₀)],
             by linarith [hy.2, min_le_right (x₀ - φ i (x₀ - η)) (φ i (x₀ + η) - x₀)]⟩
          obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc (by linarith : x₀ - η ≤ x₀ + η) hcont_sub
            hyIcc
          exact ⟨z, hIcc_sub hz, hzy⟩
        · have hd_neg : ∀ z ∈ Icc (x₀ - η) (x₀ + η), deriv (φ i) z < 0 := fun z hz ↦ by
            by_contra hge; push Not at hge
            have hgt : 0 < deriv (φ i) z := lt_of_le_of_ne hge (hno0 z hz).symm
            have hconn_d : IsPreconnected (deriv (φ i) '' Icc (x₀ - η) (x₀ + η)) :=
              isPreconnected_Icc.image _
                ((h.continuousOn_deriv_X i).mono (hIcc_sub.trans Ioo_subset_Icc_self))
            obtain ⟨w, hw, hw0⟩ := hconn_d.ordConnected.out ⟨x₀, hx0_mem, hdm1⟩ ⟨z, hz, rfl⟩
              ⟨by norm_num, hgt.le⟩
            exact hno0 w hw hw0
          have hanti := strictAntiOn_of_deriv_neg (convex_Icc (x₀ - η) (x₀ + η)) hcont_sub
            fun z hz ↦ hd_neg z (interior_subset hz)
          have hlt1 : φ i (x₀ + η) < x₀ := by
            have := hanti hx0_mem hright_mem (by linarith); rwa [hfix] at this
          have hlt2 : x₀ < φ i (x₀ - η) := by
            have := hanti hleft_mem hx0_mem (by linarith); rwa [hfix] at this
          refine ⟨min (x₀ - φ i (x₀ + η)) (φ i (x₀ - η) - x₀),
            lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), fun y hy ↦ ?_⟩
          have hyIcc : y ∈ Icc (φ i (x₀ + η)) (φ i (x₀ - η)) :=
            ⟨by linarith [hy.1, min_le_left (x₀ - φ i (x₀ + η)) (φ i (x₀ - η) - x₀)],
             by linarith [hy.2, min_le_right (x₀ - φ i (x₀ + η)) (φ i (x₀ - η) - x₀)]⟩
          obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc' (by linarith : x₀ - η ≤ x₀ + η) hcont_sub
            hyIcc
          exact ⟨z, hIcc_sub hz, hzy⟩
      obtain ⟨ε₀, hε₀, hIoo_sub⟩ := hIoo_in
      have hS_no : Disjoint (φ j '' Ioo a b) (Ioo (x₀ - ε₀) (x₀ + ε₀)) :=
        hdisj.symm.mono_right hIoo_sub
      by_cases hex : ∃ y ∈ φ j '' Ioo a b, y ≤ x₀ - ε₀
      · have hsub : φ j '' Ioo a b ⊆ Iic (x₀ - ε₀) := fun w hw ↦ by
          refine le_of_not_gt fun hgt ↦ ?_
          obtain ⟨y, hy, hyle⟩ := hex
          have hmid : x₀ ∈ φ j '' Ioo a b := by
            rcases lt_or_ge w (x₀ + ε₀) with hlt | hge
            · exact (disjoint_left.mp hS_no hw ⟨hgt, hlt⟩).elim
            · exact hS_conn.ordConnected.out hy hw ⟨by linarith, by linarith⟩
          exact disjoint_left.mp hS_no hmid ⟨by linarith, by linarith⟩
        intro hx_mem
        have hle : x₀ ≤ x₀ - ε₀ := hcl_le hsub hx_mem
        linarith
      · push Not at hex
        have hsub : φ j '' Ioo a b ⊆ Ici (x₀ + ε₀) := fun w hw ↦ by
          refine le_of_not_gt fun hlt ↦ ?_
          exact disjoint_left.mp hS_no hw ⟨hex w hw, hlt⟩
        intro hx_mem
        have hge : x₀ + ε₀ ≤ x₀ := hcl_ge hsub hx_mem
        linarith

private lemma exists_comp_lipschitz_lt_one_or_diam_zero (h : IsParabolicIFS φ X) {i j : ι}
    (hij : i ≠ j) :
    diam (φ j '' X) = 0 ∨ ∃ r : ℝ≥0, r < 1 ∧ LipschitzOnWith r (φ i ∘ φ j) X := by
  by_cases hpar : IsParabolicIndex φ X i
  · obtain ⟨x₀, hx₀, hfix, hder⟩ := hpar
    rcases h.diam_zero_or_parabolic_notMem_image hij hx₀ hfix hder with hzero | hnotMem
    · exact Or.inl hzero
    · right
      let Y : Set ℝ := φ j '' X
      have hY_sub : Y ⊆ X := (h.mapsTo_X j).image_subset
      have hY_comp : IsCompact Y := h.isCompact_X.image_of_continuousOn (h.continuousOn_X j)
      have hY_ne : Y.Nonempty := h.nonempty_X.image (φ j)
      have hY_conv : Convex ℝ Y :=
        (h.convex_X.isPreconnected.image (φ j) (h.continuousOn_X j)).convex
      obtain ⟨y₁, hy₁, hy₁_max⟩ := hY_comp.exists_isMaxOn hY_ne
        ((h.continuousOn_deriv_X i).mono hY_sub).abs
      have hy₁_ne : y₁ ≠ x₀ := fun heq ↦ hnotMem (heq ▸ hy₁)
      have hr1 : |deriv (φ i) y₁| < 1 := h.deriv_lt_one_of_ne_fixed hx₀ hder (hY_sub hy₁) hy₁_ne
      refine ⟨Real.toNNReal |deriv (φ i) y₁|, Real.toNNReal_lt_one.mpr hr1, ?_⟩
      have hlip_i : LipschitzOnWith (Real.toNNReal |deriv (φ i) y₁|) (φ i) Y :=
        LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
          rw [Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq, Real.dist_eq]
          exact abs_sub_image_le_of_abs_deriv_le hY_conv
            (fun z hz ↦ h.differentiableAt_X i (hY_sub hz)) (fun z hz ↦ hy₁_max hz) hu hv
      simpa using hlip_i.comp (h.toIsIntervalIFS.lipschitzOnWith_one (h.deriv_le_one j))
        (mapsTo_image (φ j) X)
  · right
    obtain ⟨x₁, hx₁, hx₁_max⟩ := h.isCompact_X.exists_isMaxOn h.nonempty_X
      (h.continuousOn_deriv_X i).abs
    have hr1 : |deriv (φ i) x₁| < 1 := h.deriv_lt_one_of_not_parabolic hpar hx₁
    refine ⟨Real.toNNReal |deriv (φ i) x₁|, Real.toNNReal_lt_one.mpr hr1, ?_⟩
    have hlip_i : LipschitzOnWith (Real.toNNReal |deriv (φ i) x₁|) (φ i) X :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        rw [Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq, Real.dist_eq]
        exact abs_sub_image_le_of_abs_deriv_le h.convex_X
          (fun z hz ↦ h.differentiableAt_X i hz) (fun z hz ↦ hx₁_max hz) hu hv
    simpa using hlip_i.comp (h.toIsIntervalIFS.lipschitzOnWith_one (h.deriv_le_one j))
      (h.mapsTo_X j)

private lemma seqRestrict_add_eq_append (ω : ℕ → ι) (m k : ℕ) :
    seqRestrict ω (m + k) = seqRestrict ω m ++ seqRestrict (seqShift^[m] ω) k := by
  induction m generalizing ω with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_add, seqRestrict_succ, seqRestrict_succ, List.cons_append,
        Function.iterate_succ_apply, ih (seqShift ω)]

/-- **Cylinder Diameter Contraction**: for any parabolic IFS on a compact interval `X` and any
infinite coding sequence `ω : ℕ → ι`, the diameters of the nested cells
`ifsCell φ X (seqRestrict ω n)` converge to `0`. -/
theorem tendsto_diam_ifsCell_zero (h : IsParabolicIFS φ X) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ diam (ifsCell φ X (seqRestrict ω n))) atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ ↦ diam (ifsCell φ X (seqRestrict ω n))) :=
    antitone_nat_of_succ_le fun n ↦
      diam_mono (ifsCell_seqRestrict_antitone (fun i ↦ (h.mapsTo_X i).image_subset) ω
        (Nat.le_succ n)) (h.isCompact_ifsCell _).isBounded
  suffices hforall : ∀ ε > 0, ∃ N : ℕ, diam (ifsCell φ X (seqRestrict ω N)) < ε by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hforall ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
    exact (hanti hn).trans_lt hN
  by_cases hconst : ∃ N : ℕ, ∃ i₀ : ι, ∀ n ≥ N, ω n = i₀
  · obtain ⟨N, i₀, hω⟩ := hconst
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_diam_iterate_zero h i₀) ε hε
    refine ⟨N + M, ?_⟩
    have hrep_aux : ∀ (m : ℕ) (τ : ℕ → ι), (∀ k, τ k = i₀) →
        seqRestrict τ m = List.replicate m i₀ := by
      intro m
      induction m with
      | zero => intro _ _; simp
      | succ m ih =>
          intro τ hτ
          rw [seqRestrict_succ, List.replicate_succ, hτ 0]
          exact congr_arg (i₀ :: ·) (ih (seqShift τ) fun k ↦ hτ (k + 1))
    have hrep : seqRestrict (seqShift^[N] ω) M = List.replicate M i₀ :=
      hrep_aux M (seqShift^[N] ω) fun k ↦ by
        rw [seqShift_iterate]; exact hω (k + N) (Nat.le_add_left N k)
    rw [seqRestrict_add_eq_append, hrep, ifsCell_append, ifsCell_def, wordMap_replicate]
    refine (diam_image_le_of_lipschitzOnWith_one
      (h.lipschitzOnWith_one_wordMap (seqRestrict ω N))
      ((h.mapsTo_X i₀).iterate M).image_subset
      (by have hb := (h.isCompact_ifsCell (List.replicate M i₀)).isBounded
          rwa [ifsCell_def, wordMap_replicate] at hb)).trans_lt ?_
    have hM' := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg] at hM'
  · by_cases hfin : (range ω).Finite
    · let S : Set ℕ := {n : ℕ | ω n ≠ ω (n + 1)}
      have hS_inf : S.Infinite := by
        intro hS_fin
        apply hconst
        rcases S.eq_empty_or_nonempty with hemp | _
        · refine ⟨0, ω 0, ?_⟩
          have hall : ∀ n, ω n = ω 0 := fun n ↦ by
            induction n with
            | zero => rfl
            | succ n ih =>
                by_contra hne'
                have hmemS : n ∈ S := by
                  change ω n ≠ ω (n + 1); rw [ih]; exact Ne.symm hne'
                exact (Set.eq_empty_iff_forall_notMem.mp hemp n) hmemS
          exact fun n _ ↦ hall n
        · let N := hS_fin.toFinset.sup id + 1
          refine ⟨N, ω N, fun n hn ↦ ?_⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction k with
          | zero => rfl
          | succ k ih =>
              rw [← Nat.add_assoc]
              by_contra hne'
              have hmemS : N + k ∈ S := by
                change ω (N + k) ≠ ω (N + k + 1); rw [ih]; exact Ne.symm hne'
              have hmem : N + k ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr hmemS
              have hle : N + k ≤ hS_fin.toFinset.sup id := Finset.le_sup (f := id) hmem
              omega
      let P := range ω ×ˢ range ω
      have _ : Infinite S := hS_inf.to_subtype
      have _ : Finite P := (hfin.prod hfin).to_subtype
      let g : S → P := fun n ↦ ⟨(ω n.1, ω (n.1 + 1)), ⟨mem_range_self _, mem_range_self _⟩⟩
      obtain ⟨p, hp_inf⟩ := Finite.exists_infinite_fiber g
      let i : ι := p.1.1
      let j : ι := p.1.2
      have hij_inf : {n : ℕ | ω n = i ∧ ω (n + 1) = j}.Infinite := by
        have hinj_val : InjOn (Subtype.val : S → ℕ) (g ⁻¹' {p}) :=
          fun a _ b _ hab ↦ Subtype.ext hab
        refine ((Set.infinite_coe_iff.mp hp_inf).image hinj_val).mono ?_
        rintro _ ⟨⟨n, _⟩, hn_eq, rfl⟩
        have hval : (ω n, ω (n + 1)) = p.1 := congr_arg Subtype.val hn_eq
        exact ⟨congr_arg Prod.fst hval, congr_arg Prod.snd hval⟩
      have hij : i ≠ j := by
        obtain ⟨⟨n, hnS⟩, hn_eq⟩ := (Set.infinite_coe_iff.mp hp_inf).nonempty
        have hval : (ω n, ω (n + 1)) = p.1 := congr_arg Subtype.val hn_eq
        have h1 : ω n = i := congr_arg Prod.fst hval
        have h2 : ω (n + 1) = j := congr_arg Prod.snd hval
        intro heq
        exact hnS (h1.trans (heq.trans h2.symm))
      rcases exists_comp_lipschitz_lt_one_or_diam_zero h hij with hzero | ⟨r, hr1, hlip_ij⟩
      · intro ε hε
        obtain ⟨n, _, hnj⟩ := hij_inf.nonempty
        refine ⟨n + 2, ?_⟩
        rw [show n + 2 = (n + 1) + 1 by omega, seqRestrict_succ_append, ifsCell_append,
          ifsCell_singleton, hnj]
        refine (diam_image_le_of_lipschitzOnWith_one
          (h.lipschitzOnWith_one_wordMap (seqRestrict ω (n + 1))) (h.mapsTo_X j).image_subset
          (h.isCompact_X.image_of_continuousOn (h.continuousOn_X j)).isBounded).trans_lt ?_
        rwa [hzero]
      · have hex_next : ∀ m : ℕ, ∃ k ≥ m, ω k = i ∧ ω (k + 1) = j := fun m ↦ by
          obtain ⟨k, hk, hge⟩ := hij_inf.exists_gt m
          exact ⟨k, hge.le, hk⟩
        let nextIdx : ℕ → ℕ := fun m ↦ (hex_next m).choose
        let pos : ℕ → ℕ := Nat.rec (nextIdx 0) fun _ p ↦ nextIdx (p + 2)
        have hpos_ij : ∀ k, ω (pos k) = i ∧ ω (pos k + 1) = j := fun k ↦ by
          cases k with
          | zero => exact (hex_next 0).choose_spec.2
          | succ k => exact (hex_next (pos k + 2)).choose_spec.2
        have hpos_step : ∀ k, pos k + 2 ≤ pos (k + 1) := fun k ↦
          (hex_next (pos k + 2)).choose_spec.1
        have hlip_k : ∀ k : ℕ,
            LipschitzOnWith (r ^ (k + 1)) (wordMap φ (seqRestrict ω (pos k + 2))) X := by
          intro k
          induction k with
          | zero =>
              have heq : seqRestrict ω (pos 0 + 2) = seqRestrict ω (pos 0) ++ [i, j] := by
                rw [show pos 0 + 2 = pos 0 + 1 + 1 by omega, seqRestrict_succ_append,
                  seqRestrict_succ_append, List.append_assoc, (hpos_ij 0).1, (hpos_ij 0).2]
                rfl
              rw [heq, wordMap_append, wordMap_cons, wordMap_singleton, pow_one]
              simpa using (h.lipschitzOnWith_one_wordMap (seqRestrict ω (pos 0))).comp hlip_ij
                ((h.mapsTo_X i).comp (h.mapsTo_X j))
          | succ k ih =>
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hpos_step k)
              have heq : seqRestrict ω (pos (k + 1) + 2) =
                  seqRestrict ω (pos k + 2) ++
                    (seqRestrict (seqShift^[pos k + 2] ω) d ++ [i, j]) := by
                rw [show pos (k + 1) + 2 = (pos k + 2 + d) + 1 + 1 by omega,
                  seqRestrict_succ_append, seqRestrict_succ_append, seqRestrict_add_eq_append,
                  List.append_assoc, List.append_assoc]
                have h1 : ω (pos k + 2 + d) = i := by rw [← hd]; exact (hpos_ij (k + 1)).1
                have h2 : ω (pos k + 2 + d + 1) = j := by rw [← hd]; exact (hpos_ij (k + 1)).2
                rw [h1, h2]; rfl
              rw [heq, wordMap_append, wordMap_append, wordMap_cons, wordMap_singleton, pow_succ]
              have hmid := (h.lipschitzOnWith_one_wordMap
                (seqRestrict (seqShift^[pos k + 2] ω) d)).comp hlip_ij
                ((h.mapsTo_X i).comp (h.mapsTo_X j))
              simpa using ih.comp hmid
                ((h.wordMap_mapsTo_X _).comp ((h.mapsTo_X i).comp (h.mapsTo_X j)))
        intro ε hε
        have htend : Tendsto (fun k : ℕ ↦ (r : ℝ) ^ (k + 1) * diam X) atTop (𝓝 0) := by
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
            (NNReal.coe_lt_one.mpr hr1)).comp (tendsto_add_atTop_nat 1)).mul_const (diam X)
        obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
        refine ⟨pos k + 2, ?_⟩
        refine (diam_le_of_forall_dist_le (mul_nonneg (pow_nonneg r.coe_nonneg _) diam_nonneg)
          fun _ hx _ hy ↦ ?_).trans_lt hk
        rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
        have h1 := (hlip_k k).dist_le_mul u hu v hv
        rw [NNReal.coe_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (dist_le_diam_of_mem h.isCompact_X.isBounded hu hv) (pow_nonneg r.coe_nonneg _))
    · intro ε hε
      have hbad_fin := h.finite_diam_image_ge hε
      have hne_diff : (range ω \ {i : ι | ε ≤ diam (φ i '' X)}).Nonempty :=
        (Set.Infinite.sdiff hfin hbad_fin).nonempty
      obtain ⟨_, ⟨k, rfl⟩, hk_not⟩ := hne_diff
      have hk_lt : diam (φ (ω k) '' X) < ε := lt_of_not_ge hk_not
      refine ⟨k + 1, ?_⟩
      rw [seqRestrict_succ_append, ifsCell_append, ifsCell_singleton]
      exact (diam_image_le_of_lipschitzOnWith_one (h.lipschitzOnWith_one_wordMap (seqRestrict ω k))
        (h.mapsTo_X (ω k)).image_subset
        (h.isCompact_X.image_of_continuousOn (h.continuousOn_X (ω k))).isBounded).trans_lt hk_lt

/-- The canonical symbolic coding map `π : (ℕ → ι) → ℝ` of an interval IFS, defined as the infimum
of the nested cylinder intersection `⋂ n : ℕ, ifsCell φ X (seqRestrict ω n)`. -/
noncomputable def pifsCodingMap (φ : ι → ℝ → ℝ) (X : Set ℝ) (ω : ℕ → ι) : ℝ :=
  sInf (⋂ n : ℕ, ifsCell φ X (seqRestrict ω n))

lemma pifsCodingMap_def (φ : ι → ℝ → ℝ) (X : Set ℝ) (ω : ℕ → ι) :
    pifsCodingMap φ X ω = sInf (⋂ n : ℕ, ifsCell φ X (seqRestrict ω n)) := by rfl

/-- For any parabolic IFS and coding sequence `ω`, the nested cylinder intersection equals the
singleton `{pifsCodingMap φ X ω}`. -/
theorem iInter_ifsCell_eq_singleton (h : IsParabolicIFS φ X) (ω : ℕ → ι) :
    (⋂ n : ℕ, ifsCell φ X (seqRestrict ω n)) = {pifsCodingMap φ X ω} := by
  have hne : (⋂ n : ℕ, ifsCell φ X (seqRestrict ω n)).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ ifsCell φ X (seqRestrict ω n))
      (fun n ↦ ifsCell_seqRestrict_antitone (fun i ↦ (h.mapsTo_X i).image_subset) ω (Nat.le_succ n))
      (fun _ ↦ ifsCell_nonempty h.nonempty_X _)
      (h.isCompact_ifsCell _)
      (fun _ ↦ (h.isCompact_ifsCell _).isClosed)
  have hsub : (⋂ n : ℕ, ifsCell φ X (seqRestrict ω n)).Subsingleton := by
    intro x hx y hy
    refine dist_le_zero.mp (ge_of_tendsto' (tendsto_diam_ifsCell_zero h ω) fun n ↦ ?_)
    exact dist_le_diam_of_mem (h.isCompact_ifsCell _).isBounded
      (mem_iInter.mp hx n) (mem_iInter.mp hy n)
  obtain ⟨x, hx⟩ := hne
  have hsing : (⋂ n : ℕ, ifsCell φ X (seqRestrict ω n)) = {x} := hsub.eq_singleton_of_mem hx
  rw [pifsCodingMap_def, hsing, csInf_singleton]

/-- Every coded point lies in every finite cylinder along its coding sequence. -/
lemma pifsCodingMap_mem_ifsCell (h : IsParabolicIFS φ X) (ω : ℕ → ι) (n : ℕ) :
    pifsCodingMap φ X ω ∈ ifsCell φ X (seqRestrict ω n) := by
  have hmem : pifsCodingMap φ X ω ∈ ⋂ k : ℕ, ifsCell φ X (seqRestrict ω k) := by
    rw [iInter_ifsCell_eq_singleton h ω]; exact mem_singleton _
  exact mem_iInter.mp hmem n

/-- Every coded point of a parabolic IFS lies in `X`. -/
lemma pifsCodingMap_mem_X (h : IsParabolicIFS φ X) (ω : ℕ → ι) : pifsCodingMap φ X ω ∈ X := by
  simpa using pifsCodingMap_mem_ifsCell h ω 0

/-- Semiconjugacy of `pifsCodingMap` with prepending: `π (i :: ω) = φ i (π ω)`. -/
@[simp, grind =]
theorem pifsCodingMap_seqPrepend (h : IsParabolicIFS φ X) (i : ι) (ω : ℕ → ι) :
    pifsCodingMap φ X (seqPrepend i ω) = φ i (pifsCodingMap φ X ω) := by
  have hmem : φ i (pifsCodingMap φ X ω) ∈
      ⋂ n : ℕ, ifsCell φ X (seqRestrict (seqPrepend i ω) n) := by
    refine mem_iInter.mpr fun n ↦ ?_
    cases n with
    | zero => rw [seqRestrict_zero, ifsCell_nil]; exact h.mapsTo_X i (pifsCodingMap_mem_X h ω)
    | succ n =>
        rw [seqRestrict_seqPrepend_succ, ifsCell_cons]
        exact mem_image_of_mem (φ i) (pifsCodingMap_mem_ifsCell h ω n)
  rw [iInter_ifsCell_eq_singleton h (seqPrepend i ω), mem_singleton_iff] at hmem
  exact hmem.symm

/-- Semiconjugacy of `pifsCodingMap` with finite-word prepending. -/
@[simp, grind =]
theorem pifsCodingMap_seqAppendWord (h : IsParabolicIFS φ X) (w : Word ι) (ω : ℕ → ι) :
    pifsCodingMap φ X (seqAppendWord w ω) = wordMap φ w (pifsCodingMap φ X ω) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [pifsCodingMap_seqPrepend h, ih]

/-- The limit set $\Lambda(\Phi) = \Pi(\iota^{\mathbb{N}})$ of an interval IFS. -/
noncomputable def pifsLimitSet (φ : ι → ℝ → ℝ) (X : Set ℝ) : Set ℝ := range (pifsCodingMap φ X)

lemma pifsLimitSet_def (φ : ι → ℝ → ℝ) (X : Set ℝ) :
    pifsLimitSet φ X = range (pifsCodingMap φ X) := by rfl

@[grind =]
lemma mem_pifsLimitSet_iff {x : ℝ} :
    x ∈ pifsLimitSet φ X ↔ ∃ ω : ℕ → ι, pifsCodingMap φ X ω = x := by rfl

/-- The limit set of a parabolic IFS is contained in `X`. -/
lemma pifsLimitSet_subset_X (h : IsParabolicIFS φ X) : pifsLimitSet φ X ⊆ X := by
  rintro _ ⟨ω, rfl⟩; exact pifsCodingMap_mem_X h ω

/-- The limit set of a parabolic IFS is nonempty. -/
lemma pifsLimitSet_nonempty (h : IsParabolicIFS φ X) : (pifsLimitSet φ X).Nonempty := by
  obtain ⟨i₀, _, _⟩ := h.nontrivial_index.exists_pair_ne
  exact ⟨pifsCodingMap φ X (fun _ ↦ i₀), mem_range_self _⟩

/-- For any parabolic IFS, `pifsCodingMap φ X` is a symbolic coding map (`IsCodingMap`) onto the
limit set `pifsLimitSet φ X`. -/
theorem isCodingMap_pifsCodingMap (h : IsParabolicIFS φ X) :
    IsCodingMap φ (pifsLimitSet φ X) (pifsCodingMap φ X) := by
  refine isCodingMap_iff.mpr ⟨rfl, pifsCodingMap_seqPrepend h, fun ω ↦ ?_⟩
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_iInter.mpr fun n ↦ ?_))
  · calc (⋂ n : ℕ, ifsCell φ (pifsLimitSet φ X) (seqRestrict ω n))
        ⊆ ⋂ n : ℕ, ifsCell φ X (seqRestrict ω n) :=
          iInter_mono fun n ↦ by
            rw [ifsCell_def, ifsCell_def]; exact image_mono (pifsLimitSet_subset_X h)
      _ = {pifsCodingMap φ X ω} := iInter_ifsCell_eq_singleton h ω
  · rw [ifsCell_def]
    refine ⟨pifsCodingMap φ X (seqShift^[n] ω), mem_range_self _, ?_⟩
    rw [← pifsCodingMap_seqAppendWord h, seqAppendWord_seqRestrict_seqShift]

/-- For every coding sequence `ω` and every seed point `y ∈ X`, the prefix images
`wordMap φ (seqRestrict ω n) y` converge to `pifsCodingMap φ X ω`. -/
theorem tendsto_wordMap_seqRestrict_pifsCodingMap (h : IsParabolicIFS φ X) (ω : ℕ → ι)
    {y : ℝ} (hy : y ∈ X) :
    Tendsto (fun n : ℕ ↦ wordMap φ (seqRestrict ω n) y) atTop (𝓝 (pifsCodingMap φ X ω)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (tendsto_diam_ifsCell_zero h ω))
  exact dist_le_diam_of_mem (h.isCompact_ifsCell _).isBounded
    (by rw [ifsCell_def]; exact mem_image_of_mem _ hy) (pifsCodingMap_mem_ifsCell h ω n)

/-- Continuity of `pifsCodingMap φ X` for the product topology over discrete `ι`. -/
theorem continuous_pifsCodingMap (h : IsParabolicIFS φ X) [TopologicalSpace ι]
    [DiscreteTopology ι] : Continuous (pifsCodingMap φ X) :=
  continuous_iff_continuousAt.mpr fun ω ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := ((tendsto_diam_ifsCell_zero h ω).eventually (gt_mem_nhds hε)).exists
    have hopen : IsOpen {ω' : ℕ → ι | ∀ k < N, ω' k = ω k} :=
      (show {ω' : ℕ → ι | ∀ k < N, ω' k = ω k} =
          ⋂ k ∈ Finset.range N, (fun f : ℕ → ι ↦ f k) ⁻¹' {ω k} by ext; simp) ▸
        isOpen_biInter_finset fun k _ ↦ (isOpen_discrete _).preimage (continuous_apply k)
    refine mem_of_superset (hopen.mem_nhds fun _ _ ↦ rfl) fun ω' hω' ↦ ?_
    have hEq : ∀ m (f g : ℕ → ι), (∀ k < m, f k = g k) → seqRestrict f m = seqRestrict g m :=
      fun m ↦ Nat.rec (fun _ _ _ ↦ rfl) (fun m ih f g hfg ↦ by
        rw [seqRestrict_succ, seqRestrict_succ, hfg 0 m.zero_lt_succ]
        exact congr_arg _ (ih _ _ fun k hk ↦ hfg (k + 1) (Nat.succ_lt_succ hk))) m
    exact (dist_le_diam_of_mem (h.isCompact_ifsCell _).isBounded
      (hEq N ω' ω hω' ▸ pifsCodingMap_mem_ifsCell h ω' N)
      (pifsCodingMap_mem_ifsCell h ω N)).trans_lt hN

/-- The unique-coding subset $\Lambda'(\Phi) = \{x \in \Lambda(\Phi) \mid \#\Pi^{-1}(x) = 1\}$. -/
noncomputable def pifsUniqueLimitSet (φ : ι → ℝ → ℝ) (X : Set ℝ) : Set ℝ :=
  {x ∈ pifsLimitSet φ X | (pifsCodingMap φ X ⁻¹' {x}).Subsingleton}

lemma pifsUniqueLimitSet_def (φ : ι → ℝ → ℝ) (X : Set ℝ) :
    pifsUniqueLimitSet φ X =
      {x ∈ pifsLimitSet φ X | (pifsCodingMap φ X ⁻¹' {x}).Subsingleton} := by rfl

@[simp, grind =]
lemma mem_pifsUniqueLimitSet_iff {x : ℝ} :
    x ∈ pifsUniqueLimitSet φ X ↔
      x ∈ pifsLimitSet φ X ∧ (pifsCodingMap φ X ⁻¹' {x}).Subsingleton := by rfl

/-- Inclusion `pifsUniqueLimitSet φ X ⊆ pifsLimitSet φ X`. -/
lemma pifsUniqueLimitSet_subset (φ : ι → ℝ → ℝ) (X : Set ℝ) :
    pifsUniqueLimitSet φ X ⊆ pifsLimitSet φ X := fun _ hx ↦ hx.1

/-- For any parabolic IFS with branches injective on `X`, the set of non-uniquely coded points
`pifsLimitSet φ X \ pifsUniqueLimitSet φ X` is countable. -/
theorem countable_pifsLimitSet_sdiff_unique (h : IsParabolicIFS φ X)
    (hinj : ∀ i : ι, InjOn (φ i) X) :
    (pifsLimitSet φ X \ pifsUniqueLimitSet φ X).Countable := by
  classical
  have _ : Countable ι := h.countable_index
  obtain ⟨a, b, _, hXeq⟩ := h.exists_endpoints
  have hint : interior X = Ioo a b := hXeq ▸ interior_Icc
  have hwinj : ∀ w : Word ι, InjOn (wordMap φ w) X := fun w ↦ by
    induction w with
    | nil => rw [wordMap_nil]; exact injOn_id X
    | cons i u ih => rw [wordMap_cons]; exact (hinj i).comp ih (h.wordMap_mapsTo_X u)
  refine ((countable_range fun w : Word ι ↦ wordMap φ w a).union
    (countable_range fun w : Word ι ↦ wordMap φ w b)).mono fun x ⟨hxL, hxU⟩ ↦ ?_
  have hnotSub : ¬ (pifsCodingMap φ X ⁻¹' {x}).Subsingleton := fun hsub ↦ hxU ⟨hxL, hsub⟩
  rw [Set.Subsingleton] at hnotSub
  push Not at hnotSub
  obtain ⟨ω₁, hω₁, ω₂, hω₂, hne⟩ := hnotSub
  have hω₁' : pifsCodingMap φ X ω₁ = x := mem_singleton_iff.mp hω₁
  have hω₂' : pifsCodingMap φ X ω₂ = x := mem_singleton_iff.mp hω₂
  have hex : ∃ k : ℕ, ω₁ k ≠ ω₂ k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let n : ℕ := Nat.find hex
  have hn_ne : ω₁ n ≠ ω₂ n := Nat.find_spec hex
  have hn_eq : ∀ k < n, ω₁ k = ω₂ k := fun k hk ↦ by
    by_contra hkne; exact Nat.find_min hex hk hkne
  have hpref : seqRestrict ω₁ n = seqRestrict ω₂ n := by
    have haux : ∀ m (f g : ℕ → ι), (∀ k < m, f k = g k) → seqRestrict f m = seqRestrict g m :=
      fun m ↦ Nat.rec (fun _ _ _ ↦ rfl) (fun m ih f g hfg ↦ by
        rw [seqRestrict_succ, seqRestrict_succ, hfg 0 m.zero_lt_succ]
        exact congr_arg _ (ih _ _ fun k hk ↦ hfg (k + 1) (Nat.succ_lt_succ hk))) m
    exact haux n ω₁ ω₂ hn_eq
  let w : Word ι := seqRestrict ω₁ n
  let τ₁ : ℕ → ι := seqShift^[n + 1] ω₁
  let τ₂ : ℕ → ι := seqShift^[n + 1] ω₂
  have h1 : x = wordMap φ w (φ (ω₁ n) (pifsCodingMap φ X τ₁)) := by
    have := pifsCodingMap_seqAppendWord h (seqRestrict ω₁ (n + 1)) τ₁
    rw [seqAppendWord_seqRestrict_seqShift, hω₁', seqRestrict_succ_append, wordMap_append,
      Function.comp_apply, wordMap_singleton] at this
    exact this
  have h2 : x = wordMap φ w (φ (ω₂ n) (pifsCodingMap φ X τ₂)) := by
    have := pifsCodingMap_seqAppendWord h (seqRestrict ω₂ (n + 1)) τ₂
    rw [seqAppendWord_seqRestrict_seqShift, hω₂', seqRestrict_succ_append, ← hpref, wordMap_append,
      Function.comp_apply, wordMap_singleton] at this
    exact this
  have hy_eq : φ (ω₁ n) (pifsCodingMap φ X τ₁) = φ (ω₂ n) (pifsCodingMap φ X τ₂) :=
    hwinj w (h.mapsTo_X _ (pifsCodingMap_mem_X h τ₁))
      (h.mapsTo_X _ (pifsCodingMap_mem_X h τ₂)) (h1.symm.trans h2)
  have hmem₁ : pifsCodingMap φ X τ₁ ∈ Icc a b := hXeq ▸ pifsCodingMap_mem_X h τ₁
  have hmem₂ : pifsCodingMap φ X τ₂ ∈ Icc a b := hXeq ▸ pifsCodingMap_mem_X h τ₂
  have hdisj : Disjoint (φ (ω₁ n) '' Ioo a b) (φ (ω₂ n) '' Ioo a b) := by
    simpa [hint] using h.osc hn_ne
  rcases eq_or_lt_of_le hmem₁.1 with h1a | h1a
  · left
    refine ⟨w ++ [ω₁ n], ?_⟩
    dsimp only; rw [wordMap_append, Function.comp_apply, wordMap_singleton, h1a, ← h1]
  · rcases eq_or_lt_of_le hmem₁.2 with h1b | h1b
    · right
      refine ⟨w ++ [ω₁ n], ?_⟩
      dsimp only; rw [wordMap_append, Function.comp_apply, wordMap_singleton, ← h1b, ← h1]
    · rcases eq_or_lt_of_le hmem₂.1 with h2a | h2a
      · left
        refine ⟨w ++ [ω₂ n], ?_⟩
        dsimp only; rw [wordMap_append, Function.comp_apply, wordMap_singleton, h2a, ← h2]
      · rcases eq_or_lt_of_le hmem₂.2 with h2b | h2b
        · right
          refine ⟨w ++ [ω₂ n], ?_⟩
          dsimp only; rw [wordMap_append, Function.comp_apply, wordMap_singleton, ← h2b, ← h2]
        · exact (disjoint_left.mp hdisj ⟨pifsCodingMap φ X τ₁, ⟨h1a, h1b⟩, rfl⟩
            ⟨pifsCodingMap φ X τ₂, ⟨h2a, h2b⟩, hy_eq.symm⟩).elim

/-- The non-uniquely coded subset `pifsLimitSet φ X \ pifsUniqueLimitSet φ X` has Hausdorff
dimension `0`. -/
theorem dimH_pifsLimitSet_sdiff_unique (h : IsParabolicIFS φ X)
    (hinj : ∀ i : ι, InjOn (φ i) X) :
    dimH (pifsLimitSet φ X \ pifsUniqueLimitSet φ X) = 0 :=
  (countable_pifsLimitSet_sdiff_unique h hinj).dimH_zero

/-- The unique-coding set `pifsUniqueLimitSet φ X` has the same Hausdorff dimension as the full
limit set `pifsLimitSet φ X`. -/
theorem dimH_pifsUniqueLimitSet (h : IsParabolicIFS φ X) (hinj : ∀ i : ι, InjOn (φ i) X) :
    dimH (pifsUniqueLimitSet φ X) = dimH (pifsLimitSet φ X) := by
  have hunion : pifsLimitSet φ X =
      pifsUniqueLimitSet φ X ∪ (pifsLimitSet φ X \ pifsUniqueLimitSet φ X) :=
    (union_sdiff_cancel (pifsUniqueLimitSet_subset φ X)).symm
  calc dimH (pifsUniqueLimitSet φ X)
      = max (dimH (pifsUniqueLimitSet φ X)) 0 := (max_eq_left zero_le).symm
    _ = max (dimH (pifsUniqueLimitSet φ X))
          (dimH (pifsLimitSet φ X \ pifsUniqueLimitSet φ X)) := by
          rw [dimH_pifsLimitSet_sdiff_unique h hinj]
    _ = dimH (pifsLimitSet φ X) := by rw [← dimH_union, ← hunion]

end CodingAndLimitSet

end PaperLib.Dynamics
