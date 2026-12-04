module

public import PaperLib.Geometry.Convex.Jung
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Remotal Sets, Uniquely Remotal Sets, and $x$-Compactness

This module develops the metric and functional-analytic theory of remotal sets, uniquely remotal
sets, farthest-point selections, and $x$-compactness in metric and normed spaces over `Mathlib`
and `PaperLib.Geometry`:

- **Normed-space bridges**: norm formulas for `Metric.circumradius`
  (`PaperLib.Metric.circumradius_eq_sSup_norm_sub`) and `Metric.circumcenterContactSet`
  (`PaperLib.Metric.mem_circumcenterContactSet_norm`), together with the infimal characterization of
  circumcenters (`PaperLib.Metric.isCircumcenter_iff_circumradius_eq_sInf`).
- **Remotality and unique remotality**: the remotality locus `PaperLib.Metric.remotalitySet`,
  remotal subsets (`PaperLib.Metric.IsRemotal`), maximal Chebyshev points
  (`PaperLib.Metric.IsMaxChebyshevPoint`), uniquely remotal subsets
  (`PaperLib.Metric.IsUniquelyRemotal`), and the farthest-point selection map
  `PaperLib.Metric.farthestPoint`.
- **$x$-Compactness**: upper distance slice complements `PaperLib.Metric.sliceComplement` and
  sequential diameter vanishing `PaperLib.Metric.IsXCompact`, proving circumradius attainment
  (`PaperLib.Metric.IsXCompact.attains_circumradius`) and uniqueness of the farthest point
  (`PaperLib.Metric.IsXCompact.isMaxChebyshevPoint`) for closed bounded subsets of Banach spaces.
- **Hahn--Banach segment criterion**: a uniquely remotal subset admitting a circumcenter `c` and
  a nontrivial sequence in `[c, q(c)] \ {c}` along which the farthest-point selection converges to
  `q(c)` must be a subsingleton (`PaperLib.Metric.IsUniquelyRemotal.subsingleton_of_segment_seq`).
- **Domain-authentic positive and negative witnesses**: unique remotality of singletons, remotality
  and non-unique remotality of closed real intervals `[a, b]` (`a < b`), failure of remotality for
  the bounded open interval `(0, 1) ⊆ ℝ`, and failure of remotality for the closed bounded
  sequence set `PaperLib.Metric.hilbertHalfBasisSet` in `ℓ²(ℕ, ℝ)`.

## Main declarations

- `PaperLib.Metric.circumradius_eq_sSup_norm_sub`,
  `PaperLib.Metric.mem_circumcenterContactSet_norm`,
  `PaperLib.Metric.isCircumcenter_iff_circumradius_eq_sInf`: normed-space bridges for circumradii,
  contact sets, and circumcenters.
- `PaperLib.Metric.remotalitySet`, `PaperLib.Metric.remotalitySet_def`,
  `PaperLib.Metric.mem_remotalitySet`: remotality locus of a subset.
- `PaperLib.Metric.IsRemotal`, `PaperLib.Metric.isRemotal_def`, `PaperLib.Metric.isRemotal_iff`,
  `PaperLib.Metric.isRemotal_iff_remotalitySet_eq_univ`: remotal subsets of a pseudometric space.
- `PaperLib.Metric.IsMaxChebyshevPoint`, `PaperLib.Metric.isMaxChebyshevPoint_def`,
  `PaperLib.Metric.isMaxChebyshevPoint_iff`: points admitting a unique farthest point in a subset.
- `PaperLib.Metric.IsUniquelyRemotal`, `PaperLib.Metric.isUniquelyRemotal_def`,
  `PaperLib.Metric.isUniquelyRemotal_iff`, `PaperLib.Metric.IsUniquelyRemotal.isRemotal`,
  `PaperLib.Metric.IsUniquelyRemotal.subsingleton_contactSet`: uniquely remotal subsets.
- `PaperLib.Metric.farthestPoint`, `PaperLib.Metric.farthestPoint_def`,
  `PaperLib.Metric.farthestPoint_mem`,
  `PaperLib.Metric.farthestPoint_eq_of_mem_circumcenterContactSet`,
  `PaperLib.Metric.norm_sub_farthestPoint`, `PaperLib.Metric.farthestPoint_eq_of_norm_eq`:
  canonical farthest-point map and its uniqueness API.
- `PaperLib.Metric.sliceComplement`, `PaperLib.Metric.sliceComplement_def`,
  `PaperLib.Metric.mem_sliceComplement`, `PaperLib.Metric.sliceComplement_subset`,
  `PaperLib.Metric.sliceComplement_mono`,
  `PaperLib.Metric.sliceComplement_eq_empty_of_le_zero`: upper distance slice complements.
- `PaperLib.Metric.IsXCompact`, `PaperLib.Metric.isXCompact_def`, `PaperLib.Metric.isXCompact_iff`,
  `PaperLib.Metric.IsXCompact.attains_circumradius`,
  `PaperLib.Metric.IsXCompact.isMaxChebyshevPoint`: $x$-compactness and existence/uniqueness of
  farthest points in Banach spaces.
- `PaperLib.Metric.IsUniquelyRemotal.subsingleton_of_segment_seq`: Hahn--Banach segment rigidity
  theorem for uniquely remotal sets admitting a circumcenter.
- `PaperLib.Metric.isUniquelyRemotal_singleton`, `PaperLib.Metric.isCircumcenter_singleton_iff`,
  `PaperLib.Metric.isRemotal_Icc_real`, `PaperLib.Metric.isCircumcenter_midpoint_Icc_real`,
  `PaperLib.Metric.not_isMaxChebyshevPoint_midpoint_Icc_real`,
  `PaperLib.Metric.not_isUniquelyRemotal_Icc_real`,
  `PaperLib.Metric.circumradius_Ioo_zero_one_zero`, `PaperLib.Metric.not_isRemotal_Ioo_real`,
  `PaperLib.Metric.hilbertHalfBasisSet`, `PaperLib.Metric.hilbertHalfBasisSet_nonempty`,
  `PaperLib.Metric.isClosed_hilbertHalfBasisSet`, `PaperLib.Metric.isBounded_hilbertHalfBasisSet`,
  `PaperLib.Metric.circumradius_hilbertHalfBasisSet_zero`,
  `PaperLib.Metric.circumcenterContactSet_hilbertHalfBasisSet_zero`,
  `PaperLib.Metric.not_isRemotal_hilbertHalfBasisSet`: positive and negative benchmark witnesses.
-/

public section

open Filter Metric Set
open scoped Topology ENNReal

namespace PaperLib.Metric

/-! ### Normed-Space Bridges for Circumradius, Contact Sets, and Circumcenters -/

section SeminormedBridges

variable {X : Type*} [SeminormedAddCommGroup X]

/-- In a seminormed additive commutative group, the circumradius of `G` about `x` equals the
supremum of `‖x - e‖` over `e ∈ G`. -/
theorem circumradius_eq_sSup_norm_sub (G : Set X) (x : X) :
    circumradius G x = sSup ((fun e ↦ ‖x - e‖) '' G) := by
  simp only [circumradius_def, dist_eq_norm]

/-- In a seminormed additive commutative group, `e` belongs to `circumcenterContactSet G x` if and
only if `e ∈ G` and `‖x - e‖ = circumradius G x`. -/
theorem mem_circumcenterContactSet_norm {G : Set X} {x e : X} :
    e ∈ circumcenterContactSet G x ↔ e ∈ G ∧ ‖x - e‖ = circumradius G x := by
  simp only [mem_circumcenterContactSet, dist_eq_norm]

end SeminormedBridges

section PseudoMetricBridges

variable {X : Type*} [PseudoMetricSpace X]

/-- A point `c` in a pseudometric space is a circumcenter of `E` if and only if
`circumradius E c` attains the infimum of `circumradius E` over the ambient space. -/
theorem isCircumcenter_iff_circumradius_eq_sInf {E : Set X} {c : X} :
    IsCircumcenter E c ↔ circumradius E c = sInf (Set.range (circumradius E)) := by
  have hne : (Set.range (circumradius E)).Nonempty :=
    ⟨circumradius E c, Set.mem_range_self c⟩
  have hbdd : BddBelow (Set.range (circumradius E)) :=
    ⟨0, forall_mem_range.2 (circumradius_nonneg E)⟩
  rw [isCircumcenter_iff]
  refine ⟨fun hc ↦ le_antisymm
    (le_csInf hne (forall_mem_range.2 hc))
    (csInf_le hbdd (Set.mem_range_self c)), fun h x ↦ ?_⟩
  rw [h]
  exact csInf_le hbdd (Set.mem_range_self x)

end PseudoMetricBridges

/-! ### Remotality, Maximal Chebyshev Points, and Uniquely Remotal Sets -/

section RemotalDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- The remotality set of `G ⊆ X`: the set of points `x : X` for which `G` attains its
circumradius about `x`. -/
def remotalitySet (G : Set X) : Set X :=
  {x : X | (circumcenterContactSet G x).Nonempty}

/-- Definitional unfolding of `PaperLib.Metric.remotalitySet`. -/
theorem remotalitySet_def (G : Set X) :
    remotalitySet G = {x : X | (circumcenterContactSet G x).Nonempty} := by
  rfl

/-- Membership criterion for `PaperLib.Metric.remotalitySet`. -/
@[simp, grind =]
theorem mem_remotalitySet {G : Set X} {x : X} :
    x ∈ remotalitySet G ↔ (circumcenterContactSet G x).Nonempty := by
  rfl

/-- A subset `G ⊆ X` is *remotal* if it is nonempty, bounded, and every `x : X` admits at least
one farthest point in `G`. -/
def IsRemotal (G : Set X) : Prop :=
  G.Nonempty ∧ Bornology.IsBounded G ∧ ∀ x : X, (circumcenterContactSet G x).Nonempty

/-- Definitional unfolding of `PaperLib.Metric.IsRemotal`. -/
theorem isRemotal_def (G : Set X) :
    IsRemotal G =
      (G.Nonempty ∧ Bornology.IsBounded G ∧ ∀ x : X, (circumcenterContactSet G x).Nonempty) := by
  rfl

/-- Characterization of `PaperLib.Metric.IsRemotal`. -/
theorem isRemotal_iff {G : Set X} :
    IsRemotal G ↔
      G.Nonempty ∧ Bornology.IsBounded G ∧ ∀ x : X, (circumcenterContactSet G x).Nonempty := by
  rfl

/-- A subset `G ⊆ X` is remotal if and only if it is nonempty, bounded, and its remotality set
equals `Set.univ`. -/
theorem isRemotal_iff_remotalitySet_eq_univ {G : Set X} :
    IsRemotal G ↔ G.Nonempty ∧ Bornology.IsBounded G ∧ remotalitySet G = Set.univ := by
  simp only [isRemotal_iff, eq_univ_iff_forall, mem_remotalitySet]

/-- A point `x : X` is a *maximal Chebyshev point* of `G ⊆ X` if `G` has a unique farthest point
from `x`. -/
@[expose] def IsMaxChebyshevPoint (G : Set X) (x : X) : Prop :=
  ∃! e : X, e ∈ circumcenterContactSet G x

/-- Definitional unfolding of `PaperLib.Metric.IsMaxChebyshevPoint`. -/
theorem isMaxChebyshevPoint_def (G : Set X) (x : X) :
    IsMaxChebyshevPoint G x = (∃! e : X, e ∈ circumcenterContactSet G x) := by
  rfl

/-- Characterization of `PaperLib.Metric.IsMaxChebyshevPoint`. -/
theorem isMaxChebyshevPoint_iff {G : Set X} {x : X} :
    IsMaxChebyshevPoint G x ↔ ∃! e : X, e ∈ circumcenterContactSet G x := by
  rfl

/-- A subset `G ⊆ X` is *uniquely remotal* if it is nonempty, bounded, and every `x : X` is a
maximal Chebyshev point of `G`. -/
@[expose] def IsUniquelyRemotal (G : Set X) : Prop :=
  G.Nonempty ∧ Bornology.IsBounded G ∧ ∀ x : X, IsMaxChebyshevPoint G x

/-- Definitional unfolding of `PaperLib.Metric.IsUniquelyRemotal`. -/
theorem isUniquelyRemotal_def (G : Set X) :
    IsUniquelyRemotal G =
      (G.Nonempty ∧ Bornology.IsBounded G ∧ ∀ x : X, IsMaxChebyshevPoint G x) := by
  rfl

/-- Characterization of `PaperLib.Metric.IsUniquelyRemotal`. -/
theorem isUniquelyRemotal_iff {G : Set X} :
    IsUniquelyRemotal G ↔
      G.Nonempty ∧ Bornology.IsBounded G ∧ ∀ x : X, IsMaxChebyshevPoint G x := by
  rfl

/-- Every uniquely remotal subset is remotal. -/
theorem IsUniquelyRemotal.isRemotal {G : Set X} (hG : IsUniquelyRemotal G) :
    IsRemotal G :=
  ⟨hG.1, hG.2.1, fun x ↦ (hG.2.2 x).exists⟩

/-- In a uniquely remotal subset `G`, the contact set about every `x : X` is a subsingleton. -/
theorem IsUniquelyRemotal.subsingleton_contactSet {G : Set X} (hG : IsUniquelyRemotal G)
    (x : X) : (circumcenterContactSet G x).Subsingleton :=
  fun _ ha _ hb ↦ (hG.2.2 x).unique ha hb

/-- The canonical farthest-point selection `G` of a uniquely remotal subset `G` at `x : X`. -/
noncomputable def farthestPoint (G : Set X) (hG : IsUniquelyRemotal G) (x : X) : G :=
  ⟨Classical.choose (hG.2.2 x).exists, (Classical.choose_spec (hG.2.2 x).exists).1⟩

/-- Definitional unfolding of `PaperLib.Metric.farthestPoint`. -/
theorem farthestPoint_def (G : Set X) (hG : IsUniquelyRemotal G) (x : X) :
    farthestPoint G hG x =
      ⟨Classical.choose (hG.2.2 x).exists, (Classical.choose_spec (hG.2.2 x).exists).1⟩ := by
  rfl

/-- The value `farthestPoint G hG x` belongs to `circumcenterContactSet G x`. -/
theorem farthestPoint_mem (G : Set X) (hG : IsUniquelyRemotal G) (x : X) :
    (farthestPoint G hG x : X) ∈ circumcenterContactSet G x :=
  Classical.choose_spec (hG.2.2 x).exists

/-- Any member of `circumcenterContactSet G x` equals `farthestPoint G hG x`. -/
theorem farthestPoint_eq_of_mem_circumcenterContactSet {G : Set X}
    (hG : IsUniquelyRemotal G) {x e : X} (he : e ∈ circumcenterContactSet G x) :
    (farthestPoint G hG x : X) = e :=
  (hG.2.2 x).unique (farthestPoint_mem G hG x) he

end RemotalDefinitions

section FarthestPointNorm

variable {X : Type*} [SeminormedAddCommGroup X]

/-- In a seminormed additive commutative group, `‖x - (farthestPoint G hG x : X)‖` equals
`circumradius G x`. -/
theorem norm_sub_farthestPoint (G : Set X) (hG : IsUniquelyRemotal G) (x : X) :
    ‖x - (farthestPoint G hG x : X)‖ = circumradius G x :=
  (mem_circumcenterContactSet_norm.1 (farthestPoint_mem G hG x)).2

/-- Any point `e ∈ G` satisfying `‖x - e‖ = circumradius G x` equals `farthestPoint G hG x`. -/
theorem farthestPoint_eq_of_norm_eq {G : Set X} (hG : IsUniquelyRemotal G) {x e : X}
    (he : e ∈ G) (hnorm : ‖x - e‖ = circumradius G x) :
    (farthestPoint G hG x : X) = e :=
  farthestPoint_eq_of_mem_circumcenterContactSet hG
    (mem_circumcenterContactSet_norm.2 ⟨he, hnorm⟩)

end FarthestPointNorm

/-! ### $x$-Compactness and Attainment of Farthest Points -/

section XCompactness

variable {X : Type*} [SeminormedAddCommGroup X]

/-- The upper distance slice complement of `E` about `x` at threshold `t`:
`E \ {y : X | ‖y - x‖ ≤ circumradius E x - t}`. -/
def sliceComplement (E : Set X) (x : X) (t : ℝ) : Set X :=
  E \ {y : X | ‖y - x‖ ≤ circumradius E x - t}

/-- Definitional unfolding of `PaperLib.Metric.sliceComplement`. -/
theorem sliceComplement_def (E : Set X) (x : X) (t : ℝ) :
    sliceComplement E x t = E \ {y : X | ‖y - x‖ ≤ circumradius E x - t} := by
  rfl

/-- Membership criterion for `PaperLib.Metric.sliceComplement`. -/
@[simp, grind =]
theorem mem_sliceComplement {E : Set X} {x y : X} {t : ℝ} :
    y ∈ sliceComplement E x t ↔ y ∈ E ∧ circumradius E x - t < ‖y - x‖ := by
  simp only [sliceComplement, Set.mem_sdiff, mem_ofPred_eq, not_le]

/-- Every slice complement `sliceComplement E x t` is a subset of `E`. -/
theorem sliceComplement_subset (E : Set X) (x : X) (t : ℝ) :
    sliceComplement E x t ⊆ E :=
  sdiff_subset

/-- Monotonicity of `sliceComplement E x t` with respect to `t`. -/
theorem sliceComplement_mono {E : Set X} {x : X} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    sliceComplement E x t₁ ⊆ sliceComplement E x t₂ := by
  intro y hy
  rw [mem_sliceComplement] at hy ⊢
  exact ⟨hy.1, lt_of_le_of_lt (sub_le_sub_left ht _) hy.2⟩

/-- For a bounded set `E` and `t ≤ 0`, `sliceComplement E x t` is empty. -/
theorem sliceComplement_eq_empty_of_le_zero {E : Set X} (hbdd : Bornology.IsBounded E)
    (x : X) {t : ℝ} (ht : t ≤ 0) : sliceComplement E x t = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_sliceComplement] at hy
  have hle : ‖y - x‖ ≤ circumradius E x := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact dist_le_circumradius hbdd hy.1 x
  linarith

/-- A subset `E ⊆ X` is *$x$-compact* if the diameters of `sliceComplement E x (1 / (n + 1))`
converge to `0` as `n → ∞`. -/
def IsXCompact (E : Set X) (x : X) : Prop :=
  Tendsto (fun n : ℕ ↦ diam (sliceComplement E x (1 / ((n : ℝ) + 1)))) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.Metric.IsXCompact`. -/
theorem isXCompact_def (E : Set X) (x : X) :
    IsXCompact E x =
      Tendsto (fun n : ℕ ↦ diam (sliceComplement E x (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
  rfl

/-- Characterization of `PaperLib.Metric.IsXCompact`. -/
theorem isXCompact_iff {E : Set X} {x : X} :
    IsXCompact E x ↔
      Tendsto (fun n : ℕ ↦ diam (sliceComplement E x (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
  rfl

private lemma sliceComplement_nonempty_of_pos {E : Set X} (hE_ne : E.Nonempty)
    (x : X) {t : ℝ} (ht : 0 < t) : (sliceComplement E x t).Nonempty := by
  have himg : ((fun e ↦ ‖x - e‖) '' E).Nonempty := hE_ne.image _
  have hlt : circumradius E x - t < sSup ((fun e ↦ ‖x - e‖) '' E) := by
    rw [← circumradius_eq_sSup_norm_sub]
    linarith
  obtain ⟨_, ⟨y, hyE, rfl⟩, hy⟩ := exists_lt_of_lt_csSup himg hlt
  refine ⟨y, mem_sliceComplement.2 ⟨hyE, ?_⟩⟩
  rwa [norm_sub_rev]

end XCompactness

section XCompactnessComplete

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

/-- If `E` is a nonempty, closed, bounded subset of a Banach space and is `x`-compact, then `E`
attains its circumradius about `x`. -/
theorem IsXCompact.attains_circumradius {E : Set X} (hE_ne : E.Nonempty)
    (hE_closed : IsClosed E) (hE_bdd : Bornology.IsBounded E) {x : X}
    (hx : IsXCompact E x) :
    (circumcenterContactSet E x).Nonempty := by
  let S : ℕ → Set X := fun n ↦ sliceComplement E x (1 / ((n : ℝ) + 1))
  have hS_ne : ∀ n : ℕ, (S n).Nonempty := fun n ↦
    sliceComplement_nonempty_of_pos hE_ne x (by positivity)
  choose y hy using hS_ne
  have hy_cauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hx) ε hε
    have hdiamN : diam (S N) < ε := by
      have h0 := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg] at h0
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hym : y m ∈ S N := sliceComplement_mono hm_le (hy m)
    have hyn : y n ∈ S N := sliceComplement_mono hn_le (hy n)
    have hbddN : Bornology.IsBounded (S N) :=
      hE_bdd.subset (sliceComplement_subset E x _)
    exact (dist_le_diam_of_mem hbddN hym hyn).trans_lt hdiamN
  obtain ⟨e, heE, hlim⟩ :=
    cauchySeq_tendsto_of_isComplete hE_closed.isComplete (fun n ↦ (hy n).1) hy_cauchy
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖y n - x‖) atTop (𝓝 ‖e - x‖) :=
    (continuous_id.sub continuous_const).norm.continuousAt.tendsto.comp hlim
  have hlower : ∀ n : ℕ, circumradius E x - 1 / ((n : ℝ) + 1) ≤ ‖y n - x‖ :=
    fun n ↦ (mem_sliceComplement.1 (hy n)).2.le
  have hupper : ∀ n : ℕ, ‖y n - x‖ ≤ circumradius E x := fun n ↦ by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact dist_le_circumradius hE_bdd (hy n).1 x
  have hrad_lim : Tendsto (fun n : ℕ ↦ ‖y n - x‖) atTop (𝓝 (circumradius E x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlower hupper
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := circumradius E x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have he_norm : ‖x - e‖ = circumradius E x := by
    rw [norm_sub_rev]
    exact tendsto_nhds_unique hnorm_lim hrad_lim
  exact ⟨e, mem_circumcenterContactSet_norm.2 ⟨heE, he_norm⟩⟩

/-- If `E` is a nonempty, closed, bounded subset of a Banach space and is `x`-compact, then `x`
is a maximal Chebyshev point of `E`. -/
theorem IsXCompact.isMaxChebyshevPoint {E : Set X} (hE_ne : E.Nonempty)
    (hE_closed : IsClosed E) (hE_bdd : Bornology.IsBounded E) {x : X}
    (hx : IsXCompact E x) :
    IsMaxChebyshevPoint E x := by
  obtain ⟨e, he⟩ := hx.attains_circumradius hE_ne hE_closed hE_bdd
  refine ⟨e, he, fun e' he' ↦ ?_⟩
  rw [mem_circumcenterContactSet_norm] at he he'
  have hle : ∀ n : ℕ, dist e' e ≤ diam (sliceComplement E x (1 / ((n : ℝ) + 1))) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have he_mem : e ∈ sliceComplement E x (1 / ((n : ℝ) + 1)) := by
      refine mem_sliceComplement.2 ⟨he.1, ?_⟩
      rw [norm_sub_rev, he.2]
      linarith
    have he'_mem : e' ∈ sliceComplement E x (1 / ((n : ℝ) + 1)) := by
      refine mem_sliceComplement.2 ⟨he'.1, ?_⟩
      rw [norm_sub_rev, he'.2]
      linarith
    exact dist_le_diam_of_mem (hE_bdd.subset (sliceComplement_subset E x _)) he'_mem he_mem
  have hdist0 : dist e' e ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hx hle
  exact dist_eq_zero.1 (le_antisymm hdist0 dist_nonneg)

end XCompactnessComplete

/-! ### Hahn--Banach Segment Theorem for Uniquely Remotal Sets -/

section HahnBanachSegment

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `E` is a uniquely remotal subset of a real normed space admitting a circumcenter `c` such
that for every `y ≠ c` with `q(c) ∈ [c, y]` (where `q(x) = (farthestPoint E hE x : X)`), there
exists a sequence `u : ℕ → X` in `[c, y] \ {c}` converging to `c` along which `q(u n) → q(c)`,
then `E` is a subsingleton. -/
theorem IsUniquelyRemotal.subsingleton_of_segment_seq
    {E : Set X} (hE : IsUniquelyRemotal E) {c : X} (hc : IsCircumcenter E c)
    (hseg : ∀ y : X, y ≠ c → (farthestPoint E hE c : X) ∈ segment ℝ c y →
      ∃ u : ℕ → X, (∀ n : ℕ, u n ∈ segment ℝ c y) ∧ (∀ n : ℕ, u n ≠ c) ∧
        Tendsto u atTop (𝓝 c) ∧
        Tendsto (fun n : ℕ ↦ (farthestPoint E hE (u n) : X)) atTop
          (𝓝 (farthestPoint E hE c : X))) :
    E.Subsingleton := by
  rw [isCircumcenter_iff] at hc
  by_contra hne
  rw [Set.not_subsingleton_iff] at hne
  obtain ⟨e₁, he₁, e₂, he₂, he₁₂⟩ := hne
  have hR_pos : 0 < circumradius E c := by
    have h12 : 0 < ‖e₁ - e₂‖ := norm_pos_iff.2 (sub_ne_zero.2 he₁₂)
    have htri : ‖e₁ - e₂‖ ≤ ‖e₁ - c‖ + ‖c - e₂‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (e₁ - c) (c - e₂)
    have h1c : ‖e₁ - c‖ ≤ circumradius E c := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact dist_le_circumradius hE.2.1 he₁ c
    have h2c : ‖c - e₂‖ ≤ circumradius E c := by
      rw [← dist_eq_norm]
      exact dist_le_circumradius hE.2.1 he₂ c
    linarith
  have hfc_ne : (farthestPoint E hE c : X) ≠ c := by
    intro heq
    have hnorm := norm_sub_farthestPoint E hE c
    rw [heq, sub_self, norm_zero] at hnorm
    linarith
  obtain ⟨u, hu_mem, hu_ne, hu_lim, hq_lim⟩ :=
    hseg (farthestPoint E hE c : X) hfc_ne (right_mem_segment ℝ c _)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hu_lim) (circumradius E c) hR_pos
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hq_lim) (circumradius E c) hR_pos
  let N : ℕ := max N₁ N₂
  have huN_lt : ‖u N - c‖ < circumradius E c := by
    have hd := hN₁ N (le_max_left N₁ N₂)
    rwa [dist_eq_norm] at hd
  have hN' : ‖(farthestPoint E hE (u N) : X) - (farthestPoint E hE c : X)‖ <
      circumradius E c := by
    have hd := hN₂ N (le_max_right N₁ N₂)
    rwa [dist_eq_norm] at hd
  have hyE : (farthestPoint E hE (u N) : X) ∈ E := (farthestPoint E hE (u N)).2
  have hyc : ‖(farthestPoint E hE (u N) : X) - c‖ ≤ circumradius E c := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact dist_le_circumradius hE.2.1 hyE c
  have hyu : circumradius E c ≤ ‖(farthestPoint E hE (u N) : X) - u N‖ := by
    have h1 : circumradius E c ≤ circumradius E (u N) := hc (u N)
    have h2 : ‖u N - (farthestPoint E hE (u N) : X)‖ = circumradius E (u N) :=
      norm_sub_farthestPoint E hE (u N)
    rw [norm_sub_rev] at h2
    exact h1.trans_eq h2.symm
  have hyu_ne : ‖(farthestPoint E hE (u N) : X) - u N‖ ≠ 0 :=
    (hR_pos.trans_le hyu).ne'
  obtain ⟨g, hg_norm, hg_val⟩ :=
    exists_dual_vector ℝ ((farthestPoint E hE (u N) : X) - u N) hyu_ne
  change g ((farthestPoint E hE (u N) : X) - u N) =
    ‖(farthestPoint E hE (u N) : X) - u N‖ at hg_val
  obtain ⟨a, t, _, ht, hat, hu_eq⟩ := hu_mem N
  have huc_vec : u N - c = t • ((farthestPoint E hE c : X) - c) := by
    calc u N - c
        = (a • c + t • (farthestPoint E hE c : X)) - (1 : ℝ) • c := by
            rw [hu_eq, one_smul]
      _ = (a • c + t • (farthestPoint E hE c : X)) - (a + t) • c := by rw [hat]
      _ = t • ((farthestPoint E hE c : X) - c) := by
            rw [add_smul, smul_sub]
            abel
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht fun ht0 ↦ hu_ne N ?_
    have hzero : u N - c = 0 := by rw [huc_vec, ← ht0, zero_smul]
    exact sub_eq_zero.1 hzero
  have ha_pos : 0 < a := by
    have hnorm_z : ‖(farthestPoint E hE c : X) - c‖ = circumradius E c := by
      rw [norm_sub_rev]
      exact norm_sub_farthestPoint E hE c
    have hmul : t * circumradius E c < 1 * circumradius E c := by
      calc t * circumradius E c
          = ‖t‖ * ‖(farthestPoint E hE c : X) - c‖ := by
              rw [Real.norm_of_nonneg ht, hnorm_z]
        _ = ‖u N - c‖ := by rw [← norm_smul, huc_vec]
        _ < 1 * circumradius E c := by simpa only [one_mul] using huN_lt
    have ht_lt : t < 1 := lt_of_mul_lt_mul_right hmul hR_pos.le
    linarith
  have hzu_vec : (farthestPoint E hE c : X) - u N =
      a • ((farthestPoint E hE c : X) - c) := by
    calc (farthestPoint E hE c : X) - u N
        = (1 : ℝ) • (farthestPoint E hE c : X) -
            (a • c + t • (farthestPoint E hE c : X)) := by rw [hu_eq, one_smul]
      _ = (a + t) • (farthestPoint E hE c : X) -
            (a • c + t • (farthestPoint E hE c : X)) := by rw [hat]
      _ = a • ((farthestPoint E hE c : X) - c) := by
            rw [add_smul, smul_sub]
            abel
  have hgyc : g ((farthestPoint E hE (u N) : X) - c) ≤ circumradius E c := by
    calc g ((farthestPoint E hE (u N) : X) - c)
        ≤ ‖g ((farthestPoint E hE (u N) : X) - c)‖ := Real.le_norm_self _
      _ ≤ ‖g‖ * ‖(farthestPoint E hE (u N) : X) - c‖ := g.le_opNorm _
      _ = ‖(farthestPoint E hE (u N) : X) - c‖ := by rw [hg_norm, one_mul]
      _ ≤ circumradius E c := hyc
  have hgzc : g ((farthestPoint E hE c : X) - c) ≤ 0 := by
    have hid : (farthestPoint E hE (u N) : X) - u N =
        ((farthestPoint E hE (u N) : X) - c) -
          t • ((farthestPoint E hE c : X) - c) := by
      rw [← huc_vec]
      abel
    have hmap : g ((farthestPoint E hE (u N) : X) - u N) =
        g ((farthestPoint E hE (u N) : X) - c) -
          t * g ((farthestPoint E hE c : X) - c) := by
      rw [hid, map_sub, map_smul, smul_eq_mul]
    have hmul : t * g ((farthestPoint E hE c : X) - c) ≤ 0 := by
      linarith [hg_val, hyu]
    exact nonpos_of_mul_nonpos_right hmul ht_pos
  have hR_le_yz : circumradius E c ≤
      ‖(farthestPoint E hE (u N) : X) - (farthestPoint E hE c : X)‖ := by
    have hid : (farthestPoint E hE (u N) : X) - u N =
        ((farthestPoint E hE (u N) : X) - (farthestPoint E hE c : X)) +
          a • ((farthestPoint E hE c : X) - c) := by
      rw [← hzu_vec]
      abel
    have hmap : g ((farthestPoint E hE (u N) : X) - u N) =
        g ((farthestPoint E hE (u N) : X) - (farthestPoint E hE c : X)) +
          a * g ((farthestPoint E hE c : X) - c) := by
      rw [hid, map_add, map_smul, smul_eq_mul]
    have hnonpos : a * g ((farthestPoint E hE c : X) - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha_pos.le hgzc
    have hgyz : g ((farthestPoint E hE (u N) : X) - (farthestPoint E hE c : X)) ≤
        ‖(farthestPoint E hE (u N) : X) - (farthestPoint E hE c : X)‖ := by
      calc g ((farthestPoint E hE (u N) : X) - (farthestPoint E hE c : X))
          ≤ ‖g ((farthestPoint E hE (u N) : X) - (farthestPoint E hE c : X))‖ :=
              Real.le_norm_self _
        _ ≤ ‖g‖ * ‖(farthestPoint E hE (u N) : X) - (farthestPoint E hE c : X)‖ :=
              g.le_opNorm _
        _ = ‖(farthestPoint E hE (u N) : X) - (farthestPoint E hE c : X)‖ := by
              rw [hg_norm, one_mul]
    linarith [hg_val, hyu]
  exact absurd (hR_le_yz.trans_lt hN') (lt_irrefl _)

end HahnBanachSegment

/-! ### Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- Every singleton `{a}` in a pseudometric space is uniquely remotal. -/
theorem isUniquelyRemotal_singleton {X : Type*} [PseudoMetricSpace X] (a : X) :
    IsUniquelyRemotal ({a} : Set X) := by
  refine ⟨singleton_nonempty a, Bornology.isBounded_singleton, fun x ↦ ?_⟩
  refine ⟨a, ⟨mem_singleton a, (circumradius_singleton a x).symm⟩, fun e he ↦ he.1⟩

/-- Every singleton `{a}` in a real normed space satisfies all hypotheses of
`IsUniquelyRemotal.subsingleton_of_segment_seq` at its circumcenter `a`. -/
private theorem subsingleton_of_segment_seq_singleton_witness {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (a : X) :
    ∀ y : X, y ≠ a →
      (farthestPoint ({a} : Set X) (isUniquelyRemotal_singleton a) a : X) ∈ segment ℝ a y →
      ∃ u : ℕ → X, (∀ n : ℕ, u n ∈ segment ℝ a y) ∧ (∀ n : ℕ, u n ≠ a) ∧
        Tendsto u atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ ↦
          (farthestPoint ({a} : Set X) (isUniquelyRemotal_singleton a) (u n) : X)) atTop
          (𝓝 (farthestPoint ({a} : Set X) (isUniquelyRemotal_singleton a) a : X)) := by
  intro y hya _
  let u : ℕ → X := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • a + (1 / ((n : ℝ) + 2)) • y
  refine ⟨u, fun n ↦ ?_, fun n ↦ ?_, ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) :=
      sub_nonneg.2 (div_le_one_of_le₀ (by linarith) hn_pos.le)
    have h2 : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨1 - 1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 2), h1, h2, by ring, rfl⟩
  · intro heq
    have hsub : u n - a = (1 / ((n : ℝ) + 2)) • (y - a) := by
      dsimp only [u]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hzero : (1 / ((n : ℝ) + 2)) • (y - a) = 0 := by rw [← hsub, heq, sub_self]
    rcases smul_eq_zero.1 hzero with hinv | hy0
    · exact absurd hinv (one_div_ne_zero (by positivity))
    · exact hya (sub_eq_zero.1 hy0)
  · have hlim1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_lim : Tendsto u atTop (𝓝 ((1 - 0 : ℝ) • a + (0 : ℝ) • y)) :=
      (hlim1.smul_const a).add (hlim2.smul_const y)
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using hu_lim
  · have hconst :
        (fun n : ℕ ↦
          (farthestPoint ({a} : Set X) (isUniquelyRemotal_singleton a) (u n) : X)) =
        fun _ ↦ (farthestPoint ({a} : Set X) (isUniquelyRemotal_singleton a) a : X) := by
      ext n
      have h1 : (farthestPoint ({a} : Set X) (isUniquelyRemotal_singleton a) (u n) : X) = a :=
        (farthestPoint_mem ({a} : Set X) (isUniquelyRemotal_singleton a) (u n)).1
      have h2 : (farthestPoint ({a} : Set X) (isUniquelyRemotal_singleton a) a : X) = a :=
        (farthestPoint_mem ({a} : Set X) (isUniquelyRemotal_singleton a) a).1
      exact h1.trans h2.symm
    rw [hconst]
    exact tendsto_const_nhds

/-- In a metric space, `c` is a circumcenter of `{a}` if and only if `c = a`. -/
theorem isCircumcenter_singleton_iff {X : Type*} [MetricSpace X] (a c : X) :
    IsCircumcenter ({a} : Set X) c ↔ c = a := by
  rw [isCircumcenter_iff]
  refine ⟨fun hc ↦ ?_, fun hca x ↦ ?_⟩
  · have hle : circumradius ({a} : Set X) c ≤ circumradius ({a} : Set X) a := hc a
    rw [circumradius_singleton, circumradius_singleton, dist_self] at hle
    exact dist_eq_zero.1 (le_antisymm hle dist_nonneg)
  · rw [hca]
    simp [circumradius_singleton]

/-- Every nonempty closed real interval `Set.Icc a b` (`a ≤ b`) is remotal in `ℝ`. -/
theorem isRemotal_Icc_real {a b : ℝ} (hab : a ≤ b) :
    IsRemotal (Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := nonempty_Icc.2 hab
  have hbdd : Bornology.IsBounded (Set.Icc a b) := isBounded_Icc a b
  refine ⟨hne, hbdd, fun x ↦ ?_⟩
  obtain ⟨e, he, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_const.dist continuous_id).continuousOn
  refine ⟨e, he, le_antisymm (dist_le_circumradius hbdd he x) ?_⟩
  exact circumradius_le hne fun y hy ↦ hmax hy

/-- The midpoint `(a + b) / 2` is a circumcenter of `Set.Icc a b` whenever `a ≤ b`. -/
theorem isCircumcenter_midpoint_Icc_real {a b : ℝ} (hab : a ≤ b) :
    IsCircumcenter (Set.Icc a b) ((a + b) / 2) := by
  rw [isCircumcenter_iff]
  intro x
  have hne : (Set.Icc a b).Nonempty := nonempty_Icc.2 hab
  have hbdd : Bornology.IsBounded (Set.Icc a b) := isBounded_Icc a b
  have hmid : circumradius (Set.Icc a b) ((a + b) / 2) ≤ (b - a) / 2 := by
    refine circumradius_le hne fun y hy ↦ ?_
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have ha : dist x a ≤ circumradius (Set.Icc a b) x :=
    dist_le_circumradius hbdd (left_mem_Icc.2 hab) x
  have hb : dist x b ≤ circumradius (Set.Icc a b) x :=
    dist_le_circumradius hbdd (right_mem_Icc.2 hab) x
  have htri : b - a ≤ dist x a + dist x b := by
    have h := dist_triangle_left a b x
    rw [Real.dist_eq] at h
    linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  linarith

/-- For a non-degenerate closed interval `Set.Icc a b` (`a < b`), the midpoint `(a + b) / 2` is not
a maximal Chebyshev point because both endpoints attain the circumradius. -/
theorem not_isMaxChebyshevPoint_midpoint_Icc_real {a b : ℝ} (hab : a < b) :
    ¬ IsMaxChebyshevPoint (Set.Icc a b) ((a + b) / 2) := by
  intro h
  have hne : (Set.Icc a b).Nonempty := nonempty_Icc.2 hab.le
  have hrad : circumradius (Set.Icc a b) ((a + b) / 2) = (b - a) / 2 := by
    refine le_antisymm ?_ ?_
    · refine circumradius_le hne fun y hy ↦ ?_
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · have hb : dist ((a + b) / 2) b ≤ circumradius (Set.Icc a b) ((a + b) / 2) :=
        dist_le_circumradius (isBounded_Icc a b) (right_mem_Icc.2 hab.le) ((a + b) / 2)
      rw [Real.dist_eq, abs_of_neg (by linarith)] at hb
      linarith
  have ha_mem : a ∈ circumcenterContactSet (Set.Icc a b) ((a + b) / 2) := by
    refine ⟨left_mem_Icc.2 hab.le, ?_⟩
    rw [hrad, Real.dist_eq, abs_of_pos (by linarith)]
    ring
  have hb_mem : b ∈ circumcenterContactSet (Set.Icc a b) ((a + b) / 2) := by
    refine ⟨right_mem_Icc.2 hab.le, ?_⟩
    rw [hrad, Real.dist_eq, abs_of_neg (by linarith)]
    ring
  exact hab.ne (h.unique ha_mem hb_mem)

/-- Every non-degenerate closed real interval `Set.Icc a b` (`a < b`) is remotal yet fails to be
uniquely remotal. -/
theorem not_isUniquelyRemotal_Icc_real {a b : ℝ} (hab : a < b) :
    ¬ IsUniquelyRemotal (Set.Icc a b) :=
  fun h ↦ not_isMaxChebyshevPoint_midpoint_Icc_real hab (h.2.2 ((a + b) / 2))

/-- The circumradius of the open unit interval `Set.Ioo (0 : ℝ) 1` about `0` equals `1`. -/
theorem circumradius_Ioo_zero_one_zero :
    circumradius (Set.Ioo (0 : ℝ) 1) 0 = 1 := by
  have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.2 zero_lt_one
  have hbdd : Bornology.IsBounded (Set.Ioo (0 : ℝ) 1) := isBounded_Ioo 0 1
  refine le_antisymm ?_ ?_
  · refine circumradius_le hne fun y hy ↦ ?_
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hy.1]
    exact hy.2.le
  · by_contra! hlt
    have hr0 : 0 ≤ circumradius (Set.Ioo (0 : ℝ) 1) 0 := circumradius_nonneg _ _
    have hy : (circumradius (Set.Ioo (0 : ℝ) 1) 0 + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith, by linarith⟩
    have hle : dist (0 : ℝ) ((circumradius (Set.Ioo (0 : ℝ) 1) 0 + 1) / 2) ≤
        circumradius (Set.Ioo (0 : ℝ) 1) 0 :=
      dist_le_circumradius hbdd hy 0
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hy.1] at hle
    linarith

/-- The bounded open interval `Set.Ioo (0 : ℝ) 1` is not remotal in `ℝ`. -/
theorem not_isRemotal_Ioo_real :
    ¬ IsRemotal (Set.Ioo (0 : ℝ) 1) := by
  intro h
  obtain ⟨e, he, hdist⟩ := h.2.2 0
  rw [circumradius_Ioo_zero_one_zero, Real.dist_eq, zero_sub, abs_neg, abs_of_pos he.1] at hdist
  linarith [he.2]

/-- The scaled canonical unit vector sequence
`k ↦ (1 - 1 / (k + 2)) • lp.single 2 k 1` in `ℓ²(ℕ, ℝ)`, a closed bounded subset failing to
attain its circumradius about `0`. -/
noncomputable def hilbertHalfBasisSet : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Set.range (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • lp.single 2 k (1 : ℝ))

private noncomputable def hilbertHalfBasisPt (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (1 - 1 / ((k : ℝ) + 2)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)

private lemma norm_hilbertHalfBasisPt (k : ℕ) :
    ‖hilbertHalfBasisPt k‖ = 1 - 1 / ((k : ℝ) + 2) := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hpos : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by
    rw [sub_nonneg]
    exact div_le_one_of_le₀ (by linarith) hk2.le
  rw [hilbertHalfBasisPt, norm_smul, Real.norm_of_nonneg hpos,
    lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) k (1 : ℝ),
    norm_one, mul_one]

private lemma norm_hilbertHalfBasisPt_le_one (k : ℕ) :
    ‖hilbertHalfBasisPt k‖ ≤ 1 := by
  rw [norm_hilbertHalfBasisPt]
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]

private lemma half_le_dist_hilbertHalfBasisPt {j k : ℕ} (hjk : j ≠ k) :
    (1 / 2 : ℝ) ≤ dist (hilbertHalfBasisPt j) (hilbertHalfBasisPt k) := by
  rw [dist_eq_norm]
  have hcoord : (hilbertHalfBasisPt j - hilbertHalfBasisPt k) j = 1 - 1 / ((j : ℝ) + 2) := by
    simp only [hilbertHalfBasisPt, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) hjk,
      mul_zero, sub_zero, mul_one]
  have hle : ‖(hilbertHalfBasisPt j - hilbertHalfBasisPt k) j‖ ≤
      ‖hilbertHalfBasisPt j - hilbertHalfBasisPt k‖ :=
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ j
  rw [hcoord, Real.norm_eq_abs] at hle
  have hj2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hinv : 1 / ((j : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hj2
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / ((j : ℝ) + 2) := by linarith
  exact hhalf.trans ((le_abs_self _).trans hle)

/-- `hilbertHalfBasisSet` is nonempty. -/
theorem hilbertHalfBasisSet_nonempty : hilbertHalfBasisSet.Nonempty :=
  Set.range_nonempty _

/-- `hilbertHalfBasisSet` is closed in `ℓ²(ℕ, ℝ)`. -/
theorem isClosed_hilbertHalfBasisSet : IsClosed hilbertHalfBasisSet := by
  refine isSeqClosed_iff_isClosed.1 fun {u} {x} hu hlim ↦ ?_
  choose k hk using hu
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) (1 / 4) (by norm_num)
  have hconst : ∀ n ≥ N, u n = u N := by
    intro n hn
    have hdist : dist (u n) (u N) < 1 / 2 := by
      have hn' := hN n hn
      have hN' := hN N le_rfl
      linarith [dist_triangle_right (u n) (u N) x]
    rw [← hk n, ← hk N] at hdist
    change dist (hilbertHalfBasisPt (k n)) (hilbertHalfBasisPt (k N)) < 1 / 2 at hdist
    have hkn : k n = k N := by
      by_contra hne
      linarith [half_le_dist_hilbertHalfBasisPt hne]
    rw [← hk n, ← hk N, hkn]
  have hlim_const : Tendsto u atTop (𝓝 (u N)) :=
    tendsto_atTop_of_eventually_const hconst
  rw [tendsto_nhds_unique hlim hlim_const]
  exact ⟨k N, hk N⟩

/-- `hilbertHalfBasisSet` is bounded in `ℓ²(ℕ, ℝ)`. -/
theorem isBounded_hilbertHalfBasisSet : Bornology.IsBounded hilbertHalfBasisSet := by
  refine (isBounded_closedBall (x := (0 : lp (fun _ : ℕ ↦ ℝ) 2)) (r := 1)).subset ?_
  rintro _ ⟨k, rfl⟩
  rw [mem_closedBall_zero_iff]
  exact norm_hilbertHalfBasisPt_le_one k

/-- The circumradius of `hilbertHalfBasisSet` about `0` in `ℓ²(ℕ, ℝ)` equals `1`. -/
theorem circumradius_hilbertHalfBasisSet_zero :
    circumradius hilbertHalfBasisSet 0 = 1 := by
  refine le_antisymm ?_ ?_
  · refine circumradius_le hilbertHalfBasisSet_nonempty ?_
    rintro _ ⟨k, rfl⟩
    rw [dist_zero_left]
    exact norm_hilbertHalfBasisPt_le_one k
  · by_contra! hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    have hk12 : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmem : hilbertHalfBasisPt k ∈ hilbertHalfBasisSet := ⟨k, rfl⟩
    have hle : dist (0 : lp (fun _ : ℕ ↦ ℝ) 2) (hilbertHalfBasisPt k) ≤
        circumradius hilbertHalfBasisSet 0 :=
      dist_le_circumradius isBounded_hilbertHalfBasisSet hmem 0
    rw [dist_zero_left, norm_hilbertHalfBasisPt] at hle
    linarith

/-- The farthest-point contact set of `hilbertHalfBasisSet` about `0` is empty. -/
theorem circumcenterContactSet_hilbertHalfBasisSet_zero :
    circumcenterContactSet hilbertHalfBasisSet 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro _ ⟨⟨k, rfl⟩, hdist⟩
  rw [circumradius_hilbertHalfBasisSet_zero, dist_zero_left] at hdist
  change ‖hilbertHalfBasisPt k‖ = 1 at hdist
  rw [norm_hilbertHalfBasisPt] at hdist
  have hk2 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  linarith

/-- `hilbertHalfBasisSet` is a closed, bounded, nonempty subset of `ℓ²(ℕ, ℝ)` that fails to be
remotal. -/
theorem not_isRemotal_hilbertHalfBasisSet :
    ¬ IsRemotal hilbertHalfBasisSet := by
  intro h
  obtain ⟨y, hy⟩ := h.2.2 0
  rw [circumcenterContactSet_hilbertHalfBasisSet_zero] at hy
  exact notMem_empty y hy

end Witnesses

end PaperLib.Metric
