module

public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Finite Nets, Haar Packing Bounds, and Lipschitz Partitions of Unity

This module develops quantitative metric-geometry tools on totally bounded and compact subsets of
pseudometric spaces, finite-dimensional real normed spaces, and Euclidean spaces $\mathbb{R}^d$:

1. **Finite maximal separated nets** (`Metric.IsSeparatedBy.finite_of_totallyBounded`,
   `Metric.IsSeparatedBy.finite_of_isCompact`,
   `Metric.exists_finset_isSeparatedBy_net_of_totallyBounded`,
   `Metric.exists_finset_isSeparatedBy_net_of_isCompact`,
   `Metric.exists_indexed_isSeparatedBy_net_of_totallyBounded`,
   `Metric.exists_indexed_isSeparatedBy_net_of_isCompact`,
   `Metric.coveringNumber_le_of_finset_ball_cover`): every `s`-separated subset (`0 < s`) of a
   totally bounded set is finite, yielding finite and `Fin K`-indexed open-ball `s`-nets and an
   upper bound on `Metric.coveringNumber`.
2. **Haar ball-volume packing bounds** (`Metric.card_isSeparatedBy_subset_closedBall_le`,
   `Metric.card_isSeparatedBy_subset_closedBall_euclidean_le`,
   `Metric.card_ball_inter_isSeparatedBy_le`): in any finite-dimensional real normed space $F$,
   every finite $s$-separated subset contained in $\overline{B}(c, R)$ has cardinality at most
   $(1 + 2R/s)^{\dim F}$, giving the $(R/\varepsilon + 1)^d$ Euclidean net bound and the $4^d$
   local overlap bound at scale $3\varepsilon$.
3. **Tent Lipschitz partitions of unity** (`Metric.tentHat`, `Metric.tentPartitionDenom`,
   `Metric.tentPartitionWeight`, `Metric.exists_lipschitzPartitionOfUnity_of_compact`): normalized
   piecewise-linear tent weights around a $2\varepsilon$-separated net of a compact set
   $C \subset \mathbb{R}^d$, with clamped denominator so every weight is globally
   $(4^{d+2}/\varepsilon)$-Lipschitz, supported in $B(z_k, 3\varepsilon)$, has overlap at most
   $4^d$ everywhere, and sums to $1$ on $C$.
4. **Finite $L$-Lipschitz approximation bases** (`Metric.exists_lipschitzBasis_of_compact`): every
   compact $C \subset \mathbb{R}^d$, slope $L \ge 0$, and tolerance $\varepsilon > 0$ admit an
   explicit finite family of $[0, 1]$-valued globally $L$-Lipschitz functions of size at most
   $(1 + 4\,\mathrm{diam}(C) L / \varepsilon)^d (4^{d+3}/\varepsilon + 1)$ whose
   $[0, 1]$-weighted linear combinations uniformly approximate every $[0, 1]$-valued
   $L$-Lipschitz function on $C$ within $\varepsilon$.
5. **Concrete witnesses and sharpness** (`Metric.isCompact_unitInterval_euclidean`,
   `Metric.exists_lipschitzPartitionOfUnity_unitInterval`,
   `Metric.exists_lipschitzBasis_unitInterval`, `Metric.not_exists_finset_ball_cover_univ`,
   `Metric.not_uniform_approx_steep_of_lipschitzBasis`): non-vacuity on the unit interval in
   $\mathbb{R}^1$ together with sharpness when compactness or the Lipschitz bound fails.

## Main declarations

* `Metric.IsSeparatedBy.finite_of_totallyBounded`, `Metric.IsSeparatedBy.finite_of_isCompact`,
  `Metric.exists_finset_isSeparatedBy_net_of_totallyBounded`,
  `Metric.exists_finset_isSeparatedBy_net_of_isCompact`,
  `Metric.exists_indexed_isSeparatedBy_net_of_totallyBounded`,
  `Metric.exists_indexed_isSeparatedBy_net_of_isCompact`,
  `Metric.coveringNumber_le_of_finset_ball_cover`.
* `Metric.card_isSeparatedBy_subset_closedBall_le`,
  `Metric.card_isSeparatedBy_subset_closedBall_euclidean_le`,
  `Metric.card_ball_inter_isSeparatedBy_le`.
* `Metric.tentHat`, `Metric.tentPartitionDenom`, `Metric.tentPartitionWeight`,
  `Metric.lipschitzWith_tentPartitionWeight`,
  `Metric.exists_lipschitzPartitionOfUnity_of_compact`.
* `Metric.exists_lipschitzBasis_of_compact`.
* `Metric.isCompact_unitInterval_euclidean`,
  `Metric.exists_lipschitzPartitionOfUnity_unitInterval`,
  `Metric.exists_lipschitzBasis_unitInterval`, `Metric.not_exists_finset_ball_cover_univ`,
  `Metric.not_uniform_approx_steep_of_lipschitzBasis`.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Metric

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  have h := le_abs_self (a - b)
  have h' := neg_abs_le (a - b)
  rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
  · simp [max_eq_right hca, max_eq_right hcb]
  · rw [max_eq_right hca, max_eq_left hbc, abs_le]; constructor <;> linarith
  · rw [max_eq_left hac, max_eq_right hcb, abs_le]; constructor <;> linarith
  · simp [max_eq_left hac, max_eq_left hbc]

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  simpa only [max_comm _ (0 : ℝ)] using abs_max_sub_max_le 0 a b

/-! ### Finite maximal separated nets in pseudometric spaces -/

section FiniteNets

variable {X : Type*} [PseudoMetricSpace X]

/-- Every `s`-separated subset `B` (`0 < s`) of a totally bounded set `C` is finite. -/
theorem IsSeparatedBy.finite_of_totallyBounded {B C : Set X} {s : ℝ}
    (hs : 0 < s) (hBC : B ⊆ C) (hC : TotallyBounded C) (hsep : IsSeparatedBy s B) :
    B.Finite := by
  obtain ⟨F, hFfin, hFcov⟩ := totallyBounded_iff.mp hC (s / 2) (half_pos hs)
  have hBF : B ⊆ ⋃ x ∈ F, ball x (s / 2) := hBC.trans hFcov
  have hsub : ∀ x : X, (B ∩ ball x (s / 2)).Subsingleton := fun x a ha b hb ↦
    hsep.eq_of_mem_ball ha.1 hb.1 (mem_ball_comm.mp ha.2) (mem_ball_comm.mp hb.2) (by linarith)
  have hBeq : B = ⋃ x ∈ F, (B ∩ ball x (s / 2)) := by
    ext y
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hy ↦ let ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hBF hy); ⟨x, hxF, hy, hyx⟩,
      fun ⟨_, _, hy, _⟩ ↦ hy⟩
  rw [hBeq]
  exact hFfin.biUnion fun x _ ↦ (hsub x).finite

/-- Every `s`-separated subset `B` (`0 < s`) of a compact set `C` is finite. -/
theorem IsSeparatedBy.finite_of_isCompact {B C : Set X} {s : ℝ}
    (hs : 0 < s) (hBC : B ⊆ C) (hC : IsCompact C) (hsep : IsSeparatedBy s B) :
    B.Finite :=
  hsep.finite_of_totallyBounded hs hBC hC.totallyBounded

/-- Every totally bounded subset `C` of a pseudometric space contains a finite `s`-separated
`Finset` net (`0 < s`) whose open `s`-balls cover `C`, nonempty whenever `C` is nonempty. -/
theorem exists_finset_isSeparatedBy_net_of_totallyBounded {C : Set X} (hC : TotallyBounded C)
    {s : ℝ} (hs : 0 < s) :
    ∃ Z : Finset X, (Z : Set X) ⊆ C ∧ IsSeparatedBy s (Z : Set X) ∧
      C ⊆ ⋃ z ∈ Z, ball z s ∧ (C.Nonempty → Z.Nonempty) := by
  classical
  obtain ⟨B, hBC, hsep, hcov, hne⟩ := exists_maximal_isSeparatedBy (C := C) hs
  have hBfin : B.Finite := hsep.finite_of_totallyBounded hs hBC hC
  refine ⟨hBfin.toFinset, by simpa using hBC, by simpa using hsep, by simpa using hcov,
    fun hCne ↦ let ⟨b, hb⟩ := hne hCne; ⟨b, hBfin.mem_toFinset.mpr hb⟩⟩

/-- Every compact subset `C` of a pseudometric space contains a finite `s`-separated `Finset` net
(`0 < s`) whose open `s`-balls cover `C`, nonempty whenever `C` is nonempty. -/
theorem exists_finset_isSeparatedBy_net_of_isCompact {C : Set X} (hC : IsCompact C)
    {s : ℝ} (hs : 0 < s) :
    ∃ Z : Finset X, (Z : Set X) ⊆ C ∧ IsSeparatedBy s (Z : Set X) ∧
      C ⊆ ⋃ z ∈ Z, ball z s ∧ (C.Nonempty → Z.Nonempty) :=
  exists_finset_isSeparatedBy_net_of_totallyBounded hC.totallyBounded hs

/-- Every totally bounded subset `C` of a pseudometric space admits an injective `Fin K`-indexed
`s`-separated net (`0 < s`) inside `C` whose open `s`-balls cover `C`, with `0 < K` whenever `C`
is nonempty. -/
theorem exists_indexed_isSeparatedBy_net_of_totallyBounded {C : Set X} (hC : TotallyBounded C)
    {s : ℝ} (hs : 0 < s) :
    ∃ (K : ℕ) (z : Fin K → X), Function.Injective z ∧ (∀ k, z k ∈ C) ∧
      (∀ j k, j ≠ k → s ≤ dist (z j) (z k)) ∧ C ⊆ ⋃ k, ball (z k) s ∧
      (C.Nonempty → 0 < K) := by
  obtain ⟨Z, hZC, hsep, hcov, hne⟩ := exists_finset_isSeparatedBy_net_of_totallyBounded hC hs
  let e : Fin Z.card ≃ {x // x ∈ Z} := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
  let z : Fin Z.card → X := fun k ↦ (e k).1
  refine ⟨Z.card, z, Subtype.val_injective.comp e.injective, fun k ↦ hZC (e k).2, ?_, ?_,
    fun hCne ↦ Finset.card_pos.mpr (hne hCne)⟩
  · exact fun j k hjk ↦
      hsep (e j).2 (e k).2 fun h ↦ hjk ((Subtype.val_injective.comp e.injective) h)
  · intro x hx
    obtain ⟨b, hbZ, hxb⟩ := mem_iUnion₂.mp (hcov hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨b, hbZ⟩, ?_⟩
    simpa [z] using hxb

/-- Every compact subset `C` of a pseudometric space admits an injective `Fin K`-indexed
`s`-separated net (`0 < s`) inside `C` whose open `s`-balls cover `C`, with `0 < K` whenever `C`
is nonempty. -/
theorem exists_indexed_isSeparatedBy_net_of_isCompact {C : Set X} (hC : IsCompact C)
    {s : ℝ} (hs : 0 < s) :
    ∃ (K : ℕ) (z : Fin K → X), Function.Injective z ∧ (∀ k, z k ∈ C) ∧
      (∀ j k, j ≠ k → s ≤ dist (z j) (z k)) ∧ C ⊆ ⋃ k, ball (z k) s ∧
      (C.Nonempty → 0 < K) :=
  exists_indexed_isSeparatedBy_net_of_totallyBounded hC.totallyBounded hs

/-- A finite open `s`-ball cover `Z ⊆ C` bounds `Metric.coveringNumber s.toNNReal C` by
`Z.card`. -/
theorem coveringNumber_le_of_finset_ball_cover {C : Set X} {Z : Finset X} {s : ℝ}
    (hs : 0 ≤ s) (hZC : (Z : Set X) ⊆ C) (hcov : C ⊆ ⋃ z ∈ Z, ball z s) :
    coveringNumber s.toNNReal C ≤ Z.card := by
  have hIsCover : IsCover s.toNNReal C (Z : Set X) := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcov hx)
    refine ⟨z, hz, ?_⟩
    change edist x z ≤ (s.toNNReal : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal s hs]
    exact ENNReal.ofReal_le_ofReal (mem_ball.mp hxz).le
  exact (hIsCover.coveringNumber_le_encard hZC).trans_eq (Set.encard_coe_eq_coe_finsetCard Z)

end FiniteNets

/-! ### Haar ball-volume packing bounds in finite-dimensional real normed spaces -/

section HaarPacking

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Haar ball-volume packing bound**: in any finite-dimensional real normed space `F`, every
finite `s`-separated subset `Z ⊆ closedBall c R` (`0 < s`, `0 ≤ R`) has cardinality at most
`(1 + 2 * R / s) ^ Module.finrank ℝ F`. -/
theorem card_isSeparatedBy_subset_closedBall_le {Z : Finset F} {c : F} {s R : ℝ}
    (hs : 0 < s) (hR : 0 ≤ R) (hZ : (Z : Set F) ⊆ closedBall c R)
    (hsep : IsSeparatedBy s (Z : Set F)) :
    (Z.card : ℝ) ≤ (1 + 2 * R / s) ^ Module.finrank ℝ F := by
  rcases subsingleton_or_nontrivial F with hsub | hnontriv
  · have hle1 : (Z.card : ℝ) ≤ 1 := by
      exact_mod_cast Finset.card_le_one.mpr fun _ _ _ _ ↦ Subsingleton.elim _ _
    simpa [Module.finrank_zero_of_subsingleton] using hle1
  · borelize F
    let μ : Measure F := Measure.addHaar
    have hs2 : 0 < s / 2 := half_pos hs
    have hrad : 0 < R + s / 2 := by positivity
    have hv0_ne : μ (ball (0 : F) 1) ≠ 0 := (measure_ball_pos μ (0 : F) zero_lt_one).ne'
    have hv0_top : μ (ball (0 : F) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hdisj : (Z : Set F).PairwiseDisjoint fun y ↦ ball y (s / 2) := fun y hy z hz hyz ↦
      hsep.disjoint_ball hy hz hyz (by linarith)
    have hsub : (⋃ y ∈ Z, ball y (s / 2)) ⊆ ball c (R + s / 2) := fun u hu ↦ by
      rcases mem_iUnion₂.mp hu with ⟨y, hyZ, huy⟩
      rw [mem_ball] at huy ⊢
      linarith [dist_triangle u y c, mem_closedBall.mp (hZ hyZ)]
    have hvol : (Z.card : ℝ≥0∞) *
        (ENNReal.ofReal ((s / 2) ^ Module.finrank ℝ F) * μ (ball 0 1)) ≤
        ENNReal.ofReal ((R + s / 2) ^ Module.finrank ℝ F) * μ (ball 0 1) := by
      calc
        (Z.card : ℝ≥0∞) * _ = ∑ y ∈ Z, μ (ball y (s / 2)) := by
              simp [Measure.addHaar_ball_of_pos μ _ hs2]
        _ = μ (⋃ y ∈ Z, ball y (s / 2)) :=
              (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
        _ ≤ μ (ball c (R + s / 2)) := measure_mono hsub
        _ = _ := Measure.addHaar_ball_of_pos μ c hrad
    rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hv0_ne hv0_top, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
    have h_alg : 1 + 2 * R / s = (R + s / 2) / (s / 2) := by
      field_simp [hs.ne']
      ring
    rw [h_alg, div_pow]
    exact (le_div_iff₀ (pow_pos hs2 _)).mpr hvol

/-- Euclidean specialization of `Metric.card_isSeparatedBy_subset_closedBall_le` at separation
`2 * ε`: every finite `(2 * ε)`-separated subset of `closedBall c R ⊆ EuclideanSpace ℝ (Fin d)`
has cardinality at most `(R / ε + 1) ^ d`. -/
theorem card_isSeparatedBy_subset_closedBall_euclidean_le {d : ℕ}
    {Z : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hZ : (Z : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall c R)
    (hsep : IsSeparatedBy (2 * ε) (Z : Set (EuclideanSpace ℝ (Fin d)))) :
    (Z.card : ℝ) ≤ (R / ε + 1) ^ d := by
  have h := card_isSeparatedBy_subset_closedBall_le (by positivity : 0 < 2 * ε) hR hZ hsep
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have halg : 1 + 2 * R / (2 * ε) = R / ε + 1 := by
    field_simp [hε.ne']
    ring
  rwa [hfin, halg] at h

/-- **Overlap bound at scale `3 * ε`**: for any `(2 * ε)`-separated family `z : Fin K → F` in a
finite-dimensional real normed space `F` (`0 < ε`), at most `4 ^ Module.finrank ℝ F` balls
`ball (z k) (3 * ε)` contain any given point `x : F`. -/
theorem card_ball_inter_isSeparatedBy_le {K : ℕ} {z : Fin K → F} {ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ j k, j ≠ k → 2 * ε ≤ dist (z j) (z k)) (x : F) :
    (Finset.univ.filter fun k : Fin K ↦ dist x (z k) < 3 * ε).card ≤
      4 ^ Module.finrank ℝ F := by
  classical
  let S : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ dist x (z k) < 3 * ε
  have hz_inj : Function.Injective z := fun j k hjk ↦ by
    by_contra hne
    have h1 := hsep j k hne
    rw [hjk, dist_self] at h1
    linarith
  let Z : Finset F := S.image z
  have hZcard : Z.card = S.card := Finset.card_image_of_injective S hz_inj
  have hZsub : (Z : Set F) ⊆ closedBall x (3 * ε) := by
    intro u hu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨k, hkS, rfl⟩
    rw [mem_closedBall, dist_comm]
    exact (Finset.mem_filter.mp hkS).2.le
  have hZsep : IsSeparatedBy (2 * ε) (Z : Set F) := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨j, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨k, -, rfl⟩
    exact hsep j k (fun hjk ↦ huv (congrArg z hjk))
  have hreal := card_isSeparatedBy_subset_closedBall_le (by positivity : 0 < 2 * ε)
    (by positivity : 0 ≤ 3 * ε) hZsub hZsep
  have halg : 1 + 2 * (3 * ε) / (2 * ε) = 4 := by
    field_simp [hε.ne']
    norm_num
  rw [halg, hZcard] at hreal
  exact_mod_cast hreal

end HaarPacking

/-! ### Tent functions and global Lipschitz partitions of unity -/

section TentPartition

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Piecewise-linear tent numerator `max (3 * ε - dist x c) 0` centered at `c`. -/
noncomputable def tentHat (c : X) (ε : ℝ) (x : X) : ℝ :=
  max (3 * ε - dist x c) 0

/-- Function-level definitional equality for `Metric.tentHat`. -/
theorem tentHat_def (c : X) (ε : ℝ) :
    tentHat c ε = fun x ↦ max (3 * ε - dist x c) 0 := (rfl)

/-- Pointwise evaluation formula for `Metric.tentHat`. -/
@[simp, grind =]
theorem tentHat_apply (c : X) (ε : ℝ) (x : X) :
    tentHat c ε x = max (3 * ε - dist x c) 0 := (rfl)

/-- `Metric.tentHat` is everywhere nonnegative. -/
theorem tentHat_nonneg (c : X) (ε : ℝ) (x : X) : 0 ≤ tentHat c ε x :=
  le_max_right _ _

/-- For `0 ≤ ε`, `Metric.tentHat c ε x` is bounded above by `3 * ε`. -/
theorem tentHat_le (c : X) {ε : ℝ} (hε : 0 ≤ ε) (x : X) : tentHat c ε x ≤ 3 * ε := by
  rw [tentHat_apply]
  exact max_le (sub_le_self _ dist_nonneg) (by linarith)

/-- `Metric.tentHat c ε x` vanishes outside `ball c (3 * ε)`. -/
theorem tentHat_eq_zero_of_notMem_ball {c : X} {ε : ℝ} {x : X} (hx : x ∉ ball c (3 * ε)) :
    tentHat c ε x = 0 := by
  rw [mem_ball, not_lt] at hx
  rw [tentHat_apply, max_eq_right (sub_nonpos.mpr hx)]

/-- `Metric.tentHat c ε x` is strictly positive if and only if `x ∈ ball c (3 * ε)`. -/
theorem tentHat_pos_iff {c : X} {ε : ℝ} {x : X} :
    0 < tentHat c ε x ↔ x ∈ ball c (3 * ε) := by
  rw [tentHat_apply, lt_max_iff, sub_pos, mem_ball]
  simp

/-- `Metric.tentHat c ε` is `1`-Lipschitz everywhere. -/
theorem abs_tentHat_sub_le (c : X) (ε : ℝ) (x y : X) :
    |tentHat c ε x - tentHat c ε y| ≤ dist x y := by
  rw [tentHat_apply, tentHat_apply]
  calc
    |max (3 * ε - dist x c) 0 - max (3 * ε - dist y c) 0|
      ≤ |(3 * ε - dist x c) - (3 * ε - dist y c)| := abs_max_zero_sub_max_zero_le _ _
    _ = |dist y c - dist x c| := by ring_nf
    _ ≤ dist y x := abs_dist_sub_le y x c
    _ = dist x y := dist_comm y x

/-- Clamped normalization denominator `max ε (∑ j, tentHat (z j) ε x)` for the tent partition. -/
noncomputable def tentPartitionDenom {K : ℕ} (z : Fin K → X) (ε : ℝ) (x : X) : ℝ :=
  max ε (∑ j : Fin K, tentHat (z j) ε x)

/-- Function-level definitional equality for `Metric.tentPartitionDenom`. -/
theorem tentPartitionDenom_def {K : ℕ} (z : Fin K → X) (ε : ℝ) :
    tentPartitionDenom z ε = fun x ↦ max ε (∑ j : Fin K, tentHat (z j) ε x) := (rfl)

/-- Pointwise evaluation formula for `Metric.tentPartitionDenom`. -/
@[simp, grind =]
theorem tentPartitionDenom_apply {K : ℕ} (z : Fin K → X) (ε : ℝ) (x : X) :
    tentPartitionDenom z ε x = max ε (∑ j : Fin K, tentHat (z j) ε x) := (rfl)

/-- `Metric.tentPartitionDenom` is at least `ε`. -/
theorem le_tentPartitionDenom {K : ℕ} (z : Fin K → X) (ε : ℝ) (x : X) :
    ε ≤ tentPartitionDenom z ε x :=
  le_max_left _ _

/-- `Metric.tentPartitionDenom` is strictly positive whenever `0 < ε`. -/
theorem tentPartitionDenom_pos {K : ℕ} (z : Fin K → X) {ε : ℝ} (hε : 0 < ε) (x : X) :
    0 < tentPartitionDenom z ε x :=
  hε.trans_le (le_tentPartitionDenom z ε x)

/-- Whenever `x` lies in `ball (z k₀) (2 * ε)` for some `k₀`, the clamped denominator equals
the unclamped sum `∑ j, tentHat (z j) ε x`. -/
theorem tentPartitionDenom_eq_sum_of_mem_ball {K : ℕ} {z : Fin K → X} {ε : ℝ}
    {x : X} (hx : ∃ k₀ : Fin K, x ∈ ball (z k₀) (2 * ε)) :
    tentPartitionDenom z ε x = ∑ j : Fin K, tentHat (z j) ε x := by
  obtain ⟨k₀, hk₀⟩ := hx
  have hdist : dist x (z k₀) < 2 * ε := mem_ball.mp hk₀
  have hterm : ε ≤ tentHat (z k₀) ε x := by
    rw [tentHat_apply]
    exact le_trans (by linarith) (le_max_left _ _)
  have hsum : tentHat (z k₀) ε x ≤ ∑ j : Fin K, tentHat (z j) ε x :=
    Finset.single_le_sum (fun j _ ↦ tentHat_nonneg (z j) ε x) (Finset.mem_univ k₀)
  rw [tentPartitionDenom_apply, max_eq_right (hterm.trans hsum)]

/-- Normalized tent partition weight `tentHat (z k) ε x / tentPartitionDenom z ε x`. -/
noncomputable def tentPartitionWeight {K : ℕ} (z : Fin K → X) (ε : ℝ) (k : Fin K) (x : X) : ℝ :=
  tentHat (z k) ε x / tentPartitionDenom z ε x

/-- Function-level definitional equality for `Metric.tentPartitionWeight`. -/
theorem tentPartitionWeight_def {K : ℕ} (z : Fin K → X) (ε : ℝ) (k : Fin K) :
    tentPartitionWeight z ε k = fun x ↦ tentHat (z k) ε x / tentPartitionDenom z ε x := (rfl)

/-- Pointwise evaluation formula for `Metric.tentPartitionWeight`. -/
@[simp, grind =]
theorem tentPartitionWeight_apply {K : ℕ} (z : Fin K → X) (ε : ℝ) (k : Fin K) (x : X) :
    tentPartitionWeight z ε k x = tentHat (z k) ε x / tentPartitionDenom z ε x := (rfl)

/-- Every tent partition weight is nonnegative when `0 < ε`. -/
theorem tentPartitionWeight_nonneg {K : ℕ} (z : Fin K → X) {ε : ℝ} (hε : 0 < ε)
    (k : Fin K) (x : X) :
    0 ≤ tentPartitionWeight z ε k x := by
  rw [tentPartitionWeight_apply]
  exact div_nonneg (tentHat_nonneg (z k) ε x) (tentPartitionDenom_pos z hε x).le

/-- Every tent partition weight is at most `1` when `0 < ε`. -/
theorem tentPartitionWeight_le_one {K : ℕ} (z : Fin K → X) {ε : ℝ} (hε : 0 < ε)
    (k : Fin K) (x : X) :
    tentPartitionWeight z ε k x ≤ 1 := by
  rw [tentPartitionWeight_apply, div_le_one (tentPartitionDenom_pos z hε x)]
  have hle_sum : tentHat (z k) ε x ≤ ∑ j : Fin K, tentHat (z j) ε x :=
    Finset.single_le_sum (fun j _ ↦ tentHat_nonneg (z j) ε x) (Finset.mem_univ k)
  exact hle_sum.trans (le_max_right _ _)

/-- A tent partition weight is strictly positive at `x` if and only if `x ∈ ball (z k) (3 * ε)`. -/
theorem tentPartitionWeight_pos_iff {K : ℕ} (z : Fin K → X) {ε : ℝ} (hε : 0 < ε)
    (k : Fin K) (x : X) :
    0 < tentPartitionWeight z ε k x ↔ x ∈ ball (z k) (3 * ε) := by
  rw [tentPartitionWeight_apply, div_pos_iff_of_pos_right (tentPartitionDenom_pos z hε x),
    tentHat_pos_iff]

/-- A tent partition weight vanishes outside `ball (z k) (3 * ε)`. -/
theorem tentPartitionWeight_eq_zero_of_notMem_ball {K : ℕ} (z : Fin K → X) (ε : ℝ)
    (k : Fin K) {x : X} (hx : x ∉ ball (z k) (3 * ε)) :
    tentPartitionWeight z ε k x = 0 := by
  rw [tentPartitionWeight_apply, tentHat_eq_zero_of_notMem_ball hx, zero_div]

/-- On the union of the open `2 * ε`-balls, the tent partition weights sum to `1`. -/
theorem sum_tentPartitionWeight_eq_one {K : ℕ} {z : Fin K → X} {ε : ℝ} (hε : 0 < ε)
    {x : X} (hx : ∃ k₀ : Fin K, x ∈ ball (z k₀) (2 * ε)) :
    ∑ k : Fin K, tentPartitionWeight z ε k x = 1 := by
  have hden_pos : 0 < tentPartitionDenom z ε x := tentPartitionDenom_pos z hε x
  have hden_eq : tentPartitionDenom z ε x = ∑ j : Fin K, tentHat (z j) ε x :=
    tentPartitionDenom_eq_sum_of_mem_ball hx
  calc
    ∑ k : Fin K, tentPartitionWeight z ε k x
      = (∑ k : Fin K, tentHat (z k) ε x) / tentPartitionDenom z ε x := by
          simp [tentPartitionWeight_apply, Finset.sum_div]
    _ = 1 := by rw [← hden_eq, div_self hden_pos.ne']

/-- Everywhere on `X`, the sum of the tent partition weights is at most `1`. -/
theorem sum_tentPartitionWeight_le_one {K : ℕ} (z : Fin K → X) {ε : ℝ} (hε : 0 < ε) (x : X) :
    ∑ k : Fin K, tentPartitionWeight z ε k x ≤ 1 := by
  have hden_pos : 0 < tentPartitionDenom z ε x := tentPartitionDenom_pos z hε x
  calc
    ∑ k : Fin K, tentPartitionWeight z ε k x
      = (∑ k : Fin K, tentHat (z k) ε x) / tentPartitionDenom z ε x := by
          simp [tentPartitionWeight_apply, Finset.sum_div]
    _ ≤ 1 := (div_le_one hden_pos).mpr (le_max_right _ _)

end PseudoMetric

section FiniteDimNormed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- For a `(2 * ε)`-separated family `z : Fin K → F`, at most `4 ^ Module.finrank ℝ F` tent
partition weights are strictly positive at any point `x : F`. -/
theorem card_filter_tentPartitionWeight_pos_le {K : ℕ} {z : Fin K → F} {ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ j k, j ≠ k → 2 * ε ≤ dist (z j) (z k)) (x : F) :
    (Finset.univ.filter fun k : Fin K ↦ 0 < tentPartitionWeight z ε k x).card ≤
      4 ^ Module.finrank ℝ F := by
  have heq : (Finset.univ.filter fun k : Fin K ↦ 0 < tentPartitionWeight z ε k x) =
      Finset.univ.filter fun k : Fin K ↦ dist x (z k) < 3 * ε := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (tentPartitionWeight_pos_iff z hε k x).trans mem_ball
  rw [heq]
  exact card_ball_inter_isSeparatedBy_le hε hsep x

/-- Each tent partition weight associated with a `(2 * ε)`-separated family `z : Fin K → F` is
globally Lipschitz on `F` with constant `4 ^ (Module.finrank ℝ F + 2) / ε`. -/
theorem lipschitzWith_tentPartitionWeight {K : ℕ} {z : Fin K → F} {ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ j k, j ≠ k → 2 * ε ≤ dist (z j) (z k)) (k : Fin K) :
    LipschitzWith (Real.toNNReal (4 ^ (Module.finrank ℝ F + 2) / ε))
      (tentPartitionWeight z ε k) := by
  classical
  let d : ℕ := Module.finrank ℝ F
  have hconst_nonneg : 0 ≤ (4 : ℝ) ^ (d + 2) / ε := by positivity
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ hconst_nonneg]
  let Sx : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ 0 < tentPartitionWeight z ε j x
  let Sy : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ 0 < tentPartitionWeight z ε j y
  let Sxy : Finset (Fin K) := Sx ∪ Sy
  have hSx_card : Sx.card ≤ 4 ^ d := card_filter_tentPartitionWeight_pos_le hε hsep x
  have hSy_card : Sy.card ≤ 4 ^ d := card_filter_tentPartitionWeight_pos_le hε hsep y
  have hSxy_card : (Sxy.card : ℝ) ≤ 2 * (4 : ℝ) ^ d := by
    exact_mod_cast (Finset.card_union_le Sx Sy).trans (by omega)
  have hzero_outside : ∀ j ∉ Sxy, tentHat (z j) ε x = 0 ∧ tentHat (z j) ε y = 0 := by
    intro j hj
    have hjx : ¬ (0 < tentPartitionWeight z ε j x) := fun hpos ↦
      hj (Finset.mem_union_left Sy (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
    have hjy : ¬ (0 < tentPartitionWeight z ε j y) := fun hpos ↦
      hj (Finset.mem_union_right Sx (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
    have hwx : tentPartitionWeight z ε j x = 0 :=
      le_antisymm (le_of_not_gt hjx) (tentPartitionWeight_nonneg z hε j x)
    have hwy : tentPartitionWeight z ε j y = 0 :=
      le_antisymm (le_of_not_gt hjy) (tentPartitionWeight_nonneg z hε j y)
    rw [tentPartitionWeight_apply, div_eq_zero_iff] at hwx hwy
    exact ⟨hwx.resolve_right (tentPartitionDenom_pos z hε x).ne',
      hwy.resolve_right (tentPartitionDenom_pos z hε y).ne'⟩
  have hsum_sub :
      (∑ j : Fin K, tentHat (z j) ε x) - (∑ j : Fin K, tentHat (z j) ε y) =
        ∑ j ∈ Sxy, (tentHat (z j) ε x - tentHat (z j) ε y) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.subset_univ Sxy) ?_).symm
    intro j _ hj
    obtain ⟨hx0, hy0⟩ := hzero_outside j hj
    rw [hx0, hy0, sub_self]
  have hden_lip :
      |tentPartitionDenom z ε x - tentPartitionDenom z ε y| ≤ 2 * (4 : ℝ) ^ d * dist x y := by
    calc
      |tentPartitionDenom z ε x - tentPartitionDenom z ε y|
        ≤ |(∑ j : Fin K, tentHat (z j) ε x) - (∑ j : Fin K, tentHat (z j) ε y)| := by
            simpa only [tentPartitionDenom_apply] using abs_max_sub_max_le ε _ _
      _ = |∑ j ∈ Sxy, (tentHat (z j) ε x - tentHat (z j) ε y)| := by rw [hsum_sub]
      _ ≤ ∑ j ∈ Sxy, |tentHat (z j) ε x - tentHat (z j) ε y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Sxy, dist x y :=
          Finset.sum_le_sum fun j _ ↦ abs_tentHat_sub_le (z j) ε x y
      _ = (Sxy.card : ℝ) * dist x y := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (4 : ℝ) ^ d * dist x y := mul_le_mul_of_nonneg_right hSxy_card dist_nonneg
  have hDx_pos : 0 < tentPartitionDenom z ε x := tentPartitionDenom_pos z hε x
  have hDy_pos : 0 < tentPartitionDenom z ε y := tentPartitionDenom_pos z hε y
  have hDx_ge : ε ≤ tentPartitionDenom z ε x := le_tentPartitionDenom z ε x
  have hwy_nonneg : 0 ≤ tentPartitionWeight z ε k y := tentPartitionWeight_nonneg z hε k y
  have hwy_le : tentPartitionWeight z ε k y ≤ 1 := tentPartitionWeight_le_one z hε k y
  have hident :
      tentPartitionWeight z ε k x - tentPartitionWeight z ε k y =
        (tentHat (z k) ε x - tentHat (z k) ε y) / tentPartitionDenom z ε x +
          tentPartitionWeight z ε k y *
            ((tentPartitionDenom z ε y - tentPartitionDenom z ε x) /
              tentPartitionDenom z ε x) := by
    simp only [tentPartitionWeight_apply]
    field_simp [hDx_pos.ne', hDy_pos.ne']
    ring
  have hterm1 :
      |(tentHat (z k) ε x - tentHat (z k) ε y) / tentPartitionDenom z ε x| ≤
        dist x y / ε := by
    rw [abs_div, abs_of_pos hDx_pos]
    exact div_le_div₀ dist_nonneg (abs_tentHat_sub_le (z k) ε x y) hε hDx_ge
  have hterm2 :
      |tentPartitionWeight z ε k y *
        ((tentPartitionDenom z ε y - tentPartitionDenom z ε x) / tentPartitionDenom z ε x)| ≤
        (2 * (4 : ℝ) ^ d * dist x y) / ε := by
    rw [abs_mul, abs_of_nonneg hwy_nonneg, abs_div, abs_of_pos hDx_pos, abs_sub_comm]
    have hdiv :
        |tentPartitionDenom z ε x - tentPartitionDenom z ε y| / tentPartitionDenom z ε x ≤
          (2 * (4 : ℝ) ^ d * dist x y) / ε :=
      div_le_div₀ (by positivity) hden_lip hε hDx_ge
    calc
      tentPartitionWeight z ε k y *
          (|tentPartitionDenom z ε x - tentPartitionDenom z ε y| / tentPartitionDenom z ε x)
        ≤ 1 * (|tentPartitionDenom z ε x - tentPartitionDenom z ε y| / tentPartitionDenom z ε x) :=
          mul_le_mul_of_nonneg_right hwy_le (div_nonneg (abs_nonneg _) hDx_pos.le)
      _ = |tentPartitionDenom z ε x - tentPartitionDenom z ε y| / tentPartitionDenom z ε x :=
          one_mul _
      _ ≤ (2 * (4 : ℝ) ^ d * dist x y) / ε := hdiv
  have hsum_terms :
      |tentPartitionWeight z ε k x - tentPartitionWeight z ε k y| ≤
        (1 + 2 * (4 : ℝ) ^ d) * dist x y / ε := by
    calc
      |tentPartitionWeight z ε k x - tentPartitionWeight z ε k y|
        ≤ |(tentHat (z k) ε x - tentHat (z k) ε y) / tentPartitionDenom z ε x| +
            |tentPartitionWeight z ε k y *
              ((tentPartitionDenom z ε y - tentPartitionDenom z ε x) /
                tentPartitionDenom z ε x)| := by
            rw [hident]
            exact abs_add_le _ _
      _ ≤ dist x y / ε + (2 * (4 : ℝ) ^ d * dist x y) / ε := add_le_add hterm1 hterm2
      _ = (1 + 2 * (4 : ℝ) ^ d) * dist x y / ε := by ring
  have hcoeff : (1 + 2 * (4 : ℝ) ^ d) ≤ (4 : ℝ) ^ (d + 2) := by
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ d := by exact_mod_cast Nat.one_le_pow d 4 (by decide)
    have hpow : (4 : ℝ) ^ (d + 2) = 16 * (4 : ℝ) ^ d := by rw [pow_add]; ring
    linarith
  calc
    |tentPartitionWeight z ε k x - tentPartitionWeight z ε k y|
      ≤ (1 + 2 * (4 : ℝ) ^ d) * dist x y / ε := hsum_terms
    _ ≤ (4 : ℝ) ^ (d + 2) * dist x y / ε := by gcongr
    _ = ((4 : ℝ) ^ (d + 2) / ε) * dist x y := by ring

end FiniteDimNormed

/-- **Tent Lipschitz partition of unity on compact subsets of $\mathbb{R}^d$**: given a compact
set `C : Set (EuclideanSpace ℝ (Fin d))` and `0 < ε`, there exist a finite `2 * ε`-separated net
`z : Fin K → EuclideanSpace ℝ (Fin d)` in `C` (`0 < K` when `C` is nonempty, with
`(K : ℝ) ≤ (Metric.diam C / ε + 1) ^ d`) and functions `β : Fin K → EuclideanSpace ℝ (Fin d) → ℝ`
taking values in `[0, 1]` such that `∑ k, β k x = 1` on `C`, `β k x = 0` outside
`ball (z k) (3 * ε)`, at most `4 ^ d` weights are positive at any point, and each `β k` is globally
`(4 ^ (d + 2) / ε)`-Lipschitz. -/
theorem exists_lipschitzPartitionOfUnity_of_compact {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (z : Fin K → EuclideanSpace ℝ (Fin d))
      (β : Fin K → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ k, z k ∈ C) ∧
      (∀ j k, j ≠ k → 2 * ε ≤ dist (z j) (z k)) ∧
      (C ⊆ ⋃ k, ball (z k) (2 * ε)) ∧
      (C.Nonempty → 0 < K) ∧
      ((K : ℝ) ≤ (Metric.diam C / ε + 1) ^ d) ∧
      (∀ k x, 0 ≤ β k x) ∧
      (∀ k x, β k x ≤ 1) ∧
      (∀ x ∈ C, ∑ k : Fin K, β k x = 1) ∧
      (∀ k x, x ∉ ball (z k) (3 * ε) → β k x = 0) ∧
      (∀ x, (Finset.univ.filter fun k : Fin K ↦ 0 < β k x).card ≤ 4 ^ d) ∧
      (∀ k, LipschitzWith (Real.toNNReal (4 ^ (d + 2) / ε)) (β k)) := by
  classical
  obtain ⟨K, z, hz_inj, hz_mem, hz_sep, hz_cov, hK_pos⟩ :=
    exists_indexed_isSeparatedBy_net_of_isCompact hC (s := 2 * ε) (by positivity)
  let β : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := tentPartitionWeight z ε
  have hK_bound : (K : ℝ) ≤ (Metric.diam C / ε + 1) ^ d := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp only [Nat.cast_zero]; exact pow_nonneg (by positivity) d
    · let c : EuclideanSpace ℝ (Fin d) := z ⟨0, hK⟩
      let Z : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image z
      have hZcard : Z.card = K := by
        simpa [Z] using Finset.card_image_of_injective Finset.univ hz_inj
      have hZsub : (Z : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall c (Metric.diam C) := by
        intro u hu
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨k, -, rfl⟩
        exact mem_closedBall.mpr
          (dist_le_diam_of_mem hC.isBounded (hz_mem k) (hz_mem ⟨0, hK⟩))
      have hZsep : IsSeparatedBy (2 * ε) (Z : Set (EuclideanSpace ℝ (Fin d))) := by
        intro u hu v hv huv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨j, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨k, -, rfl⟩
        exact hz_sep j k (fun hjk ↦ huv (congrArg z hjk))
      have hle := card_isSeparatedBy_subset_closedBall_euclidean_le hε diam_nonneg hZsub hZsep
      rwa [hZcard] at hle
  refine ⟨K, z, β, hz_mem, hz_sep, hz_cov, hK_pos, hK_bound,
    fun k x ↦ tentPartitionWeight_nonneg z hε k x,
    fun k x ↦ tentPartitionWeight_le_one z hε k x, ?_,
    fun k x hx ↦ tentPartitionWeight_eq_zero_of_notMem_ball z ε k hx, ?_, ?_⟩
  · intro x hx
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hz_cov hx)
    exact sum_tentPartitionWeight_eq_one hε ⟨k₀, hk₀⟩
  · intro x
    have hcard := card_filter_tentPartitionWeight_pos_le hε hz_sep x
    rw [finrank_euclideanSpace_fin] at hcard
    exact hcard
  · intro k
    have hlip := lipschitzWith_tentPartitionWeight hε hz_sep k
    rw [finrank_euclideanSpace_fin] at hlip
    exact hlip

end TentPartition

/-! ### Finite `L`-Lipschitz approximation basis on compact sets -/

section LipschitzBasis

/-- **Finite `L`-Lipschitz approximation basis on compact sets**: given a compact subset
`C : Set (EuclideanSpace ℝ (Fin d))`, slope `0 ≤ L`, and tolerance `0 < ε`, there exist
`N : ℕ` with `(N : ℝ) ≤ (1 + 4 * Metric.diam C * L / ε) ^ d * (4 ^ (d + 3) / ε + 1)` and a
finite family `f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ` of `[0, 1]`-valued globally
`L`-Lipschitz functions such that every `w : EuclideanSpace ℝ (Fin d) → ℝ` taking values in
`[0, 1]` on `C` and `L`-Lipschitz on `C` admits coefficients `ϖ : Fin N → ℝ` in `[0, 1]` with
`|w x - ∑ i, ϖ i * f i x| < ε` for all `x ∈ C`. -/
theorem exists_lipschitzBasis_of_compact {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ (N : ℕ) (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (N : ℝ) ≤ (1 + 4 * Metric.diam C * L / ε) ^ d * (4 ^ (d + 3) / ε + 1) ∧
      (∀ i x, f i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, LipschitzWith L.toNNReal (f i)) ∧
      ∀ w : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x ∈ C, w x ∈ Icc (0 : ℝ) 1) →
        (∀ x ∈ C, ∀ y ∈ C, |w x - w y| ≤ L * dist x y) →
        ∃ ϖ : Fin N → ℝ,
          (∀ i, ϖ i ∈ Icc (0 : ℝ) 1) ∧
          ∀ x ∈ C, |w x - ∑ i, ϖ i * f i x| < ε := by
  classical
  rcases hL.eq_or_lt with rfl | hL_pos
  · refine ⟨1, fun _ _ ↦ 1, ?_, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · have hpow : (1 + 4 * Metric.diam C * (0 : ℝ) / ε) ^ d = 1 := by simp
      have hge1 : 1 ≤ (4 : ℝ) ^ (d + 3) / ε + 1 := by
        have hpos : 0 < (4 : ℝ) ^ (d + 3) / ε := by positivity
        linarith
      nlinarith
    · intro _
      rw [Real.toNNReal_zero]
      exact LipschitzWith.const (1 : ℝ)
    · intro w hw01 hwLip
      rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · exact ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ hx ↦ False.elim hx⟩
      · refine ⟨fun _ ↦ w x₀, fun _ ↦ hw01 x₀ hx₀, fun x hx ↦ ?_⟩
        have hwx : |w x - w x₀| ≤ 0 * dist x x₀ := hwLip x hx x₀ hx₀
        simpa using hwx.trans_lt (by simpa using hε)
  · let ε₁ : ℝ := ε / (4 * L)
    have hε₁_pos : 0 < ε₁ := by positivity
    obtain ⟨K, z, β, hz_mem, -, -, -, hK_bound, hβ_nonneg, hβ_le_one,
      hβ_sum, hβ_supp, -, hβ_lip⟩ :=
      exists_lipschitzPartitionOfUnity_of_compact hC hε₁_pos
    let target : ℝ := (4 : ℝ) ^ (d + 2) / (ε₁ * L)
    have htarget_eq : target = (4 : ℝ) ^ (d + 3) / ε := by
      dsimp [target, ε₁]
      rw [pow_add]
      field_simp [hε.ne', hL_pos.ne']
      ring
    have htarget_pos : 0 < target := by positivity
    let m : ℕ := Nat.ceil target
    have hm_pos : 0 < m := Nat.ceil_pos.mpr htarget_pos
    have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have hm_ge_target : target ≤ m := Nat.le_ceil target
    let N : ℕ := K * m
    let f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
      (1 / (m : ℝ)) * β (finProdFinEquiv.symm i).1 x
    refine ⟨N, f, ?_, ?_, ?_, ?_⟩
    · have hK_eq : Metric.diam C / ε₁ + 1 = 1 + 4 * Metric.diam C * L / ε := by
        dsimp [ε₁]
        field_simp [hε.ne', hL_pos.ne']
        ring
      have hK_le : (K : ℝ) ≤ (1 + 4 * Metric.diam C * L / ε) ^ d := by rwa [hK_eq] at hK_bound
      have hm_lt : (m : ℝ) < target + 1 := Nat.ceil_lt_add_one htarget_pos.le
      rw [htarget_eq] at hm_lt
      calc
        (N : ℝ) = (K : ℝ) * (m : ℝ) := by simp [N]
        _ ≤ (1 + 4 * Metric.diam C * L / ε) ^ d * ((4 : ℝ) ^ (d + 3) / ε + 1) :=
            mul_le_mul hK_le hm_lt.le (by positivity) (by positivity)
    · intro i x
      let k := (finProdFinEquiv.symm i).1
      have hβ0 : 0 ≤ β k x := hβ_nonneg k x
      have hβ1 : β k x ≤ 1 := hβ_le_one k x
      have hinv0 : 0 ≤ (1 : ℝ) / m := by positivity
      have hinv1 : (1 : ℝ) / m ≤ 1 := div_le_one_of_le₀ hm_ge_one (by positivity)
      exact ⟨mul_nonneg hinv0 hβ0, by
        simpa only [mul_one] using mul_le_mul hinv1 hβ1 hβ0 zero_le_one⟩
    · intro i
      let k := (finProdFinEquiv.symm i).1
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, Real.coe_toNNReal L hL_pos.le]
      have hβxy : |β k x - β k y| ≤ ((4 : ℝ) ^ (d + 2) / ε₁) * dist x y := by
        have h := (hβ_lip k).dist_le_mul x y
        rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
        exact h
      have hslope : (1 / (m : ℝ)) * ((4 : ℝ) ^ (d + 2) / ε₁) ≤ L := by
        have h1 : (4 : ℝ) ^ (d + 2) / ε₁ ≤ (m : ℝ) * L := by
          have h2 : (4 : ℝ) ^ (d + 2) / (ε₁ * L) ≤ m := hm_ge_target
          rw [div_le_iff₀ (by positivity)] at h2
          rw [div_le_iff₀ hε₁_pos]
          linarith
        rw [one_div, inv_mul_le_iff₀ hm_real_pos]
        linarith
      have hfk : f i x - f i y = (1 / (m : ℝ)) * (β k x - β k y) := by
        dsimp [f, k]
        ring
      calc
        |f i x - f i y| = (1 / (m : ℝ)) * |β k x - β k y| := by
            rw [hfk, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (1 / (m : ℝ)) * (((4 : ℝ) ^ (d + 2) / ε₁) * dist x y) := by gcongr
        _ = ((1 / (m : ℝ)) * ((4 : ℝ) ^ (d + 2) / ε₁)) * dist x y := by ring
        _ ≤ L * dist x y := mul_le_mul_of_nonneg_right hslope dist_nonneg
    · intro w hw01 hwLip
      let ϖ : Fin N → ℝ := fun i ↦ w (z (finProdFinEquiv.symm i).1)
      refine ⟨ϖ, fun i ↦ hw01 _ (hz_mem _), fun x hx ↦ ?_⟩
      have hsum_eq : ∑ i : Fin N, ϖ i * f i x = ∑ k : Fin K, w (z k) * β k x := by
        calc
          ∑ i : Fin N, ϖ i * f i x
            = ∑ p : Fin K × Fin m, w (z p.1) * ((1 / (m : ℝ)) * β p.1 x) :=
                Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
          _ = ∑ k : Fin K, ∑ _j : Fin m, w (z k) * ((1 / (m : ℝ)) * β k x) :=
                Fintype.sum_prod_type _
          _ = ∑ k : Fin K, (m : ℝ) * (w (z k) * ((1 / (m : ℝ)) * β k x)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ k : Fin K, w (z k) * β k x := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                field_simp [hm_real_pos.ne']
      have hdiff_eq : w x - ∑ i : Fin N, ϖ i * f i x = ∑ k : Fin K, (w x - w (z k)) * β k x := by
        rw [hsum_eq]
        calc
          w x - ∑ k : Fin K, w (z k) * β k x
            = w x * (∑ k : Fin K, β k x) - ∑ k : Fin K, w (z k) * β k x := by
                rw [hβ_sum x hx, mul_one]
          _ = ∑ k : Fin K, (w x * β k x - w (z k) * β k x) := by
                rw [Finset.mul_sum, Finset.sum_sub_distrib]
          _ = ∑ k : Fin K, (w x - w (z k)) * β k x :=
                Finset.sum_congr rfl fun k _ ↦ by ring
      have hterm_le : ∀ k : Fin K, |(w x - w (z k)) * β k x| ≤ (3 * L * ε₁) * β k x := by
        intro k
        by_cases hball : x ∈ ball (z k) (3 * ε₁)
        · have hdist : dist x (z k) < 3 * ε₁ := mem_ball.mp hball
          have hlip_xz : |w x - w (z k)| ≤ L * dist x (z k) := hwLip x hx (z k) (hz_mem k)
          have hbound : |w x - w (z k)| ≤ 3 * L * ε₁ := by
            have h1 := mul_le_mul_of_nonneg_left hdist.le hL_pos.le
            linarith
          rw [abs_mul, abs_of_nonneg (hβ_nonneg k x)]
          exact mul_le_mul_of_nonneg_right hbound (hβ_nonneg k x)
        · rw [hβ_supp k x hball, mul_zero, mul_zero, abs_zero]
      calc
        |w x - ∑ i : Fin N, ϖ i * f i x|
          = |∑ k : Fin K, (w x - w (z k)) * β k x| := by rw [hdiff_eq]
        _ ≤ ∑ k : Fin K, |(w x - w (z k)) * β k x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin K, (3 * L * ε₁) * β k x := Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = (3 * L * ε₁) * ∑ k : Fin K, β k x := (Finset.mul_sum _ _ _).symm
        _ = 3 * L * ε₁ := by rw [hβ_sum x hx, mul_one]
        _ = (3 / 4 : ℝ) * ε := by
            dsimp [ε₁]
            field_simp [hL_pos.ne']
        _ < ε := by linarith

end LipschitzBasis

/-! ### Concrete witnesses and sharpness counterexamples -/

section Witnesses

private noncomputable def unitVec1 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma unitVec1_apply : unitVec1 0 = 1 := by
  simp [unitVec1]

private lemma norm_smul_unitVec1 (t : ℝ) : ‖t • unitVec1‖ = |t| := by
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖unitVec1‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).norm_eq_one 0
  rw [h1, mul_one]

private lemma dist_smul_unitVec1 (s t : ℝ) :
    dist (s • unitVec1) (t • unitVec1) = |s - t| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul_unitVec1]

/-- The embedded unit interval `[0, 1] ⊂ EuclideanSpace ℝ (Fin 1)` is compact. -/
theorem isCompact_unitInterval_euclidean :
    IsCompact ((fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) '' Icc (0 : ℝ) 1) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

/-- Non-vacuity witness: the unit interval in `EuclideanSpace ℝ (Fin 1)` admits a nonempty
Lipschitz partition of unity at scale `ε = 1 / 4` with at most `5` centers. -/
theorem exists_lipschitzPartitionOfUnity_unitInterval :
    ∃ (K : ℕ) (_z : Fin K → EuclideanSpace ℝ (Fin 1))
      (β : Fin K → EuclideanSpace ℝ (Fin 1) → ℝ),
      0 < K ∧ (K : ℝ) ≤ 5 ∧
      (∀ k x, 0 ≤ β k x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ∑ k : Fin K, β k (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1) ∧
      (∀ k, LipschitzWith (Real.toNNReal 256) (β k)) := by
  let C : Set (EuclideanSpace ℝ (Fin 1)) :=
    (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) '' Icc (0 : ℝ) 1
  have hC : IsCompact C := isCompact_unitInterval_euclidean
  have hCne : C.Nonempty := ⟨0 • unitVec1, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨K, z, β, -, -, -, hK_pos, hK_diam, hβ0, -, hβsum, -, -, hβlip⟩ :=
    exists_lipschitzPartitionOfUnity_of_compact hC (ε := (1 / 4 : ℝ)) (by norm_num)
  have hdiam_le : Metric.diam C ≤ 1 := by
    refine diam_le_of_forall_dist_le zero_le_one ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    change dist (s • unitVec1) (t • unitVec1) ≤ 1
    rw [dist_smul_unitVec1, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hK5 : (K : ℝ) ≤ 5 := by
    have h1 : Metric.diam C / (1 / 4 : ℝ) + 1 ≤ 5 := by linarith
    have h2 : (Metric.diam C / (1 / 4 : ℝ) + 1) ^ 1 ≤ 5 := by simpa using h1
    exact hK_diam.trans h2
  have h256 : (4 : ℝ) ^ (1 + 2) / (1 / 4 : ℝ) = 256 := by norm_num
  refine ⟨K, z, β, hK_pos hCne, hK5, hβ0, fun t ht ↦ hβsum _ ⟨t, ht, rfl⟩, ?_⟩
  intro k
  simpa only [h256] using hβlip k

/-- Non-vacuity witness: on the unit interval in `EuclideanSpace ℝ (Fin 1)`, a finite
`1`-Lipschitz approximation basis approximates the coordinate functional `x ↦ x 0` within `1 / 2`
using `[0, 1]`-valued coefficients. -/
theorem exists_lipschitzBasis_unitInterval :
    ∃ (N : ℕ) (f : Fin N → EuclideanSpace ℝ (Fin 1) → ℝ) (ϖ : Fin N → ℝ),
      (∀ i x, f i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, LipschitzWith (1 : ℝ≥0) (f i)) ∧
      (∀ i, ϖ i ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |t - ∑ i, ϖ i * f i (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))| < (1 / 2 : ℝ) := by
  let C : Set (EuclideanSpace ℝ (Fin 1)) :=
    (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) '' Icc (0 : ℝ) 1
  obtain ⟨N, f, -, hf01, hflip, happrox⟩ :=
    exists_lipschitzBasis_of_compact isCompact_unitInterval_euclidean
      (L := (1 : ℝ)) (ε := (1 / 2 : ℝ)) zero_le_one (by norm_num)
  let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hw01 : ∀ x ∈ C, w x ∈ Icc (0 : ℝ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    change (t • unitVec1) 0 ∈ Icc (0 : ℝ) 1
    simpa [PiLp.smul_apply, unitVec1_apply] using ht
  have hwLip : ∀ x ∈ C, ∀ y ∈ C, |w x - w y| ≤ 1 * dist x y := by
    rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩
    change |(s • unitVec1) 0 - (t • unitVec1) 0| ≤ 1 * dist (s • unitVec1) (t • unitVec1)
    rw [dist_smul_unitVec1]
    simp [PiLp.smul_apply, unitVec1_apply]
  obtain ⟨ϖ, hϖ01, hϖapprox⟩ := happrox w hw01 hwLip
  refine ⟨N, f, ϖ, hf01, by simpa using hflip, hϖ01, fun t ht ↦ ?_⟩
  have hmem : t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ C := ⟨t, ht, rfl⟩
  have h := hϖapprox _ hmem
  simpa [w, PiLp.smul_apply, unitVec1, unitVec1_apply] using h

/-- Sharpness counterexample for compactness: in `EuclideanSpace ℝ (Fin 1)`, `Set.univ` admits no
finite cover by open balls of any positive radius `s > 0`. -/
theorem not_exists_finset_ball_cover_univ {s : ℝ} (hs : 0 < s) :
    ¬ ∃ Z : Finset (EuclideanSpace ℝ (Fin 1)),
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ⋃ z ∈ Z, ball z s := by
  rintro ⟨Z, hcov⟩
  let R : ℝ := ∑ z ∈ Z, ‖z‖ + s + 1
  have hR_pos : 0 < R := by
    have hsum : 0 ≤ ∑ z ∈ Z, ‖z‖ := Finset.sum_nonneg fun z _ ↦ norm_nonneg z
    linarith
  let x : EuclideanSpace ℝ (Fin 1) := R • unitVec1
  obtain ⟨z, hzZ, hxz⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
  have hzx : dist x z < s := mem_ball.mp hxz
  have hx_norm : ‖x‖ = R := by rw [norm_smul_unitVec1, abs_of_pos hR_pos]
  have hz_norm : ‖z‖ ≤ ∑ y ∈ Z, ‖y‖ := Finset.single_le_sum (fun y _ ↦ norm_nonneg y) hzZ
  have htri : ‖x‖ - ‖z‖ ≤ dist x z := by
    rw [dist_eq_norm]
    exact norm_sub_norm_le x z
  linarith

/-- Sharpness counterexample for the Lipschitz bound: for any `N : ℕ` and any `[0, 1]`-weighted
combination of `N` globally `1`-Lipschitz functions, the steep `[0, 1]`-valued function
`x ↦ min 1 ((2 * N + 2) * max (x 0) 0)` fails uniform `1 / 4`-approximation on the embedded unit
interval. -/
theorem not_uniform_approx_steep_of_lipschitzBasis {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin 1) → ℝ} (hf : ∀ i, LipschitzWith (1 : ℝ≥0) (f i))
    {ϖ : Fin N → ℝ} (hϖ : ∀ i, ϖ i ∈ Icc (0 : ℝ) 1) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1,
      |min (1 : ℝ) ((2 * (N : ℝ) + 2) * max t 0) -
        ∑ i, ϖ i * f i (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))| < (1 / 4 : ℝ) := by
  intro happrox
  let t₁ : ℝ := 1 / (2 * (N : ℝ) + 2)
  have ht₁_pos : 0 < t₁ := by positivity
  have ht₁_le : t₁ ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
  have h0 := happrox 0 ⟨le_rfl, zero_le_one⟩
  have h1 := happrox t₁ ⟨ht₁_pos.le, ht₁_le⟩
  have hw0 : min (1 : ℝ) ((2 * (N : ℝ) + 2) * max (0 : ℝ) 0) = 0 := by simp
  have hw1 : min (1 : ℝ) ((2 * (N : ℝ) + 2) * max t₁ 0) = 1 := by
    rw [max_eq_left ht₁_pos.le]
    have hmul : (2 * (N : ℝ) + 2) * t₁ = 1 := by dsimp [t₁]; field_simp
    rw [hmul, min_self]
  rw [hw0, zero_sub, abs_neg] at h0
  rw [hw1] at h1
  let g0 : ℝ := ∑ i, ϖ i * f i ((0 : ℝ) • unitVec1)
  let g1 : ℝ := ∑ i, ϖ i * f i (t₁ • unitVec1)
  have hsum_lip : |g1 - g0| ≤ (N : ℝ) * t₁ := by
    have hterm : ∀ i : Fin N, |ϖ i * (f i (t₁ • unitVec1) - f i ((0 : ℝ) • unitVec1))| ≤ t₁ := by
      intro i
      have hfi : |f i (t₁ • unitVec1) - f i ((0 : ℝ) • unitVec1)| ≤ t₁ := by
        have hlip := (hf i).dist_le_mul (t₁ • unitVec1) ((0 : ℝ) • unitVec1)
        rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_smul_unitVec1, sub_zero,
          abs_of_pos ht₁_pos] at hlip
        exact hlip
      rw [abs_mul, abs_of_nonneg (hϖ i).1]
      calc
        ϖ i * |f i (t₁ • unitVec1) - f i ((0 : ℝ) • unitVec1)|
          ≤ 1 * t₁ := mul_le_mul (hϖ i).2 hfi (abs_nonneg _) zero_le_one
        _ = t₁ := one_mul t₁
    calc
      |g1 - g0| = |∑ i : Fin N, ϖ i * (f i (t₁ • unitVec1) - f i ((0 : ℝ) • unitVec1))| := by
          dsimp [g1, g0]
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin N, |ϖ i * (f i (t₁ • unitVec1) - f i ((0 : ℝ) • unitVec1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, t₁ := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (N : ℝ) * t₁ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hNt₁ : (N : ℝ) * t₁ < (1 / 2 : ℝ) := by
    dsimp [t₁]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have htri : (1 : ℝ) ≤ |g0| + |1 - g1| + |g1 - g0| := by
    have h1_le : (1 : ℝ) = g0 + (1 - g1) + (g1 - g0) := by ring
    calc
      (1 : ℝ) = |g0 + (1 - g1) + (g1 - g0)| := by rw [← h1_le, abs_one]
      _ ≤ |g0 + (1 - g1)| + |g1 - g0| := abs_add_le _ _
      _ ≤ |g0| + |1 - g1| + |g1 - g0| := by gcongr; exact abs_add_le _ _
  change |g0| < 1 / 4 at h0
  change |1 - g1| < 1 / 4 at h1
  linarith

end Witnesses

end Metric
