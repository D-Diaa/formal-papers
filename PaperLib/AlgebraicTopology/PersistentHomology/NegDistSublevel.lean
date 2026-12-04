module

public import PaperLib.AlgebraicTopology.Duality.SemialgebraicAlexander
public import PaperLib.AlgebraicTopology.PersistentHomology.LandscapeBottleneckStability
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.ConnectedComponents
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Exact Extended Persistence Barcode of Negative-Distance Sublevel Homology

For `1 ≤ n`, a compact semialgebraic subset `A ⊆ EuclideanSpace ℝ (Fin n)`, and a basepoint
`v : EuclideanSpace ℝ (Fin n)`, this module computes the exact extended persistence diagram
(barcode) of the degree-`(n - 1)` negative-distance sublevel persistent singular homology module
`AlgebraicTopology.negDistSublevelHomology ℚ A v (n - 1)`.

Combining natural semialgebraic Alexander duality with an explicit classification of the path
components of `Aᶜ ∪ Metric.ball v (-t)` as `t` varies over `ℝ`, we prove:
1. `negDistSublevelHomology ℚ A v (n - 1)` is naturally isomorphic to the direct sum of the
   interval module `[-infDist v Aᶜ, 0)` (present when `0 < infDist v Aᶜ`) and the essential ray
   modules `[-infDist v C, ∞)` over all connected components `C` of `Aᶜ` other than a component
   attaining `infDist v Aᶜ`.
2. Consequently `AlgebraicTopology.HasExtendedBarcode` holds for the canonical diagram
   `AlgebraicTopology.negDistSublevelDiagram`, whose finite part is the single bar
   `(-infDist v Aᶜ, 0)` when `0 < infDist v Aᶜ` and empty otherwise, so twice the persistence
   landscape supremum norm equals `Metric.infDist v Aᶜ`.
3. Extended bottleneck stability, finite bottleneck stability, and landscape supremum-norm
   stability with respect to the basepoint `v`.

All results are proved under standard Lean axioms.

## Main declarations

* `AlgebraicTopology.negDistSublevelDiagram`
* `AlgebraicTopology.negDistSublevelDiagram_def`
* `AlgebraicTopology.hasExtendedBarcode_negDistSublevelDiagram`
* `AlgebraicTopology.toPersistenceDiagram_negDistSublevelDiagram`
* `AlgebraicTopology.two_mul_supNorm_landscape_negDistSublevelDiagram`
* `AlgebraicTopology.extendedDiagramBottleneckDist_negDistSublevelDiagram_le`
* `AlgebraicTopology.bottleneckDist_toPersistenceDiagram_negDistSublevelDiagram_le`
* `AlgebraicTopology.abs_two_mul_supNorm_landscape_negDistSublevelDiagram_sub_le`
-/

namespace AlgebraicTopology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology PaperLib.AlgebraicTopology
open PaperLib.CategoryTheory
open scoped NNReal ENNReal

public section

/-! ### 1. Sublevel Geometry and Complement Components -/

section SublevelGeometry

private noncomputable def negDistSublevelSet {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  A \ Metric.ball v (-t)

private lemma mem_negDistSublevelSet_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ negDistSublevelSet A v t ↔ x ∈ A ∧ -dist v x ≤ t := by
  simp only [negDistSublevelSet, Set.mem_sdiff, Metric.mem_ball, dist_comm x v, not_lt]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, h⟩ ↦ ⟨hx, by linarith⟩⟩

private lemma negDistSublevelSet_mono {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) {s t : ℝ} (hst : s ≤ t) :
    negDistSublevelSet A v s ⊆ negDistSublevelSet A v t := by
  intro x hx
  rw [mem_negDistSublevelSet_iff] at hx ⊢
  exact ⟨hx.1, hx.2.trans hst⟩

private lemma negDistSublevelSet_compl {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (negDistSublevelSet A v t)ᶜ = Aᶜ ∪ Metric.ball v (-t) := by
  ext x
  simp [negDistSublevelSet, Set.sdiff_eq, or_comm]

private lemma isCompact_negDistSublevelSet {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    IsCompact (negDistSublevelSet A v t) :=
  hcomp.diff Metric.isOpen_ball

private lemma isSemialgebraic_preimage_ball {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' Metric.ball v r) := by
  by_cases hr : 0 < r
  · have hEq : (WithLp.toLp 2 ⁻¹' Metric.ball v r) =
        {x : Fin n → ℝ |
          MvPolynomial.eval x
            (∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (v.ofLp i)) ^ 2) <
          MvPolynomial.eval x (MvPolynomial.C (r ^ 2))} := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_ofPred, map_sum, map_pow, map_sub,
        MvPolynomial.eval_X, MvPolynomial.eval_C]
      rw [EuclideanSpace.dist_eq]
      have hsq : Real.sqrt (∑ i : Fin n, dist (x i) (v.ofLp i) ^ 2) < r ↔
          ∑ i : Fin n, dist (x i) (v.ofLp i) ^ 2 < r ^ 2 := by
        rw [Real.sqrt_lt' hr]
      simpa [Real.dist_eq, sq_abs] using hsq
    rw [hEq]
    exact TauCeti.isSemialgebraic_eval_lt _ _
  · have hempty : WithLp.toLp 2 ⁻¹' Metric.ball v r = ∅ := by
      rw [Metric.ball_eq_empty.mpr (not_lt.mp hr)]
      rfl
    rw [hempty]
    exact TauCeti.isSemialgebraic_empty

private lemma isSemialgebraic_negDistSublevelSet {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' negDistSublevelSet A v t) := by
  change TauCeti.IsSemialgebraic ((WithLp.toLp 2 ⁻¹' A) \ (WithLp.toLp 2 ⁻¹' Metric.ball v (-t)))
  exact hsa.sdiff (isSemialgebraic_preimage_ball v (-t))

private lemma norm_toLp_piSingle_of_nonneg {n : ℕ} (i₀ : Fin n) {R : ℝ} (hR : 0 ≤ R) :
    ‖WithLp.toLp 2 (Pi.single i₀ R : Fin n → ℝ)‖ = R := by
  classical
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖(Pi.single i₀ R : Fin n → ℝ) i‖ ^ 2 = R ^ 2 := by
    rw [Finset.sum_eq_single i₀]
    · simp [Real.norm_eq_abs, sq_abs]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  rw [hsum, Real.sqrt_sq hR]

private lemma compl_nonempty_of_isCompact {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A) : Aᶜ.Nonempty := by
  obtain ⟨r, hr⟩ := hcomp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max r 0 + 1
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ R : Fin n → ℝ)
  refine ⟨e, fun heA ↦ ?_⟩
  have hlt : dist e 0 < r := hr heA
  have hnorm : ‖e‖ = R := norm_toLp_piSingle_of_nonneg ⟨0, hn⟩ (by positivity)
  rw [dist_zero_right, hnorm] at hlt
  linarith [le_max_left r 0]

private lemma infDist_compl_eq_inf' {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) :
    let _ : Finite (ConnectedComponents ↥Aᶜ) :=
      finite_connectedComponents_compl_of_isSemialgebraic hsa
    let _ : Fintype (ConnectedComponents ↥Aᶜ) := Fintype.ofFinite _
    let _ : Nonempty (ConnectedComponents ↥Aᶜ) :=
      let ⟨x, hx⟩ := compl_nonempty_of_isCompact hn hcomp
      ⟨ConnectedComponents.mk ⟨x, hx⟩⟩
    Metric.infDist v Aᶜ =
      Finset.univ.inf' Finset.univ_nonempty (fun c : ConnectedComponents ↥Aᶜ ↦
        Metric.infDist v c.carrierIn) := by
  have _ : Finite (ConnectedComponents ↥Aᶜ) :=
    finite_connectedComponents_compl_of_isSemialgebraic hsa
  let _ : Fintype (ConnectedComponents ↥Aᶜ) := Fintype.ofFinite _
  obtain ⟨x₀, hx₀⟩ := compl_nonempty_of_isCompact hn hcomp
  have _ : Nonempty (ConnectedComponents ↥Aᶜ) := ⟨ConnectedComponents.mk ⟨x₀, hx₀⟩⟩
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun c _ ↦ ?_
    exact Metric.infDist_le_infDist_of_subset c.carrierIn_subset c.carrierIn_nonempty
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hyA, hydist⟩ := (Metric.infDist_lt_iff ⟨x₀, hx₀⟩).mp
      (show Metric.infDist v Aᶜ < Metric.infDist v Aᶜ + ε by linarith)
    let c : ConnectedComponents ↥Aᶜ := ConnectedComponents.mk ⟨y, hyA⟩
    have hyc : y ∈ c.carrierIn := ConnectedComponents.mem_carrierIn_iff.mpr ⟨hyA, rfl⟩
    calc
      Finset.univ.inf' Finset.univ_nonempty (fun c' : ConnectedComponents ↥Aᶜ ↦
          Metric.infDist v c'.carrierIn)
          ≤ Metric.infDist v c.carrierIn := Finset.inf'_le _ (Finset.mem_univ c)
      _ ≤ dist v y := Metric.infDist_le_dist_of_mem hyc
      _ ≤ Metric.infDist v Aᶜ + ε := hydist.le

private lemma exists_min_complComponent {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ c₀ : ConnectedComponents ↥Aᶜ, Metric.infDist v c₀.carrierIn = Metric.infDist v Aᶜ := by
  have _ : Finite (ConnectedComponents ↥Aᶜ) :=
    finite_connectedComponents_compl_of_isSemialgebraic hsa
  let _ : Fintype (ConnectedComponents ↥Aᶜ) := Fintype.ofFinite _
  obtain ⟨x₀, hx₀⟩ := compl_nonempty_of_isCompact hn hcomp
  have _ : Nonempty (ConnectedComponents ↥Aᶜ) := ⟨ConnectedComponents.mk ⟨x₀, hx₀⟩⟩
  obtain ⟨c₀, -, hc₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun c : ConnectedComponents ↥Aᶜ ↦ Metric.infDist v c.carrierIn)
  exact ⟨c₀, hc₀.symm.trans (infDist_compl_eq_inf' hn hcomp hsa v).symm⟩

private noncomputable def minComplComponent {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) : ConnectedComponents ↥Aᶜ :=
  (exists_min_complComponent hn hcomp hsa v).choose

private lemma infDist_minComplComponent {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist v (minComplComponent hn hcomp hsa v).carrierIn = Metric.infDist v Aᶜ :=
  (exists_min_complComponent hn hcomp hsa v).choose_spec

private lemma infDist_compl_le_infDist_carrierIn {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (v : EuclideanSpace ℝ (Fin n))
    (c : ConnectedComponents ↥Aᶜ) :
    Metric.infDist v Aᶜ ≤ Metric.infDist v c.carrierIn :=
  Metric.infDist_le_infDist_of_subset c.carrierIn_subset c.carrierIn_nonempty

end SublevelGeometry

/-! ### 2. Path Components of `Aᶜ ∪ Metric.ball v (-t)` -/

section ComplementPathComponents

private abbrev BarIdx {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) : Type :=
  { _u : Unit // 0 < Metric.infDist v Aᶜ } ⊕
    { c : ConnectedComponents ↥Aᶜ // c ≠ minComplComponent hn hcomp hsa v }

private noncomputable def barPair {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) : BarIdx hn hcomp hsa v → ℝ × WithTop ℝ
  | Sum.inl _ => (-Metric.infDist v Aᶜ, (0 : WithTop ℝ))
  | Sum.inr c => (-Metric.infDist v c.1.carrierIn, ⊤)

private noncomputable def barSet {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) : BarIdx hn hcomp hsa v → Set ℝ
  | Sum.inl _ => Set.Ico (-Metric.infDist v Aᶜ) 0
  | Sum.inr c => Set.Ici (-Metric.infDist v c.1.carrierIn)

private lemma barSet_ordConnected {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) (k : BarIdx hn hcomp hsa v) :
    (barSet hn hcomp hsa v k).OrdConnected := by
  cases k with
  | inl _ => exact Set.ordConnected_Ico
  | inr _ => exact Set.ordConnected_Ici

private noncomputable def basePt {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (minComplComponent hn hcomp hsa v).carrierIn_nonempty.some

private lemma basePt_mem_carrierIn {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) :
    basePt hn hcomp hsa v ∈ (minComplComponent hn hcomp hsa v).carrierIn :=
  (minComplComponent hn hcomp hsa v).carrierIn_nonempty.some_mem

private lemma basePt_mem_compl_sublevel {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    basePt hn hcomp hsa v ∈ (negDistSublevelSet A v t)ᶜ := by
  rw [negDistSublevelSet_compl]
  exact Or.inl (ConnectedComponents.carrierIn_subset _ (basePt_mem_carrierIn hn hcomp hsa v))

private noncomputable def barRep {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) : BarIdx hn hcomp hsa v → EuclideanSpace ℝ (Fin n)
  | Sum.inl _ => v
  | Sum.inr c => c.1.carrierIn_nonempty.some

private lemma barRep_mem_compl_sublevel {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) {k : BarIdx hn hcomp hsa v} {t : ℝ}
    (ht : t ∈ barSet hn hcomp hsa v k) :
    barRep hn hcomp hsa v k ∈ (negDistSublevelSet A v t)ᶜ := by
  rw [negDistSublevelSet_compl]
  cases k with
  | inl _ =>
      refine Or.inr ?_
      rw [barSet, Set.mem_Ico] at ht
      simp only [barRep, Metric.mem_ball, dist_self]
      linarith [ht.2]
  | inr c =>
      exact Or.inl (ConnectedComponents.carrierIn_subset _ c.1.carrierIn_nonempty.some_mem)

private lemma isOpen_carrierIn_compl {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (c : ConnectedComponents ↥Aᶜ) : IsOpen c.carrierIn := by
  obtain ⟨x, hx⟩ := c.carrierIn_nonempty
  rw [c.carrierIn_eq_connectedComponentIn hx]
  exact hcomp.isClosed.isOpen_compl.connectedComponentIn

private lemma joinedIn_carrierIn {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (c : ConnectedComponents ↥Aᶜ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ c.carrierIn) (hy : y ∈ c.carrierIn) :
    JoinedIn c.carrierIn x y := by
  have heq := c.carrierIn_eq_connectedComponentIn hx
  rw [heq] at hy ⊢
  exact hcomp.isClosed.isOpen_compl.joinedIn_of_mem_connectedComponentIn hy

private lemma joinedIn_ball {n : ℕ} {v x y : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hx : x ∈ Metric.ball v r) (hy : y ∈ Metric.ball v r) :
    JoinedIn (Metric.ball v r) x y :=
  ((convex_ball v r).isPathConnected ⟨x, hx⟩).joinedIn x hx y hy

private lemma joinedIn_compl_sublevel_of_lt_neg_infDist {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (v : EuclideanSpace ℝ (Fin n)) {c : ConnectedComponents ↥Aᶜ} {t : ℝ}
    (ht : t < -Metric.infDist v c.carrierIn) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ c.carrierIn) :
    JoinedIn (negDistSublevelSet A v t)ᶜ y v := by
  have hlt : Metric.infDist v c.carrierIn < -t := by linarith
  obtain ⟨z, hzc, hzball⟩ := (Metric.infDist_lt_iff c.carrierIn_nonempty).mp hlt
  have hsub_c : c.carrierIn ⊆ (negDistSublevelSet A v t)ᶜ := by
    rw [negDistSublevelSet_compl]
    exact c.carrierIn_subset.trans Set.subset_union_left
  have hsub_b : Metric.ball v (-t) ⊆ (negDistSublevelSet A v t)ᶜ := by
    rw [negDistSublevelSet_compl]
    exact Set.subset_union_right
  have hzball' : z ∈ Metric.ball v (-t) := by rwa [Metric.mem_ball, dist_comm]
  have hvball : v ∈ Metric.ball v (-t) := by
    rw [Metric.mem_ball, dist_self]
    exact lt_of_le_of_lt Metric.infDist_nonneg hlt
  exact ((joinedIn_carrierIn hcomp c hy hzc).mono hsub_c).trans
    ((joinedIn_ball hzball' hvball).mono hsub_b)

private lemma joinedIn_compl_sublevel_v_basePt {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t < -Metric.infDist v Aᶜ) :
    JoinedIn (negDistSublevelSet A v t)ᶜ v (basePt hn hcomp hsa v) := by
  rw [← infDist_minComplComponent hn hcomp hsa v] at ht
  exact (joinedIn_compl_sublevel_of_lt_neg_infDist hcomp v ht
    (basePt_mem_carrierIn hn hcomp hsa v)).symm

private lemma joinedIn_compl_sublevel_basePt_of_lt {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) {c : ConnectedComponents ↥Aᶜ} {t : ℝ}
    (ht : t < -Metric.infDist v c.carrierIn) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ c.carrierIn) :
    JoinedIn (negDistSublevelSet A v t)ᶜ y (basePt hn hcomp hsa v) := by
  have ht0 : t < -Metric.infDist v Aᶜ :=
    lt_of_lt_of_le ht (neg_le_neg (infDist_compl_le_infDist_carrierIn v c))
  exact (joinedIn_compl_sublevel_of_lt_neg_infDist hcomp v ht hy).trans
    (joinedIn_compl_sublevel_v_basePt hn hcomp hsa v ht0)

private lemma not_joinedIn_of_open_sep {X : Type*} [TopologicalSpace X] {U W : Set X}
    (hW : IsOpen W) (hUW : IsOpen (U \ W)) {x y : X} (hx : x ∈ W) (hy : y ∈ U \ W) :
    ¬ JoinedIn U x y := by
  rintro ⟨γ, hγ⟩
  let S : Set unitInterval := γ ⁻¹' W
  have hS_open : IsOpen S := hW.preimage γ.continuous
  have hS_compl_open : IsOpen Sᶜ := by
    have hEq : Sᶜ = γ ⁻¹' (U \ W) := by
      ext s
      simp only [S, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff]
      exact ⟨fun hs ↦ ⟨hγ s, hs⟩, fun h ↦ h.2⟩
    rw [hEq]
    exact hUW.preimage γ.continuous
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hS_compl_open, hS_open⟩
  have h0 : (0 : unitInterval) ∈ S := by simpa [S] using hx
  have h1 : (1 : unitInterval) ∉ S := by simpa [S] using hy.2
  rcases isClopen_iff.mp hclopen with h0' | h1'
  · rw [h0'] at h0; exact h0
  · rw [h1'] at h1; exact h1 trivial

private lemma disjoint_carrierIn_ball_of_neg_infDist_le {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (v : EuclideanSpace ℝ (Fin n))
    (c : ConnectedComponents ↥Aᶜ) {t : ℝ} (ht : -Metric.infDist v c.carrierIn ≤ t) :
    Disjoint c.carrierIn (Metric.ball v (-t)) := by
  rw [Set.disjoint_left]
  intro x hxc hxb
  rw [Metric.mem_ball, dist_comm] at hxb
  linarith [Metric.infDist_le_dist_of_mem hxc (x := v)]

private lemma isOpen_compl_sublevel_sdiff_carrierIn {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (v : EuclideanSpace ℝ (Fin n)) (c : ConnectedComponents ↥Aᶜ) {t : ℝ}
    (ht : -Metric.infDist v c.carrierIn ≤ t) :
    IsOpen ((negDistSublevelSet A v t)ᶜ \ c.carrierIn) := by
  have hdisj := disjoint_carrierIn_ball_of_neg_infDist_le v c ht
  have hEq : (negDistSublevelSet A v t)ᶜ \ c.carrierIn =
      (⋃ c' : {c' : ConnectedComponents ↥Aᶜ // c' ≠ c}, c'.1.carrierIn) ∪ Metric.ball v (-t) := by
    rw [negDistSublevelSet_compl]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨hxA | hxb, hxc⟩
      · left
        let c' : ConnectedComponents ↥Aᶜ := ConnectedComponents.mk ⟨x, hxA⟩
        have hxc' : x ∈ c'.carrierIn := ConnectedComponents.mem_carrierIn_iff.mpr ⟨hxA, rfl⟩
        exact ⟨c', fun h ↦ hxc (h ▸ hxc'), hxc'⟩
      · exact Or.inr hxb
    · rintro (⟨c', hne, hxc'⟩ | hxb)
      · refine ⟨Or.inl (c'.carrierIn_subset hxc'), fun hxc ↦
          hne (ConnectedComponents.eq_of_mem_carrierIn hxc' hxc)⟩
      · exact ⟨Or.inr hxb, fun hxc ↦ Set.disjoint_left.mp hdisj hxc hxb⟩
  rw [hEq]
  exact (isOpen_iUnion fun c' : {c' : ConnectedComponents ↥Aᶜ // c' ≠ c} ↦
    isOpen_carrierIn_compl hcomp c'.1).union Metric.isOpen_ball

private lemma isOpen_compl_sublevel_sdiff_ball {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : -Metric.infDist v Aᶜ ≤ t) :
    IsOpen ((negDistSublevelSet A v t)ᶜ \ Metric.ball v (-t)) := by
  have hdisj : Disjoint Aᶜ (Metric.ball v (-t)) := by
    rw [Set.disjoint_left]
    intro x hxA hxb
    rw [Metric.mem_ball, dist_comm] at hxb
    linarith [Metric.infDist_le_dist_of_mem hxA (x := v)]
  have hEq : (negDistSublevelSet A v t)ᶜ \ Metric.ball v (-t) = Aᶜ := by
    rw [negDistSublevelSet_compl, Set.union_sdiff_right, hdisj.sdiff_eq_left]
  rw [hEq]
  exact hcomp.isClosed.isOpen_compl

private lemma joined_subtype_iff_joinedIn {X : Type*} [TopologicalSpace X] {U : Set X}
    {x y : ↥U} : Joined x y ↔ JoinedIn U x.1 y.1 := by
  constructor
  · rintro ⟨γ⟩
    exact ⟨γ.map continuous_subtype_val, fun t ↦ (γ t).2⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨⟨⟨fun t ↦ ⟨γ t, hγ t⟩, γ.continuous.subtype_mk hγ⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩⟩

private lemma zerothHomotopy_mk_eq_iff_joinedIn {X : Type*} [TopologicalSpace X] {U : Set X}
    {x y : ↥U} : ZerothHomotopy.mk x = ZerothHomotopy.mk y ↔ JoinedIn U x.1 y.1 := by
  rw [← joined_subtype_iff_joinedIn]
  exact Quotient.eq''

private lemma barRep_not_joined_basePt {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) {k : BarIdx hn hcomp hsa v} {t : ℝ}
    (ht : t ∈ barSet hn hcomp hsa v k) :
    ¬ JoinedIn (negDistSublevelSet A v t)ᶜ (barRep hn hcomp hsa v k)
      (basePt hn hcomp hsa v) := by
  cases k with
  | inl _ =>
      rw [barSet, Set.mem_Ico] at ht
      have hv_ball : v ∈ Metric.ball v (-t) := by
        rw [Metric.mem_ball, dist_self]; linarith [ht.2]
      have hdisj : Disjoint Aᶜ (Metric.ball v (-t)) := by
        rw [Set.disjoint_left]
        intro x hxA hxb
        rw [Metric.mem_ball, dist_comm] at hxb
        linarith [Metric.infDist_le_dist_of_mem hxA (x := v)]
      have hbase_not_ball : basePt hn hcomp hsa v ∉ Metric.ball v (-t) :=
        Set.disjoint_left.mp hdisj
          (ConnectedComponents.carrierIn_subset _ (basePt_mem_carrierIn hn hcomp hsa v))
      exact not_joinedIn_of_open_sep Metric.isOpen_ball
        (isOpen_compl_sublevel_sdiff_ball hcomp v ht.1) hv_ball
        ⟨basePt_mem_compl_sublevel hn hcomp hsa v t, hbase_not_ball⟩
  | inr c =>
      rw [barSet, Set.mem_Ici] at ht
      have hnotmem : basePt hn hcomp hsa v ∉ c.1.carrierIn := fun hmem ↦
        c.2 (ConnectedComponents.eq_of_mem_carrierIn hmem (basePt_mem_carrierIn hn hcomp hsa v))
      exact not_joinedIn_of_open_sep (isOpen_carrierIn_compl hcomp c.1)
        (isOpen_compl_sublevel_sdiff_carrierIn hcomp v c.1 ht)
        c.1.carrierIn_nonempty.some_mem
        ⟨basePt_mem_compl_sublevel hn hcomp hsa v t, hnotmem⟩

private noncomputable def activeBarToZeroth {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    { k : BarIdx hn hcomp hsa v // t ∈ barSet hn hcomp hsa v k } →
      { q : ZerothHomotopy ↥(negDistSublevelSet A v t)ᶜ //
        q ≠ ZerothHomotopy.mk ⟨basePt hn hcomp hsa v,
          basePt_mem_compl_sublevel hn hcomp hsa v t⟩ } :=
  fun ⟨k, ht⟩ ↦
    ⟨ZerothHomotopy.mk ⟨barRep hn hcomp hsa v k, barRep_mem_compl_sublevel hn hcomp hsa v ht⟩,
      fun h ↦ barRep_not_joined_basePt hn hcomp hsa v ht
        (zerothHomotopy_mk_eq_iff_joinedIn.mp h)⟩

private lemma activeBarToZeroth_bijective {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Function.Bijective (activeBarToZeroth hn hcomp hsa v t) := by
  constructor
  · rintro ⟨k₁, ht₁⟩ ⟨k₂, ht₂⟩ hEq
    have hj : JoinedIn (negDistSublevelSet A v t)ᶜ
        (barRep hn hcomp hsa v k₁) (barRep hn hcomp hsa v k₂) :=
      zerothHomotopy_mk_eq_iff_joinedIn.mp (congrArg Subtype.val hEq)
    apply Subtype.ext
    cases k₁ with
    | inl u₁ =>
        cases k₂ with
        | inl u₂ => exact congrArg Sum.inl (Subsingleton.elim u₁ u₂)
        | inr c₂ =>
            rw [barSet, Set.mem_Ici] at ht₂
            have hv_not : v ∉ c₂.1.carrierIn := fun hv ↦ by
              linarith [u₁.2, Metric.infDist_zero_of_mem (c₂.1.carrierIn_subset hv)]
            exact absurd hj.symm (not_joinedIn_of_open_sep (isOpen_carrierIn_compl hcomp c₂.1)
              (isOpen_compl_sublevel_sdiff_carrierIn hcomp v c₂.1 ht₂)
              c₂.1.carrierIn_nonempty.some_mem
              ⟨barRep_mem_compl_sublevel hn hcomp hsa v ht₁, hv_not⟩)
    | inr c₁ =>
        cases k₂ with
        | inl u₂ =>
            rw [barSet, Set.mem_Ici] at ht₁
            have hv_not : v ∉ c₁.1.carrierIn := fun hv ↦ by
              linarith [u₂.2, Metric.infDist_zero_of_mem (c₁.1.carrierIn_subset hv)]
            exact absurd hj (not_joinedIn_of_open_sep (isOpen_carrierIn_compl hcomp c₁.1)
              (isOpen_compl_sublevel_sdiff_carrierIn hcomp v c₁.1 ht₁)
              c₁.1.carrierIn_nonempty.some_mem
              ⟨barRep_mem_compl_sublevel hn hcomp hsa v ht₂, hv_not⟩)
        | inr c₂ =>
            rw [barSet, Set.mem_Ici] at ht₁
            by_contra hne
            have hcne : c₁.1 ≠ c₂.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
            have hnot : c₂.1.carrierIn_nonempty.some ∉ c₁.1.carrierIn := fun hm ↦
              hcne (ConnectedComponents.eq_of_mem_carrierIn hm c₂.1.carrierIn_nonempty.some_mem)
            exact not_joinedIn_of_open_sep (isOpen_carrierIn_compl hcomp c₁.1)
              (isOpen_compl_sublevel_sdiff_carrierIn hcomp v c₁.1 ht₁)
              c₁.1.carrierIn_nonempty.some_mem
              ⟨barRep_mem_compl_sublevel hn hcomp hsa v ht₂, hnot⟩ hj
  · rintro ⟨q, hq⟩
    induction q using Quotient.ind with
    | _ y =>
      have hyU : y.1 ∈ Aᶜ ∪ Metric.ball v (-t) := by
        rw [← negDistSublevelSet_compl]; exact y.2
      have hnotj : ¬ JoinedIn (negDistSublevelSet A v t)ᶜ y.1 (basePt hn hcomp hsa v) :=
        fun hj ↦ hq (zerothHomotopy_mk_eq_iff_joinedIn.mpr hj)
      rcases hyU with hyA | hyb
      · let c : ConnectedComponents ↥Aᶜ := ConnectedComponents.mk ⟨y.1, hyA⟩
        have hyc : y.1 ∈ c.carrierIn := ConnectedComponents.mem_carrierIn_iff.mpr ⟨hyA, rfl⟩
        have hcne : c ≠ minComplComponent hn hcomp hsa v := by
          intro hEq
          have hy0 : y.1 ∈ (minComplComponent hn hcomp hsa v).carrierIn := hEq ▸ hyc
          have hsub : (minComplComponent hn hcomp hsa v).carrierIn ⊆
              (negDistSublevelSet A v t)ᶜ := by
            rw [negDistSublevelSet_compl]
            exact ConnectedComponents.carrierIn_subset _ |>.trans Set.subset_union_left
          exact hnotj ((joinedIn_carrierIn hcomp _ hy0
            (basePt_mem_carrierIn hn hcomp hsa v)).mono hsub)
        have ht_ge : -Metric.infDist v c.carrierIn ≤ t := by
          by_contra hlt
          push Not at hlt
          exact hnotj (joinedIn_compl_sublevel_basePt_of_lt hn hcomp hsa v hlt hyc)
        refine ⟨⟨Sum.inr ⟨c, hcne⟩, ht_ge⟩, Subtype.ext ?_⟩
        change ZerothHomotopy.mk _ = ZerothHomotopy.mk y
        rw [zerothHomotopy_mk_eq_iff_joinedIn]
        have hsub : c.carrierIn ⊆ (negDistSublevelSet A v t)ᶜ := by
          rw [negDistSublevelSet_compl]
          exact c.carrierIn_subset.trans Set.subset_union_left
        exact (joinedIn_carrierIn hcomp c c.carrierIn_nonempty.some_mem hyc).mono hsub
      · have ht_lt : t < 0 := by
          have : 0 < -t := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hyb)
          linarith
        have hvball : v ∈ Metric.ball v (-t) := by rw [Metric.mem_ball, dist_self]; linarith
        have hsub_b : Metric.ball v (-t) ⊆ (negDistSublevelSet A v t)ᶜ := by
          rw [negDistSublevelSet_compl]; exact Set.subset_union_right
        have ht_ge : -Metric.infDist v Aᶜ ≤ t := by
          by_contra hlt
          push Not at hlt
          exact hnotj (((joinedIn_ball hyb hvball).mono hsub_b).trans
            (joinedIn_compl_sublevel_v_basePt hn hcomp hsa v hlt))
        refine ⟨⟨Sum.inl ⟨(), by linarith⟩, ⟨ht_ge, ht_lt⟩⟩, Subtype.ext ?_⟩
        change ZerothHomotopy.mk _ = ZerothHomotopy.mk y
        rw [zerothHomotopy_mk_eq_iff_joinedIn]
        exact (joinedIn_ball hvball hyb).mono hsub_b

private noncomputable def activeBarEquivZeroth {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    { k : BarIdx hn hcomp hsa v // t ∈ barSet hn hcomp hsa v k } ≃
      { q : ZerothHomotopy ↥(negDistSublevelSet A v t)ᶜ //
        q ≠ ZerothHomotopy.mk ⟨basePt hn hcomp hsa v,
          basePt_mem_compl_sublevel hn hcomp hsa v t⟩ } :=
  Equiv.ofBijective (activeBarToZeroth hn hcomp hsa v t)
    (activeBarToZeroth_bijective hn hcomp hsa v t)

end ComplementPathComponents

/-! ### 3. Reduced Zeroth Homology Generators and Persistence Module Isomorphisms -/

section PersistenceModuleIso

private noncomputable def reducedZeroGen {X : TopCat.{0}} (x₀ y : X) :
    (TauCeti.reducedSingularHomologyFunctor ratMod 0).obj X :=
  ((TauCeti.singularHomology₀SplitIso ratMod x₀).hom ≫ biprod.fst).hom
    ((TauCeti.singularHomology₀Section ratMod y).hom (1 : ℚ))

private lemma reducedSingularHomologyι_reducedZeroGen {X : TopCat.{0}} (x₀ y : X) :
    ((TauCeti.reducedSingularHomologyι ratMod 0).app X).hom (reducedZeroGen x₀ y) =
      (TauCeti.singularHomology₀Section ratMod y -
        TauCeti.singularHomology₀Section ratMod x₀).hom (1 : ℚ) := by
  have hcomp :
      TauCeti.singularHomology₀Section ratMod y ≫
          ((TauCeti.singularHomology₀SplitIso ratMod x₀).hom ≫ biprod.fst) ≫
          (TauCeti.reducedSingularHomologyι ratMod 0).app X =
        TauCeti.singularHomology₀Section ratMod y -
          TauCeti.singularHomology₀Section ratMod x₀ := by
    rw [TauCeti.singularHomology₀SplitIso_hom_fst, TauCeti.reducedSingularHomologyι_zero_app,
      Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
      Category.id_comp, kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, TauCeti.singularHomology₀Section_singularHomology₀ε, Category.id_comp]
  have h1 := congrArg (fun f : ratMod ⟶ _ ↦ f.hom (1 : ℚ)) hcomp
  simpa only [reducedZeroGen, ModuleCat.hom_comp, LinearMap.comp_apply] using h1

private lemma reducedZeroGen_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (x₀ y : X) :
    ((TauCeti.reducedSingularHomologyFunctor ratMod 0).map f).hom (reducedZeroGen x₀ y) =
      reducedZeroGen (f x₀) (f y) := by
  have hmono : Function.Injective ((TauCeti.reducedSingularHomologyι ratMod 0).app Y).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hmono
  have hnat := ConcreteCategory.congr_hom
    ((TauCeti.reducedSingularHomologyι ratMod 0).naturality f) (reducedZeroGen x₀ y)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  change ((TauCeti.reducedSingularHomologyι ratMod 0).app Y).hom
      (((TauCeti.reducedSingularHomologyFunctor ratMod 0).map f).hom (reducedZeroGen x₀ y)) = _
  rw [hnat, reducedSingularHomologyι_reducedZeroGen, reducedSingularHomologyι_reducedZeroGen]
  have hsec :
      (TauCeti.singularHomology₀Section ratMod y -
          TauCeti.singularHomology₀Section ratMod x₀) ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map f =
      TauCeti.singularHomology₀Section ratMod (f y) -
        TauCeti.singularHomology₀Section ratMod (f x₀) := by
    rw [Preadditive.sub_comp, TauCeti.singularHomology₀Section_naturality,
      TauCeti.singularHomology₀Section_naturality]
  have h1 := congrArg (fun g : ratMod ⟶ _ ↦ g.hom (1 : ℚ)) hsec
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h1

private lemma reducedZeroGen_eq_zero_of_joined {X : TopCat.{0}} {x₀ y : X} (h : Joined y x₀) :
    reducedZeroGen x₀ y = 0 := by
  have hmono : Function.Injective ((TauCeti.reducedSingularHomologyι ratMod 0).app X).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hmono
  rw [map_zero, reducedSingularHomologyι_reducedZeroGen,
    TauCeti.singularHomology₀Section_eq_of_joined ratMod h, sub_self]
  rfl

private lemma reducedZeroGen_eq_iso_inv {X : TopCat.{0}} (x₀ y : X)
    (hy : ZerothHomotopy.mk y ≠ ZerothHomotopy.mk x₀) :
    reducedZeroGen x₀ y =
      (Sigma.ι (fun _ : {c : ZerothHomotopy X // c ≠ ZerothHomotopy.mk x₀} ↦ ratMod)
          ⟨ZerothHomotopy.mk y, hy⟩ ≫
        (TauCeti.reducedSingularHomology₀Iso ratMod x₀).inv).hom (1 : ℚ) := by
  have hmono : Function.Injective ((TauCeti.reducedSingularHomologyι ratMod 0).app X).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hmono
  rw [reducedSingularHomologyι_reducedZeroGen]
  have hι := TauCeti.ι_reducedSingularHomology₀Iso_inv_ι ratMod x₀ y hy
  simpa [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply] using
    (congrArg (fun g : ratMod ⟶ _ ↦ g.hom (1 : ℚ)) hι).symm

/-- Pointwise product persistence module of a family of persistence modules over `ℚ`. -/
private noncomputable def piFunctor {ι : Type} (F : ι → ℝ ⥤ ModuleCat.{0} ℚ) :
    ℝ ⥤ ModuleCat.{0} ℚ where
  obj t := ModuleCat.of ℚ (∀ i : ι, (F i).obj t)
  map h := ModuleCat.ofHom
    { toFun := fun g i ↦ ((F i).map h).hom (g i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  map_id t := ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun i ↦ by
    change ((F i).map (𝟙 t)).hom (g i) = g i
    rw [(F i).map_id]; rfl
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun i ↦ by
    change ((F i).map (f ≫ g)).hom (x i) = ((F i).map g).hom (((F i).map f).hom (x i))
    rw [(F i).map_comp]; rfl

private noncomputable def piFunctorIsoCoproduct {ι : Type} [Fintype ι]
    (F : ι → ℝ ⥤ ModuleCat.{0} ℚ) : piFunctor F ≅ ∐ F := by
  classical
  let ιMap : ∀ i : ι, F i ⟶ piFunctor F := fun i ↦
    { app := fun t ↦ ModuleCat.ofHom
        { toFun := fun x ↦ Pi.single (M := fun j ↦ (F j).obj t) i x
          map_add' := fun x y ↦ Pi.single_add (f := fun j ↦ (F j).obj t) i x y
          map_smul' := fun r x ↦ by
            simpa using (Pi.single_smul (f := fun j ↦ (F j).obj t) i r x) }
      naturality := fun {s t} h ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun j ↦ by
        change Pi.single (M := fun j ↦ (F j).obj t) i (((F i).map h).hom x) j =
          ((F j).map h).hom (Pi.single (M := fun j ↦ (F j).obj s) i x j)
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji] }
  let c : Cofan F := Cofan.mk (piFunctor F) ιMap
  have hc : IsColimit c :=
    { desc := fun s ↦
        { app := fun t ↦ ModuleCat.ofHom
            { toFun := fun g ↦ ∑ i : ι, ((s.ι.app ⟨i⟩).app t).hom (g i)
              map_add' := fun g₁ g₂ ↦ by
                simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
              map_smul' := fun r g ↦ by
                simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
          naturality := fun {t₁ t₂} h ↦ ModuleCat.hom_ext <| LinearMap.ext fun g ↦ by
            change ∑ i : ι, ((s.ι.app ⟨i⟩).app t₂).hom (((F i).map h).hom (g i)) =
              (s.pt.map h).hom (∑ i : ι, ((s.ι.app ⟨i⟩).app t₁).hom (g i))
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact ConcreteCategory.congr_hom ((s.ι.app ⟨i⟩).naturality h) (g i) }
      fac := fun s ⟨i⟩ ↦ by
        ext t x
        change ∑ j : ι, ((s.ι.app ⟨j⟩).app t).hom
            (Pi.single (M := fun j ↦ (F j).obj t) i x j) =
          ((s.ι.app ⟨i⟩).app t).hom x
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      uniq := fun s m hm ↦ by
        ext t g
        let g' : ∀ i : ι, (F i).obj t := g
        let fm : (∀ i : ι, (F i).obj t) →ₗ[ℚ] (s.pt.obj t) := (m.app t).hom
        have hg : g' = ∑ i : ι, Pi.single (M := fun j ↦ (F j).obj t) i (g' i) := by
          ext j
          simp [Finset.sum_apply]
        change fm g' = ∑ i : ι, ((s.ι.app ⟨i⟩).app t).hom (g' i)
        conv_lhs => rw [hg]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmi := congrArg (fun η : F i ⟶ s.pt ↦ (η.app t).hom (g' i)) (hm ⟨i⟩)
        exact hmi }
  exact hc.coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor F))

private noncomputable def piFunctorCompEquivIso {ι₁ ι₂ : Type}
    (F : ι₂ → ℝ ⥤ ModuleCat.{0} ℚ) (e : ι₁ ≃ ι₂) :
    piFunctor F ≅ piFunctor (F ∘ e) :=
  NatIso.ofComponents
    (fun t ↦
      let lin : ((piFunctor F).obj t) →ₗ[ℚ] ((piFunctor (F ∘ e)).obj t) :=
        { toFun := fun g i ↦ g (e i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hbij : Function.Bijective lin :=
        (Equiv.piCongrLeft (fun j ↦ (F j).obj t) e).symm.bijective
      (LinearEquiv.ofBijective lin hbij).toModuleIso)
    (fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun _ ↦ rfl)

private noncomputable def piFunctorInterleaving {ι : Type}
    {F G : ι → ℝ ⥤ ModuleCat.{0} ℚ} {δ : ℝ≥0}
    (I : ∀ i : ι, Interleaving (F i) (G i)
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)) :
    Interleaving (piFunctor F) (piFunctor G)
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) where
  φ t := ModuleCat.ofHom
    { toFun := fun g i ↦ ((I i).φ t).hom (g i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  ψ t := ModuleCat.ofHom
    { toFun := fun g i ↦ ((I i).ψ t).hom (g i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  naturality_φ {p q} h := ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun i ↦ by
    change ((I i).φ q).hom (((F i).map (homOfLE h)).hom (g i)) =
      ((G i).map (homOfLE _)).hom (((I i).φ p).hom (g i))
    exact ConcreteCategory.congr_hom ((I i).naturality_φ h) (g i)
  naturality_ψ {p q} h := ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun i ↦ by
    change ((I i).ψ q).hom (((G i).map (homOfLE h)).hom (g i)) =
      ((F i).map (homOfLE _)).hom (((I i).ψ p).hom (g i))
    exact ConcreteCategory.congr_hom ((I i).naturality_ψ h) (g i)
  φ_ψ t := ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun i ↦ by
    change ((I i).ψ (t + (δ : ℝ))).hom (((I i).φ t).hom (g i)) =
      ((F i).map (homOfLE _)).hom (g i)
    exact ConcreteCategory.congr_hom ((I i).φ_ψ t) (g i)
  ψ_φ t := ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun i ↦ by
    change ((I i).φ (t + (δ : ℝ))).hom (((I i).ψ t).hom (g i)) =
      ((G i).map (homOfLE _)).hom (g i)
    exact ConcreteCategory.congr_hom ((I i).ψ_φ t) (g i)

private lemma ennreal_eq_zero_of_forall_pos_nnreal_le {x : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0, 0 < ε → x ≤ (ε : ℝ≥0∞)) : x = 0 := by
  by_contra hne
  have hpos : 0 < x := pos_iff_ne_zero.mpr hne
  obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) < x := by
    cases x with
    | top => exact ⟨1, zero_lt_one, ENNReal.coe_lt_top⟩
    | coe y =>
        have hy : 0 < y := ENNReal.coe_pos.mp hpos
        exact ⟨y / 2, half_pos hy, ENNReal.coe_lt_coe.mpr (half_lt_self hy)⟩
  exact not_lt_of_ge (h r hr_pos) hr_lt

private lemma realInterleavingDist_piFunctor_eq_zero {ι : Type}
    (F G : ι → ℝ ⥤ ModuleCat.{0} ℚ) (h : ∀ i : ι, realInterleavingDist (F i) (G i) = 0) :
    realInterleavingDist (piFunctor F) (piFunctor G) = 0 := by
  refine ennreal_eq_zero_of_forall_pos_nnreal_le fun ε hε ↦ ?_
  have hI : ∀ i : ι, Nonempty (Interleaving (F i) (G i)
      (monotone_shift_nonneg Preorder.monotone_realShiftRay ε)) := fun i ↦ by
    have hlt : interleavingDist Preorder.realShiftRay Preorder.monotone_realShiftRay
        (F i) (G i) < (ε : ℝ≥0∞) := by
      rw [← realInterleavingDist_def, h i]
      exact ENNReal.coe_pos.mpr hε
    exact nonempty_interleaving_of_interleavingDist_lt hlt
  rw [realInterleavingDist_def]
  exact interleavingDist_le_of_interleaving (piFunctorInterleaving fun i ↦ Classical.choice (hI i))

private def negDistSublevelHomeo {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ((TauCeti.sublevelFunctor (fun x : ↥A ↦ -dist v x.1)).obj t) ≃ₜ
      ↥(negDistSublevelSet A v t) where
  toFun x := ⟨x.1.1, mem_negDistSublevelSet_iff.mpr ⟨x.1.2, x.2⟩⟩
  invFun y := ⟨⟨y.1, (mem_negDistSublevelSet_iff.mp y.2).1⟩, (mem_negDistSublevelSet_iff.mp y.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

private noncomputable def dualReducedH0Functor {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    ℝ ⥤ ModuleCat.{0} ℚ where
  obj t := ModuleCat.of ℚ
    (Module.Dual ℚ ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj
      (TopCat.of ↥(negDistSublevelSet A v t)ᶜ)))
  map {s t} h := ModuleCat.ofHom
    (Module.Dual.transpose
      (((TauCeti.reducedSingularHomologyFunctor ratMod 0).map
        (TopCat.ofHom (ContinuousMap.inclusion
          (Set.compl_subset_compl.mpr (negDistSublevelSet_mono A v h.le))))).hom))
  map_id t := ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ LinearMap.ext fun u ↦ by
    have hid : TopCat.ofHom (ContinuousMap.inclusion
        (Set.compl_subset_compl.mpr (negDistSublevelSet_mono A v (le_refl t)))) = 𝟙 _ := rfl
    change φ (((TauCeti.reducedSingularHomologyFunctor ratMod 0).map _).hom u) = φ u
    rw [hid, CategoryTheory.Functor.map_id]; rfl
  map_comp {r s t} f g := ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ LinearMap.ext fun u ↦ by
    have hcomp :
        TopCat.ofHom (ContinuousMap.inclusion
            (Set.compl_subset_compl.mpr (negDistSublevelSet_mono A v g.le))) ≫
          TopCat.ofHom (ContinuousMap.inclusion
            (Set.compl_subset_compl.mpr (negDistSublevelSet_mono A v f.le))) =
          TopCat.ofHom (ContinuousMap.inclusion
            (Set.compl_subset_compl.mpr (negDistSublevelSet_mono A v (f ≫ g).le))) := rfl
    change φ (((TauCeti.reducedSingularHomologyFunctor ratMod 0).map _).hom u) =
      φ (((TauCeti.reducedSingularHomologyFunctor ratMod 0).map _).hom
        (((TauCeti.reducedSingularHomologyFunctor ratMod 0).map _).hom u))
    rw [← hcomp, CategoryTheory.Functor.map_comp]; rfl

private noncomputable def negDistSublevelToDualIso {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) :
    negDistSublevelHomology ℚ A v (n - 1) ≅ dualReducedH0Functor A v :=
  NatIso.ofComponents
    (fun t ↦
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).mapIso
        (TopCat.isoOfHomeo (negDistSublevelHomeo A v t)) ≪≫
      semialgebraicAlexanderDualityIso hn (isCompact_negDistSublevelSet hcomp v t)
        (isSemialgebraic_negDistSublevelSet hsa v t))
    (fun {s t} h ↦ by
      have htop :
          (TauCeti.sublevelPair (fun x : ↥A ↦ -dist v x.1) (leOfHom h)).map ≫
              (TopCat.isoOfHomeo (negDistSublevelHomeo A v t)).hom =
            (TopCat.isoOfHomeo (negDistSublevelHomeo A v s)).hom ≫
              TopCat.ofHom (ContinuousMap.inclusion (negDistSublevelSet_mono A v h.le)) := by
        apply TopCat.ext; intro x; rfl
      have hhom :
          ((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).map
              (TauCeti.sublevelPair (fun x : ↥A ↦ -dist v x.1) (leOfHom h)).map ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).map
              (TopCat.isoOfHomeo (negDistSublevelHomeo A v t)).hom =
          ((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).map
              (TopCat.isoOfHomeo (negDistSublevelHomeo A v s)).hom ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).map
              (TopCat.ofHom (ContinuousMap.inclusion (negDistSublevelSet_mono A v h.le))) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, htop]
        rfl
      change ((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).map
              (TauCeti.sublevelPair (fun x : ↥A ↦ -dist v x.1) (leOfHom h)).map ≫
          ((((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).mapIso
            (TopCat.isoOfHomeo (negDistSublevelHomeo A v t))).hom ≫
            (semialgebraicAlexanderDualityIso hn _ _).hom) =
        ((((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).mapIso
            (TopCat.isoOfHomeo (negDistSublevelHomeo A v s))).hom ≫
            (semialgebraicAlexanderDualityIso hn _ _).hom) ≫
          (dualReducedH0Functor A v).map h
      have hnat := semialgebraicAlexanderDualityIso_naturality hn
        (isCompact_negDistSublevelSet hcomp v s) (isSemialgebraic_negDistSublevelSet hsa v s)
        (isCompact_negDistSublevelSet hcomp v t) (isSemialgebraic_negDistSublevelSet hsa v t)
        (negDistSublevelSet_mono A v h.le)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hhom).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hnat).trans (Category.assoc _ _ _).symm))))

private noncomputable def dualToIntervalAt {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (dualReducedH0Functor A v).obj t ⟶
      (piFunctor fun k : BarIdx hn hcomp hsa v ↦
        @intervalModule ℝ _ ℚ _ (barSet hn hcomp hsa v k)
          (barSet_ordConnected hn hcomp hsa v k)).obj t :=
  ModuleCat.ofHom
    { toFun := fun φ k ⟨ht⟩ ↦
        (φ : Module.Dual ℚ _) (reducedZeroGen
          (X := TopCat.of ↥(negDistSublevelSet A v t)ᶜ)
          ⟨basePt hn hcomp hsa v, basePt_mem_compl_sublevel hn hcomp hsa v t⟩
          ⟨barRep hn hcomp hsa v k, barRep_mem_compl_sublevel hn hcomp hsa v ht⟩)
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun ⟨_⟩ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun ⟨_⟩ ↦ rfl }

private lemma dualToIntervalAt_bijective {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Function.Bijective (dualToIntervalAt hn hcomp hsa v t).hom := by
  let X : TopCat.{0} := TopCat.of ↥(negDistSublevelSet A v t)ᶜ
  let x₀ : X := ⟨basePt hn hcomp hsa v, basePt_mem_compl_sublevel hn hcomp hsa v t⟩
  let e := activeBarEquivZeroth hn hcomp hsa v t
  let iso : (TauCeti.reducedSingularHomologyFunctor ratMod 0).obj X ≅
      ∐ fun _ : {q : ZerothHomotopy X // q ≠ ZerothHomotopy.mk x₀} ↦ ratMod :=
    TauCeti.reducedSingularHomology₀Iso ratMod x₀
  constructor
  · intro φ₁ φ₂ hEq
    let ψ₁ : Module.Dual ℚ ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj X) := φ₁
    let ψ₂ : Module.Dual ℚ ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj X) := φ₂
    change ψ₁ = ψ₂
    apply LinearMap.ext
    intro u
    have hφ : (ModuleCat.ofHom ψ₁ :
          (TauCeti.reducedSingularHomologyFunctor ratMod 0).obj X ⟶ ratMod) =
        ModuleCat.ofHom ψ₂ := by
      rw [← cancel_epi iso.inv]
      apply Sigma.hom_ext
      intro q
      obtain ⟨⟨k, ht⟩, hk⟩ := e.surjective q
      have hqk : q = ⟨ZerothHomotopy.mk
          ⟨barRep hn hcomp hsa v k, barRep_mem_compl_sublevel hn hcomp hsa v ht⟩,
          fun h ↦ barRep_not_joined_basePt hn hcomp hsa v ht
            (zerothHomotopy_mk_eq_iff_joinedIn.mp h)⟩ := by
        rw [← hk]; rfl
      rw [hqk]
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      have hgen := reducedZeroGen_eq_iso_inv x₀
        ⟨barRep hn hcomp hsa v k, barRep_mem_compl_sublevel hn hcomp hsa v ht⟩
        (fun h ↦ barRep_not_joined_basePt hn hcomp hsa v ht
          (zerothHomotopy_mk_eq_iff_joinedIn.mp h))
      have hkEq := congrFun (congrFun hEq k) ⟨ht⟩
      change ψ₁ (reducedZeroGen x₀ _) = ψ₂ (reducedZeroGen x₀ _) at hkEq
      rw [hgen] at hkEq
      simpa [iso, ModuleCat.hom_comp, LinearMap.comp_apply] using hkEq
    exact ConcreteCategory.congr_hom hφ u
  · intro g
    let mulHom : ℚ → (ratMod ⟶ ratMod) := fun a ↦
      ModuleCat.ofHom
        { toFun := fun r : ℚ ↦ r * a
          map_add' := fun r₁ r₂ ↦ add_mul r₁ r₂ a
          map_smul' := fun r₁ r₂ ↦ mul_assoc r₁ r₂ a }
    let descHom : (∐ fun _ : {q : ZerothHomotopy X // q ≠ ZerothHomotopy.mk x₀} ↦ ratMod) ⟶
        ratMod :=
      Sigma.desc fun q ↦
        let p := e.symm q
        mulHom (g p.1 ⟨p.2⟩)
    refine ⟨(iso.hom ≫ descHom).hom, ?_⟩
    funext k ⟨ht⟩
    change (iso.hom ≫ descHom).hom
      (reducedZeroGen x₀ ⟨barRep hn hcomp hsa v k, barRep_mem_compl_sublevel hn hcomp hsa v ht⟩) =
      g k ⟨ht⟩
    have hne : ZerothHomotopy.mk
        (⟨barRep hn hcomp hsa v k, barRep_mem_compl_sublevel hn hcomp hsa v ht⟩ : X) ≠
        ZerothHomotopy.mk x₀ :=
      fun h ↦ barRep_not_joined_basePt hn hcomp hsa v ht (zerothHomotopy_mk_eq_iff_joinedIn.mp h)
    rw [reducedZeroGen_eq_iso_inv x₀ _ hne]
    have hcomp :
        (Sigma.ι (fun _ : {q : ZerothHomotopy X // q ≠ ZerothHomotopy.mk x₀} ↦ ratMod)
            ⟨ZerothHomotopy.mk
              ⟨barRep hn hcomp hsa v k, barRep_mem_compl_sublevel hn hcomp hsa v ht⟩, hne⟩ ≫
            iso.inv) ≫ (iso.hom ≫ descHom) =
          mulHom (g k ⟨ht⟩) := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]
      have hsymm : e.symm ⟨ZerothHomotopy.mk
          ⟨barRep hn hcomp hsa v k, barRep_mem_compl_sublevel hn hcomp hsa v ht⟩, hne⟩ =
          ⟨k, ht⟩ := e.symm_apply_apply ⟨k, ht⟩
      rw [hsymm]
    have h1 := congrArg (fun f : ratMod ⟶ ratMod ↦ f.hom (1 : ℚ)) hcomp
    simpa [iso, mulHom, ModuleCat.hom_comp, LinearMap.comp_apply] using h1

private noncomputable def dualReducedH0ToPiIntervalIso {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) :
    dualReducedH0Functor A v ≅
      piFunctor fun k : BarIdx hn hcomp hsa v ↦
        @intervalModule ℝ _ ℚ _ (barSet hn hcomp hsa v k)
          (barSet_ordConnected hn hcomp hsa v k) :=
  NatIso.ofComponents
    (fun t ↦ (LinearEquiv.ofBijective (dualToIntervalAt hn hcomp hsa v t).hom
      (dualToIntervalAt_bijective hn hcomp hsa v t)).toModuleIso)
    (fun {s t} h ↦ by
      classical
      refine ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ funext fun k ↦ funext fun ⟨ht⟩ ↦ ?_
      let ψ : Module.Dual ℚ ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj
          (TopCat.of ↥(negDistSublevelSet A v s)ᶜ)) := φ
      let incl : TopCat.of ↥(negDistSublevelSet A v t)ᶜ ⟶
          TopCat.of ↥(negDistSublevelSet A v s)ᶜ :=
        TopCat.ofHom (ContinuousMap.inclusion
          (Set.compl_subset_compl.mpr (negDistSublevelSet_mono A v h.le)))
      have hlhs :
          ((dualReducedH0Functor A v).map h ≫
            (LinearEquiv.ofBijective (dualToIntervalAt hn hcomp hsa v t).hom
              (dualToIntervalAt_bijective hn hcomp hsa v t)).toModuleIso.hom).hom φ k ⟨ht⟩ =
            ψ (reducedZeroGen
              (X := TopCat.of ↥(negDistSublevelSet A v s)ᶜ)
              ⟨basePt hn hcomp hsa v, basePt_mem_compl_sublevel hn hcomp hsa v s⟩
              ⟨barRep hn hcomp hsa v k,
                Set.compl_subset_compl.mpr (negDistSublevelSet_mono A v h.le)
                  (barRep_mem_compl_sublevel hn hcomp hsa v ht)⟩) := by
        change ψ (((TauCeti.reducedSingularHomologyFunctor ratMod 0).map incl).hom
          (reducedZeroGen
            (X := TopCat.of ↥(negDistSublevelSet A v t)ᶜ)
            ⟨basePt hn hcomp hsa v, basePt_mem_compl_sublevel hn hcomp hsa v t⟩
            ⟨barRep hn hcomp hsa v k, barRep_mem_compl_sublevel hn hcomp hsa v ht⟩)) = _
        rw [reducedZeroGen_naturality incl]
        rfl
      have hrhs :
          ((LinearEquiv.ofBijective (dualToIntervalAt hn hcomp hsa v s).hom
              (dualToIntervalAt_bijective hn hcomp hsa v s)).toModuleIso.hom ≫
            (piFunctor fun k : BarIdx hn hcomp hsa v ↦
              @intervalModule ℝ _ ℚ _ (barSet hn hcomp hsa v k)
                (barSet_ordConnected hn hcomp hsa v k)).map h).hom φ k ⟨ht⟩ =
            if hs : s ∈ barSet hn hcomp hsa v k then
              ψ (reducedZeroGen
                (X := TopCat.of ↥(negDistSublevelSet A v s)ᶜ)
                ⟨basePt hn hcomp hsa v, basePt_mem_compl_sublevel hn hcomp hsa v s⟩
                ⟨barRep hn hcomp hsa v k, barRep_mem_compl_sublevel hn hcomp hsa v hs⟩)
            else 0 := rfl
      rw [hlhs, hrhs]
      split_ifs with hs
      · rfl
      · suffices hj : Joined
            (⟨barRep hn hcomp hsa v k,
              Set.compl_subset_compl.mpr (negDistSublevelSet_mono A v h.le)
                (barRep_mem_compl_sublevel hn hcomp hsa v ht)⟩ :
              TopCat.of ↥(negDistSublevelSet A v s)ᶜ)
            ⟨basePt hn hcomp hsa v, basePt_mem_compl_sublevel hn hcomp hsa v s⟩ by
          rw [reducedZeroGen_eq_zero_of_joined hj, map_zero]
        rw [joined_subtype_iff_joinedIn]
        cases k with
        | inl _ =>
            rw [barSet, Set.mem_Ico] at ht hs
            have hslt : s < -Metric.infDist v Aᶜ := by
              by_contra hge
              push Not at hge
              exact hs ⟨hge, lt_of_le_of_lt h.le ht.2⟩
            exact joinedIn_compl_sublevel_v_basePt hn hcomp hsa v hslt
        | inr c =>
            rw [barSet, Set.mem_Ici] at hs
            push Not at hs
            exact joinedIn_compl_sublevel_basePt_of_lt hn hcomp hsa v hs
              c.1.carrierIn_nonempty.some_mem)

private lemma exists_equiv_of_multiset_map_eq {α β γ : Type} [Fintype α] [Fintype β]
    {f : α → γ} {g : β → γ}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ e : α ≃ β, ∀ a : α, g (e a) = f a := by
  classical
  have hcard : ∀ y : γ, Fintype.card {a : α // f a = y} = Fintype.card {b : β // g b = y} := by
    intro y
    have h1 : Fintype.card {a : α // f a = y} = Multiset.count y (Finset.univ.val.map f) := by
      rw [Fintype.card_subtype, Multiset.count_map]
      simp only [Finset.card_def, Finset.filter_val, eq_comm]
    have h2 : Fintype.card {b : β // g b = y} = Multiset.count y (Finset.univ.val.map g) := by
      rw [Fintype.card_subtype, Multiset.count_map]
      simp only [Finset.card_def, Finset.filter_val, eq_comm]
    rw [h1, h2, h]
  let efib : ∀ y : γ, {a : α // f a = y} ≃ {b : β // g b = y} :=
    fun y ↦ Classical.choice (Fintype.card_eq.mp (hcard y))
  let e : α ≃ β :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight efib).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun a ↦ (efib (f a) ⟨a, rfl⟩).2⟩

end PersistenceModuleIso

/-! ### 4. Canonical Extended Persistence Diagram and Main Theorems -/

section MainAPI

private noncomputable def negDistSublevelFiniteDiagram {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    ExtendedPersistenceDiagram :=
  if h : 0 < Metric.infDist v Aᶜ then
    ExtendedPersistenceDiagram.singleton (-Metric.infDist v Aᶜ, (0 : WithTop ℝ))
      (WithTop.coe_lt_coe.mpr (by linarith))
  else ∅

private noncomputable def negDistSublevelEssentialDiagram {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) : ExtendedPersistenceDiagram :=
  have _ : Finite (ConnectedComponents ↥Aᶜ) :=
    finite_connectedComponents_compl_of_isSemialgebraic hsa
  let _ : Fintype (ConnectedComponents ↥Aᶜ) := Fintype.ofFinite _
  ExtendedPersistenceDiagram.ofMultiset
    ((((Finset.univ : Finset (ConnectedComponents ↥Aᶜ)).val.map
        fun c : ConnectedComponents ↥Aᶜ ↦ -Metric.infDist v c.carrierIn).erase
        (-Metric.infDist v Aᶜ)).map
      fun b ↦ (b, (⊤ : WithTop ℝ)))
    (fun p hp ↦ by
      rcases Multiset.mem_map.mp hp with ⟨_, _, rfl⟩
      exact WithTop.coe_lt_top _)

/-- The canonical extended persistence diagram of the degree-`(n - 1)` negative-distance sublevel
persistent singular homology module `negDistSublevelHomology ℚ A v (n - 1)` for a compact
semialgebraic subset `A ⊆ EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). It consists of the single finite
bar `(-Metric.infDist v Aᶜ, 0)` whenever `0 < Metric.infDist v Aᶜ` together with one essential ray
`(-Metric.infDist v C, ⊤)` for every connected component `C` of `Aᶜ` other than a component
attaining `Metric.infDist v Aᶜ`. -/
noncomputable def negDistSublevelDiagram {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) : ExtendedPersistenceDiagram :=
  have _ := compl_nonempty_of_isCompact hn hcomp
  negDistSublevelFiniteDiagram A v + negDistSublevelEssentialDiagram hsa v

/-- Definitional unfolding of `AlgebraicTopology.negDistSublevelDiagram`. -/
lemma negDistSublevelDiagram_def {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) :
    negDistSublevelDiagram hn hcomp hsa v =
      (if h : 0 < Metric.infDist v Aᶜ then
        ExtendedPersistenceDiagram.singleton (-Metric.infDist v Aᶜ, (0 : WithTop ℝ))
          (WithTop.coe_lt_coe.mpr (by linarith))
      else ∅) +
      (have _ : Finite (ConnectedComponents ↥Aᶜ) :=
          finite_connectedComponents_compl_of_isSemialgebraic hsa
        let _ : Fintype (ConnectedComponents ↥Aᶜ) := Fintype.ofFinite _
        ExtendedPersistenceDiagram.ofMultiset
          ((((Finset.univ : Finset (ConnectedComponents ↥Aᶜ)).val.map
              fun c : ConnectedComponents ↥Aᶜ ↦ -Metric.infDist v c.carrierIn).erase
              (-Metric.infDist v Aᶜ)).map
            fun b ↦ (b, (⊤ : WithTop ℝ)))
          (fun p hp ↦ by
            rcases Multiset.mem_map.mp hp with ⟨_, _, rfl⟩
            exact WithTop.coe_lt_top _)) := by
  rfl

private lemma multiset_map_barPair_eq_points {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n))
    [Fintype (BarIdx hn hcomp hsa v)] :
    (Finset.univ : Finset (BarIdx hn hcomp hsa v)).val.map (barPair hn hcomp hsa v) =
      (negDistSublevelDiagram hn hcomp hsa v).points := by
  classical
  have _ : Finite (ConnectedComponents ↥Aᶜ) :=
    finite_connectedComponents_compl_of_isSemialgebraic hsa
  let _ : Fintype (ConnectedComponents ↥Aᶜ) := Fintype.ofFinite _
  let _ : Fintype { _u : Unit // 0 < Metric.infDist v Aᶜ } := Fintype.ofFinite _
  let _ : Fintype { c : ConnectedComponents ↥Aᶜ // c ≠ minComplComponent hn hcomp hsa v } :=
    Fintype.ofFinite _
  have hsum :
      (Finset.univ : Finset (BarIdx hn hcomp hsa v)).val.map (barPair hn hcomp hsa v) =
        (Finset.univ : Finset { _u : Unit // 0 < Metric.infDist v Aᶜ }).val.map
            (fun _ ↦ (-Metric.infDist v Aᶜ, (0 : WithTop ℝ))) +
        (Finset.univ : Finset { c : ConnectedComponents ↥Aᶜ //
            c ≠ minComplComponent hn hcomp hsa v }).val.map
            (fun c ↦ (-Metric.infDist v c.1.carrierIn, (⊤ : WithTop ℝ))) := by
    have hdisj : Disjoint
        ((Finset.univ : Finset { _u : Unit // 0 < Metric.infDist v Aᶜ }).map
          ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ : Finset { c : ConnectedComponents ↥Aᶜ //
          c ≠ minComplComponent hn hcomp hsa v }).map
          ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx hy
      rcases hx with ⟨_, rfl⟩
      rcases hy with ⟨_, h⟩
      exact Sum.inl_ne_inr h.symm
    have huniv : (Finset.univ : Finset (BarIdx hn hcomp hsa v)) =
        ((Finset.univ : Finset { _u : Unit // 0 < Metric.infDist v Aᶜ }).map
          ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        ((Finset.univ : Finset { c : ConnectedComponents ↥Aᶜ //
          c ≠ minComplComponent hn hcomp hsa v }).map
          ⟨Sum.inr, Sum.inr_injective⟩) hdisj := by
      ext x
      cases x <;> simp
    rw [huniv, Finset.disjUnion_val, Multiset.map_add, Finset.map_val, Finset.map_val,
      Multiset.map_map, Multiset.map_map]
    rfl
  rw [hsum, negDistSublevelDiagram, ExtendedPersistenceDiagram.add_points]
  congr 1
  · unfold negDistSublevelFiniteDiagram
    split_ifs with h
    · have huniv1 : (Finset.univ : Finset { _u : Unit // 0 < Metric.infDist v Aᶜ }) =
          {⟨(), h⟩} := by
        ext ⟨⟨⟩, _⟩; simp
      rw [huniv1, Finset.singleton_val, Multiset.map_singleton,
        ExtendedPersistenceDiagram.singleton_points]
    · have huniv0 : (Finset.univ : Finset { _u : Unit // 0 < Metric.infDist v Aᶜ }) = ∅ := by
        ext ⟨_, h'⟩; exact absurd h' h
      rw [huniv0, Finset.empty_val, Multiset.map_zero, ExtendedPersistenceDiagram.empty_points]
  · simp only [negDistSublevelEssentialDiagram, ExtendedPersistenceDiagram.ofMultiset_points]
    let c₀ := minComplComponent hn hcomp hsa v
    let f : ConnectedComponents ↥Aᶜ → ℝ := fun c ↦ -Metric.infDist v c.carrierIn
    have hval :
        (Finset.univ : Finset (ConnectedComponents ↥Aᶜ)).val =
          c₀ ::ₘ (Finset.univ.erase c₀).val := by
      have hins : insert c₀ (Finset.univ.erase c₀) = Finset.univ :=
        Finset.insert_erase (Finset.mem_univ c₀)
      conv_lhs => rw [← hins]
      rw [Finset.insert_val_of_notMem (Finset.notMem_erase c₀ Finset.univ)]
    have herase :
        ((Finset.univ : Finset (ConnectedComponents ↥Aᶜ)).val.map f).erase (-Metric.infDist v Aᶜ) =
          (Finset.univ.erase c₀).val.map f := by
      have hfc0 : f c₀ = -Metric.infDist v Aᶜ :=
        congrArg Neg.neg (infDist_minComplComponent hn hcomp hsa v)
      rw [hval, Multiset.map_cons, ← hfc0, Multiset.erase_cons_head]
    have hsub :
        (Finset.univ : Finset { c : ConnectedComponents ↥Aᶜ // c ≠ c₀ }).val.map
            (fun c ↦ f c.1) =
          (Finset.univ.erase c₀).val.map f := by
      have hfin : (Finset.univ : Finset { c : ConnectedComponents ↥Aᶜ // c ≠ c₀ }).map
          ⟨Subtype.val, Subtype.val_injective⟩ = Finset.univ.erase c₀ := by
        ext c
        simp [Finset.mem_erase]
      rw [← hfin, Finset.map_val, Multiset.map_map]
      rfl
    have hcast :
        (((Finset.univ : Finset (ConnectedComponents ↥Aᶜ)).val.map f).erase
            (-Metric.infDist v Aᶜ)) =
          (Finset.univ : Finset { c : ConnectedComponents ↥Aᶜ // c ≠ c₀ }).val.map
            (fun c ↦ f c.1) := by
      rw [herase, hsub]
    have hmap :
        (Finset.univ : Finset { c : ConnectedComponents ↥Aᶜ // c ≠ c₀ }).val.map
            (fun c ↦ (f c.1, (⊤ : WithTop ℝ))) =
          ((Finset.univ : Finset { c : ConnectedComponents ↥Aᶜ // c ≠ c₀ }).val.map
            (fun c ↦ f c.1)).map (fun b ↦ (b, (⊤ : WithTop ℝ))) := by
      rw [Multiset.map_map]
      rfl
    rw [hmap, ← hcast]

/-- **Exact extended barcode of negative-distance sublevel persistent homology**:
for `1 ≤ n`, any compact semialgebraic subset `A ⊆ EuclideanSpace ℝ (Fin n)`, and any basepoint
`v`, the degree-`(n - 1)` negative-distance sublevel persistent singular homology module
`negDistSublevelHomology ℚ A v (n - 1)` has extended barcode
`negDistSublevelDiagram hn hcomp hsa v`. -/
theorem hasExtendedBarcode_negDistSublevelDiagram {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) :
    HasExtendedBarcode (negDistSublevelHomology ℚ A v (n - 1))
      (negDistSublevelDiagram hn hcomp hsa v) := by
  have _ : Finite (ConnectedComponents ↥Aᶜ) :=
    finite_connectedComponents_compl_of_isSemialgebraic hsa
  let _ : Fintype (ConnectedComponents ↥Aᶜ) := Fintype.ofFinite _
  let _ : Fintype (BarIdx hn hcomp hsa v) := Fintype.ofFinite _
  let D := negDistSublevelDiagram hn hcomp hsa v
  let F_bar : BarIdx hn hcomp hsa v → ℝ ⥤ ModuleCat.{0} ℚ := fun k ↦
    @intervalModule ℝ _ ℚ _ (barSet hn hcomp hsa v k)
      (barSet_ordConnected hn hcomp hsa v k)
  let F_ioc : BarIdx hn hcomp hsa v → ℝ ⥤ ModuleCat.{0} ℚ := fun k ↦
    intervalModule ℚ (Set.IocTop (barPair hn hcomp hsa v k).1 (barPair hn hcomp hsa v k).2)
  let F_fam : Fin D.card → ℝ ⥤ ModuleCat.{0} ℚ := fun j ↦
    intervalModule ℚ (Set.IocTop (D.toFamily j).1 (D.toFamily j).2)
  have h1 : realInterleavingDist (negDistSublevelHomology ℚ A v (n - 1)) (piFunctor F_bar) = 0 :=
    realInterleavingDist_eq_zero_of_iso
      ((negDistSublevelToDualIso hn hcomp hsa v).trans
        (dualReducedH0ToPiIntervalIso hn hcomp hsa v))
  have h2 : realInterleavingDist (piFunctor F_bar) (piFunctor F_ioc) = 0 := by
    refine realInterleavingDist_piFunctor_eq_zero F_bar F_ioc fun k ↦ ?_
    cases k with
    | inl _ => exact realInterleavingDist_intervalModule_Ico_IocTop_eq_zero ℚ _ _
    | inr c => exact realInterleavingDist_intervalModule_Ici_IocTop_eq_zero ℚ _
  have hmult : (Finset.univ : Finset (BarIdx hn hcomp hsa v)).val.map
      (barPair hn hcomp hsa v) =
      (Finset.univ : Finset (Fin D.card)).val.map D.toFamily := by
    rw [multiset_map_barPair_eq_points hn hcomp hsa v, D.multiset_map_toFamily]
  obtain ⟨e, he⟩ := exists_equiv_of_multiset_map_eq hmult
  have hFeq : F_ioc = F_fam ∘ e := by
    funext k
    dsimp only [F_ioc, F_fam, Function.comp_apply]
    rw [he k]
  have h3 : realInterleavingDist (piFunctor F_ioc) (∐ F_fam) = 0 := by
    rw [hFeq]
    exact realInterleavingDist_eq_zero_of_iso
      ((piFunctorCompEquivIso F_fam e).symm.trans (piFunctorIsoCoproduct F_fam))
  rw [hasExtendedBarcode_iff]
  apply le_antisymm _ bot_le
  calc
    realInterleavingDist (negDistSublevelHomology ℚ A v (n - 1)) (∐ F_fam)
        ≤ realInterleavingDist (negDistSublevelHomology ℚ A v (n - 1)) (piFunctor F_bar) +
          realInterleavingDist (piFunctor F_bar) (∐ F_fam) :=
          realInterleavingDist_triangle _ _ _
    _ = realInterleavingDist (piFunctor F_bar) (∐ F_fam) := by rw [h1, zero_add]
    _ ≤ realInterleavingDist (piFunctor F_bar) (piFunctor F_ioc) +
          realInterleavingDist (piFunctor F_ioc) (∐ F_fam) :=
          realInterleavingDist_triangle _ _ _
    _ = 0 := by rw [h2, h3, add_zero]

/-- The finite persistence diagram extracted from `negDistSublevelDiagram hn hcomp hsa v` is the
singleton `{(-Metric.infDist v Aᶜ, 0)}` when `0 < Metric.infDist v Aᶜ`, and empty otherwise. -/
theorem toPersistenceDiagram_negDistSublevelDiagram {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) :
    (negDistSublevelDiagram hn hcomp hsa v).toPersistenceDiagram =
      if h : 0 < Metric.infDist v Aᶜ then
        PersistenceDiagram.singleton (-Metric.infDist v Aᶜ, 0) (by linarith)
      else ∅ := by
  have hess0 : (negDistSublevelEssentialDiagram hsa v).finitePoints = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [ExtendedPersistenceDiagram.mem_finitePoints] at hq
    simp only [negDistSublevelEssentialDiagram, ExtendedPersistenceDiagram.ofMultiset_points,
      Multiset.mem_map] at hq
    rcases hq with ⟨_, _, hp⟩
    exact WithTop.coe_ne_top (Prod.mk.inj hp).2.symm
  apply PersistenceDiagram.ext
  rw [ExtendedPersistenceDiagram.toPersistenceDiagram_points, negDistSublevelDiagram,
    ExtendedPersistenceDiagram.finitePoints_add, hess0, add_zero]
  unfold negDistSublevelFiniteDiagram
  split_ifs with h
  · rw [ExtendedPersistenceDiagram.finitePoints_def, ExtendedPersistenceDiagram.singleton_points,
      PersistenceDiagram.singleton_points]
    rfl
  · rw [ExtendedPersistenceDiagram.finitePoints_empty, PersistenceDiagram.empty_points]

/-- Twice the supremum norm of the persistence landscape of `negDistSublevelDiagram` equals
`Metric.infDist v Aᶜ`. -/
theorem two_mul_supNorm_landscape_negDistSublevelDiagram {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v : EuclideanSpace ℝ (Fin n)) :
    2 * (negDistSublevelDiagram hn hcomp hsa v).toPersistenceDiagram.landscape.supNorm =
      Metric.infDist v Aᶜ := by
  rw [toPersistenceDiagram_negDistSublevelDiagram hn hcomp hsa v]
  split_ifs with h
  · rw [two_mul_supNorm_landscape_singleton]
    ring
  · rw [two_mul_supNorm_landscape_empty]
    linarith [Metric.infDist_nonneg (x := v) (s := Aᶜ)]

/-- **Extended bottleneck stability** of `negDistSublevelDiagram` with respect to the basepoint. -/
theorem extendedDiagramBottleneckDist_negDistSublevelDiagram_le {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    extendedDiagramBottleneckDist
        (negDistSublevelDiagram hn hcomp hsa v₁)
        (negDistSublevelDiagram hn hcomp hsa v₂) ≤
      ENNReal.ofReal (dist v₁ v₂) :=
  extendedDiagramBottleneckDist_le_of_hasExtendedBarcode_negDistSublevel ℚ A v₁ v₂ (n - 1)
    (hasExtendedBarcode_negDistSublevelDiagram hn hcomp hsa v₁)
    (hasExtendedBarcode_negDistSublevelDiagram hn hcomp hsa v₂)

/-- **Finite bottleneck stability** of the finite diagram of `negDistSublevelDiagram` with respect
to the basepoint. -/
theorem bottleneckDist_toPersistenceDiagram_negDistSublevelDiagram_le {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    bottleneckDist
        (negDistSublevelDiagram hn hcomp hsa v₁).toPersistenceDiagram
        (negDistSublevelDiagram hn hcomp hsa v₂).toPersistenceDiagram ≤
      dist v₁ v₂ :=
  bottleneckDist_toPersistenceDiagram_le_of_hasExtendedBarcode_negDistSublevel ℚ A v₁ v₂ (n - 1)
    (hasExtendedBarcode_negDistSublevelDiagram hn hcomp hsa v₁)
    (hasExtendedBarcode_negDistSublevelDiagram hn hcomp hsa v₂)

/-- **Persistence landscape supremum-norm stability** of `negDistSublevelDiagram` with respect to
the basepoint. -/
theorem abs_two_mul_supNorm_landscape_negDistSublevelDiagram_sub_le {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    |2 * (negDistSublevelDiagram hn hcomp hsa v₁).toPersistenceDiagram.landscape.supNorm -
      2 * (negDistSublevelDiagram hn hcomp hsa v₂).toPersistenceDiagram.landscape.supNorm| ≤
      2 * dist v₁ v₂ :=
  abs_two_mul_supNorm_landscape_sub_le_of_hasExtendedBarcode_negDistSublevel ℚ A v₁ v₂ (n - 1)
    (hasExtendedBarcode_negDistSublevelDiagram hn hcomp hsa v₁)
    (hasExtendedBarcode_negDistSublevelDiagram hn hcomp hsa v₂)

end MainAPI

/-! ### 5. Concrete Non-Degenerate Witnesses -/

section Witnesses

private lemma isSemialgebraic_preimage_closedBall_zero_finTwo :
    TauCeti.IsSemialgebraic
      (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hEq : (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      {x : Fin 2 → ℝ | 0 ≤ MvPolynomial.eval x
        (1 - ∑ i : Fin 2, MvPolynomial.X i ^ 2)} := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred,
      map_sub, map_one, map_sum, map_pow, MvPolynomial.eval_X, sub_nonneg]
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hEq]
  exact TauCeti.isSemialgebraic_eval_nonneg _

private lemma infDist_zero_closedBall_compl_finTwo :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 1 := by
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ.Nonempty :=
    compl_nonempty_of_isCompact (by omega) (isCompact_closedBall _ _)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 + ε) : Fin 2 → ℝ)
    have hnorm : ‖y‖ = 1 + ε := norm_toLp_piSingle_of_nonneg 0 (by linarith)
    have hy : y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, hnorm]
      linarith
    calc
      Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) _
          ≤ dist 0 y := Metric.infDist_le_dist_of_mem hy
      _ = 1 + ε := by rw [dist_zero_left, hnorm]
  · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [dist_zero_left]
    exact hy.le

/-- Concrete non-degenerate witness on the closed unit disk in `ℝ²` centered at `0`: the finite
persistence diagram is the singleton `{(-1, 0)}`, twice the persistence landscape supremum norm
equals `1`, and `HasExtendedBarcode` holds for degree-1 negative-distance sublevel homology. -/
theorem negDistSublevelDiagram_closedBall_zero_finTwo_witness :
    ∃ (hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (hsa : TauCeti.IsSemialgebraic
        (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)),
      let D := negDistSublevelDiagram (n := 2) (by omega) hcomp hsa 0
      HasExtendedBarcode
          (negDistSublevelHomology ℚ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 1) D ∧
        D.toPersistenceDiagram = PersistenceDiagram.singleton ((-1 : ℝ), (0 : ℝ)) (by norm_num) ∧
        2 * D.toPersistenceDiagram.landscape.supNorm = 1 := by
  refine ⟨isCompact_closedBall _ _, isSemialgebraic_preimage_closedBall_zero_finTwo,
    hasExtendedBarcode_negDistSublevelDiagram (n := 2) (by omega) _ _ 0, ?_, ?_⟩
  · rw [toPersistenceDiagram_negDistSublevelDiagram]
    simp [infDist_zero_closedBall_compl_finTwo]
  · rw [two_mul_supNorm_landscape_negDistSublevelDiagram, infDist_zero_closedBall_compl_finTwo]

/-- Concrete witness on the empty set in `ℝ²` at `0`: the finite persistence diagram is empty,
twice the persistence landscape supremum norm equals `0`, and `HasExtendedBarcode` holds. -/
theorem negDistSublevelDiagram_empty_finTwo_witness :
    ∃ (hcomp : IsCompact (∅ : Set (EuclideanSpace ℝ (Fin 2))))
      (hsa : TauCeti.IsSemialgebraic
        (WithLp.toLp 2 ⁻¹' (∅ : Set (EuclideanSpace ℝ (Fin 2))))),
      let D := negDistSublevelDiagram (n := 2) (by omega) hcomp hsa 0
      HasExtendedBarcode (negDistSublevelHomology ℚ (∅ : Set (EuclideanSpace ℝ (Fin 2))) 0 1) D ∧
        D.toPersistenceDiagram = ∅ ∧
        2 * D.toPersistenceDiagram.landscape.supNorm = 0 := by
  have hinf : Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) Set.univ = 0 :=
    Metric.infDist_zero_of_mem (Set.mem_univ _)
  refine ⟨isCompact_empty, by simp [TauCeti.isSemialgebraic_empty],
    hasExtendedBarcode_negDistSublevelDiagram (n := 2) (by omega) _ _ 0, ?_, ?_⟩
  · rw [toPersistenceDiagram_negDistSublevelDiagram]
    simp [Set.compl_empty, hinf]
  · rw [two_mul_supNorm_landscape_negDistSublevelDiagram, Set.compl_empty, hinf]

end Witnesses

end

end AlgebraicTopology
