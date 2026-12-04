module

public import PaperLib.Analysis.FixedPoint.ModuleMetric.Matrix

import PaperLib.Analysis.FixedPoint.ModuleMetric.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Cone Contraction and Condition `(C)` Common Fixed-Point Theorems

This module establishes the main coincidence and common fixed-point theorems for cone-valued
$R$-metric spaces, Perov's matrix fixed-point theorem, scalar comparison functions, condition
`(C)` common fixed-point theorems, and concrete `Fin 2` and real-line non-vacuity and sharpness
witnesses.

## Main results

* `WeaklyCompatible.existsUnique_commonFixedPt_of_existsUnique_pointOfCoincidence`
  (in `PaperLib.ModuleMetric`): promotion of a unique point of coincidence to a unique common
  fixed point under weak compatibility.
* `PaperLib.ModuleMetric.existsUnique_pointOfCoincidence_of_coneContraction`,
  `PaperLib.ModuleMetric.existsUnique_commonFixedPt_of_coneContraction`,
  `PaperLib.ModuleMetric.existsUnique_fixedPt_of_coneContraction`,
  `PaperLib.ModuleMetric.existsUnique_fixedPt_perov`:
  geometric-series contraction coincidence and common fixed-point theorems, single-map
  contraction fixed-point theorem, and Perov's matrix fixed-point theorem.
* `PaperLib.ModuleMetric.isComparisonFun_smul_of_isGeomSeriesRingElem`,
  `PaperLib.ModuleMetric.existsUnique_pointOfCoincidence_of_comparisonFun`,
  `PaperLib.ModuleMetric.existsUnique_commonFixedPt_of_comparisonFun`:
  scalar comparison functions from geometric-series ring elements and coincidence/common
  fixed-point theorems under condition `(C)`.
* `PaperLib.ModuleMetric.exists_commonFixedPt_matrix_fin_two`,
  `PaperLib.ModuleMetric.not_exists_fixedPt_translation_fin_two`,
  `PaperLib.ModuleMetric.exists_unique_pointOfCoincidence_no_commonFixedPt_not_weaklyCompatible`:
  joint non-vacuity witness on `Fin 2` and sharpness counterexamples for spectral radius `< 1`
  and weak compatibility.

## References

* Long-Guang Huang and Xian Zhang, *Cone metric spaces and fixed point theorems of contractive
  mappings*, J. Math. Anal. Appl. **332** (2006), 1468–1476, `doi:10.1016/j.jmaa.2005.03.087`.
* M. Abbas and G. Jungck, *Common fixed point results for noncommuting mappings without continuity
  in cone metric spaces*, J. Math. Anal. Appl. **341** (2007), 416–420,
  `doi:10.1016/j.jmaa.2007.09.070`.
* Hao Liu and Shaoyuan Xu, *Cone metric spaces with Banach algebras and fixed point theorems of
  generalized Lipschitz mappings*, Fixed Point Theory Appl. **2013**, 320,
  `doi:10.1186/1687-1812-2013-320`.
* Tomonari Suzuki, *Fixed point theorems and convergence theorems for some generalized nonexpansive
  mappings*, J. Math. Anal. Appl. **340** (2007), 1088–1095, `doi:10.1016/j.jmaa.2007.09.023`.
* Vasile Berinde, *Iterative Approximation of Fixed Points*, Springer, 2007,
  `doi:10.1007/978-3-540-72234-2`.
* Andrzej Granas and James Dugundji, *Fixed Point Theory*, Springer, 2003,
  `doi:10.1007/978-0-387-21593-8`.
-/

public section

namespace PaperLib.ModuleMetric

/-! ### 1. Weak compatibility and common fixed points -/

section WeakCompatibility

/-- If `f` and `g` are weakly compatible and admit a unique point of coincidence `w`, then `w` is
the unique common fixed point of `f` and `g`. -/
theorem WeaklyCompatible.existsUnique_commonFixedPt_of_existsUnique_pointOfCoincidence
    {X : Type*} {f g : X → X} (hwc : WeaklyCompatible f g)
    (huniq : ∃! w : X, IsPointOfCoincidence f g w) :
    ∃! w : X, f w = w ∧ g w = w := by
  obtain ⟨w, hw, hw_uniq⟩ := huniq
  obtain ⟨x, hx, hwx⟩ := hw.exists_coincidence
  have hcomm : f (g x) = g (f x) := hwc.comm_of_isCoincidencePoint hx
  have hw_eq_gx : w = g x := hwx.trans hx.eq
  have hcoin_w : IsCoincidencePoint f g w := by
    rw [isCoincidencePoint_iff]
    rw [← hw_eq_gx] at hcomm
    simpa only [← hwx] using hcomm
  have hfw : f w = w := hw_uniq (f w) hcoin_w.isPointOfCoincidence
  have hgw : g w = w := hcoin_w.eq.symm.trans hfw
  refine ⟨w, ⟨hfw, hgw⟩, fun y ⟨hyf, hyg⟩ ↦ ?_⟩
  have hcoin_y : IsCoincidencePoint f g y := isCoincidencePoint_iff.mpr (hyf.trans hyg.symm)
  have hpt_y : IsPointOfCoincidence f g y := by
    simpa only [hyf] using hcoin_y.isPointOfCoincidence
  exact hw_uniq y hpt_y

end WeakCompatibility

/-! ### 2. Geometric-series contractions -/

section ConeContraction

private noncomputable def picardSeq {X : Type*} [Nonempty X] {f g : X → X}
    (hrange : Set.range f ⊆ Set.range g) : ℕ → X
  | 0 => Classical.arbitrary X
  | n + 1 => Classical.choose (hrange ⟨picardSeq hrange n, rfl⟩)

private lemma g_picardSeq_succ {X : Type*} [Nonempty X] {f g : X → X}
    (hrange : Set.range f ⊆ Set.range g) (n : ℕ) :
    g (picardSeq hrange (n + 1)) = f (picardSeq hrange n) :=
  Classical.choose_spec (hrange ⟨picardSeq hrange n, rfl⟩)

private lemma coneContraction_step_le {R E X : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] {P : Set E}
    (hP : IsModuleCone R P) [Nonempty X] {d : X → X → E} {f g : X → X}
    (hrange : Set.range f ⊆ Set.range g) {k : R} (hk : 0 ≤ k)
    (hcontr : ∀ x y : X, coneLE P (d (f x) (f y)) (k • d (g x) (g y))) (n : ℕ) :
    let x := picardSeq hrange
    coneLE P (d (g (x (n + 1))) (g (x n))) (k ^ n • d (g (x 1)) (g (x 0))) := by
  intro x
  induction n with
  | zero =>
    simpa only [pow_zero, one_smul] using coneLE_refl hP (d (g (x 1)) (g (x 0)))
  | succ n ih =>
    have hstep : coneLE P (d (g (x (n + 2))) (g (x (n + 1))))
        (k • d (g (x (n + 1))) (g (x n))) := by
      have h := hcontr (x (n + 1)) (x n)
      dsimp only [x] at h ⊢
      rwa [← g_picardSeq_succ hrange (n + 1), ← g_picardSeq_succ hrange n] at h
    have hsmul : coneLE P (k • d (g (x (n + 1))) (g (x n)))
        (k ^ (n + 1) • d (g (x 1)) (g (x 0))) := by
      have hmul := coneLE_smul hP hk ih
      simpa only [smul_smul, ← pow_succ'] using hmul
    exact coneLE_trans hP hstep hsmul

private lemma coneContraction_tail_le {R E X : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] {P : Set E}
    (hP : IsModuleCone R P) [Nonempty X] {d : X → X → E} (hd : IsRMetric P d) {f g : X → X}
    (hrange : Set.range f ⊆ Set.range g) {k : R} (hk : 0 ≤ k)
    (hcontr : ∀ x y : X, coneLE P (d (f x) (f y)) (k • d (g x) (g y))) (n p : ℕ) :
    let x := picardSeq hrange
    coneLE P (d (g (x n)) (g (x (n + p))))
      ((∑ j ∈ Finset.Ico n (n + p), k ^ j) • d (g (x 1)) (g (x 0))) := by
  intro x
  induction p with
  | zero =>
    simpa only [add_zero, Finset.Ico_self, Finset.sum_empty, zero_smul, hd.self] using
      coneLE_refl hP (0 : E)
  | succ p ih =>
    have htri : coneLE P (d (g (x n)) (g (x (n + p + 1))))
        (d (g (x n)) (g (x (n + p))) + d (g (x (n + p + 1))) (g (x (n + p)))) := by
      simpa only [hd.symm (g (x (n + p + 1))) (g (x (n + p)))] using
        hd.triangle (g (x n)) (g (x (n + p))) (g (x (n + p + 1)))
    have hstep := coneContraction_step_le hP hrange hk hcontr (n + p)
    have hadd := coneLE_add hP ih hstep
    have hsum : (∑ j ∈ Finset.Ico n (n + p), k ^ j) • d (g (x 1)) (g (x 0)) +
          k ^ (n + p) • d (g (x 1)) (g (x 0)) =
        (∑ j ∈ Finset.Ico n (n + p + 1), k ^ j) • d (g (x 1)) (g (x 0)) := by
      rw [← add_smul, Finset.sum_Ico_succ_top (Nat.le_add_right n p)]
    rw [hsum] at hadd
    exact coneLE_trans hP htri hadd

private lemma coneContraction_isCauchy {R E X : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [TopologicalSpace R] [IsTopologicalAddGroup R] [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E}
    (hP : IsModuleCone R P) [Nonempty X] {d : X → X → E} (hd : IsRMetric P d) {f g : X → X}
    (hrange : Set.range f ⊆ Set.range g) {k : R} (hk : IsGeomSeriesRingElem k)
    (hcontr : ∀ x y : X, coneLE P (d (f x) (f y)) (k • d (g x) (g y))) :
    IsCauchyCone P d (fun n ↦ g (picardSeq hrange n)) := by
  rw [isCauchyCone_iff]
  intro c hc
  let x := picardSeq hrange
  let d₀ : E := d (g (x 1)) (g (x 0))
  have hcont : Continuous (fun r : R ↦ c - r • d₀) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hV : {r : R | c - r • d₀ ∈ interior P} ∈ nhds (0 : R) := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa only [Set.preimage_ofPred_eq, zero_smul, sub_zero] using isOpen_interior.mem_nhds hc
  obtain ⟨N, hN⟩ := hk.tendsto_sub_partialSums _ hV
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  rcases le_total n m with hnm | hmn
  · have htail := coneContraction_tail_le hP hd hrange hk.nonneg hcontr n (m - n)
    have hmn_add : n + (m - n) = m := Nat.add_sub_of_le hnm
    rw [hmn_add] at htail
    have hll : coneLL P ((∑ j ∈ Finset.Ico n m, k ^ j) • d₀) c :=
      coneLL_iff.mpr (hN m n hn.le hnm)
    rw [hd.symm (g (x m)) (g (x n))]
    exact coneLL.trans_le hP htail hll
  · have htail := coneContraction_tail_le hP hd hrange hk.nonneg hcontr m (n - m)
    have hmn_add : m + (n - m) = n := Nat.add_sub_of_le hmn
    rw [hmn_add] at htail
    have hll : coneLL P ((∑ j ∈ Finset.Ico m n, k ^ j) • d₀) c :=
      coneLL_iff.mpr (hN n m hm.le hmn)
    exact coneLL.trans_le hP htail hll

private lemma coneContraction_tendsto_fp {R E X : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E} (hP : IsModuleCone R P)
    (hP_int : (interior P).Nonempty) (α : ℕ → R) (hα_unit : ∀ n, IsUnit (α n))
    (hα_pos : ∀ n, 0 ≤ α n) (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0))
    [Nonempty X] {d : X → X → E} {f g : X → X} (hrange : Set.range f ⊆ Set.range g)
    {k : R} (hk : 0 ≤ k) (hcontr : ∀ x y : X, coneLE P (d (f x) (f y)) (k • d (g x) (g y)))
    {p : X} (hq : TendstoCone P d (fun n ↦ g (picardSeq hrange n)) (g p)) :
    TendstoCone P d (fun n ↦ g (picardSeq hrange n)) (f p) := by
  rw [tendstoCone_iff]
  intro c hc
  obtain ⟨c₀, hc₀⟩ := hP_int
  have hkα : Filter.Tendsto (fun m : ℕ ↦ (k * α m) • c₀) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun m : ℕ ↦ k * α m) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hα_lim
    simpa only [zero_smul] using hmul.smul (tendsto_const_nhds (x := c₀))
  obtain ⟨m, hm⟩ := eventually_coneLL_of_tendsto_zero hc hkα
  have hm_ll : coneLL P ((k * α m) • c₀) c := hm m le_rfl
  have hc_int : α m • c₀ ∈ interior P :=
    interior_cone_smul_mem hP (hα_unit m) (hα_pos m) hc₀
  obtain ⟨N, hN⟩ := hq.coneLL hc_int
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hr : N < r := Nat.lt_of_succ_lt_succ hn
  have h1 : coneLE P (d (g (picardSeq hrange (r + 1))) (f p))
      (k • d (g (picardSeq hrange r)) (g p)) := by
    simpa only [g_picardSeq_succ hrange r] using hcontr (picardSeq hrange r) p
  have h2 : coneLE P (k • d (g (picardSeq hrange r)) (g p)) ((k * α m) • c₀) := by
    simpa only [smul_smul] using coneLE_smul hP hk (coneLE_of_coneLL (hN r hr))
  exact coneLL.trans_le hP (coneLE_trans hP h1 h2) hm_ll

/-- Under the standing cone hypotheses, completeness of `Set.range g`, and a geometric-series
contraction `d (f x) (f y) ≤_P k • d (g x) (g y)` with `Set.range f ⊆ Set.range g`, `f` and `g`
admit a unique point of coincidence. -/
theorem existsUnique_pointOfCoincidence_of_coneContraction {R E X : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R] [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E}
    (hP : IsModuleCone R P) (hP_int : (interior P).Nonempty) (α : ℕ → R)
    (hα_unit : ∀ n, IsUnit (α n)) (hα_pos : ∀ n, 0 ≤ α n)
    (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0)) [Nonempty X] {d : X → X → E}
    (hd : IsRMetric P d) {f g : X → X} (hrange : Set.range f ⊆ Set.range g)
    (hcomp : IsCompleteRMetricSubset P d (Set.range g)) {k : R} (hk : IsGeomSeriesRingElem k)
    (hcontr : ∀ x y : X, coneLE P (d (f x) (f y)) (k • d (g x) (g y))) :
    ∃! w : X, IsPointOfCoincidence f g w := by
  let x := picardSeq hrange
  have hcauchy : IsCauchyCone P d (fun n ↦ g (x n)) :=
    coneContraction_isCauchy hP hd hrange hk hcontr
  obtain ⟨q, hq_mem, hq_lim⟩ := hcomp.exists_tendsto (fun n ↦ ⟨x n, rfl⟩) hcauchy
  obtain ⟨p, rfl⟩ := hq_mem
  have hfp_lim : TendstoCone P d (fun n ↦ g (x n)) (f p) :=
    coneContraction_tendsto_fp hP hP_int α hα_unit hα_pos hα_lim hrange hk.nonneg hcontr hq_lim
  have hcoin_p : IsCoincidencePoint f g p := by
    rw [isCoincidencePoint_iff]
    exact (TendstoCone.unique hP hP_int α hα_unit hα_pos hα_lim hd hq_lim hfp_lim).symm
  refine ⟨f p, hcoin_p.isPointOfCoincidence, fun w hw ↦ ?_⟩
  obtain ⟨p₁, hp₁, rfl⟩ := hw.exists_coincidence
  have hpow_le : ∀ n : ℕ, coneLE P (d (f p₁) (f p)) (k ^ n • d (f p₁) (f p)) := by
    intro n
    induction n with
    | zero =>
      simpa only [pow_zero, one_smul] using coneLE_refl hP (d (f p₁) (f p))
    | succ n ih =>
      have h1 : coneLE P (d (f p₁) (f p)) (k • d (f p₁) (f p)) := by
        simpa only [hp₁.eq, hcoin_p.eq] using hcontr p₁ p
      have h2 := coneLE_smul hP hk.nonneg ih
      rw [smul_smul, ← pow_succ'] at h2
      exact coneLE_trans hP h1 h2
  have hpow_lim : Filter.Tendsto (fun n : ℕ ↦ k ^ n • d (f p₁) (f p)) Filter.atTop (nhds 0) := by
    simpa only [zero_smul] using hk.tendsto_pow_zero.smul (tendsto_const_nhds (x := d (f p₁) (f p)))
  have hd0 : d (f p₁) (f p) = 0 := by
    refine eq_zero_of_forall_coneLL hP hP_int α hα_unit hα_pos hα_lim (hd.nonneg (f p₁) (f p))
      fun c hc ↦ ?_
    obtain ⟨n₀, hn₀⟩ := eventually_coneLL_of_tendsto_zero hc hpow_lim
    exact coneLL.trans_le hP (hpow_le n₀) (hn₀ n₀ le_rfl)
  exact (hd.eq_zero_iff (f p₁) (f p)).mp hd0

/-- Under the hypotheses of `existsUnique_pointOfCoincidence_of_coneContraction` together with
`WeaklyCompatible f g`, `f` and `g` admit a unique common fixed point. -/
theorem existsUnique_commonFixedPt_of_coneContraction {R E X : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R] [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E}
    (hP : IsModuleCone R P) (hP_int : (interior P).Nonempty) (α : ℕ → R)
    (hα_unit : ∀ n, IsUnit (α n)) (hα_pos : ∀ n, 0 ≤ α n)
    (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0)) [Nonempty X] {d : X → X → E}
    (hd : IsRMetric P d) {f g : X → X} (hrange : Set.range f ⊆ Set.range g)
    (hcomp : IsCompleteRMetricSubset P d (Set.range g)) {k : R} (hk : IsGeomSeriesRingElem k)
    (hcontr : ∀ x y : X, coneLE P (d (f x) (f y)) (k • d (g x) (g y)))
    (hwc : WeaklyCompatible f g) : ∃! w : X, f w = w ∧ g w = w :=
  hwc.existsUnique_commonFixedPt_of_existsUnique_pointOfCoincidence
    (existsUnique_pointOfCoincidence_of_coneContraction hP hP_int α hα_unit hα_pos hα_lim hd
      hrange hcomp hk hcontr)

/-- Single-map Banach-type contraction theorem in a complete `R`-metric space for a
geometric-series ring element `k`. -/
theorem existsUnique_fixedPt_of_coneContraction {R E X : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R] [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E}
    (hP : IsModuleCone R P) (hP_int : (interior P).Nonempty) (α : ℕ → R)
    (hα_unit : ∀ n, IsUnit (α n)) (hα_pos : ∀ n, 0 ≤ α n)
    (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0)) [Nonempty X] {d : X → X → E}
    (hd : IsRMetric P d) (hcomp : IsCompleteRMetric P d) {f : X → X} {k : R}
    (hk : IsGeomSeriesRingElem k) (hcontr : ∀ x y : X, coneLE P (d (f x) (f y)) (k • d x y)) :
    ∃! x : X, f x = x := by
  have huniq := existsUnique_commonFixedPt_of_coneContraction hP hP_int α hα_unit hα_pos hα_lim hd
    (g := id) (by rw [Set.range_id]; exact Set.subset_univ _)
    (by rw [Set.range_id]; exact isCompleteRMetricSubset_univ hcomp)
    hk (fun x y ↦ hcontr x y) (weaklyCompatible_iff.mpr fun _ h ↦ by simp [h])
  simpa only [id_eq, and_true] using huniq

section Perov

open scoped PaperLib.MatrixEntrywiseOrder

/-- **Perov's fixed-point theorem**: if `(X, d)` is a complete `Matrix n n ℝ`-metric space with
respect to the coordinate cone `nonnegConePi n` and `f : X → X` satisfies
`coneLE (nonnegConePi n) (d (f x) (f y)) (A • d x y)` for an entrywise nonnegative matrix `A`
with complex spectral radius `< 1`, then `f` has a unique fixed point. -/
theorem existsUnique_fixedPt_perov {n X : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Nonempty X] {d : X → X → n → ℝ} (hd : IsRMetric (nonnegConePi n) d)
    (hcomp : IsCompleteRMetric (nonnegConePi n) d) {f : X → X} {A : Matrix n n ℝ} (hA0 : 0 ≤ A)
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hcontr : ∀ x y : X, coneLE (nonnegConePi n) (d (f x) (f y)) (A • d x y)) :
    ∃! x : X, f x = x := by
  obtain ⟨α, hα_prop, hα_lim⟩ := exists_posUnitSeq_matrix (n := n)
  exact existsUnique_fixedPt_of_coneContraction isModuleCone_nonnegConePi
    nonempty_interior_nonnegConePi α (fun k ↦ (hα_prop k).1) (fun k ↦ (hα_prop k).2.le) hα_lim
    hd hcomp (isGeomSeriesRingElem_of_spectralRadius_lt_one hA0 hρ) hcontr

end Perov

end ConeContraction

/-! ### 3. Scalar comparison functions and condition `(C)` -/

section ComparisonFun

/-- Scalar multiplication by a geometric-series ring element `lam` satisfying `0 ≤ 1 - lam` defines
a comparison function on every ordered-module cone `P`. -/
theorem isComparisonFun_smul_of_isGeomSeriesRingElem {R E : Type*} [Ring R] [PartialOrder R]
    [TopologicalSpace R] [IsTopologicalRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E} (hP : IsModuleCone R P) {lam : R}
    (hlam : IsGeomSeriesRingElem lam) (hnn : 0 ≤ 1 - lam) :
    IsComparisonFun P (fun t : E ↦ lam • t) := by
  rw [isComparisonFun_iff]
  refine ⟨fun _ ht ↦ hP.smul_mem hlam.nonneg ht, smul_zero lam, ?_, ?_, ?_, ?_⟩
  · intro t ht ht0
    rw [coneLT_iff]
    refine ⟨?_, fun hlt ↦ ?_⟩
    · rw [coneLE_iff]
      have hsub : t - lam • t = (1 - lam) • t := by rw [sub_smul, one_smul]
      rw [hsub]
      exact hP.smul_mem hnn ht
    · obtain ⟨u, hu⟩ := hlam.isUnit_one_sub
      have h0 : (u : R) • t = 0 := by
        rw [hu, sub_smul, one_smul, hlt, sub_self]
      have ht_zero : t = 0 := by
        simpa only [smul_smul, Units.inv_mul, one_smul, smul_zero] using
          congr_arg (fun z : E ↦ (↑u⁻¹ : R) • z) h0
      exact ht0 ht_zero
  · exact fun _ _ _ _ hle ↦ coneLE_smul hP hlam.nonneg hle
  · intro t ht
    have hsub : t - lam • t = (1 - lam) • t := by rw [sub_smul, one_smul]
    rw [hsub]
    exact interior_cone_smul_mem hP hlam.isUnit_one_sub hnn ht
  · intro t _ _ c hc
    have hiter : ∀ n : ℕ, (fun x : E ↦ lam • x)^[n] t = lam ^ n • t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, smul_smul, ← pow_succ']
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (fun x : E ↦ lam • x)^[n] t)
        Filter.atTop (nhds 0) := by
      simp only [hiter]
      simpa only [zero_smul] using hlam.tendsto_pow_zero.smul (tendsto_const_nhds (x := t))
    exact eventually_coneLL_of_tendsto_zero hc hlim

private lemma comparison_pointOfCoincidence_unique {R E X : Type*} [Ring R] [PartialOrder R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] {P : Set E}
    (hP : IsModuleCone R P) {d : X → X → E} (hd : IsRMetric P d) {φ : E → E}
    (hφ : IsComparisonFun P φ) {f g : X → X} (hcontr : IsComparisonContraction P d φ f g)
    {w₁ w₂ : X} (hw₁ : IsPointOfCoincidence f g w₁) (hw₂ : IsPointOfCoincidence f g w₂) :
    w₁ = w₂ := by
  obtain ⟨p₁, hp₁, rfl⟩ := hw₁.exists_coincidence
  obtain ⟨p₂, hp₂, rfl⟩ := hw₂.exists_coincidence
  by_contra hne
  rcases hcontr.cases p₁ p₂ with h | h | h
  · have h1 : coneLE P (d (f p₁) (f p₂)) (φ (d (f p₁) (f p₂))) := by
      simpa only [hp₁.eq, hp₂.eq] using h
    have hlt := hφ.coneLT_self (hd.mem_cone (f p₁) (f p₂)) (hd.ne_zero_of_ne hne)
    exact hlt.2 (coneLE_antisymm hP hlt.1 h1)
  · have h1 : coneLE P (d (f p₁) (f p₂)) 0 := by
      simpa only [hp₁.eq, hd.self, hφ.map_zero] using h
    exact hne ((hd.eq_zero_iff (f p₁) (f p₂)).mp (coneLE_antisymm hP h1 (hd.nonneg _ _)))
  · have h1 : coneLE P (d (f p₁) (f p₂)) 0 := by
      simpa only [hp₂.eq, hd.self, hφ.map_zero] using h
    exact hne ((hd.eq_zero_iff (f p₁) (f p₂)).mp (coneLE_antisymm hP h1 (hd.nonneg _ _)))

private lemma comparison_adj_step_le {R E X : Type*} [Ring R] [PartialOrder R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] {P : Set E} (hP : IsModuleCone R P)
    [Nonempty X] {d : X → X → E} (hd : IsRMetric P d) {φ : E → E} (hφ : IsComparisonFun P φ)
    {f g : X → X} (hcontr : IsComparisonContraction P d φ f g)
    (hrange : Set.range f ⊆ Set.range g)
    (hne : ∀ n : ℕ, f (picardSeq hrange n) ≠ f (picardSeq hrange (n + 1))) (n : ℕ) :
    let y := fun m ↦ f (picardSeq hrange m)
    coneLE P (d (y (n + 1)) (y (n + 2))) (φ (d (y n) (y (n + 1)))) := by
  intro y
  have h1 := g_picardSeq_succ hrange n
  have h2 := g_picardSeq_succ hrange (n + 1)
  rcases hcontr.cases (picardSeq hrange (n + 1)) (picardSeq hrange (n + 2)) with h | h | h
  · simpa only [h1, h2] using h
  · simpa only [h1] using h
  · have hle : coneLE P (d (y (n + 1)) (y (n + 2))) (φ (d (y (n + 1)) (y (n + 2)))) := by
      simpa only [h2] using h
    have hlt := hφ.coneLT_self (hd.mem_cone _ _) (hd.ne_zero_of_ne (hne (n + 1)))
    exact absurd (coneLE_antisymm hP hlt.1 hle) hlt.2

private lemma comparison_adj_iterate_le {R E X : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] {P : Set E} (hP : IsModuleCone R P)
    [Nonempty X] {d : X → X → E} (hd : IsRMetric P d) {φ : E → E} (hφ : IsComparisonFun P φ)
    {f g : X → X} (hcontr : IsComparisonContraction P d φ f g)
    (hrange : Set.range f ⊆ Set.range g)
    (hne : ∀ n : ℕ, f (picardSeq hrange n) ≠ f (picardSeq hrange (n + 1))) (n : ℕ) :
    let y := fun m ↦ f (picardSeq hrange m)
    coneLE P (d (y n) (y (n + 1))) (φ^[n] (d (y 0) (y 1))) := by
  intro y
  induction n with
  | zero => exact coneLE_refl hP _
  | succ n ih =>
    have hstep := comparison_adj_step_le hP hd hφ hcontr hrange hne n
    have hmono := hφ.mono (hd.mem_cone _ _) (hφ.iterate_mem (hd.mem_cone _ _) n) ih
    rw [Function.iterate_succ_apply']
    exact coneLE_trans hP hstep hmono

private lemma comparison_range_coneLL {R E X : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E] {P : Set E}
    (hP : IsModuleCone R P) [Nonempty X] {d : X → X → E} (hd : IsRMetric P d) {φ : E → E}
    (hφ : IsComparisonFun P φ) {f g : X → X} (hcontr : IsComparisonContraction P d φ f g)
    (hrange : Set.range f ⊆ Set.range g) {c : E} (hc : c ∈ interior P) {n₀ : ℕ}
    (hsmall : ∀ m : ℕ, n₀ ≤ m →
      coneLL P (d (f (picardSeq hrange m)) (f (picardSeq hrange (m + 1)))) (c - φ c))
    {n : ℕ} (hn : n₀ ≤ n) (p : ℕ) :
    coneLL P (d (f (picardSeq hrange n)) (f (picardSeq hrange (n + p + 1)))) c := by
  let x := picardSeq hrange
  let y := fun m ↦ f (x m)
  have hsub_le : coneLE P (c - φ c) c := by
    rw [coneLE_iff, sub_sub_cancel]
    exact hφ.mem_of_mem (interior_subset hc)
  induction p with
  | zero =>
    exact coneLL.le_trans hP (hsmall n hn) hsub_le
  | succ p ih =>
    have htri : coneLE P (d (y n) (y (n + p + 2)))
        (d (y n) (y (n + 1)) + d (y (n + 1)) (y (n + p + 2))) :=
      hd.triangle (y n) (y (n + 1)) (y (n + p + 2))
    have hu_le : coneLE P (d (y (n + 1)) (y (n + p + 2))) (φ c) := by
      have h_yn : coneLE P (d (y n) (y (n + 1))) c :=
        coneLE_of_coneLL (coneLL.le_trans hP (hsmall n hn) hsub_le)
      have h_yk : coneLE P (d (y (n + p + 1)) (y (n + p + 2))) c :=
        coneLE_of_coneLL (coneLL.le_trans hP (hsmall (n + p + 1) (by omega)) hsub_le)
      have h_yih : coneLE P (d (y n) (y (n + p + 1))) c := coneLE_of_coneLL ih
      rcases hcontr.cases (x (n + 1)) (x (n + p + 2)) with h | h | h
      · have h' : coneLE P (d (y (n + 1)) (y (n + p + 2))) (φ (d (y n) (y (n + p + 1)))) := by
          dsimp only [y, x] at h ⊢
          rwa [g_picardSeq_succ hrange n, g_picardSeq_succ hrange (n + p + 1)] at h
        exact coneLE_trans hP h' (hφ.mono (hd.mem_cone _ _) (interior_subset hc) h_yih)
      · have h' : coneLE P (d (y (n + 1)) (y (n + p + 2))) (φ (d (y n) (y (n + 1)))) := by
          dsimp only [y, x] at h ⊢
          rwa [g_picardSeq_succ hrange n] at h
        exact coneLE_trans hP h' (hφ.mono (hd.mem_cone _ _) (interior_subset hc) h_yn)
      · have h' : coneLE P (d (y (n + 1)) (y (n + p + 2)))
            (φ (d (y (n + p + 1)) (y (n + p + 2)))) := by
          dsimp only [y, x] at h ⊢
          rwa [g_picardSeq_succ hrange (n + p + 1)] at h
        exact coneLE_trans hP h' (hφ.mono (hd.mem_cone _ _) (interior_subset hc) h_yk)
    have hadd : coneLL P (d (y n) (y (n + 1)) + d (y (n + 1)) (y (n + p + 2))) ((c - φ c) + φ c) :=
      coneLL.add_le hP (hsmall n hn) hu_le
    rw [sub_add_cancel] at hadd
    exact coneLL.trans_le hP htri hadd

private lemma comparison_isCauchy {R E X : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E] {P : Set E}
    (hP : IsModuleCone R P) [Nonempty X] {d : X → X → E} (hd : IsRMetric P d) {φ : E → E}
    (hφ : IsComparisonFun P φ) {f g : X → X} (hcontr : IsComparisonContraction P d φ f g)
    (hrange : Set.range f ⊆ Set.range g)
    (hne : ∀ n : ℕ, f (picardSeq hrange n) ≠ f (picardSeq hrange (n + 1))) :
    IsCauchyCone P d (fun n ↦ f (picardSeq hrange n)) := by
  rw [isCauchyCone_iff]
  intro c hc
  let x := picardSeq hrange
  let y := fun m ↦ f (x m)
  obtain ⟨n₀, hn₀⟩ := hφ.iterate_coneLL (hd.mem_cone (y 0) (y 1))
    (hd.ne_zero_of_ne (hne 0)) (hφ.sub_mem_interior hc)
  have hsmall : ∀ m : ℕ, n₀ ≤ m → coneLL P (d (y m) (y (m + 1))) (c - φ c) := fun m hm ↦
    coneLL.trans_le hP (comparison_adj_iterate_le hP hd hφ hcontr hrange hne m) (hn₀ m hm)
  refine ⟨n₀, fun m n hm hn ↦ ?_⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hmem := comparison_range_coneLL hP hd hφ hcontr hrange hc hsmall hm.le (n - m - 1)
    have hidx : m + (n - m - 1) + 1 = n := by omega
    rwa [hidx] at hmem
  · simpa only [hd.self, coneLL_zero_iff] using hc
  · have hmem := comparison_range_coneLL hP hd hφ hcontr hrange hc hsmall hn.le (m - n - 1)
    have hidx : n + (m - n - 1) + 1 = m := by omega
    rw [hidx] at hmem
    rwa [hd.symm (y m) (y n)]

private lemma comparison_limit_eq_fp {R E X : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [TopologicalSpace R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E} (hP : IsModuleCone R P)
    (hP_int : (interior P).Nonempty) (α : ℕ → R) (hα_unit : ∀ n, IsUnit (α n))
    (hα_pos : ∀ n, 0 ≤ α n) (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0)) [Nonempty X]
    {d : X → X → E} (hd : IsRMetric P d) {φ : E → E} (hφ : IsComparisonFun P φ) {f g : X → X}
    (hcontr : IsComparisonContraction P d φ f g) (hrange : Set.range f ⊆ Set.range g)
    {p : X} (hq : TendstoCone P d (fun n ↦ f (picardSeq hrange n)) (g p)) :
    d (f p) (g p) = 0 := by
  let x := picardSeq hrange
  let y := fun m ↦ f (x m)
  let q := g p
  let S₁ : Set ℕ := {n : ℕ | coneLE P (d (f p) (y (n + 1))) (φ (d q (y n)))}
  let S₂ : Set ℕ := {n : ℕ | coneLE P (d (f p) (y (n + 1))) (φ (d q (f p)))}
  let S₃ : Set ℕ := {n : ℕ | coneLE P (d (f p) (y (n + 1))) (φ (d (y n) (y (n + 1))))}
  have huniv : S₁ ∪ S₂ ∪ S₃ = Set.univ := by
    ext n
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    dsimp only [S₁, S₂, S₃, y, x, q]
    have h1 := g_picardSeq_succ hrange n
    rcases hcontr.cases p (picardSeq hrange (n + 1)) with h | h | h
    · exact Or.inl (Or.inl (by rwa [h1] at h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (by rwa [h1] at h)
  have hinf : S₁.Infinite ∨ S₂.Infinite ∨ S₃.Infinite := by
    by_contra hfin
    push Not at hfin
    have hfin_u : (S₁ ∪ S₂ ∪ S₃).Finite := (hfin.1.union hfin.2.1).union hfin.2.2
    rw [huniv] at hfin_u
    exact Set.infinite_univ hfin_u
  rcases hinf with hS₁ | hS₂ | hS₃
  · refine eq_zero_of_forall_coneLL_nsmul hP hP_int α hα_unit hα_pos hα_lim
      (hd.nonneg (f p) q) (k := 2) fun c hc ↦ ?_
    obtain ⟨N, hN⟩ := hq.coneLL hc
    obtain ⟨n, hnS, hnN⟩ := hS₁.exists_gt N
    have htri := hd.triangle (f p) (y (n + 1)) q
    have hle1 : coneLE P (d (f p) (y (n + 1))) (d (y n) q) := by
      have hφ_le := hφ.coneLE_self hP.zero_mem (hd.mem_cone q (y n))
      simpa only [hd.symm q (y n)] using coneLE_trans hP hnS hφ_le
    have hll1 : coneLL P (d (f p) (y (n + 1))) c := coneLL.trans_le hP hle1 (hN n hnN)
    have hll2 : coneLL P (d (y (n + 1)) q) c := hN (n + 1) (Nat.lt_succ_of_lt hnN)
    have hadd : coneLL P (d (f p) (y (n + 1)) + d (y (n + 1)) q) (2 • c) := by
      simpa only [two_nsmul] using coneLL.add hP hll1 hll2
    exact coneLL.trans_le hP htri hadd
  · have hle_all : ∀ c ∈ interior P, coneLE P (d (f p) q) (φ (d (f p) q) + c) := by
      intro c hc
      obtain ⟨N, hN⟩ := hq.coneLL hc
      obtain ⟨n, hnS, hnN⟩ := hS₂.exists_gt N
      have htri := hd.triangle (f p) (y (n + 1)) q
      have h1 : coneLE P (d (f p) (y (n + 1))) (φ (d (f p) q)) := by
        dsimp only [S₂] at hnS
        rwa [hd.symm (f p) q]
      have h2 : coneLE P (d (y (n + 1)) q) c :=
        coneLE_of_coneLL (hN (n + 1) (Nat.lt_succ_of_lt hnN))
      exact coneLE_trans hP htri (coneLE_add hP h1 h2)
    have hle_self : coneLE P (d (f p) q) (φ (d (f p) q)) :=
      coneLE_of_forall_coneLL_add hP hP_int α hα_unit hα_pos hα_lim hle_all
    by_contra hne
    have hlt := hφ.coneLT_self (hd.mem_cone (f p) q) hne
    exact hlt.2 (coneLE_antisymm hP hlt.1 hle_self)
  · refine eq_zero_of_forall_coneLL_nsmul hP hP_int α hα_unit hα_pos hα_lim
      (hd.nonneg (f p) q) (k := 3) fun c hc ↦ ?_
    obtain ⟨N, hN⟩ := hq.coneLL hc
    obtain ⟨n, hnS, hnN⟩ := hS₃.exists_gt N
    have htri1 := hd.triangle (f p) (y (n + 1)) q
    have htri2 : coneLE P (d (y n) (y (n + 1))) (d (y n) q + d (y (n + 1)) q) := by
      simpa only [hd.symm q (y (n + 1))] using hd.triangle (y n) q (y (n + 1))
    have hle1 : coneLE P (d (f p) (y (n + 1))) (d (y n) q + d (y (n + 1)) q) :=
      coneLE_trans hP (coneLE_trans hP hnS (hφ.coneLE_self hP.zero_mem (hd.mem_cone _ _))) htri2
    have hll1 : coneLL P (d (f p) (y (n + 1))) (2 • c) := by
      have hadd2 : coneLL P (d (y n) q + d (y (n + 1)) q) (2 • c) := by
        simpa only [two_nsmul] using
          coneLL.add hP (hN n hnN) (hN (n + 1) (Nat.lt_succ_of_lt hnN))
      exact coneLL.trans_le hP hle1 hadd2
    have hll2 : coneLL P (d (y (n + 1)) q) c := hN (n + 1) (Nat.lt_succ_of_lt hnN)
    have hadd3 : coneLL P (d (f p) (y (n + 1)) + d (y (n + 1)) q) (3 • c) := by
      have h3 : (3 : ℕ) • c = 2 • c + c := by rw [succ_nsmul]
      rw [h3]
      exact coneLL.add hP hll1 hll2
    exact coneLL.trans_le hP htri1 hadd3

/-- Under the standing cone hypotheses, condition `(C)` for a comparison function `φ`,
`Set.range f ⊆ Set.range g`, and completeness of either `Set.range f` or `Set.range g`, `f` and
`g` admit a unique point of coincidence. -/
theorem existsUnique_pointOfCoincidence_of_comparisonFun {R E X : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] [TopologicalSpace R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E} (hP : IsModuleCone R P)
    (hP_int : (interior P).Nonempty) (α : ℕ → R) (hα_unit : ∀ n, IsUnit (α n))
    (hα_pos : ∀ n, 0 ≤ α n) (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0)) [Nonempty X]
    {d : X → X → E} (hd : IsRMetric P d) {φ : E → E} (hφ : IsComparisonFun P φ) {f g : X → X}
    (hcontr : IsComparisonContraction P d φ f g) (hrange : Set.range f ⊆ Set.range g)
    (hcomp : IsCompleteRMetricSubset P d (Set.range f) ∨
      IsCompleteRMetricSubset P d (Set.range g)) :
    ∃! w : X, IsPointOfCoincidence f g w := by
  let x := picardSeq hrange
  let y := fun m ↦ f (x m)
  have hex : ∃ w : X, IsPointOfCoincidence f g w := by
    by_cases hstep : ∃ N : ℕ, y N = y (N + 1)
    · obtain ⟨N, hN⟩ := hstep
      have hcoin : IsCoincidencePoint f g (x (N + 1)) := by
        rw [isCoincidencePoint_iff, g_picardSeq_succ hrange N]
        exact hN.symm
      exact ⟨f (x (N + 1)), hcoin.isPointOfCoincidence⟩
    · push Not at hstep
      have hcauchy : IsCauchyCone P d y := comparison_isCauchy hP hd hφ hcontr hrange hstep
      have hlim : ∃ q ∈ Set.range g, TendstoCone P d y q := by
        rcases hcomp with hf | hg
        · obtain ⟨q, hqf, hql⟩ := hf.exists_tendsto (fun n ↦ ⟨x n, rfl⟩) hcauchy
          exact ⟨q, hrange hqf, hql⟩
        · exact hg.exists_tendsto
            (fun n ↦ ⟨x (n + 1), by dsimp only [x, y]; exact g_picardSeq_succ hrange n⟩)
            hcauchy
      obtain ⟨q, ⟨p, rfl⟩, hql⟩ := hlim
      have hd0 : d (f p) (g p) = 0 :=
        comparison_limit_eq_fp hP hP_int α hα_unit hα_pos hα_lim hd hφ hcontr hrange hql
      have hcoin : IsCoincidencePoint f g p :=
        isCoincidencePoint_iff.mpr ((hd.eq_zero_iff (f p) (g p)).mp hd0)
      exact ⟨f p, hcoin.isPointOfCoincidence⟩
  obtain ⟨w, hw⟩ := hex
  exact ⟨w, hw, fun w' hw' ↦ comparison_pointOfCoincidence_unique hP hd hφ hcontr hw' hw⟩

/-- Under the hypotheses of `existsUnique_pointOfCoincidence_of_comparisonFun` together with
`WeaklyCompatible f g`, `f` and `g` admit a unique common fixed point. -/
theorem existsUnique_commonFixedPt_of_comparisonFun {R E X : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] [TopologicalSpace R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E} (hP : IsModuleCone R P)
    (hP_int : (interior P).Nonempty) (α : ℕ → R) (hα_unit : ∀ n, IsUnit (α n))
    (hα_pos : ∀ n, 0 ≤ α n) (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0)) [Nonempty X]
    {d : X → X → E} (hd : IsRMetric P d) {φ : E → E} (hφ : IsComparisonFun P φ) {f g : X → X}
    (hcontr : IsComparisonContraction P d φ f g) (hrange : Set.range f ⊆ Set.range g)
    (hcomp : IsCompleteRMetricSubset P d (Set.range f) ∨
      IsCompleteRMetricSubset P d (Set.range g))
    (hwc : WeaklyCompatible f g) : ∃! w : X, f w = w ∧ g w = w :=
  hwc.existsUnique_commonFixedPt_of_existsUnique_pointOfCoincidence
    (existsUnique_pointOfCoincidence_of_comparisonFun hP hP_int α hα_unit hα_pos hα_lim hd hφ
      hcontr hrange hcomp)

end ComparisonFun

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

section MatrixWitnesses

open scoped PaperLib.MatrixEntrywiseOrder

/-- Joint non-vacuity witness on `Fin 2`: with positive metric matrix
`A = Matrix.of (fun _ _ ↦ 1)`, contraction matrix `K = (1 / 2) • 1`, and maps
`f x = (1 / 4) • x` and `g x = (1 / 2) • x`, all hypotheses of both
`existsUnique_commonFixedPt_of_coneContraction` and `existsUnique_commonFixedPt_of_comparisonFun`
hold simultaneously, with unique common fixed point `0`. -/
theorem exists_commonFixedPt_matrix_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    let K : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ (1 / 4 : ℝ) • x
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ (1 / 2 : ℝ) • x
    let d := matrixRMetricDist A
    let φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t ↦ K • t
    IsModuleCone (Matrix (Fin 2) (Fin 2) ℝ) (nonnegConePi (Fin 2)) ∧
      (interior (nonnegConePi (Fin 2))).Nonempty ∧
      (∃ α : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ k, IsUnit (α k)) ∧ (∀ k, 0 ≤ α k) ∧ Filter.Tendsto α Filter.atTop (nhds 0)) ∧
      IsRMetric (nonnegConePi (Fin 2)) d ∧
      Set.range f ⊆ Set.range g ∧
      IsCompleteRMetricSubset (nonnegConePi (Fin 2)) d (Set.range f) ∧
      IsCompleteRMetricSubset (nonnegConePi (Fin 2)) d (Set.range g) ∧
      IsGeomSeriesRingElem K ∧
      (∀ x y, coneLE (nonnegConePi (Fin 2)) (d (f x) (f y)) (K • d (g x) (g y))) ∧
      IsComparisonFun (nonnegConePi (Fin 2)) φ ∧
      IsComparisonContraction (nonnegConePi (Fin 2)) d φ f g ∧
      WeaklyCompatible f g ∧
      (∃! w : Fin 2 → ℝ, f w = w ∧ g w = w) ∧
      (∀ w : Fin 2 → ℝ, (f w = w ∧ g w = w) ↔ w = 0) := by
  intro A K f g d φ
  have hP : IsModuleCone (Matrix (Fin 2) (Fin 2) ℝ) (nonnegConePi (Fin 2)) :=
    isModuleCone_nonnegConePi
  have hP_int : (interior (nonnegConePi (Fin 2))).Nonempty :=
    nonempty_interior_nonnegConePi
  obtain ⟨α, hα_prop, hα_lim⟩ := exists_posUnitSeq_matrix (n := Fin 2)
  have hα_unit : ∀ k, IsUnit (α k) := fun k ↦ (hα_prop k).1
  have hα_pos : ∀ k, 0 ≤ α k := fun k ↦ (hα_prop k).2.le
  have hd : IsRMetric (nonnegConePi (Fin 2)) d :=
    isRMetric_matrixRMetricDist_of_pos fun _ _ ↦ zero_lt_one
  have hcomp_all : IsCompleteRMetric (nonnegConePi (Fin 2)) d :=
    isCompleteRMetric_matrixRMetricDist_of_pos fun _ _ ↦ zero_lt_one
  have hrange_f : Set.range f = Set.univ := by
    ext y
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨(4 : ℝ) • y, by dsimp [f]; simp [smul_smul]⟩⟩
  have hrange_g : Set.range g = Set.univ := by
    ext y
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨(2 : ℝ) • y, by dsimp [g]; simp [smul_smul]⟩⟩
  have hrange : Set.range f ⊆ Set.range g := by rw [hrange_f, hrange_g]
  have hcomp_f : IsCompleteRMetricSubset (nonnegConePi (Fin 2)) d (Set.range f) := by
    rw [hrange_f]
    exact isCompleteRMetricSubset_univ hcomp_all
  have hcomp_g : IsCompleteRMetricSubset (nonnegConePi (Fin 2)) d (Set.range g) := by
    rw [hrange_g]
    exact isCompleteRMetricSubset_univ hcomp_all
  have hK : IsGeomSeriesRingElem K := isGeomSeriesRingElem_half_one_fin_two
  have hcontr_k : ∀ x y, coneLE (nonnegConePi (Fin 2)) (d (f x) (f y)) (K • d (g x) (g y)) := by
    intro x y
    have heq : d (f x) (f y) = K • d (g x) (g y) := by
      ext i
      have hK_smul : (K • d (g x) (g y)) i = (1 / 2 : ℝ) * d (g x) (g y) i := by
        rw [Matrix.smul_eq_mulVec]
        simp only [K, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [hK_smul]
      simp only [d, matrixRMetricDist_apply, A, Matrix.of_apply, one_mul, f, g, Pi.smul_apply,
        smul_eq_mul, ← mul_sub, abs_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h14 : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
      have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
      rw [h14, h12]
      ring
    rw [heq]
    exact coneLE_refl hP _
  have hnn : 0 ≤ 1 - K := by
    rw [Matrix.entrywise_le_iff]
    intro i j
    by_cases hij : i = j
    · simp only [K, hij, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        mul_one]
      norm_num
    · simp [K, hij]
  have hφ : IsComparisonFun (nonnegConePi (Fin 2)) φ :=
    isComparisonFun_smul_of_isGeomSeriesRingElem hP hK hnn
  have hcontr_φ : IsComparisonContraction (nonnegConePi (Fin 2)) d φ f g := by
    rw [isComparisonContraction_iff]
    intro x y
    exact ⟨d (g x) (g y), Set.mem_insert _ _, hcontr_k x y⟩
  have hwc : WeaklyCompatible f g := by
    rw [weaklyCompatible_iff]
    intro x _
    dsimp only [f, g]
    rw [smul_comm]
  have huniq₁ : ∃! w : Fin 2 → ℝ, f w = w ∧ g w = w :=
    existsUnique_commonFixedPt_of_coneContraction hP hP_int α hα_unit hα_pos hα_lim hd hrange
      hcomp_g hK hcontr_k hwc
  have huniq₂ : ∃! w : Fin 2 → ℝ, f w = w ∧ g w = w :=
    existsUnique_commonFixedPt_of_comparisonFun hP hP_int α hα_unit hα_pos hα_lim hd hφ hcontr_φ
      hrange (Or.inl hcomp_f) hwc
  have hfix0 : f 0 = 0 ∧ g 0 = 0 := ⟨smul_zero _, smul_zero _⟩
  have hchar : ∀ w : Fin 2 → ℝ, (f w = w ∧ g w = w) ↔ w = 0 := by
    intro w
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hfix0⟩
    obtain ⟨u, _, hu_uniq⟩ := huniq₂
    exact (hu_uniq w hw).trans (hu_uniq 0 hfix0).symm
  exact ⟨hP, hP_int, ⟨α, hα_unit, hα_pos, hα_lim⟩, hd, hrange, hcomp_f, hcomp_g, hK, hcontr_k,
    hφ, hcontr_φ, hwc, huniq₁, hchar⟩

/-- Sharpness witness for the spectral-radius condition `ρ(A) < 1`: the translation
`f x = x + fun _ ↦ 1` on `(Fin 2 → ℝ, matrixRMetricDist A)` satisfies the contraction inequality
with multiplier `1 : Matrix (Fin 2) (Fin 2) ℝ` yet has no fixed point. -/
theorem not_exists_fixedPt_translation_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    let d := matrixRMetricDist A
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ x + fun _ ↦ (1 : ℝ)
    IsRMetric (nonnegConePi (Fin 2)) d ∧
      IsCompleteRMetric (nonnegConePi (Fin 2)) d ∧
      0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ IsGeomSeriesRingElem (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ x y : Fin 2 → ℝ,
        coneLE (nonnegConePi (Fin 2)) (d (f x) (f y)) ((1 : Matrix (Fin 2) (Fin 2) ℝ) • d x y)) ∧
      (∀ x : Fin 2 → ℝ, f x ≠ x) := by
  intro A d f
  have hP : IsModuleCone (Matrix (Fin 2) (Fin 2) ℝ) (nonnegConePi (Fin 2)) :=
    isModuleCone_nonnegConePi
  refine ⟨isRMetric_matrixRMetricDist_of_pos fun _ _ ↦ zero_lt_one,
    isCompleteRMetric_matrixRMetricDist_of_pos fun _ _ ↦ zero_lt_one,
    zero_le_one, not_isGeomSeriesRingElem_one_fin_two, fun x y ↦ ?_, fun x hfx ↦ ?_⟩
  · have heq : d (f x) (f y) = (1 : Matrix (Fin 2) (Fin 2) ℝ) • d x y := by
      rw [one_smul]
      ext i
      simp only [d, matrixRMetricDist_apply, A, Matrix.of_apply, one_mul, f, Pi.add_apply,
        add_sub_add_right_eq_sub]
    rw [heq]
    exact coneLE_refl hP _
  · have h0 := congr_fun hfx 0
    simp only [f, Pi.add_apply] at h0
    linarith

end MatrixWitnesses

/-- Sharpness witness for weak compatibility: `f _ = 0` and `g x = x + 1` on `(ℝ, dist)` satisfy
the `1 / 2`-contraction inequality and `Set.range f ⊆ Set.range g`, have `0` as their unique
point of coincidence, fail `WeaklyCompatible f g`, and share no common fixed point. -/
theorem exists_unique_pointOfCoincidence_no_commonFixedPt_not_weaklyCompatible :
    let f : ℝ → ℝ := fun _ ↦ (0 : ℝ)
    let g : ℝ → ℝ := fun x ↦ x + 1
    IsRMetric (Set.Ici (0 : ℝ)) (dist : ℝ → ℝ → ℝ) ∧
      Set.range f ⊆ Set.range g ∧
      IsCompleteRMetricSubset (Set.Ici (0 : ℝ)) (dist : ℝ → ℝ → ℝ) (Set.range g) ∧
      IsGeomSeriesRingElem (1 / 2 : ℝ) ∧
      (∀ x y : ℝ, coneLE (Set.Ici (0 : ℝ)) (dist (f x) (f y)) ((1 / 2 : ℝ) • dist (g x) (g y))) ∧
      (∃! w : ℝ, IsPointOfCoincidence f g w) ∧
      IsPointOfCoincidence f g 0 ∧
      ¬ WeaklyCompatible f g ∧
      ¬ ∃ w : ℝ, f w = w ∧ g w = w := by
  intro f g
  have hrange_g : Set.range g = Set.univ := by
    ext y
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨y - 1, by dsimp [g]; ring⟩⟩
  have hcomp : IsCompleteRMetricSubset (Set.Ici (0 : ℝ)) (dist : ℝ → ℝ → ℝ) (Set.range g) := by
    rw [hrange_g]
    exact isCompleteRMetricSubset_univ (isCompleteRMetric_dist_iff.mpr inferInstance)
  have hpt0 : IsPointOfCoincidence f g 0 := by
    rw [isPointOfCoincidence_iff]
    exact ⟨-1, by dsimp [f, g]; norm_num, rfl⟩
  have huniq : ∃! w : ℝ, IsPointOfCoincidence f g w := by
    refine ⟨0, hpt0, fun w hw ↦ ?_⟩
    obtain ⟨x, _, rfl⟩ := hw.exists_coincidence
    rfl
  refine ⟨isRMetric_dist, fun _ _ ↦ hrange_g ▸ Set.mem_univ _, hcomp,
    isGeomSeriesRingElem_half_real, fun x y ↦ ?_, huniq, hpt0, fun hwc ↦ ?_, ?_⟩
  · rw [coneLE_Ici_real_iff]
    simp only [f, dist_self, smul_eq_mul]
    positivity
  · have h := hwc.apply_eq (x := (-1 : ℝ)) (by dsimp [f, g]; norm_num)
    dsimp [f, g] at h
    norm_num at h
  · rintro ⟨w, -, hgw⟩
    dsimp [g] at hgw
    linarith

end Witnesses

end PaperLib.ModuleMetric
