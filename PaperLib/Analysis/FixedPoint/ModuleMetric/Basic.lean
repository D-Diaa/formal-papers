module

public import PaperLib.Analysis.FixedPoint.ModuleMetric.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Cone Interior Calculus, Ordinary Metric Bridges, and Geometric-Series Ring Elements

This module develops the interior and order calculus for ordered-module cones, bridges ordinary
(pseudo-)metric spaces with cone-valued $\mathbb{R}$-metric spaces, proves uniqueness of cone limits
and the cone-Cauchy property of convergent sequences, and establishes the algebraic and topological
properties of geometric-series ring elements together with real-line witnesses.

## Main results

* `PaperLib.ModuleMetric.isRMetric_dist`, `PaperLib.ModuleMetric.tendstoCone_dist_iff`,
  `PaperLib.ModuleMetric.isCauchyCone_dist_iff`,
  `PaperLib.ModuleMetric.isCompleteRMetric_dist_iff`: ordinary metric spaces as
  $\mathbb{R}$-metric spaces with cone `[0, ∞)`, bridging cone convergence, cone Cauchyness, and
  cone completeness with their standard metric counterparts.
* `PaperLib.ModuleMetric.interior_cone_add_mem`, `PaperLib.ModuleMetric.interior_cone_smul_mem`,
  `PaperLib.ModuleMetric.coneLL.trans_le`, `PaperLib.ModuleMetric.coneLL.le_trans`,
  `PaperLib.ModuleMetric.coneLL.trans`, `PaperLib.ModuleMetric.coneLL.add_le`,
  `PaperLib.ModuleMetric.coneLL.le_add`, `PaperLib.ModuleMetric.coneLL.add`,
  `PaperLib.ModuleMetric.eventually_coneLL_of_tendsto_zero`,
  `PaperLib.ModuleMetric.eq_zero_of_forall_coneLL_nsmul`,
  `PaperLib.ModuleMetric.eq_zero_of_forall_coneLL`,
  `PaperLib.ModuleMetric.coneLE_of_forall_coneLL_add`: interior cone addition/scaling, mixed
  cone-order transitivity and additivity, and sequential zero/order criteria.
* `PaperLib.ModuleMetric.TendstoCone.unique`, `PaperLib.ModuleMetric.IsCauchyCone.of_tendstoCone`:
  uniqueness of cone limits and cone Cauchyness of cone-convergent sequences.
* `PaperLib.ModuleMetric.IsGeomSeriesRingElem.t2Space`,
  `PaperLib.ModuleMetric.IsGeomSeriesRingElem.tendsto_pow_zero`,
  `PaperLib.ModuleMetric.IsGeomSeriesRingElem.tendsto_sub_partialSums`,
  `PaperLib.ModuleMetric.IsGeomSeriesRingElem.mul_eq_one_of_tendsto`,
  `PaperLib.ModuleMetric.IsGeomSeriesRingElem.isUnit_one_sub`: Hausdorffness of `R`, `k ^ n → 0`,
  uniform tail convergence of geometric partial sums, and invertibility of `1 - k` with inverse
  equal to the geometric series limit.
* `PaperLib.ModuleMetric.isGeomSeriesRingElem_half_real`,
  `PaperLib.ModuleMetric.not_isGeomSeriesRingElem_one_real`,
  `PaperLib.ModuleMetric.not_isGeomSeriesRingElem_neg_half_real`: non-vacuity and sharpness
  witnesses on `ℝ`.

## References

* Long-Guang Huang and Xian Zhang, *Cone metric spaces and fixed point theorems of contractive
  mappings*, J. Math. Anal. Appl. **332** (2006), 1468–1476, `doi:10.1016/j.jmaa.2005.03.087`.
* Sh. Rezapour and R. Hamlbarani, *Some notes on the paper "Cone metric spaces and fixed point
  theorems of contractive mappings"*, J. Math. Anal. Appl. **345** (2008), 719–724,
  `doi:10.1016/j.jmaa.2008.04.049`.
* Hao Liu and Shaoyuan Xu, *Cone metric spaces with Banach algebras and fixed point theorems of
  generalized Lipschitz mappings*, Fixed Point Theory Appl. **2013**, 320,
  `doi:10.1186/1687-1812-2013-320`.
* Kazimierz Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University
  Press, 1990, `doi:10.1017/cbo9780511526152`.
* Andrzej Granas and James Dugundji, *Fixed Point Theory*, Springer, 2003,
  `doi:10.1007/978-0-387-21593-8`.
-/

public section

namespace PaperLib.ModuleMetric

/-! ### 1. Ordinary metric spaces as `ℝ`-metric spaces (`sec:fp-mm-basic-real`) -/

section RealMetricBridge

/-- Characterization of `coneLE (Set.Ici (0 : ℝ)) a b` as the standard inequality `a ≤ b`. -/
theorem coneLE_Ici_real_iff {a b : ℝ} : coneLE (Set.Ici (0 : ℝ)) a b ↔ a ≤ b := by
  rw [coneLE_iff, Set.mem_Ici, sub_nonneg]

/-- Characterization of `coneLL (Set.Ici (0 : ℝ)) a b` as the strict inequality `a < b`. -/
theorem coneLL_Ici_real_iff {a b : ℝ} : coneLL (Set.Ici (0 : ℝ)) a b ↔ a < b := by
  rw [coneLL_iff, interior_Ici, Set.mem_Ioi, sub_pos]

/-- Every ordinary metric space `(X, dist)` is an `ℝ`-metric space with respect to the
nonnegative cone `Set.Ici (0 : ℝ)`. -/
theorem isRMetric_dist {X : Type*} [MetricSpace X] :
    IsRMetric (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) := by
  rw [isRMetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ dist_eq_zero, fun x y ↦ dist_comm x y, fun x y z ↦ ?_⟩
  · exact coneLE_Ici_real_iff.mpr dist_nonneg
  · exact coneLE_Ici_real_iff.mpr (dist_triangle x y z)

/-- Cone convergence in `(X, dist)` with respect to `Set.Ici (0 : ℝ)` coincides with standard
metric convergence `Filter.Tendsto x Filter.atTop (nhds l)`. -/
theorem tendstoCone_dist_iff {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {l : X} :
    TendstoCone (Set.Ici (0 : ℝ)) dist x l ↔ Filter.Tendsto x Filter.atTop (nhds l) := by
  rw [tendstoCone_iff, Metric.tendsto_atTop]
  simp only [interior_Ici, Set.mem_Ioi, coneLL_Ici_real_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h c hc ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun n hn ↦ hN n (Nat.lt_of_succ_le hn)⟩
  · obtain ⟨N, hN⟩ := h c hc
    exact ⟨N, fun n hn ↦ hN n hn.le⟩

/-- Cone Cauchyness in `(X, dist)` with respect to `Set.Ici (0 : ℝ)` coincides with `CauchySeq`. -/
theorem isCauchyCone_dist_iff {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} :
    IsCauchyCone (Set.Ici (0 : ℝ)) dist x ↔ CauchySeq x := by
  rw [isCauchyCone_iff, Metric.cauchySeq_iff]
  simp only [interior_Ici, Set.mem_Ioi, coneLL_Ici_real_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h c hc ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun m hm n hn ↦ hN m n (Nat.lt_of_succ_le hm) (Nat.lt_of_succ_le hn)⟩
  · obtain ⟨N, hN⟩ := h c hc
    exact ⟨N, fun m n hm hn ↦ hN m hm.le n hn.le⟩

/-- Completeness of `(X, dist)` as an `ℝ`-metric space with respect to `Set.Ici (0 : ℝ)` coincides
with `CompleteSpace X`. -/
theorem isCompleteRMetric_dist_iff {X : Type*} [PseudoMetricSpace X] :
    IsCompleteRMetric (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) ↔ CompleteSpace X := by
  rw [isCompleteRMetric_iff]
  simp only [isCauchyCone_dist_iff, tendstoCone_dist_iff]
  exact ⟨Metric.complete_of_cauchySeq_tendsto, fun hComp _ hx ↦
    @cauchySeq_tendsto_of_complete X ℕ _ _ hComp _ hx⟩

end RealMetricBridge

/-! ### 2. Cone interior and order calculus (`sec:fp-mm-basic-cone`) -/

section ConeCalculus

private lemma interior_add_mem_of_add_mem {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {P : Set E} (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    {u v : E} (hu : u ∈ interior P) (hv : v ∈ P) : u + v ∈ interior P := by
  let S : Set E := (fun x ↦ x + v) '' interior P
  have hS_open : IsOpen S := (Homeomorph.addRight v).isOpenMap _ isOpen_interior
  have hS_sub : S ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact hadd x (interior_subset hx) v hv
  exact interior_maximal hS_sub hS_open ⟨u, hu, rfl⟩

/-- Adding a cone element on the right preserves `interior P`. -/
theorem interior_cone_add_mem_left {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {P : Set E} (hP : IsModuleCone R P) {u v : E} (hu : u ∈ interior P) (hv : v ∈ P) :
    u + v ∈ interior P :=
  interior_add_mem_of_add_mem (fun _ hx _ hy ↦ hP.add_mem hx hy) hu hv

/-- Adding a cone element on the left preserves `interior P`. -/
theorem interior_cone_add_mem_right {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {P : Set E} (hP : IsModuleCone R P) {u v : E} (hu : u ∈ P) (hv : v ∈ interior P) :
    u + v ∈ interior P := by
  rw [add_comm]
  exact interior_cone_add_mem_left hP hv hu

/-- The interior `interior P` of an ordered-module cone is closed under addition. -/
theorem interior_cone_add_mem {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {P : Set E} (hP : IsModuleCone R P) {u v : E}
    (hu : u ∈ interior P) (hv : v ∈ interior P) : u + v ∈ interior P :=
  interior_cone_add_mem_left hP hu (interior_subset hv)

/-- Scaling by a nonnegative unit preserves `interior P`. -/
theorem interior_cone_smul_mem {R E : Type*} [Ring R] [PartialOrder R] [AddCommGroup E]
    [Module R E] [TopologicalSpace E] [ContinuousConstSMul R E] {P : Set E}
    (hP : IsModuleCone R P) {lam : R} (hlam_unit : IsUnit lam) (hlam_nn : 0 ≤ lam)
    {c : E} (hc : c ∈ interior P) : lam • c ∈ interior P := by
  let u : Rˣ := hlam_unit.unit
  have hu : (u : R) = lam := hlam_unit.unit_spec
  let e : E ≃ₜ E :=
    { toFun := fun x ↦ lam • x
      invFun := fun x ↦ (↑u⁻¹ : R) • x
      left_inv := fun x ↦ by
        dsimp only
        rw [← hu, smul_smul, Units.inv_mul, one_smul]
      right_inv := fun x ↦ by
        dsimp only
        rw [← hu, smul_smul, Units.mul_inv, one_smul]
      continuous_toFun := continuous_const_smul lam
      continuous_invFun := continuous_const_smul (↑u⁻¹ : R) }
  have himg_open : IsOpen (e '' interior P) := e.isOpenMap _ isOpen_interior
  have himg_sub : e '' interior P ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact hP.smul_mem hlam_nn (interior_subset hx)
  exact interior_maximal himg_sub himg_open ⟨c, hc, rfl⟩

/-- Addition of two `coneLE P` inequalities. -/
theorem coneLE_add {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R] [AddCommGroup E]
    [Module R E] [TopologicalSpace E] {P : Set E} (hP : IsModuleCone R P) {u₁ v₁ u₂ v₂ : E}
    (h₁ : coneLE P u₁ v₁) (h₂ : coneLE P u₂ v₂) : coneLE P (u₁ + u₂) (v₁ + v₂) := by
  rw [coneLE_iff] at h₁ h₂ ⊢
  have hmem := hP.add_mem h₁ h₂
  simpa [add_sub_add_comm] using hmem

/-- Left translation invariance of `coneLL P`. -/
theorem coneLL_add_iff_left {E : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (z x y : E) : coneLL P (z + x) (z + y) ↔ coneLL P x y := by
  simp only [coneLL_iff, add_sub_add_left_eq_sub]

/-- Right translation invariance of `coneLL P`. -/
theorem coneLL_add_iff_right {E : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (x y z : E) : coneLL P (x + z) (y + z) ↔ coneLL P x y := by
  simp only [coneLL_iff, add_sub_add_right_eq_sub]

/-- Multiplication by a nonnegative unit preserves `coneLL P`. -/
theorem coneLL_smul {R E : Type*} [Ring R] [PartialOrder R] [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [ContinuousConstSMul R E] {P : Set E} (hP : IsModuleCone R P)
    {lam : R} (hlam_unit : IsUnit lam) (hlam_nn : 0 ≤ lam) {x y : E} (hxy : coneLL P x y) :
    coneLL P (lam • x) (lam • y) := by
  rw [coneLL_iff, ← smul_sub]
  exact interior_cone_smul_mem hP hlam_unit hlam_nn (coneLL_iff.mp hxy)

/-- Mixed transitivity: `u ≤_P v` and `v ≪_P w` imply `u ≪_P w`. -/
theorem coneLL.trans_le {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {P : Set E} (hP : IsModuleCone R P) {u v w : E}
    (huv : coneLE P u v) (hvw : coneLL P v w) : coneLL P u w := by
  rw [coneLL_iff] at hvw ⊢
  rw [coneLE_iff] at huv
  simpa [sub_add_sub_cancel] using interior_cone_add_mem_left hP hvw huv

/-- Mixed transitivity: `u ≪_P v` and `v ≤_P w` imply `u ≪_P w`. -/
theorem coneLL.le_trans {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {P : Set E} (hP : IsModuleCone R P) {u v w : E}
    (huv : coneLL P u v) (hvw : coneLE P v w) : coneLL P u w := by
  rw [coneLL_iff] at huv ⊢
  rw [coneLE_iff] at hvw
  simpa [sub_add_sub_cancel] using interior_cone_add_mem_right hP hvw huv

/-- Transitivity of `coneLL P`. -/
theorem coneLL.trans {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {P : Set E} (hP : IsModuleCone R P) {u v w : E}
    (huv : coneLL P u v) (hvw : coneLL P v w) : coneLL P u w :=
  coneLL.le_trans hP huv (coneLE_of_coneLL hvw)

/-- Adding `coneLL P` and `coneLE P` yields `coneLL P`. -/
theorem coneLL.add_le {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {P : Set E} (hP : IsModuleCone R P) {u₁ v₁ u₂ v₂ : E}
    (h₁ : coneLL P u₁ v₁) (h₂ : coneLE P u₂ v₂) : coneLL P (u₁ + u₂) (v₁ + v₂) := by
  rw [coneLL_iff] at h₁ ⊢
  rw [coneLE_iff] at h₂
  simpa [add_sub_add_comm] using interior_cone_add_mem_left hP h₁ h₂

/-- Adding `coneLE P` and `coneLL P` yields `coneLL P`. -/
theorem coneLL.le_add {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {P : Set E} (hP : IsModuleCone R P) {u₁ v₁ u₂ v₂ : E}
    (h₁ : coneLE P u₁ v₁) (h₂ : coneLL P u₂ v₂) : coneLL P (u₁ + u₂) (v₁ + v₂) := by
  rw [coneLL_iff] at h₂ ⊢
  rw [coneLE_iff] at h₁
  simpa [add_sub_add_comm] using interior_cone_add_mem_right hP h₁ h₂

/-- Adding two `coneLL P` inequalities yields `coneLL P`. -/
theorem coneLL.add {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {P : Set E} (hP : IsModuleCone R P) {u₁ v₁ u₂ v₂ : E}
    (h₁ : coneLL P u₁ v₁) (h₂ : coneLL P u₂ v₂) : coneLL P (u₁ + u₂) (v₁ + v₂) :=
  coneLL.add_le hP h₁ (coneLE_of_coneLL h₂)

/-- If `c ∈ interior P` and `a n → 0` in `E`, then eventually `coneLL P (a n) c`. -/
theorem eventually_coneLL_of_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {P : Set E} {c : E} (hc : c ∈ interior P) {a : ℕ → E}
    (ha : Filter.Tendsto a Filter.atTop (nhds 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, coneLL P (a n) c := by
  have hsub : Filter.Tendsto (fun n ↦ c - a n) Filter.atTop (nhds c) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ha
  have hev : ∀ᶠ n in Filter.atTop, c - a n ∈ interior P :=
    hsub.eventually (isOpen_interior.mem_nhds hc)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨n₀, fun n hn ↦ coneLL_iff.mpr (hn₀ n hn)⟩

/-- If `coneLE P 0 u` and `coneLL P u (k • c)` for every `c ∈ interior P` under a scaling
sequence `α n → 0` of nonnegative units, then `u = 0`. -/
theorem eq_zero_of_forall_coneLL_nsmul {R E : Type*} [Ring R] [PartialOrder R]
    [TopologicalSpace R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E} (hP : IsModuleCone R P)
    (hP_int : (interior P).Nonempty) (α : ℕ → R) (hα_unit : ∀ n, IsUnit (α n))
    (hα_pos : ∀ n, 0 ≤ α n) (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0))
    {k : ℕ} {u : E} (hu : coneLE P 0 u) (hll : ∀ c ∈ interior P, coneLL P u (k • c)) :
    u = 0 := by
  obtain ⟨c₀, hc₀⟩ := hP_int
  have hmem : ∀ n : ℕ, k • (α n • c₀) - u ∈ P := fun n ↦
    coneLE_of_coneLL (hll (α n • c₀) (interior_cone_smul_mem hP (hα_unit n) (hα_pos n) hc₀))
  have hsmul : Filter.Tendsto (fun n : ℕ ↦ α n • c₀) Filter.atTop (nhds 0) := by
    simpa only [zero_smul] using hα_lim.smul (tendsto_const_nhds (x := c₀))
  have hnsmul : Filter.Tendsto (fun n : ℕ ↦ k • (α n • c₀) - u) Filter.atTop (nhds (-u)) := by
    simpa only [nsmul_zero, zero_sub] using (hsmul.nsmul k).sub tendsto_const_nhds
  have hneg : -u ∈ P := hP.isClosed.mem_of_tendsto hnsmul (Filter.Eventually.of_forall hmem)
  exact hP.eq_zero_of_mem_of_neg_mem (coneLE_zero_iff.mp hu) hneg

/-- If `coneLE P 0 u` and `coneLL P u c` for every `c ∈ interior P` under a scaling sequence
`α n → 0` of nonnegative units, then `u = 0`. -/
theorem eq_zero_of_forall_coneLL {R E : Type*} [Ring R] [PartialOrder R] [TopologicalSpace R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul R E] {P : Set E} (hP : IsModuleCone R P) (hP_int : (interior P).Nonempty)
    (α : ℕ → R) (hα_unit : ∀ n, IsUnit (α n)) (hα_pos : ∀ n, 0 ≤ α n)
    (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0)) {u : E} (hu : coneLE P 0 u)
    (hll : ∀ c ∈ interior P, coneLL P u c) : u = 0 :=
  eq_zero_of_forall_coneLL_nsmul hP hP_int α hα_unit hα_pos hα_lim hu (k := 1) fun c hc ↦ by
    simpa only [one_nsmul] using hll c hc

/-- If `coneLE P a (b + c)` holds for every `c ∈ interior P` under a scaling sequence `α n → 0`
of nonnegative units, then `coneLE P a b`. -/
theorem coneLE_of_forall_coneLL_add {R E : Type*} [Ring R] [PartialOrder R] [TopologicalSpace R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul R E] {P : Set E} (hP : IsModuleCone R P) (hP_int : (interior P).Nonempty)
    (α : ℕ → R) (hα_unit : ∀ n, IsUnit (α n)) (hα_pos : ∀ n, 0 ≤ α n)
    (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0)) {a b : E}
    (h : ∀ c ∈ interior P, coneLE P a (b + c)) : coneLE P a b := by
  obtain ⟨c₀, hc₀⟩ := hP_int
  have hmem : ∀ n : ℕ, (b + α n • c₀) - a ∈ P := fun n ↦
    coneLE_iff.mp (h (α n • c₀) (interior_cone_smul_mem hP (hα_unit n) (hα_pos n) hc₀))
  have hsmul : Filter.Tendsto (fun n : ℕ ↦ α n • c₀) Filter.atTop (nhds 0) := by
    simpa only [zero_smul] using hα_lim.smul (tendsto_const_nhds (x := c₀))
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (b + α n • c₀) - a) Filter.atTop (nhds (b - a)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hsmul).sub tendsto_const_nhds
  exact coneLE_iff.mpr (hP.isClosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem))

/-- Uniqueness of cone limits in an `R`-metric space under the cone interior scaling assumption. -/
theorem TendstoCone.unique {R E X : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [TopologicalSpace R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E} (hP : IsModuleCone R P)
    (hP_int : (interior P).Nonempty) (α : ℕ → R) (hα_unit : ∀ n, IsUnit (α n))
    (hα_pos : ∀ n, 0 ≤ α n) (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0))
    {d : X → X → E} (hd : IsRMetric P d) {x : ℕ → X} {l₁ l₂ : X}
    (hx₁ : TendstoCone P d x l₁) (hx₂ : TendstoCone P d x l₂) : l₁ = l₂ := by
  have hd0 : d l₁ l₂ = 0 := by
    refine eq_zero_of_forall_coneLL_nsmul hP hP_int α hα_unit hα_pos hα_lim (hd.nonneg l₁ l₂)
      (k := 2) fun c hc ↦ ?_
    obtain ⟨N₁, hN₁⟩ := hx₁.coneLL hc
    obtain ⟨N₂, hN₂⟩ := hx₂.coneLL hc
    let n : ℕ := max N₁ N₂ + 1
    have hn₁ : N₁ < n := Nat.lt_succ_of_le (le_max_left N₁ N₂)
    have hn₂ : N₂ < n := Nat.lt_succ_of_le (le_max_right N₁ N₂)
    have htri : coneLE P (d l₁ l₂) (d (x n) l₁ + d (x n) l₂) := by
      simpa only [hd.symm (x n) l₁] using hd.triangle l₁ (x n) l₂
    have hadd : ModuleMetric.coneLL P (d (x n) l₁ + d (x n) l₂) (2 • c) := by
      simpa only [two_nsmul] using ModuleMetric.coneLL.add hP (hN₁ n hn₁) (hN₂ n hn₂)
    exact ModuleMetric.coneLL.trans_le hP htri hadd
  exact (hd.eq_zero_iff l₁ l₂).mp hd0

/-- Every cone-convergent sequence in an `R`-metric space is cone-Cauchy under the cone interior
scaling assumption. -/
theorem IsCauchyCone.of_tendstoCone {R E X : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [TopologicalSpace R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul R E] {P : Set E} (hP : IsModuleCone R P)
    (hP_int : (interior P).Nonempty) (α : ℕ → R) (hα_unit : ∀ n, IsUnit (α n))
    (hα_pos : ∀ n, 0 ≤ α n) (hα_lim : Filter.Tendsto α Filter.atTop (nhds 0))
    {d : X → X → E} (hd : IsRMetric P d) {x : ℕ → X} {l : X}
    (hx : TendstoCone P d x l) : IsCauchyCone P d x := by
  rw [isCauchyCone_iff]
  intro c hc
  obtain ⟨c₀, hc₀⟩ := hP_int
  have hsmul : Filter.Tendsto (fun n : ℕ ↦ α n • c₀) Filter.atTop (nhds 0) := by
    simpa only [zero_smul] using hα_lim.smul (tendsto_const_nhds (x := c₀))
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℕ) • (α n • c₀)) Filter.atTop (nhds 0) := by
    simpa only [nsmul_zero] using hsmul.nsmul 2
  obtain ⟨n₀, hn₀⟩ := eventually_coneLL_of_tendsto_zero hc h2
  let c' : E := α n₀ • c₀
  have hc' : c' ∈ interior P := interior_cone_smul_mem hP (hα_unit n₀) (hα_pos n₀) hc₀
  have hc'2 : ModuleMetric.coneLL P (c' + c') c := by
    simpa only [two_nsmul] using hn₀ n₀ le_rfl
  obtain ⟨N, hN⟩ := hx.coneLL hc'
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  have htri : coneLE P (d (x m) (x n)) (d (x m) l + d (x n) l) := by
    simpa only [hd.symm (x n) l] using hd.triangle (x m) l (x n)
  have hadd : ModuleMetric.coneLL P (d (x m) l + d (x n) l) (c' + c') :=
    ModuleMetric.coneLL.add hP (hN m hm) (hN n hn)
  exact ModuleMetric.coneLL.trans hP (ModuleMetric.coneLL.trans_le hP htri hadd) hc'2

end ConeCalculus

/-! ### 3. Properties of `IsGeomSeriesRingElem` and real-line witnesses (`sec:fp-mm-basic-geom`) -/

section GeomSeriesRing

/-- If `R` contains a geometric-series ring element, then `R` is Hausdorff. -/
theorem IsGeomSeriesRingElem.t2Space {R : Type*} [Ring R] [PartialOrder R] [TopologicalSpace R]
    [IsTopologicalAddGroup R] {k : R} (hk : IsGeomSeriesRingElem k) : T2Space R := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx0 ↦ ?_
  by_contra! hx_nhds
  obtain ⟨S, hS⟩ := hk.exists_tendsto
  have hSx : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), k ^ j)
      Filter.atTop (nhds (S + x)) := by
    rw [tendsto_nhds]
    intro W hWopen hSW
    have hV : {z : R | S + x + z ∈ W} ∈ nhds (0 : R) := by
      refine (continuous_const_add (S + x)).continuousAt.preimage_mem_nhds ?_
      simpa only [add_zero] using hWopen.mem_nhds hSW
    obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.mp
      (continuous_add.tendsto' (0, 0) 0 (add_zero 0) hV)
    have hneg_x : -x ∈ U₁ := neg_mem_nhds_zero R hU₁ |> hx_nhds _
    have hW₀ : {z : R | z - S ∈ U₂} ∈ nhds S := by
      refine (continuous_sub_right S).continuousAt.preimage_mem_nhds ?_
      simpa only [sub_self] using hU₂
    refine (hS.eventually hW₀).mono fun n hn ↦ ?_
    have hsum : -x + (∑ j ∈ Finset.range (n + 1), k ^ j - S) ∈ {z : R | S + x + z ∈ W} :=
      hU (Set.mk_mem_prod hneg_x hn)
    simpa only [Set.mem_ofPred_eq, add_assoc, add_neg_cancel_left, add_sub_cancel] using hsum
  have hEq : S = S + x := hk.tendsto_unique hS hSx
  exact hx0 (left_eq_add.mp hEq)

/-- For `k` in `IsGeomSeriesRingElem`, the powers `k ^ n` converge to `0` as `n → ∞`. -/
theorem IsGeomSeriesRingElem.tendsto_pow_zero {R : Type*} [Ring R] [PartialOrder R]
    [TopologicalSpace R] [IsTopologicalAddGroup R] {k : R} (hk : IsGeomSeriesRingElem k) :
    Filter.Tendsto (fun n : ℕ ↦ k ^ n) Filter.atTop (nhds 0) := by
  obtain ⟨S, hS⟩ := hk.exists_tendsto
  have hS1 : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1 + 1), k ^ j)
      Filter.atTop (nhds S) :=
    hS.comp (Filter.tendsto_add_atTop_nat 1)
  have hdiff : Filter.Tendsto (fun n : ℕ ↦ k ^ (n + 1)) Filter.atTop (nhds 0) := by
    have hsub := hS1.sub hS
    simpa only [Finset.sum_range_succ, add_sub_cancel_left, sub_self] using hsub
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hdiff

/-- Tail partial sums `∑ j ∈ Finset.Ico n m, k ^ j` enter any neighborhood of `0` uniformly for
`N ≤ n ≤ m`. -/
theorem IsGeomSeriesRingElem.tendsto_sub_partialSums {R : Type*} [Ring R] [PartialOrder R]
    [TopologicalSpace R] [IsTopologicalAddGroup R] {k : R} (hk : IsGeomSeriesRingElem k) :
    ∀ V ∈ nhds (0 : R), ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n ≤ m →
      (∑ j ∈ Finset.Ico n m, k ^ j) ∈ V := by
  obtain ⟨S, hS⟩ := hk.exists_tendsto
  have hT : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, k ^ j) Filter.atTop (nhds S) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hS
  intro V hV
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.mp
    (continuous_sub.tendsto' (S, S) 0 (sub_self S) hV)
  have hev : ∀ᶠ n in Filter.atTop, (∑ j ∈ Finset.range n, k ^ j) ∈ U₁ ∩ U₂ :=
    hT.eventually (Filter.inter_mem hU₁ hU₂)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun m n hn hnm ↦ ?_⟩
  rw [Finset.sum_Ico_eq_sub _ hnm]
  exact hU (Set.mk_mem_prod (hN m (hn.trans hnm)).1 (hN n hn).2)

/-- If `k` is a geometric-series ring element and its partial sums converge to `S`, then `S` is
a two-sided inverse of `1 - k`. -/
theorem IsGeomSeriesRingElem.mul_eq_one_of_tendsto {R : Type*} [Ring R] [PartialOrder R]
    [TopologicalSpace R] [IsTopologicalRing R] {k S : R} (hk : IsGeomSeriesRingElem k)
    (hS : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), k ^ j) Filter.atTop (nhds S)) :
    (1 - k) * S = 1 ∧ S * (1 - k) = 1 := by
  have ht2 : T2Space R := hk.t2Space
  have hpow : Filter.Tendsto (fun n : ℕ ↦ 1 - k ^ (n + 1)) Filter.atTop (nhds 1) := by
    have hpow1 := hk.tendsto_pow_zero.comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, sub_zero] using tendsto_const_nhds.sub hpow1
  have hl : Filter.Tendsto (fun n : ℕ ↦ 1 - k ^ (n + 1)) Filter.atTop (nhds ((1 - k) * S)) := by
    simpa only [mul_neg_geom_sum] using hS.const_mul (1 - k)
  have hr : Filter.Tendsto (fun n : ℕ ↦ 1 - k ^ (n + 1)) Filter.atTop (nhds (S * (1 - k))) := by
    simpa only [geom_sum_mul_neg] using hS.mul_const (1 - k)
  exact ⟨tendsto_nhds_unique hl hpow, tendsto_nhds_unique hr hpow⟩

/-- If `k` is a geometric-series ring element in a topological ring, then `1 - k` is a unit. -/
theorem IsGeomSeriesRingElem.isUnit_one_sub {R : Type*} [Ring R] [PartialOrder R]
    [TopologicalSpace R] [IsTopologicalRing R] {k : R} (hk : IsGeomSeriesRingElem k) :
    IsUnit (1 - k) := by
  obtain ⟨S, hS⟩ := hk.exists_tendsto
  obtain ⟨hl, hr⟩ := hk.mul_eq_one_of_tendsto hS
  exact ⟨⟨1 - k, S, hl, hr⟩, rfl⟩

/-- Any real number `r` with `0 ≤ r` and `r < 1` belongs to `IsGeomSeriesRingElem`. -/
theorem isGeomSeriesRingElem_real_of_nonneg_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsGeomSeriesRingElem r := by
  rw [isGeomSeriesRingElem_iff]
  have hsum := (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)
  exact ⟨hr0, (1 - r)⁻¹, hsum, fun S hS ↦ tendsto_nhds_unique hS hsum⟩

/-- Positive witness: `1 / 2 : ℝ` is a geometric-series ring element. -/
theorem isGeomSeriesRingElem_half_real : IsGeomSeriesRingElem (1 / 2 : ℝ) :=
  isGeomSeriesRingElem_real_of_nonneg_of_lt_one (by norm_num) (by norm_num)

/-- Negative sharpness witness: `1 : ℝ` is not a geometric-series ring element. -/
theorem not_isGeomSeriesRingElem_one_real : ¬ IsGeomSeriesRingElem (1 : ℝ) := by
  intro h
  have hu : IsUnit (1 - (1 : ℝ)) := h.isUnit_one_sub
  rw [sub_self] at hu
  exact not_isUnit_zero hu

/-- Negative sharpness witness: `-1 / 2 : ℝ` is not a geometric-series ring element. -/
theorem not_isGeomSeriesRingElem_neg_half_real : ¬ IsGeomSeriesRingElem (-1 / 2 : ℝ) := by
  intro h
  have hnn : (0 : ℝ) ≤ -1 / 2 := h.nonneg
  norm_num at hnn

end GeomSeriesRing

end PaperLib.ModuleMetric
