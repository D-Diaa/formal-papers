module

public import PaperLib.Analysis.MetricGraph.RealTree
public import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import PaperLib.Geometry.Metric.HopfRinow
public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.GeometricHyperbolic.WordHyperbolic
public import PaperLib.Topology.GeodesicQuasiIsometry

import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Paulin Rescaling, Ultralimit $\mathbb{R}$-Trees, and Actions from Infinite $\mathrm{Out}(G)$

This module develops Paulin's rescaling extraction of isometric group actions on real trees from
sequences of isometric actions on Gromov $\delta$-hyperbolic spaces and from infinite outer
automorphism groups of word-hyperbolic groups under standard Lean axioms inside
`namespace PaperLib`.

## Main definitions

* `PaperLib.Metric.ScaledMetric.instSMul`, `PaperLib.Metric.ScaledMetric.instMulAction`,
  `PaperLib.Metric.ScaledMetric.instIsIsometricSMul`: lifted isometric group actions on
  `Metric.ScaledMetric r X`.
* `PaperLib.Group.genDisplacementEnergy`: finite generating-set displacement energy
  `\sup_{s ∈ S} dist x (s • x)`.
* `PaperLib.Group.paulinLimitActionHom`: Paulin's ultralimit isometry representation
  `G →* (T ≃ᵢ T)`.
* `PaperLib.Group.minWordDisplacementEnergy`: minimal word-displacement energy on
  `MulAut.OutAut G`.

## Main results

* `PaperLib.Metric.ScaledMetric.gromovProduct_eq`, `PaperLib.Metric.ScaledMetric.gromovProduct_val`,
  `PaperLib.Metric.ScaledMetric.isGromovHyperbolicWith`,
  `PaperLib.Metric.ScaledMetric.isApproxMidpoint`,
  `PaperLib.Metric.ScaledMetric.exists_scaled_roughlyGeodesic`,
  `PaperLib.Metric.ScaledMetric.isRoughlyGeodesicWith`,
  `PaperLib.Metric.ScaledMetric.instIsGeodesicSpace`,
  `PaperLib.Metric.ScaledMetric.not_isRoughlyGeodesicWith_zero_half_int`: rescaling laws for
  Gromov products, hyperbolicity, approximate midpoints, rough geodesics, and geodesic spaces.
* `PaperLib.Metric.isGromovHyperbolicWith_metricUltralimit_of_tendsto`,
  `PaperLib.Metric.isGeodesicSpace_metricUltralimit_of_isApproxMidpoint`,
  `PaperLib.Metric.isRealTree_metricUltralimit_scaled`,
  `PaperLib.Metric.isRealTree_metricUltralimit_scaled_of_isGeodesicSpace`,
  `PaperLib.Metric.not_isGeodesicSpace_metricUltralimit_int`: ultralimit $\mathbb{R}$-tree
  permanence and non-geodesicity witness for constant `ℤ`.
* `PaperLib.Group.exists_isRealTree_action_no_globalFixedPoint_of_unbounded_energy`,
  `PaperLib.Group.finite_outAut_minWordDisplacementEnergy_le`,
  `PaperLib.Group.exists_isRealTree_no_globalFixedPoint_of_infinite_outAut`: Paulin's extraction
  theorem for word-hyperbolic groups with infinite $\mathrm{Out}(G)$.
* `PaperLib.Group.isWordHyperbolicGroup_freeGroup_fin_two`,
  `PaperLib.Group.infinite_outAut_freeGroup_fin_two`,
  `PaperLib.Group.exists_isRealTree_no_globalFixedPoint_freeGroup_fin_two`,
  `PaperLib.Group.not_infinite_outAut_multiplicative_int`: positive and sharpness witnesses on
  `FreeGroup (Fin 2)` and `Multiplicative ℤ`.

## References

* M. Bestvina, *Degenerations of the hyperbolic space*, *Duke Math. J.* **56** (1988), no. 1,
  143--161.
* F. Paulin, *Outer automorphisms of hyperbolic groups and small actions on $\mathbb{R}$-trees*,
  in *Arboreal Group Theory*, MSRI Publ. **19**, Springer, New York (1991), 331--343.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren math.
  Wiss. **319**, Springer-Verlag, Berlin (1999).

## Tags

geometric group theory, Paulin rescaling, real tree, ultralimit, outer automorphism group,
word-hyperbolic group
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

universe u

private lemma ultramem_finset_exists {ι α : Type*} (ω : Ultrafilter ι) (S : Finset α)
    (P : α → ι → Prop) (h : ∀ᶠ j in (ω : Filter ι), ∃ s ∈ S, P s j) :
    ∃ s ∈ S, ∀ᶠ j in (ω : Filter ι), P s j := by
  classical
  revert h
  induction S using Finset.induction_on with
  | empty =>
    intro h
    obtain ⟨_, ⟨_, hmem, _⟩⟩ := h.exists
    exact False.elim (Finset.notMem_empty _ hmem)
  | @insert a S' _ ih =>
    intro h
    rcases ω.mem_or_compl_mem {j : ι | P a j} with ha_mem | hna_mem
    · exact ⟨a, Finset.mem_insert_self a S', ha_mem⟩
    · have h' : ∀ᶠ j in (ω : Filter ι), ∃ s ∈ S', P s j := by
        filter_upwards [h, hna_mem] with j ⟨s, hs, hPs⟩ hjna
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact False.elim (hjna hPs)
        · exact ⟨s, hs', hPs⟩
      obtain ⟨s, hs', hPs⟩ := ih h'
      exact ⟨s, Finset.mem_insert_of_mem hs', hPs⟩

namespace PaperLib

namespace Metric

open _root_.Metric

namespace ScaledMetric

open _root_.Metric.ScaledMetric

section GromovAndGeodesic

variable {r : ℝ≥0} {X : Type*} [PseudoMetricSpace X]

/-- The Gromov product on `ScaledMetric r X` scales homogeneously by `(r : ℝ)`. -/
@[simp, grind =]
theorem gromovProduct_eq (w x y : X) :
    gromovProduct (ofVal r w) (ofVal r x) (ofVal r y) = (r : ℝ) * gromovProduct w x y := by
  simp only [_root_.Metric.gromovProduct_eq, dist_eq, ofVal_val]
  ring

/-- Variant of `PaperLib.Metric.ScaledMetric.gromovProduct_eq` for unwrapped elements of
`ScaledMetric r X`. -/
theorem gromovProduct_val (w x y : ScaledMetric r X) :
    gromovProduct w x y = (r : ℝ) * gromovProduct w.val x.val y.val := by
  simpa only [val_ofVal] using gromovProduct_eq (r := r) w.val x.val y.val

/-- Rescaling a $\delta$-hyperbolic space by $r \in \mathbb{R}_{\ge 0}$ yields an
$(r \cdot \delta)$-hyperbolic space. -/
theorem isGromovHyperbolicWith {δ : ℝ} (h : IsGromovHyperbolicWith δ X) :
    IsGromovHyperbolicWith ((r : ℝ) * δ) (ScaledMetric r X) := by
  refine ⟨mul_nonneg r.coe_nonneg h.nonneg, fun w x y z ↦ ?_⟩
  rw [gromovProduct_val w x y, gromovProduct_val w y z, gromovProduct_val w x z,
    ← mul_min_of_nonneg _ _ r.coe_nonneg, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (h.le_gromovProduct w.val x.val y.val z.val) r.coe_nonneg

/-- Approximate metric midpoints scale linearly by `(r : ℝ)` under `ScaledMetric r`. -/
theorem isApproxMidpoint {ε : ℝ} {x m y : X} (h : IsApproxMidpoint ε x m y) :
    IsApproxMidpoint ((r : ℝ) * ε) (ofVal r x) (ofVal r m) (ofVal r y) := by
  rw [isApproxMidpoint_iff, dist_eq, dist_eq, dist_eq]
  simp only [ofVal_val]
  refine ⟨?_, ?_⟩
  · calc (r : ℝ) * dist x m ≤ (r : ℝ) * (dist x y / 2 + ε) :=
        mul_le_mul_of_nonneg_left h.dist_left_le r.coe_nonneg
      _ = (r : ℝ) * dist x y / 2 + (r : ℝ) * ε := by ring
  · calc (r : ℝ) * dist m y ≤ (r : ℝ) * (dist x y / 2 + ε) :=
        mul_le_mul_of_nonneg_left h.dist_right_le r.coe_nonneg
      _ = (r : ℝ) * dist x y / 2 + (r : ℝ) * ε := by ring

/-- Scaled-step discrete rough geodesicity: a $c$-roughly geodesic chain in `X` becomes an
`((r : ℝ) * c)`-roughly geodesic chain of step `(r : ℝ)` in `ScaledMetric r X`. -/
theorem exists_scaled_roughlyGeodesic {c : ℝ} (h : IsRoughlyGeodesicWith c X)
    (x y : ScaledMetric r X) :
    ∃ (N : ℕ) (γ : ℕ → ScaledMetric r X), γ 0 = x ∧ γ N = y ∧
      ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N →
        |(r : ℝ) * ((j : ℝ) - (i : ℝ)) - dist (γ i) (γ j)| ≤ (r : ℝ) * c := by
  obtain ⟨N, γ₀, h0, hN, hγ₀⟩ := h.2 x.val y.val
  refine ⟨N, fun k ↦ ofVal r (γ₀ k), by ext; exact h0, by ext; exact hN, fun i j hij hjN ↦ ?_⟩
  rw [dist_eq, ofVal_val, ofVal_val, ← mul_sub, abs_mul, abs_of_nonneg r.coe_nonneg]
  exact mul_le_mul_of_nonneg_left (hγ₀ hij hjN) r.coe_nonneg

private lemma idx_bound_sub_le {r : ℝ≥0} (hr : 0 < (r : ℝ)) {N₀ N : ℕ}
    (hN : N = ⌊(r : ℝ) * (N₀ : ℝ)⌋₊) {k : ℕ} (hk : k ≤ N) :
    -(r : ℝ) ≤ (r : ℝ) * ((if k < N then ⌊(k : ℝ) / (r : ℝ)⌋₊ else N₀ : ℕ) : ℝ) - (k : ℝ) ∧
      (r : ℝ) * ((if k < N then ⌊(k : ℝ) / (r : ℝ)⌋₊ else N₀ : ℕ) : ℝ) - (k : ℝ) ≤ 1 := by
  by_cases hlt : k < N
  · simp only [hlt, ↓reduceIte]
    have hfl := Nat.floor_le (div_nonneg (Nat.cast_nonneg k) hr.le)
    have hlt_fl := Nat.lt_floor_add_one ((k : ℝ) / (r : ℝ))
    have h1 : (k : ℝ) - (r : ℝ) < (r : ℝ) * (⌊(k : ℝ) / (r : ℝ)⌋₊ : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hlt_fl hr
      rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_one] at hmul
      linarith
    have h2 : (r : ℝ) * (⌊(k : ℝ) / (r : ℝ)⌋₊ : ℝ) ≤ (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hfl hr.le
      rwa [mul_div_cancel₀ _ hr.ne'] at hmul
    exact ⟨by linarith, by linarith⟩
  · have hkeq : k = N := Nat.le_antisymm hk (not_lt.mp hlt)
    have hnn : 0 ≤ (r : ℝ) * (N₀ : ℝ) := mul_nonneg r.coe_nonneg (Nat.cast_nonneg N₀)
    have hfl : (N : ℝ) ≤ (r : ℝ) * (N₀ : ℝ) := hN ▸ Nat.floor_le hnn
    have hlt_fl : (r : ℝ) * (N₀ : ℝ) < (N : ℝ) + 1 := hN ▸ Nat.lt_floor_add_one _
    subst hkeq
    simp only [lt_irrefl, ↓reduceIte]
    exact ⟨by linarith [r.coe_nonneg], by linarith⟩

/-- Rescaling a $c$-roughly geodesic space by $r \in \mathbb{R}_{\ge 0}$ yields an
`((r : ℝ) * c + (r : ℝ) + 1)`-roughly geodesic space. Notice the additive discretization error
`(r : ℝ) + 1` is unavoidable in general because `IsRoughlyGeodesicWith` uses unit integer step
size `1`. -/
theorem isRoughlyGeodesicWith {c : ℝ} (h : IsRoughlyGeodesicWith c X) :
    IsRoughlyGeodesicWith ((r : ℝ) * c + (r : ℝ) + 1) (ScaledMetric r X) := by
  have hrc_nn : 0 ≤ (r : ℝ) * c := mul_nonneg r.coe_nonneg h.nonneg
  refine ⟨by linarith [r.coe_nonneg], fun x y ↦ ?_⟩
  obtain ⟨N₀, γ₀, h0, hN, hγ₀⟩ := h.2 x.val y.val
  by_cases hsmall : (r : ℝ) * (N₀ : ℝ) < 1
  · refine ⟨1, fun k ↦ if k = 0 then x else y, rfl, by simp, fun i j hij hj1 ↦ ?_⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp only [sub_self, dist_self, abs_zero]
      linarith [r.coe_nonneg]
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simp only [↓reduceIte, one_ne_zero, Nat.cast_one, Nat.cast_zero, sub_zero, dist_eq]
      have hdist0 := (abs_le.mp (hγ₀ (Nat.zero_le N₀) le_rfl)).1
      rw [h0, hN, Nat.cast_zero, sub_zero] at hdist0
      have hbd : (r : ℝ) * dist x.val y.val ≤ 1 + (r : ℝ) * c := by
        have hmul := mul_le_mul_of_nonneg_left (show dist x.val y.val ≤ (N₀ : ℝ) + c by linarith)
          r.coe_nonneg
        linarith
      have hdist_nn : 0 ≤ (r : ℝ) * dist x.val y.val := mul_nonneg r.coe_nonneg dist_nonneg
      rw [abs_le]
      exact ⟨by linarith [r.coe_nonneg], by linarith [r.coe_nonneg]⟩
  · push Not at hsmall
    have hr_pos : 0 < (r : ℝ) := by
      by_contra! hr0
      have hr_eq : (r : ℝ) = 0 := le_antisymm hr0 r.coe_nonneg
      rw [hr_eq, zero_mul] at hsmall
      linarith
    let N : ℕ := ⌊(r : ℝ) * (N₀ : ℝ)⌋₊
    have hN_pos : 0 < N := Nat.floor_pos.mpr hsmall
    let idx : ℕ → ℕ := fun k ↦ if k < N then ⌊(k : ℝ) / (r : ℝ)⌋₊ else N₀
    have hidx_le : ∀ k ≤ N, idx k ≤ N₀ := fun k _ ↦ by
      by_cases hlt : k < N
      · simp only [idx, hlt, ↓reduceIte]
        have hkN : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hlt
        have hN_le : (N : ℝ) ≤ (r : ℝ) * (N₀ : ℝ) :=
          Nat.floor_le (mul_nonneg r.coe_nonneg (Nat.cast_nonneg N₀))
        have hdiv : (k : ℝ) / (r : ℝ) < (N₀ : ℝ) := (div_lt_iff₀' hr_pos).mpr (hkN.trans_le hN_le)
        exact ((Nat.floor_lt (div_nonneg (Nat.cast_nonneg k) hr_pos.le)).mpr hdiv).le
      · simp only [idx, hlt, ↓reduceIte, le_rfl]
    have hidx_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ N → idx i ≤ idx j := fun {i j} hij hjN ↦ by
      by_cases hjlt : j < N
      · have hilt : i < N := hij.trans_lt hjlt
        simp only [idx, hilt, hjlt, ↓reduceIte]
        exact Nat.floor_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hr_pos.le)
      · simp only [idx, hjlt, ↓reduceIte]
        exact hidx_le i (hij.trans hjN)
    refine ⟨N, fun k ↦ ofVal r (γ₀ (idx k)), ?_, ?_, fun i j hij hjN ↦ ?_⟩
    · simp only [idx, hN_pos, ↓reduceIte, Nat.cast_zero, zero_div, Nat.floor_zero, h0, val_ofVal]
    · simp only [idx, lt_irrefl, ↓reduceIte, hN, val_ofVal]
    · rw [dist_eq, ofVal_val, ofVal_val]
      have hchain := abs_le.mp (hγ₀ (hidx_mono hij hjN) (hidx_le j hjN))
      have hbi : -(r : ℝ) ≤ (r : ℝ) * (idx i : ℝ) - (i : ℝ) ∧
          (r : ℝ) * (idx i : ℝ) - (i : ℝ) ≤ 1 :=
        idx_bound_sub_le hr_pos (rfl : N = ⌊(r : ℝ) * (N₀ : ℝ)⌋₊) (hij.trans hjN)
      have hbj : -(r : ℝ) ≤ (r : ℝ) * (idx j : ℝ) - (j : ℝ) ∧
          (r : ℝ) * (idx j : ℝ) - (j : ℝ) ≤ 1 :=
        idx_bound_sub_le hr_pos (rfl : N = ⌊(r : ℝ) * (N₀ : ℝ)⌋₊) hjN
      have hmul1 : (r : ℝ) * ((idx j : ℝ) - (idx i : ℝ) - dist (γ₀ (idx i)) (γ₀ (idx j))) ≤
          (r : ℝ) * c := mul_le_mul_of_nonneg_left hchain.2 r.coe_nonneg
      have hmul2 : (r : ℝ) * (-c) ≤
          (r : ℝ) * ((idx j : ℝ) - (idx i : ℝ) - dist (γ₀ (idx i)) (γ₀ (idx j))) :=
        mul_le_mul_of_nonneg_left hchain.1 r.coe_nonneg
      rw [abs_le]
      constructor <;> linarith

/-- Every `Metric.IsRoughlyGeodesic` space remains roughly geodesic after rescaling by `r`. -/
theorem isRoughlyGeodesic [h : IsRoughlyGeodesic X] : IsRoughlyGeodesic (ScaledMetric r X) :=
  let ⟨_, hc⟩ := h.exists_isRoughlyGeodesicWith
  (isRoughlyGeodesicWith (r := r) hc).isRoughlyGeodesic

/-- Rescaling a geodesic space by any $r \in \mathbb{R}_{\ge 0}$ yields a geodesic space. -/
instance instIsGeodesicSpace [TauCeti.IsGeodesicSpace X] :
    TauCeti.IsGeodesicSpace (ScaledMetric r X) where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.val y.val
    refine ⟨fun t ↦ ofVal r (γ t), by ext; exact hγ.source, by ext; exact hγ.target, ?_⟩
    intro s hs t ht
    rw [dist_eq, dist_eq, ofVal_val, ofVal_val, hγ.dist_eq s hs t ht]
    ring

/-- Negative witness: `ScaledMetric (1 / 2) ℤ` does not satisfy `IsRoughlyGeodesicWith 0`, showing
why `Metric.ScaledMetric.isRoughlyGeodesicWith` requires the additive discretization error. -/
theorem not_isRoughlyGeodesicWith_zero_half_int :
    ¬ IsRoughlyGeodesicWith ((1 / 2 : ℝ≥0) * 0) (ScaledMetric (1 / 2 : ℝ≥0) ℤ) := by
  rw [mul_zero]
  rintro ⟨_, hgeo⟩
  obtain ⟨N, γ, h0, hN, hγ⟩ := hgeo (ofVal (1 / 2) (0 : ℤ)) (ofVal (1 / 2) (1 : ℤ))
  have hdist : dist (γ 0) (γ N) = 1 / 2 := by
    rw [h0, hN, dist_eq, ofVal_val, ofVal_val, Int.dist_eq]
    norm_num
  have hstep := hγ (Nat.zero_le N) le_rfl
  rw [Nat.cast_zero, sub_zero, hdist, abs_le] at hstep
  have hN_eq : (N : ℝ) = 1 / 2 := by linarith
  have hmul : 2 * N = 1 := by
    have : ((2 * N : ℕ) : ℝ) = (1 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  omega

end GromovAndGeodesic

section GroupAction

variable {G : Type*} {r : ℝ≥0} {X : Type*}

/-- Lift of scalar multiplication from `X` to `ScaledMetric r X`. -/
instance instSMul [SMul G X] : SMul G (ScaledMetric r X) where
  smul g x := ofVal r (g • x.val)

/-- Unwrapping `val` commutes with scalar multiplication on `ScaledMetric r X`. -/
@[simp, grind =]
theorem val_smul [SMul G X] (g : G) (x : ScaledMetric r X) : (g • x).val = g • x.val :=
  rfl

/-- Wrapping `ofVal` commutes with scalar multiplication on `ScaledMetric r X`. -/
@[simp, grind =]
theorem ofVal_smul [SMul G X] (g : G) (x : X) : ofVal r (g • x) = g • ofVal r x :=
  rfl

/-- Lift of a monoid action from `X` to `ScaledMetric r X`. -/
instance instMulAction [Monoid G] [MulAction G X] : MulAction G (ScaledMetric r X) where
  one_smul x := by ext; exact one_smul G x.val
  mul_smul g h x := by ext; exact mul_smul g h x.val

/-- Lift of an isometric scalar action from `X` to `ScaledMetric r X`. -/
instance instIsIsometricSMul [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X] :
    IsIsometricSMul G (ScaledMetric r X) where
  isometry_smul g := Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_eq, val_smul, dist_smul]

end GroupAction

end ScaledMetric

section UltralimitTrees

/-- Permanence of Gromov $\delta$-hyperbolicity under ultralimits when $\delta_j \to \delta_0$. -/
theorem isGromovHyperbolicWith_metricUltralimit_of_tendsto {ι : Type*} {X : ι → Type*}
    [∀ j, PseudoMetricSpace (X j)] {x : ∀ j, X j} {ω : Ultrafilter ι} {δ : ι → ℝ} {δ₀ : ℝ}
    (hδ : ∀ᶠ j in (ω : Filter ι), IsGromovHyperbolicWith (δ j) (X j))
    (hlim : Tendsto δ (ω : Filter ι) (𝓝 δ₀)) :
    IsGromovHyperbolicWith δ₀ (MetricUltralimit X x ω) := by
  have hδ₀ : 0 ≤ δ₀ := ge_of_tendsto hlim (hδ.mono fun _ hj ↦ hj.nonneg)
  refine ⟨hδ₀, fun w u v z ↦ ?_⟩
  obtain ⟨yw, hyw, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) w
  obtain ⟨yu, hyu, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) u
  obtain ⟨yv, hyv, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) v
  obtain ⟨yz, hyz, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) z
  have hgp : ∀ (a b c : ∀ j, X j)
      (ha : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (a j) (x j) ≤ M)
      (hb : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (b j) (x j) ≤ M)
      (hc : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (c j) (x j) ≤ M),
      Tendsto (fun j ↦ gromovProduct (a j) (b j) (c j)) (ω : Filter ι)
        (𝓝 (gromovProduct (ultralimitMk a ha) (ultralimitMk b hb) (ultralimitMk c hc))) := by
    intro a b c ha hb hc
    simp_rw [_root_.Metric.gromovProduct_eq]
    exact (((tendsto_dist_ultralimitMk a b ha hb).add
      (tendsto_dist_ultralimitMk a c ha hc)).sub
      (tendsto_dist_ultralimitMk b c hb hc)).div_const 2
  have hlhs := ((hgp yw yu yv hyw hyu hyv).min (hgp yw yv yz hyw hyv hyz)).sub hlim
  have hrhs := hgp yw yu yz hyw hyu hyz
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (hδ.mono fun j hj ↦ hj.le_gromovProduct (yw j) (yu j) (yv j) (yz j))

/-- Ultralimit of $\delta_j$-hyperbolic spaces with $\delta_j \to 0$ is $0$-hyperbolic. -/
theorem isGromovHyperbolicWith_zero_metricUltralimit_of_tendsto {ι : Type*} {X : ι → Type*}
    [∀ j, PseudoMetricSpace (X j)] {x : ∀ j, X j} {ω : Ultrafilter ι} {δ : ι → ℝ}
    (hδ : ∀ᶠ j in (ω : Filter ι), IsGromovHyperbolicWith (δ j) (X j))
    (hlim : Tendsto δ (ω : Filter ι) (𝓝 0)) :
    IsGromovHyperbolicWith 0 (MetricUltralimit X x ω) :=
  isGromovHyperbolicWith_metricUltralimit_of_tendsto hδ hlim

/-- Along a free ultrafilter on $\mathbb{N}$, if each `X j` eventually admits
`ε j`-approximate midpoints with `ε j → 0`, then `MetricUltralimit X x ω` is a geodesic space.
-/
theorem isGeodesicSpace_metricUltralimit_of_isApproxMidpoint
    {X : ℕ → Type*} [∀ j, MetricSpace (X j)] {x : ∀ j, X j} {ω : Ultrafilter ℕ}
    (hω : ω.IsFree) {ε : ℕ → ℝ}
    (hmid : ∀ᶠ j in (ω : Filter ℕ), ∀ a b : X j, ∃ m : X j, IsApproxMidpoint (ε j) a m b)
    (hε : Tendsto ε (ω : Filter ℕ) (𝓝 0)) :
    TauCeti.IsGeodesicSpace (MetricUltralimit X x ω) := by
  classical
  have _ : CompleteSpace (MetricUltralimit X x ω) := completeSpace_metricUltralimit x hω
  rw [TauCeti.isGeodesicSpace_iff_exists_isMetricMidpoint]
  intro u v
  obtain ⟨y, hy, rfl, hy_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) u
  obtain ⟨z, hz, rfl, hz_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) v
  let S : Set ℕ := {j : ℕ | ∀ a b : X j, ∃ m : X j, IsApproxMidpoint (ε j) a m b}
  have hS : S ∈ (ω : Filter ℕ) := hmid
  have hε_le : ∀ᶠ j in (ω : Filter ℕ), ε j ≤ 1 :=
    (hε.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hex : ∀ j : ℕ, ∃ mj : X j, j ∈ S → IsApproxMidpoint (ε j) (y j) mj (z j) := fun j ↦ by
    by_cases hj : j ∈ S
    · obtain ⟨mj, hmj⟩ := hj (y j) (z j)
      exact ⟨mj, fun _ ↦ hmj⟩
    · exact ⟨x j, fun h ↦ False.elim (hj h)⟩
  choose mj hmj using hex
  set My : ℝ := dist (ultralimitMk y hy) (ultralimitBasepoint X x ω) + 1
  set Mz : ℝ := dist (ultralimitMk z hz) (ultralimitBasepoint X x ω) + 1
  have hmj_bdd : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ), dist (mj j) (x j) ≤ M := by
    refine ⟨2 * My + Mz + 1, ?_⟩
    filter_upwards [hS, hε_le] with j hj hjε
    have hm_left := (hmj j hj).dist_left_le
    have hMy : 0 ≤ My := dist_nonneg.trans (hy_bdd j)
    have hMz : 0 ≤ Mz := dist_nonneg.trans (hz_bdd j)
    have hdyz : dist (y j) (z j) ≤ My + Mz := by
      calc dist (y j) (z j) ≤ dist (y j) (x j) + dist (x j) (z j) := dist_triangle _ _ _
        _ ≤ My + Mz := by rw [dist_comm (x j)]; exact add_le_add (hy_bdd j) (hz_bdd j)
    calc dist (mj j) (x j) ≤ dist (mj j) (y j) + dist (y j) (x j) := dist_triangle _ _ _
      _ ≤ (dist (y j) (z j) / 2 + ε j) + dist (y j) (x j) := by
          rw [dist_comm (mj j) (y j)]; exact add_le_add hm_left le_rfl
      _ ≤ 2 * My + Mz + 1 := by linarith [hy_bdd j]
  refine ⟨ultralimitMk mj hmj_bdd, isMetricMidpoint_iff_dist_le.mpr ⟨?_, ?_⟩⟩
  · have hrhs : Tendsto (fun j ↦ dist (y j) (z j) / 2 + ε j) (ω : Filter ℕ)
        (𝓝 (dist (ultralimitMk y hy) (ultralimitMk z hz) / 2)) := by
      simpa only [add_zero] using ((tendsto_dist_ultralimitMk y z hy hz).div_const 2).add hε
    exact le_of_tendsto_of_tendsto (tendsto_dist_ultralimitMk y mj hy hmj_bdd) hrhs
      (hmid.mono fun j hj ↦ (hmj j hj).dist_left_le)
  · have hrhs : Tendsto (fun j ↦ dist (y j) (z j) / 2 + ε j) (ω : Filter ℕ)
        (𝓝 (dist (ultralimitMk y hy) (ultralimitMk z hz) / 2)) := by
      simpa only [add_zero] using ((tendsto_dist_ultralimitMk y z hy hz).div_const 2).add hε
    exact le_of_tendsto_of_tendsto (tendsto_dist_ultralimitMk mj z hmj_bdd hz) hrhs
      (hmid.mono fun j hj ↦ (hmj j hj).dist_right_le)

/-- Along a free ultrafilter on $\mathbb{N}$, rescaled $c_j$-roughly geodesic spaces become
geodesic in the ultralimit provided `(r j : ℝ) → 0` and `(r j : ℝ) * c j → 0`. -/
theorem isGeodesicSpace_metricUltralimit_of_roughlyGeodesic
    {X : ℕ → Type*} [∀ j, MetricSpace (X j)] {r : ℕ → ℝ≥0} [∀ j, NeZero (r j)]
    {o : ∀ j, X j} {ω : Ultrafilter ℕ} (hω : ω.IsFree) {c : ℕ → ℝ}
    (hc : ∀ᶠ j in (ω : Filter ℕ), IsRoughlyGeodesicWith (c j) (X j))
    (hr : Tendsto (fun j ↦ (r j : ℝ)) (ω : Filter ℕ) (𝓝 0))
    (hrc : Tendsto (fun j ↦ (r j : ℝ) * c j) (ω : Filter ℕ) (𝓝 0)) :
    TauCeti.IsGeodesicSpace (MetricUltralimit (fun j ↦ ScaledMetric (r j) (X j))
      (fun j ↦ ScaledMetric.ofVal (r j) (o j)) ω) := by
  let ε : ℕ → ℝ := fun j ↦ (r j : ℝ) * ((3 * c j + 1) / 2)
  have hε : Tendsto ε (ω : Filter ℕ) (𝓝 0) := by
    have heq : ε = fun j ↦ (3 / 2 : ℝ) * ((r j : ℝ) * c j) + (1 / 2 : ℝ) * (r j : ℝ) := by
      ext j; simp only [ε]; ring
    rw [heq]
    simpa only [mul_zero, add_zero] using (hrc.const_mul (3 / 2 : ℝ)).add (hr.const_mul (1 / 2 : ℝ))
  refine isGeodesicSpace_metricUltralimit_of_isApproxMidpoint hω (ε := ε) ?_ hε
  filter_upwards [hc] with j hj x y
  obtain ⟨N, γ, h0, hN, hγ⟩ := hj.2 x.val y.val
  let m : X j := γ (N / 2)
  have hN_le : (N : ℝ) ≤ dist x.val y.val + c j := by
    have := (abs_le.mp (hγ (Nat.zero_le N) le_rfl)).2
    rw [h0, hN, Nat.cast_zero, sub_zero] at this
    linarith
  have hleft_raw : dist x.val m ≤ ((N / 2 : ℕ) : ℝ) + c j := by
    have := (abs_le.mp (hγ (Nat.zero_le (N / 2)) (Nat.div_le_self N 2))).1
    rw [h0, Nat.cast_zero, sub_zero] at this
    linarith
  have hright_raw : dist m y.val ≤ (N : ℝ) - ((N / 2 : ℕ) : ℝ) + c j := by
    have := (abs_le.mp (hγ (Nat.div_le_self N 2) le_rfl)).1
    rw [hN] at this
    linarith
  have hhalf_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
    have hmul : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
    have hmulR : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmul
    linarith
  have hrem_le : (N : ℝ) - ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 + 1 / 2 := by
    have hlt : N ≤ 2 * (N / 2) + 1 := by omega
    have hltR : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hlt
    linarith
  have hmidX : IsApproxMidpoint ((3 * c j + 1) / 2) x.val m y.val :=
    isApproxMidpoint_iff.mpr ⟨by linarith [hj.nonneg], by linarith [hj.nonneg]⟩
  exact ⟨ScaledMetric.ofVal (r j) m, by
    simpa only [ScaledMetric.val_ofVal] using ScaledMetric.isApproxMidpoint (r := r j) hmidX⟩

/-- Ultralimit $\mathbb{R}$-tree permanence for rescaled roughly geodesic $\delta_j$-hyperbolic
spaces along a free ultrafilter on $\mathbb{N}$ when `(r j : ℝ) → 0`, `(r j : ℝ) * c j → 0`,
and `(r j : ℝ) * δ j → 0`. -/
theorem isRealTree_metricUltralimit_scaled
    {X : ℕ → Type*} [∀ j, MetricSpace (X j)] {r : ℕ → ℝ≥0} [∀ j, NeZero (r j)]
    {o : ∀ j, X j} {ω : Ultrafilter ℕ} (hω : ω.IsFree) {c δ : ℕ → ℝ}
    (hc : ∀ᶠ j in (ω : Filter ℕ), IsRoughlyGeodesicWith (c j) (X j))
    (hδ : ∀ᶠ j in (ω : Filter ℕ), IsGromovHyperbolicWith (δ j) (X j))
    (hr : Tendsto (fun j ↦ (r j : ℝ)) (ω : Filter ℕ) (𝓝 0))
    (hrc : Tendsto (fun j ↦ (r j : ℝ) * c j) (ω : Filter ℕ) (𝓝 0))
    (hrδ : Tendsto (fun j ↦ (r j : ℝ) * δ j) (ω : Filter ℕ) (𝓝 0)) :
    IsRealTree (MetricUltralimit (fun j ↦ ScaledMetric (r j) (X j))
      (fun j ↦ ScaledMetric.ofVal (r j) (o j)) ω) :=
  { toIsGeodesicSpace := isGeodesicSpace_metricUltralimit_of_roughlyGeodesic hω hc hr hrc
    isGromovHyperbolicWith_zero := isGromovHyperbolicWith_zero_metricUltralimit_of_tendsto
      (hδ.mono fun _ hj ↦ ScaledMetric.isGromovHyperbolicWith hj) hrδ }

/-- Ultralimit $\mathbb{R}$-tree permanence for rescaled geodesic $\delta_j$-hyperbolic spaces
along an arbitrary ultrafilter when `(r j : ℝ) * δ j → 0` (without requiring `(r j : ℝ) → 0`). -/
theorem isRealTree_metricUltralimit_scaled_of_isGeodesicSpace
    {ι : Type*} {X : ι → Type*} [∀ j, MetricSpace (X j)] [∀ j, TauCeti.IsGeodesicSpace (X j)]
    {r : ι → ℝ≥0} {o : ∀ j, X j} {ω : Ultrafilter ι} {δ : ι → ℝ}
    (hδ : ∀ᶠ j in (ω : Filter ι), IsGromovHyperbolicWith (δ j) (X j))
    (hrδ : Tendsto (fun j ↦ (r j : ℝ) * δ j) (ω : Filter ι) (𝓝 0)) :
    IsRealTree (MetricUltralimit (fun j ↦ ScaledMetric (r j) (X j))
      (fun j ↦ ScaledMetric.ofVal (r j) (o j)) ω) :=
  { toIsGeodesicSpace := inferInstance
    isGromovHyperbolicWith_zero := isGromovHyperbolicWith_zero_metricUltralimit_of_tendsto
      (hδ.mono fun _ hj ↦ ScaledMetric.isGromovHyperbolicWith hj) hrδ }

/-- Negative witness: `MetricUltralimit (fun _ ↦ ℤ) (fun _ ↦ 0) (Filter.hyperfilter ℕ)` is not
geodesic, demonstrating that `(r j : ℝ) → 0` cannot be omitted in
`PaperLib.Metric.isGeodesicSpace_metricUltralimit_of_roughlyGeodesic` or
`PaperLib.Metric.isRealTree_metricUltralimit_scaled`. -/
theorem not_isGeodesicSpace_metricUltralimit_int :
    ¬ TauCeti.IsGeodesicSpace
      (MetricUltralimit (fun _ : ℕ ↦ ℤ) (fun _ ↦ (0 : ℤ)) (Filter.hyperfilter ℕ)) := by
  intro hgeo
  let ω := Filter.hyperfilter ℕ
  let u₀ : MetricUltralimit (fun _ : ℕ ↦ ℤ) (fun _ ↦ (0 : ℤ)) ω :=
    ultralimitMk (fun _ ↦ (0 : ℤ)) ⟨0, Eventually.of_forall fun _ ↦ by simp⟩
  let u₁ : MetricUltralimit (fun _ : ℕ ↦ ℤ) (fun _ ↦ (0 : ℤ)) ω :=
    ultralimitMk (fun _ ↦ (1 : ℤ)) ⟨1, Eventually.of_forall fun _ ↦ by
      rw [Int.dist_eq]; norm_num⟩
  have hd01 : dist u₀ u₁ = 1 := by
    rw [dist_ultralimitMk]
    have hconst : (fun _ : ℕ ↦ dist (0 : ℤ) 1) = fun _ ↦ (1 : ℝ) := by
      ext _; rw [Int.dist_eq]; norm_num
    rw [hconst, (tendsto_const_nhds (x := (1 : ℝ))).limUnder_eq]
  obtain ⟨γ, hγ⟩ := @TauCeti.IsGeodesicSpace.exists_isGeodesicSegment _ _ hgeo u₀ u₁
  have hm := hγ.dist_source_apply (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
  rw [hd01, mul_one] at hm
  obtain ⟨y, hy, hy_eq, hy_bdd⟩ :=
    exists_rep_forall_dist_le (X := fun _ : ℕ ↦ ℤ) (x := fun _ ↦ (0 : ℤ)) (ω := ω) (γ (1 / 2))
  set B : ℤ := (⌈dist (γ (1 / 2)) (ultralimitBasepoint (fun _ : ℕ ↦ ℤ) (fun _ ↦ 0) ω) + 1⌉₊ : ℤ)
  have hfin : ∀ j : ℕ, y j ∈ (Finset.Icc (-B) B : Finset ℤ) := fun j ↦ by
    have hj := hy_bdd j
    rw [Int.dist_eq, Int.cast_zero, sub_zero] at hj
    have hj_le : |(y j : ℝ)| ≤ (B : ℝ) := hj.trans (by exact_mod_cast Nat.le_ceil _)
    rw [abs_le] at hj_le
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hj_le.1, by exact_mod_cast hj_le.2⟩
  obtain ⟨k, _, hk⟩ := ultramem_finset_exists ω (Finset.Icc (-B) B) (fun k j ↦ y j = k)
    (Eventually.of_forall fun j ↦ ⟨y j, hfin j, rfl⟩)
  have hy_k : γ (1 / 2) =
      ultralimitMk (fun _ ↦ k) ⟨|(k : ℝ)|, Eventually.of_forall fun _ ↦ by
        rw [Int.dist_eq, Int.cast_zero, sub_zero]⟩ := by
    rw [← hy_eq]
    exact ultralimitMk_congr hy _ hk
  have hd_int : dist u₀ (γ (1 / 2)) = |(k : ℝ)| := by
    rw [hy_k, dist_ultralimitMk]
    have hconst : (fun _ : ℕ ↦ dist (0 : ℤ) k) = fun _ ↦ |(k : ℝ)| := by
      ext _; rw [Int.dist_eq, Int.cast_zero, zero_sub, abs_neg]
    rw [hconst, (tendsto_const_nhds (x := |(k : ℝ)|)).limUnder_eq]
  have habs : |(k : ℝ)| = 1 / 2 := hd_int.symm.trans hm
  have hk_eq : (2 : ℤ) * |k| = 1 := by
    have : ((2 * |k| : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  omega

end UltralimitTrees

end Metric

namespace Group

open _root_.Group

section DisplacementEnergy

variable {G X : Type*} [PseudoMetricSpace X] [SMul G X]

/-- Displacement energy $\sup_{s \in S} d(x, s \cdot x)$ of a finite subset `S : Finset G` at
`x : X`, totalized to `0` on `S = ∅`. -/
noncomputable def genDisplacementEnergy (S : Finset G) (x : X) : ℝ :=
  if h : S.Nonempty then S.sup' h fun s ↦ dist x (s • x) else 0

/-- Definitional unfolding of `PaperLib.Group.genDisplacementEnergy`. -/
theorem genDisplacementEnergy_def (S : Finset G) (x : X) :
    genDisplacementEnergy S x = if h : S.Nonempty then S.sup' h fun s ↦ dist x (s • x) else 0 := by
  rfl

/-- The displacement energy of the empty finset is `0`. -/
@[simp]
theorem genDisplacementEnergy_empty (x : X) :
    genDisplacementEnergy (∅ : Finset G) x = 0 := by
  rw [genDisplacementEnergy_def, dite_eq_right Finset.not_nonempty_empty]

/-- `PaperLib.Group.genDisplacementEnergy S x` is always nonnegative. -/
theorem genDisplacementEnergy_nonneg (S : Finset G) (x : X) :
    0 ≤ genDisplacementEnergy S x := by
  by_cases hS : S.Nonempty
  · rw [genDisplacementEnergy_def, dite_eq_left hS]
    obtain ⟨s, hs⟩ := hS
    exact dist_nonneg.trans (Finset.le_sup' (fun s ↦ dist x (s • x)) hs)
  · rw [genDisplacementEnergy_def, dite_eq_right hS]

/-- Every element `s ∈ S` satisfies `dist x (s • x) ≤ genDisplacementEnergy S x`. -/
theorem dist_smul_le_genDisplacementEnergy {S : Finset G} {s : G} (hs : s ∈ S) (x : X) :
    dist x (s • x) ≤ genDisplacementEnergy S x := by
  have hS : S.Nonempty := ⟨s, hs⟩
  rw [genDisplacementEnergy_def, dite_eq_left hS]
  exact Finset.le_sup' (fun s ↦ dist x (s • x)) hs

/-- A nonempty finset `S` attains `genDisplacementEnergy S x` at some `s ∈ S`. -/
theorem exists_eq_genDisplacementEnergy {S : Finset G} (hS : S.Nonempty) (x : X) :
    ∃ s ∈ S, genDisplacementEnergy S x = dist x (s • x) := by
  rw [genDisplacementEnergy_def, dite_eq_left hS]
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup' hS (fun s ↦ dist x (s • x))
  exact ⟨s, hs, hsup⟩

/-- Upper-bound characterization of `Group.genDisplacementEnergy S x` for nonempty `S`. -/
theorem genDisplacementEnergy_le_iff {S : Finset G} (hS : S.Nonempty) {x : X} {B : ℝ} :
    genDisplacementEnergy S x ≤ B ↔ ∀ s ∈ S, dist x (s • x) ≤ B := by
  rw [genDisplacementEnergy_def, dite_eq_left hS, Finset.sup'_le_iff]

/-- Displacement energy scales linearly under `Metric.ScaledMetric r`. -/
@[simp]
theorem genDisplacementEnergy_scaledMetric (r : ℝ≥0) (S : Finset G) (x : X) :
    genDisplacementEnergy S (Metric.ScaledMetric.ofVal r x) =
      (r : ℝ) * genDisplacementEnergy S x := by
  by_cases hS : S.Nonempty
  · rw [genDisplacementEnergy_def, dite_eq_left hS, genDisplacementEnergy_def, dite_eq_left hS]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro s hs
      rw [← Metric.ScaledMetric.ofVal_smul, Metric.ScaledMetric.dist_eq,
        Metric.ScaledMetric.ofVal_val, Metric.ScaledMetric.ofVal_val]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun s ↦ dist x (s • x)) hs) r.coe_nonneg
    · obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup' hS (fun s ↦ dist x (s • x))
      rw [hsup]
      have hle := Finset.le_sup'
        (fun s ↦ dist (Metric.ScaledMetric.ofVal r x) (s • Metric.ScaledMetric.ofVal r x)) hs
      rwa [← Metric.ScaledMetric.ofVal_smul, Metric.ScaledMetric.dist_eq,
        Metric.ScaledMetric.ofVal_val, Metric.ScaledMetric.ofVal_val] at hle
  · rw [genDisplacementEnergy_def, dite_eq_right hS, genDisplacementEnergy_def, dite_eq_right hS,
      mul_zero]

end DisplacementEnergy

section PaulinLimitAction

private lemma bounded_smul_of_genSet {ι G : Type*} [Group G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (r : ι → ℝ≥0) (X : ι → Type*) [∀ j, PseudoMetricSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, IsIsometricSMul G (X j)]
    (o : ∀ j, X j) (ω : Ultrafilter ι)
    (hbdd : ∀ s ∈ S, ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), (r j : ℝ) * dist (o j) (s • o j) ≤ M)
    (g : G) :
    ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), (r j : ℝ) * dist (o j) (g • o j) ≤ M := by
  let H : Subgroup G :=
    { carrier := {h : G | ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι),
        (r j : ℝ) * dist (o j) (h • o j) ≤ M}
      one_mem' := ⟨0, Eventually.of_forall fun j ↦ by simp⟩
      mul_mem' := by
        rintro a b ⟨Ma, ha⟩ ⟨Mb, hb⟩
        refine ⟨Ma + Mb, ?_⟩
        filter_upwards [ha, hb] with j hja hjb
        have htri : dist (o j) ((a * b) • o j) ≤ dist (o j) (a • o j) + dist (o j) (b • o j) := by
          rw [mul_smul]
          calc dist (o j) (a • (b • o j))
              ≤ dist (o j) (a • o j) + dist (a • o j) (a • (b • o j)) := dist_triangle _ _ _
            _ = dist (o j) (a • o j) + dist (o j) (b • o j) := by rw [dist_smul]
        calc (r j : ℝ) * dist (o j) ((a * b) • o j)
            ≤ (r j : ℝ) * (dist (o j) (a • o j) + dist (o j) (b • o j)) :=
              mul_le_mul_of_nonneg_left htri (r j).coe_nonneg
          _ ≤ Ma + Mb := by linarith
      inv_mem' := by
        rintro a ⟨Ma, ha⟩
        refine ⟨Ma, ?_⟩
        filter_upwards [ha] with j hja
        have heq : dist (o j) (a⁻¹ • o j) = dist (o j) (a • o j) := by
          rw [← dist_smul a (o j) (a⁻¹ • o j), smul_inv_smul, dist_comm]
        rwa [heq] }
  have hSH : (S : Set G) ⊆ H := fun s hs ↦ hbdd s hs
  have htop : H = ⊤ := eq_top_iff.mpr (by rw [← hS, Subgroup.closure_le]; exact hSH)
  have hg : g ∈ (⊤ : Subgroup G) := trivial
  rwa [← htop] at hg

private lemma bounded_smul_ultralimitSeq {ι G : Type*} [Group G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (r : ι → ℝ≥0) (X : ι → Type*) [∀ j, PseudoMetricSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, IsIsometricSMul G (X j)]
    (o : ∀ j, X j) (ω : Ultrafilter ι)
    (hbdd : ∀ s ∈ S, ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), (r j : ℝ) * dist (o j) (s • o j) ≤ M)
    (g : G) (y : Metric.UltralimitBoundedSeq (fun j ↦ Metric.ScaledMetric (r j) (X j))
      (fun j ↦ Metric.ScaledMetric.ofVal (r j) (o j)) ω) :
    ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι),
      dist (g • y.1 j) (Metric.ScaledMetric.ofVal (r j) (o j)) ≤ M := by
  obtain ⟨Mg, hMg⟩ := bounded_smul_of_genSet S hS r X o ω hbdd g
  obtain ⟨My, hMy⟩ := y.2
  refine ⟨My + Mg, ?_⟩
  filter_upwards [hMg, hMy] with j hjg hjy
  calc dist (g • y.1 j) (Metric.ScaledMetric.ofVal (r j) (o j))
      ≤ dist (g • y.1 j) (g • Metric.ScaledMetric.ofVal (r j) (o j)) +
          dist (g • Metric.ScaledMetric.ofVal (r j) (o j))
            (Metric.ScaledMetric.ofVal (r j) (o j)) := dist_triangle _ _ _
    _ = dist (y.1 j) (Metric.ScaledMetric.ofVal (r j) (o j)) +
          (r j : ℝ) * dist (o j) (g • o j) := by
        simp only [dist_smul, dist_comm (g • Metric.ScaledMetric.ofVal (r j) (o j)),
          Metric.ScaledMetric.dist_eq, Metric.ScaledMetric.val_smul,
          Metric.ScaledMetric.ofVal_val]
    _ ≤ My + Mg := add_le_add hjy hjg

private noncomputable def paulinLimitIso {ι G : Type*} [Group G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (r : ι → ℝ≥0) (X : ι → Type*) [∀ j, PseudoMetricSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, IsIsometricSMul G (X j)]
    (o : ∀ j, X j) (ω : Ultrafilter ι)
    (hbdd : ∀ s ∈ S, ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), (r j : ℝ) * dist (o j) (s • o j) ≤ M)
    (g : G) :
    Metric.MetricUltralimit (fun j ↦ Metric.ScaledMetric (r j) (X j))
      (fun j ↦ Metric.ScaledMetric.ofVal (r j) (o j)) ω ≃ᵢ
    Metric.MetricUltralimit (fun j ↦ Metric.ScaledMetric (r j) (X j))
      (fun j ↦ Metric.ScaledMetric.ofVal (r j) (o j)) ω :=
  let T := Metric.MetricUltralimit (fun j ↦ Metric.ScaledMetric (r j) (X j))
    (fun j ↦ Metric.ScaledMetric.ofVal (r j) (o j)) ω
  let act (h : G) : T → T := Quotient.lift
    (fun y ↦ Metric.ultralimitMk (fun j ↦ h • y.1 j)
      (bounded_smul_ultralimitSeq S hS r X o ω hbdd h y))
    (fun y z hyz ↦ by
      rw [Metric.ultralimitMk_eq_iff]
      have hconst : (fun j ↦ dist (h • y.1 j) (h • z.1 j)) = fun j ↦ dist (y.1 j) (z.1 j) := by
        ext j; exact dist_smul h (y.1 j) (z.1 j)
      rw [hconst]
      exact (Metric.ultralimitMk_eq_iff y.1 z.1 y.2 z.2).mp (Quotient.sound hyz))
  { toFun := act g
    invFun := act g⁻¹
    left_inv := fun u ↦ Quotient.inductionOn u fun y ↦ by
      refine Metric.ultralimitMk_congr _ y.2 (Eventually.of_forall fun j ↦ ?_)
      exact inv_smul_smul g (y.1 j)
    right_inv := fun u ↦ Quotient.inductionOn u fun y ↦ by
      refine Metric.ultralimitMk_congr _ y.2 (Eventually.of_forall fun j ↦ ?_)
      exact smul_inv_smul g (y.1 j)
    isometry_toFun := Isometry.of_dist_eq fun u v ↦
      Quotient.inductionOn₂ u v fun y z ↦ by
        change dist (Metric.ultralimitMk _ _) (Metric.ultralimitMk _ _) =
          dist (Metric.ultralimitMk y.1 y.2) (Metric.ultralimitMk z.1 z.2)
        rw [Metric.dist_ultralimitMk, Metric.dist_ultralimitMk]
        simp_rw [dist_smul] }

/-- Paulin's isometric ultralimit action homomorphism `G →* (T ≃ᵢ T)` on the rescaled ultralimit
`T = MetricUltralimit (fun j ↦ ScaledMetric (r j) (X j)) ... ω`. -/
noncomputable def paulinLimitActionHom {ι G : Type*} [Group G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (r : ι → ℝ≥0) (X : ι → Type*) [∀ j, PseudoMetricSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, IsIsometricSMul G (X j)]
    (o : ∀ j, X j) (ω : Ultrafilter ι)
    (hbdd : ∀ s ∈ S, ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), (r j : ℝ) * dist (o j) (s • o j) ≤ M) :
    G →*
      (Metric.MetricUltralimit (fun j ↦ Metric.ScaledMetric (r j) (X j))
        (fun j ↦ Metric.ScaledMetric.ofVal (r j) (o j)) ω ≃ᵢ
       Metric.MetricUltralimit (fun j ↦ Metric.ScaledMetric (r j) (X j))
        (fun j ↦ Metric.ScaledMetric.ofVal (r j) (o j)) ω) where
  toFun g := paulinLimitIso S hS r X o ω hbdd g
  map_one' := IsometryEquiv.ext fun u ↦ Quotient.inductionOn u fun y ↦ by
    refine Metric.ultralimitMk_congr _ y.2 (Eventually.of_forall fun j ↦ ?_)
    exact one_smul G (y.1 j)
  map_mul' g h := IsometryEquiv.ext fun u ↦ Quotient.inductionOn u fun y ↦ by
    refine Metric.ultralimitMk_congr _ _ (Eventually.of_forall fun j ↦ ?_)
    exact mul_smul g h (y.1 j)

/-- Action of `PaperLib.Group.paulinLimitActionHom` on an `ultralimitMk` point. -/
theorem paulinLimitActionHom_ultralimitMk_eq {ι G : Type*} [Group G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (r : ι → ℝ≥0) (X : ι → Type*) [∀ j, PseudoMetricSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, IsIsometricSMul G (X j)]
    (o : ∀ j, X j) (ω : Ultrafilter ι)
    (hbdd : ∀ s ∈ S, ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), (r j : ℝ) * dist (o j) (s • o j) ≤ M)
    (g : G) (y : ∀ j, Metric.ScaledMetric (r j) (X j))
    (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (Metric.ScaledMetric.ofVal (r j) (o j)) ≤ M)
    (hgy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι),
      dist (g • y j) (Metric.ScaledMetric.ofVal (r j) (o j)) ≤ M) :
    paulinLimitActionHom S hS r X o ω hbdd g (Metric.ultralimitMk y hy) =
      Metric.ultralimitMk (fun j ↦ g • y j) hgy :=
  Metric.ultralimitMk_congr _ hgy (Eventually.of_forall fun _ ↦ rfl)

/-- Ultralimit displacement distance formula for `PaperLib.Group.paulinLimitActionHom`. -/
theorem dist_ultralimitMk_paulinLimitActionHom {ι G : Type*} [Group G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (r : ι → ℝ≥0) (X : ι → Type*) [∀ j, PseudoMetricSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, IsIsometricSMul G (X j)]
    (o : ∀ j, X j) (ω : Ultrafilter ι)
    (hbdd : ∀ s ∈ S, ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), (r j : ℝ) * dist (o j) (s • o j) ≤ M)
    (g : G) (y : ∀ j, Metric.ScaledMetric (r j) (X j))
    (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (Metric.ScaledMetric.ofVal (r j) (o j)) ≤ M) :
    dist (Metric.ultralimitMk y hy)
        (paulinLimitActionHom S hS r X o ω hbdd g (Metric.ultralimitMk y hy)) =
      (ω : Filter ι).limUnder fun j ↦ (r j : ℝ) * dist (y j).val (g • (y j).val) := by
  have hgy := bounded_smul_ultralimitSeq S hS r X o ω hbdd g ⟨y, hy⟩
  rw [paulinLimitActionHom_ultralimitMk_eq S hS r X o ω hbdd g y hy hgy, Metric.dist_ultralimitMk]
  simp_rw [Metric.ScaledMetric.dist_eq, Metric.ScaledMetric.val_smul]

/-- **Paulin Extraction from Unbounded Near-Minimal Energy**: given a free ultrafilter `ω` on
`ℕ`, roughly geodesic $\delta_j$-hyperbolic isometric $G$-spaces `X j` with `(r j) * c j → 0`,
`(r j) * δ j → 0`, and near-minimal basepoints `o j` whose displacement energy diverges to `+∞`
with `(r j : ℝ) = (genDisplacementEnergy S (o j))⁻¹`, the rescaled ultralimit `T` is a nonempty
complete `Metric.IsRealTree` admitting an isometric $G$-action `ρ : G →* (T ≃ᵢ T)` with no global
fixed point (in fact, `∀ p : T, ∃ s ∈ S, 1 ≤ dist p (ρ s p)`). -/
theorem exists_isRealTree_action_no_globalFixedPoint_of_unbounded_energy
    {G : Type*} [Group G] (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (r : ℕ → ℝ≥0) [∀ j, NeZero (r j)]
    (X : ℕ → Type*) [∀ j, MetricSpace (X j)] [∀ j, MulAction G (X j)] [∀ j, IsIsometricSMul G (X j)]
    (o : ∀ j, X j) (ω : Ultrafilter ℕ) (hω : ω.IsFree) {c δ : ℕ → ℝ}
    (hc : ∀ᶠ j in (ω : Filter ℕ), Metric.IsRoughlyGeodesicWith (c j) (X j))
    (hδ : ∀ᶠ j in (ω : Filter ℕ), Metric.IsGromovHyperbolicWith (δ j) (X j))
    (hrc : Tendsto (fun j ↦ (r j : ℝ) * c j) (ω : Filter ℕ) (𝓝 0))
    (hrδ : Tendsto (fun j ↦ (r j : ℝ) * δ j) (ω : Filter ℕ) (𝓝 0))
    (hr_inv : ∀ᶠ j in (ω : Filter ℕ), (r j : ℝ) = (genDisplacementEnergy S (o j))⁻¹)
    (henergy : Tendsto (fun j ↦ genDisplacementEnergy S (o j)) (ω : Filter ℕ) atTop)
    (C₀ : ℝ)
    (hmin : ∀ᶠ j in (ω : Filter ℕ),
      ∀ x : X j, genDisplacementEnergy S (o j) ≤ genDisplacementEnergy S x + C₀) :
    let T := Metric.MetricUltralimit (fun j ↦ Metric.ScaledMetric (r j) (X j))
      (fun j ↦ Metric.ScaledMetric.ofVal (r j) (o j)) ω
    Metric.IsRealTree T ∧ CompleteSpace T ∧ Nonempty T ∧
      ∃ ρ : G →* (T ≃ᵢ T),
        (∀ p : T, ∃ s ∈ S, 1 ≤ dist p (ρ s p)) ∧ (∀ p : T, ∃ g : G, ρ g p ≠ p) := by
  have hr_zero : Tendsto (fun j ↦ (r j : ℝ)) (ω : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp henergy).congr' (hr_inv.mono fun _ h ↦ h.symm)
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    subst hEmp
    have hev : ∀ᶠ j in (ω : Filter ℕ), (1 : ℝ) ≤ 0 :=
      (henergy.eventually (Filter.eventually_ge_atTop 1)).mono fun j hj ↦ by
        simpa [genDisplacementEnergy_empty] using hj
    obtain ⟨_, h0⟩ := hev.exists
    linarith
  have htree : Metric.IsRealTree (Metric.MetricUltralimit (fun j ↦ Metric.ScaledMetric (r j) (X j))
      (fun j ↦ Metric.ScaledMetric.ofVal (r j) (o j)) ω) :=
    Metric.isRealTree_metricUltralimit_scaled hω hc hδ hr_zero hrc hrδ
  have hcomp : CompleteSpace (Metric.MetricUltralimit (fun j ↦ Metric.ScaledMetric (r j) (X j))
      (fun j ↦ Metric.ScaledMetric.ofVal (r j) (o j)) ω) :=
    Metric.completeSpace_metricUltralimit _ hω
  have he_pos : ∀ᶠ j in (ω : Filter ℕ), 0 < genDisplacementEnergy S (o j) :=
    henergy.eventually (Filter.eventually_gt_atTop 0)
  have hbdd : ∀ s ∈ S, ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ),
      (r j : ℝ) * dist (o j) (s • o j) ≤ M := fun s hs ↦ by
    refine ⟨1, ?_⟩
    filter_upwards [hr_inv, he_pos] with j hjr hje
    rw [hjr]
    calc (genDisplacementEnergy S (o j))⁻¹ * dist (o j) (s • o j)
        ≤ (genDisplacementEnergy S (o j))⁻¹ * genDisplacementEnergy S (o j) :=
          mul_le_mul_of_nonneg_left (dist_smul_le_genDisplacementEnergy hs (o j))
            (inv_nonneg.mpr hje.le)
      _ = 1 := inv_mul_cancel₀ hje.ne'
  let ρ := paulinLimitActionHom S hS r X o ω hbdd
  have hstep : ∀ p : Metric.MetricUltralimit (fun j ↦ Metric.ScaledMetric (r j) (X j))
      (fun j ↦ Metric.ScaledMetric.ofVal (r j) (o j)) ω,
      ∃ s ∈ S, 1 ≤ dist p (ρ s p) := fun p ↦ by
    obtain ⟨y, hy, rfl, -⟩ := Metric.exists_rep_forall_dist_le p
    have hex_s : ∀ j : ℕ, ∃ s ∈ S,
        genDisplacementEnergy S (y j).val = dist (y j).val (s • (y j).val) :=
      fun j ↦ exists_eq_genDisplacementEnergy hS_ne (y j).val
    obtain ⟨s, hsS, hs_ev⟩ := ultramem_finset_exists ω S
      (fun s j ↦ genDisplacementEnergy S (y j).val = dist (y j).val (s • (y j).val))
      (Eventually.of_forall fun j ↦ exists_eq_genDisplacementEnergy hS_ne (y j).val)
    refine ⟨s, hsS, ?_⟩
    rw [dist_ultralimitMk_paulinLimitActionHom]
    have hlow : Tendsto (fun j ↦ 1 - (r j : ℝ) * C₀) (ω : Filter ℕ) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hr_zero.mul_const C₀)
      rwa [zero_mul, sub_zero] at h
    have hhigh : Tendsto (fun j ↦ (r j : ℝ) * dist (y j).val (s • (y j).val)) (ω : Filter ℕ)
        (𝓝 ((ω : Filter ℕ).limUnder fun j ↦ (r j : ℝ) * dist (y j).val (s • (y j).val))) := by
      have hcongr : (fun j ↦ (r j : ℝ) * dist (y j).val (s • (y j).val)) =
          fun j ↦ dist (y j) (s • y j) := by
        ext j; rw [Metric.ScaledMetric.dist_eq, Metric.ScaledMetric.val_smul]
      rw [hcongr]
      exact Metric.tendsto_dist_ultralimitMk y (fun j ↦ s • y j) hy
        (bounded_smul_ultralimitSeq S hS r X o ω hbdd s ⟨y, hy⟩)
    refine le_of_tendsto_of_tendsto hlow hhigh ?_
    filter_upwards [hs_ev, hmin, hr_inv, he_pos] with j hjs hjmin hjr hje
    have h1 : genDisplacementEnergy S (o j) - C₀ ≤ dist (y j).val (s • (y j).val) := by
      linarith [hjmin (y j).val]
    have h2 := mul_le_mul_of_nonneg_left h1 (r j).coe_nonneg
    have h3 : (r j : ℝ) * (genDisplacementEnergy S (o j) - C₀) = 1 - (r j : ℝ) * C₀ := by
      rw [mul_sub, hjr, inv_mul_cancel₀ hje.ne']
    linarith
  refine ⟨htree, hcomp, inferInstance, ρ, hstep, fun p ↦ ?_⟩
  obtain ⟨s, -, hs1⟩ := hstep p
  exact ⟨s, fun heq ↦ by rw [heq, dist_self] at hs1; linarith⟩

end PaulinLimitAction

section OutAutEnergyAndMain

private noncomputable def natWordEnergy {G : Type*} [Group G]
    (S₀ : Set G) (S : Finset G) (Φ : MulAut G) (x : G) : ℕ :=
  if h : S.Nonempty then S.sup' h fun s ↦ cayleyWordLength S₀ (x⁻¹ * Φ s * x) else 0

private lemma natWordEnergy_conj {G : Type*} [Group G]
    (S₀ : Set G) (S : Finset G) (Φ₁ Φ₂ : MulAut G) (g : G)
    (hconj : ∀ s : G, Φ₂ s = g * Φ₁ s * g⁻¹) (x : G) :
    natWordEnergy S₀ S Φ₂ x = natWordEnergy S₀ S Φ₁ (g⁻¹ * x) := by
  by_cases hS : S.Nonempty
  · simp only [natWordEnergy, hS, ↓reduceDIte]
    congr 1; ext s
    rw [hconj s, show (g⁻¹ * x)⁻¹ * Φ₁ s * (g⁻¹ * x) = x⁻¹ * (g * Φ₁ s * g⁻¹) * x by group]
  · simp [natWordEnergy, hS]

private lemma range_natWordEnergy_eq_of_outAutMk_eq {G : Type*} [Group G]
    (S₀ : Set G) (S : Finset G) {Φ₁ Φ₂ : MulAut G}
    (h : MulAut.outAutMk G Φ₁ = MulAut.outAutMk G Φ₂) :
    Set.range (natWordEnergy S₀ S Φ₁) = Set.range (natWordEnergy S₀ S Φ₂) := by
  obtain ⟨g, hg⟩ := MulAut.outAutMk_eq_iff.mp h
  ext n
  simp only [Set.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨g * x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨g⁻¹ * x, ?_⟩⟩
  · rw [natWordEnergy_conj S₀ S Φ₁ Φ₂ g hg, inv_mul_cancel_left]; exact hx
  · rw [← natWordEnergy_conj S₀ S Φ₁ Φ₂ g hg]; exact hx

/-- Minimal word-displacement energy $\inf_{x \in G} \sup_{s \in S} d_{S_0}(x, \Phi(s) x)$ of an
outer automorphism class $\varphi \in \mathrm{Out}(G)$ relative to generating sets `S₀` and `S`.
-/
noncomputable def minWordDisplacementEnergy {G : Type*} [Group G]
    {S₀ : Set G} (_ : IsFiniteSymmGenSet S₀) (S : Finset G) (φ : MulAut.OutAut G) : ℝ :=
  Quotient.liftOn φ (fun Φ ↦ ((sInf (Set.range (natWordEnergy S₀ S Φ)) : ℕ) : ℝ))
    fun Φ₁ Φ₂ h ↦ by
      have hconj := range_natWordEnergy_eq_of_outAutMk_eq S₀ S
        (show MulAut.outAutMk G Φ₁ = MulAut.outAutMk G Φ₂ from Quotient.sound h)
      congr 1
      exact congrArg (sInf : Set ℕ → ℕ) hconj

/-- Definitional unfolding of `PaperLib.Group.minWordDisplacementEnergy` on
`MulAut.outAutMk G Φ`. -/
theorem minWordDisplacementEnergy_mk {G : Type*} [Group G]
    {S₀ : Set G} (hS₀ : IsFiniteSymmGenSet S₀) (S : Finset G) (Φ : MulAut G) :
    minWordDisplacementEnergy hS₀ S (MulAut.outAutMk G Φ) =
      ((sInf (Set.range fun x : G ↦
        if h : S.Nonempty then S.sup' h fun s ↦ cayleyWordLength S₀ (x⁻¹ * Φ s * x) else 0) :
        ℕ) : ℝ) := by
  rfl

/-- Definitional characterization of `PaperLib.Group.minWordDisplacementEnergy`. -/
theorem minWordDisplacementEnergy_def {G : Type*} [Group G]
    {S₀ : Set G} (hS₀ : IsFiniteSymmGenSet S₀) (S : Finset G) (Φ : MulAut G) :
    minWordDisplacementEnergy hS₀ S (QuotientGroup.mk Φ) =
      ((sInf (Set.range fun x : G ↦
        if h : S.Nonempty then S.sup' h fun s ↦ cayleyWordLength S₀ (x⁻¹ * Φ s * x) else 0) :
        ℕ) : ℝ) := by
  rfl

/-- `PaperLib.Group.minWordDisplacementEnergy` is always nonnegative. -/
theorem minWordDisplacementEnergy_nonneg {G : Type*} [Group G]
    {S₀ : Set G} (hS₀ : IsFiniteSymmGenSet S₀) (S : Finset G) (φ : MulAut.OutAut G) :
    0 ≤ minWordDisplacementEnergy hS₀ S φ := by
  rcases MulAut.outAutMk_surjective G φ with ⟨Φ, rfl⟩
  rw [minWordDisplacementEnergy_mk]
  exact Nat.cast_nonneg _

/-- Every automorphism `Φ : MulAut G` attains `minWordDisplacementEnergy` at some basepoint
`x₀ : G`, with universal lower bound over all `x : G`. -/
theorem exists_eq_minWordDisplacementEnergy {G : Type*} [Group G]
    {S₀ : Set G} (hS₀ : IsFiniteSymmGenSet S₀) (S : Finset G) (Φ : MulAut G) :
    ∃ x₀ : G,
      (if h : S.Nonempty then S.sup' h (fun s ↦ (cayleyWordDist S₀ x₀ (Φ s * x₀) : ℝ)) else 0) =
        minWordDisplacementEnergy hS₀ S (MulAut.outAutMk G Φ) ∧
      ∀ x : G, minWordDisplacementEnergy hS₀ S (MulAut.outAutMk G Φ) ≤
        (if h : S.Nonempty then S.sup' h (fun s ↦ (cayleyWordDist S₀ x (Φ s * x) : ℝ)) else 0) := by
  have hmem := Nat.sInf_mem (Set.range_nonempty (natWordEnergy S₀ S Φ))
  obtain ⟨x₀, hx₀⟩ := hmem
  have hval : ∀ x : G,
      (if h : S.Nonempty then S.sup' h (fun s ↦ (cayleyWordDist S₀ x (Φ s * x) : ℝ)) else 0) =
        (natWordEnergy S₀ S Φ x : ℝ) := fun x ↦ by
    by_cases hS : S.Nonempty
    · rw [dite_eq_left hS]
      simp only [natWordEnergy, hS, ↓reduceDIte]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro s hs
        rw [cayleyWordDist_def, show x⁻¹ * (Φ s * x) = x⁻¹ * Φ s * x by group]
        exact_mod_cast Finset.le_sup' (fun s ↦ cayleyWordLength S₀ (x⁻¹ * Φ s * x)) hs
      · obtain ⟨s, hs, hsup⟩ :=
          Finset.exists_mem_eq_sup' hS (fun s ↦ cayleyWordLength S₀ (x⁻¹ * Φ s * x))
        rw [hsup]
        have hle := Finset.le_sup' (fun s ↦ (cayleyWordDist S₀ x (Φ s * x) : ℝ)) hs
        rwa [cayleyWordDist_def, show x⁻¹ * (Φ s * x) = x⁻¹ * Φ s * x by group] at hle
    · rw [dite_eq_right hS]
      simp [natWordEnergy, hS]
  refine ⟨x₀, ?_, fun x ↦ ?_⟩
  · rw [hval x₀, hx₀, minWordDisplacementEnergy_mk]
    rfl
  · rw [hval x, minWordDisplacementEnergy_mk]
    exact Nat.cast_le.mpr (Nat.sInf_le ⟨x, rfl⟩)

/-- Sublevel sets of `PaperLib.Group.minWordDisplacementEnergy` in `MulAut.OutAut G` are finite
whenever `S : Finset G` generates `G`. -/
theorem finite_outAut_minWordDisplacementEnergy_le {G : Type*} [Group G]
    {S₀ : Set G} (hS₀ : IsFiniteSymmGenSet S₀)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) (B : ℝ) :
    {φ : MulAut.OutAut G | minWordDisplacementEnergy hS₀ S φ ≤ B}.Finite := by
  classical
  let K : ℕ := ⌊max B 0⌋₊
  let ballFin : Finite (cayleyBall S₀ K) := (finite_cayleyBall hS₀.finite K).to_subtype
  have hlift : ∀ φ : {φ : MulAut.OutAut G // minWordDisplacementEnergy hS₀ S φ ≤ B},
      ∃ Ψ : MulAut G, MulAut.outAutMk G Ψ = φ.1 ∧
        ∀ s ∈ S, Ψ s ∈ cayleyBall S₀ K := by
    rintro ⟨φ, hφ⟩
    rcases MulAut.outAutMk_surjective G φ with ⟨Φ, rfl⟩
    obtain ⟨x₀, hx₀, -⟩ := exists_eq_minWordDisplacementEnergy hS₀ S Φ
    let Ψ : MulAut G := MulAut.conj x₀⁻¹ * Φ
    refine ⟨Ψ, ?_, fun s hs ↦ ?_⟩
    · rw [map_mul, MulAut.outAutMk_conj, one_mul]
    · rw [← hS₀.cayleyWordLength_le_iff]
      change cayleyWordLength S₀ (x₀⁻¹ * Φ s * x₀⁻¹⁻¹) ≤ K
      rw [inv_inv]
      have hS_ne : S.Nonempty := ⟨s, hs⟩
      have hleB : (cayleyWordDist S₀ x₀ (Φ s * x₀) : ℝ) ≤ B := by
        have hsup : (cayleyWordDist S₀ x₀ (Φ s * x₀) : ℝ) ≤
            S.sup' hS_ne (fun s' ↦ (cayleyWordDist S₀ x₀ (Φ s' * x₀) : ℝ)) :=
          Finset.le_sup' (fun s' ↦ (cayleyWordDist S₀ x₀ (Φ s' * x₀) : ℝ)) hs
        have hsup_eq : S.sup' hS_ne (fun s' ↦ (cayleyWordDist S₀ x₀ (Φ s' * x₀) : ℝ)) =
            minWordDisplacementEnergy hS₀ S (MulAut.outAutMk G Φ) := by
          rw [dite_eq_left hS_ne] at hx₀
          exact hx₀
        linarith
      have hlen_le : (cayleyWordLength S₀ (x₀⁻¹ * Φ s * x₀) : ℝ) ≤ max B 0 := by
        rw [cayleyWordDist_def, show x₀⁻¹ * (Φ s * x₀) = x₀⁻¹ * Φ s * x₀ by group] at hleB
        exact hleB.trans (le_max_left B 0)
      exact (Nat.le_floor_iff (le_max_right B 0)).mpr hlen_le
  choose Ψ hΨ_mk hΨ_ball using hlift
  let f : {φ : MulAut.OutAut G // minWordDisplacementEnergy hS₀ S φ ≤ B} →
      (S → cayleyBall S₀ K) :=
    fun φ s ↦ ⟨Ψ φ s.1, hΨ_ball φ s.1 s.2⟩
  have hinj : Function.Injective f := by
    intro φ₁ φ₂ hfeq
    have hmon : (Ψ φ₁).toMonoidHom = (Ψ φ₂).toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense (s := (S : Set G)) hS
      intro s hs
      exact congrArg Subtype.val (congrFun hfeq ⟨s, hs⟩)
    have heq_aut : Ψ φ₁ = Ψ φ₂ := MulEquiv.toMonoidHom_injective hmon
    apply Subtype.ext
    rw [← hΨ_mk φ₁, ← hΨ_mk φ₂, heq_aut]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

private structure TwistedLeft (G : Type*) [Mul G] (Φ : MulAut G) where
  val : G

@[instance_reducible]
private noncomputable def twistedLeftMetric {G : Type*} [Group G] {S₀ : Set G}
    (hS₀ : IsFiniteSymmGenSet S₀) (Φ : MulAut G) : MetricSpace (TwistedLeft G Φ) :=
  let _ : MetricSpace G := hS₀.wordMetricSpace
  { dist := fun x y ↦ dist x.val y.val
    dist_self := fun x ↦ dist_self x.val
    dist_comm := fun x y ↦ dist_comm x.val y.val
    dist_triangle := fun x y z ↦ dist_triangle x.val y.val z.val
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      cases x; cases y
      congr 1
      exact eq_of_dist_eq_zero h }

@[instance_reducible]
private def twistedLeftMulAction {G : Type*} [Group G] (Φ : MulAut G) :
    MulAction G (TwistedLeft G Φ) where
  smul g x := ⟨Φ g * x.val⟩
  one_smul x := by
    cases x with
    | mk v =>
      change (⟨Φ 1 * v⟩ : TwistedLeft G Φ) = ⟨v⟩
      simp
  mul_smul g h x := by
    cases x with
    | mk v =>
      change (⟨Φ (g * h) * v⟩ : TwistedLeft G Φ) = ⟨Φ g * (Φ h * v)⟩
      simp [map_mul, mul_assoc]

private lemma twistedLeft_isIsometricSMul {G : Type*} [Group G] {S₀ : Set G}
    (hS₀ : IsFiniteSymmGenSet S₀) (Φ : MulAut G) :
    @IsIsometricSMul G (TwistedLeft G Φ) (twistedLeftMetric hS₀ Φ).toPseudoEMetricSpace
      (twistedLeftMulAction Φ).toSMul := by
  let _ := twistedLeftMetric hS₀ Φ
  let _ := twistedLeftMulAction Φ
  refine ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ ?_⟩
  change (cayleyWordDist S₀ (Φ g * x.val) (Φ g * y.val) : ℝ) =
    (cayleyWordDist S₀ x.val y.val : ℝ)
  rw [cayleyWordDist_mul_left]

/-- **Paulin's Theorem**: every word-hyperbolic group `G` (`TauCeti.IsWordHyperbolicGroup G`)
whose outer automorphism group `MulAut.OutAut G` is infinite admits an isometric action
`ρ : G →* (T ≃ᵢ T)` on a nonempty complete `Metric.IsRealTree T` (in the same universe as `G`)
with no global fixed point (`∀ p : T, ∃ g : G, ρ g p ≠ p`). -/
theorem exists_isRealTree_no_globalFixedPoint_of_infinite_outAut
    {G : Type u} [Group G] (hG : TauCeti.IsWordHyperbolicGroup G)
    (hInf : Infinite (MulAut.OutAut G)) :
    ∃ (T : Type u) (_ : MetricSpace T) (_ : CompleteSpace T) (_ : Nonempty T)
      (_ : Metric.IsRealTree T) (ρ : G →* (T ≃ᵢ T)), ∀ p : T, ∃ g : G, ρ g p ≠ p := by
  classical
  rcases hG with ⟨_, S₀, hS₀, hHyp⟩
  let _ : MetricSpace G := hS₀.wordMetricSpace
  obtain ⟨δ, hδ⟩ := @Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith G
    hS₀.wordMetricSpace.toPseudoMetricSpace hHyp
  let S : Finset G := hS₀.finite.toFinset
  have hS_cl : Subgroup.closure (S : Set G) = ⊤ := by
    simpa only [S, Set.Finite.coe_toFinset] using hS₀.closure_eq_top
  have hS_ne : S.Nonempty := ⟨1, (hS₀.finite.mem_toFinset).mpr hS₀.one_mem⟩
  have hex_phi : ∀ j : ℕ, ∃ φ : MulAut.OutAut G,
      ((j : ℝ) + 1) < minWordDisplacementEnergy hS₀ S φ := fun j ↦ by
    have hfin := finite_outAut_minWordDisplacementEnergy_le hS₀ S hS_cl ((j : ℝ) + 1)
    by_contra! hle
    have hsub : (Set.univ : Set (MulAut.OutAut G)) ⊆
        {φ : MulAut.OutAut G | minWordDisplacementEnergy hS₀ S φ ≤ (j : ℝ) + 1} :=
      fun φ _ ↦ hle φ
    exact Infinite.not_finite (Set.finite_univ_iff.mp (hfin.subset hsub))
  choose φ hφ using hex_phi
  have hex_aut : ∀ j : ℕ, ∃ Φ : MulAut G, MulAut.outAutMk G Φ = φ j :=
    fun j ↦ MulAut.outAutMk_surjective G (φ j)
  choose Φ hΦ using hex_aut
  have hex_base : ∀ j : ℕ, ∃ o₀ : G,
      (S.sup' hS_ne fun s ↦ (cayleyWordDist S₀ o₀ (Φ j s * o₀) : ℝ)) =
        minWordDisplacementEnergy hS₀ S (φ j) ∧
      ∀ x : G, minWordDisplacementEnergy hS₀ S (φ j) ≤
        (S.sup' hS_ne fun s ↦ (cayleyWordDist S₀ x (Φ j s * x) : ℝ)) := fun j ↦ by
    obtain ⟨o₀, ho₀, hmin₀⟩ := exists_eq_minWordDisplacementEnergy hS₀ S (Φ j)
    rw [dite_eq_left hS_ne, hΦ j] at ho₀
    refine ⟨o₀, ho₀, fun x ↦ ?_⟩
    have hx := hmin₀ x
    rwa [dite_eq_left hS_ne, hΦ j] at hx
  choose o₀ ho₀ hmin₀ using hex_base
  let X : ℕ → Type u := fun j ↦ TwistedLeft G (Φ j)
  let instM : ∀ j, MetricSpace (X j) := fun j ↦ twistedLeftMetric hS₀ (Φ j)
  let instAct : ∀ j, MulAction G (X j) := fun j ↦ twistedLeftMulAction (Φ j)
  let instIsom : ∀ j, @IsIsometricSMul G (X j) (instM j).toPseudoEMetricSpace
      (instAct j).toSMul := fun j ↦ twistedLeft_isIsometricSMul hS₀ (Φ j)
  let o : ∀ j, X j := fun j ↦ ⟨o₀ j⟩
  have hE_eq : ∀ (j : ℕ) (x : X j),
      @genDisplacementEnergy G (X j) (instM j).toPseudoMetricSpace (instAct j).toSMul S x =
        S.sup' hS_ne fun s ↦ (cayleyWordDist S₀ x.val (Φ j s * x.val) : ℝ) := fun j x ↦ by
    rw [@genDisplacementEnergy_def G (X j) (instM j).toPseudoMetricSpace (instAct j).toSMul,
      dite_eq_left hS_ne]
    rfl
  have hE_pos : ∀ j : ℕ, 0 < minWordDisplacementEnergy hS₀ S (φ j) := fun j ↦
    lt_trans (by positivity) (hφ j)
  let r : ℕ → ℝ≥0 := fun j ↦ ⟨(minWordDisplacementEnergy hS₀ S (φ j))⁻¹,
    inv_nonneg.mpr (hE_pos j).le⟩
  have instNZ : ∀ j, NeZero (r j) := fun j ↦ ⟨by
    intro hr0
    have hval : (r j : ℝ) = 0 := congrArg NNReal.toReal hr0
    change (minWordDisplacementEnergy hS₀ S (φ j))⁻¹ = 0 at hval
    exact (inv_ne_zero (hE_pos j).ne') hval⟩
  let ω := Filter.hyperfilter ℕ
  have hω : ω.IsFree := Ultrafilter.isFree_hyperfilter ℕ
  have hc_rg : ∀ j : ℕ, @Metric.IsRoughlyGeodesicWith 0 (X j) (instM j).toPseudoMetricSpace :=
    fun j ↦ by
      let _ := instM j
      refine ⟨le_rfl, fun x y ↦ ?_⟩
      obtain ⟨N, γ, h0, hN, hγ⟩ := hS₀.isRoughlyGeodesicWith_zero.2 x.val y.val
      refine ⟨N, fun k ↦ ⟨γ k⟩, ?_, ?_, fun a b hab hbN ↦ ?_⟩
      · cases x; simp [h0]
      · cases y; simp [hN]
      · exact hγ hab hbN
  have hδ_hyp : ∀ j : ℕ, @Metric.IsGromovHyperbolicWith δ (X j) (instM j).toPseudoMetricSpace :=
    fun j ↦ by
      let _ := instM j
      refine ⟨hδ.nonneg, fun w x y z ↦ ?_⟩
      have h := hδ.le_gromovProduct w.val x.val y.val z.val
      simp only [Metric.gromovProduct_eq] at h ⊢
      exact h
  have henergy_top : Tendsto (fun j ↦ @genDisplacementEnergy G (X j)
      (instM j).toPseudoMetricSpace (instAct j).toSMul S (o j)) (ω : Filter ℕ) atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    refine hω.le_atTop (Filter.eventually_atTop.mpr ⟨⌈max B 0⌉₊, fun j hj ↦ ?_⟩)
    rw [hE_eq j (o j), ho₀ j]
    have hle : B ≤ (j : ℝ) + 1 := by
      have h1 : B ≤ max B 0 := le_max_left B 0
      have h2 : max B 0 ≤ (⌈max B 0⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈max B 0⌉₊ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      linarith
    exact hle.trans (hφ j).le
  have hr_inv : ∀ᶠ j in (ω : Filter ℕ), (r j : ℝ) =
      (@genDisplacementEnergy G (X j) (instM j).toPseudoMetricSpace
        (instAct j).toSMul S (o j))⁻¹ :=
    Eventually.of_forall fun j ↦ by rw [hE_eq j (o j), ho₀ j]; rfl
  have hr_zero : Tendsto (fun j ↦ (r j : ℝ)) (ω : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp henergy_top).congr' (hr_inv.mono fun _ h ↦ h.symm)
  have hrc : Tendsto (fun j ↦ (r j : ℝ) * (0 : ℝ)) (ω : Filter ℕ) (𝓝 0) := by
    simp
  have hrδ : Tendsto (fun j ↦ (r j : ℝ) * δ) (ω : Filter ℕ) (𝓝 0) := by
    simpa only [zero_mul] using hr_zero.mul_const δ
  have hmin : ∀ᶠ j in (ω : Filter ℕ), ∀ x : X j,
      @genDisplacementEnergy G (X j) (instM j).toPseudoMetricSpace (instAct j).toSMul S (o j) ≤
        @genDisplacementEnergy G (X j) (instM j).toPseudoMetricSpace (instAct j).toSMul S x + 0 :=
    Eventually.of_forall fun j x ↦ by
      rw [hE_eq j (o j), hE_eq j x, ho₀ j, add_zero]
      exact hmin₀ j x.val
  obtain ⟨htree, hcomp, hne, ρ, -, hnofix⟩ :=
    @exists_isRealTree_action_no_globalFixedPoint_of_unbounded_energy G _ S hS_cl r instNZ X
      instM instAct instIsom o ω hω (fun _ ↦ 0) (fun _ ↦ δ) (Eventually.of_forall hc_rg)
      (Eventually.of_forall hδ_hyp) hrc hrδ hr_inv henergy_top 0 hmin
  exact ⟨_, _, hcomp, hne, htree, ρ, hnofix⟩

end OutAutEnergyAndMain

section Witnesses

private lemma cayleyWordLength_freeGroupFin2 (w : FreeGroup (Fin 2)) :
    cayleyWordLength freeGroupFin2SymmGenSet w = w.toWord.length := by
  refine le_antisymm ?_ ?_
  · have hm : ∀ L : List (Fin 2 × Bool),
        FreeGroup.mk L ∈ cayleyBall freeGroupFin2SymmGenSet L.length := fun L ↦ by
      induction L with
      | nil => exact one_mem_cayleyBall one_mem_freeGroupFin2SymmGenSet 0
      | cons p L' ih =>
        have hp : FreeGroup.mk [p] ∈ freeGroupFin2SymmGenSet := by
          rcases p with ⟨i, b⟩
          fin_cases i <;> cases b <;>
            exact mem_freeGroupFin2SymmGenSet_iff.mpr (by simp [FreeGroup.of, FreeGroup.invRev])
        rw [List.length_cons, add_comm]
        change FreeGroup.mk [p] * FreeGroup.mk L' ∈
          cayleyBall freeGroupFin2SymmGenSet (1 + L'.length)
        rw [cayleyBall_add]
        exact ⟨FreeGroup.mk [p], by simpa using hp, FreeGroup.mk L', ih, rfl⟩
    have hmk := hm w.toWord
    rw [FreeGroup.mk_toWord] at hmk
    exact cayleyWordLength_le_of_mem hmk
  · have hb : ∀ (n : ℕ) (u : FreeGroup (Fin 2)),
        u ∈ cayleyBall freeGroupFin2SymmGenSet n → u.toWord.length ≤ n := fun n ↦ by
      induction n with
      | zero => intro u hu; rw [cayleyBall_zero, Set.mem_singleton_iff] at hu; subst hu; simp
      | succ n ih =>
        intro u hu
        rw [cayleyBall_succ] at hu
        obtain ⟨a, ha, s, hs, rfl⟩ := hu
        have hs_len : s.toWord.length ≤ 1 := by
          rcases mem_freeGroupFin2SymmGenSet_iff.mp hs with ⟨_, rfl⟩ | ⟨_, h⟩ | rfl
          · simp
          · rw [← inv_inv s, ← h]; simp
          · simp
        rw [FreeGroup.toWord_mul]
        exact FreeGroup.reduce.red.length_le.trans
          (by rw [List.length_append]; have := ih a ha; omega)
    exact hb _ w (isFiniteSymmGenSet_freeGroupFin2SymmGenSet.mem_cayleyBall_cayleyWordLength w)

/-- Positive witness: `FreeGroup (Fin 2)` is word-hyperbolic (`TauCeti.IsWordHyperbolicGroup`).
-/
theorem isWordHyperbolicGroup_freeGroup_fin_two :
    TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)) := by
  have hS := isFiniteSymmGenSet_freeGroupFin2SymmGenSet
  refine ⟨hS.fg, freeGroupFin2SymmGenSet, hS, ?_⟩
  let _ : MetricSpace (FreeGroup (Fin 2)) := hS.wordMetricSpace
  have hdist : ∀ u v : FreeGroup (Fin 2), dist u v = ((u⁻¹ * v).toWord.length : ℝ) := fun u v ↦ by
    change (cayleyWordDist freeGroupFin2SymmGenSet u v : ℝ) = _
    rw [cayleyWordDist_def, cayleyWordLength_freeGroupFin2]
  have h0 : Metric.IsGromovHyperbolicWith 0 (FreeGroup (Fin 2)) := by
    rw [← mul_zero 2]
    refine Metric.IsGromovHyperbolicWith.of_basepoint le_rfl (1 : FreeGroup (Fin 2)) fun x y z ↦ ?_
    have hgp : ∀ u v : FreeGroup (Fin 2), Metric.gromovProduct (1 : FreeGroup (Fin 2)) u v =
        (List.commonPrefixLength u.toWord v.toWord : ℝ) := fun u v ↦ by
      rw [Metric.gromovProduct_eq, hdist 1 u, hdist 1 v, hdist u v, inv_one, one_mul, one_mul]
      have hlenR : ((u⁻¹ * v).toWord.length : ℝ) +
          2 * (List.commonPrefixLength u.toWord v.toWord : ℝ) =
          (u.toWord.length : ℝ) + (v.toWord.length : ℝ) := by
        exact_mod_cast FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength u v
      linarith
    rw [sub_zero, hgp x y, hgp y z, hgp x z]
    exact_mod_cast List.min_commonPrefixLength_le x.toWord y.toWord z.toWord
  exact h0.isGromovHyperbolic

private def shearAut (n : ℕ) : MulAut (FreeGroup (Fin 2)) where
  toFun := FreeGroup.lift fun i ↦
    if i = 0 then FreeGroup.of 0 * FreeGroup.of 1 ^ (n : ℤ) else FreeGroup.of 1
  invFun := FreeGroup.lift fun i ↦
    if i = 0 then FreeGroup.of 0 * FreeGroup.of 1 ^ (-(n : ℤ)) else FreeGroup.of 1
  left_inv := fun w ↦ by
    have hid : (FreeGroup.lift (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i
      simp
    have hcomp : (FreeGroup.lift fun i : Fin 2 ↦
        if i = 0 then FreeGroup.of 0 * FreeGroup.of 1 ^ (-(n : ℤ)) else FreeGroup.of 1).comp
        (FreeGroup.lift fun i : Fin 2 ↦
          if i = 0 then FreeGroup.of 0 * FreeGroup.of 1 ^ (n : ℤ) else FreeGroup.of 1) =
        FreeGroup.lift FreeGroup.of := by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i <;> simp [mul_assoc]
    simpa [MonoidHom.comp_apply, hid] using DFunLike.congr_fun hcomp w
  right_inv := fun w ↦ by
    have hid : (FreeGroup.lift (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i
      simp
    have hcomp : (FreeGroup.lift fun i : Fin 2 ↦
        if i = 0 then FreeGroup.of 0 * FreeGroup.of 1 ^ (n : ℤ) else FreeGroup.of 1).comp
        (FreeGroup.lift fun i : Fin 2 ↦
          if i = 0 then FreeGroup.of 0 * FreeGroup.of 1 ^ (-(n : ℤ)) else FreeGroup.of 1) =
        FreeGroup.lift FreeGroup.of := by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i <;> simp [mul_assoc]
    simpa [MonoidHom.comp_apply, hid] using DFunLike.congr_fun hcomp w
  map_mul' := map_mul _

/-- Positive witness: `MulAut.OutAut (FreeGroup (Fin 2))` is infinite, witnessed via the
abelianization shear family $x_0 \mapsto x_0 x_1^n$, $x_1 \mapsto x_1$. -/
theorem infinite_outAut_freeGroup_fin_two : Infinite (MulAut.OutAut (FreeGroup (Fin 2))) := by
  let proj : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i ↦ if i = 1 then Multiplicative.ofAdd (1 : ℤ) else 1
  let abProj : _root_.Group.Abelianization (FreeGroup (Fin 2)) →* Multiplicative ℤ :=
    _root_.Group.Abelianization.lift proj
  refine Infinite.of_injective (fun n : ℕ ↦ MulAut.outAutMk (FreeGroup (Fin 2)) (shearAut n)) ?_
  intro m n hmn
  have hAb := congrArg
    (fun φ ↦ abProj (MulAut.OutAut.toAbelianizationAut (FreeGroup (Fin 2)) φ
      (_root_.Group.Abelianization.of (FreeGroup.of 0)))) hmn
  simp only [MulAut.outAutMk_apply, MulAut.OutAut.toAbelianizationAut_mk,
    _root_.Group.abelianizationCongr_of, abProj, _root_.Group.Abelianization.lift_apply_of] at hAb
  have heval : ∀ k : ℕ, proj (shearAut k (FreeGroup.of 0)) = Multiplicative.ofAdd (k : ℤ) :=
    fun k ↦ by
      simp only [shearAut, proj, MulEquiv.coe_mk, Equiv.coe_fn_mk, FreeGroup.lift_apply_of,
        Fin.isValue, ↓reduceIte, map_mul, map_zpow, zero_ne_one]
      exact Multiplicative.toAdd.injective (by simp)
  rw [heval m, heval n] at hAb
  exact Int.natCast_inj.mp (Multiplicative.ofAdd.injective hAb)

/-- Nontrivial positive witness for Paulin's theorem: `FreeGroup (Fin 2)` admits an isometric
action `ρ` on a nonempty complete `Metric.IsRealTree T` with no global fixed point. -/
theorem exists_isRealTree_no_globalFixedPoint_freeGroup_fin_two :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompleteSpace T) (_ : Nonempty T)
      (_ : Metric.IsRealTree T) (ρ : FreeGroup (Fin 2) →* (T ≃ᵢ T)),
      ∀ p : T, ∃ g : FreeGroup (Fin 2), ρ g p ≠ p :=
  exists_isRealTree_no_globalFixedPoint_of_infinite_outAut
    isWordHyperbolicGroup_freeGroup_fin_two infinite_outAut_freeGroup_fin_two

/-- Sharp negative witness: `Multiplicative ℤ` is word-hyperbolic, yet its outer automorphism
group `MulAut.OutAut (Multiplicative ℤ)` is finite
(`¬ Infinite (MulAut.OutAut (Multiplicative ℤ))`). -/
theorem not_infinite_outAut_multiplicative_int :
    ¬ Infinite (MulAut.OutAut (Multiplicative ℤ)) := by
  intro hInf
  have hAutInf : Infinite (MulAut (Multiplicative ℤ)) :=
    (MulAut.outAutMulEquivOfCommGroup (Multiplicative ℤ)).toEquiv.infinite_iff.mp hInf
  let f : MulAut (Multiplicative ℤ) → Bool :=
    fun Φ ↦ decide (Multiplicative.toAdd (Φ (Multiplicative.ofAdd 1)) = 1)
  have hunit : ∀ Φ : MulAut (Multiplicative ℤ),
      Multiplicative.toAdd (Φ (Multiplicative.ofAdd 1)) = 1 ∨
      Multiplicative.toAdd (Φ (Multiplicative.ofAdd 1)) = -1 := fun Φ ↦ by
    let a : ℤ := Multiplicative.toAdd (Φ (Multiplicative.ofAdd 1))
    let b : ℤ := Multiplicative.toAdd (Φ.symm (Multiplicative.ofAdd 1))
    have hpow : ∀ (Ψ : MulAut (Multiplicative ℤ)) (k : ℤ),
        Ψ (Multiplicative.ofAdd k) =
          Multiplicative.ofAdd (k * Multiplicative.toAdd (Ψ (Multiplicative.ofAdd 1))) := by
      intro Ψ k
      have hk : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ℤ)) ^ k :=
        Multiplicative.toAdd.injective (by simp)
      rw [hk, map_zpow]
      exact Multiplicative.toAdd.injective (by simp)
    have hab : b * a = 1 := by
      have heq := Φ.apply_symm_apply (Multiplicative.ofAdd (1 : ℤ))
      have hsym : Φ.symm (Multiplicative.ofAdd 1) = Multiplicative.ofAdd b :=
        Multiplicative.toAdd.injective rfl
      rw [hsym, hpow Φ b] at heq
      exact Multiplicative.ofAdd.injective heq
    exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab).imp (fun h ↦ h.2) (fun h ↦ h.2)
  have hinj : Function.Injective f := by
    intro Φ₁ Φ₂ hfeq
    have h1 : Φ₁ (Multiplicative.ofAdd (1 : ℤ)) = Φ₂ (Multiplicative.ofAdd (1 : ℤ)) := by
      rcases hunit Φ₁ with h₁ | h₁ <;> rcases hunit Φ₂ with h₂ | h₂
      · exact Multiplicative.toAdd.injective (h₁.trans h₂.symm)
      · simp [f, h₁, h₂] at hfeq
      · simp [f, h₁, h₂] at hfeq
      · exact Multiplicative.toAdd.injective (h₁.trans h₂.symm)
    ext x
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) :=
      Multiplicative.toAdd.injective (by simp)
    conv_lhs => rw [hx, map_zpow, h1]
    conv_rhs => rw [hx, map_zpow]
  exact hAutInf.not_finite (Finite.of_injective f hinj)

end Witnesses

end Group

end PaperLib
