module

public import PaperLib.Geometry.Hyperbolic.CarrierGraph.Decomposition
public import PaperLib.Geometry.Hyperbolic.ClosedManifold
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Concrete Geodesic Carrier Graphs and Universal-Cover Elevations

Concrete geometric realization of finite geodesic carrier multigraphs on closed hyperbolic
$(m + 1)$-manifolds $M = \Gamma \backslash \mathbb{H}^{m+1}$.

We establish:
1. **Constant-speed geodesics and relative length outside convex sets** (`IsConstSpeedGeodesic`,
   `geodesicOutsideLength`): endpoints, continuity, isometry equivariance, orientation reversal,
   and four geometric inequalities/identities outside pairs of closed geodesically convex sets.
2. **Holonomy set stabilizers** (`setStab`): equivariance and monotonicity.
3. **Concrete voltage/covering `CarrierGraph`**: a finite connected multigraph `(graph, orient)`
   equipped solely with vertex lifts `vertexLift : V → HypSpace m`, edge holonomy
   `edgeHolonomy : E → M.subgroup`, and connectedness of the universal-cover multigraph
   `liftGraphAux graph orient edgeHolonomy graph` ($\pi_1$-surjectivity).
4. **Under standard Lean axioms, universal-cover elevation and decomposition theorems**: edge
   lengths via hyperbolic
   distance, clamped constant-speed edge geodesics via `catZeroGeodesic`, geometric realization
   `realize`, intrinsic component stabilizer `compStab`, deck action `smulLift`, Stallings $2$-core
   stabilizer/uniqueness/monotonicity laws, tree elevation trivial stabilizer and diameter bound,
   and the single-edge Bass–Serre geometric and stabilizer decomposition.

## Main declarations

* `TauCeti.IsConstSpeedGeodesic`, `TauCeti.geodesicOutsideLength`
* `TauCeti.setStab`
* `TauCeti.CarrierGraph`, `TauCeti.CarrierGraph.liftGraph`, `TauCeti.CarrierGraph.IsLiftComp`,
  `TauCeti.CarrierGraph.smulLift`, `TauCeti.CarrierGraph.compStab`,
  `TauCeti.CarrierGraph.edgeLength`, `TauCeti.CarrierGraph.baseEdgeGeodesic`,
  `TauCeti.CarrierGraph.edgeGeodesic`, `TauCeti.CarrierGraph.orientedEdgeGeodesic`,
  `TauCeti.CarrierGraph.IsEdgeLift`, `TauCeti.CarrierGraph.realize`
* `TauCeti.CarrierGraph.compStab_twoCore_eq`, `TauCeti.CarrierGraph.twoCore_liftComp_unique_in`,
  `TauCeti.CarrierGraph.twoCore_liftComp_le_of_le`, `TauCeti.CarrierGraph.tree_liftComp_props`,
  `TauCeti.CarrierGraph.singleEdge_liftComp_decomp`
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Graph InnerProductSpace Pointwise

open PaperLib.Geometry.Hyperbolic
namespace TauCeti

/-! ### 1. Constant-Speed Geodesics and Relative Length Outside Convex Sets -/

section GeodesicOutsideLength

variable {m : ℕ}

/-- A curve $\sigma : [0, 1] \to \mathbb{H}^{m+1}$ is a constant-speed geodesic segment of length
$\ell \ge 0$ if $d(\sigma(s), \sigma(t)) = |t - s| \cdot \ell$ for all $s, t \in [0, 1]$. -/
def IsConstSpeedGeodesic (σ : ℝ → HypSpace m) (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (σ s) (σ t) = |t - s| * ℓ

theorem isConstSpeedGeodesic_def (σ : ℝ → HypSpace m) (ℓ : ℝ) :
    IsConstSpeedGeodesic σ ℓ =
      (0 ≤ ℓ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (σ s) (σ t) = |t - s| * ℓ) := rfl

@[simp, grind =] theorem isConstSpeedGeodesic_iff {σ : ℝ → HypSpace m} {ℓ : ℝ} :
    IsConstSpeedGeodesic σ ℓ ↔
      0 ≤ ℓ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (σ s) (σ t) = |t - s| * ℓ :=
  Iff.rfl

/-- A constant-speed geodesic segment of length $\ell$ satisfies $d(\sigma(0), \sigma(1)) = \ell$.
-/
theorem IsConstSpeedGeodesic.dist_endpoints {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) : dist (σ 0) (σ 1) = ℓ := by
  simpa using hσ.2 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)

/-- Every constant-speed geodesic segment is a `TauCeti.IsGeodesicSegment` between its endpoints.
-/
theorem IsConstSpeedGeodesic.isGeodesicSegment {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) : IsGeodesicSegment σ (σ 0) (σ 1) :=
  ⟨rfl, rfl, fun s hs t ht ↦ by rw [hσ.dist_endpoints, hσ.2 s hs t ht, abs_sub_comm]⟩

/-- The canonical geodesic bicombing `catZeroGeodesic x y` is a constant-speed geodesic of length
`dist x y`. -/
theorem isConstSpeedGeodesic_catZeroGeodesic (x y : HypSpace m) :
    IsConstSpeedGeodesic (catZeroGeodesic x y) (dist x y) :=
  ⟨dist_nonneg, fun s hs t ht ↦ by
    rw [(isGeodesicSegment_catZeroGeodesic x y).dist_eq s hs t ht, abs_sub_comm]⟩

/-- A constant-speed geodesic segment is continuous on $[0, 1]$. -/
theorem IsConstSpeedGeodesic.continuousOn {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) : ContinuousOn σ (Icc 0 1) :=
  hσ.isGeodesicSegment.continuousOn

/-- An isometry preserves `IsConstSpeedGeodesic`. -/
theorem IsConstSpeedGeodesic.smul {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) (γ : OrthochronousLorentz (HypVec m)) :
    IsConstSpeedGeodesic (fun t ↦ γ • σ t) ℓ :=
  ⟨hσ.1, fun s hs t ht ↦ by rw [dist_smul, hσ.2 s hs t ht]⟩

/-- Reversing the parameter $t \mapsto 1 - t$ preserves `IsConstSpeedGeodesic`. -/
theorem IsConstSpeedGeodesic.reverse {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) :
    IsConstSpeedGeodesic (fun t ↦ σ (1 - t)) ℓ :=
  ⟨hσ.1, fun s hs t ht ↦ by
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hσ.2 (1 - s) hs' (1 - t) ht', show (1 - t) - (1 - s) = -(t - s) by ring, abs_neg]⟩

/-- Length of the portion of a constant-speed geodesic $\sigma : [0, 1] \to \mathbb{H}^{m+1}$ of
length $\ell$ lying outside two closed geodesically convex sets $C_1, C_2$. -/
noncomputable def geodesicOutsideLength (σ : ℝ → HypSpace m) (ℓ : ℝ)
    (C₁ C₂ : Set (HypSpace m)) : ℝ :=
  max 0 (sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂} - sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁}) * ℓ

theorem geodesicOutsideLength_def (σ : ℝ → HypSpace m) (ℓ : ℝ) (C₁ C₂ : Set (HypSpace m)) :
    geodesicOutsideLength σ ℓ C₁ C₂ =
      max 0 (sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂} - sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁}) * ℓ := rfl

/-- `geodesicOutsideLength` is nonnegative whenever $0 \le \ell$. -/
theorem geodesicOutsideLength_nonneg {σ : ℝ → HypSpace m} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (C₁ C₂ : Set (HypSpace m)) : 0 ≤ geodesicOutsideLength σ ℓ C₁ C₂ :=
  mul_nonneg (le_max_left _ _) hℓ

/-- `geodesicOutsideLength` is bounded above by $\ell$ whenever $0 \le \ell$, $\sigma(0) \in C_1$,
and $\sigma(1) \in C_2$. -/
theorem geodesicOutsideLength_le_length {σ : ℝ → HypSpace m} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {C₁ C₂ : Set (HypSpace m)} (h0 : σ 0 ∈ C₁) (h1 : σ 1 ∈ C₂) :
    geodesicOutsideLength σ ℓ C₁ C₂ ≤ ℓ := by
  have ha0 : 0 ≤ sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁} :=
    le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩ ⟨left_mem_Icc.2 zero_le_one, h0⟩
  have hb1 : sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂} ≤ 1 :=
    csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩ ⟨right_mem_Icc.2 zero_le_one, h1⟩
  have hmax : max 0 (sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂} -
      sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁}) ≤ 1 :=
    max_le zero_le_one (by linarith)
  calc geodesicOutsideLength σ ℓ C₁ C₂ ≤ 1 * ℓ :=
      mul_le_mul_of_nonneg_right hmax hℓ
    _ = ℓ := one_mul ℓ

/-- Equivariance of `geodesicOutsideLength` under hyperbolic isometries. -/
theorem geodesicOutsideLength_smul (γ : OrthochronousLorentz (HypVec m))
    (σ : ℝ → HypSpace m) (ℓ : ℝ) (C₁ C₂ : Set (HypSpace m)) :
    geodesicOutsideLength (fun t ↦ γ • σ t) ℓ (γ • C₁) (γ • C₂) =
      geodesicOutsideLength σ ℓ C₁ C₂ := by
  have heq : ∀ C : Set (HypSpace m),
      {t ∈ Icc (0 : ℝ) 1 | γ • σ t ∈ γ • C} = {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C} := fun C ↦ by
    ext t; simp only [Set.mem_ofPred_eq, Set.smul_mem_smul_set_iff]
  simp only [geodesicOutsideLength_def, heq]

private lemma isClosed_preimage_Icc {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) {C : Set (HypSpace m)} (hC : IsClosed C) :
    IsClosed {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C} :=
  hσ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hC

private lemma subsegment_geodesic {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsGeodesicSegment (fun u ↦ σ (AffineMap.lineMap a b u)) (σ a) (σ b) where
  source := by simp
  target := by simp
  dist_eq u hu v hv := by
    have hmem : ∀ w ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b w ∈ Icc (0 : ℝ) 1 := fun w hw ↦ by
      rw [AffineMap.lineMap_apply_module]
      exact convex_Icc (0 : ℝ) 1 ha hb (sub_nonneg.2 hw.2) hw.1 (sub_add_cancel 1 w)
    rw [hσ.2 _ (hmem u hu) _ (hmem v hv), hσ.2 a ha b hb]
    rw [show AffineMap.lineMap a b v - AffineMap.lineMap a b u = (v - u) * (b - a) by
      simp only [AffineMap.lineMap_apply_module]; ring, abs_mul, abs_sub_comm v u, mul_assoc]

private lemma preimage_convex_Icc_left {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) {C₁ : Set (HypSpace m)} (hC₁_cl : IsClosed C₁)
    (hC₁_cvx : Metric.IsGeodesicallyConvex C₁) (h0 : σ 0 ∈ C₁) :
    let a := sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁}
    a ∈ Icc (0 : ℝ) 1 ∧ σ a ∈ C₁ ∧ {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁} = Icc 0 a := by
  let S₁ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁}
  have hS₁_bdd : BddAbove S₁ := ⟨1, fun _ ht ↦ ht.1.2⟩
  have ha_mem : sSup S₁ ∈ S₁ :=
    (isClosed_preimage_Icc hσ hC₁_cl).csSup_mem ⟨0, left_mem_Icc.2 zero_le_one, h0⟩ hS₁_bdd
  refine ⟨ha_mem.1, ha_mem.2, ?_⟩; ext t
  refine ⟨fun ht ↦ ⟨ht.1.1, le_csSup hS₁_bdd ht⟩,
    fun ⟨ht0, hta⟩ ↦ ⟨⟨ht0, hta.trans ha_mem.1.2⟩, ?_⟩⟩
  by_cases ha0 : sSup S₁ = 0
  · rw [le_antisymm (ha0 ▸ hta) ht0]; exact h0
  · have ha_pos : 0 < sSup S₁ := lt_of_le_of_ne ha_mem.1.1 (Ne.symm ha0)
    have hline : AffineMap.lineMap (0 : ℝ) (sSup S₁) (t / sSup S₁) = t := by
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ t ha_pos.ne'
    simpa only [hline] using Metric.isGeodesicallyConvex_iff.1 hC₁_cvx
      (subsegment_geodesic hσ (left_mem_Icc.2 zero_le_one) ha_mem.1) h0 ha_mem.2 (t / sSup S₁)
      ⟨div_nonneg ht0 ha_pos.le, (div_le_one ha_pos).mpr hta⟩

private lemma preimage_convex_Icc_right {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) {C₂ : Set (HypSpace m)} (hC₂_cl : IsClosed C₂)
    (hC₂_cvx : Metric.IsGeodesicallyConvex C₂) (h1 : σ 1 ∈ C₂) :
    let b := sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂}
    b ∈ Icc (0 : ℝ) 1 ∧ σ b ∈ C₂ ∧ {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂} = Icc b 1 := by
  let S₂ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂}
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hb_mem : sInf S₂ ∈ S₂ :=
    (isClosed_preimage_Icc hσ hC₂_cl).csInf_mem ⟨1, right_mem_Icc.2 zero_le_one, h1⟩ hS₂_bdd
  refine ⟨hb_mem.1, hb_mem.2, ?_⟩; ext t
  refine ⟨fun ht ↦ ⟨csInf_le hS₂_bdd ht, ht.1.2⟩,
    fun ⟨hbt, ht1⟩ ↦ ⟨⟨hb_mem.1.1.trans hbt, ht1⟩, ?_⟩⟩
  by_cases hb1 : sInf S₂ = 1
  · rw [le_antisymm ht1 (hb1 ▸ hbt)]; exact h1
  · have hden : 0 < 1 - sInf S₂ := sub_pos.mpr (lt_of_le_of_ne hb_mem.1.2 hb1)
    have hline : AffineMap.lineMap (sInf S₂) (1 : ℝ) ((t - sInf S₂) / (1 - sInf S₂)) = t := by
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul, mul_one]; field_simp [hden.ne']; ring
    simpa only [hline] using Metric.isGeodesicallyConvex_iff.1 hC₂_cvx
      (subsegment_geodesic hσ hb_mem.1 (right_mem_Icc.2 zero_le_one)) hb_mem.2 h1
      ((t - sInf S₂) / (1 - sInf S₂))
      ⟨div_nonneg (sub_nonneg.mpr hbt) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- There exist $p_1 \in C_1$ and $p_2 \in C_2$ with
$d(p_1, p_2) \le \mathrm{geodesicOutsideLength}(\sigma, \ell, C_1, C_2)$. -/
theorem exists_mem_dist_le_geodesicOutsideLength {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) {C₁ C₂ : Set (HypSpace m)}
    (hC₁_cl : IsClosed C₁) (hC₁_cvx : Metric.IsGeodesicallyConvex C₁)
    (hC₂_cl : IsClosed C₂) (hC₂_cvx : Metric.IsGeodesicallyConvex C₂)
    (h0 : σ 0 ∈ C₁) (h1 : σ 1 ∈ C₂) :
    ∃ p₁ ∈ C₁, ∃ p₂ ∈ C₂, dist p₁ p₂ ≤ geodesicOutsideLength σ ℓ C₁ C₂ := by
  obtain ⟨haIcc, haC₁, hS₁⟩ := preimage_convex_Icc_left hσ hC₁_cl hC₁_cvx h0
  obtain ⟨hbIcc, hbC₂, _⟩ := preimage_convex_Icc_right hσ hC₂_cl hC₂_cvx h1
  set a := sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁}; set b := sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂}
  by_cases hab : a ≤ b
  · refine ⟨σ a, haC₁, σ b, hbC₂, ?_⟩
    rw [hσ.2 a haIcc b hbIcc, abs_of_nonneg (sub_nonneg.mpr hab), geodesicOutsideLength_def,
      max_eq_right (sub_nonneg.mpr hab)]
  · push Not at hab
    have hba_mem : b ∈ {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁} := by rw [hS₁]; exact ⟨hbIcc.1, hab.le⟩
    exact ⟨σ b, hba_mem.2, σ b, hbC₂,
      by rw [dist_self]; exact geodesicOutsideLength_nonneg hσ.1 _ _⟩

/-- Total geodesic length is bounded by $\mathrm{diam}(C_1) + \mathrm{diam}(C_2)$ plus
`geodesicOutsideLength σ ℓ C₁ C₂`. -/
theorem length_le_diam_add_diam_add_geodesicOutsideLength {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) {C₁ C₂ : Set (HypSpace m)}
    (hC₁_cl : IsClosed C₁) (hC₁_cvx : Metric.IsGeodesicallyConvex C₁)
    (hC₁_bdd : Bornology.IsBounded C₁)
    (hC₂_cl : IsClosed C₂) (hC₂_cvx : Metric.IsGeodesicallyConvex C₂)
    (hC₂_bdd : Bornology.IsBounded C₂) (h0 : σ 0 ∈ C₁) (h1 : σ 1 ∈ C₂) :
    ℓ ≤ Metric.diam C₁ + Metric.diam C₂ + geodesicOutsideLength σ ℓ C₁ C₂ := by
  obtain ⟨haIcc, haC₁, _⟩ := preimage_convex_Icc_left hσ hC₁_cl hC₁_cvx h0
  obtain ⟨hbIcc, hbC₂, _⟩ := preimage_convex_Icc_right hσ hC₂_cl hC₂_cvx h1
  set a := sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁}; set b := sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂}
  have h1d : a * ℓ ≤ Metric.diam C₁ := by
    rw [← show dist (σ 0) (σ a) = a * ℓ by
      rw [hσ.2 0 (left_mem_Icc.2 zero_le_one) a haIcc, sub_zero, abs_of_nonneg haIcc.1]]
    exact Metric.dist_le_diam_of_mem hC₁_bdd h0 haC₁
  have h2d : (1 - b) * ℓ ≤ Metric.diam C₂ := by
    rw [← show dist (σ b) (σ 1) = (1 - b) * ℓ by
      rw [hσ.2 b hbIcc 1 (right_mem_Icc.2 zero_le_one), abs_of_nonneg (sub_nonneg.mpr hbIcc.2)]]
    exact Metric.dist_le_diam_of_mem hC₂_bdd hbC₂ h1
  have hmid : (b - a) * ℓ ≤ geodesicOutsideLength σ ℓ C₁ C₂ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hσ.1
  linarith

/-- Every point of $\sigma([0, 1])$ lies in the closed thickening of $C_1$ of radius
`geodesicOutsideLength σ ℓ C₁ C₂ + Metric.diam C₂`. -/
theorem geodesic_mem_cthickening_of_geodesicOutsideLength {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) {C₁ C₂ : Set (HypSpace m)}
    (hC₁_cl : IsClosed C₁) (hC₁_cvx : Metric.IsGeodesicallyConvex C₁)
    (hC₂_cl : IsClosed C₂) (hC₂_cvx : Metric.IsGeodesicallyConvex C₂)
    (hC₂_bdd : Bornology.IsBounded C₂) (h0 : σ 0 ∈ C₁) (h1 : σ 1 ∈ C₂) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      σ t ∈ Metric.cthickening (geodesicOutsideLength σ ℓ C₁ C₂ + Metric.diam C₂) C₁ := by
  obtain ⟨haIcc, haC₁, hS₁⟩ := preimage_convex_Icc_left hσ hC₁_cl hC₁_cvx h0
  obtain ⟨hbIcc, hbC₂, hS₂⟩ := preimage_convex_Icc_right hσ hC₂_cl hC₂_cvx h1
  set a := sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁}; set b := sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂}
  intro t ht
  by_cases hta : t ≤ a
  · exact Metric.self_subset_cthickening C₁
      (show t ∈ {s ∈ Icc (0 : ℝ) 1 | σ s ∈ C₁} by rw [hS₁]; exact ⟨ht.1, hta⟩).2
  · push Not at hta
    refine Metric.mem_cthickening_of_dist_le (σ t) (σ a) _ C₁ haC₁ ?_
    by_cases htb : t ≤ b
    · rw [hσ.2 t ht a haIcc, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hta.le)]
      have hmid : (b - a) * ℓ ≤ geodesicOutsideLength σ ℓ C₁ C₂ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hσ.1
      linarith [mul_le_mul_of_nonneg_right (show t - a ≤ b - a by linarith) hσ.1,
        Metric.diam_nonneg (s := C₂)]
    · push Not at htb
      have htC₂ : σ t ∈ C₂ :=
        (show t ∈ {s ∈ Icc (0 : ℝ) 1 | σ s ∈ C₂} by rw [hS₂]; exact ⟨htb.le, ht.2⟩).2
      by_cases hab : a ≤ b
      · have hba_d : dist (σ b) (σ a) ≤ geodesicOutsideLength σ ℓ C₁ C₂ := by
          rw [hσ.2 b hbIcc a haIcc, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab),
            geodesicOutsideLength_def, max_eq_right (sub_nonneg.mpr hab)]
        linarith [dist_triangle (σ t) (σ b) (σ a), Metric.dist_le_diam_of_mem hC₂_bdd htC₂ hbC₂]
      · push Not at hab
        have haC₂ : σ a ∈ C₂ :=
          (show a ∈ {s ∈ Icc (0 : ℝ) 1 | σ s ∈ C₂} by rw [hS₂]; exact ⟨hab.le, haIcc.2⟩).2
        linarith [Metric.dist_le_diam_of_mem hC₂_bdd htC₂ haC₂,
          geodesicOutsideLength_nonneg (σ := σ) hσ.1 C₁ C₂]

/-- Exact 1-dimensional Lebesgue measure identification of `geodesicOutsideLength`. -/
theorem geodesicOutsideLength_eq_volume_mul {σ : ℝ → HypSpace m} {ℓ : ℝ}
    (hσ : IsConstSpeedGeodesic σ ℓ) {C₁ C₂ : Set (HypSpace m)}
    (hC₁_cl : IsClosed C₁) (hC₁_cvx : Metric.IsGeodesicallyConvex C₁)
    (hC₂_cl : IsClosed C₂) (hC₂_cvx : Metric.IsGeodesicallyConvex C₂)
    (h0 : σ 0 ∈ C₁) (h1 : σ 1 ∈ C₂) :
    geodesicOutsideLength σ ℓ C₁ C₂ =
      (volume {t ∈ Icc (0 : ℝ) 1 | σ t ∉ C₁ ∪ C₂}).toReal * ℓ := by
  obtain ⟨haIcc, _, hS₁⟩ := preimage_convex_Icc_left hσ hC₁_cl hC₁_cvx h0
  obtain ⟨hbIcc, _, hS₂⟩ := preimage_convex_Icc_right hσ hC₂_cl hC₂_cvx h1
  set a := sSup {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₁}; set b := sInf {t ∈ Icc (0 : ℝ) 1 | σ t ∈ C₂}
  have hset : {t ∈ Icc (0 : ℝ) 1 | σ t ∉ C₁ ∪ C₂} = Ioo a b := by
    ext t; simp only [Set.mem_ofPred_eq, mem_union, not_or, mem_Ioo]
    refine ⟨fun ⟨htIcc, hnot1, hnot2⟩ ↦ ⟨by
        by_contra hle; push Not at hle
        exact hnot1 (show t ∈ {s ∈ Icc (0 : ℝ) 1 | σ s ∈ C₁} by rw [hS₁]; exact ⟨htIcc.1, hle⟩).2,
      by by_contra hge; push Not at hge
         exact hnot2 (show t ∈ {s ∈ Icc (0 : ℝ) 1 | σ s ∈ C₂} by rw [hS₂]; exact ⟨hge, htIcc.2⟩).2⟩,
      fun ⟨hat, htb⟩ ↦ ?_⟩
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨haIcc.1.trans hat.le, htb.le.trans hbIcc.2⟩
    exact ⟨htIcc, fun h1t ↦ by have : t ∈ Icc 0 a := hS₁ ▸ ⟨htIcc, h1t⟩; linarith [this.2],
      fun h2t ↦ by have : t ∈ Icc b 1 := hS₂ ▸ ⟨htIcc, h2t⟩; linarith [this.1]⟩
  rw [hset, Real.volume_Ioo, geodesicOutsideLength_def]; congr 1
  by_cases hab : 0 ≤ b - a
  · rw [max_eq_right hab, ENNReal.toReal_ofReal hab]
  · push Not at hab; rw [max_eq_left hab.le, ENNReal.ofReal_of_nonpos hab.le, ENNReal.toReal_zero]

end GeodesicOutsideLength

/-! ### 2. Holonomy Set Stabilizer -/

section SetStabilizer

variable {m : ℕ}

/-- The stabilizer in `M.subgroup` of a subset $S \subseteq \mathbb{H}^{m+1}$. -/
def setStab (M : ClosedHypManifold m) (S : Set (HypSpace m)) :
    Subgroup (OrthochronousLorentz (HypVec m)) where
  carrier := {γ ∈ M.subgroup | γ • S = S}
  one_mem' := ⟨M.subgroup.one_mem, one_smul _ S⟩
  mul_mem' := fun ⟨ha, haS⟩ ⟨hb, hbS⟩ ↦ ⟨M.subgroup.mul_mem ha hb, by rw [mul_smul, hbS, haS]⟩
  inv_mem' := fun ⟨ha, haS⟩ ↦ ⟨M.subgroup.inv_mem ha, by rw [← haS, inv_smul_smul, haS]⟩

theorem setStab_def (M : ClosedHypManifold m) (S : Set (HypSpace m)) :
    (setStab M S : Set (OrthochronousLorentz (HypVec m))) = {γ ∈ M.subgroup | γ • S = S} := rfl

@[simp, grind =] theorem mem_setStab {M : ClosedHypManifold m} {S : Set (HypSpace m)}
    {γ : OrthochronousLorentz (HypVec m)} :
    γ ∈ setStab M S ↔ γ ∈ M.subgroup ∧ γ • S = S := Iff.rfl

/-- Every set stabilizer is a subgroup of `M.subgroup`. -/
theorem setStab_le (M : ClosedHypManifold m) (S : Set (HypSpace m)) :
    setStab M S ≤ M.subgroup := fun _ h ↦ h.1

/-- Equivariance of `setStab` under the action of `M.subgroup`. -/
theorem setStab_smul (M : ClosedHypManifold m) {γ : OrthochronousLorentz (HypVec m)}
    (hγ : γ ∈ M.subgroup) (S : Set (HypSpace m)) :
    setStab M (γ • S) = conjSubgroup γ (setStab M S) := by
  ext g; simp only [mem_setStab, mem_conjSubgroup_iff]
  refine ⟨fun ⟨hg, hgS⟩ ↦ ⟨M.subgroup.mul_mem (M.subgroup.mul_mem (M.subgroup.inv_mem hγ) hg) hγ,
      by rw [mul_smul, mul_smul, hgS, inv_smul_smul]⟩,
    fun ⟨hg, hgS⟩ ↦ ⟨?_, by have h1 := congrArg (γ • ·) hgS; simpa [mul_smul] using h1⟩⟩
  rw [show g = γ * (γ⁻¹ * g * γ) * γ⁻¹ by group]
  exact M.subgroup.mul_mem (M.subgroup.mul_mem hγ hg) (M.subgroup.inv_mem hγ)

/-- Monotonicity of `setStab` under equivariant invariance. -/
theorem setStab_mono_of_equivariant (M : ClosedHypManifold m) {S₁ S₂ : Set (HypSpace m)}
    (h : ∀ γ ∈ setStab M S₁, γ • S₂ = S₂) : setStab M S₁ ≤ setStab M S₂ :=
  fun γ hγ ↦ ⟨hγ.1, h γ hγ⟩

end SetStabilizer

/-! ### 3. Concrete Voltage/Covering Geodesic Carrier Graphs -/

section ConcreteCarrierGraph

variable {m : ℕ}

/-- A concrete finite connected geodesic carrier multigraph on a closed hyperbolic
$(m + 1)$-manifold $M = \Gamma \backslash \mathbb{H}^{m+1}$, specified purely by a finite connected
oriented multigraph `(graph, orient)`, vertex lifts `vertexLift : V → HypSpace m`, edge holonomy
`edgeHolonomy : E → M.subgroup`, and connectedness of the universal-cover multigraph
`liftGraphAux graph orient edgeHolonomy graph` ($\pi_1$-surjectivity). -/
structure CarrierGraph (M : ClosedHypManifold m) (V E : Type*) [Fintype V] [Fintype E] where
  /-- The underlying finite multigraph. -/
  graph : Graph V E
  /-- Connectivity of the carrier graph. -/
  connected : graph.Connected
  /-- Nonemptiness of the vertex type. -/
  nonemptyV : Nonempty V
  /-- Chosen edge orientation of `graph`. -/
  orient : graph.Orientation
  /-- Chosen lifts of vertices in $\mathbb{H}^{m+1}$. -/
  vertexLift : V → HypSpace m
  /-- Holonomy voltage $E \to \Gamma$ along oriented edges. -/
  edgeHolonomy : E → M.subgroup
  /-- Connectedness of the universal-cover lift ($\pi_1$-surjectivity onto `M.subgroup`). -/
  liftConnected : (liftGraphAux graph orient edgeHolonomy graph).Connected

namespace CarrierGraph

variable {M : ClosedHypManifold m} {V E : Type*} [Fintype V] [Fintype E]

/-- Concrete universal-cover multigraph of a subgraph `H` inside
`(X.graph, X.orient, X.edgeHolonomy)`. -/
noncomputable def liftGraph (X : CarrierGraph M V E) (H : Graph V E) :
    Graph (M.subgroup × V) (M.subgroup × E) :=
  liftGraphAux X.graph X.orient X.edgeHolonomy H

theorem liftGraph_def (X : CarrierGraph M V E) (H : Graph V E) :
    X.liftGraph H = liftGraphAux X.graph X.orient X.edgeHolonomy H := rfl

/-- `C` is a universal-cover connected-component elevation of `H` in `X.liftGraph H`. -/
def IsLiftComp (X : CarrierGraph M V E) (H : Graph V E)
    (C : Graph (M.subgroup × V) (M.subgroup × E)) : Prop :=
  C.IsConnectedComponentOf (X.liftGraph H)

theorem isLiftComp_def (X : CarrierGraph M V E) (H : Graph V E)
    (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    X.IsLiftComp H C = C.IsConnectedComponentOf (X.liftGraph H) := rfl

@[simp, grind =] theorem isLiftComp_iff {X : CarrierGraph M V E} {H : Graph V E}
    {C : Graph (M.subgroup × V) (M.subgroup × E)} :
    X.IsLiftComp H C ↔ C.IsConnectedComponentOf (X.liftGraph H) := Iff.rfl

/-- Left deck action of `γ : M.subgroup` on subgraphs of `X.liftGraph H`. -/
noncomputable def smulLift (_ : CarrierGraph M V E) (γ : M.subgroup)
    (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    Graph (M.subgroup × V) (M.subgroup × E) :=
  smulLiftAux γ C

theorem smulLift_def (X : CarrierGraph M V E) (γ : M.subgroup)
    (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    X.smulLift γ C = smulLiftAux γ C := rfl

@[simp] theorem smulLift_one (X : CarrierGraph M V E)
    (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    X.smulLift 1 C = C := smulLiftAux_one C

theorem smulLift_mul (X : CarrierGraph M V E) (γ₁ γ₂ : M.subgroup)
    (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    X.smulLift (γ₁ * γ₂) C = X.smulLift γ₁ (X.smulLift γ₂ C) := smulLiftAux_mul γ₁ γ₂ C

/-- Intrinsic deck stabilizer of a lifted subgraph `C` as a subgroup of $O^+(m + 1, 1)$. -/
noncomputable def compStab (_ : CarrierGraph M V E)
    (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    Subgroup (OrthochronousLorentz (HypVec m)) :=
  (compStabAux C).map M.subgroup.subtype

theorem compStab_def (X : CarrierGraph M V E) (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    X.compStab C = (compStabAux C).map M.subgroup.subtype := rfl

@[simp, grind =] theorem mem_compStab {X : CarrierGraph M V E}
    {C : Graph (M.subgroup × V) (M.subgroup × E)} {g : OrthochronousLorentz (HypVec m)} :
    g ∈ X.compStab C ↔
      ∃ hg : g ∈ M.subgroup,
        ∀ p : M.subgroup × V, p ∈ V(C) ↔ (⟨g, hg⟩ * p.1, p.2) ∈ V(C) := by
  rw [compStab_def, Subgroup.mem_map]
  exact ⟨fun ⟨⟨g', hg'⟩, hmem, heq⟩ ↦ by subst heq; exact ⟨hg', mem_compStabAux.mp hmem⟩,
    fun ⟨hg, hiff⟩ ↦ ⟨⟨g, hg⟩, mem_compStabAux.mpr hiff, rfl⟩⟩

theorem mem_compStab_subtype {X : CarrierGraph M V E}
    {C : Graph (M.subgroup × V) (M.subgroup × E)} {γ : M.subgroup} :
    γ.1 ∈ X.compStab C ↔ γ ∈ compStabAux C :=
  Subgroup.mem_map_iff_mem Subtype.val_injective

/-- Every component stabilizer is contained in `M.subgroup`. -/
theorem compStab_le (X : CarrierGraph M V E) (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    X.compStab C ≤ M.subgroup := by
  rintro g ⟨⟨_, hg⟩, _, rfl⟩; exact hg

private lemma compStab_eq_iff {X : CarrierGraph M V E}
    {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)} :
    X.compStab C₁ = X.compStab C₂ ↔ compStabAux C₁ = compStabAux C₂ :=
  ⟨fun h ↦ by
    ext γ
    simpa only [mem_compStab_subtype] using Subgroup.ext_iff.mp h γ.1,
   fun h ↦ by rw [compStab_def, compStab_def, h]⟩

private lemma compStab_le_iff {X : CarrierGraph M V E}
    {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)} :
    X.compStab C₁ ≤ X.compStab C₂ ↔ compStabAux C₁ ≤ compStabAux C₂ :=
  ⟨fun h _ hγ ↦ mem_compStab_subtype.mp (h (mem_compStab_subtype.mpr hγ)),
   fun h ↦ Subgroup.map_mono h⟩

@[simp] theorem compStab_eq_bot_iff {X : CarrierGraph M V E}
    {C : Graph (M.subgroup × V) (M.subgroup × E)} :
    X.compStab C = ⊥ ↔ compStabAux C = ⊥ :=
  Subgroup.map_eq_bot_iff_of_injective _ Subtype.val_injective

/-- Conjugation equivariance of `compStab` under `smulLift`. -/
theorem compStab_smulLift (X : CarrierGraph M V E) (γ : M.subgroup)
    (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    X.compStab (X.smulLift γ C) = conjSubgroup γ.1 (X.compStab C) := by
  ext g
  rw [mem_conjSubgroup_iff, compStab_def, smulLift_def, compStabAux_smulLiftAux, Subgroup.mem_map,
    compStab_def, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨x, hx⟩, hx_map, rfl⟩
    obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp hx_map
    refine ⟨u, hu, ?_⟩
    have hval : γ.1 * u.1 * γ.1⁻¹ = x := congrArg Subtype.val hux
    change u.1 = γ.1⁻¹ * x * γ.1
    rw [← hval]; group
  · rintro ⟨u, hu, hug⟩
    have hug' : u.1 = γ.1⁻¹ * g * γ.1 := hug
    have hgM : g ∈ M.subgroup := by
      have h1 : g = γ.1 * (γ.1⁻¹ * g * γ.1) * γ.1⁻¹ := by group
      rw [h1, ← hug']
      exact M.subgroup.mul_mem (M.subgroup.mul_mem γ.2 u.2) (M.subgroup.inv_mem γ.2)
    refine ⟨⟨g, hgM⟩, Subgroup.mem_map.mpr ⟨u, hu, Subtype.ext ?_⟩, rfl⟩
    change γ.1 * u.1 * γ.1⁻¹ = g
    rw [hug']; group

/-- Geometric point $\gamma \cdot \widetilde{v} \in \mathbb{H}^{m+1}$ of a lifted vertex
$(\gamma, v)$. -/
noncomputable def vertexPoint (X : CarrierGraph M V E) (p : M.subgroup × V) : HypSpace m :=
  p.1.1 • X.vertexLift p.2

@[simp] theorem vertexPoint_mk (X : CarrierGraph M V E) (γ : M.subgroup) (v : V) :
    X.vertexPoint (γ, v) = γ.1 • X.vertexLift v := rfl

/-- Geodesic length of an edge `e`, given by the hyperbolic distance between its lifted endpoints
when `e ∈ E(X.graph)` and `0` otherwise. -/
noncomputable def edgeLength (X : CarrierGraph M V E) (e : E) : ℝ := by
  classical
  exact if he : e ∈ E(X.graph) then
    dist (X.vertexLift (X.orient.tail ⟨e, he⟩).1)
      ((X.edgeHolonomy e).1 • X.vertexLift (X.orient.head ⟨e, he⟩).1)
  else 0

theorem edgeLength_of_mem (X : CarrierGraph M V E) {e : E} (he : e ∈ E(X.graph)) :
    X.edgeLength e =
      dist (X.vertexLift (X.orient.tail ⟨e, he⟩).1)
        ((X.edgeHolonomy e).1 • X.vertexLift (X.orient.head ⟨e, he⟩).1) := by
  classical simp [edgeLength, he]

/-- `CarrierGraph.edgeLength` is nonnegative for every edge `e`. -/
theorem edgeLength_nonneg (X : CarrierGraph M V E) (e : E) : 0 ≤ X.edgeLength e := by
  classical
  by_cases he : e ∈ E(X.graph)
  · rw [X.edgeLength_of_mem he]; exact dist_nonneg
  · simp [edgeLength, he]

/-- Base constant-speed geodesic in $\mathbb{H}^{m+1}$ for edge `e` from `vertexLift (tail e)` to
`edgeHolonomy e • vertexLift (head e)`. -/
noncomputable def baseEdgeGeodesic (X : CarrierGraph M V E) (e : E) : ℝ → HypSpace m := by
  classical
  exact if he : e ∈ E(X.graph) then
    catZeroGeodesic (X.vertexLift (X.orient.tail ⟨e, he⟩).1)
      ((X.edgeHolonomy e).1 • X.vertexLift (X.orient.head ⟨e, he⟩).1)
  else fun _ ↦ HyperboloidSpace.origin

theorem baseEdgeGeodesic_of_mem (X : CarrierGraph M V E) {e : E} (he : e ∈ E(X.graph)) :
    X.baseEdgeGeodesic e =
      catZeroGeodesic (X.vertexLift (X.orient.tail ⟨e, he⟩).1)
        ((X.edgeHolonomy e).1 • X.vertexLift (X.orient.head ⟨e, he⟩).1) := by
  classical simp [baseEdgeGeodesic, he]

/-- Constant-speed geodesic in $\mathbb{H}^{m+1}$ realizing a lifted edge `(γ, e)`. -/
noncomputable def edgeGeodesic (X : CarrierGraph M V E) (ge : M.subgroup × E) (t : ℝ) :
    HypSpace m :=
  ge.1.1 • X.baseEdgeGeodesic ge.2 t

/-- Oriented constant-speed geodesic realizing `ge` traversed forward (`rev = false`) or backward
(`rev = true`). -/
noncomputable def orientedEdgeGeodesic (X : CarrierGraph M V E) (ge : M.subgroup × E)
    (rev : Bool) (t : ℝ) : HypSpace m :=
  if rev then X.edgeGeodesic ge (1 - t) else X.edgeGeodesic ge t

theorem edgeGeodesic_smul (X : CarrierGraph M V E) (γ : M.subgroup) (ge : M.subgroup × E)
    (t : ℝ) :
    X.edgeGeodesic (γ * ge.1, ge.2) t = γ.1 • X.edgeGeodesic ge t := by
  simp [edgeGeodesic, mul_smul]

theorem orientedEdgeGeodesic_smul (X : CarrierGraph M V E) (γ : M.subgroup)
    (ge : M.subgroup × E) (rev : Bool) (t : ℝ) :
    X.orientedEdgeGeodesic (γ * ge.1, ge.2) rev t = γ.1 • X.orientedEdgeGeodesic ge rev t := by
  cases rev <;> simp [orientedEdgeGeodesic, edgeGeodesic, mul_smul]

/-- `orientedEdgeGeodesic` traces the same image on `[0, 1]` as `edgeGeodesic`. -/
theorem orientedEdgeGeodesic_image_Icc (X : CarrierGraph M V E) (ge : M.subgroup × E)
    (rev : Bool) :
    X.orientedEdgeGeodesic ge rev '' Icc (0 : ℝ) 1 = X.edgeGeodesic ge '' Icc (0 : ℝ) 1 := by
  cases rev
  · rfl
  · ext x; simp only [orientedEdgeGeodesic, ite_true, mem_image, mem_Icc]
    exact ⟨fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ⟨1 - t, ⟨by linarith, by linarith⟩, htx⟩,
      fun ⟨s, ⟨hs0, hs1⟩, hsx⟩ ↦ ⟨1 - s, ⟨by linarith, by linarith⟩, by simpa using hsx⟩⟩

/-- For `e ∈ E(X.graph)`, `X.edgeGeodesic (γ, e)` is a constant-speed geodesic of length
`X.edgeLength e`. -/
theorem isConstSpeedGeodesic_edgeGeodesic (X : CarrierGraph M V E) (γ : M.subgroup)
    {e : E} (he : e ∈ E(X.graph)) :
    IsConstSpeedGeodesic (X.edgeGeodesic (γ, e)) (X.edgeLength e) := by
  have hbase : IsConstSpeedGeodesic (X.baseEdgeGeodesic e) (X.edgeLength e) := by
    rw [X.baseEdgeGeodesic_of_mem he, X.edgeLength_of_mem he]
    exact isConstSpeedGeodesic_catZeroGeodesic _ _
  exact hbase.smul γ.1

/-- For `ge.2 ∈ E(X.graph)`, `X.orientedEdgeGeodesic ge rev` is a constant-speed geodesic of length
`X.edgeLength ge.2`. -/
theorem isConstSpeedGeodesic_orientedEdgeGeodesic (X : CarrierGraph M V E) (ge : M.subgroup × E)
    (he : ge.2 ∈ E(X.graph)) (rev : Bool) :
    IsConstSpeedGeodesic (X.orientedEdgeGeodesic ge rev) (X.edgeLength ge.2) := by
  cases rev
  · exact X.isConstSpeedGeodesic_edgeGeodesic ge.1 he
  · exact (X.isConstSpeedGeodesic_edgeGeodesic ge.1 he).reverse

/-- Endpoint at `t = 0` of `orientedEdgeGeodesic`. -/
theorem orientedEdgeGeodesic_zero (X : CarrierGraph M V E) (ge : M.subgroup × E)
    (he : ge.2 ∈ E(X.graph)) (rev : Bool) :
    X.orientedEdgeGeodesic ge rev 0 =
      X.vertexPoint (orientedStartAux X.orient X.edgeHolonomy ge he rev) := by
  cases rev <;> simp [orientedEdgeGeodesic, edgeGeodesic, X.baseEdgeGeodesic_of_mem he,
    vertexPoint, mul_smul]

/-- Endpoint at `t = 1` of `orientedEdgeGeodesic`. -/
theorem orientedEdgeGeodesic_one (X : CarrierGraph M V E) (ge : M.subgroup × E)
    (he : ge.2 ∈ E(X.graph)) (rev : Bool) :
    X.orientedEdgeGeodesic ge rev 1 =
      X.vertexPoint (orientedEndAux X.orient X.edgeHolonomy ge he rev) := by
  cases rev <;> simp [orientedEdgeGeodesic, edgeGeodesic, X.baseEdgeGeodesic_of_mem he,
    vertexPoint, mul_smul]

/-- Predicate for constant-speed geodesic lifts of an edge `e` in $\mathbb{H}^{m+1}$. -/
def IsEdgeLift (X : CarrierGraph M V E) (e : E) (σ : ℝ → HypSpace m) : Prop :=
  ∃ (γ : M.subgroup) (rev : Bool), σ = X.orientedEdgeGeodesic (γ, e) rev

theorem isEdgeLift_def (X : CarrierGraph M V E) (e : E) (σ : ℝ → HypSpace m) :
    X.IsEdgeLift e σ = (∃ (γ : M.subgroup) (rev : Bool), σ = X.orientedEdgeGeodesic (γ, e) rev) :=
  rfl

@[simp, grind =] theorem isEdgeLift_iff {X : CarrierGraph M V E} {e : E} {σ : ℝ → HypSpace m} :
    X.IsEdgeLift e σ ↔ ∃ (γ : M.subgroup) (rev : Bool), σ = X.orientedEdgeGeodesic (γ, e) rev :=
  Iff.rfl

theorem isEdgeLift_orientedEdgeGeodesic (X : CarrierGraph M V E) (γ : M.subgroup) (e : E)
    (rev : Bool) :
    X.IsEdgeLift e (X.orientedEdgeGeodesic (γ, e) rev) := ⟨γ, rev, rfl⟩

/-- Every edge lift of `e ∈ E(X.graph)` is a constant-speed geodesic of length `X.edgeLength e`. -/
theorem IsEdgeLift.isConstSpeedGeodesic {X : CarrierGraph M V E} {e : E} (he : e ∈ E(X.graph))
    {σ : ℝ → HypSpace m} (hσ : X.IsEdgeLift e σ) :
    IsConstSpeedGeodesic σ (X.edgeLength e) := by
  obtain ⟨γ, rev, rfl⟩ := hσ
  exact X.isConstSpeedGeodesic_orientedEdgeGeodesic (γ, e) he rev

/-- Topological lift-incidence predicate: `σ` realizes an oriented lifted edge `(δ, e)` of
`e ∈ E(X.graph)` whose starting and ending lifted vertices lie in `V(C₁)` and `V(C₂)`
respectively. -/
def IsIncidentEdgeLift (X : CarrierGraph M V E) (e : E) (σ : ℝ → HypSpace m)
    (C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)) : Prop :=
  ∃ (he : e ∈ E(X.graph)) (δ : M.subgroup) (rev : Bool),
    σ = X.orientedEdgeGeodesic (δ, e) rev ∧
    orientedStartAux X.orient X.edgeHolonomy (δ, e) he rev ∈ V(C₁) ∧
    orientedEndAux X.orient X.edgeHolonomy (δ, e) he rev ∈ V(C₂)

theorem isIncidentEdgeLift_def (X : CarrierGraph M V E) (e : E) (σ : ℝ → HypSpace m)
    (C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)) :
    X.IsIncidentEdgeLift e σ C₁ C₂ =
      (∃ (he : e ∈ E(X.graph)) (δ : M.subgroup) (rev : Bool),
        σ = X.orientedEdgeGeodesic (δ, e) rev ∧
        orientedStartAux X.orient X.edgeHolonomy (δ, e) he rev ∈ V(C₁) ∧
        orientedEndAux X.orient X.edgeHolonomy (δ, e) he rev ∈ V(C₂)) := rfl

@[simp, grind =] theorem isIncidentEdgeLift_iff {X : CarrierGraph M V E} {e : E}
    {σ : ℝ → HypSpace m} {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)} :
    X.IsIncidentEdgeLift e σ C₁ C₂ ↔
      ∃ (he : e ∈ E(X.graph)) (δ : M.subgroup) (rev : Bool),
        σ = X.orientedEdgeGeodesic (δ, e) rev ∧
        orientedStartAux X.orient X.edgeHolonomy (δ, e) he rev ∈ V(C₁) ∧
        orientedEndAux X.orient X.edgeHolonomy (δ, e) he rev ∈ V(C₂) := Iff.rfl

/-- Every topologically incident edge lift is an edge lift. -/
theorem IsIncidentEdgeLift.isEdgeLift {X : CarrierGraph M V E} {e : E} {σ : ℝ → HypSpace m}
    {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)} (h : X.IsIncidentEdgeLift e σ C₁ C₂) :
    X.IsEdgeLift e σ := by
  obtain ⟨_, δ, rev, rfl, _, _⟩ := h
  exact ⟨δ, rev, rfl⟩

/-- Deck transformations preserve `IsEdgeLift`. -/
theorem IsEdgeLift.smul {X : CarrierGraph M V E} {e : E} {σ : ℝ → HypSpace m}
    (hσ : X.IsEdgeLift e σ) (γ : M.subgroup) :
    X.IsEdgeLift e (fun t ↦ γ.1 • σ t) := by
  obtain ⟨δ, rev, rfl⟩ := hσ
  refine ⟨γ * δ, rev, funext fun t ↦ ?_⟩
  exact (X.orientedEdgeGeodesic_smul γ (δ, e) rev t).symm

/-- Geometric realization in $\mathbb{H}^{m+1}$ of a lifted subgraph `C`. -/
noncomputable def realize (X : CarrierGraph M V E) (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    Set (HypSpace m) :=
  (⋃ p ∈ V(C), {X.vertexPoint p}) ∪ (⋃ ge ∈ E(C), X.edgeGeodesic ge '' Icc (0 : ℝ) 1)

theorem realize_def (X : CarrierGraph M V E) (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    X.realize C =
      (⋃ p ∈ V(C), {X.vertexPoint p}) ∪ (⋃ ge ∈ E(C), X.edgeGeodesic ge '' Icc (0 : ℝ) 1) := rfl

theorem vertexPoint_mem_realize (X : CarrierGraph M V E)
    {C : Graph (M.subgroup × V) (M.subgroup × E)} {p : M.subgroup × V} (hp : p ∈ V(C)) :
    X.vertexPoint p ∈ X.realize C :=
  Or.inl (mem_iUnion₂.mpr ⟨p, hp, rfl⟩)

/-- A topologically incident edge lift starts in `X.realize C₁`. -/
theorem IsIncidentEdgeLift.zero_mem_realize {X : CarrierGraph M V E} {e : E} {σ : ℝ → HypSpace m}
    {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)} (h : X.IsIncidentEdgeLift e σ C₁ C₂) :
    σ 0 ∈ X.realize C₁ := by
  obtain ⟨he, δ, rev, rfl, hp, _⟩ := h
  rw [X.orientedEdgeGeodesic_zero (δ, e) he rev]
  exact X.vertexPoint_mem_realize hp

/-- A topologically incident edge lift ends in `X.realize C₂`. -/
theorem IsIncidentEdgeLift.one_mem_realize {X : CarrierGraph M V E} {e : E} {σ : ℝ → HypSpace m}
    {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)} (h : X.IsIncidentEdgeLift e σ C₁ C₂) :
    σ 1 ∈ X.realize C₂ := by
  obtain ⟨he, δ, rev, rfl, _, hq⟩ := h
  rw [X.orientedEdgeGeodesic_one (δ, e) he rev]
  exact X.vertexPoint_mem_realize hq

theorem edgeGeodesic_subset_realize (X : CarrierGraph M V E)
    {C : Graph (M.subgroup × V) (M.subgroup × E)} {ge : M.subgroup × E} (hge : ge ∈ E(C)) :
    X.edgeGeodesic ge '' Icc (0 : ℝ) 1 ⊆ X.realize C :=
  fun _ hx ↦ Or.inr (mem_iUnion₂.mpr ⟨ge, hge, hx⟩)

/-- Monotonicity of `realize` with respect to subgraph inclusion. -/
theorem realize_mono (X : CarrierGraph M V E)
    {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)} (h : C₁ ≤ C₂) :
    X.realize C₁ ⊆ X.realize C₂ := by
  rintro x (hx | hx)
  · obtain ⟨p, hp, rfl⟩ := mem_iUnion₂.mp hx
    exact X.vertexPoint_mem_realize (h.vertexSet_mono hp)
  · obtain ⟨ge, hge, hxge⟩ := mem_iUnion₂.mp hx
    exact X.edgeGeodesic_subset_realize (h.edgeSet_mono hge) hxge

/-- Deck equivariance of `realize`: `X.realize (X.smulLift γ C) = γ.1 • X.realize C`. -/
theorem realize_smulLift (X : CarrierGraph M V E) (γ : M.subgroup)
    (C : Graph (M.subgroup × V) (M.subgroup × E)) :
    X.realize (X.smulLift γ C) = γ.1 • X.realize C := by
  ext y
  constructor
  · rintro (hy | hy)
    · obtain ⟨⟨δ, v⟩, hp, rfl⟩ := mem_iUnion₂.mp hy
      have hp' : (γ⁻¹ * δ, v) ∈ V(C) := by simpa [smulLift_def] using hp
      refine ⟨X.vertexPoint (γ⁻¹ * δ, v), X.vertexPoint_mem_realize hp', ?_⟩
      simp [vertexPoint, mul_smul]
    · obtain ⟨⟨δ, e⟩, hge, t, ht, rfl⟩ := mem_iUnion₂.mp hy
      have hge' : (γ⁻¹ * δ, e) ∈ E(C) := by simpa [smulLift_def] using hge
      refine ⟨X.edgeGeodesic (γ⁻¹ * δ, e) t,
        X.edgeGeodesic_subset_realize hge' ⟨t, ht, rfl⟩, ?_⟩
      simp [edgeGeodesic, mul_smul]
  · rintro ⟨x, hx | hx, rfl⟩
    · obtain ⟨⟨δ, v⟩, hp, rfl⟩ := mem_iUnion₂.mp hx
      have hp' : (γ * δ, v) ∈ V(X.smulLift γ C) := by simpa [smulLift_def, mul_assoc] using hp
      simpa [vertexPoint, mul_smul] using X.vertexPoint_mem_realize hp'
    · obtain ⟨⟨δ, e⟩, hge, t, ht, rfl⟩ := mem_iUnion₂.mp hx
      have hge' : (γ * δ, e) ∈ E(X.smulLift γ C) := by simpa [smulLift_def, mul_assoc] using hge
      simpa [edgeGeodesic, mul_smul] using X.edgeGeodesic_subset_realize hge' ⟨t, ht, rfl⟩

/-- Every element of `X.compStab C` preserves `X.realize C` when `C` is induced in `X.liftGraph H`.
-/
theorem smul_realize_of_mem_compStab (X : CarrierGraph M V E) {H : Graph V E}
    {C : Graph (M.subgroup × V) (M.subgroup × E)} (hind : C.IsInducedSubgraph (X.liftGraph H))
    {g : OrthochronousLorentz (HypVec m)} (hg : g ∈ X.compStab C) :
    g • X.realize C = X.realize C := by
  obtain ⟨hgM, _⟩ := mem_compStab.mp hg
  have hγ : (⟨g, hgM⟩ : M.subgroup) ∈ compStabAux C := mem_compStab_subtype.mp hg
  have hEq : X.smulLift ⟨g, hgM⟩ C = C :=
    (mem_compStabAux_iff_smulLiftAux_eq hind).mp hγ
  calc g • X.realize C = X.realize (X.smulLift ⟨g, hgM⟩ C) := (X.realize_smulLift ⟨g, hgM⟩ C).symm
    _ = X.realize C := by rw [hEq]

/-- For any lift component `C`, `X.compStab C ≤ setStab M (X.realize C)`. -/
theorem compStab_le_setStab (X : CarrierGraph M V E) {H : Graph V E}
    {C : Graph (M.subgroup × V) (M.subgroup × E)} (hC : X.IsLiftComp H C) :
    X.compStab C ≤ setStab M (X.realize C) := fun _ hg ↦
  ⟨X.compStab_le C hg, X.smul_realize_of_mem_compStab hC.isInducedSubgraph hg⟩

/-! ### 4. standard Lean axioms Universal-Cover Elevation and Decomposition Theorems -/

/-- Every connected subgraph `H` admits a universal-cover component elevation. -/
theorem liftComp_exists (X : CarrierGraph M V E) {H : Graph V E} (hconn : H.Connected) :
    ∃ C, X.IsLiftComp H C :=
  liftCompAux_exists X.graph X.orient X.edgeHolonomy hconn

/-- The geometric realization of every component elevation is nonempty. -/
theorem realize_nonempty (X : CarrierGraph M V E) {H : Graph V E}
    {C : Graph (M.subgroup × V) (M.subgroup × E)} (hC : X.IsLiftComp H C) :
    (X.realize C).Nonempty := by
  obtain ⟨p, hp⟩ := hC.nonempty
  exact ⟨X.vertexPoint p, X.vertexPoint_mem_realize hp⟩

/-- Deck transformations preserve `IsLiftComp`. -/
theorem isLiftComp_smulLift (X : CarrierGraph M V E) {H : Graph V E}
    {C : Graph (M.subgroup × V) (M.subgroup × E)} (hC : X.IsLiftComp H C) (γ : M.subgroup) :
    X.IsLiftComp H (X.smulLift γ C) :=
  isConnectedComponentOf_smulLiftAux γ hC

/-- Transitivity of the deck group on component elevations of a connected subgraph `H ≤ X.graph`. -/
theorem liftComp_transitive (X : CarrierGraph M V E) {H : Graph V E} (hH : H ≤ X.graph)
    (hconn : H.Connected) {C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)}
    (hC₁ : X.IsLiftComp H C₁) (hC₂ : X.IsLiftComp H C₂) :
    ∃ γ : M.subgroup, X.smulLift γ C₁ = C₂ :=
  liftCompAux_transitive hH hconn hC₁ hC₂

/-- Distinct deck translates of a component elevation have disjoint vertex sets. -/
theorem liftComp_disjoint_or_eq (X : CarrierGraph M V E) {H : Graph V E}
    {C : Graph (M.subgroup × V) (M.subgroup × E)} (hC : X.IsLiftComp H C) (γ : M.subgroup)
    (hinter : (V(X.smulLift γ C) ∩ V(C)).Nonempty) :
    X.smulLift γ C = C :=
  liftCompAux_disjoint_or_eq hC γ hinter

/-- Subgraph component elevation existence with geometric and stabilizer inclusion. -/
theorem liftComp_subset_exists (X : CarrierGraph M V E) {H₁ H₂ : Graph V E}
    (h12 : H₁ ≤ H₂) (h2G : H₂ ≤ X.graph) (h2conn : H₂.Connected) (h1conn : H₁.Connected)
    {C₂ : Graph (M.subgroup × V) (M.subgroup × E)} (hC₂ : X.IsLiftComp H₂ C₂) :
    ∃ C₁, X.IsLiftComp H₁ C₁ ∧ C₁ ≤ C₂ ∧ X.realize C₁ ⊆ X.realize C₂ ∧
      X.compStab C₁ ≤ X.compStab C₂ := by
  obtain ⟨C₁, hC₁, hle, hstab⟩ := liftCompAux_subset_exists h12 h2G h2conn h1conn hC₂
  exact ⟨C₁, hC₁, hle, X.realize_mono hle, compStab_le_iff.mpr hstab⟩

/-- $\pi_1$-surjectivity: the full covering multigraph `X.liftGraph X.graph` has stabilizer
`M.subgroup`. -/
@[simp] theorem compStab_liftGraph_self (X : CarrierGraph M V E) :
    X.compStab (X.liftGraph X.graph) = M.subgroup := by
  ext g
  rw [compStab_def, liftGraph_def, compStabAux_liftGraph_self, Subgroup.mem_map]
  exact ⟨fun ⟨⟨_, hg⟩, _, hEq⟩ ↦ hEq ▸ hg, fun hg ↦ ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩⟩

/-- Every component elevation of `X.graph` equals `X.liftGraph X.graph` and has stabilizer
`M.subgroup`. -/
theorem compStab_eq_subgroup_of_isLiftComp_graph (X : CarrierGraph M V E)
    {C : Graph (M.subgroup × V) (M.subgroup × E)} (hC : X.IsLiftComp X.graph C) :
    C = X.liftGraph X.graph ∧ X.compStab C = M.subgroup := by
  have hEq : C = X.liftGraph X.graph :=
    eq_liftGraph_self_of_isConnectedComponentOf X.liftConnected hC
  exact ⟨hEq, hEq ▸ X.compStab_liftGraph_self⟩

/-- Stallings $2$-core stabilizer equality for connected non-tree subgraphs `H ≤ X.graph`. -/
theorem compStab_twoCore_eq (X : CarrierGraph M V E) {H : Graph V E} (hHG : H ≤ X.graph)
    {C C' : Graph (M.subgroup × V) (M.subgroup × E)}
    (hC : X.IsLiftComp H C) (hC' : X.IsLiftComp H.twoCore C') (hle : C' ≤ C) :
    X.compStab C' = X.compStab C :=
  compStab_eq_iff.mpr (compStabAux_twoCore_eq hHG hC hC' hle)

/-- Uniqueness of the Stallings $2$-core component elevation inside any component elevation of a
non-tree connected subgraph `H ≤ X.graph`. -/
theorem twoCore_liftComp_unique_in (X : CarrierGraph M V E) {H : Graph V E}
    (hHG : H ≤ X.graph) (hconn : H.Connected) (hnt : ¬ H.IsTree)
    {C C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)}
    (hC : X.IsLiftComp H C) (hC₁ : X.IsLiftComp H.twoCore C₁) (hC₂ : X.IsLiftComp H.twoCore C₂)
    (hle₁ : C₁ ≤ C) (hle₂ : C₂ ≤ C) :
    C₁ = C₂ :=
  twoCore_liftCompAux_unique_in hHG hconn hnt hC hC₁ hC₂ hle₁ hle₂

/-- Monotonicity of Stallings $2$-core component elevations inside a common supergraph elevation. -/
theorem twoCore_liftComp_le_of_le (X : CarrierGraph M V E) {H₁ H₂ : Graph V E}
    (h12 : H₁ ≤ H₂) (h2G : H₂ ≤ X.graph) (h1conn : H₁.Connected) (h2conn : H₂.Connected)
    (h1nt : ¬ H₁.IsTree) {C₂ C₁' C₂' : Graph (M.subgroup × V) (M.subgroup × E)}
    (hC₂ : X.IsLiftComp H₂ C₂)
    (hC₁' : X.IsLiftComp H₁.twoCore C₁') (hle₁ : C₁' ≤ C₂)
    (hC₂' : X.IsLiftComp H₂.twoCore C₂') (hle₂ : C₂' ≤ C₂) :
    C₁' ≤ C₂' :=
  twoCore_liftCompAux_le_of_le h12 h2G h1conn h2conn h1nt hC₂ hC₁' hle₁ hC₂' hle₂

private lemma dist_step_liftGraph_eq (X : CarrierGraph M V E) {H : Graph V E}
    {ge : M.subgroup × E} {p q : M.subgroup × V}
    (hlink : (X.liftGraph H).IsLink ge p q) :
    dist (X.vertexPoint p) (X.vertexPoint q) = X.edgeLength ge.2 := by
  obtain ⟨heG, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hlink
  · simp [vertexPoint, X.edgeLength_of_mem heG, mul_smul]
  · rw [dist_comm]
    simp [vertexPoint, X.edgeLength_of_mem heG, mul_smul]

private lemma edgeGeodesic_mem_convexHull_vertices (X : CarrierGraph M V E) {H : Graph V E}
    {C : Graph (M.subgroup × V) (M.subgroup × E)} (hCL : C ≤ X.liftGraph H)
    {ge : M.subgroup × E} (hge : ge ∈ E(C)) :
    X.edgeGeodesic ge '' Icc (0 : ℝ) 1 ⊆
      Metric.closedGeodesicConvexHull (⋃ p ∈ V(C), {X.vertexPoint p}) := by
  obtain ⟨p, q, hlinkC⟩ := Graph.exists_isLink_of_mem_edgeSet hge
  have hlinkL := hlinkC.mono hCL
  obtain ⟨heG, _, hpq⟩ := hlinkL
  let Vset : Set (HypSpace m) := ⋃ r ∈ V(C), {X.vertexPoint r}
  have hp_hull : X.vertexPoint p ∈ Metric.closedGeodesicConvexHull Vset :=
    Metric.subset_closedGeodesicConvexHull Vset (mem_iUnion₂.mpr ⟨p, hlinkC.left_mem, rfl⟩)
  have hq_hull : X.vertexPoint q ∈ Metric.closedGeodesicConvexHull Vset :=
    Metric.subset_closedGeodesicConvexHull Vset (mem_iUnion₂.mpr ⟨q, hlinkC.right_mem, rfl⟩)
  rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have hseg := (X.isConstSpeedGeodesic_orientedEdgeGeodesic ge heG false).isGeodesicSegment
    have h0 : X.orientedEdgeGeodesic ge false 0 = X.vertexPoint p := by
      rw [X.orientedEdgeGeodesic_zero ge heG false, orientedStartAux_false, ← hp]
    have h1 : X.orientedEdgeGeodesic ge false 1 = X.vertexPoint q := by
      rw [X.orientedEdgeGeodesic_one ge heG false, orientedEndAux_false, ← hq]
    rw [h0, h1] at hseg
    rintro _ ⟨t, ht, rfl⟩
    exact Metric.isGeodesicallyConvex_iff.mp
      (Metric.isGeodesicallyConvex_closedGeodesicConvexHull Vset) hseg hp_hull hq_hull t ht
  · have hseg := (X.isConstSpeedGeodesic_orientedEdgeGeodesic ge heG true).isGeodesicSegment
    have h0 : X.orientedEdgeGeodesic ge true 0 = X.vertexPoint p := by
      rw [X.orientedEdgeGeodesic_zero ge heG true, orientedStartAux_true, ← hp]
    have h1 : X.orientedEdgeGeodesic ge true 1 = X.vertexPoint q := by
      rw [X.orientedEdgeGeodesic_one ge heG true, orientedEndAux_true, ← hq]
    rw [h0, h1] at hseg
    rw [← X.orientedEdgeGeodesic_image_Icc ge true]
    rintro _ ⟨t, ht, rfl⟩
    exact Metric.isGeodesicallyConvex_iff.mp
      (Metric.isGeodesicallyConvex_closedGeodesicConvexHull Vset) hseg hp_hull hq_hull t ht

/-- **Tree component elevation theorem**: for any tree `H` and any component elevation `C` of `H` in
`X.liftGraph H`, the stabilizer `X.compStab C` is trivial (`⊥`), `X.realize C` is bounded, and its
metric diameter is at most $\sum_{e \in E(H)} \ell(e)$. -/
theorem tree_liftComp_props (X : CarrierGraph M V E) {H : Graph V E} (htree : H.IsTree)
    {C : Graph (M.subgroup × V) (M.subgroup × E)} (hC : X.IsLiftComp H C) :
    X.compStab C = ⊥ ∧
      Bornology.IsBounded (X.realize C) ∧
      Metric.diam (X.realize C) ≤
        ∑ e ∈ @Finset.filter E (· ∈ E(H)) (Classical.decPred _) Finset.univ, X.edgeLength e := by
  classical
  obtain ⟨hstab_aux, _, _, hpaths⟩ := tree_liftCompAux_props htree hC
  let sH : Finset E := @Finset.filter E (· ∈ E(H)) (Classical.decPred _) Finset.univ
  set B : ℝ := ∑ e ∈ sH, X.edgeLength e
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun e _ ↦ X.edgeLength_nonneg e
  have hwalk_dist : ∀ {p q : M.subgroup × V} (w : C.Walk p q),
      dist (X.vertexPoint p) (X.vertexPoint q) ≤
        (w.edges.map (fun ge ↦ X.edgeLength ge.2)).sum := by
    intro p q w
    induction w with
    | nil => simp
    | @cons p r q ge hlink w' ih =>
      simp only [Graph.Walk.edges_cons, List.map_cons, List.sum_cons]
      have hstep := X.dist_step_liftGraph_eq (hlink.mono hC.le)
      linarith [dist_triangle (X.vertexPoint p) (X.vertexPoint r) (X.vertexPoint q)]
  let Vset : Set (HypSpace m) := ⋃ p ∈ V(C), {X.vertexPoint p}
  have hV_dist : ∀ x ∈ Vset, ∀ y ∈ Vset, dist x y ≤ B := by
    intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_iUnion₂.mp hy
    obtain ⟨w, _, hnodup, hmemH⟩ := hpaths p hp q hq
    have hw_le := hwalk_dist w
    have hmap_eq : w.edges.map (fun ge ↦ X.edgeLength ge.2) =
        (w.edges.map Prod.snd).map X.edgeLength := by simp [List.map_map]
    rw [hmap_eq, ← List.sum_toFinset _ hnodup] at hw_le
    have hsub : (w.edges.map Prod.snd).toFinset ⊆ sH := fun e he ↦ by
      simp only [sH, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmemH e (List.mem_toFinset.mp he)
    exact hw_le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ X.edgeLength_nonneg e)
  have hreal_sub : X.realize C ⊆ Metric.closedGeodesicConvexHull Vset :=
    union_subset (Metric.subset_closedGeodesicConvexHull Vset)
      (iUnion₂_subset fun ge hge ↦ X.edgeGeodesic_mem_convexHull_vertices hC.le hge)
  have hreal_dist : ∀ x ∈ X.realize C, ∀ y ∈ X.realize C, dist x y ≤ B := fun x hx y hy ↦
    Metric.forall_dist_le_closedGeodesicConvexHull hV_dist x (hreal_sub hx) y (hreal_sub hy)
  exact ⟨compStab_eq_bot_iff.mpr hstab_aux, Metric.isBounded_iff.mpr ⟨B, hreal_dist⟩,
    Metric.diam_le_of_forall_dist_le hB_nn hreal_dist⟩

/-- **Single-edge Bass–Serre geometric and stabilizer decomposition**: for a finite connected
subgraph `Z ≤ X.graph`, spanning subgraph `Y ≤s Z` with `E(Z) = insert e E(Y)`, link
`Z.IsLink e u v` between components `W₁, W₂` of `Y`, and component elevation `C_Z` of `Z`, there
exist an edge lift `σ` of `e` and component elevations `C₁, C₂` inside `C_Z` satisfying all
geometric covering and Bass–Serre stabilizer formulas. -/
theorem singleEdge_liftComp_decomp (X : CarrierGraph M V E) {Y Z W₁ W₂ : Graph V E}
    {e : E} {u v : V} (hZG : Z ≤ X.graph) (hZconn : Z.Connected) (hYZ : Y ≤s Z)
    (hEZ : E(Z) = insert e E(Y)) (hlink : Z.IsLink e u v)
    (hW₁ : W₁.IsConnectedComponentOf Y) (hW₂ : W₂.IsConnectedComponentOf Y)
    (hu : u ∈ V(W₁)) (hv : v ∈ V(W₂))
    {C_Z : Graph (M.subgroup × V) (M.subgroup × E)} (hC_Z : X.IsLiftComp Z C_Z) :
    ∃ (σ : ℝ → HypSpace m) (C₁ C₂ : Graph (M.subgroup × V) (M.subgroup × E)),
      X.IsIncidentEdgeLift e σ C₁ C₂ ∧
      X.IsLiftComp W₁ C₁ ∧ X.IsLiftComp W₂ C₂ ∧
      C₁ ≤ C_Z ∧ C₂ ≤ C_Z ∧
      X.realize C₁ ⊆ X.realize C_Z ∧ X.realize C₂ ⊆ X.realize C_Z ∧
      X.compStab C₁ ≤ X.compStab C_Z ∧ X.compStab C₂ ≤ X.compStab C_Z ∧
      σ 0 ∈ X.realize C₁ ∧ σ 1 ∈ X.realize C₂ ∧ σ '' Icc (0 : ℝ) 1 ⊆ X.realize C_Z ∧
      (∀ {C_Z'}, X.IsLiftComp Z.twoCore C_Z' → C_Z' ≤ C_Z → e ∈ E(Z.twoCore) →
        σ '' Icc (0 : ℝ) 1 ⊆ X.realize C_Z' ∧
          X.realize C_Z ⊆ X.realize C_Z' ∪
            ⋃ γ ∈ (X.compStab C_Z).carrier, γ • (X.realize C₁ ∪ X.realize C₂)) ∧
      (¬ W₁.IsTree ∧ W₂.IsTree → X.compStab C₁ = X.compStab C_Z ∧
        X.realize C_Z ⊆ X.realize C₁ ∪
          ⋃ γ ∈ (X.compStab C₁).carrier, γ • (σ '' Icc (0 : ℝ) 1 ∪ X.realize C₂)) ∧
      (W₁ ≠ W₂ → X.compStab C_Z = X.compStab C₁ ⊔ X.compStab C₂) ∧
      (W₁ = W₂ → ∃ g : M.subgroup, g.1 ∈ X.compStab C_Z ∧
        X.smulLift g C₁ = C₂ ∧ X.realize C₂ = g.1 • X.realize C₁ ∧
        X.compStab C_Z = X.compStab C₁ ⊔ Subgroup.zpowers g.1) := by
  have heG : e ∈ E(X.graph) := hZG.edgeSet_mono hlink.edge_mem
  obtain ⟨δ, rev, C₁, C₂, hδe, _, hC₁, hC₂, hC₁_le, hC₂_le, hstab₁, hstab₂,
      hp₀, hq₀, hcase1, hcase2, hcase_ne, hcase_eq⟩ :=
    singleEdge_liftCompAux_decomp hZG hZconn hYZ hEZ hlink hW₁ hW₂ hu hv hC_Z
  let σ : ℝ → HypSpace m := X.orientedEdgeGeodesic (δ, e) rev
  have hσ_img : σ '' Icc (0 : ℝ) 1 = X.edgeGeodesic (δ, e) '' Icc (0 : ℝ) 1 :=
    X.orientedEdgeGeodesic_image_Icc (δ, e) rev
  have hσ_inc : X.IsIncidentEdgeLift e σ C₁ C₂ := ⟨heG, δ, rev, rfl, hp₀, hq₀⟩
  refine ⟨σ, C₁, C₂, hσ_inc, hC₁, hC₂, hC₁_le, hC₂_le,
    X.realize_mono hC₁_le, X.realize_mono hC₂_le,
    compStab_le_iff.mpr hstab₁, compStab_le_iff.mpr hstab₂,
    hσ_inc.zero_mem_realize, hσ_inc.one_mem_realize,
    hσ_img ▸ X.edgeGeodesic_subset_realize hδe, ?_, ?_, ?_, ?_⟩
  · intro C_Z' hC_Z' hC_Z'_le he_core
    obtain ⟨hδe', hverts, hedges⟩ := hcase1 hC_Z' hC_Z'_le he_core
    refine ⟨hσ_img ▸ X.edgeGeodesic_subset_realize hδe', ?_⟩
    rintro x (hx | hx)
    · obtain ⟨p, hp, rfl⟩ := mem_iUnion₂.mp hx
      obtain ⟨γ, hγ, hp₁ | hp₂⟩ := hverts p hp
      · refine Or.inr (mem_iUnion₂.mpr ⟨γ.1, mem_compStab_subtype.mpr hγ, ?_⟩)
        rw [Set.smul_set_union, ← X.realize_smulLift]
        exact Or.inl (X.vertexPoint_mem_realize hp₁)
      · refine Or.inr (mem_iUnion₂.mpr ⟨γ.1, mem_compStab_subtype.mpr hγ, ?_⟩)
        rw [Set.smul_set_union, ← X.realize_smulLift, ← X.realize_smulLift]
        exact Or.inr (X.vertexPoint_mem_realize hp₂)
    · obtain ⟨ge, hge, hxge⟩ := mem_iUnion₂.mp hx
      rcases hedges ge hge with hcore | ⟨γ, hγ, hge₁ | hge₂⟩
      · exact Or.inl (X.edgeGeodesic_subset_realize hcore hxge)
      · refine Or.inr (mem_iUnion₂.mpr ⟨γ.1, mem_compStab_subtype.mpr hγ, ?_⟩)
        rw [Set.smul_set_union, ← X.realize_smulLift]
        exact Or.inl (X.edgeGeodesic_subset_realize hge₁ hxge)
      · refine Or.inr (mem_iUnion₂.mpr ⟨γ.1, mem_compStab_subtype.mpr hγ, ?_⟩)
        rw [Set.smul_set_union, ← X.realize_smulLift, ← X.realize_smulLift]
        exact Or.inr (X.edgeGeodesic_subset_realize hge₂ hxge)
  · intro hnt_t
    obtain ⟨hstab_eq, hverts, hedges⟩ := hcase2 hnt_t
    refine ⟨compStab_eq_iff.mpr hstab_eq, ?_⟩
    rintro x (hx | hx)
    · obtain ⟨p, hp, rfl⟩ := mem_iUnion₂.mp hx
      rcases hverts p hp with hp₁ | ⟨γ, hγ, hp₂⟩
      · exact Or.inl (X.vertexPoint_mem_realize hp₁)
      · refine Or.inr (mem_iUnion₂.mpr ⟨γ.1, mem_compStab_subtype.mpr hγ, ?_⟩)
        rw [Set.smul_set_union, ← X.realize_smulLift]
        exact Or.inr (X.vertexPoint_mem_realize hp₂)
    · obtain ⟨ge, hge, hxge⟩ := mem_iUnion₂.mp hx
      rcases hedges ge hge with hge₁ | ⟨γ, hγ, rfl | hge₂⟩
      · exact Or.inl (X.edgeGeodesic_subset_realize hge₁ hxge)
      · refine Or.inr (mem_iUnion₂.mpr ⟨γ.1, mem_compStab_subtype.mpr hγ, ?_⟩)
        rw [Set.smul_set_union, hσ_img]
        obtain ⟨t, ht, rfl⟩ := hxge
        exact Or.inl ⟨X.edgeGeodesic (δ, e) t, ⟨t, ht, rfl⟩,
          (X.edgeGeodesic_smul γ (δ, e) t).symm⟩
      · refine Or.inr (mem_iUnion₂.mpr ⟨γ.1, mem_compStab_subtype.mpr hγ, ?_⟩)
        rw [Set.smul_set_union, ← X.realize_smulLift]
        exact Or.inr (X.edgeGeodesic_subset_realize hge₂ hxge)
  · intro hne
    rw [compStab_def, hcase_ne hne, Subgroup.map_sup, ← compStab_def, ← compStab_def]
  · intro heq
    obtain ⟨g, hg, hsmul_eq, hstab_sup⟩ := hcase_eq heq
    have hsmul' : X.smulLift g C₁ = C₂ := hsmul_eq
    refine ⟨g, mem_compStab_subtype.mpr hg, hsmul', ?_, ?_⟩
    · rw [← hsmul', X.realize_smulLift]
    · rw [compStab_def, hstab_sup, Subgroup.map_sup, ← compStab_def, MonoidHom.map_zpowers,
        Subgroup.coe_subtype]

end CarrierGraph

end ConcreteCarrierGraph

end TauCeti
