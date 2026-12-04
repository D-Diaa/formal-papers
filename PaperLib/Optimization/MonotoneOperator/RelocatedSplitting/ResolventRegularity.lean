module

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Optimization.FirstOrder.BoundedRegularity
import PaperLib.Optimization.MonotoneOperator.JointResolvent

/-!
# Joint Resolvent Regularity, Projection Scaling, and Averaged Contractions

Reusable Hilbert-space and inner-product-space regularity infrastructure for relocated splitting
algorithms:

1. **Hilbert-space projection scaling** (`namespace PaperLib.Metric`):
   the positive-scaling commutation identity
   `nearestPointProj ((γ • ·) '' Y) y = γ • nearestPointProj Y (γ⁻¹ • y)` for `0 < γ`, plus a
   two-point non-convexity sharpness witness.
2. **Averagedness of Banach contractions** (`namespace PaperLib`): every `K`-contraction on a real
   inner product space (`ContractingWith K T`) is `((K + 1) / 2)`-averaged.
3. **Joint resolvent relocation, Lipschitz bounds, and continuity**
   (`namespace PaperLib.MonotoneOperator`): the resolvent relocation identity
   `resolvent A γ x = resolvent A δ ((δ / γ) • x + (1 - δ / γ) • resolvent A γ x)`, joint
   perturbation and graph-anchor bounds, local Lipschitz continuity on bounded sets with step sizes
   bounded away from zero and on compact subsets of `H × (0, ∞)`, joint continuity on
   `H × (0, ∞)`, and continuity of `resolvent A γ` for fixed `γ > 0`.
4. **Nontrivial positive and sharpness witnesses** (`[Nontrivial H]`): joint continuity on
   `H × [0, ∞)` and `(1 / 2)`-averagedness on `ofFun id`; non-convex failure of firm
   nonexpansiveness for `nearestPointProj` on a two-point set; and boundary non-extendability to the
   identity at `γ = 0` for `resolvent` of a normal cone.

## Main results

- `PaperLib.Metric.nearestPointProj_image_smul`,
  `PaperLib.Metric.not_isFirmlyNonexpansive_nearestPointProj_neg_pair`,
  `PaperLib.Metric.not_isFirmlyNonexpansive_nearestPointProj_pair`
- `PaperLib.IsAveraged.of_contractingWith`
- `PaperLib.MonotoneOperator.IsMaximalMonotone.resolvent_relocate_eq`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.norm_resolvent_sub_resolvent_joint_le`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.norm_sub_resolvent_le_of_mem_graph`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.lipschitzOnWith_resolvent_prod_of_mem_graph`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.lipschitzOn_resolvent_prod_of_bounds`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.lipschitzOn_resolvent_prod_of_isCompact`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.continuousOn_resolvent_prod`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.continuous_resolvent`
- `PaperLib.MonotoneOperator.continuousOn_resolvent_ofFun_id`,
  `PaperLib.MonotoneOperator.isAveraged_resolvent_ofFun_id_one`,
  `PaperLib.MonotoneOperator.exists_nontrivial_isAveraged_resolvent_ofFun_id`,
  `PaperLib.MonotoneOperator.resolvent_convexNormalCone_singleton`,
  `PaperLib.MonotoneOperator.tendsto_resolvent_convexNormalCone_singleton_nhdsWithin_zero`,
  `PaperLib.MonotoneOperator.resolvent_convexNormalCone_singleton_boundary`,
  `PaperLib.MonotoneOperator.exists_nontrivial_isMaximalMonotone_not_tendsto_resolvent_id`

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017. DOI: 10.1007/978-3-319-48311-5.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998. DOI: 10.1007/978-3-642-02431-3.
- G. J. Minty, *Monotone (nonlinear) operators in Hilbert space*, Duke Math. J. 29 (1962),
  341–346. DOI: 10.1215/s0012-7094-62-02933-2.
- J. Eckstein and D. P. Bertsekas, *On the Douglas–Rachford splitting method and the proximal
  point algorithm for maximal monotone operators*, Math. Program. 55 (1992), 293–318.
  DOI: 10.1007/bf01581204.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### Hilbert-Space Projection Scaling -/

namespace PaperLib.Metric

open _root_.Metric

section HilbertProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Positive scalar scaling commutes with nearest-point projection onto a nonempty closed convex
subset `Y` of a real Hilbert space:
`nearestPointProj ((γ • ·) '' Y) y = γ • nearestPointProj Y (γ⁻¹ • y)` for `0 < γ`. -/
theorem nearestPointProj_image_smul {Y : Set H} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hY_conv : Convex ℝ Y) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    nearestPointProj ((γ • ·) '' Y) y = γ • nearestPointProj Y (γ⁻¹ • y) := by
  let S : Set H := (γ • ·) '' Y
  have hS_ne : S.Nonempty := hY_ne.image _
  have hS_eq : S = (fun z : H ↦ γ⁻¹ • z) ⁻¹' Y := by
    ext z
    simp only [S, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w, hw, hzw⟩ ↦ by rw [← hzw, inv_smul_smul₀ hγ.ne']; exact hw,
      fun hz ↦ ⟨γ⁻¹ • z, hz, smul_inv_smul₀ hγ.ne' z⟩⟩
  have hS_closed : IsClosed S :=
    hS_eq ▸ hY_closed.preimage (continuous_const.smul continuous_id)
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
    refine ⟨s • a + t • b, hY_conv ha hb hs ht hst, ?_⟩
    dsimp only
    rw [smul_add, smul_comm γ s a, smul_comm γ t b]
  have hunp_Y : γ⁻¹ • y ∈ unpSet Y := by
    rw [unpSet_eq_univ_of_isClosed_convex hY_ne hY_closed hY_conv]
    trivial
  have hunp_S : y ∈ unpSet S := by
    rw [unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]
    trivial
  set p : H := nearestPointProj Y (γ⁻¹ • y)
  have hp_proj : p ∈ metricProjSet Y (γ⁻¹ • y) :=
    nearestPointProj_mem_metricProjSet (metricProjSet_nonempty_of_mem_unpSet hunp_Y)
  obtain ⟨hpY, hp_inner⟩ := (mem_metricProjSet_iff_inner_le_zero hY_conv).mp hp_proj
  have hmem_S : γ • p ∈ metricProjSet S y := by
    rw [mem_metricProjSet_iff_inner_le_zero hS_conv]
    refine ⟨⟨p, hpY, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hy : y - γ • p = γ • (γ⁻¹ • y - p) := by
      rw [smul_sub, smul_inv_smul₀ hγ.ne']
    have hq_sub : γ • q - γ • p = γ • (q - p) := (smul_sub γ q p).symm
    rw [hy, hq_sub, real_inner_smul_left, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hγ.le
      (mul_nonpos_of_nonneg_of_nonpos hγ.le (hp_inner q hq))
  exact (eq_nearestPointProj_of_mem_unpSet hunp_S hmem_S).symm

end HilbertProjection

section ProjectionWitness

/-- Universal sharpness witness for convexity in `Metric.isFirmlyNonexpansive_nearestPointProj`:
in any real inner product space and for any nonzero `v : H`, the nonempty closed two-point set
`{-v, v}` fails to be `1`-Lipschitz and hence fails firm nonexpansiveness of `nearestPointProj`. -/
theorem not_isFirmlyNonexpansive_nearestPointProj_neg_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : H} (hv : v ≠ 0) :
    ({-v, v} : Set H).Nonempty ∧ IsClosed ({-v, v} : Set H) ∧
      ¬ LipschitzWith 1 (nearestPointProj ({-v, v} : Set H)) ∧
      ¬ IsFirmlyNonexpansive (nearestPointProj ({-v, v} : Set H)) := by
  let C : Set H := {-v, v}
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x₁ : H := (1 / 2 : ℝ) • v
  let x₂ : H := -(1 / 2 : ℝ) • v
  have hdist₁_v : dist x₁ v = (1 / 2 : ℝ) * ‖v‖ := by
    rw [dist_eq_norm, show x₁ - v = (-1 / 2 : ℝ) • v by dsimp only [x₁]; module]
    rw [norm_smul, Real.norm_of_nonpos (by norm_num)]; ring
  have hdist₁_nv : dist x₁ (-v) = (3 / 2 : ℝ) * ‖v‖ := by
    rw [dist_eq_norm, show x₁ - (-v) = (3 / 2 : ℝ) • v by dsimp only [x₁]; module]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hdist₂_nv : dist x₂ (-v) = (1 / 2 : ℝ) * ‖v‖ := by
    rw [dist_eq_norm, show x₂ - (-v) = (1 / 2 : ℝ) • v by dsimp only [x₂]; module]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hdist₂_v : dist x₂ v = (3 / 2 : ℝ) * ‖v‖ := by
    rw [dist_eq_norm, show x₂ - v = (-3 / 2 : ℝ) • v by dsimp only [x₂]; module]
    rw [norm_smul, Real.norm_of_nonpos (by norm_num)]; ring
  have hx₁_proj : nearestPointProj C x₁ = v := by
    have hv_mem : v ∈ metricProjSet C x₁ := by
      rw [mem_metricProjSet_iff]
      refine ⟨by simp [C], fun q hq ↦ ?_⟩
      rcases hq with rfl | rfl <;> linarith
    have hunp : x₁ ∈ unpSet C := by
      rw [mem_unpSet_iff, hasUniqueNearestPoint_iff]
      refine ⟨v, hv_mem, fun q hq ↦ ?_⟩
      dsimp only at hq
      rw [mem_metricProjSet_iff] at hq
      rcases hq.1 with rfl | rfl
      · linarith [hq.2 v (by simp [C])]
      · rfl
    exact (eq_nearestPointProj_of_mem_unpSet hunp hv_mem).symm
  have hx₂_proj : nearestPointProj C x₂ = -v := by
    have hnv_mem : -v ∈ metricProjSet C x₂ := by
      rw [mem_metricProjSet_iff]
      refine ⟨by simp [C], fun q hq ↦ ?_⟩
      rcases hq with rfl | rfl <;> linarith
    have hunp : x₂ ∈ unpSet C := by
      rw [mem_unpSet_iff, hasUniqueNearestPoint_iff]
      refine ⟨-v, hnv_mem, fun q hq ↦ ?_⟩
      dsimp only at hq
      rw [mem_metricProjSet_iff] at hq
      rcases hq.1 with rfl | hq2
      · rfl
      · rw [hq2] at hq
        linarith [hq.2 (-v) (by simp [C])]
    exact (eq_nearestPointProj_of_mem_unpSet hunp hnv_mem).symm
  have hnot_lip : ¬ LipschitzWith 1 (nearestPointProj C) := by
    intro hlip
    have hle := hlip.dist_le_mul x₁ x₂
    rw [NNReal.coe_one, one_mul, hx₁_proj, hx₂_proj, dist_eq_norm, dist_eq_norm] at hle
    have h1 : ‖v - (-v)‖ = 2 * ‖v‖ := by
      rw [sub_neg_eq_add, ← two_smul ℝ v, norm_smul, Real.norm_ofNat]
    have h2 : ‖x₁ - x₂‖ = ‖v‖ := by
      rw [show x₁ - x₂ = v by dsimp only [x₁, x₂]; module]
    rw [h1, h2] at hle
    linarith
  exact ⟨Set.insert_nonempty (-v) {v}, ((finite_singleton v).insert (-v)).isClosed,
    hnot_lip, fun hfirm ↦ hnot_lip hfirm.lipschitzWith_one⟩

/-- Sharpness witness for convexity in `Metric.isFirmlyNonexpansive_nearestPointProj`: in any
nontrivial real inner product space, the nearest-point projection onto the nonempty closed
two-point set `{-v, v}` (`v ≠ 0`) fails to be `1`-Lipschitz and hence fails firm
nonexpansiveness. -/
theorem not_isFirmlyNonexpansive_nearestPointProj_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ C : Set H, C.Nonempty ∧ IsClosed C ∧
      ¬ LipschitzWith 1 (nearestPointProj C) ∧
      ¬ IsFirmlyNonexpansive (nearestPointProj C) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact ⟨{-v, v}, not_isFirmlyNonexpansive_nearestPointProj_neg_pair hv⟩

end ProjectionWitness

end PaperLib.Metric

/-! ### Averagedness of Contractions -/

namespace PaperLib

section AveragedContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every `K`-contraction `T : E → E` on a real inner product space (`K < 1`) is
`((K + 1) / 2)`-averaged. -/
theorem IsAveraged.of_contractingWith {K : ℝ≥0} {T : E → E} (hT : ContractingWith K T) :
    IsAveraged (((K : ℝ) + 1) / 2) T := by
  let α : ℝ := ((K : ℝ) + 1) / 2
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hK1 : (K : ℝ) < 1 := hT.1
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith
  let N : E → E := fun x ↦ α⁻¹ • (T x - (1 - α) • x)
  refine isAveraged_iff.mpr
    ⟨⟨hα0, hα1⟩, N, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub : N x - N y = α⁻¹ • ((T x - T y) - (1 - α) • (x - y)) := by
      dsimp only [N]
      rw [← smul_sub, sub_sub_sub_comm, ← smul_sub]
    have hT_lip : ‖T x - T y‖ ≤ (K : ℝ) * ‖x - y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hT.2.dist_le_mul x y
    have htri : ‖(T x - T y) - (1 - α) • (x - y)‖ ≤ α * ‖x - y‖ := by
      calc ‖(T x - T y) - (1 - α) • (x - y)‖
          ≤ ‖T x - T y‖ + ‖(1 - α) • (x - y)‖ := norm_sub_le _ _
        _ = ‖T x - T y‖ + (1 - α) * ‖x - y‖ := by
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα1.le)]
        _ ≤ (K : ℝ) * ‖x - y‖ + (1 - α) * ‖x - y‖ := add_le_add hT_lip le_rfl
        _ = ((K : ℝ) + (1 - α)) * ‖x - y‖ := by ring
        _ = α * ‖x - y‖ := by dsimp only [α]; ring_nf
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα0.le)]
    calc α⁻¹ * ‖(T x - T y) - (1 - α) • (x - y)‖
        ≤ α⁻¹ * (α * ‖x - y‖) := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hα0.le)
      _ = ‖x - y‖ := by rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
  · dsimp only [N]
    rw [smul_inv_smul₀ hα0.ne', add_sub_cancel]

end AveragedContraction

end PaperLib

/-! ### Joint Resolvent Regularity and Scaling Identities -/

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator

section HilbertResolventRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Resolvent relocation identity**: for maximally monotone `A`, `0 < γ`, `0 < δ`, and `x : H`,
`resolvent A γ x = resolvent A δ ((δ / γ) • x + (1 - δ / γ) • resolvent A γ x)`. -/
theorem IsMaximalMonotone.resolvent_relocate_eq {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (x : H) :
    resolvent A γ x = resolvent A δ ((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) := by
  rw [hA.eq_resolvent_iff_mem hδ]
  have hdiff : ((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) - resolvent A γ x =
      (δ / γ) • (x - resolvent A γ x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff, smul_smul, show δ⁻¹ * (δ / γ) = γ⁻¹ by field_simp [hδ.ne', hγ.ne']]
  exact hA.sub_resolvent_mem hγ x

/-- **Joint perturbation bound**: for maximally monotone `A` on a real Hilbert space `H`,
`0 < γ`, `0 < δ`, and `x y : H`,
`‖resolvent A γ x - resolvent A δ y‖ ≤ ‖x - y‖ + |γ - δ| / γ * ‖x - resolvent A γ x‖`. -/
theorem IsMaximalMonotone.norm_resolvent_sub_resolvent_joint_le {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (x y : H) :
    ‖resolvent A γ x - resolvent A δ y‖ ≤
      ‖x - y‖ + |γ - δ| / γ * ‖x - resolvent A γ x‖ := by
  have hrel : resolvent A γ x =
      resolvent A δ ((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) :=
    IsMaximalMonotone.resolvent_relocate_eq hA hγ hδ x
  have hlip :
      ‖resolvent A δ ((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) - resolvent A δ y‖ ≤
        ‖((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    simpa using (hA.isFirmlyNonexpansive_resolvent hδ).lipschitzWith_one.dist_le_mul _ y
  have hid : ((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) - y =
      (x - y) + ((γ - δ) / γ) • (resolvent A γ x - x) := by
    have h1 : 1 - δ / γ = (γ - δ) / γ := by field_simp [hγ.ne']
    have hsum : δ / γ + (γ - δ) / γ = 1 := by field_simp [hγ.ne']; ring
    rw [h1, smul_sub]
    calc (δ / γ) • x + ((γ - δ) / γ) • resolvent A γ x - y
        = (δ / γ) • x + ((γ - δ) / γ) • x - y +
            (((γ - δ) / γ) • resolvent A γ x - ((γ - δ) / γ) • x) := by abel
      _ = (δ / γ + (γ - δ) / γ) • x - y +
            (((γ - δ) / γ) • resolvent A γ x - ((γ - δ) / γ) • x) := by
          rw [add_smul]
      _ = (x - y) + (((γ - δ) / γ) • resolvent A γ x - ((γ - δ) / γ) • x) := by
          rw [hsum, one_smul]
  calc ‖resolvent A γ x - resolvent A δ y‖
      = ‖resolvent A δ ((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) -
          resolvent A δ y‖ := by conv_lhs => rw [hrel]
    _ ≤ ‖((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) - y‖ := hlip
    _ = ‖(x - y) + ((γ - δ) / γ) • (resolvent A γ x - x)‖ := by rw [hid]
    _ ≤ ‖x - y‖ + ‖((γ - δ) / γ) • (resolvent A γ x - x)‖ := norm_add_le _ _
    _ = ‖x - y‖ + |γ - δ| / γ * ‖x - resolvent A γ x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hγ,
          norm_sub_rev (resolvent A γ x) x]

/-- Optimal graph-anchor residual bound for resolvents of maximally monotone `A`: if `u₀ ∈ A x₀`
and `0 < γ`, then `‖x - resolvent A γ x‖ ≤ ‖x - x₀‖ + γ * ‖u₀‖`. -/
theorem IsMaximalMonotone.norm_sub_resolvent_le_of_mem_graph {A : H → Set H}
    (hA : IsMaximalMonotone A) {x₀ u₀ : H} (hu₀ : u₀ ∈ A x₀) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    ‖x - resolvent A γ x‖ ≤ ‖x - x₀‖ + γ * ‖u₀‖ := by
  set p : H := resolvent A γ x
  set d : H := x - p
  set a : H := x - x₀
  set b : H := γ • u₀
  have hp_mem : γ⁻¹ • d ∈ A p := hA.sub_resolvent_mem hγ x
  have hmono : 0 ≤ ⟪p - x₀, γ⁻¹ • d - u₀⟫_ℝ := hA.isSetMonotone hp_mem hu₀
  have hinner : 0 ≤ ⟪a - d, d - b⟫_ℝ := by
    have hmul := mul_nonneg hγ.le hmono
    have had : a - d = p - x₀ := by dsimp only [a, d]; abel
    have hdb : d - b = γ • (γ⁻¹ • d - u₀) := by
      dsimp only [b]
      rw [smul_sub, smul_inv_smul₀ hγ.ne']
    rw [had, hdb, real_inner_smul_right]
    exact hmul
  have hsq : ‖(2 : ℝ) • d - (a + b)‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    have hid1 : (2 : ℝ) • d - (a + b) = (d - a) + (d - b) := by
      rw [two_smul]
      abel
    have hid2 : a - b = (d - b) - (d - a) := by abel
    have hneg : ⟪d - a, d - b⟫_ℝ = -⟪a - d, d - b⟫_ℝ := by
      rw [← neg_sub a d, inner_neg_left]
    rw [hid1, hid2, norm_add_sq_real (d - a) (d - b), norm_sub_sq_real (d - b) (d - a)]
    linarith [real_inner_comm (d - b) (d - a), hneg, hinner]
  have hcenter : ‖(2 : ℝ) • d - (a + b)‖ ≤ ‖a - b‖ :=
    le_of_sq_le_sq hsq (norm_nonneg _)
  have h2d : 2 * ‖d‖ ≤ ‖a - b‖ + ‖a + b‖ := by
    calc 2 * ‖d‖
        = ‖(2 : ℝ) • d‖ := by rw [norm_smul, Real.norm_ofNat]
      _ = ‖((2 : ℝ) • d - (a + b)) + (a + b)‖ := by rw [sub_add_cancel]
      _ ≤ ‖(2 : ℝ) • d - (a + b)‖ + ‖a + b‖ := norm_add_le _ _
      _ ≤ ‖a - b‖ + ‖a + b‖ := add_le_add hcenter le_rfl
  have hnorm_b : ‖b‖ = γ * ‖u₀‖ := by
    dsimp only [b]
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
  have hab1 : ‖a - b‖ ≤ ‖a‖ + γ * ‖u₀‖ := (norm_sub_le a b).trans_eq (by rw [hnorm_b])
  have hab2 : ‖a + b‖ ≤ ‖a‖ + γ * ‖u₀‖ := (norm_add_le a b).trans_eq (by rw [hnorm_b])
  linarith

/-- Explicit Lipschitz constant on bounded sets `S ⊆ H × ℝ` with step sizes bounded below by
`γ_low > 0` and above by `γ_high`, anchored at `(x₀, u₀) ∈ graph A`. -/
theorem IsMaximalMonotone.lipschitzOnWith_resolvent_prod_of_mem_graph {A : H → Set H}
    (hA : IsMaximalMonotone A) {x₀ u₀ : H} (hu₀ : u₀ ∈ A x₀) {S : Set (H × ℝ)}
    {R γ_low γ_high : ℝ} (hγ_low : 0 < γ_low)
    (hS : ∀ p ∈ S, ‖p.1‖ ≤ R ∧ γ_low ≤ p.2 ∧ p.2 ≤ γ_high) :
    LipschitzOnWith (Real.toNNReal (1 + (R + ‖x₀‖ + γ_high * ‖u₀‖) / γ_low))
      (fun p : H × ℝ ↦ resolvent A p.2 p.1) S := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  obtain ⟨hp1, hp2_lo, hp2_hi⟩ := hS p hp
  obtain ⟨_, hq2_lo, _⟩ := hS q hq
  have hp2_pos : 0 < p.2 := hγ_low.trans_le hp2_lo
  have hq2_pos : 0 < q.2 := hγ_low.trans_le hq2_lo
  have hres_bd : ‖p.1 - resolvent A p.2 p.1‖ ≤ R + ‖x₀‖ + γ_high * ‖u₀‖ := by
    have h1 := IsMaximalMonotone.norm_sub_resolvent_le_of_mem_graph hA hu₀ hp2_pos p.1
    have h2 : ‖p.1 - x₀‖ ≤ R + ‖x₀‖ := (norm_sub_le p.1 x₀).trans (add_le_add hp1 le_rfl)
    have h3 : p.2 * ‖u₀‖ ≤ γ_high * ‖u₀‖ := mul_le_mul_of_nonneg_right hp2_hi (norm_nonneg _)
    linarith
  have hM_nn : 0 ≤ R + ‖x₀‖ + γ_high * ‖u₀‖ := (norm_nonneg _).trans hres_bd
  have hC_eq : (Real.toNNReal (1 + (R + ‖x₀‖ + γ_high * ‖u₀‖) / γ_low) : ℝ) =
      1 + (R + ‖x₀‖ + γ_high * ‖u₀‖) / γ_low :=
    Real.coe_toNNReal _ (by positivity)
  have hx_dist : ‖p.1 - q.1‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_left _ _
  have hγ_dist : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have hinv_le : p.2⁻¹ ≤ γ_low⁻¹ := inv_anti₀ hγ_low hp2_lo
  have hdiv_le : |p.2 - q.2| / p.2 ≤ dist p q / γ_low := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hγ_dist hinv_le (inv_nonneg.mpr hp2_pos.le) dist_nonneg
  have hjoint := IsMaximalMonotone.norm_resolvent_sub_resolvent_joint_le hA hp2_pos hq2_pos p.1 q.1
  rw [dist_eq_norm, hC_eq]
  calc ‖resolvent A p.2 p.1 - resolvent A q.2 q.1‖
      ≤ ‖p.1 - q.1‖ + (|p.2 - q.2| / p.2) * ‖p.1 - resolvent A p.2 p.1‖ := hjoint
    _ ≤ dist p q + (dist p q / γ_low) * (R + ‖x₀‖ + γ_high * ‖u₀‖) := by
        gcongr
    _ = (1 + (R + ‖x₀‖ + γ_high * ‖u₀‖) / γ_low) * dist p q := by ring

/-- Joint Lipschitz regularity of `fun p : H × ℝ ↦ resolvent A p.2 p.1` on any subset
`S : Set (H × ℝ)` whose first coordinate is bounded and whose step size lies in `[γ_low, γ_high]`
with `0 < γ_low`. -/
theorem IsMaximalMonotone.lipschitzOn_resolvent_prod_of_bounds {A : H → Set H}
    (hA : IsMaximalMonotone A) {S : Set (H × ℝ)} {R γ_low γ_high : ℝ} (hγ_low : 0 < γ_low)
    (hS : ∀ p ∈ S, ‖p.1‖ ≤ R ∧ γ_low ≤ p.2 ∧ p.2 ≤ γ_high) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun p : H × ℝ ↦ resolvent A p.2 p.1) S := by
  obtain ⟨⟨x₀, u₀⟩, hu₀⟩ := hA.graph_nonempty
  exact ⟨_, IsMaximalMonotone.lipschitzOnWith_resolvent_prod_of_mem_graph hA hu₀ hγ_low hS⟩

/-- Joint Lipschitz regularity of `fun p : H × ℝ ↦ resolvent A p.2 p.1` on any compact subset
`K ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ)`. -/
theorem IsMaximalMonotone.lipschitzOn_resolvent_prod_of_isCompact {A : H → Set H}
    (hA : IsMaximalMonotone A) {K : Set (H × ℝ)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ)) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun p : H × ℝ ↦ resolvent A p.2 p.1) K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, by simp [LipschitzOnWith]⟩
  · have hfst_bd : IsBounded (Prod.fst '' K) := (hK_comp.image continuous_fst).isBounded
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hfst_bd
    have hsnd_comp : IsCompact (Prod.snd '' K) := hK_comp.image continuous_snd
    have hsnd_ne : (Prod.snd '' K).Nonempty := hK_ne.image Prod.snd
    obtain ⟨γ_low, hγ_low_mem, hγ_low_min⟩ :=
      hsnd_comp.exists_isMinOn hsnd_ne continuousOn_id
    obtain ⟨γ_high, _, hγ_high_max⟩ :=
      hsnd_comp.exists_isMaxOn hsnd_ne continuousOn_id
    obtain ⟨p_low, hp_low_mem, hp_low_eq⟩ := hγ_low_mem
    have hγ_low_pos : 0 < γ_low := by
      have hp_sub := hK_sub hp_low_mem
      rw [Set.mem_prod, Set.mem_Ioi] at hp_sub
      exact hp_low_eq ▸ hp_sub.2
    refine IsMaximalMonotone.lipschitzOn_resolvent_prod_of_bounds hA
      (R := R) (γ_high := γ_high) hγ_low_pos fun p hp ↦ ?_
    exact ⟨hR p.1 ⟨p, hp, rfl⟩, hγ_low_min ⟨p, hp, rfl⟩, hγ_high_max ⟨p, hp, rfl⟩⟩

/-- Joint continuity of `(x, γ) ↦ resolvent A γ x` on `Set.univ ×ˢ Set.Ioi (0 : ℝ)` for any
maximally monotone operator `A` on a real Hilbert space. -/
theorem IsMaximalMonotone.continuousOn_resolvent_prod {A : H → Set H} (hA : IsMaximalMonotone A) :
    ContinuousOn (fun p : H × ℝ ↦ resolvent A p.2 p.1) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  intro p₀ hp₀
  rw [Set.mem_prod, Set.mem_Ioi] at hp₀
  let S : Set (H × ℝ) := Metric.closedBall p₀.1 1 ×ˢ Set.Icc (p₀.2 / 2) (p₀.2 + 1)
  have hγ_low : 0 < p₀.2 / 2 := half_pos hp₀.2
  have hS_bd : ∀ p ∈ S, ‖p.1‖ ≤ 1 + ‖p₀.1‖ ∧ p₀.2 / 2 ≤ p.2 ∧ p.2 ≤ p₀.2 + 1 := by
    rintro p ⟨hp1, hp2⟩
    refine ⟨?_, hp2.1, hp2.2⟩
    calc ‖p.1‖ = ‖(p.1 - p₀.1) + p₀.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖p.1 - p₀.1‖ + ‖p₀.1‖ := norm_add_le _ _
      _ ≤ 1 + ‖p₀.1‖ :=
          add_le_add (by simpa [Metric.mem_closedBall, dist_eq_norm] using hp1) le_rfl
  obtain ⟨C, hC⟩ := IsMaximalMonotone.lipschitzOn_resolvent_prod_of_bounds hA hγ_low hS_bd
  have hS_nhds : S ∈ 𝓝 p₀ :=
    prod_mem_nhds (Metric.closedBall_mem_nhds p₀.1 zero_lt_one)
      (Icc_mem_nhds (half_lt_self hp₀.2) (lt_add_one p₀.2))
  exact (hC.continuousOn.continuousAt hS_nhds).continuousWithinAt

/-- Continuity of `resolvent A γ` for fixed `γ > 0` when `A` is maximally monotone on a real
Hilbert space. -/
theorem IsMaximalMonotone.continuous_resolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) : Continuous (resolvent A γ) :=
  (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.continuous

end HilbertResolventRegularity

/-! ### Positive and Sharpness Witnesses for Resolvent Regularity -/

section ResolventWitnesses

/-- Joint continuity witness on `ofFun id` over `Set.univ ×ˢ Set.Ici (0 : ℝ)`. -/
theorem continuousOn_resolvent_ofFun_id {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ContinuousOn (fun p : H × ℝ ↦ resolvent (ofFun (id : H → H)) p.2 p.1)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  have hcont : ContinuousOn (fun p : H × ℝ ↦ (1 + p.2)⁻¹ • p.1)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
    refine ContinuousOn.smul ?_ continuous_fst.continuousOn
    refine ContinuousOn.inv₀ (continuous_const.add continuous_snd).continuousOn fun p hp ↦ ?_
    rw [Set.mem_prod, Set.mem_Ici] at hp
    linarith
  refine hcont.congr fun p hp ↦ ?_
  rw [Set.mem_prod, Set.mem_Ici] at hp
  exact resolvent_ofFun_id (by linarith [hp.2]) p.1

/-- Positive witness on `ofFun id` at `γ = 1`: `resolvent (ofFun id) 1` equals
`fun x ↦ (1 / 2 : ℝ) • x` and is `(1 / 2)`-averaged. -/
theorem isAveraged_resolvent_ofFun_id_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsAveraged (1 / 2 : ℝ) (resolvent (ofFun (id : H → H)) 1) := by
  have heq : resolvent (ofFun (id : H → H)) 1 = fun x : H ↦ (1 / 2 : ℝ) • x := by
    funext x
    rw [resolvent_ofFun_id (by norm_num) x]
    norm_num
  rw [heq]
  exact isFirmlyNonexpansive_iff_isAveraged_one_half.mp isFirmlyNonexpansive_half_smul_id

/-- Nontrivial positive witness on `ofFun id`: on any nontrivial real inner product space,
`ofFun id` is maximally monotone, its resolvent is jointly continuous on `Set.univ ×ˢ Set.Ici 0`
and satisfies `resolvent (ofFun id) 0 v = v`, and `resolvent (ofFun id) 1` is `(1 / 2)`-averaged
while distinct from `0` and `id`. -/
theorem exists_nontrivial_isAveraged_resolvent_ofFun_id (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ A : H → Set H, IsMaximalMonotone A ∧
      ContinuousOn (fun p : H × ℝ ↦ resolvent A p.2 p.1) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
      (∀ x : H, resolvent A 0 x = x) ∧
      IsAveraged (1 / 2 : ℝ) (resolvent A 1) ∧ resolvent A 1 ≠ 0 ∧ resolvent A 1 ≠ id := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨ofFun (id : H → H), isMaximalMonotone_ofFun_id, continuousOn_resolvent_ofFun_id,
    fun x ↦ ?_, isAveraged_resolvent_ofFun_id_one, ?_, ?_⟩
  · rw [resolvent_ofFun_id (by norm_num) x]
    norm_num
  · intro h0
    have hv0 : (1 + (1 : ℝ))⁻¹ • v = 0 := by
      rw [← resolvent_ofFun_id (by norm_num) v]
      exact congrFun h0 v
    exact hv ((smul_eq_zero.mp hv0).resolve_left (by norm_num))
  · intro hid
    have hvid : (1 + (1 : ℝ))⁻¹ • v = v := by
      rw [← resolvent_ofFun_id (by norm_num) v]
      exact congrFun hid v
    have hsub : ((1 + (1 : ℝ))⁻¹ - 1) • v = 0 := by
      rw [sub_smul, one_smul, hvid, sub_self]
    exact hv ((smul_eq_zero.mp hsub).resolve_left (by norm_num))

/-- Explicit evaluation of `resolvent (convexNormalCone {v}) γ y` for `γ > 0`: the unique
solution is `v` independently of `y`. -/
theorem resolvent_convexNormalCone_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v y : H) {γ : ℝ} (hγ : 0 < γ) :
    resolvent (VariationalAnalysis.convexNormalCone ({v} : Set H)) γ y = v := by
  have hex : ∃ x : H, ∃ u ∈ VariationalAnalysis.convexNormalCone ({v} : Set H) x,
      x + γ • u = y := by
    refine ⟨v, γ⁻¹ • (y - v), ?_, by rw [smul_inv_smul₀ hγ.ne', add_sub_cancel]⟩
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨Set.mem_singleton v, fun q hq ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hq
    subst hq
    simp
  obtain ⟨u, hu, _⟩ := resolvent_spec_of_exists hex
  rw [VariationalAnalysis.mem_convexNormalCone_iff] at hu
  exact Set.mem_singleton_iff.mp hu.1

/-- For any `v, y : H`, `γ ↦ resolvent (convexNormalCone {v}) γ y` is identically `v` on
`Set.Ioi 0`, hence tends to `v` along `𝓝[>] (0 : ℝ)`. -/
theorem tendsto_resolvent_convexNormalCone_singleton_nhdsWithin_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v y : H) :
    Tendsto (fun γ : ℝ ↦
      resolvent (VariationalAnalysis.convexNormalCone ({v} : Set H)) γ y)
      (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      resolvent (VariationalAnalysis.convexNormalCone ({v} : Set H)) γ y = v :=
    Filter.Eventually.mono self_mem_nhdsWithin fun γ hγ ↦
      resolvent_convexNormalCone_singleton v y hγ
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Universal boundary non-extendability for `convexNormalCone {w}` when `w ≠ v`: the `γ = 0`
resolvent inclusion `v ∈ x + 0 • convexNormalCone {w} x` has no solution,
`γ ↦ resolvent (convexNormalCone {w}) γ v` tends to `w` along `𝓝[>] 0` (hence not to `v`), and
no continuous extension to `Set.univ ×ˢ Set.Ici 0` can equal `v` at `(v, 0)`. -/
theorem resolvent_convexNormalCone_singleton_boundary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {w v : H} (hwv : w ≠ v) :
    (¬ ∃ x : H, ∃ u ∈ VariationalAnalysis.convexNormalCone ({w} : Set H) x,
        x + (0 : ℝ) • u = v) ∧
      Tendsto (fun γ : ℝ ↦
        resolvent (VariationalAnalysis.convexNormalCone ({w} : Set H)) γ v)
        (𝓝[>] (0 : ℝ)) (𝓝 w) ∧
      ¬ Tendsto (fun γ : ℝ ↦
        resolvent (VariationalAnalysis.convexNormalCone ({w} : Set H)) γ v)
        (𝓝[>] (0 : ℝ)) (𝓝 v) ∧
      ∀ F : H × ℝ → H, ContinuousOn F (Set.univ ×ˢ Set.Ici (0 : ℝ)) →
        (∀ p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ),
          F p = resolvent (VariationalAnalysis.convexNormalCone ({w} : Set H)) p.2 p.1) →
        F (v, 0) ≠ v := by
  let A : H → Set H := VariationalAnalysis.convexNormalCone ({w} : Set H)
  have hno_sol : ¬ ∃ x : H, ∃ u ∈ A x, x + (0 : ℝ) • u = v := by
    rintro ⟨x, u, hu, heq⟩
    rw [VariationalAnalysis.mem_convexNormalCone_iff] at hu
    have hxw : x = w := Set.mem_singleton_iff.mp hu.1
    rw [zero_smul, add_zero] at heq
    exact hwv (hxw.symm.trans heq)
  have htend_w : Tendsto (fun γ : ℝ ↦ resolvent A γ v) (𝓝[>] (0 : ℝ)) (𝓝 w) :=
    tendsto_resolvent_convexNormalCone_singleton_nhdsWithin_zero w v
  have hnot_tend_v : ¬ Tendsto (fun γ : ℝ ↦ resolvent A γ v) (𝓝[>] (0 : ℝ)) (𝓝 v) := fun h ↦
    hwv (tendsto_nhds_unique htend_w h)
  have hno_ext : ∀ F : H × ℝ → H, ContinuousOn F (Set.univ ×ˢ Set.Ici (0 : ℝ)) →
      (∀ p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ), F p = resolvent A p.2 p.1) →
      F (v, 0) ≠ v := by
    intro F hF_cont hF_eq hFv
    have hslice : ContinuousWithinAt (fun γ : ℝ ↦ F (v, γ)) (Set.Ici (0 : ℝ)) 0 :=
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun γ hγ ↦ ⟨trivial, hγ⟩) 0 (Set.mem_Ici.mpr le_rfl)
    have hF_tend : Tendsto (fun γ : ℝ ↦ F (v, γ)) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
      have h1 := hslice.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      rwa [hFv] at h1
    have hF_congr : Tendsto (fun γ : ℝ ↦ resolvent A γ v) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
      refine hF_tend.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun γ hγ ↦ ?_)
      exact hF_eq (v, γ) ⟨trivial, hγ⟩
    exact hnot_tend_v hF_congr
  exact ⟨hno_sol, htend_w, hnot_tend_v, hno_ext⟩

/-- Boundary non-extendability witness at `γ = 0` for
`IsMaximalMonotone.continuousOn_resolvent_prod`: on any nontrivial real Hilbert space, for
`A = convexNormalCone {0}` and any `v ≠ 0`, `(x, γ) ↦ resolvent A γ x` is jointly continuous
on `Set.univ ×ˢ Set.Ioi 0`, yet the `γ = 0` resolvent inclusion `v ∈ x + 0 • A x` admits no
solution, `Tendsto (fun γ ↦ resolvent A γ v) (𝓝[>] 0) (𝓝 0)` with `0 ≠ v` (so it does not tend
to `v`), and no continuous extension of `(x, γ) ↦ resolvent A γ x` to `Set.univ ×ˢ Set.Ici 0`
can equal `v` at `(v, 0)`. -/
theorem exists_nontrivial_isMaximalMonotone_not_tendsto_resolvent_id (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ A : H → Set H, IsMaximalMonotone A ∧
      ContinuousOn (fun p : H × ℝ ↦ resolvent A p.2 p.1) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∧
      ∃ v : H, v ≠ 0 ∧
        (¬ ∃ x : H, ∃ u ∈ A x, x + (0 : ℝ) • u = v) ∧
        Tendsto (fun γ : ℝ ↦ resolvent A γ v) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ¬ Tendsto (fun γ : ℝ ↦ resolvent A γ v) (𝓝[>] (0 : ℝ)) (𝓝 v) ∧
        ∀ F : H × ℝ → H, ContinuousOn F (Set.univ ×ˢ Set.Ici (0 : ℝ)) →
          (∀ p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ), F p = resolvent A p.2 p.1) →
          F (v, 0) ≠ v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := VariationalAnalysis.convexNormalCone ({0} : Set H)
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  exact ⟨A, hA, IsMaximalMonotone.continuousOn_resolvent_prod hA, v, hv,
    resolvent_convexNormalCone_singleton_boundary (Ne.symm hv)⟩

end ResolventWitnesses

end PaperLib.MonotoneOperator
