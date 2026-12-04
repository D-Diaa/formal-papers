module

public import PaperLib.AlgebraicTopology.LocalCoefficient.CoveringBridge.QuotientCovering
public import PaperLib.Geometry.Hyperbolic.ClosedManifold
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.LowDimTopology.Heegaard.FundamentalGroup

import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Homotopy.Contractible

/-!
# Closed Hyperbolic Manifold Quotients, Covering Structure, and Concrete Heegaard Genus

This module develops the topological and manifold quotient theory of closed hyperbolic
$(m + 1)$-manifolds `TauCeti.ClosedHypManifold m` and concrete Heegaard genus on closed hyperbolic
$3$-manifolds (`m = 2`):

1. **Hyperbolic Quotient Covering and Manifold Structure (`ClosedHypManifold.Quotient`)**:
   global homeomorphic chart `hypSpaceHomeomorph : HypVec m ≃ₜ HypSpace m`, contractibility,
   simple connectivity, local path-connectivity, properness, and
   `ChartedSpace (HypVec m) (HypSpace m)`; free properly discontinuous action of `M.subgroup` on
   `HypSpace m`; quotient covering `ClosedHypManifold.isQuotientCoveringMap_quotientMk`,
   compactness, path-connectivity, Hausdorffness, `ChartedSpace (HypVec m) M.Quotient`,
   fundamental-group isomorphism `FundamentalGroup M.Quotient (M.quotientMk x₀) ≃* M.subgroup`,
   isometry-induced quotient homeomorphisms, finite-index subgroup covers
   `ClosedHypManifold.ofFiniteIndexSubgroup`, and strict positivity of `M.injRadius` and
   `M.maxEmbeddedBallRadius` (`0 < M.injRadius ≤ M.maxEmbeddedBallRadius`).
2. **Concrete Heegaard Genus on `ClosedHypManifold 2`**: `finrank_hypVec_two`, unconditional
   fundamental-group rank lower bound `M.rank ≤ s.genus` for every `HeegaardSplitting M.Quotient`,
   `ClosedHypManifold.heegaardGenus` with unconditional bounds `M.rank ≤ M.heegaardGenus ≤ s.genus`,
   isometry invariance, and `IsometryClass.heegaardGenus`.

## Main declarations

* `TauCeti.hypSpaceHomeomorph`, `TauCeti.finrank_hypVec`, `TauCeti.finrank_hypVec_two`
* `TauCeti.ClosedHypManifold.ofFiniteIndexSubgroup`, `TauCeti.ClosedHypManifold.Quotient`,
  `TauCeti.ClosedHypManifold.quotientMk`,
  `TauCeti.ClosedHypManifold.isQuotientCoveringMap_quotientMk`,
  `TauCeti.ClosedHypManifold.fundamentalGroupMulEquiv`,
  `TauCeti.ClosedHypManifold.rank_fundamentalGroup_quotient`,
  `TauCeti.ClosedHypManifold.IsIsometricTo.quotientHomeomorph`
* `TauCeti.ClosedHypManifold.injRadius_pos`,
  `TauCeti.ClosedHypManifold.injRadius_le_maxEmbeddedBallRadius`,
  `TauCeti.ClosedHypManifold.maxEmbeddedBallRadius_pos`
* `TauCeti.ClosedHypManifold.rank_le_heegaardSplitting_genus`,
  `TauCeti.ClosedHypManifold.heegaardGenus`, `TauCeti.ClosedHypManifold.rank_le_heegaardGenus`,
  `TauCeti.ClosedHypManifold.heegaardGenus_le_of_splitting`, `TauCeti.IsometryClass.heegaardGenus`
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContinuousMap InnerProductSpace Pointwise

namespace TauCeti
open PaperLib.Geometry.Hyperbolic

/-! ### 1. Topological and Manifold Structure on `HypSpace m` -/

section HypSpaceTopology

private theorem norm_snd_sub_sq_hyperboloidSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q : HyperboloidSpace E) :
    ‖(p.toHyperboloid : ℝ × E).2 - (q.toHyperboloid : ℝ × E).2‖ ^ 2 =
      ((p.toHyperboloid : ℝ × E).1 - (q.toHyperboloid : ℝ × E).1) ^ 2 +
        2 * (Real.cosh (dist p q) - 1) := by
  let pv : ℝ × E := p.toHyperboloid
  let qv : ℝ × E := q.toHyperboloid
  have hp : pv.1 ^ 2 = 1 + ‖pv.2‖ ^ 2 := p.time_sq
  have hq : qv.1 ^ 2 = 1 + ‖qv.2‖ ^ 2 := q.time_sq
  have hpq : Real.cosh (dist p q) = -(⟪pv.2, qv.2⟫_ℝ - pv.1 * qv.1) := by
    rw [HyperboloidSpace.cosh_dist, lorentzForm_apply]
  linear_combination norm_sub_sq_real pv.2 qv.2 - hp - hq - 2 * hpq

/-- Global graph homeomorphism `E ≃ₜ HyperboloidSpace E` sending `x` to `(√(1 + ‖x‖²), x)`. -/
def HyperboloidSpace.homeomorph (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E ≃ₜ HyperboloidSpace E where
  toFun x := HyperboloidSpace.ofHyperboloid (Hyperboloid.parametrization x)
  invFun p := Hyperboloid.parametrization.symm p.toHyperboloid
  left_inv x := Hyperboloid.parametrization.left_inv x
  right_inv p := HyperboloidSpace.toHyperboloid.injective
    (Hyperboloid.parametrization.apply_symm_apply p.toHyperboloid)
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let g : E → ℝ := fun x ↦
      -lorentzForm (Hyperboloid.parametrization x : ℝ × E) (Hyperboloid.parametrization x₀)
    have hpar : Continuous (fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E)) :=
      continuous_subtype_val.comp Hyperboloid.parametrization.continuous
    have hg_cont : Continuous g := by
      have heq : g = fun x ↦ -((⟪(Hyperboloid.parametrization x : ℝ × E).2,
          (Hyperboloid.parametrization x₀ : ℝ × E).2⟫_ℝ) -
          (Hyperboloid.parametrization x : ℝ × E).1 *
            (Hyperboloid.parametrization x₀ : ℝ × E).1) :=
        funext fun x ↦ congrArg Neg.neg (lorentzForm_apply _ _)
      rw [heq]
      exact (((continuous_snd.comp hpar).inner continuous_const).sub
        ((continuous_fst.comp hpar).mul continuous_const)).neg
    have hg0 : g x₀ = 1 := by
      dsimp only [g]
      rw [Hyperboloid.lorentzForm_self_eq_neg_one (Hyperboloid.parametrization x₀), neg_neg]
    have hg_mem : ∀ x : E, g x ∈ Ici (1 : ℝ) := fun x ↦
      mem_Ici.mpr (Hyperboloid.one_le_neg_lorentzForm
        (Hyperboloid.parametrization x) (Hyperboloid.parametrization x₀))
    have hwithin : Tendsto g (𝓝 x₀) (𝓝[Ici 1] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
        (hg0 ▸ hg_cont.continuousAt.tendsto) (Eventually.of_forall hg_mem)
    have har : Tendsto (fun x : E ↦ Real.arcosh (g x)) (𝓝 x₀) (𝓝 0) := by
      have ht := (Real.continuousOn_arcosh 1 (mem_Ici.mpr le_rfl)).tendsto.comp hwithin
      rwa [Real.arcosh_zero] at ht
    filter_upwards [(Metric.tendsto_nhds.mp har) ε hε] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.arcosh_nonneg (hg_mem x))] at hx
    simpa only [HyperboloidSpace.dist_ofHyperboloid, Hyperboloid.hyperboloidDist_def, g] using hx
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun q ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hfst : Continuous (fun p : HyperboloidSpace E ↦ (p.toHyperboloid : ℝ × E).1) := by
      have heq : (fun p : HyperboloidSpace E ↦ (p.toHyperboloid : ℝ × E).1) =
          fun p ↦ Real.cosh (dist HyperboloidSpace.origin p) :=
        funext fun p ↦ (HyperboloidSpace.cosh_dist_origin_left p).symm
      rw [heq]
      exact Real.continuous_cosh.comp (continuous_const.dist continuous_id)
    let Φ : HyperboloidSpace E → ℝ := fun p ↦
      ((p.toHyperboloid : ℝ × E).1 - (q.toHyperboloid : ℝ × E).1) ^ 2 +
        2 * (Real.cosh (dist p q) - 1)
    have hΦ_cont : Continuous Φ :=
      ((hfst.sub continuous_const).pow 2).add
        (continuous_const.mul
          ((Real.continuous_cosh.comp (continuous_id.dist continuous_const)).sub
            continuous_const))
    have hΦ_q : Φ q = 0 := by
      dsimp only [Φ]; rw [sub_self, dist_self, Real.cosh_zero]; norm_num
    have hsqrt : Tendsto (fun p : HyperboloidSpace E ↦ Real.sqrt (Φ p)) (𝓝 q) (𝓝 0) := by
      have ht := (Real.continuous_sqrt.comp hΦ_cont).continuousAt (x := q).tendsto
      rwa [Function.comp_apply, hΦ_q, Real.sqrt_zero] at ht
    filter_upwards [(Metric.tendsto_nhds.mp hsqrt) ε hε] with p hp
    have hval : Real.sqrt (Φ p) =
        dist (Hyperboloid.parametrization.symm p.toHyperboloid)
          (Hyperboloid.parametrization.symm q.toHyperboloid) := by
      dsimp only [Φ]
      rw [← norm_snd_sub_sq_hyperboloidSpace p q, Real.sqrt_sq (norm_nonneg _),
        Hyperboloid.parametrization_symm_apply, Hyperboloid.parametrization_symm_apply,
        dist_eq_norm]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), hval] at hp
    exact hp

/-- Global graph homeomorphism `HypVec m ≃ₜ HypSpace m` between $\mathbb{R}^{m+1}$ and
$\mathbb{H}^{m+1}$. -/
def hypSpaceHomeomorph (m : ℕ) : HypVec m ≃ₜ HypSpace m :=
  HyperboloidSpace.homeomorph (HypVec m)

theorem hypSpaceHomeomorph_apply (m : ℕ) (x : HypVec m) :
    hypSpaceHomeomorph m x = HyperboloidSpace.ofHyperboloid (Hyperboloid.parametrization x) := rfl

@[simp, grind =]
theorem hypSpaceHomeomorph_symm_apply (m : ℕ) (p : HypSpace m) :
    (hypSpaceHomeomorph m).symm p = (p.toHyperboloid : ℝ × HypVec m).2 := by
  change Hyperboloid.parametrization.symm p.toHyperboloid = (p.toHyperboloid : ℝ × HypVec m).2
  exact Hyperboloid.parametrization_symm_apply p.toHyperboloid

/-- Real dimension of the ambient Euclidean model `HypVec m` is `m + 1`. -/
theorem finrank_hypVec (m : ℕ) : Module.finrank ℝ (HypVec m) = m + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × ℝ)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

/-- Real dimension of `HypVec 2` (the ambient chart space for $\mathbb{H}^3$) is `3`. -/
theorem finrank_hypVec_two : Module.finrank ℝ (HypVec 2) = 3 :=
  finrank_hypVec 2

instance instContractibleSpaceHypSpace (m : ℕ) : ContractibleSpace (HypSpace m) :=
  (hypSpaceHomeomorph m).symm.toHomotopyEquiv.contractibleSpace

instance instSimplyConnectedSpaceHypSpace (m : ℕ) : SimplyConnectedSpace (HypSpace m) :=
  inferInstance

instance instPathConnectedSpaceHypSpace (m : ℕ) : PathConnectedSpace (HypSpace m) :=
  inferInstance

instance instLocallyPathConnectedSpaceHypSpace (m : ℕ) :
    LocallyPathConnectedSpace (HypSpace m) :=
  (hypSpaceHomeomorph m).locallyPathConnectedSpace

/-- `HypSpace m` is a proper metric space: closed metric balls are compact. -/
instance instProperSpaceHypSpace (m : ℕ) : ProperSpace (HypSpace m) :=
  .of_isCompact_closedBall_of_le 0 fun q r hr ↦ by
    let R : ℝ := Real.cosh (dist HyperboloidSpace.origin q + r)
    have hK : IsCompact ((hypSpaceHomeomorph m) '' Metric.closedBall (0 : HypVec m) R) :=
      (isCompact_closedBall (0 : HypVec m) R).image (hypSpaceHomeomorph m).continuous
    refine hK.of_isClosed_subset Metric.isClosed_closedBall fun p hp ↦ ?_
    refine ⟨(hypSpaceHomeomorph m).symm p, ?_, (hypSpaceHomeomorph m).apply_symm_apply p⟩
    rw [Metric.mem_closedBall, dist_zero_right, hypSpaceHomeomorph_symm_apply]
    have hd : dist HyperboloidSpace.origin p ≤ dist HyperboloidSpace.origin q + r :=
      (dist_triangle HyperboloidSpace.origin q p).trans
        (add_le_add_right (mem_closedBall'.mp hp) _)
    have hcosh : (p.toHyperboloid : ℝ × HypVec m).1 ≤ R := by
      rw [← HyperboloidSpace.cosh_dist_origin_left]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (add_nonneg dist_nonneg hr)]; exact hd)
    have hsq := p.time_sq
    have hpos := p.time_pos
    nlinarith [norm_nonneg (p.toHyperboloid : ℝ × HypVec m).2]

instance instLocallyCompactSpaceHypSpace (m : ℕ) : LocallyCompactSpace (HypSpace m) :=
  inferInstance

/-- Global chart structure on `HypSpace m` modeled on `HypVec m` via `(hypSpaceHomeomorph m).symm`.
-/
instance instChartedSpaceHypSpace (m : ℕ) : ChartedSpace (HypVec m) (HypSpace m) :=
  (hypSpaceHomeomorph m).symm.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

end HypSpaceTopology

/-! ### 2. Quotient Manifolds, Finite-Index Covers, and Injectivity Bounds -/

namespace ClosedHypManifold

section QuotientAndCovers

variable {m : ℕ}

private theorem finite_disp_origin_le (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    [DiscreteTopology Γ] (R : ℝ) :
    {γ : Γ | dist (HyperboloidSpace.origin : HypSpace m)
      (γ.1 • (HyperboloidSpace.origin : HypSpace m)) ≤ R}.Finite := by
  let M : ℝ := max R 0
  let Kset : Set (OrthochronousLorentz (HypVec m)) :=
    (lorentzBaseStabilizer (HypVec m) : Set _) *
      (lorentzBoost (E := EuclideanSpace ℝ (Fin m)) '' Icc 0 M) *
      (lorentzBaseStabilizer (HypVec m) : Set _)
  have hK : IsCompact Kset :=
    (isCompact_lorentzBaseStabilizer.mul (isCompact_Icc.image continuous_lorentzBoost)).mul
      isCompact_lorentzBaseStabilizer
  have hsub : Subtype.val '' {γ : Γ | dist (HyperboloidSpace.origin : HypSpace m)
      (γ.1 • (HyperboloidSpace.origin : HypSpace m)) ≤ R} ⊆ Kset ∩ (Γ : Set _) := by
    rintro _ ⟨⟨γ, hγ⟩, hd, rfl⟩
    refine ⟨?_, hγ⟩
    obtain ⟨k₁, k₂, t, ht_nn, ht_eq, hcart⟩ := exists_cartan_decomp γ
    have hbase : cayleyToHyperboloid (upperHalfSpaceBasePoint (E := EuclideanSpace ℝ (Fin m))) =
        (HyperboloidSpace.origin : HypSpace m).toHyperboloid :=
      Subtype.ext (cayleyToHyperboloid_basePoint.trans HyperboloidSpace.val_origin.symm)
    have ht_le : t ≤ M := by
      rw [ht_eq, hbase]
      exact (hd : dist HyperboloidSpace.origin (γ • HyperboloidSpace.origin) ≤ R).trans
        (le_max_left R 0)
    change γ ∈ Kset
    rw [hcart]
    exact Set.mul_mem_mul (Set.mul_mem_mul k₁.2 ⟨t, ⟨ht_nn, ht_le⟩, rfl⟩) k₂.2
  exact Set.Finite.of_finite_image ((finite_inter_of_isCompact_discrete Γ hK).subset hsub)
    Subtype.val_injective.injOn

instance instContinuousConstSMulSubgroup (M : ClosedHypManifold m) :
    ContinuousConstSMul M.subgroup (HypSpace m) where
  continuous_const_smul γ := (isometry_smul (HypSpace m) γ.1).continuous

/-- `M.subgroup` acts properly discontinuously on `HypSpace m`. -/
instance instProperlyDiscontinuousSMul (M : ClosedHypManifold m) :
    ProperlyDiscontinuousSMul M.subgroup (HypSpace m) where
  finite_disjoint_inter_image {K L} hK hL := by
    let o : HypSpace m := HyperboloidSpace.origin
    obtain ⟨R₁, hK_sub⟩ := hK.isBounded.subset_closedBall o
    obtain ⟨R₂, hL_sub⟩ := hL.isBounded.subset_closedBall o
    refine (finite_disp_origin_le M.subgroup (max R₁ 0 + max R₂ 0)).subset ?_
    rintro γ ⟨_, ⟨x, hxK, rfl⟩, hyL⟩
    have hx : dist x o ≤ max R₁ 0 := (mem_closedBall.mp (hK_sub hxK)).trans (le_max_left _ _)
    have hy : dist (γ • x) o ≤ max R₂ 0 :=
      (mem_closedBall.mp (hL_sub hyL)).trans (le_max_left _ _)
    calc dist o (γ.1 • o)
        ≤ dist o (γ.1 • x) + dist (γ.1 • x) (γ.1 • o) := dist_triangle _ _ _
      _ = dist (γ • x) o + dist x o := by rw [dist_comm o, dist_smul]; rfl
      _ ≤ max R₂ 0 + max R₁ 0 := add_le_add hy hx
      _ = max R₁ 0 + max R₂ 0 := add_comm _ _

/-- `M.subgroup` acts freely (`IsCancelSMul`) on `HypSpace m`. -/
instance instIsCancelSMul (M : ClosedHypManifold m) :
    IsCancelSMul M.subgroup (HypSpace m) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ x hγx ↦ by
    by_contra hne
    exact M.torsionFree.smul_hyperboloid_ne γ.2 (Subtype.coe_ne_coe.mpr hne) x.toHyperboloid
      (congrArg HyperboloidSpace.toHyperboloid hγx)

/-- Construct a closed hyperbolic $(m + 1)$-manifold from a finite-index subgroup
`H ≤ M.subgroup`. -/
def ofFiniteIndexSubgroup (M : ClosedHypManifold m)
    (H : Subgroup (OrthochronousLorentz (HypVec m))) (hle : H ≤ M.subgroup)
    (hidx : H.relIndex M.subgroup ≠ 0) : ClosedHypManifold m where
  subgroup := H
  le_special := hle.trans M.le_special
  discrete := discreteTopology_iff_forall_isOpen.mpr fun U ↦ by
    let inc : H → M.subgroup := Subgroup.inclusion hle
    have hpre : inc ⁻¹' (inc '' U) = U :=
      Set.preimage_image_eq U (Subgroup.inclusion_injective hle)
    rw [← hpre]
    exact (isOpen_discrete (inc '' U)).preimage (continuous_inclusion hle)
  torsionFree := fun γ hγ hne k hk ↦ M.torsionFree γ (hle hγ) hne k hk
  noParabolics := fun γ hγ ↦ M.noParabolics γ (hle hγ)
  fg := by
    have _ : Subgroup.FiniteIndex (H.subgroupOf M.subgroup) := ⟨hidx⟩
    have _ : Group.FG M.subgroup := M.fg
    have hfgK : Group.FG (H.subgroupOf M.subgroup) := Subgroup.fg_of_index_ne_zero _
    exact (isMulFG_congr (H.subgroupOfEquivOfLe hle)).mp hfgK
  cocompact := by
    classical
    obtain ⟨R, hR_nn, hcov⟩ := M.cocompact
    let Ksub : Subgroup M.subgroup := H.subgroupOf M.subgroup
    let sR := _root_.QuotientGroup.rightRel Ksub
    have hcard : Nat.card (_root_.Quotient sR) = H.relIndex M.subgroup := by
      simpa [Ksub, Subgroup.relIndex, Subgroup.index] using
        Nat.card_congr (_root_.QuotientGroup.quotientRightRelEquivQuotientLeftRel Ksub)
    have hfin : Finite (_root_.Quotient sR) := Nat.finite_of_card_ne_zero (hcard ▸ hidx)
    cases nonempty_fintype (_root_.Quotient sR)
    let rep : _root_.Quotient sR → M.subgroup := _root_.Quotient.out
    let o : HypSpace m := HyperboloidSpace.origin
    let Cnn : NNReal := Finset.univ.sup fun q : _root_.Quotient sR ↦
      Real.toNNReal (dist o ((rep q).1 • o))
    refine ⟨R + (Cnn : ℝ), add_nonneg hR_nn Cnn.coe_nonneg, fun x ↦ ?_⟩
    obtain ⟨γ, hγ, hd⟩ := hcov x
    let g : M.subgroup := ⟨γ, hγ⟩
    let q : _root_.Quotient sR := _root_.Quotient.mk sR g
    have hrel : sR (rep q) g := _root_.Quotient.exact (_root_.Quotient.out_eq q)
    have hmemK : g * (rep q)⁻¹ ∈ Ksub := _root_.QuotientGroup.rightRel_apply.mp hrel
    let h : OrthochronousLorentz (HypVec m) := (g * (rep q)⁻¹).1
    have hh : h ∈ H := Subgroup.mem_subgroupOf.mp hmemK
    have hC_le : dist o ((rep q).1 • o) ≤ (Cnn : ℝ) := by
      have hsup : Real.toNNReal (dist o ((rep q).1 • o)) ≤ Cnn :=
        Finset.le_sup (f := fun q' : _root_.Quotient sR ↦
          Real.toNNReal (dist o ((rep q').1 • o))) (Finset.mem_univ q)
      exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hsup)
    refine ⟨h, hh, ?_⟩
    have hgh : h * (rep q).1 = γ := by
      change (g * (rep q)⁻¹).1 * (rep q).1 = g.1
      rw [← Subgroup.coe_mul, inv_mul_cancel_right]
    have hsmul : dist (γ • o) (h • o) = dist o ((rep q).1 • o) := by
      rw [← hgh, mul_smul, dist_smul, dist_comm]
    exact (dist_triangle x (γ • o) (h • o)).trans (add_le_add hd (hsmul.le.trans hC_le))

@[simp, grind =]
theorem subgroup_ofFiniteIndexSubgroup (M : ClosedHypManifold m)
    (H : Subgroup (OrthochronousLorentz (HypVec m))) (hle : H ≤ M.subgroup)
    (hidx : H.relIndex M.subgroup ≠ 0) :
    (M.ofFiniteIndexSubgroup H hle hidx).subgroup = H := rfl

/-- `M.ofFiniteIndexSubgroup H hle hidx` is a finite-sheeted cover of `M`. -/
theorem isFiniteSheetedCover_ofFiniteIndexSubgroup (M : ClosedHypManifold m)
    (H : Subgroup (OrthochronousLorentz (HypVec m))) (hle : H ≤ M.subgroup)
    (hidx : H.relIndex M.subgroup ≠ 0) :
    IsFiniteSheetedCover (M.ofFiniteIndexSubgroup H hle hidx) M :=
  ⟨1, by simpa using hle, by simpa using hidx⟩

/-- When `H.relIndex M.subgroup = 2`, `M.ofFiniteIndexSubgroup` is a double cover of `M`. -/
theorem isDoubleCover_ofFiniteIndexSubgroup (M : ClosedHypManifold m)
    (H : Subgroup (OrthochronousLorentz (HypVec m))) (hle : H ≤ M.subgroup)
    (hidx2 : H.relIndex M.subgroup = 2) :
    IsDoubleCover (M.ofFiniteIndexSubgroup H hle (by omega)) M :=
  ⟨1, by simpa using hle, by simpa using hidx2⟩

/-- The topological quotient manifold $\Gamma \backslash \mathbb{H}^{m+1}$ of a closed hyperbolic
$(m + 1)$-manifold `M`. -/
abbrev Quotient (M : ClosedHypManifold m) : Type :=
  MulAction.orbitRel.Quotient M.subgroup (HypSpace m)

/-- The canonical universal covering projection $\mathbb{H}^{m+1} \to \Gamma \backslash
\mathbb{H}^{m+1}$. -/
def quotientMk (M : ClosedHypManifold m) : HypSpace m → M.Quotient :=
  _root_.Quotient.mk''

theorem quotientMk_def (M : ClosedHypManifold m) :
    M.quotientMk = _root_.Quotient.mk (MulAction.orbitRel M.subgroup (HypSpace m)) := rfl

theorem quotientMk_surjective (M : ClosedHypManifold m) : Function.Surjective M.quotientMk :=
  _root_.Quotient.mk''_surjective

@[simp, grind =]
theorem quotientMk_smul (M : ClosedHypManifold m) (γ : M.subgroup) (x : HypSpace m) :
    M.quotientMk (γ • x) = M.quotientMk x :=
  _root_.Quotient.sound ⟨γ, rfl⟩

theorem quotientMk_eq_iff (M : ClosedHypManifold m) {x y : HypSpace m} :
    M.quotientMk x = M.quotientMk y ↔ ∃ γ : M.subgroup, γ • y = x :=
  _root_.Quotient.eq''

/-- `M.quotientMk : HypSpace m → M.Quotient` is a regular quotient covering map with deck group
`M.subgroup`. -/
theorem isQuotientCoveringMap_quotientMk (M : ClosedHypManifold m) :
    IsQuotientCoveringMap M.quotientMk M.subgroup :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem isCoveringMap_quotientMk (M : ClosedHypManifold m) : IsCoveringMap M.quotientMk :=
  M.isQuotientCoveringMap_quotientMk.isCoveringMap

instance instNonemptyQuotient (M : ClosedHypManifold m) : Nonempty M.Quotient :=
  ⟨M.quotientMk HyperboloidSpace.origin⟩

/-- `M.Quotient` is compact because `M.subgroup` acts cocompactly on the proper space
`HypSpace m`. -/
instance instCompactSpaceQuotient (M : ClosedHypManifold m) : CompactSpace M.Quotient := by
  obtain ⟨R, _, hcov⟩ := M.cocompact
  let o : HypSpace m := HyperboloidSpace.origin
  have hK : IsCompact (M.quotientMk '' Metric.closedBall o R) :=
    (isCompact_closedBall o R).image M.isCoveringMap_quotientMk.continuous
  refine ⟨hK.of_isClosed_subset isClosed_univ fun y _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := M.quotientMk_surjective y
  obtain ⟨γ, hγ, hd⟩ := hcov x
  let g : M.subgroup := ⟨γ, hγ⟩
  refine ⟨g⁻¹ • x, ?_, M.quotientMk_smul g⁻¹ x⟩
  rw [Metric.mem_closedBall, show (g⁻¹ • x : HypSpace m) = γ⁻¹ • x from rfl]
  have hd' : dist (γ⁻¹ • x) (γ⁻¹ • (γ • o)) = dist x (γ • o) := dist_smul γ⁻¹ x (γ • o)
  rw [inv_smul_smul] at hd'
  exact hd'.trans_le hd

/-- `M.Quotient` is Hausdorff (`T2Space`) since `M.subgroup` acts properly discontinuously by
isometries on `HypSpace m`. -/
instance instT2SpaceQuotient (M : ClosedHypManifold m) : T2Space M.Quotient := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨x, rfl⟩ := M.quotientMk_surjective a
  obtain ⟨y, rfl⟩ := M.quotientMk_surjective b
  have hnot_orb : ∀ γ : M.subgroup, γ • y ≠ x := fun γ h ↦
    hab ((M.quotientMk_eq_iff).mpr ⟨γ, h⟩)
  let S : Set M.subgroup := {γ : M.subgroup | γ • y ∈ Metric.closedBall x 1}
  have hS_fin : S.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := M.subgroup)
      (isCompact_singleton (x := y)) (isCompact_closedBall x 1)).subset fun γ hγ ↦
      ⟨γ • y, ⟨y, rfl, rfl⟩, hγ⟩
  have hex_pos : ∃ δ : ℝ, 0 < δ ∧ ∀ γ : M.subgroup, δ ≤ dist x (γ • y) := by
    by_cases hSne : S.Nonempty
    · obtain ⟨γ₀, hγ₀_mem, hγ₀_min⟩ :=
        Finset.exists_min_image hS_fin.toFinset (fun γ : M.subgroup ↦ dist x (γ • y))
          (hS_fin.toFinset_nonempty.mpr hSne)
      let δ := min 1 (dist x (γ₀ • y))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (dist_pos.mpr (hnot_orb γ₀).symm)
      refine ⟨δ, hδ_pos, fun γ ↦ ?_⟩
      by_cases hmem : γ ∈ S
      · exact (min_le_right _ _).trans (hγ₀_min γ (hS_fin.mem_toFinset.mpr hmem))
      · have hgt : 1 < dist x (γ • y) := by
          rw [dist_comm]
          exact not_le.mp (show ¬ dist (γ • y) x ≤ 1 from hmem)
        exact (min_le_left _ _).trans hgt.le
    · refine ⟨1, zero_lt_one, fun γ ↦ ?_⟩
      have hnot : γ ∉ S := fun h ↦ hSne ⟨γ, h⟩
      rw [dist_comm]
      exact (not_le.mp (show ¬ dist (γ • y) x ≤ 1 from hnot)).le
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hex_pos
  have hopen : IsOpenMap M.quotientMk :=
    M.isQuotientCoveringMap_quotientMk.isOpenQuotientMap.isOpenMap
  refine ⟨M.quotientMk '' Metric.ball x (δ / 2), M.quotientMk '' Metric.ball y (δ / 2),
    hopen _ Metric.isOpen_ball, hopen _ Metric.isOpen_ball,
    ⟨x, Metric.mem_ball_self (half_pos hδ_pos), rfl⟩,
    ⟨y, Metric.mem_ball_self (half_pos hδ_pos), rfl⟩, disjoint_left.mpr ?_⟩
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
  obtain ⟨γ, hγ⟩ := (M.quotientMk_eq_iff).mp huv.symm
  have htri : dist x (γ • y) < δ := by
    calc dist x (γ • y)
        ≤ dist x u + dist u (γ • y) := dist_triangle _ _ _
      _ = dist u x + dist v y := by
          rw [dist_comm x u, ← hγ, MulAction.subgroup_smul_def, MulAction.subgroup_smul_def,
            dist_smul]
      _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hu) (Metric.mem_ball.mp hv)
      _ = δ := add_halves δ
  linarith [hδ_le γ]

/-- Topological manifold chart structure on `M.Quotient` modeled on `HypVec m`. -/
instance instChartedSpaceQuotient (M : ClosedHypManifold m) :
    ChartedSpace (HypVec m) M.Quotient :=
  inferInstance

/-- Monodromy isomorphism `FundamentalGroup M.Quotient (M.quotientMk x₀) ≃* M.subgroup` induced by
the universal quotient covering `M.quotientMk`. -/
def fundamentalGroupMulEquiv (M : ClosedHypManifold m) (x₀ : HypSpace m) :
    FundamentalGroup M.Quotient (M.quotientMk x₀) ≃* M.subgroup :=
  M.isQuotientCoveringMap_quotientMk.monodromyGroupMulEquiv ⟨x₀, rfl⟩

/-- At every basepoint `y : M.Quotient`, `FundamentalGroup M.Quotient y` is isomorphic to
`M.subgroup`. -/
theorem nonempty_fundamentalGroup_mulEquiv (M : ClosedHypManifold m) (y : M.Quotient) :
    Nonempty (FundamentalGroup M.Quotient y ≃* M.subgroup) := by
  obtain ⟨x₀, rfl⟩ := M.quotientMk_surjective y
  exact ⟨M.fundamentalGroupMulEquiv x₀⟩

/-- `FundamentalGroup M.Quotient y` is finitely generated at every basepoint `y : M.Quotient`. -/
instance instGroupFGFundamentalGroupQuotient (M : ClosedHypManifold m) (y : M.Quotient) :
    Group.FG (FundamentalGroup M.Quotient y) := by
  obtain ⟨e⟩ := M.nonempty_fundamentalGroup_mulEquiv y
  exact (isMulFG_congr e).mpr inferInstance

/-- The generator rank of `FundamentalGroup M.Quotient y` equals `M.rank` at every basepoint
`y : M.Quotient`. -/
theorem rank_fundamentalGroup_quotient (M : ClosedHypManifold m) (y : M.Quotient) :
    Group.rank (FundamentalGroup M.Quotient y) = M.rank := by
  obtain ⟨e⟩ := M.nonempty_fundamentalGroup_mulEquiv y
  exact Group.rank_congr e

/-- Explicit homeomorphism `M.Quotient ≃ₜ N.Quotient` induced by `g ∈ O⁺(m + 1, 1)` conjugating
`M.subgroup` onto `N.subgroup`. -/
def quotientHomeomorphOfConj {M N : ClosedHypManifold m} {g : OrthochronousLorentz (HypVec m)}
    (hg : conjSubgroup g M.subgroup = N.subgroup) : M.Quotient ≃ₜ N.Quotient where
  toFun := _root_.Quotient.map' (fun x : HypSpace m ↦ g • x) fun x y ⟨γ, hγ⟩ ↦
    ⟨⟨g * γ.1 * g⁻¹, hg ▸ mem_conjSubgroup_iff.mpr (by
      rw [show g⁻¹ * (g * γ.1 * g⁻¹) * g = γ.1 by group]; exact γ.2)⟩, by
      have hγ' : γ.1 • y = x := hγ
      change (g * γ.1 * g⁻¹) • (g • y) = g • x
      rw [← hγ', mul_smul, mul_smul, inv_smul_smul]⟩
  invFun := _root_.Quotient.map' (fun x : HypSpace m ↦ g⁻¹ • x) fun x y ⟨γ, hγ⟩ ↦
    ⟨⟨g⁻¹ * γ.1 * g, mem_conjSubgroup_iff.mp (hg.symm ▸ γ.2)⟩, by
      have hγ' : γ.1 • y = x := hγ
      change (g⁻¹ * γ.1 * g) • (g⁻¹ • y) = g⁻¹ • x
      rw [← hγ', mul_smul, mul_smul, smul_inv_smul]⟩
  left_inv q := _root_.Quotient.inductionOn' q fun x ↦
    congrArg M.quotientMk (inv_smul_smul g x)
  right_inv q := _root_.Quotient.inductionOn' q fun x ↦
    congrArg N.quotientMk (smul_inv_smul g x)
  continuous_toFun :=
    Continuous.quotient_map' (isometry_smul (HypSpace m) g).continuous _
  continuous_invFun :=
    Continuous.quotient_map' (isometry_smul (HypSpace m) g⁻¹).continuous _

/-- Isometric closed hyperbolic manifolds have homeomorphic topological quotients. -/
theorem IsIsometricTo.quotientHomeomorph {M N : ClosedHypManifold m} (h : M.IsIsometricTo N) :
    Nonempty (M.Quotient ≃ₜ N.Quotient) :=
  let ⟨_, hg⟩ := h; ⟨quotientHomeomorphOfConj hg⟩

/-- Strict positivity of the injectivity radius `0 < M.injRadius` for every closed hyperbolic
manifold. -/
theorem injRadius_pos (M : ClosedHypManifold m) : 0 < M.injRadius := by
  obtain ⟨D, hD_nn, hcov⟩ := M.cocompact
  obtain ⟨γ₀, hγ₀, hγ₀_ne⟩ := M.exists_ne_one
  let L₀ : ℝ := translationLength γ₀
  have hL₀_pos : 0 < L₀ := (M.isLoxodromic_of_ne_one hγ₀ hγ₀_ne).2
  let o : HypSpace m := HyperboloidSpace.origin
  let Bset : Set M.subgroup :=
    {η : M.subgroup | η ≠ 1 ∧ dist o (η.1 • o) ≤ 2 * D + L₀}
  have hB_fin : Bset.Finite :=
    (finite_disp_origin_le M.subgroup (2 * D + L₀)).subset fun _ hη ↦ hη.2
  have hdisp : ∀ (γ : OrthochronousLorentz (HypVec m)) (x : HypSpace m)
      (g : OrthochronousLorentz (HypVec m)),
      dist x (γ • x) ≤ L₀ → dist x (g • o) ≤ D →
      dist o ((g⁻¹ * γ * g) • o) ≤ 2 * D + L₀ := fun γ x g hγx hgx ↦ by
    have hd1 : dist (g • o) (γ • (g • o)) ≤ 2 * D + L₀ := by
      calc dist (g • o) (γ • (g • o))
          ≤ dist (g • o) x + dist x (γ • x) + dist (γ • x) (γ • (g • o)) :=
            dist_triangle4 _ _ _ _
        _ = 2 * dist x (g • o) + dist x (γ • x) := by
            rw [dist_comm (g • o), dist_smul]; ring
        _ ≤ 2 * D + L₀ := by linarith
    have hd2 : dist o ((g⁻¹ * γ * g) • o) = dist (g • o) (γ • (g • o)) := by
      rw [← dist_smul g⁻¹ (g • o) (γ • (g • o)), inv_smul_smul, mul_smul, mul_smul]
    exact hd2.trans_le hd1
  have hB_ne : Bset.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := nonempty_loxodromicAxis (M.isLoxodromic_of_ne_one hγ₀ hγ₀_ne)
    obtain ⟨g, hg, hgx⟩ := hcov x₀
    let η : M.subgroup := ⟨g⁻¹ * γ₀ * g,
      M.subgroup.mul_mem (M.subgroup.mul_mem (M.subgroup.inv_mem hg) hγ₀) hg⟩
    refine ⟨η, fun h1 ↦ hγ₀_ne ?_, hdisp γ₀ x₀ g hx₀.le hgx⟩
    have hval : g⁻¹ * γ₀ * g = 1 := congrArg Subtype.val h1
    calc γ₀ = g * (g⁻¹ * γ₀ * g) * g⁻¹ := by group
      _ = 1 := by rw [hval]; group
  obtain ⟨η₁, hη₁_mem, hη₁_min⟩ := Finset.exists_min_image hB_fin.toFinset
    (fun η : M.subgroup ↦ translationLength η.1) (hB_fin.toFinset_nonempty.mpr hB_ne)
  have hη₁B : η₁ ∈ Bset := hB_fin.mem_toFinset.mp hη₁_mem
  have hmin_pos : 0 < translationLength η₁.1 :=
    (M.isLoxodromic_of_ne_one η₁.2 (Subtype.coe_ne_coe.mpr hη₁B.1)).2
  have hle_inj : min L₀ (translationLength η₁.1) / 2 ≤ M.injRadius := by
    refine M.le_injRadius_of_forall fun γ hγ hne ↦ ?_
    ring_nf
    by_cases hleL : translationLength γ ≤ L₀
    · obtain ⟨x, hx⟩ := nonempty_loxodromicAxis (M.isLoxodromic_of_ne_one hγ hne)
      obtain ⟨g, hg, hgx⟩ := hcov x
      let η : M.subgroup := ⟨g⁻¹ * γ * g,
        M.subgroup.mul_mem (M.subgroup.mul_mem (M.subgroup.inv_mem hg) hγ) hg⟩
      have hηB : η ∈ Bset := by
        refine ⟨fun h1 ↦ hne ?_, hdisp γ x g (hx.trans_le hleL) hgx⟩
        have hval : g⁻¹ * γ * g = 1 := congrArg Subtype.val h1
        calc γ = g * (g⁻¹ * γ * g) * g⁻¹ := by group
          _ = 1 := by rw [hval]; group
      have htr : translationLength η.1 = translationLength γ := translationLength_conj g⁻¹ γ
      exact (min_le_right _ _).trans (htr ▸ hη₁_min η (hB_fin.mem_toFinset.mpr hηB))
    · exact (min_le_left _ _).trans (not_le.mp hleL).le
  linarith [lt_min hL₀_pos hmin_pos]

/-- Every closed hyperbolic manifold satisfies `M.injRadius ≤ M.maxEmbeddedBallRadius`. -/
theorem injRadius_le_maxEmbeddedBallRadius (M : ClosedHypManifold m) :
    M.injRadius ≤ M.maxEmbeddedBallRadius := by
  refine le_csSup M.bddAbove_embeddedBallRadii ⟨M.injRadius_nonneg, HyperboloidSpace.origin, ?_⟩
  intro γ hγ hne
  have h1 := M.injRadius_le_half_translationLength hγ hne
  have h2 := translationLength_le γ (HyperboloidSpace.origin : HypSpace m).toHyperboloid
  linarith [show dist (HyperboloidSpace.origin : HypSpace m) (γ • HyperboloidSpace.origin) =
    Hyperboloid.hyperboloidDist (HyperboloidSpace.origin : HypSpace m).toHyperboloid
      (γ • (HyperboloidSpace.origin : HypSpace m).toHyperboloid) from rfl]

/-- Strict positivity of `M.maxEmbeddedBallRadius`. -/
theorem maxEmbeddedBallRadius_pos (M : ClosedHypManifold m) : 0 < M.maxEmbeddedBallRadius :=
  M.injRadius_pos.trans_le M.injRadius_le_maxEmbeddedBallRadius

end QuotientAndCovers

/-! ### 3. Concrete Heegaard Genus on `ClosedHypManifold 2` -/

section HeegaardGenus

/-- Under standard Lean axioms, rank lower bound: for any Heegaard splitting `s` of `M.Quotient`
(`M : ClosedHypManifold 2`), `M.rank ≤ s.genus`. -/
theorem rank_le_heegaardSplitting_genus (M : ClosedHypManifold 2)
    (s : HeegaardSplitting M.Quotient) : M.rank ≤ s.genus := by
  let y : M.Quotient := M.quotientMk HyperboloidSpace.origin
  rw [← M.rank_fundamentalGroup_quotient y]
  exact s.rank_fundamentalGroup_le_genus finrank_hypVec_two y

/-- Concrete Heegaard genus of a closed hyperbolic $3$-manifold `M : ClosedHypManifold 2`: the
minimal genus of a `TauCeti.HeegaardSplitting M.Quotient` when one exists, and `M.rank` otherwise.
-/
def heegaardGenus (M : ClosedHypManifold 2) : ℕ := by
  classical
  exact if h : Nonempty (HeegaardSplitting M.Quotient)
    then @TauCeti.heegaardGenus M.Quotient _ h else M.rank

theorem heegaardGenus_def (M : ClosedHypManifold 2) :
    M.heegaardGenus = (by
      classical
      exact if h : Nonempty (HeegaardSplitting M.Quotient)
        then @TauCeti.heegaardGenus M.Quotient _ h else M.rank) := rfl

theorem heegaardGenus_eq_of_nonempty (M : ClosedHypManifold 2)
    [h : Nonempty (HeegaardSplitting M.Quotient)] :
    M.heegaardGenus = TauCeti.heegaardGenus M.Quotient := by
  classical
  simp [heegaardGenus, h]

/-- Unconditional (under standard Lean axioms) lower bound `M.rank ≤ M.heegaardGenus`. -/
theorem rank_le_heegaardGenus (M : ClosedHypManifold 2) : M.rank ≤ M.heegaardGenus := by
  classical
  rw [heegaardGenus]
  split_ifs with h
  · obtain ⟨s, hs⟩ := @TauCeti.exists_genus_eq_heegaardGenus M.Quotient _ h
    exact hs ▸ M.rank_le_heegaardSplitting_genus s
  · exact le_rfl

/-- Every closed hyperbolic $3$-manifold has Heegaard genus at least `2`. -/
theorem two_le_heegaardGenus (M : ClosedHypManifold 2) : 2 ≤ M.heegaardGenus :=
  (M.two_le_rank_of_one_le (by decide)).trans M.rank_le_heegaardGenus

/-- Unconditional (under standard Lean axioms) upper bound `M.heegaardGenus ≤ s.genus` for any
Heegaard splitting `s`
of `M.Quotient`. -/
theorem heegaardGenus_le_of_splitting (M : ClosedHypManifold 2)
    (s : HeegaardSplitting M.Quotient) : M.heegaardGenus ≤ s.genus := by
  have hne : Nonempty (HeegaardSplitting M.Quotient) := ⟨s⟩
  rw [@heegaardGenus_eq_of_nonempty M hne]
  exact @TauCeti.heegaardGenus_le M.Quotient _ hne s

/-- Heegaard genus is invariant under hyperbolic isometry. -/
theorem IsIsometricTo.heegaardGenus_eq {M N : ClosedHypManifold 2} (h : M.IsIsometricTo N) :
    M.heegaardGenus = N.heegaardGenus := by
  classical
  obtain ⟨e⟩ := h.quotientHomeomorph
  by_cases hM : Nonempty (HeegaardSplitting M.Quotient)
  · obtain ⟨s⟩ := hM
    have hM' : Nonempty (HeegaardSplitting M.Quotient) := ⟨s⟩
    have hN : Nonempty (HeegaardSplitting N.Quotient) := ⟨s.transHomeomorph e⟩
    rw [@heegaardGenus_eq_of_nonempty M hM', @heegaardGenus_eq_of_nonempty N hN]
    exact @TauCeti.heegaardGenus_congr M.Quotient _ hM' N.Quotient _ hN e
  · have hN : ¬ Nonempty (HeegaardSplitting N.Quotient) := fun ⟨s⟩ ↦
      hM ⟨s.transHomeomorph e.symm⟩
    simp [heegaardGenus, hM, hN, h.rank_eq]

end HeegaardGenus

end ClosedHypManifold

namespace IsometryClass

/-- Heegaard genus of an isometry class of closed hyperbolic $3$-manifolds. -/
def heegaardGenus : IsometryClass 2 → ℕ :=
  Quotient.lift ClosedHypManifold.heegaardGenus fun _ _ h ↦ h.heegaardGenus_eq

@[simp, grind =]
theorem heegaardGenus_mk (M : ClosedHypManifold 2) :
    heegaardGenus (Quotient.mk (ClosedHypManifold.isometrySetoid 2) M) = M.heegaardGenus := rfl

theorem rank_le_heegaardGenus (q : IsometryClass 2) : q.rank ≤ q.heegaardGenus :=
  Quotient.inductionOn q fun M ↦ M.rank_le_heegaardGenus

theorem two_le_heegaardGenus (q : IsometryClass 2) : 2 ≤ q.heegaardGenus :=
  Quotient.inductionOn q fun M ↦ M.two_le_heegaardGenus

end IsometryClass

end TauCeti

end
