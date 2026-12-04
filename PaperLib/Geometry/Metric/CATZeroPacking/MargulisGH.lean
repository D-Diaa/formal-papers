/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.CATZeroPacking.Entropy
public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import PaperLib.GroupTheory.AsymptoticRigidity.Nilprogression
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Geometry.Metric.GromovHausdorff.Precompactness
import PaperLib.Geometry.Metric.GromovHausdorff.Stability
import PaperLib.GroupTheory.AsymptoticRigidity.MetricMargulis.Theorem
import TauCeti.Topology.EMetricSpace.Ascoli

/-!
# Metric Margulis, Gromov–Hausdorff Stability & Precompactness, and Packing Witnesses

This module completes the packing theory of geodesically complete $\mathrm{CAT}(0)$ spaces under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Cocompactness implies packing**: every proper metric space admitting a cobounded action by
  isometries satisfies `Metric.IsPacked P₀ r₀ X` (`Metric.exists_isPacked_of_cocompact_of_pos`,
  `Metric.exists_isPacked_of_cocompact`).
- **Metric Margulis lemma for packed $\mathrm{CAT}(0)$ spaces**: bridging
  `Metric.IsPacked P₀ r₀ X`, `Metric.HasGeodesicRayExtension X`, and `TauCeti.IsCATZeroSpace X` to
  `Metric.HasBoundedFourOnePacking` on the $(1 / r_0)$-rescaled metric space and invoking
  `Metric.breuillardGreenTaoMetricMargulis` yields universal $\varepsilon_0(P_0, r_0) > 0$ and step
  bound $S_0(P_0) \in \mathbb{N}$ such that all almost stabilizers
  `MulAction.almostStabilizer Γ ε x` ($\varepsilon \le \varepsilon_0$) of any metrically proper
  isometric group action on $X$ are finitely generated and virtually nilpotent
  (`Metric.exists_almostStabilizer_nilpotent_of_isPacked`,
  `Metric.exists_isVirtuallyNilpotent_almostStabilizer_of_isPacked`).
- **Pointed Gromov–Hausdorff stability and precompactness**:
  - Stability of `Metric.HasGeodesicRayExtension` under proper pointed Gromov–Hausdorff limits
    (`GromovHausdorff.TendstoPointedGH.hasGeodesicRayExtension`).
  - Stability of `Metric.IsPacked P₀ r₀` under pointed Gromov–Hausdorff limits into geodesic spaces
    (`GromovHausdorff.TendstoPointedGH.isPacked_of_isGeodesicSpace`,
    `GromovHausdorff.TendstoPointedGH.isPacked`).
  - Gromov precompactness for $(P_0, r_0)$-packed geodesically complete $\mathrm{CAT}(0)$ spaces
    (`GromovHausdorff.exists_subseq_tendstoPointedGH_of_isPacked`).
  - Uniform packing of $D_0$-cocompact proper spaces converging in pointed Gromov–Hausdorff
    topology to a proper limit
    (`GromovHausdorff.exists_uniform_isPacked_of_tendstoPointedGH_cocompact`,
    `GromovHausdorff.eventually_isPacked_of_tendstoPointedGH_cocompact`).
- **Concrete positive and negative witnesses** on $\mathbb{R}$, `EuclideanSpace ℝ (Fin k)`, and
  $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`).

## Main results

- `Metric.exists_isPacked_of_cocompact_of_pos`, `Metric.exists_isPacked_of_cocompact`: every
  proper metric space admitting a cobounded action by self-isometries is $(P_0, r_0)$-packed.
- `Metric.exists_almostStabilizer_nilpotent_of_isPacked`,
  `Metric.exists_isVirtuallyNilpotent_almostStabilizer_of_isPacked`: unconditional (under standard
  Lean axioms) metric Margulis lemma for geodesically complete packed $\mathrm{CAT}(0)$ spaces.
- `GromovHausdorff.TendstoPointedGH.hasGeodesicRayExtension`,
  `GromovHausdorff.TendstoPointedGH.isPacked_of_isGeodesicSpace`,
  `GromovHausdorff.TendstoPointedGH.isPacked`,
  `GromovHausdorff.exists_subseq_tendstoPointedGH_of_isPacked`: pointed Gromov–Hausdorff
  stability of geodesic ray extension and packing, and precompactness of packed $\mathrm{CAT}(0)$
  sequences.
- `GromovHausdorff.eventually_isPacked_of_tendstoPointedGH_cocompact`,
  `GromovHausdorff.exists_uniform_isPacked_of_tendstoPointedGH_cocompact_of_pos`,
  `GromovHausdorff.exists_uniform_isPacked_of_tendstoPointedGH_cocompact`: uniform packing along
  pointed Gromov–Hausdorff convergent cocompact sequences.
- `Metric.isPacked_real`, `Metric.not_isPacked_real_of_lt_three`, `Metric.packingEntropy_real`,
  `Metric.exists_isPacked_euclideanSpace`, `Metric.not_isPacked_lp_two_nat`: sharp packing and
  non-packing witnesses on $\mathbb{R}$, $\mathbb{R}^k$, and $\ell^2(\mathbb{N}, \mathbb{R})$.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften, vol. 319, Springer, 1999, `doi:10.1007/978-3-662-12494-9`.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, 2001, `doi:10.1090/gsm/033`.
- M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Modern Birkhäuser
  Classics, Birkhäuser, 2007, `doi:10.1007/978-0-8176-4583-0`.
- P.-E. Caprace and N. Monod, *Isometry groups of non-positively curved spaces: discrete
  subgroups*, J. Topol. **2** (2009), 701–746, `doi:10.1112/jtopol/jtp027`.
- E. Breuillard, B. Green, and T. Tao, *The structure of approximate groups*, Publ. Math. Inst.
  Hautes Études Sci. **116** (2012), 115–221, `doi:10.1007/s10240-012-0043-9`.
- N. Cavallucci, *Packing condition and applications to CAT(0) spaces*, arXiv preprint
  (`arXiv:2103.00568`, 2021).

## Tags

CAT(0) space, packing condition, metric Margulis lemma, pointed Gromov-Hausdorff convergence,
precompactness
-/

public section

open Filter Set
open scoped ENNReal NNReal Pointwise Topology

namespace Metric

/-! ### Cocompactness Implies Packing -/

section CocompactImpliesPacking

/-- Every proper metric space admitting a cobounded action by self-isometries is $(P_0, r_0)$-packed
at every positive scale $r_0 > 0$. -/
theorem exists_isPacked_of_cocompact_of_pos {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcocomp : ∃ D ≥ 0, ∀ x y : X, ∃ g : X ≃ᵢ X, dist (g x) y ≤ D) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ P₀ : ℝ, IsPacked P₀ r₀ X := by
  classical
  rcases isEmpty_or_nonempty X with _ | hNonempty
  · exact ⟨1, zero_lt_one, hr₀, fun x ↦ (IsEmpty.false x).elim⟩
  · obtain ⟨x₀⟩ := hNonempty
    obtain ⟨D, _, hact⟩ := hcocomp
    have hcomp : IsCompact (closedBall x₀ (D + 3 * r₀)) :=
      isCompact_closedBall x₀ (D + 3 * r₀)
    obtain ⟨t, ht_fin, htcov⟩ :=
      Metric.totallyBounded_iff.mp hcomp.totallyBounded r₀ hr₀
    set F : Finset X := ht_fin.toFinset
    refine ⟨max 1 (F.card : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), hr₀,
      fun x S hSsub hSsep ↦ ?_⟩
    obtain ⟨g, hgx⟩ := hact x x₀
    have himg_cov : ∀ s : S, ∃ z : F, g s.1 ∈ ball z.1 r₀ := fun s ↦ by
      have hgs_mem : g s.1 ∈ closedBall x₀ (D + 3 * r₀) := by
        rw [mem_closedBall]
        have hsx : dist (g s.1) (g x) ≤ 3 * r₀ := by
          rw [g.dist_eq]
          exact mem_closedBall.mp (hSsub s.2)
        linarith [dist_triangle (g s.1) (g x) x₀]
      obtain ⟨z, hzt, hgz⟩ := mem_iUnion₂.mp (htcov hgs_mem)
      exact ⟨⟨z, ht_fin.mem_toFinset.mpr hzt⟩, hgz⟩
    choose φ hφ using himg_cov
    have hinj : Function.Injective φ := fun s₁ s₂ heq ↦ by
      have hz : (φ s₁).1 = (φ s₂).1 := congrArg Subtype.val heq
      by_contra hne
      have hs_ne : s₁.1 ≠ s₂.1 := fun h ↦ hne (Subtype.ext h)
      have hgt : 2 * r₀ < dist (g s₁.1) (g s₂.1) := by
        rw [g.dist_eq]
        exact hSsep s₁.1 s₁.2 s₂.1 s₂.2 hs_ne
      have hd1 : dist (g s₁.1) (φ s₁).1 < r₀ := mem_ball.mp (hφ s₁)
      have hd2 : dist (g s₂.1) (φ s₁).1 < r₀ := hz ▸ mem_ball.mp (hφ s₂)
      linarith [dist_triangle_right (g s₁.1) (g s₂.1) (φ s₁).1]
    have hcard : S.card ≤ F.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective φ hinj
    exact (Nat.cast_le.mpr hcard).trans (le_max_right 1 _)

/-- Every proper metric space admitting a cobounded action by self-isometries satisfies
`Metric.IsPacked P₀ r₀ X` for some $P_0, r_0 > 0$. -/
theorem exists_isPacked_of_cocompact {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcocomp : ∃ D ≥ 0, ∀ x y : X, ∃ g : X ≃ᵢ X, dist (g x) y ≤ D) :
    ∃ P₀ r₀ : ℝ, IsPacked P₀ r₀ X := by
  obtain ⟨P₀, hP₀⟩ := exists_isPacked_of_cocompact_of_pos hcocomp zero_lt_one
  exact ⟨P₀, 1, hP₀⟩

end CocompactImpliesPacking

/-! ### Metric Margulis Lemma for Packed $\mathrm{CAT}(0)$ Spaces -/

section PackedCATZeroMargulis

private structure RescaledSpace (r₀ : ℝ) (X : Type*) where
  ofVal ::
  val : X

@[instance_reducible]
private noncomputable def rescaledMetricSpace {X : Type*} [MetricSpace X] {r₀ : ℝ}
    (hr₀ : 0 < r₀) : MetricSpace (RescaledSpace r₀ X) where
  dist a b := dist a.val b.val / r₀
  dist_self a := by simp
  dist_comm a b := by simp [dist_comm]
  dist_triangle a b c := by
    calc dist a.val c.val / r₀
        ≤ (dist a.val b.val + dist b.val c.val) / r₀ :=
          div_le_div_of_nonneg_right (dist_triangle a.val b.val c.val) hr₀.le
      _ = dist a.val b.val / r₀ + dist b.val c.val / r₀ := add_div _ _ _
  eq_of_dist_eq_zero {a b} h0 := by
    cases a; cases b
    congr 1
    exact dist_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hr₀.ne')

@[instance_reducible]
private def rescaledMulAction (r₀ : ℝ) {Γ X : Type*} [Group Γ] [MulAction Γ X] :
    MulAction Γ (RescaledSpace r₀ X) where
  smul g a := ⟨g • a.val⟩
  one_smul a := by
    cases a with
    | ofVal v =>
      change RescaledSpace.ofVal ((1 : Γ) • v) = RescaledSpace.ofVal v
      rw [one_smul]
  mul_smul g h a := by
    cases a with
    | ofVal v =>
      change RescaledSpace.ofVal ((g * h) • v) = RescaledSpace.ofVal (g • h • v)
      rw [mul_smul]

private lemma rescaledIsIsometricSMul {X : Type*} [MetricSpace X] {r₀ : ℝ} (hr₀ : 0 < r₀)
    {Γ : Type*} [Group Γ] [MulAction Γ X] [IsIsometricSMul Γ X] :
    @IsIsometricSMul Γ (RescaledSpace r₀ X)
      (rescaledMetricSpace hr₀).toPseudoEMetricSpace (rescaledMulAction r₀).toSMul :=
  let _ : MetricSpace (RescaledSpace r₀ X) := rescaledMetricSpace hr₀
  let _ : MulAction Γ (RescaledSpace r₀ X) := rescaledMulAction r₀
  ⟨fun g ↦ Isometry.of_dist_eq fun (a b : RescaledSpace r₀ X) ↦ by
    change dist (g • a.val) (g • b.val) / r₀ = dist a.val b.val / r₀
    rw [dist_smul]⟩

private lemma hasBoundedFourOnePacking_rescaled {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ}
    (hpack : IsPacked P₀ r₀ X) :
    @HasBoundedFourOnePacking (RescaledSpace r₀ X)
      (rescaledMetricSpace hpack.2.1).toPseudoMetricSpace
      ((⌊P₀⌋₊ + 1 : ℕ) ^ 8 : ℝ) := by
  classical
  have hr₀ : 0 < r₀ := hpack.2.1
  let _ : MetricSpace (RescaledSpace r₀ X) := rescaledMetricSpace hr₀
  intro a
  obtain ⟨F, hFcard, hFcov⟩ := hpack.exists_closedBall_cover_packingBound hray a.val (4 * r₀) hr₀
  have hpb_eq : packingBound P₀ r₀ (4 * r₀) r₀ = (⌊P₀⌋₊ + 1) ^ 6 := by
    rw [packingBound_def, mul_div_cancel_right₀ 4 hr₀.ne', div_self hr₀.ne', Real.logb_one]
    norm_num
  have hF_le : F.card ≤ (⌊P₀⌋₊ + 1) ^ 8 :=
    hFcard.trans (hpb_eq ▸ Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num))
  set FY : Finset (RescaledSpace r₀ X) := F.image RescaledSpace.ofVal
  refine ⟨(FY : Set (RescaledSpace r₀ X)), FY.finite_toSet, ?_, fun b hb ↦ ?_⟩
  · rw [Set.ncard_coe_finset]
    exact_mod_cast Finset.card_image_le.trans hF_le
  · have hb_val : b.val ∈ closedBall a.val (4 * r₀) := by
      rw [mem_closedBall]
      have hb' : dist b.val a.val / r₀ ≤ 4 := mem_closedBall.mp hb
      exact (div_le_iff₀ hr₀).mp hb'
    obtain ⟨y, hyF, hby⟩ := mem_iUnion₂.mp (hFcov hb_val)
    refine mem_iUnion₂.mpr ⟨⟨y⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyF), ?_⟩
    rw [mem_closedBall]
    change dist b.val y / r₀ ≤ 1
    exact (div_le_one hr₀).mpr (mem_closedBall.mp hby)

private lemma isMetricallyProperAction_rescaled {X : Type*} [MetricSpace X] {r₀ : ℝ}
    (hr₀ : 0 < r₀) {Γ : Type*} [Group Γ] [MulAction Γ X]
    (hprop : MulAction.IsMetricallyProperAction Γ X) :
    @MulAction.IsMetricallyProperAction Γ (RescaledSpace r₀ X)
      (rescaledMetricSpace hr₀).toPseudoMetricSpace (rescaledMulAction r₀).toSMul := by
  let _ : MetricSpace (RescaledSpace r₀ X) := rescaledMetricSpace hr₀
  let _ : MulAction Γ (RescaledSpace r₀ X) := rescaledMulAction r₀
  intro a R
  refine (hprop a.val (R * r₀)).subset fun g hg ↦ ?_
  rw [MulAction.mem_orbitReturnSet_iff] at hg ⊢
  exact (div_le_iff₀ hr₀).mp hg

private lemma almostStabilizer_rescaled_eq {X : Type*} [MetricSpace X] {r₀ : ℝ}
    (hr₀ : 0 < r₀) {Γ : Type*} [Group Γ] [MulAction Γ X] (ε : ℝ) (x : X) :
    @MulAction.almostStabilizer Γ _ (RescaledSpace r₀ X)
      (rescaledMetricSpace hr₀).toPseudoMetricSpace (rescaledMulAction r₀).toSMul
      (ε / r₀) ⟨x⟩ = MulAction.almostStabilizer Γ ε x := by
  let _ : MetricSpace (RescaledSpace r₀ X) := rescaledMetricSpace hr₀
  let _ : MulAction Γ (RescaledSpace r₀ X) := rescaledMulAction r₀
  have hgen : MulAction.almostStabilizerGenSet Γ (ε / r₀) (⟨x⟩ : RescaledSpace r₀ X) =
      MulAction.almostStabilizerGenSet Γ ε x := by
    ext g
    simp only [MulAction.mem_almostStabilizerGenSet_iff]
    change dist (g • x) x / r₀ < ε / r₀ ↔ dist (g • x) x < ε
    exact div_lt_div_iff_of_pos_right hr₀
  rw [MulAction.almostStabilizer_def, MulAction.almostStabilizer_def, hgen]

private lemma isVirtuallyNilpotent_of_le_finiteIndex_nilpotent {G : Type*} [Group G]
    {H K : Subgroup G} {S₀ : ℕ} (hHK : H ≤ K) {Λ : Subgroup K} (hΛfin : Λ.FiniteIndex)
    (hΛstep : Group.IsNilpotentOfStep Λ S₀) :
    Group.IsVirtuallyNilpotent H := by
  let L : Subgroup K := H.subgroupOf K
  obtain ⟨ΛL, hΛLfin, hΛLstep⟩ :=
    Group.exists_finiteIndex_isNilpotentOfStep_subgroup L hΛfin hΛstep
  let e : L ≃* H := Subgroup.subgroupOfEquivOfLe hHK
  let Λ' : Subgroup H := ΛL.map e.toMonoidHom
  have hΛ'fin : Λ'.FiniteIndex := by
    have : ΛL.FiniteIndex := hΛLfin
    have : Finite (L ⧸ ΛL) := Subgroup.finite_quotient_of_finiteIndex
    let q : L ⧸ ΛL → H ⧸ Λ' :=
      Quotient.lift (fun a ↦ QuotientGroup.mk (e a)) fun a b hab ↦ by
        apply QuotientGroup.eq.mpr
        have hmem : a⁻¹ * b ∈ ΛL := QuotientGroup.leftRel_apply.mp hab
        exact ⟨a⁻¹ * b, hmem, by simp [map_mul, map_inv]⟩
    have hq_surj : Function.Surjective q := fun z ↦ by
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective z
      exact ⟨QuotientGroup.mk (e.symm c), by simp [q]⟩
    have : Finite (H ⧸ Λ') := Finite.of_surjective q hq_surj
    exact Subgroup.finiteIndex_of_finite_quotient
  let eΛ : ΛL ≃* Λ' := ΛL.equivMapOfInjective e.toMonoidHom e.injective
  exact (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep H).mpr
    ⟨Λ', S₀, hΛ'fin, (Group.isNilpotentOfStep_congr eΛ).mp hΛLstep⟩

/-- **Quantitative Metric Margulis Theorem for Packed $\mathrm{CAT}(0)$ Spaces**:
given $P_0 \in \mathbb{R}$ and $r_0 > 0$, there exist a universal threshold $\varepsilon_0 > 0$
(depending only on $(P_0, r_0)$) and a universal nilpotency step bound $S_0 \in \mathbb{N}$
(depending only on $P_0$) such that for every $\mathrm{CAT}(0)$ metric space $X$ with
`Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`, and every group $\Gamma$ acting
metrically properly by isometries on $X$, for every $x \in X$ and $\varepsilon \le \varepsilon_0$:
1. `MulAction.almostStabilizer Γ ε x` is finitely generated and contains a finite-index subgroup
   nilpotent of step at most $S_0$ (hence is virtually nilpotent);
2. the closed-displacement subgroup `Subgroup.closure (MulAction.orbitReturnSet Γ x ε)` is also
   virtually nilpotent (containing a finite-index subgroup nilpotent of step at most $S_0$). -/
theorem exists_almostStabilizer_nilpotent_of_isPacked.{u, v} (P₀ : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ (ε₀ : ℝ) (S₀ : ℕ), 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [MetricSpace X] [TauCeti.IsCATZeroSpace X]
        [MulAction Γ X] [IsIsometricSMul Γ X],
        HasGeodesicRayExtension X → IsPacked P₀ r₀ X →
        MulAction.IsMetricallyProperAction Γ X →
        ∀ (x : X) {ε : ℝ}, ε ≤ ε₀ →
          Group.FG (MulAction.almostStabilizer Γ ε x) ∧
          (∃ Λ : Subgroup (MulAction.almostStabilizer Γ ε x),
            Λ.FiniteIndex ∧ Group.IsNilpotentOfStep Λ S₀) ∧
          Group.IsVirtuallyNilpotent (MulAction.almostStabilizer Γ ε x) ∧
          Group.IsVirtuallyNilpotent (Subgroup.closure (MulAction.orbitReturnSet Γ x ε)) := by
  -- Step 1: Fix the rescaled (4, 1)-packing constant and extract the unit-scale Margulis constants.
  set K : ℝ := ((⌊P₀⌋₊ + 1 : ℕ) ^ 8 : ℝ)
  have hK : 1 ≤ K := one_le_pow₀ (by exact_mod_cast Nat.succ_pos ⌊P₀⌋₊)
  obtain ⟨ε_unit, S₀, hε_unit, _, hBGT⟩ :=
    Metric.breuillardGreenTaoMetricMargulis_iff.mp Metric.breuillardGreenTaoMetricMargulis.{u, v} hK
  refine ⟨(ε_unit / 2) * r₀, S₀, by positivity,
    fun Γ _ X _ _ _ _ hray hpack hprop x {ε} hε ↦ ?_⟩
  -- Step 2: Rescale the metric on X by 1 / r₀ and verify bounded (4, 1)-packing & properness.
  let _ : MetricSpace (RescaledSpace r₀ X) := rescaledMetricSpace hr₀
  let _ : MulAction Γ (RescaledSpace r₀ X) := rescaledMulAction r₀
  have _ : IsIsometricSMul Γ (RescaledSpace r₀ X) := rescaledIsIsometricSMul hr₀
  have hpack41 : HasBoundedFourOnePacking (RescaledSpace r₀ X) K :=
    hasBoundedFourOnePacking_rescaled hray hpack
  have hpropY : MulAction.IsMetricallyProperAction Γ (RescaledSpace r₀ X) :=
    isMetricallyProperAction_rescaled hr₀ hprop
  have hδ_le : ε / r₀ ≤ ε_unit :=
    (div_le_iff₀ hr₀).mpr (hε.trans (by linarith [mul_pos hε_unit hr₀]))
  have hres := hBGT Γ (RescaledSpace r₀ X) hpack41 hpropY ⟨x⟩ hδ_le
  rw [almostStabilizer_rescaled_eq hr₀ ε x] at hres
  obtain ⟨hfg, Λ, hΛfin, hΛstep⟩ := hres
  have hvn : Group.IsVirtuallyNilpotent (MulAction.almostStabilizer Γ ε x) :=
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep _).mpr ⟨Λ, S₀, hΛfin, hΛstep⟩
  -- Step 3: Deduce virtual nilpotency of the closed-displacement subgroup in Γ_{ε_unit · r₀}(x).
  have hvn_closed :
      Group.IsVirtuallyNilpotent (Subgroup.closure (MulAction.orbitReturnSet Γ x ε)) := by
    have hres₃ := hBGT Γ (RescaledSpace r₀ X) hpack41 hpropY ⟨x⟩ (le_refl ε_unit)
    have heq₃ : (ε_unit * r₀) / r₀ = ε_unit := mul_div_cancel_right₀ ε_unit hr₀.ne'
    rw [← heq₃, almostStabilizer_rescaled_eq hr₀ (ε_unit * r₀) x] at hres₃
    obtain ⟨_, _, hΛ₃fin, hΛ₃step⟩ := hres₃
    have hsub_cl : Subgroup.closure (MulAction.orbitReturnSet Γ x ε) ≤
        MulAction.almostStabilizer Γ (ε_unit * r₀) x :=
      (Subgroup.closure_le _).mpr fun g hg ↦ by
        rw [SetLike.mem_coe]
        refine MulAction.mem_almostStabilizer_of_dist_lt ?_
        have hg' : dist (g • x) x ≤ ε := MulAction.mem_orbitReturnSet_iff.mp hg
        have hlt : (ε_unit / 2) * r₀ < ε_unit * r₀ :=
          mul_lt_mul_of_pos_right (half_lt_self hε_unit) hr₀
        exact (hg'.trans hε).trans_lt hlt
    exact isVirtuallyNilpotent_of_le_finiteIndex_nilpotent hsub_cl hΛ₃fin hΛ₃step
  exact ⟨hfg, ⟨Λ, hΛfin, hΛstep⟩, hvn, hvn_closed⟩

/-- **Metric Margulis Lemma for Packed $\mathrm{CAT}(0)$ Spaces**: given
$P_0 \in \mathbb{R}$ and $r_0 > 0$, there exists $\varepsilon_0 > 0$ such that for every
$\mathrm{CAT}(0)$ metric space $X$ satisfying `Metric.HasGeodesicRayExtension` and
`Metric.IsPacked P₀ r₀ X`, every group $\Gamma$ acting metrically properly by isometries on $X$,
every $x \in X$, and all $\varepsilon \le \varepsilon_0$,
`Group.IsVirtuallyNilpotent (MulAction.almostStabilizer Γ ε x)`. -/
theorem exists_isVirtuallyNilpotent_almostStabilizer_of_isPacked.{u, v} (P₀ : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [MetricSpace X] [TauCeti.IsCATZeroSpace X]
        [MulAction Γ X] [IsIsometricSMul Γ X],
        HasGeodesicRayExtension X → IsPacked P₀ r₀ X →
        MulAction.IsMetricallyProperAction Γ X →
        ∀ (x : X) {ε : ℝ}, ε ≤ ε₀ →
          Group.IsVirtuallyNilpotent (MulAction.almostStabilizer Γ ε x) := by
  obtain ⟨ε₀, _, hε₀, H⟩ := exists_almostStabilizer_nilpotent_of_isPacked.{u, v} P₀ hr₀
  exact ⟨ε₀, hε₀, fun Γ _ X _ _ _ _ hray hpack hprop x {ε} hε ↦
    (H Γ X hray hpack hprop x hε).2.2.1⟩

end PackedCATZeroMargulis

end Metric

/-! ### Pointed Gromov–Hausdorff Stability & Precompactness of Packed $\mathrm{CAT}(0)$ Spaces -/

namespace GromovHausdorff

open Metric

section GHStabilityAndPrecompactness

private lemma edist_nhds_liminf_le' {Z : Type*} [PseudoEMetricSpace Z]
    ⦃v w : ℕ → Z⦄ ⦃y z : Z⦄ (hv : Tendsto v atTop (𝓝 y)) (hw : Tendsto w atTop (𝓝 z)) :
    edist y z ≤ liminf (fun n ↦ edist (v n) (w n)) atTop := by
  rw [(hv.edist hw).liminf_eq]

/-- **Stability of `Metric.HasGeodesicRayExtension` under proper pointed Gromov–Hausdorff limits**:
if $(X_n, p_n)$ are pointed metric spaces that eventually satisfy `Metric.HasGeodesicRayExtension`
and converge in `GromovHausdorff.TendstoPointedGH` to a proper pointed metric space $(Y, q)$, then
$Y$ satisfies `Metric.HasGeodesicRayExtension`. -/
theorem TendstoPointedGH.hasGeodesicRayExtension.{u}
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {p : ∀ n, X n}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {q : Y}
    (h : TendstoPointedGH X p q)
    (hray : ∀ᶠ n in atTop, Metric.HasGeodesicRayExtension (X n)) :
    Metric.HasGeodesicRayExtension Y := by
  classical
  rw [Metric.hasGeodesicRayExtension_iff]
  intro x w hxw
  -- Step 1: Set approximation radii and tolerances around q, x, w and lift x, w along X_{nk}.
  set L : ℝ := dist x w
  have hL_pos : 0 < L := dist_pos.mpr hxw
  set B : ℝ := max (dist q x) (dist q w)
  let R : ℕ → ℝ := fun k ↦ B + L + (k : ℝ) + 6
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by dsimp only [R]; positivity
  have hRB : ∀ k, B + 1 ≤ R k := fun k ↦ by dsimp only [R]; linarith
  let δ : ℕ → ℝ := fun k ↦ min (L / 4) (1 / ((k : ℝ) + 1))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ lt_min (by positivity) (by positivity)
  have hδ_le_one : ∀ k, δ k ≤ 1 := fun k ↦
    (min_le_right _ _).trans (div_le_one_of_le₀ (by linarith) (by positivity))
  have hδ_lt_L : ∀ k, 3 * δ k < L := fun k ↦ by
    have h1 : δ k ≤ L / 4 := min_le_left _ _
    linarith
  have hδ_zero : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ (hδ_pos k).le) (fun k ↦ min_le_right _ _)
  choose nk hray_nk hfk using fun k ↦
    (hray.and (tendstoPointedGH_iff.mp h (R k) (hR_pos k) (δ k) (hδ_pos k))).exists
  choose fk hfk_spec using hfk
  have hfk_u := fun k ↦ isPointedGHApprox_iff.mp (hfk_spec k)
  choose xk hxk_mem hxk_dist hxk_rad using fun k ↦
    (hfk_spec k).exists_lift_of_dist_le (hδ_le_one k) (le_max_left (dist q x) (dist q w)) (hRB k)
  choose wk hwk_mem hwk_dist _ using fun k ↦
    (hfk_spec k).exists_lift_of_dist_le (hδ_le_one k) (le_max_right (dist q x) (dist q w)) (hRB k)
  have hxk_ne_wk : ∀ k, xk k ≠ wk k := fun k heq ↦ by
    have hfxw : fk k (xk k) = fk k (wk k) := congrArg (fk k) heq
    have htri : dist x w ≤ dist (fk k (xk k)) x + dist (fk k (wk k)) w := by
      rw [dist_comm (fk k (xk k)) x, ← hfxw]
      exact dist_triangle x (fk k (xk k)) w
    linarith [hxk_dist k, hwk_dist k, hδ_lt_L k]
  -- Step 2: Extend xk ↦ wk to isometric rays γk and map truncated rays vk into Y.
  choose γk hγk_iso hγk0 hγkw using fun k ↦
    Metric.hasGeodesicRayExtension_iff.mp (hray_nk k) (hxk_ne_wk k)
  have hd_xw_lim : Tendsto (fun k ↦ dist (xk k) (wk k)) atTop (𝓝 L) :=
    tendsto_dist_of_isPointedGHApprox hfk_spec hδ_zero
      (Eventually.of_forall fun k ↦ ⟨hxk_mem k, hxk_dist k⟩)
      (Eventually.of_forall fun k ↦ ⟨hwk_mem k, hwk_dist k⟩)
  let T := Ici (0 : ℝ)
  have hγk_in_R : ∀ (k : ℕ) (t : T), (t : ℝ) ≤ (k : ℝ) + L →
      γk k t.1 ∈ closedBall (p (nk k)) (R k) := fun k t htk ↦ by
    have hdx : dist (γk k t.1) (xk k) = t.1 := by
      rw [← hγk0 k, hγk_iso k t.1 0 t.2 le_rfl, sub_zero, abs_of_nonneg t.2]
    refine mem_closedBall.mpr ?_
    dsimp only [R]
    linarith [dist_triangle (γk k t.1) (xk k) (p (nk k)), hxk_rad k]
  let vk : ℕ → T → Y := fun k t ↦ if (t : ℝ) ≤ (k : ℝ) + L then fk k (γk k t.1) else q
  have hvk_in : ∀ (k : ℕ) (t : T), vk k t ∈ closedBall q (B + t.1 + 4) := fun k t ↦ by
    dsimp only [vk]
    split_ifs with htk
    · have hd := abs_lt.mp ((hfk_u k).2.1 (γk k t.1) (hγk_in_R k t htk) (p (nk k))
        (mem_closedBall_self (hR_pos k).le))
      rw [(hfk_u k).1] at hd
      have hdx : dist (γk k t.1) (xk k) = t.1 := by
        rw [← hγk0 k, hγk_iso k t.1 0 t.2 le_rfl, sub_zero, abs_of_nonneg t.2]
      refine mem_closedBall.mpr ?_
      linarith [hd.2, dist_triangle (γk k t.1) (xk k) (p (nk k)), hxk_rad k, hδ_le_one k]
    · exact mem_closedBall_self
        (by linarith [t.2, dist_nonneg.trans (le_max_left (dist q x) (dist q w))])
  have hvk_dist_lim : ∀ s t : T,
      Tendsto (fun k ↦ dist (vk k s) (vk k t)) atTop (𝓝 |s.1 - t.1|) := fun s t ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max s.1 t.1)
    filter_upwards [eventually_ge_atTop K₀, hδ_zero.eventually (gt_mem_nhds hε)] with k hk hδk
    have hs_le : s.1 ≤ (k : ℝ) + L := by
      linarith [le_max_left s.1 t.1, (Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
    have ht_le : t.1 ≤ (k : ℝ) + L := by
      linarith [le_max_right s.1 t.1, (Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
    have hvs : vk k s = fk k (γk k s.1) := ite_eq_left hs_le
    have hvt : vk k t = fk k (γk k t.1) := ite_eq_left ht_le
    rw [hvs, hvt, Real.dist_eq, ← hγk_iso k s.1 t.1 s.2 t.2]
    exact ((hfk_u k).2.1 _ (hγk_in_R k s hs_le) _ (hγk_in_R k t ht_le)).trans hδk
  -- Step 3: Extract a pointwise limit ray via metric Arzelà–Ascoli and verify endpoints x, w.
  have hlimsup : ∀ s t : T,
      limsup (fun k ↦ edist (vk k s) (vk k t)) atTop ≤ ENNReal.ofReal |s.1 - t.1| := fun s t ↦ by
    have hedist : Tendsto (fun k ↦ edist (vk k s) (vk k t)) atTop
        (𝓝 (ENNReal.ofReal |s.1 - t.1|)) := by
      simpa only [edist_dist, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hvk_dist_lim s t)
    exact hedist.limsup_eq.le
  obtain ⟨ψ, hψ, u, hu_lim, _⟩ :=
    TauCeti.tendsto_subseq_of_limsup_edist_le (T := T) (X := Y) (l := 𝓝)
      edist_nhds_liminf_le' (K := fun t ↦ closedBall q (B + t.1 + 4)) hvk_in
      (fun t v hv ↦ by
        have hcomp : IsCompact (closedBall q (B + t.1 + 4)) :=
          @ProperSpace.isCompact_closedBall Y _ _ q (B + t.1 + 4)
        obtain ⟨z, -, φ, hφ, hz⟩ := hcomp.tendsto_subseq hv
        exact ⟨z, φ, hφ, hz⟩)
      (ω := fun s t ↦ ENNReal.ofReal |s.1 - t.1|) hlimsup
      (fun t ↦ by
        have hcont : Continuous (fun s : T ↦ ENNReal.ofReal |t.1 - s.1|) :=
          ENNReal.continuous_ofReal.comp ((continuous_const.sub continuous_subtype_val).abs)
        simpa using hcont.tendsto t)
  have hu_iso : ∀ s t : T, dist (u s) (u t) = |s.1 - t.1| := fun s t ↦
    tendsto_nhds_unique ((hu_lim s).dist (hu_lim t))
      ((hvk_dist_lim s t).comp hψ.tendsto_atTop)
  have hu0 : u ⟨0, le_rfl⟩ = x := by
    refine tendsto_nhds_unique (hu_lim ⟨0, le_rfl⟩) ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(hδ_zero.comp hψ.tendsto_atTop).eventually (gt_mem_nhds hε)] with n hn
    have hv0 : vk (ψ n) ⟨0, le_rfl⟩ = fk (ψ n) (xk (ψ n)) := by
      dsimp only [vk]
      rw [ite_eq_left (by positivity : (0 : ℝ) ≤ (ψ n : ℝ) + L), hγk0]
    simpa only [hv0] using (hxk_dist (ψ n)).trans hn
  have huL : u ⟨L, hL_pos.le⟩ = w := by
    refine tendsto_nhds_unique (hu_lim ⟨L, hL_pos.le⟩) ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have herr : Tendsto (fun k ↦ |L - dist (xk k) (wk k)| + 2 * δ k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ |L - dist (xk k) (wk k)|) atTop (𝓝 0) := by
        simpa [sub_self] using ((tendsto_const_nhds (x := L)).sub hd_xw_lim).abs
      simpa using h1.add (hδ_zero.const_mul 2)
    filter_upwards [(herr.comp hψ.tendsto_atTop).eventually (gt_mem_nhds hε)] with n hn
    set k := ψ n
    have hL_le : L ≤ (k : ℝ) + L := le_add_of_nonneg_left (Nat.cast_nonneg k)
    rw [show vk k ⟨L, hL_pos.le⟩ = fk k (γk k L) from ite_eq_left hL_le]
    have hd_γ : dist (γk k L) (wk k) = |L - dist (xk k) (wk k)| := by
      calc dist (γk k L) (wk k)
          = dist (γk k L) (γk k (dist (xk k) (wk k))) :=
            congrArg (dist (γk k L)) (hγkw k).symm
        _ = |L - dist (xk k) (wk k)| :=
            hγk_iso k L (dist (xk k) (wk k)) hL_pos.le dist_nonneg
    have hfw : dist (fk k (γk k L)) (fk k (wk k)) < dist (γk k L) (wk k) + δ k := by
      have hd := abs_lt.mp ((hfk_u k).2.1 (γk k L) (hγk_in_R k ⟨L, hL_pos.le⟩ hL_le)
        (wk k) (hwk_mem k))
      linarith [hd.2]
    change |L - dist (xk k) (wk k)| + 2 * δ k < ε at hn
    linarith [dist_triangle (fk k (γk k L)) (fk k (wk k)) w, hwk_dist k]
  refine ⟨fun t ↦ u ⟨max t 0, le_max_right t 0⟩, fun s t hs ht ↦ ?_, ?_, ?_⟩
  · simpa only [max_eq_left hs, max_eq_left ht] using hu_iso ⟨s, hs⟩ ⟨t, ht⟩
  · simpa using hu0
  · simpa [max_eq_left hL_pos.le] using huL

/-- **Stability of `Metric.IsPacked P₀ r₀` under pointed Gromov–Hausdorff limits into geodesic
spaces**: if $(X_n, p_n)$ are pointed pseudometric spaces that eventually satisfy
`Metric.IsPacked P₀ r₀ (X n)` and converge in `GromovHausdorff.TendstoPointedGH` to $(Y, q)$ where
$Y$ is a geodesic metric space, then `Metric.IsPacked P₀ r₀ Y`. -/
theorem TendstoPointedGH.isPacked_of_isGeodesicSpace.{u}
    {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)] {p : ∀ n, X n}
    {Y : Type*} [MetricSpace Y] [TauCeti.IsGeodesicSpace Y] {q : Y}
    {P₀ r₀ : ℝ} (h : TendstoPointedGH X p q)
    (hpack : ∀ᶠ n in atTop, Metric.IsPacked P₀ r₀ (X n)) :
    Metric.IsPacked P₀ r₀ Y := by
  classical
  obtain ⟨n₀, hn₀⟩ := hpack.exists
  have hP₀ : 0 < P₀ := hn₀.1
  have hr₀ : 0 < r₀ := hn₀.2.1
  have h1P₀ : 1 ≤ P₀ := by
    have : Nonempty (X n₀) := ⟨p n₀⟩
    exact hn₀.one_le
  refine ⟨hP₀, hr₀, fun y S hSsub hSsep ↦ ?_⟩
  rcases le_or_gt S.card 1 with hle1 | hgt1
  · exact (Nat.cast_le.mpr hle1).trans (by norm_num; exact h1P₀)
  · obtain ⟨a₀, ha₀, b₀, hb₀, hab₀_ne⟩ := Finset.one_lt_card.mp hgt1
    -- Step 1: Compute the positive separation margin 2 * η > 0 over all distinct pairs in S.
    have hoff_ne : S.offDiag.Nonempty := ⟨(a₀, b₀), Finset.mem_offDiag.mpr ⟨ha₀, hb₀, hab₀_ne⟩⟩
    let gap : Y × Y → ℝ := fun ab ↦ dist ab.1 ab.2 - 2 * r₀
    obtain ⟨ab₀, hab₀, hmin_gap⟩ := S.offDiag.exists_min_image gap hoff_ne
    have hab₀_mem := Finset.mem_offDiag.mp hab₀
    have hgap_pos : 0 < gap ab₀ :=
      sub_pos.mpr (hSsep ab₀.1 hab₀_mem.1 ab₀.2 hab₀_mem.2.1 hab₀_mem.2.2)
    set η : ℝ := gap ab₀ / 2
    have hpair_gap : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * r₀ + 2 * η ≤ dist a b := fun a ha b hb hab ↦ by
      have hle := hmin_gap (a, b) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)
      dsimp only [gap, η] at hle ⊢
      linarith
    -- Step 2: Radially contract S toward y along minimizing geodesics by factor 1 - θ.
    set θ : ℝ := min (1 / 2) (η / (6 * r₀))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hθ_6r : 6 * θ * r₀ ≤ η := by
      have hle : θ ≤ η / (6 * r₀) := min_le_right _ _
      calc 6 * θ * r₀ = θ * (6 * r₀) := by ring
        _ ≤ (η / (6 * r₀)) * (6 * r₀) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = η := div_mul_cancel₀ η (by positivity)
    choose γ_y hγ_y using fun a : Y ↦ TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y a
    let shrink : Y → Y := fun a ↦ γ_y a (1 - θ)
    have h1θ_mem : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hshrink_rad : ∀ a ∈ S, dist y (shrink a) ≤ 3 * r₀ - 3 * θ * r₀ := fun a ha ↦ by
      rw [(hγ_y a).dist_source_apply h1θ_mem]
      have hda : dist y a ≤ 3 * r₀ := by
        rw [dist_comm]
        exact mem_closedBall.mp (hSsub ha)
      nlinarith
    have hshrink_move : ∀ a ∈ S, dist (shrink a) a ≤ 3 * θ * r₀ := fun a ha ↦ by
      rw [(hγ_y a).dist_apply_target h1θ_mem]
      have hda : dist y a ≤ 3 * r₀ := by
        rw [dist_comm]
        exact mem_closedBall.mp (hSsub ha)
      nlinarith
    have hshrink_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * r₀ + η ≤ dist (shrink a) (shrink b) :=
      fun a ha b hb hab ↦ by
        have htri1 := dist_triangle4 a (shrink a) (shrink b) b
        rw [dist_comm a (shrink a)] at htri1
        linarith [hpair_gap a ha b hb hab, hshrink_move a ha, hshrink_move b hb]
    -- Step 3: Lift y and shrink(S) through a pointed GH approximation into a packed X n.
    set δ : ℝ := min 1 (min (θ * r₀ / 2) (η / 6))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_rad : δ ≤ θ * r₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_η : δ ≤ η / 6 := (min_le_right _ _).trans (min_le_right _ _)
    set B : ℝ := dist q y + 3 * r₀
    set R : ℝ := B + 2
    have hR_pos : 0 < R := by dsimp only [R, B]; positivity
    have hRB : B + 1 ≤ R := by dsimp only [R]; linarith
    obtain ⟨n, hpack_n, f, hf⟩ := (hpack.and (tendstoPointedGH_iff.mp h R hR_pos δ hδ_pos)).exists
    have hf_u := isPointedGHApprox_iff.mp hf
    obtain ⟨yn, hyn_mem, hyn_dist, _⟩ :=
      hf.exists_lift_of_dist_le hδ_le1 (by dsimp only [B]; linarith) hRB
    have hlift_S : ∀ s : S, ∃ xn ∈ closedBall (p n) R, dist (f xn) (shrink s.1) < δ := fun s ↦ by
      have hds : dist q (shrink s.1) ≤ B := by
        dsimp only [B]
        linarith [dist_triangle q y (shrink s.1), hshrink_rad s.1 s.2]
      obtain ⟨xn, hxn_mem, hxn_dist, _⟩ := hf.exists_lift_of_dist_le hδ_le1 hds hRB
      exact ⟨xn, hxn_mem, hxn_dist⟩
    choose lift hlift_mem hlift_dist using hlift_S
    have hlift_in_3r₀ : ∀ s : S, lift s ∈ closedBall yn (3 * r₀) := fun s ↦ by
      have hd := abs_lt.mp (hf_u.2.1 (lift s) (hlift_mem s) yn hyn_mem)
      have htri := dist_triangle4 (f (lift s)) (shrink s.1) y (f yn)
      rw [dist_comm y (f yn), dist_comm (shrink s.1) y] at htri
      refine mem_closedBall.mpr ?_
      linarith [hd.1, hlift_dist s, hyn_dist, hshrink_rad s.1 s.2, hδ_rad]
    have hlift_sep : ∀ s₁ s₂ : S, s₁ ≠ s₂ → 2 * r₀ < dist (lift s₁) (lift s₂) :=
      fun s₁ s₂ hne ↦ by
        have hs_ne : s₁.1 ≠ s₂.1 := fun heq ↦ hne (Subtype.ext heq)
        have hd := abs_lt.mp (hf_u.2.1 (lift s₁) (hlift_mem s₁) (lift s₂) (hlift_mem s₂))
        have htri := dist_triangle4 (shrink s₁.1) (f (lift s₁)) (f (lift s₂)) (shrink s₂.1)
        rw [dist_comm (shrink s₁.1) (f (lift s₁))] at htri
        linarith [hd.2, hlift_dist s₁, hlift_dist s₂, hshrink_sep s₁.1 s₁.2 s₂.1 s₂.2 hs_ne, hδ_η]
    have hlift_inj : Function.Injective lift := fun s₁ s₂ heq ↦ by
      by_contra hne
      have hgt := hlift_sep s₁ s₂ hne
      rw [heq, dist_self] at hgt
      linarith
    set Sn : Finset (X n) := Finset.univ.image lift
    have hSn_card : Sn.card = S.card := by
      rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_coe]
    have hSn_sub : (Sn : Set (X n)) ⊆ closedBall yn (3 * r₀) := by
      rw [Finset.coe_image]
      rintro _ ⟨s, -, rfl⟩
      exact hlift_in_3r₀ s
    have hSn_sep : Metric.IsDistSeparated (2 * r₀) (Sn : Set (X n)) := by
      rw [Finset.coe_image]
      rintro _ ⟨s₁, -, rfl⟩ _ ⟨s₂, -, rfl⟩ hne
      exact hlift_sep s₁ s₂ (fun h ↦ hne (congrArg lift h))
    have hbound := hpack_n.2.2 yn Sn hSn_sub hSn_sep
    rwa [hSn_card] at hbound

/-- **Stability of `Metric.IsPacked P₀ r₀` under proper pointed Gromov–Hausdorff limits of length
(in particular $\mathrm{CAT}(0)$) spaces**: if $(X_n, p_n)$ are length spaces eventually satisfying
`Metric.IsPacked P₀ r₀ (X n)` and converging in `GromovHausdorff.TendstoPointedGH` to a proper
pointed metric space $(Y, q)$, then `Metric.IsPacked P₀ r₀ Y`. -/
theorem TendstoPointedGH.isPacked.{u}
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, TauCeti.IsLengthSpace (X n)]
    {p : ∀ n, X n} {Y : Type*} [MetricSpace Y] [ProperSpace Y] {q : Y}
    {P₀ r₀ : ℝ} (h : TendstoPointedGH X p q)
    (hpack : ∀ᶠ n in atTop, Metric.IsPacked P₀ r₀ (X n)) :
    Metric.IsPacked P₀ r₀ Y :=
  let _ : TauCeti.IsGeodesicSpace Y := h.isGeodesicSpace_of_isLengthSpace
  h.isPacked_of_isGeodesicSpace hpack

/-- **Gromov Precompactness & Stability for Packed $\mathrm{CAT}(0)$ Spaces**: every
sequence $(X_j, x_j)_{j \in \mathbb{N}}$ of pointed $\mathrm{CAT}(0)$ metric spaces satisfying
`Metric.HasGeodesicRayExtension (X j)` and `Metric.IsPacked P₀ r₀ (X j)` admits a strictly
increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ converging in
`GromovHausdorff.TendstoPointedGH` to a proper, geodesically complete
(`Metric.HasGeodesicRayExtension`), $(P_0, r_0)$-packed $\mathrm{CAT}(0)$ metric space
$(X_\infty, x_\infty)$. -/
theorem exists_subseq_tendstoPointedGH_of_isPacked.{u}
    (X : ℕ → Type u) [∀ j, MetricSpace (X j)] [∀ j, TauCeti.IsCATZeroSpace (X j)]
    (x : ∀ j, X j) {P₀ r₀ : ℝ}
    (hray : ∀ j, Metric.HasGeodesicRayExtension (X j))
    (hpack : ∀ j, Metric.IsPacked P₀ r₀ (X j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (X_inf : Type) (instM : MetricSpace X_inf),
        @ProperSpace X_inf instM.toPseudoMetricSpace ∧
        @TauCeti.IsCATZeroSpace X_inf instM.toPseudoMetricSpace ∧
        @Metric.HasGeodesicRayExtension X_inf instM.toPseudoMetricSpace ∧
        @Metric.IsPacked P₀ r₀ X_inf instM.toPseudoMetricSpace ∧
        ∃ x_inf : X_inf,
          @TendstoPointedGH _ inferInstance (fun k ↦ x (φ k)) X_inf
            instM.toPseudoMetricSpace x_inf := by
  have hcov : ∀ R > 0, ∀ ε > 0, ∃ N : ℕ, ∀ j : ℕ,
      ∃ S : Finset (X j), S.card ≤ N ∧ closedBall (x j) R ⊆ ⋃ y ∈ S, ball y ε := by
    intro R _ ε hε
    refine ⟨Metric.packingBound P₀ r₀ R (ε / 2), fun j ↦ ?_⟩
    obtain ⟨F, hFcard, hFcov⟩ :=
      (hpack j).exists_closedBall_cover_packingBound (hray j) (x j) R (half_pos hε)
    exact ⟨F, hFcard,
      hFcov.trans (iUnion₂_mono fun y _ ↦ closedBall_subset_ball (half_lt_self hε))⟩
  obtain ⟨φ, hφ, X_inf, instM, hproper, x_inf, hconv⟩ :=
    exists_subseq_tendstoPointedGH_of_cover X x hcov
  let _ : MetricSpace X_inf := instM
  have _ : ProperSpace X_inf := hproper
  have hcat_inf : TauCeti.IsCATZeroSpace X_inf := hconv.isCATZeroSpace
  have hray_inf : Metric.HasGeodesicRayExtension X_inf :=
    hconv.hasGeodesicRayExtension (Eventually.of_forall fun k ↦ hray (φ k))
  have hpack_inf : Metric.IsPacked P₀ r₀ X_inf :=
    hconv.isPacked (Eventually.of_forall fun k ↦ hpack (φ k))
  exact ⟨φ, hφ, X_inf, instM, hproper, hcat_inf, hray_inf, hpack_inf, x_inf, hconv⟩

/-- **Eventual uniform packing from pointed Gromov–Hausdorff convergence + $D_0$-cocompactness**:
if $(X_j, x_j)_{j \in \mathbb{N}}$ are $D_0$-cocompact pseudometric spaces converging in
`GromovHausdorff.TendstoPointedGH` to a proper pointed metric space $(X_\infty, x_\infty)$, then
for every $r_0 > 0$ there exists $P_0 > 0$ such that `Metric.IsPacked P₀ r₀ (X j)` holds for all
sufficiently large $j$ (without requiring any a priori properness of the individual $X_j$). -/
theorem eventually_isPacked_of_tendstoPointedGH_cocompact.{u}
    {X : ℕ → Type u} [∀ j, PseudoMetricSpace (X j)] {x : ∀ j, X j}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {q : Y}
    (h : TendstoPointedGH X x q) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hcocomp : ∀ j : ℕ, ∀ a b : X j, ∃ g : X j ≃ᵢ X j, dist (g a) b ≤ D₀)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ᶠ j in atTop, Metric.IsPacked P₀ r₀ (X j) := by
  classical
  set δ : ℝ := min 1 (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hr₀)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_half : δ ≤ r₀ / 2 := min_le_right _ _
  set R : ℝ := D₀ + 3 * r₀ + 2
  have hR_pos : 0 < R := by positivity
  have hcomp : IsCompact (closedBall q (D₀ + 3 * r₀ + 1)) :=
    @ProperSpace.isCompact_closedBall Y _ _ q (D₀ + 3 * r₀ + 1)
  obtain ⟨t, ht_fin, htcov⟩ :=
    Metric.totallyBounded_iff.mp hcomp.totallyBounded (r₀ / 2) (half_pos hr₀)
  set F : Finset Y := ht_fin.toFinset
  refine ⟨max 1 (F.card : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [tendstoPointedGH_iff.mp h R hR_pos δ hδ_pos] with j ⟨f, hf⟩
  have hf_u := isPointedGHApprox_iff.mp hf
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), hr₀, fun y S hSsub hSsep ↦ ?_⟩
  obtain ⟨g, hgy⟩ := hcocomp j y (x j)
  have himg_in_R : ∀ s : S, g s.1 ∈ closedBall (x j) R := fun s ↦ by
    rw [mem_closedBall]
    have hsy : dist (g s.1) (g y) ≤ 3 * r₀ := by
      rw [g.dist_eq]
      exact mem_closedBall.mp (hSsub s.2)
    dsimp only [R]
    linarith [dist_triangle (g s.1) (g y) (x j)]
  have hmap_F : ∀ s : S, ∃ z : F, f (g s.1) ∈ ball z.1 (r₀ / 2) := fun s ↦ by
    have hd := abs_lt.mp (hf_u.2.1 (g s.1) (himg_in_R s) (x j) (mem_closedBall_self hR_pos.le))
    rw [hf_u.1] at hd
    have hsy : dist (g s.1) (g y) ≤ 3 * r₀ := by
      rw [g.dist_eq]
      exact mem_closedBall.mp (hSsub s.2)
    have hfq : f (g s.1) ∈ closedBall q (D₀ + 3 * r₀ + 1) :=
      mem_closedBall.mpr (by linarith [hd.2, dist_triangle (g s.1) (g y) (x j)])
    obtain ⟨z, hzt, hfz⟩ := mem_iUnion₂.mp (htcov hfq)
    exact ⟨⟨z, ht_fin.mem_toFinset.mpr hzt⟩, hfz⟩
  choose φ hφ using hmap_F
  have hinj : Function.Injective φ := fun s₁ s₂ heq ↦ by
    have hz : (φ s₁).1 = (φ s₂).1 := congrArg Subtype.val heq
    by_contra hne
    have hs_ne : s₁.1 ≠ s₂.1 := fun h ↦ hne (Subtype.ext h)
    have hgt : 2 * r₀ < dist (g s₁.1) (g s₂.1) := by
      rw [g.dist_eq]
      exact hSsep s₁.1 s₁.2 s₂.1 s₂.2 hs_ne
    have hdf := abs_lt.mp (hf_u.2.1 (g s₁.1) (himg_in_R s₁) (g s₂.1) (himg_in_R s₂))
    have hd1 : dist (f (g s₁.1)) (φ s₁).1 < r₀ / 2 := mem_ball.mp (hφ s₁)
    have hd2 : dist (f (g s₂.1)) (φ s₁).1 < r₀ / 2 := hz ▸ mem_ball.mp (hφ s₂)
    linarith [hdf.1, dist_triangle_right (f (g s₁.1)) (f (g s₂.1)) (φ s₁).1]
  have hcard : S.card ≤ F.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective φ hinj
  exact (Nat.cast_le.mpr hcard).trans (le_max_right 1 _)

/-- **Uniform packing for all $j \in \mathbb{N}$ from pointed Gromov–Hausdorff convergence +
$D_0$-cocompactness** (Cavallucci 2021): if $(X_j, x_j)_{j \in \mathbb{N}}$ are proper
$D_0$-cocompact metric spaces converging in `GromovHausdorff.TendstoPointedGH` to a proper
pointed metric space $(X_\infty, x_\infty)$, then for every $r_0 > 0$ there exists a uniform
$P_0 > 0$ such that `Metric.IsPacked P₀ r₀ (X j)` holds for **all** $j \in \mathbb{N}$. -/
theorem exists_uniform_isPacked_of_tendstoPointedGH_cocompact_of_pos.{u}
    {X : ℕ → Type u} [∀ j, MetricSpace (X j)] [∀ j, ProperSpace (X j)] {x : ∀ j, X j}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {q : Y}
    (h : TendstoPointedGH X x q) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hcocomp : ∀ j : ℕ, ∀ a b : X j, ∃ g : X j ≃ᵢ X j, dist (g a) b ≤ D₀)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ j : ℕ, Metric.IsPacked P₀ r₀ (X j) := by
  obtain ⟨P_tail, hP_tail_pos, hev⟩ :=
    eventually_isPacked_of_tendstoPointedGH_cocompact h hD₀ hcocomp hr₀
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hev
  choose P_init hP_init using fun j : ℕ ↦
    Metric.exists_isPacked_of_cocompact_of_pos ⟨D₀, hD₀, hcocomp j⟩ hr₀
  set P₀ : ℝ := P_tail + ∑ i ∈ Finset.range J₀, P_init i
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range J₀, P_init i :=
    Finset.sum_nonneg fun i _ ↦ (hP_init i).1.le
  refine ⟨P₀, by linarith, fun j ↦ ?_⟩
  rcases le_or_gt J₀ j with hj | hj
  · exact (hJ₀ j hj).mono (by dsimp only [P₀]; linarith)
  · have hj_mem : j ∈ Finset.range J₀ := Finset.mem_range.mpr hj
    have hle_sum : P_init j ≤ ∑ i ∈ Finset.range J₀, P_init i :=
      Finset.single_le_sum (fun i _ ↦ (hP_init i).1.le) hj_mem
    exact (hP_init j).mono (by dsimp only [P₀]; linarith)

/-- **Uniform $(P_0, r_0)$-packing from pointed Gromov–Hausdorff convergence +
$D_0$-cocompactness**: if $(X_j, x_j)_{j \in \mathbb{N}}$ are proper $D_0$-cocompact
metric spaces converging in `GromovHausdorff.TendstoPointedGH` to a proper $(X_\infty, x_\infty)$,
then there exist uniform $P_0 > 0$ and $r_0 > 0$ such that `Metric.IsPacked P₀ r₀ (X j)` for all
$j \in \mathbb{N}$. -/
theorem exists_uniform_isPacked_of_tendstoPointedGH_cocompact.{u}
    {X : ℕ → Type u} [∀ j, MetricSpace (X j)] [∀ j, ProperSpace (X j)] {x : ∀ j, X j}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {q : Y}
    (h : TendstoPointedGH X x q) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hcocomp : ∀ j : ℕ, ∀ a b : X j, ∃ g : X j ≃ᵢ X j, dist (g a) b ≤ D₀) :
    ∃ P₀ r₀ : ℝ, 0 < P₀ ∧ 0 < r₀ ∧ ∀ j : ℕ, Metric.IsPacked P₀ r₀ (X j) := by
  obtain ⟨P₀, hP₀, hall⟩ :=
    exists_uniform_isPacked_of_tendstoPointedGH_cocompact_of_pos h hD₀ hcocomp zero_lt_one
  exact ⟨P₀, 1, hP₀, zero_lt_one, hall⟩

end GHStabilityAndPrecompactness

end GromovHausdorff

/-! ### Concrete Positive and Negative Packing Witnesses -/

namespace Metric

section PackingWitnesses

/-- **Sharp $(3, r_0)$-packing of the real line $\mathbb{R}$**: for every $r_0 > 0$, $\mathbb{R}$
satisfies `Metric.IsPacked 3 r₀ ℝ`, while `¬ Metric.IsPacked P₀ r₀ ℝ` for every $P_0 < 3$ (witnessed
by $\{-3 r_0, 0, 3 r_0\} \subseteq \overline{B}(0, 3 r_0)$). -/
theorem isPacked_real {r₀ : ℝ} (hr₀ : 0 < r₀) : IsPacked 3 r₀ ℝ := by
  classical
  refine ⟨by norm_num, hr₀, fun x S hSsub hSsep ↦ ?_⟩
  let center : Fin 3 → ℝ
    | ⟨0, _⟩ => x - 2 * r₀
    | ⟨1, _⟩ => x
    | ⟨2, _⟩ => x + 2 * r₀
  have hcov : ∀ s : S, ∃ i : Fin 3, |s.1 - center i| ≤ r₀ := fun s ↦ by
    have hs : |s.1 - x| ≤ 3 * r₀ := by
      simpa only [mem_closedBall, Real.dist_eq] using hSsub s.2
    rcases le_or_gt (s.1 - x) (-r₀) with h1 | h1
    · refine ⟨⟨0, by decide⟩, abs_le.mpr ⟨by dsimp [center]; linarith [(abs_le.mp hs).1],
        by dsimp [center]; linarith⟩⟩
    · rcases le_or_gt (s.1 - x) r₀ with h2 | h2
      · refine ⟨⟨1, by decide⟩, abs_le.mpr ⟨by dsimp [center]; linarith,
          by dsimp [center]; linarith⟩⟩
      · refine ⟨⟨2, by decide⟩, abs_le.mpr ⟨by dsimp [center]; linarith,
          by dsimp [center]; linarith [(abs_le.mp hs).2]⟩⟩
  choose φ hφ using hcov
  have hinj : Function.Injective φ := fun s₁ s₂ heq ↦ by
    by_contra hne
    have hs_ne : s₁.1 ≠ s₂.1 := fun h ↦ hne (Subtype.ext h)
    have hgt : 2 * r₀ < |s₁.1 - s₂.1| := by
      simpa only [Real.dist_eq] using hSsep s₁.1 s₁.2 s₂.1 s₂.2 hs_ne
    have hd1 := hφ s₁
    have hd2 : |s₂.1 - center (φ s₁)| ≤ r₀ := heq ▸ hφ s₂
    have htri : |s₁.1 - s₂.1| ≤ |s₁.1 - center (φ s₁)| + |s₂.1 - center (φ s₁)| := by
      simpa only [Real.dist_eq] using dist_triangle_right s₁.1 s₂.1 (center (φ s₁))
    linarith
  have hle : S.card ≤ 3 := by
    simpa using Fintype.card_le_of_injective φ hinj
  exact_mod_cast hle

/-- Sharpness of $P_0 = 3$ on $\mathbb{R}$: for every $r_0 > 0$ and $P_0 < 3$,
`¬ Metric.IsPacked P₀ r₀ ℝ` (the points $\{-3 r_0, 0, 3 r_0\} \subseteq \overline{B}(0, 3 r_0)$
have pairwise distances $\ge 3 r_0 > 2 r_0$). -/
theorem not_isPacked_real_of_lt_three {P₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hP₀ : P₀ < 3) :
    ¬ IsPacked P₀ r₀ ℝ := fun hpack ↦ by
  classical
  let S : Finset ℝ := {-3 * r₀, 0, 3 * r₀}
  have hcard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hr₀.ne']
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by linarith, by linarith⟩
  have hsub : (S : Set ℝ) ⊆ closedBall 0 (3 * r₀) := by
    intro y hy
    simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hy
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    rcases hy with rfl | rfl | rfl
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_zero]; positivity
    · rw [abs_of_pos (by positivity)]
  have hsep : IsDistSeparated (2 * r₀) (S : Set ℝ) := by
    intro a ha b hb hab
    simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at ha hb
    rw [Real.dist_eq]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals try exact (hab rfl).elim
    · rw [sub_zero, abs_of_neg (by linarith)]; linarith
    · rw [show -3 * r₀ - 3 * r₀ = -(6 * r₀) by ring, abs_neg, abs_of_pos (by positivity)]; linarith
    · rw [zero_sub, neg_mul, neg_neg, abs_of_pos (by positivity)]; linarith
    · rw [zero_sub, abs_neg, abs_of_pos (by positivity)]; linarith
    · rw [show 3 * r₀ - -3 * r₀ = 6 * r₀ by ring, abs_of_pos (by positivity)]; linarith
    · rw [sub_zero, abs_of_pos (by positivity)]; linarith
  have hle := hpack.2.2 0 S hsub hsep
  rw [hcard] at hle
  norm_num at hle
  linarith

/-- Sublinear ball growth on $\mathbb{R}$ implies `Metric.packingEntropy ℝ r = 0` for all
$r > 0$. -/
theorem packingEntropy_real {r : ℝ} (hr : 0 < r) : packingEntropy ℝ r = 0 := by
  have hray : HasGeodesicRayExtension ℝ := hasGeodesicRayExtension_normedSpace ℝ
  have hnonneg : 0 ≤ packingEntropy ℝ r := (isPacked_real zero_lt_one).packingEntropy_nonneg hray hr
  have hle : ∀ R₀ : ℝ, 0 < R₀ → packingEntropy ℝ r ≤ Real.log 4 / R₀ := fun R₀ hR₀ ↦ by
    simpa [show (1 : ℝ) + 3 = 4 by norm_num] using (isPacked_real hR₀).packingEntropy_le hray hr
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hnonneg
  rw [zero_add]
  set R₀ : ℝ := (Real.log 4 + 1) / ε
  have hR₀_pos : 0 < R₀ := by positivity
  calc packingEntropy ℝ r
      ≤ Real.log 4 / R₀ := hle R₀ hR₀_pos
    _ = ε * (Real.log 4 / (Real.log 4 + 1)) := by
        dsimp only [R₀]
        field_simp [hε.ne', (by positivity : (0 : ℝ) < Real.log 4 + 1).ne']
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).mpr (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]))
        hε.le
    _ = ε := mul_one ε

/-- Positive witness on `EuclideanSpace ℝ (Fin k)`: for every $k \in \mathbb{N}$ and every
$r_0 > 0$, `EuclideanSpace ℝ (Fin k)` admits $P_0 \ge \max(1, 2k)$ satisfying
`Metric.IsPacked P₀ r₀ (EuclideanSpace ℝ (Fin k))`. -/
theorem exists_isPacked_euclideanSpace (k : ℕ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ P₀ : ℝ, max 1 (2 * (k : ℝ)) ≤ P₀ ∧ IsPacked P₀ r₀ (EuclideanSpace ℝ (Fin k)) := by
  have hcocomp : ∃ D ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin k),
      ∃ g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k), dist (g x) y ≤ D :=
    ⟨0, le_rfl, fun x y ↦ ⟨IsometryEquiv.vaddConst (y - x), by simp⟩⟩
  obtain ⟨P₀, hpack⟩ := exists_isPacked_of_cocompact_of_pos hcocomp hr₀
  refine ⟨P₀, max_le hpack.one_le ?_, hpack⟩
  exact two_mul_le_of_isometry_euclideanSpace_of_isPacked isometry_id hpack

/-- **Negative witness on $\ell^2(\mathbb{N}, \mathbb{R})$**: the Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2` is a complete $\mathrm{CAT}(0)$ metric space with
`Metric.HasGeodesicRayExtension`, yet fails `Metric.IsPacked P₀ r₀` for **every**
$P_0, r_0 \in \mathbb{R}$ (since $\{2 r_0 e_i\}_{i \in \mathbb{N}} \subseteq \overline{B}(0, 3 r_0)$
has pairwise distance $2 \sqrt{2} r_0 > 2 r_0$). -/
theorem not_isPacked_lp_two_nat (P₀ r₀ : ℝ) : ¬ IsPacked P₀ r₀ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  classical
  intro hpack
  have hr₀ : 0 < r₀ := hpack.2.1
  set N : ℕ := ⌊P₀⌋₊ + 1
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 i (2 * r₀)
  have he_norm : ∀ i : ℕ, ‖e i‖ = 2 * r₀ := fun i ↦ by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have he_dist_sq : ∀ {i j : ℕ}, i ≠ j → dist (e i) (e j) ^ 2 = 8 * r₀ ^ 2 := fun {i j} hij ↦ by
    have h1 : ite (i = i) (2 * r₀) (-(2 * r₀)) = 2 * r₀ := ite_eq_left rfl
    have h2 : ite (j = i) (2 * r₀) (-(2 * r₀)) = -(2 * r₀) :=
      ite_eq_right fun h ↦ hij h.symm
    have hsum : e i - e j = ∑ k ∈ ({i, j} : Finset ℕ),
        lp.single 2 k (if k = i then (2 * r₀) else -(2 * r₀)) := by
      rw [Finset.sum_pair hij, h1, h2, lp.single_neg, sub_eq_add_neg]
    have hnorm_p := lp.norm_sum_single (p := 2) (E := fun _ : ℕ ↦ ℝ)
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (fun k ↦ if k = i then (2 * r₀) else -(2 * r₀)) ({i, j} : Finset ℕ)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_p
    rw [dist_eq_norm, hsum, hnorm_p, Finset.sum_pair hij, h1, h2,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    ring
  have hinj : Function.Injective e := fun i j heq ↦ by
    by_contra hij
    have h0 := he_dist_sq hij
    rw [heq, dist_self] at h0
    nlinarith
  let S : Finset (lp (fun _ : ℕ ↦ ℝ) 2) := (Finset.range N).image e
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hSsub : (S : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ⊆ closedBall 0 (3 * r₀) := by
    rw [Finset.coe_image]
    rintro _ ⟨i, -, rfl⟩
    rw [mem_closedBall, dist_zero_right, he_norm]
    linarith
  have hSsep : IsDistSeparated (2 * r₀) (S : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rw [Finset.coe_image]
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (congrArg e h)
    have hsq := he_dist_sq hij
    nlinarith [dist_nonneg (x := e i) (y := e j)]
  have hle := hpack.2.2 0 S hSsub hSsep
  rw [hScard] at hle
  have hgt : P₀ < (N : ℝ) := by
    dsimp only [N]
    push_cast
    exact Nat.lt_floor_add_one P₀
  linarith

end PackingWitnesses

end Metric
