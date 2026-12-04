module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NormalCollar

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Macro Neumann Atlas and Uniform Micro-Grid Partition of Unity

Constructs two-scale geometric partitions of unity on a smooth bounded domain `Ω ⊆ ℝ^N`:

1. **Fixed macro Neumann atlas** (`NeumannAtlas`, `exists_neumannAtlas`): a finite `Ω`-dependent
   covering by interior balls and normal collar charts with smooth cutoffs whose boundary cutoffs
   have vanishing normal derivative along `∂Ω`.
2. **Uniform micro-grid partition of unity** (`gridWeight`, `gridEta`, `gridBox`): a lattice
   partition of unity of arbitrary mesh `δ > 0` with bounded overlap `≤ 2^N` independent of `δ`
   and vanishing `e₀`-derivative along `{y₀ = 0}`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open PaperLib.Analysis.NonlinearParabolicRegularity
  (NormalCollarChart NormalCollarBounds exists_normalCollarChart
   normalCollarChart_normal_eq_of_overlap)
open scoped ContDiff Distributions ENNReal Gradient NNReal InnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 4: Fixed Macro Neumann Atlas -/

section MacroAtlas

/-- A fixed finite smooth atlas and Neumann-compatible partition of unity on `closure Ω`
(independent of any perturbation tolerance `ε`). -/
structure NeumannAtlas {N : ℕ} (hN : 1 ≤ N)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) where
  /-- Number of interior cutoff pieces. -/
  nInt : ℕ
  /-- Number of boundary normal collar charts. -/
  nBdy : ℕ
  /-- Finite family of normal collar charts covering `∂Ω`. -/
  chart : Fin nBdy → NormalCollarChart hN Ω
  /-- Uniform `C^2` derivative and Jacobian bounds for each boundary chart. -/
  chartBounds : ∀ j : Fin nBdy, NormalCollarBounds (chart j) 2
  /-- Prescribed Jacobian lower bound `1 / 2` on each boundary chart. -/
  hchart_cLower : ∀ j : Fin nBdy, (chartBounds j).cLower = 1 / 2
  /-- Smooth interior partition-of-unity weights supported in `Ω`. -/
  χInt : Fin nInt → EuclideanSpace ℝ (Fin N) → ℝ
  /-- Smooth interior cutoffs equal to `1` near `tsupport (χInt i)`. -/
  ηInt : Fin nInt → EuclideanSpace ℝ (Fin N) → ℝ
  /-- Smooth boundary partition-of-unity weights supported in `(chart j).U`. -/
  χBdy : Fin nBdy → EuclideanSpace ℝ (Fin N) → ℝ
  /-- Smooth boundary cutoffs equal to `1` near `tsupport (χBdy j)`. -/
  ηBdy : Fin nBdy → EuclideanSpace ℝ (Fin N) → ℝ
  hχInt_smooth : ∀ i, ContDiff ℝ ∞ (χInt i)
  hηInt_smooth : ∀ i, ContDiff ℝ ∞ (ηInt i)
  hχBdy_smooth : ∀ j, ContDiff ℝ ∞ (χBdy j)
  hηBdy_smooth : ∀ j, ContDiff ℝ ∞ (ηBdy j)
  hχInt_cpt : ∀ i, HasCompactSupport (χInt i)
  hηInt_cpt : ∀ i, HasCompactSupport (ηInt i)
  hχBdy_cpt : ∀ j, HasCompactSupport (χBdy j)
  hηBdy_cpt : ∀ j, HasCompactSupport (ηBdy j)
  hχInt_supp : ∀ i, tsupport (χInt i) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))
  hηInt_supp : ∀ i, tsupport (ηInt i) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))
  hχBdy_supp : ∀ j, tsupport (χBdy j) ⊆ ((chart j).U : Set (EuclideanSpace ℝ (Fin N)))
  hηBdy_supp : ∀ j, tsupport (ηBdy j) ⊆ ((chart j).U : Set (EuclideanSpace ℝ (Fin N)))
  hηInt_one : ∀ i, tsupport (χInt i) ⊆ interior (ηInt i ⁻¹' {1})
  hηBdy_one : ∀ j, tsupport (χBdy j) ⊆ interior (ηBdy j ⁻¹' {1})
  hsum_one : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N))),
    (∑ i : Fin nInt, χInt i x) + (∑ j : Fin nBdy, χBdy j x) = 1
  hχBdy_neumann : ∀ j, ∀ y ∈ ((chart j).W : Set (EuclideanSpace ℝ (Fin N))),
    y ⟨0, hN⟩ = 0 → fderiv ℝ (χBdy j ∘ (chart j).Φ) y (e0Vec N hN) = 0

/-- Every smooth bounded domain `Ω ⊆ ℝ^N` admits a finite `NeumannAtlas`. -/
theorem exists_neumannAtlas {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    Nonempty (NeumannAtlas hN Ω) := by
  let e := eucSplitIso N hN
  -- Step 1: Cover compact `frontier Ω` by finitely many `NormalCollarChart`s.
  have hfr_cpt : IsCompact (frontier (Ω : Set (Euc N))) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose chartOf boundsOf hchartOf using fun x : frontier (Ω : Set (Euc N)) =>
    exists_normalCollarChart hN hΩ x.2 2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by norm_num : (1 : ℝ) < 2)
  let rOf : frontier (Ω : Set (Euc N)) → ℝ := fun x =>
    min (chartOf x).rNormal (chartOf x).rTang
  have hrOf : ∀ x, 0 < rOf x := fun x =>
    lt_min (chartOf x).hrNormal (chartOf x).hrTang
  let openInBdy : frontier (Ω : Set (Euc N)) → Set (Euc N) := fun x =>
    let C := chartOf x
    (C.U : Set (Euc N)) ∩ C.Ψ ⁻¹' (e ⁻¹' normalCylinder (rOf x / 3) (rOf x / 3))
  have hopenInBdy : ∀ x, IsOpen (openInBdy x) := fun x => by
    let C := chartOf x
    exact C.hΨ_smooth.continuousOn.isOpen_inter_preimage C.U.isOpen
      ((isOpen_normalCylinder (rOf x / 3) (rOf x / 3)).preimage e.continuous)
  have hx_mem_bdy : ∀ x : frontier (Ω : Set (Euc N)), (x : Euc N) ∈ openInBdy x := fun x => by
    let C := chartOf x
    have hx0 : (x : Euc N) = C.x0 := (hchartOf x).1.symm
    refine ⟨hx0 ▸ C.x0_mem_U, ?_⟩
    change e (C.Ψ x) ∈ normalCylinder (rOf x / 3) (rOf x / 3)
    rw [hx0, C.psi_x0, map_zero]
    exact zero_mem_normalCylinder (by linarith [hrOf x]) (by linarith [hrOf x])
  obtain ⟨tBdy, htBdy⟩ := hfr_cpt.elim_finite_subcover openInBdy hopenInBdy fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, hx_mem_bdy ⟨x, hx⟩⟩
  let nBdy : ℕ := Fintype.card tBdy
  let eBdy : Fin nBdy ≃ tBdy := (Fintype.equivFin tBdy).symm
  let C : Fin nBdy → NormalCollarChart hN Ω := fun j => chartOf (eBdy j).1
  let B : ∀ j : Fin nBdy, NormalCollarBounds (C j) 2 := fun j => boundsOf (eBdy j).1
  let rC : Fin nBdy → ℝ := fun j => rOf (eBdy j).1
  -- Product bumps `gBdy j` supported in `(C j).U`, equal to `1` on `openInBdy (eBdy j)`.
  let prodBump (j : Fin nBdy) (y : Euc N) : ℝ :=
    radialBump (rC j / 3) (2 * rC j / 3) (y ⟨0, hN⟩) *
      radialBump (rC j / 3) (2 * rC j / 3) (e y).snd
  have hprodBump_sm : ∀ j, ContDiff ℝ ∞ (prodBump j) := fun j =>
    (contDiff_radialBump.comp (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).contDiff).mul
      (contDiff_radialBump.comp (((ContinuousLinearMap.snd ℝ ℝ (Euc (N - 1))).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (N - 1))).toContinuousLinearMap.comp
          e.toContinuousLinearEquiv.toContinuousLinearMap)).contDiff))
  have hprodBump_supp : ∀ j, tsupport (prodBump j) ⊆ ((C j).W : Set (Euc N)) := fun j => by
    have hrj : 0 < rC j := hrOf (eBdy j).1
    have hcl : IsClosed {y : Euc N | |y ⟨0, hN⟩| ≤ 2 * rC j / 3 ∧
        ‖(e y).snd‖ ≤ 2 * rC j / 3} :=
      (isClosed_le (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).continuous.abs
        continuous_const).inter
        (isClosed_le ((WithLp.prod_continuous_ofLp 2 ℝ (Euc (N - 1))).snd.norm.comp e.continuous)
          continuous_const)
    refine (closure_minimal (fun y hy => ?_) hcl).trans fun y hy => ?_
    · by_contra hnot
      have h0 : prodBump j y = 0 := by
        rcases not_and_or.1 hnot with h1 | h2
        · simp only [not_le] at h1
          have h : radialBump (rC j / 3) (2 * rC j / 3) (y ⟨0, hN⟩) = 0 :=
            radialBump_eq_zero_of_norm_ge (E := ℝ)
              (by linarith) (by linarith)
              (by simpa only [Real.norm_eq_abs] using h1.le)
          simp only [prodBump, h, zero_mul]
        · simp only [not_le] at h2
          have h : radialBump (rC j / 3) (2 * rC j / 3) (e y).snd = 0 :=
            radialBump_eq_zero_of_norm_ge (by linarith) (by linarith) h2.le
          simp only [prodBump, h, mul_zero]
      exact hy h0
    · rw [(C j).hW, mem_preimage, mem_normalCylinder, eucSplitIso_fst]
      have h1 := abs_le.1 hy.1
      have h2 : ‖(e y).snd‖ ≤ 2 * rC j / 3 := hy.2
      have hle1 : rC j ≤ (C j).rNormal := min_le_left _ _
      have hle2 : rC j ≤ (C j).rTang := min_le_right _ _
      exact ⟨by linarith, by linarith, by linarith⟩
  let gBdy : Fin nBdy → Euc N → ℝ := fun j =>
    Set.indicator ((C j).U : Set (Euc N)) (fun x => prodBump j ((C j).Ψ x))
  have hgBdy_eq_on : ∀ j, EqOn (gBdy j) (fun x => prodBump j ((C j).Ψ x)) (C j).U :=
    fun j _ hx => Set.indicator_of_mem hx _
  have hgBdy_supp_sub :
      ∀ j, tsupport (gBdy j) ⊆ (C j).Φ '' tsupport (prodBump j) := fun j => by
    have hK_cpt : IsCompact (tsupport (prodBump j)) := by
      have hbdd : Bornology.IsBounded ((C j).W : Set (Euc N)) := by
        rw [(C j).hW]; exact e.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder _ _)
      exact isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hbdd.subset (hprodBump_supp j))
    have hImg_cpt : IsCompact ((C j).Φ '' tsupport (prodBump j)) :=
      hK_cpt.image_of_continuousOn ((C j).hΦ_smooth.continuousOn.mono (hprodBump_supp j))
    refine closure_minimal (fun x hx => ?_) hImg_cpt.isClosed
    change Set.indicator ((C j).U : Set (Euc N)) (fun z => prodBump j ((C j).Ψ z)) x ≠ 0 at hx
    by_cases hxU : x ∈ ((C j).U : Set (Euc N))
    · refine ⟨(C j).Ψ x, subset_tsupport _ (Function.mem_support.2 ?_), (C j).hright hxU⟩
      simpa only [Set.indicator_of_mem hxU] using hx
    · exact absurd (Set.indicator_of_notMem hxU _) hx
  have hgBdy_supp : ∀ j, tsupport (gBdy j) ⊆ ((C j).U : Set (Euc N)) := fun j =>
    (hgBdy_supp_sub j).trans fun _ ⟨y, hy, hxy⟩ => hxy ▸ (C j).hmaps_Φ (hprodBump_supp j hy)
  have hgBdy_cpt : ∀ j, HasCompactSupport (gBdy j) := fun j => by
    have hK_cpt : IsCompact (tsupport (prodBump j)) := by
      have hbdd : Bornology.IsBounded ((C j).W : Set (Euc N)) := by
        rw [(C j).hW]; exact e.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder _ _)
      exact isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hbdd.subset (hprodBump_supp j))
    exact (hK_cpt.image_of_continuousOn
      ((C j).hΦ_smooth.continuousOn.mono (hprodBump_supp j))).of_isClosed_subset
      (isClosed_tsupport _) (hgBdy_supp_sub j)
  have hgBdy_sm : ∀ j, ContDiff ℝ ∞ (gBdy j) := fun j => by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ ((C j).U : Set (Euc N))
    · have h1 : ContDiffAt ℝ ∞ (fun z => prodBump j ((C j).Ψ z)) x :=
        (hprodBump_sm j).contDiffAt.comp x
          ((C j).hΨ_smooth.contDiffAt ((C j).U.isOpen.mem_nhds hxU))
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((C j).U.isOpen.mem_nhds hxU) fun z hz =>
          Set.indicator_of_mem hz _)
    · have hnot : x ∉ tsupport (gBdy j) := fun h => hxU (hgBdy_supp j h)
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hnot)
  have hgBdy_nonneg : ∀ j x, 0 ≤ gBdy j x := fun j x => by
    dsimp only [gBdy]
    by_cases hxU : x ∈ ((C j).U : Set (Euc N))
    · rw [Set.indicator_of_mem hxU]
      exact mul_nonneg (radialBump_nonneg _ _ _) (radialBump_nonneg _ _ _)
    · rw [Set.indicator_of_notMem hxU]
  have hgBdy_one : ∀ j x, x ∈ openInBdy (eBdy j).1 → gBdy j x = 1 := fun j x hx => by
    have hrj : 0 < rC j := hrOf (eBdy j).1
    change Set.indicator ((C j).U : Set (Euc N)) (fun z => prodBump j ((C j).Ψ z)) x = 1
    rw [Set.indicator_of_mem hx.1]
    have hm := mem_normalCylinder.1 hx.2
    rw [eucSplitIso_fst] at hm
    have h1 : radialBump (rC j / 3) (2 * rC j / 3) ((C j).Ψ x ⟨0, hN⟩) = 1 :=
      radialBump_eq_one_of_norm_le (E := ℝ) (by linarith) (by linarith)
        (by rw [Real.norm_eq_abs]; exact abs_le.2 ⟨hm.1.le, hm.2.1.le⟩)
    have h2 : radialBump (rC j / 3) (2 * rC j / 3) (e ((C j).Ψ x)).snd = 1 :=
      radialBump_eq_one_of_norm_le (by linarith) (by linarith) hm.2.2.le
    simp only [prodBump, h1, h2, mul_one]
  -- Step 2: Cover the compact interior remainder `closure Ω \ ⋃ j, openInBdy (eBdy j)`.
  let U_bdy_union : Set (Euc N) := ⋃ j : Fin nBdy, openInBdy (eBdy j).1
  have hU_bdy_open : IsOpen U_bdy_union := isOpen_iUnion fun j => hopenInBdy (eBdy j).1
  let K_int : Set (Euc N) := closure (Ω : Set (Euc N)) \ U_bdy_union
  have hK_int_cpt : IsCompact K_int := hΩ.isCompact_closure.diff hU_bdy_open
  have hK_int_sub : K_int ⊆ (Ω : Set (Euc N)) := fun x hx => by
    by_contra hnot
    have hfr : x ∈ frontier (Ω : Set (Euc N)) := by
      rw [frontier, Ω.isOpen.interior_eq]; exact ⟨hx.1, hnot⟩
    obtain ⟨w, hw_mem, hxw⟩ := mem_iUnion₂.1 (htBdy hfr)
    exact hx.2 (mem_iUnion.2 ⟨eBdy.symm ⟨w, hw_mem⟩, by simpa using hxw⟩)
  choose rInt hrInt_pos hrInt_sub using fun x : K_int =>
    Metric.isOpen_iff.1 Ω.isOpen x.1 (hK_int_sub x.2)
  obtain ⟨tInt, htInt⟩ := hK_int_cpt.elim_finite_subcover
    (fun x : K_int => ball x.1 (rInt x / 3)) (fun _ => isOpen_ball) fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (by linarith [hrInt_pos ⟨x, hx⟩])⟩
  let nInt : ℕ := Fintype.card tInt
  let eInt : Fin nInt ≃ tInt := (Fintype.equivFin tInt).symm
  let gInt : Fin nInt → Euc N → ℝ := fun i x =>
    radialBump (rInt (eInt i).1 / 3) (2 * rInt (eInt i).1 / 3) (x - (eInt i).1.1)
  have hgInt_sm : ∀ i, ContDiff ℝ ∞ (gInt i) := fun i =>
    contDiff_radialBump.comp (contDiff_id.sub contDiff_const)
  have hgInt_supp : ∀ i, tsupport (gInt i) ⊆ (Ω : Set (Euc N)) := fun i => by
    have hsub : tsupport (gInt i) ⊆ closedBall (eInt i).1.1 (2 * rInt (eInt i).1 / 3) := by
      refine closure_minimal (fun x hx => ?_) isClosed_closedBall
      by_contra hnot
      simp only [mem_closedBall, dist_eq_norm, not_le] at hnot
      exact hx (radialBump_eq_zero_of_norm_ge (by linarith [hrInt_pos (eInt i).1])
        (by linarith [hrInt_pos (eInt i).1]) hnot.le)
    exact hsub.trans ((closedBall_subset_ball (by linarith [hrInt_pos (eInt i).1])).trans
      (hrInt_sub (eInt i).1))
  have hgInt_cpt : ∀ i, HasCompactSupport (gInt i) := fun i =>
    (isCompact_closedBall (eInt i).1.1 (2 * rInt (eInt i).1 / 3)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun x hx => by
        by_contra hnot
        simp only [mem_closedBall, dist_eq_norm, not_le] at hnot
        exact hx (radialBump_eq_zero_of_norm_ge (by linarith [hrInt_pos (eInt i).1])
          (by linarith [hrInt_pos (eInt i).1]) hnot.le)) isClosed_closedBall)
  have hgInt_nonneg : ∀ i x, 0 ≤ gInt i x := fun i x => radialBump_nonneg _ _ _
  -- Step 3: Normalize `S = ∑ gInt + ∑ gBdy` (`≥ 1` on `closure Ω`) with a cutoff `θ`.
  let S : Euc N → ℝ := fun x => (∑ i : Fin nInt, gInt i x) + (∑ j : Fin nBdy, gBdy j x)
  have hS_sm : ContDiff ℝ ∞ S :=
    (ContDiff.sum fun i _ => hgInt_sm i).add (ContDiff.sum fun j _ => hgBdy_sm j)
  have hS_pos_cl : ∀ x ∈ closure (Ω : Set (Euc N)), 0 < S x := fun x hx => by
    by_cases hxb : x ∈ U_bdy_union
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hxb
      have h1 : 1 ≤ ∑ k : Fin nBdy, gBdy k x :=
        (hgBdy_one j x hj).symm ▸
          Finset.single_le_sum (fun k _ => hgBdy_nonneg k x) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ i : Fin nInt, gInt i x := Finset.sum_nonneg fun i _ => hgInt_nonneg i x
      linarith
    · have hxK : x ∈ K_int := ⟨hx, hxb⟩
      obtain ⟨w, hw_mem, hxw⟩ := mem_iUnion₂.1 (htInt hxK)
      let i : Fin nInt := eInt.symm ⟨w, hw_mem⟩
      have hgi : gInt i x = 1 := radialBump_eq_one_of_norm_le
        (by linarith [hrInt_pos (eInt i).1]) (by linarith [hrInt_pos (eInt i).1])
        (by
          have hball : x ∈ ball (eInt i).1.1 (rInt (eInt i).1 / 3) := by simpa [i] using hxw
          have hlt : dist x (eInt i).1.1 < rInt (eInt i).1 / 3 := mem_ball.1 hball
          rw [dist_eq_norm] at hlt
          exact hlt.le)
      have h1 : 1 ≤ ∑ k : Fin nInt, gInt k x :=
        hgi.symm ▸ Finset.single_le_sum (fun k _ => hgInt_nonneg k x) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j : Fin nBdy, gBdy j x := Finset.sum_nonneg fun j _ => hgBdy_nonneg j x
      linarith
  let U_pos : Set (Euc N) := {x | 0 < S x}
  have hU_pos_open : IsOpen U_pos := isOpen_lt continuous_const hS_sm.continuous
  obtain ⟨θ, hθ_sm, -, hθ_one_nhds, -, hθ_supp⟩ :=
    hΩ.isCompact_closure.exists_contDiff_cutoff hU_pos_open hS_pos_cl
  let χInt : Fin nInt → Euc N → ℝ := fun i x => θ x * (gInt i x / S x)
  let χBdy : Fin nBdy → Euc N → ℝ := fun j x => θ x * (gBdy j x / S x)
  have hχInt_sm : ∀ i, ContDiff ℝ ∞ (χInt i) := fun i =>
    ((hgInt_sm i).contDiffOn.div hS_sm.contDiffOn
      fun x hx => ne_of_gt hx).contDiff_smul_of_tsupport_subset
      hU_pos_open hθ_sm.contDiffOn hθ_supp
  have hχBdy_sm : ∀ j, ContDiff ℝ ∞ (χBdy j) := fun j =>
    ((hgBdy_sm j).contDiffOn.div hS_sm.contDiffOn
      fun x hx => ne_of_gt hx).contDiff_smul_of_tsupport_subset
      hU_pos_open hθ_sm.contDiffOn hθ_supp
  have hχInt_supp_g : ∀ i, tsupport (χInt i) ⊆ tsupport (gInt i) := fun i =>
    closure_minimal (fun x hx => subset_tsupport _ fun h0 => by simp [χInt, h0] at hx)
      (isClosed_tsupport _)
  have hχBdy_supp_g : ∀ j, tsupport (χBdy j) ⊆ tsupport (gBdy j) := fun j =>
    closure_minimal (fun x hx => subset_tsupport _ fun h0 => by simp [χBdy, h0] at hx)
      (isClosed_tsupport _)
  have hχInt_cpt : ∀ i, HasCompactSupport (χInt i) := fun i =>
    (hgInt_cpt i).isCompact.of_isClosed_subset (isClosed_tsupport _) (hχInt_supp_g i)
  have hχBdy_cpt : ∀ j, HasCompactSupport (χBdy j) := fun j =>
    (hgBdy_cpt j).isCompact.of_isClosed_subset (isClosed_tsupport _) (hχBdy_supp_g j)
  -- Step 4: Construct `ηInt` and `ηBdy` equal to `1` near `tsupport χInt`, `tsupport χBdy`.
  choose ηInt hηInt_sm _ hηInt_one hηInt_cpt hηInt_supp using fun i : Fin nInt =>
    (hχInt_cpt i).isCompact.exists_contDiff_cutoff Ω.isOpen
      ((hχInt_supp_g i).trans (hgInt_supp i))
  choose ηBdy hηBdy_sm _ hηBdy_one hηBdy_cpt hηBdy_supp using fun j : Fin nBdy =>
    (hχBdy_cpt j).isCompact.exists_contDiff_cutoff (C j).U.isOpen
      ((hχBdy_supp_g j).trans (hgBdy_supp j))
  -- Step 5: Verify `fderiv ℝ (χBdy j ∘ (C j).Φ) y e₀ = 0` on `{y₀ = 0}`.
  have hneumann : ∀ j, ∀ y ∈ ((C j).W : Set (Euc N)), y ⟨0, hN⟩ = 0 →
      fderiv ℝ (χBdy j ∘ (C j).Φ) y (e0Vec N hN) = 0 := fun j y hy hy0 => by
    let x := (C j).Φ y
    let v := fderiv ℝ (C j).Φ y (e0Vec N hN)
    have hx_fr : x ∈ frontier (Ω : Set (Euc N)) := ((C j).hfr y hy).2 hy0
    have hx_cl : x ∈ closure (Ω : Set (Euc N)) := frontier_subset_closure hx_fr
    have hΦd :=
      ((C j).hΦ_smooth.contDiffAt ((C j).W.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hcomp_d : fderiv ℝ (χBdy j ∘ (C j).Φ) y (e0Vec N hN) = fderiv ℝ (χBdy j) x v := by
      have h := ((hχBdy_sm j).differentiable (by simp) x).hasFDerivAt.comp y hΦd.hasFDerivAt
      rw [h.fderiv]; rfl
    rw [hcomp_d]
    -- Every `gInt i` vanishes near `x ∈ ∂Ω`, so `fderiv ℝ (gInt i) x v = 0`.
    have hgInt_dv : ∀ i, fderiv ℝ (gInt i) x v = 0 := fun i => by
      have hnot : x ∉ tsupport (gInt i) := fun h =>
        hx_fr.2 (Ω.isOpen.interior_eq.symm ▸ hgInt_supp i h)
      rw [fderiv_of_notMem_tsupport ℝ hnot]; rfl
    -- Every `gBdy k` has `fderiv ℝ (gBdy k) x v = 0` (either outside support or overlap).
    have hgBdy_dv : ∀ k, fderiv ℝ (gBdy k) x v = 0 := fun k => by
      by_cases hxUk : x ∈ ((C k).U : Set (Euc N))
      · let yk := (C k).Ψ x
        have hykW : yk ∈ ((C k).W : Set (Euc N)) := (C k).hmaps_Ψ hxUk
        have hΦk_eq : (C k).Φ yk = x := (C k).hright hxUk
        have hyk0 : yk ⟨0, hN⟩ = 0 := ((C k).hfr yk hykW).1 (hΦk_eq ▸ hx_fr)
        have hv_eq : v = fderiv ℝ (C k).Φ yk (e0Vec N hN) :=
          normalCollarChart_normal_eq_of_overlap hN (C j) (C k) hy hykW hy0 hΦk_eq.symm
        have hΦkd := ((C k).hΦ_smooth.contDiffAt ((C k).W.isOpen.mem_nhds hykW)).differentiableAt
          (by simp)
        have hcomp_k :
            fderiv ℝ (gBdy k) x v = fderiv ℝ (gBdy k ∘ (C k).Φ) yk (e0Vec N hN) := by
          rw [hv_eq, ← hΦk_eq]
          have h := ((hgBdy_sm k).differentiable (by simp) _).hasFDerivAt.comp yk hΦkd.hasFDerivAt
          rw [h.fderiv]; rfl
        rw [hcomp_k]
        -- Near `yk` (`yk₀ = 0`), `t ↦ (gBdy k ∘ (C k).Φ) (yk + t • e₀)` is constant.
        have hline_d : HasDerivAt (fun t : ℝ => (gBdy k ∘ (C k).Φ) (yk + t • e0Vec N hN))
            (fderiv ℝ (gBdy k ∘ (C k).Φ) yk (e0Vec N hN)) 0 := by
          have hline : HasDerivAt (fun t : ℝ => yk + t • e0Vec N hN) (e0Vec N hN) 0 := by
            simpa only [one_smul] using
              ((hasDerivAt_id' (0 : ℝ)).smul_const (e0Vec N hN)).const_add yk
          have hd : HasFDerivAt (gBdy k ∘ (C k).Φ) (fderiv ℝ (gBdy k ∘ (C k).Φ) yk)
              (yk + (0 : ℝ) • e0Vec N hN) := by
            rw [zero_smul, add_zero]
            exact (((hgBdy_sm k).differentiable (by simp) ((C k).Φ yk)).comp yk hΦkd).hasFDerivAt
          exact hd.comp_hasDerivAt (l := gBdy k ∘ (C k).Φ) 0 hline
        have hconst_ev :
            (fun t : ℝ => (gBdy k ∘ (C k).Φ) (yk + t • e0Vec N hN)) =ᶠ[𝓝 (0 : ℝ)]
            fun _ => radialBump (rC k / 3) (2 * rC k / 3) (e yk).snd := by
          have hline_cont : Continuous (fun t : ℝ => yk + t • e0Vec N hN) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have h0_mem : (0 : ℝ) ∈
              (fun t : ℝ => yk + t • e0Vec N hN) ⁻¹' ((C k).W : Set (Euc N)) := by
            simpa only [mem_preimage, zero_smul, add_zero] using hykW
          have hball : ball (0 : ℝ) (rC k / 3) ∈ 𝓝 (0 : ℝ) :=
            isOpen_ball.mem_nhds (mem_ball_self (by linarith [hrOf (eBdy k).1]))
          filter_upwards
            [((C k).W.isOpen.preimage hline_cont).mem_nhds h0_mem, hball] with t ht ht_lt
          change gBdy k ((C k).Φ (yk + t • e0Vec N hN)) = _
          rw [hgBdy_eq_on k ((C k).hmaps_Φ ht)]
          dsimp only [prodBump]
          rw [(C k).hleft ht]
          have ht0 : (yk + t • e0Vec N hN) ⟨0, hN⟩ = t := by
            simp [hyk0, e0Vec_apply_zero]
          have h1 : radialBump (rC k / 3) (2 * rC k / 3)
              ((yk + t • e0Vec N hN) ⟨0, hN⟩) = 1 :=
            radialBump_eq_one_of_norm_le (E := ℝ) (by linarith [hrOf (eBdy k).1])
              (by linarith [hrOf (eBdy k).1]) (by rw [ht0]; exact (mem_ball_zero_iff.1 ht_lt).le)
          have hsnd : (e (yk + t • e0Vec N hN)).snd = (e yk).snd := by
            rw [map_add, map_smul, eucSplitIso_e0Vec]; simp
          rw [h1, one_mul, hsnd]
        exact hline_d.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst_ev)
      · have hnot : x ∉ tsupport (gBdy k) := fun h => hxUk (hgBdy_supp k h)
        rw [fderiv_of_notMem_tsupport ℝ hnot]; rfl
    -- Since `θ = 1` near `x ∈ closure Ω`, `χBdy j = gBdy j * (S)⁻¹` near `x`, and both
    -- have zero directional derivative along `v`.
    have hθ_ev : θ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      mem_interior_iff_mem_nhds.1 (hθ_one_nhds hx_cl)
    have hχ_ev : χBdy j =ᶠ[𝓝 x] fun z => gBdy j z * (S z)⁻¹ := by
      filter_upwards [hθ_ev] with z hz; simp [χBdy, hz, div_eq_mul_inv]
    rw [hχ_ev.fderiv_eq]
    have hg_d := ((hgBdy_sm j).differentiable (by simp) x).hasFDerivAt
    have hS_d := (hS_sm.differentiable (by simp) x).hasFDerivAt
    have hinv_d : HasFDerivAt (fun z => (S z)⁻¹) ((-(S x ^ 2)⁻¹) • fderiv ℝ S x) x :=
      (hasDerivAt_inv (hS_pos_cl x hx_cl).ne').comp_hasFDerivAt x hS_d
    have hmul_d := hg_d.mul hinv_d
    change fderiv ℝ (gBdy j * fun z => (S z)⁻¹) x v = 0
    rw [hmul_d.fderiv]
    have hS_dv : fderiv ℝ S x v = 0 := by
      have h1 : HasFDerivAt (fun z => ∑ i : Fin nInt, gInt i z)
          (∑ i : Fin nInt, fderiv ℝ (gInt i) x) x :=
        HasFDerivAt.fun_sum fun i _ => ((hgInt_sm i).differentiable (by simp) x).hasFDerivAt
      have h2 : HasFDerivAt (fun z => ∑ k : Fin nBdy, gBdy k z)
          (∑ k : Fin nBdy, fderiv ℝ (gBdy k) x) x :=
        HasFDerivAt.fun_sum fun k _ => ((hgBdy_sm k).differentiable (by simp) x).hasFDerivAt
      have hS_d2 : HasFDerivAt S
          ((∑ i : Fin nInt, fderiv ℝ (gInt i) x) + (∑ k : Fin nBdy, fderiv ℝ (gBdy k) x)) x :=
        h1.add h2
      rw [hS_d2.fderiv]
      simp only [add_apply, sum_apply, hgInt_dv, hgBdy_dv, Finset.sum_const_zero, add_zero]
    simp only [add_apply, smul_apply, smul_eq_mul, hgBdy_dv j, hS_dv, mul_zero, add_zero]
  refine ⟨{
    nInt := nInt
    nBdy := nBdy
    chart := C
    chartBounds := B
    hchart_cLower := fun j => (hchartOf (eBdy j).1).2.1
    χInt := χInt
    ηInt := ηInt
    χBdy := χBdy
    ηBdy := ηBdy
    hχInt_smooth := hχInt_sm
    hηInt_smooth := hηInt_sm
    hχBdy_smooth := hχBdy_sm
    hηBdy_smooth := hηBdy_sm
    hχInt_cpt := hχInt_cpt
    hηInt_cpt := hηInt_cpt
    hχBdy_cpt := hχBdy_cpt
    hηBdy_cpt := hηBdy_cpt
    hχInt_supp := fun i => (hχInt_supp_g i).trans (hgInt_supp i)
    hηInt_supp := hηInt_supp
    hχBdy_supp := fun j => (hχBdy_supp_g j).trans (hgBdy_supp j)
    hηBdy_supp := hηBdy_supp
    hηInt_one := hηInt_one
    hηBdy_one := hηBdy_one
    hsum_one := fun x hx => by
      have hθ1 : θ x = 1 := interior_subset (hθ_one_nhds hx)
      have hSp : S x ≠ 0 := (hS_pos_cl x hx).ne'
      simp only [χInt, χBdy, hθ1, one_mul, ← Finset.sum_div, ← add_div]
      exact div_self hSp
    hχBdy_neumann := hneumann }⟩

end MacroAtlas

/-! ### Section 5: Uniform Micro-Grid Partition of Unity with Bounded Overlap `≤ 2^N` -/

section MicroGrid

/-- Inner 1D lattice bump equal to `1` on `[-1/2, 1/2]` and supported in `[-5/8, 5/8]`. -/
def gridBump1 (t : ℝ) : ℝ := radialBump (1 / 2 : ℝ) (5 / 8 : ℝ) t

/-- Outer 1D lattice bump equal to `1` on `[-3/4, 3/4]` and supported in `[-7/8, 7/8]`. -/
def gridBump2 (t : ℝ) : ℝ := radialBump (3 / 4 : ℝ) (7 / 8 : ℝ) t

/-- Lattice center `(δ / 2) • m ∈ ℝ^N`. -/
def gridCenter {N : ℕ} (δ : ℝ) (m : Fin N → ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N => (δ / 2) * (m i : ℝ)

/-- Product lattice weight `∏ i, gridBump1 (2 y_i / δ - m_i)`. -/
def gridWeight {N : ℕ} (δ : ℝ) (m : Fin N → ℤ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ i : Fin N, gridBump1 (2 * y i / δ - (m i : ℝ))

/-- Enlarged product lattice cutoff `∏ i, gridBump2 (2 y_i / δ - m_i)`. -/
def gridEta {N : ℕ} (δ : ℝ) (m : Fin N → ℤ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ i : Fin N, gridBump2 (2 * y i / δ - (m i : ℝ))

/-- Finite lattice box `[-B, B]^N ⊆ ℤ^N`. -/
def gridBox (N B : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ : Fin N => Finset.Icc (-(B : ℤ)) (B : ℤ)

private lemma finset_prod_le_one_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_cons_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_cons_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_cons_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_cons_of_mem hi))
        (fun i hi => h1 i (Finset.mem_cons_of_mem hi))
    nlinarith

@[simp]
theorem gridCenter_apply {N : ℕ} (δ : ℝ) (m : Fin N → ℤ) (i : Fin N) :
    gridCenter δ m i = (δ / 2) * (m i : ℝ) := by
  rw [gridCenter]

theorem contDiff_gridWeight {N : ℕ} (δ : ℝ) (m : Fin N → ℤ) :
    ContDiff ℝ ∞ (gridWeight δ m) :=
  contDiff_prod fun i _ =>
    (contDiff_radialBump (E := ℝ) (rIn := 1 / 2) (rOut := 5 / 8)).comp
      (((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).div_const δ).sub
        contDiff_const)

theorem contDiff_gridEta {N : ℕ} (δ : ℝ) (m : Fin N → ℤ) :
    ContDiff ℝ ∞ (gridEta δ m) :=
  contDiff_prod fun i _ =>
    (contDiff_radialBump (E := ℝ) (rIn := 3 / 4) (rOut := 7 / 8)).comp
      (((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).div_const δ).sub
        contDiff_const)

theorem gridWeight_nonneg {N : ℕ} (δ : ℝ) (m : Fin N → ℤ)
    (y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ gridWeight δ m y :=
  Finset.prod_nonneg fun _ _ => radialBump_nonneg _ _ _

theorem gridWeight_le_one {N : ℕ} (δ : ℝ) (m : Fin N → ℤ)
    (y : EuclideanSpace ℝ (Fin N)) :
    gridWeight δ m y ≤ 1 :=
  finset_prod_le_one_real (fun _ _ => radialBump_nonneg _ _ _) fun _ _ => radialBump_le_one _ _ _

theorem gridEta_nonneg {N : ℕ} (δ : ℝ) (m : Fin N → ℤ) (y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ gridEta δ m y :=
  Finset.prod_nonneg fun _ _ => radialBump_nonneg _ _ _

theorem gridEta_le_one {N : ℕ} (δ : ℝ) (m : Fin N → ℤ) (y : EuclideanSpace ℝ (Fin N)) :
    gridEta δ m y ≤ 1 :=
  finset_prod_le_one_real (fun _ _ => radialBump_nonneg _ _ _) fun _ _ => radialBump_le_one _ _ _

theorem norm_sub_gridCenter_le_of_mem_tsupport_gridEta {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (m : Fin N → ℤ) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ tsupport (gridEta δ m)) :
    ‖y - gridCenter δ m‖ ≤ √(N : ℝ) * (δ / 2) := by
  have hcoord : ∀ i : Fin N, |2 * y i / δ - (m i : ℝ)| ≤ 7 / 8 := fun i => by
    have hcl : IsClosed {z : Euc N | |2 * z i / δ - (m i : ℝ)| ≤ 7 / 8} :=
      isClosed_le (((continuous_const.mul (EuclideanSpace.proj i).continuous).div_const δ).sub
        continuous_const).abs continuous_const
    exact closure_minimal (fun z hz => by
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_le] at hnot
      have h0 : gridBump2 (2 * z i / δ - (m i : ℝ)) = 0 :=
        radialBump_eq_zero_of_norm_ge (E := ℝ) (by norm_num) (by norm_num)
          (by rw [Real.norm_eq_abs]; exact hnot.le)
      exact hz (Finset.prod_eq_zero (Finset.mem_univ i) h0)) hcl hy
  have hsq : ‖y - gridCenter δ m‖ ^ 2 ≤ (√(N : ℝ) * (δ / 2)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hterm : ∀ i : Fin N, ‖(y - gridCenter δ m) i‖ ^ 2 ≤ (δ / 2) ^ 2 := fun i => by
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      have hi := hcoord i
      have heq : y i - gridCenter δ m i = (δ / 2) * (2 * y i / δ - (m i : ℝ)) := by
        change y i - (δ / 2) * (m i : ℝ) = _
        field_simp [hδ.ne']
      rw [heq, abs_mul, abs_of_pos (by positivity : 0 < δ / 2)]
      have h1 : (δ / 2) * |2 * y i / δ - (m i : ℝ)| ≤ δ / 2 := by nlinarith
      have h0 : 0 ≤ (δ / 2) * |2 * y i / δ - (m i : ℝ)| := by positivity
      nlinarith
    calc ∑ i : Fin N, ‖(y - gridCenter δ m) i‖ ^ 2
        ≤ ∑ _i : Fin N, (δ / 2) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (N : ℝ) * (δ / 2) ^ 2 := by simp
  nlinarith [norm_nonneg (y - gridCenter δ m),
    mul_nonneg (Real.sqrt_nonneg N) (by positivity : 0 ≤ δ / 2)]

theorem hasCompactSupport_gridEta {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (m : Fin N → ℤ) :
    HasCompactSupport (gridEta δ m) :=
  (isCompact_closedBall (gridCenter δ m) (√(N : ℝ) * (δ / 2))).of_isClosed_subset
    (isClosed_tsupport _) fun y hy => by
      rw [mem_closedBall, dist_eq_norm]
      exact norm_sub_gridCenter_le_of_mem_tsupport_gridEta hδ m hy

theorem tsupport_gridWeight_subset_interior_gridEta {N : ℕ} (δ : ℝ) (m : Fin N → ℤ) :
    tsupport (gridWeight δ m) ⊆ interior (gridEta δ m ⁻¹' {1}) := by
  let U : Set (Euc N) := {z : Euc N | ∀ i : Fin N, |2 * z i / δ - (m i : ℝ)| < 3 / 4}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin N, {z : Euc N | |2 * z i / δ - (m i : ℝ)| < 3 / 4} := by
      ext z; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (((continuous_const.mul (EuclideanSpace.proj i).continuous).div_const δ).sub
        continuous_const).abs continuous_const
  have hU_sub : U ⊆ gridEta δ m ⁻¹' {1} := fun z hz => by
    change gridEta δ m z = 1
    exact Finset.prod_eq_one fun i _ => radialBump_eq_one_of_norm_le (E := ℝ)
      (by norm_num) (by norm_num) (by rw [Real.norm_eq_abs]; exact (hz i).le)
  have hcl : IsClosed {z : Euc N | ∀ i : Fin N, |2 * z i / δ - (m i : ℝ)| ≤ 5 / 8} := by
    have heq : {z : Euc N | ∀ i : Fin N, |2 * z i / δ - (m i : ℝ)| ≤ 5 / 8} =
        ⋂ i : Fin N, {z : Euc N | |2 * z i / δ - (m i : ℝ)| ≤ 5 / 8} := by
      ext z; simp
    rw [heq]
    exact isClosed_iInter fun i =>
      isClosed_le (((continuous_const.mul (EuclideanSpace.proj i).continuous).div_const δ).sub
        continuous_const).abs continuous_const
  have hsub_cl : tsupport (gridWeight δ m) ⊆
      {z : Euc N | ∀ i : Fin N, |2 * z i / δ - (m i : ℝ)| ≤ 5 / 8} :=
    closure_minimal (fun z hz => by
      intro i
      by_contra hnot
      push Not at hnot
      have h0 : gridBump1 (2 * z i / δ - (m i : ℝ)) = 0 :=
        radialBump_eq_zero_of_norm_ge (E := ℝ) (by norm_num) (by norm_num)
          (by rw [Real.norm_eq_abs]; exact hnot.le)
      exact hz (Finset.prod_eq_zero (Finset.mem_univ i) h0)) hcl
  exact hsub_cl.trans fun z hz => interior_maximal hU_sub hU_open fun i => by linarith [hz i]

theorem hasCompactSupport_gridWeight {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (m : Fin N → ℤ) :
    HasCompactSupport (gridWeight δ m) :=
  (hasCompactSupport_gridEta hδ m).isCompact.of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_gridWeight_subset_interior_gridEta δ m).trans
      (interior_subset.trans fun x hx => subset_tsupport _ (by
        rw [mem_preimage, mem_singleton_iff] at hx
        rw [Function.mem_support, hx]
        exact one_ne_zero)))

/-- Sum of lattice weights over `gridBox N B` is at least `1` wherever `|2 y_i / δ| ≤ B`. -/
theorem one_le_sum_gridWeight {N B : ℕ} (δ : ℝ) {y : EuclideanSpace ℝ (Fin N)}
    (hy : ∀ i : Fin N, |2 * y i / δ| ≤ (B : ℝ)) :
    1 ≤ ∑ m ∈ gridBox N B, gridWeight δ m y := by
  let my : Fin N → ℤ := fun i => round (2 * y i / δ)
  have hmy_mem : my ∈ gridBox N B := by
    rw [gridBox, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hdiff := abs_sub_round (2 * y i / δ)
    have h1 : |(my i : ℝ)| ≤ (B : ℝ) + 1 / 2 := by
      have htri := abs_sub_abs_le_abs_sub (my i : ℝ) (2 * y i / δ)
      rw [abs_sub_comm] at htri
      linarith [hy i]
    have hle := abs_le.1 h1
    constructor
    · by_contra hlt
      push Not at hlt
      have hle_int : my i ≤ -(B : ℤ) - 1 := by omega
      have hcast : (my i : ℝ) ≤ -(B : ℝ) - 1 := by exact_mod_cast hle_int
      linarith
    · by_contra hgt
      push Not at hgt
      have hge_int : (B : ℤ) + 1 ≤ my i := by omega
      have hcast : (B : ℝ) + 1 ≤ (my i : ℝ) := by exact_mod_cast hge_int
      linarith
  have hval : gridWeight δ my y = 1 :=
    Finset.prod_eq_one fun i _ => radialBump_eq_one_of_norm_le (E := ℝ)
      (by norm_num) (by norm_num) (by rw [Real.norm_eq_abs]; exact abs_sub_round _)
  exact hval.symm ▸ Finset.single_le_sum (fun m _ => gridWeight_nonneg δ m y) hmy_mem

/-- Every lattice weight `gridWeight δ m` has zero normal derivative on `{y₀ = 0}`. -/
theorem fderiv_gridWeight_e0_eq_zero {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ)
    (m : Fin N → ℤ) {y : EuclideanSpace ℝ (Fin N)} (hy0 : y ⟨0, hN⟩ = 0) :
    fderiv ℝ (gridWeight δ m) y (e0Vec N hN) = 0 := by
  have hline_d : HasDerivAt (fun t : ℝ => gridWeight δ m (y + t • e0Vec N hN))
      (fderiv ℝ (gridWeight δ m) y (e0Vec N hN)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => y + t • e0Vec N hN) (e0Vec N hN) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (e0Vec N hN)).const_add y
    have hd : HasFDerivAt (gridWeight δ m) (fderiv ℝ (gridWeight δ m) y)
        (y + (0 : ℝ) • e0Vec N hN) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_gridWeight δ m).differentiable (by simp) y).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hline
  have hconst_ev : (fun t : ℝ => gridWeight δ m (y + t • e0Vec N hN)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => gridWeight δ m y := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < δ / 8))] with t ht
    have ht_abs : |t| < δ / 8 := by simpa only [mem_ball_zero_iff, Real.norm_eq_abs] using ht
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = ⟨0, hN⟩
    · subst hi
      have hcoord : (y + t • e0Vec N hN) ⟨0, hN⟩ = t := by simp [hy0, e0Vec_apply_zero]
      rw [hcoord, hy0, mul_zero, zero_div]
      by_cases hm0 : m ⟨0, hN⟩ = 0
      · rw [hm0, Int.cast_zero, sub_zero, sub_zero]
        have h1 : gridBump1 (2 * t / δ) = 1 := radialBump_eq_one_of_norm_le (E := ℝ)
          (by norm_num) (by norm_num) (by
            rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos hδ, div_le_iff₀ hδ]
            linarith)
        have h2 : gridBump1 0 = 1 := radialBump_eq_one_of_norm_le (E := ℝ)
          (by norm_num) (by norm_num) (by norm_num)
        rw [h1, h2]
      · have hm_abs : (1 : ℝ) ≤ |(m ⟨0, hN⟩ : ℝ)| := by
          have : (1 : ℤ) ≤ |m ⟨0, hN⟩| := Int.one_le_abs hm0
          exact_mod_cast this
        have h2t : |2 * t / δ| < 1 / 4 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ,
            div_lt_iff₀ hδ]
          linarith
        have h1 : gridBump1 (2 * t / δ - (m ⟨0, hN⟩ : ℝ)) = 0 :=
          radialBump_eq_zero_of_norm_ge (E := ℝ) (by norm_num) (by norm_num) (by
            rw [Real.norm_eq_abs]
            have htri := abs_sub_abs_le_abs_sub (m ⟨0, hN⟩ : ℝ) (2 * t / δ)
            rw [abs_sub_comm] at htri
            linarith)
        have h2 : gridBump1 (0 - (m ⟨0, hN⟩ : ℝ)) = 0 :=
          radialBump_eq_zero_of_norm_ge (E := ℝ) (by norm_num) (by norm_num) (by
            rw [zero_sub, Real.norm_eq_abs, abs_neg]; linarith)
        rw [h1, h2]
    · have he0 : e0Vec N hN i = 0 := by
        have hsq : ∑ k : Fin N, ‖e0Vec N hN k‖ ^ 2 = 1 := by
          rw [← PiLp.norm_sq_eq_of_L2, norm_e0Vec, one_pow]
        have h0_mem : (⟨0, hN⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
        have hi_mem : i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N) :=
          Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
        have hsum_er : ∑ k ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ‖e0Vec N hN k‖ ^ 2 = 0 := by
          have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin N => ‖e0Vec N hN k‖ ^ 2) h0_mem
          rw [e0Vec_apply_zero, norm_one, one_pow] at hadd
          linarith
        have hle : ‖e0Vec N hN i‖ ^ 2 ≤ 0 := by
          calc ‖e0Vec N hN i‖ ^ 2
              ≤ ∑ k ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ‖e0Vec N hN k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k : Fin N => ‖e0Vec N hN k‖ ^ 2)
                  (fun _ _ => sq_nonneg _) hi_mem
            _ = 0 := hsum_er
        have hnorm0 : ‖e0Vec N hN i‖ = 0 := by nlinarith [norm_nonneg (e0Vec N hN i)]
        exact norm_eq_zero.1 hnorm0
      simp [he0]
  exact hline_d.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst_ev)

/-- Every enlarged lattice cutoff `gridEta δ m` has zero normal derivative on `{y₀ = 0}`. -/
theorem fderiv_gridEta_e0_eq_zero {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ)
    (m : Fin N → ℤ) {y : EuclideanSpace ℝ (Fin N)} (hy0 : y ⟨0, hN⟩ = 0) :
    fderiv ℝ (gridEta δ m) y (e0Vec N hN) = 0 := by
  have hline_d : HasDerivAt (fun t : ℝ => gridEta δ m (y + t • e0Vec N hN))
      (fderiv ℝ (gridEta δ m) y (e0Vec N hN)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => y + t • e0Vec N hN) (e0Vec N hN) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (e0Vec N hN)).const_add y
    have hd : HasFDerivAt (gridEta δ m) (fderiv ℝ (gridEta δ m) y)
        (y + (0 : ℝ) • e0Vec N hN) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_gridEta δ m).differentiable (by simp) y).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hline
  have hconst_ev : (fun t : ℝ => gridEta δ m (y + t • e0Vec N hN)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => gridEta δ m y := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < δ / 16))] with t ht
    have ht_abs : |t| < δ / 16 := by simpa only [mem_ball_zero_iff, Real.norm_eq_abs] using ht
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = ⟨0, hN⟩
    · subst hi
      have hcoord : (y + t • e0Vec N hN) ⟨0, hN⟩ = t := by simp [hy0, e0Vec_apply_zero]
      rw [hcoord, hy0, mul_zero, zero_div]
      by_cases hm0 : m ⟨0, hN⟩ = 0
      · rw [hm0, Int.cast_zero, sub_zero, sub_zero]
        have h1 : gridBump2 (2 * t / δ) = 1 := radialBump_eq_one_of_norm_le (E := ℝ)
          (by norm_num) (by norm_num) (by
            rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos hδ, div_le_iff₀ hδ]
            linarith)
        have h2 : gridBump2 0 = 1 := radialBump_eq_one_of_norm_le (E := ℝ)
          (by norm_num) (by norm_num) (by norm_num)
        rw [h1, h2]
      · have hm_abs : (1 : ℝ) ≤ |(m ⟨0, hN⟩ : ℝ)| := by
          have : (1 : ℤ) ≤ |m ⟨0, hN⟩| := Int.one_le_abs hm0
          exact_mod_cast this
        have h2t : |2 * t / δ| < 1 / 8 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ,
            div_lt_iff₀ hδ]
          linarith
        have h1 : gridBump2 (2 * t / δ - (m ⟨0, hN⟩ : ℝ)) = 0 :=
          radialBump_eq_zero_of_norm_ge (E := ℝ) (by norm_num) (by norm_num) (by
            rw [Real.norm_eq_abs]
            have htri := abs_sub_abs_le_abs_sub (m ⟨0, hN⟩ : ℝ) (2 * t / δ)
            rw [abs_sub_comm] at htri
            linarith)
        have h2 : gridBump2 (0 - (m ⟨0, hN⟩ : ℝ)) = 0 :=
          radialBump_eq_zero_of_norm_ge (E := ℝ) (by norm_num) (by norm_num) (by
            rw [zero_sub, Real.norm_eq_abs, abs_neg]; linarith)
        rw [h1, h2]
    · have he0 : e0Vec N hN i = 0 := by
        have hsq : ∑ k : Fin N, ‖e0Vec N hN k‖ ^ 2 = 1 := by
          rw [← PiLp.norm_sq_eq_of_L2, norm_e0Vec, one_pow]
        have hsum_er : ∑ k ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ‖e0Vec N hN k‖ ^ 2 = 0 := by
          have hadd := Finset.add_sum_erase Finset.univ
            (fun k : Fin N => ‖e0Vec N hN k‖ ^ 2) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
          rw [e0Vec_apply_zero, norm_one, one_pow] at hadd; linarith
        have hle : ‖e0Vec N hN i‖ ^ 2 ≤ 0 := hsum_er ▸ Finset.single_le_sum
          (f := fun k : Fin N => ‖e0Vec N hN k‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
        exact norm_eq_zero.1 (by nlinarith [norm_nonneg (e0Vec N hN i)])
      simp [he0]
  exact hline_d.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst_ev)

/-- Lattice weights with `m₀ < 0` vanish on the upper half-space `{y₀ > 0}`. -/
theorem gridWeight_eq_zero_of_neg_zero {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ)
    {m : Fin N → ℤ} (hm : m ⟨0, hN⟩ < 0)
    {y : EuclideanSpace ℝ (Fin N)} (hy : 0 < y ⟨0, hN⟩) :
    gridWeight δ m y = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hN⟩ : Fin N)) ?_
  have hm1 : (m ⟨0, hN⟩ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
  exact radialBump_eq_zero_of_norm_ge (E := ℝ) (by norm_num) (by norm_num) (by
    rw [Real.norm_eq_abs]
    have hpos : 0 < 2 * y ⟨0, hN⟩ / δ := by positivity
    rw [abs_of_pos (by linarith)]
    linarith)

/-- Lattice cutoffs `gridEta δ m` with `m₀ ≥ 1` are supported inside `{y₀ ≥ δ / 16}`. -/
theorem pos_of_mem_tsupport_gridEta_of_pos {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ)
    {m : Fin N → ℤ} (hm : 1 ≤ m ⟨0, hN⟩) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ tsupport (gridEta δ m)) : δ / 16 ≤ y ⟨0, hN⟩ := by
  have hcl : IsClosed {z : Euc N | |2 * z ⟨0, hN⟩ / δ - (m ⟨0, hN⟩ : ℝ)| ≤ 7 / 8} :=
    isClosed_le
      (((continuous_const.mul (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).continuous).div_const
        δ).sub continuous_const).abs continuous_const
  have hbd : |2 * y ⟨0, hN⟩ / δ - (m ⟨0, hN⟩ : ℝ)| ≤ 7 / 8 :=
    closure_minimal (fun z hz => by
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_le] at hnot
      have h0 : gridBump2 (2 * z ⟨0, hN⟩ / δ - (m ⟨0, hN⟩ : ℝ)) = 0 :=
        radialBump_eq_zero_of_norm_ge (E := ℝ) (by norm_num) (by norm_num)
          (by rw [Real.norm_eq_abs]; exact hnot.le)
      exact hz (Finset.prod_eq_zero (Finset.mem_univ (⟨0, hN⟩ : Fin N)) h0)) hcl hy
  have hm1 : (1 : ℝ) ≤ (m ⟨0, hN⟩ : ℝ) := by exact_mod_cast hm
  have h1 : 1 / 8 ≤ 2 * y ⟨0, hN⟩ / δ := by linarith [(abs_le.1 hbd).1]
  have h2 : δ / 8 ≤ 2 * y ⟨0, hN⟩ := by
    have := (le_div_iff₀ hδ).1 h1; linarith
  linarith

/-- **Dimension-only overlap bound `≤ 2^N`**: at every point `y ∈ ℝ^N`, at most `2^N` lattice
cutoffs `gridEta δ m` are nonzero, completely independent of the mesh size `δ > 0`. -/
theorem card_filter_gridEta_ne_zero_le {N : ℕ} {δ : ℝ} (S : Finset (Fin N → ℤ))
    (y : EuclideanSpace ℝ (Fin N)) :
    (S.filter fun m => gridEta δ m y ≠ 0).card ≤ 2 ^ N := by
  let box : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun i : Fin N => ({⌊2 * y i / δ⌋, ⌊2 * y i / δ⌋ + 1} : Finset ℤ)
  have hsub : (S.filter fun m => gridEta δ m y ≠ 0) ⊆ box := fun m hm => by
    have hne : gridEta δ m y ≠ 0 := (Finset.mem_filter.1 hm).2
    rw [Fintype.mem_piFinset]
    intro i
    have hi_ne : gridBump2 (2 * y i / δ - (m i : ℝ)) ≠ 0 := fun h0 =>
      hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hlt : |2 * y i / δ - (m i : ℝ)| < 7 / 8 := by
      by_contra hge
      push Not at hge
      exact hi_ne (radialBump_eq_zero_of_norm_ge (E := ℝ) (by norm_num) (by norm_num)
        (by rw [Real.norm_eq_abs]; exact hge))
    have hfl_le : (⌊2 * y i / δ⌋ : ℝ) ≤ 2 * y i / δ := Int.floor_le _
    have hfl_lt : 2 * y i / δ < (⌊2 * y i / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlow : (⌊2 * y i / δ⌋ : ℝ) - 1 < (m i : ℝ) := by linarith [(abs_lt.1 hlt).2]
    have hhigh : (m i : ℝ) < (⌊2 * y i / δ⌋ : ℝ) + 2 := by linarith [(abs_lt.1 hlt).1]
    have hlow_int : ⌊2 * y i / δ⌋ ≤ m i := by
      have h : (⌊2 * y i / δ⌋ - 1 : ℤ) < m i := by exact_mod_cast hlow
      omega
    have hhigh_int : m i ≤ ⌊2 * y i / δ⌋ + 1 := by
      have h : m i < (⌊2 * y i / δ⌋ + 2 : ℤ) := by exact_mod_cast hhigh
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc (S.filter fun m => gridEta δ m y ≠ 0).card
      ≤ box.card := Finset.card_le_card hsub
    _ = ∏ i : Fin N, ({⌊2 * y i / δ⌋, ⌊2 * y i / δ⌋ + 1} : Finset ℤ).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin N, 2 := Finset.prod_le_prod fun _ _ => Finset.card_le_two
    _ = 2 ^ N := by simp

end MicroGrid

end TauCeti.PDE
