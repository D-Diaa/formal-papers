/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates
import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.LocalSchauder

/-!
# Global Gradient Bound and Countable `C^{1,1/2}` Atlas on Invading Slabs

Under standard Lean axioms, using the local `C^{1,1/2}` Schauder estimates from
`PDE.LocalSchauder` together with a finite cross-sectional cover of `closure Ω` by interior
balls and boundary Fermi charts, this module proves
`PDE.SlabEstimates.exists_slab_grad_bound_and_atlas`.

## Main declarations

* `PDE.SlabEstimates.exists_slab_grad_bound_and_atlas`: translation-invariant global gradient
  bound and countable `C^{1,1/2}` extension atlas on invading stationary cylindrical slabs.
-/

open Filter Metric MeasureTheory Set Topology
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace InnerProductSpace
open scoped Laplacian ContDiff

namespace PDE.SlabEstimates

open TauCeti TauCeti.PDE PDE.LocalSchauder
open PaperLib.Analysis.PDE PaperLib.Analysis.PDE.CrossFermiChart

section GlobalAtlas

private lemma exists_cross_cover {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ (N_int N_bdy : ℕ)
      (p_int : Fin N_int → EuclideanSpace ℝ (Fin (d + 1))) (r_int : Fin N_int → ℝ)
      (q_bdy : Fin N_bdy → EuclideanSpace ℝ (Fin (d + 1)))
      (C_bdy : ∀ j : Fin N_bdy, CrossFermiChart Ω (q_bdy j)),
      (∀ i : Fin N_int, 0 < r_int i ∧ r_int i ≤ 1 / 4 ∧ ball (p_int i) (r_int i) ⊆ Ω) ∧
      (∀ p ∈ closure Ω,
        (∃ i : Fin N_int, p ∈ ball (p_int i) (r_int i / 16)) ∨
        (∃ j : Fin N_bdy, p ∈ (C_bdy j).Φ '' ball 0 (min (C_bdy j).r (1 / 4) / 16))) := by
  have hK : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hcover : ∀ p ∈ closure Ω,
      ∃ U : Set (EuclideanSpace ℝ (Fin (d + 1))), IsOpen U ∧ p ∈ U ∧
        ((∃ r > 0, r ≤ 1 / 4 ∧ ball p r ⊆ Ω ∧ U = ball p (r / 16)) ∨
         (∃ C : CrossFermiChart Ω p, U = C.Φ '' ball 0 (min C.r (1 / 4) / 16))) := by
    intro p hp
    by_cases hpΩ : p ∈ Ω
    · obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen p hpΩ
      let r := min r₀ (1 / 4)
      have hr : 0 < r := lt_min hr₀ (by norm_num)
      refine ⟨ball p (r / 16), isOpen_ball, mem_ball_self (by positivity), Or.inl ⟨r, hr,
        min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans hball, rfl⟩⟩
    · have hfr : p ∈ frontier Ω := ⟨hp, by rwa [hΩ.isOpen.interior_eq]⟩
      obtain ⟨C⟩ := CrossFermiChart.exists_of_mem_frontier hΩ.isSmoothBoundedDomain hfr
      let r := min C.r (1 / 4)
      have hr : 0 < r := lt_min C.hr (by norm_num)
      have hopen : IsOpen (C.Φ '' ball 0 (r / 16)) := by
        have heq : C.Φ '' ball 0 (r / 16) = C.U ∩ C.Ψ ⁻¹' ball 0 (r / 16) := by
          ext x
          constructor
          · rintro ⟨q, hq, rfl⟩
            have hq2 : q ∈ ball 0 (2 * C.r) :=
              ball_subset_ball (by linarith [min_le_left C.r (1 / 4 : ℝ), C.hr]) hq
            exact ⟨C.hU_eq ▸ ⟨q, hq2, rfl⟩, by rw [Set.mem_preimage, C.hΨΦ hq2]; exact hq⟩
          · rintro ⟨hxU, hxΨ⟩
            exact ⟨C.Ψ x, hxΨ, C.hΦΨ hxU⟩
        rw [heq]
        exact C.hΨ_cd.continuousOn.isOpen_inter_preimage C.hU_open isOpen_ball
      have hpU : p ∈ C.Φ '' ball 0 (r / 16) := ⟨0, mem_ball_self (by positivity), C.hΦ0⟩
      exact ⟨C.Φ '' ball 0 (r / 16), hopen, hpU, Or.inr ⟨C, rfl⟩⟩
  choose U hU_open hU_mem hU_kind using hcover
  have hsub_cov : closure Ω ⊆ ⋃ p : closure Ω, U p.1 p.2 :=
    fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hU_mem p hp⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : closure Ω ↦ U p.1 p.2)
    (fun p ↦ hU_open p.1 p.2) hsub_cov
  classical
  let t_int : Finset (closure Ω) :=
    t.filter fun p ↦ ∃ r > 0, r ≤ 1 / 4 ∧ ball p.1 r ⊆ Ω ∧ U p.1 p.2 = ball p.1 (r / 16)
  let t_bdy : Finset (closure Ω) :=
    t.filter fun p ↦ ¬ (∃ r > 0, r ≤ 1 / 4 ∧ ball p.1 r ⊆ Ω ∧ U p.1 p.2 = ball p.1 (r / 16))
  let f_int : Fin t_int.card ≃ {x // x ∈ t_int} := (t_int.equivFin).symm
  let f_bdy : Fin t_bdy.card ≃ {x // x ∈ t_bdy} := (t_bdy.equivFin).symm
  have hint_ex : ∀ i : Fin t_int.card, ∃ r > 0, r ≤ 1 / 4 ∧ ball (f_int i).1.1 r ⊆ Ω ∧
      U (f_int i).1.1 (f_int i).1.2 = ball (f_int i).1.1 (r / 16) :=
    fun i ↦ (Finset.mem_filter.1 (f_int i).2).2
  have hbdy_ex : ∀ j : Fin t_bdy.card, ∃ C : CrossFermiChart Ω (f_bdy j).1.1,
      U (f_bdy j).1.1 (f_bdy j).1.2 = C.Φ '' ball 0 (min C.r (1 / 4) / 16) := fun j ↦ by
    have hnot := (Finset.mem_filter.1 (f_bdy j).2).2
    exact (hU_kind (f_bdy j).1.1 (f_bdy j).1.2).resolve_left hnot
  choose r_int hr_pos hr_le hr_sub hU_int using hint_ex
  choose C_bdy hU_bdy using hbdy_ex
  refine ⟨t_int.card, t_bdy.card, fun i ↦ (f_int i).1.1, r_int, fun j ↦ (f_bdy j).1.1, C_bdy,
    fun i ↦ ⟨hr_pos i, hr_le i, hr_sub i⟩, fun p hp ↦ ?_⟩
  have hmem := ht hp
  simp only [mem_iUnion] at hmem
  rcases hmem with ⟨q, hqt, hpUq⟩
  by_cases hcond : ∃ r > 0, r ≤ 1 / 4 ∧ ball q.1 r ⊆ Ω ∧ U q.1 q.2 = ball q.1 (r / 16)
  · have hq_int : q ∈ t_int := Finset.mem_filter.2 ⟨hqt, hcond⟩
    let i : Fin t_int.card := f_int.symm ⟨q, hq_int⟩
    have hi : f_int i = ⟨q, hq_int⟩ := f_int.apply_symm_apply _
    refine Or.inl ⟨i, ?_⟩
    rw [← hU_int i]
    simpa [hi] using hpUq
  · have hq_bdy : q ∈ t_bdy := Finset.mem_filter.2 ⟨hqt, hcond⟩
    let j : Fin t_bdy.card := f_bdy.symm ⟨q, hq_bdy⟩
    have hj : f_bdy j = ⟨q, hq_bdy⟩ := f_bdy.apply_symm_apply _
    refine Or.inr ⟨j, ?_⟩
    rw [← hU_bdy j]
    simpa [hj] using hpUq

private lemma isOpen_fermi_image_ball {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {q : EuclideanSpace ℝ (Fin (d + 1))} (C : CrossFermiChart Ω q) {s : ℝ} (hs : s ≤ 2 * C.r) :
    IsOpen (C.Φ '' ball 0 s) := by
  have heq : C.Φ '' ball 0 s = C.U ∩ C.Ψ ⁻¹' ball 0 s := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz2 : z ∈ ball 0 (2 * C.r) := ball_subset_ball hs hz
      exact ⟨C.hU_eq ▸ ⟨z, hz2, rfl⟩, by rw [Set.mem_preimage, C.hΨΦ hz2]; exact hz⟩
    · rintro ⟨hxU, hxΨ⟩
      exact ⟨C.Ψ x, hxΨ, C.hΦΨ hxU⟩
  rw [heq]
  exact C.hΨ_cd.continuousOn.isOpen_inter_preimage C.hU_open isOpen_ball

end GlobalAtlas

public section

/-- **Global gradient bound and countable `C^{1,1/2}` chart atlas on invading slabs.**
Given a smooth connected cross-section `Ω`, a `C¹` drift `k` with `‖k x‖ + ‖fderiv ℝ k x‖ ≤ M_k` on
`closure (cylDomain Ω)`, a `C¹` reaction `f`, and a classical invading slab sequence
`IsClassicalSlabStationarySeq Ω k f a R_seq w_seq`, there exist:
1. a translation-invariant global gradient bound `C_grad > 0` such that `‖∇ (w_seq m) x‖ ≤ C_grad`
   for all `m : ℕ` and `x ∈ closure (cylDomain Ω)` with `R_seq m + 1 ≤ axialCoord x ≤ a - 1`;
2. a finite cross-sectional open cover `W_cross : Fin N → Set (EuclideanSpace ℝ (Fin (d + 1)))` of
   `closure Ω` with axial steps `h_step c > 0` and maps `Ψ_c c` that are `C²` on
   `{x | cylCrossProj x ∈ W_cross c}`, together with centers `y_ck c j`, radii `R_ck c j > 0`,
   bounds `B_ck c j > 0`, thresholds `M_ck c j`, and extensions `ext_ck c j m` such that each
   `Ψ_c c` maps the `(c, j)`-slice `{x | cylCrossProj x ∈ W_cross c ∧ axialCoord x ∈ I_{c,j}}` into
   `ball (y_ck c j) (R_ck c j / 2)` (where `I_{c,0} = (a - 6 h_c, a + 6 h_c)` and
   `I_{c,j} = (a - (j + 4) h_c, a - (j + 2) h_c)` for `j ≠ 0`), and for all `m ≥ M_ck c j`,
   `ext_ck c j m` is `C¹` with `|ext_ck c j m| ≤ 2` on `ball (y_ck c j) (R_ck c j)`, satisfies
   `‖∇ (ext_ck c j m)‖ ≤ B_ck c j` and
   `HolderOnWith (B_ck c j).toNNReal (1 / 2) (∇ (ext_ck c j m))` on
   `closedBall (y_ck c j) (R_ck c j / 2)`, and satisfies `ext_ck c j m (Ψ_c c x) = w_seq m x` on
   the `(c, j)`-slice intersected with `closure (cylLeftHalf Ω a)`. -/
theorem exists_slab_grad_bound_and_atlas
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ : IsSmoothConnectedDomain Ω)
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))} {M_k : ℝ}
    (hk_cd : ContDiff ℝ 1 k)
    (hk_bdd : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ + ‖fderiv ℝ k x‖ ≤ M_k)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {a : ℝ} {R_seq : ℕ → ℝ} {w_seq : ℕ → EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hseq : IsClassicalSlabStationarySeq Ω k f a R_seq w_seq) :
    ∃ (C_grad : ℝ) (N : ℕ)
      (W_cross : Fin N → Set (EuclideanSpace ℝ (Fin (d + 1))))
      (h_step : Fin N → ℝ)
      (Ψ_c : Fin N → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)))
      (y_ck : Fin N → ℕ → EuclideanSpace ℝ (Fin (d + 2)))
      (R_ck : Fin N → ℕ → ℝ)
      (ext_ck : Fin N → ℕ → ℕ → EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
      (M_ck : Fin N → ℕ → ℕ)
      (B_ck : Fin N → ℕ → ℝ),
      0 < C_grad ∧
      (∀ m : ℕ, ∀ x ∈ closure (cylDomain Ω),
        R_seq m + 1 ≤ axialCoord x → axialCoord x ≤ a - 1 → ‖∇ (w_seq m) x‖ ≤ C_grad) ∧
      (∀ c : Fin N, IsOpen (W_cross c) ∧ 0 < h_step c) ∧
      (closure Ω ⊆ ⋃ c : Fin N, W_cross c) ∧
      (∀ c : Fin N, ContDiffOn ℝ 2 (Ψ_c c)
        {x : EuclideanSpace ℝ (Fin (d + 2)) | cylCrossProj x ∈ W_cross c}) ∧
      (∀ c : Fin N, ∀ j : ℕ, 0 < R_ck c j ∧ 0 < B_ck c j) ∧
      (∀ c : Fin N, ∀ j : ℕ,
        let I : Set ℝ := if j = 0 then Ioo (a - 6 * h_step c) (a + 6 * h_step c)
          else Ioo (a - ((j : ℝ) + 4) * h_step c) (a - ((j : ℝ) + 2) * h_step c)
        MapsTo (Ψ_c c) {x : EuclideanSpace ℝ (Fin (d + 2)) |
          cylCrossProj x ∈ W_cross c ∧ axialCoord x ∈ I}
          (ball (y_ck c j) (R_ck c j / 2))) ∧
      (∀ c : Fin N, ∀ j : ℕ, ∀ m ≥ M_ck c j,
        ContDiffOn ℝ 1 (ext_ck c j m) (ball (y_ck c j) (R_ck c j)) ∧
        (∀ y ∈ ball (y_ck c j) (R_ck c j), |ext_ck c j m y| ≤ 2) ∧
        (∀ y ∈ closedBall (y_ck c j) (R_ck c j / 2), ‖∇ (ext_ck c j m) y‖ ≤ B_ck c j) ∧
        HolderOnWith (B_ck c j).toNNReal (1 / 2) (∇ (ext_ck c j m))
          (closedBall (y_ck c j) (R_ck c j / 2)) ∧
        (let I : Set ℝ := if j = 0 then Ioo (a - 6 * h_step c) (a + 6 * h_step c)
          else Ioo (a - ((j : ℝ) + 4) * h_step c) (a - ((j : ℝ) + 2) * h_step c)
         ∀ x ∈ {x : EuclideanSpace ℝ (Fin (d + 2)) |
           cylCrossProj x ∈ W_cross c ∧ axialCoord x ∈ I} ∩ closure (cylLeftHalf Ω a),
           ext_ck c j m (Ψ_c c x) = w_seq m x)) := by
  obtain ⟨hR_lt, hR_bot, hsols⟩ := isClassicalSlabStationarySeq_iff.1 hseq
  have hM_k : 0 ≤ M_k := by
    obtain ⟨p₀, hp₀⟩ := hΩ.nonempty
    let x₀ : EuclideanSpace ℝ (Fin (d + 2)) := cylCoordInsert p₀ (0 : ℝ)
    have hx₀ : x₀ ∈ closure (cylDomain Ω) := by
      rw [closure_cylDomain (Nat.succ_pos _), Set.mem_preimage,
        cylCrossProj_cylCoordInsert (Nat.succ_pos _)]
      exact subset_closure hp₀
    have h := hk_bdd x₀ hx₀
    linarith [norm_nonneg (k x₀), norm_nonneg (fderiv ℝ k x₀)]
  have hk_norm : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k := fun x hx ↦ by
    linarith [hk_bdd x hx, norm_nonneg (fderiv ℝ k x)]
  obtain ⟨M_f0, hM_f0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf_cd.continuous.continuousOn
  let M_f : ℝ := max M_f0 0
  have hM_f : 0 ≤ M_f := le_max_right _ _
  have hf_bdd : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M_f := fun t ht ↦
    (show |f t| ≤ M_f0 by simpa [Real.norm_eq_abs] using hM_f0 t ht).trans (le_max_left _ _)
  obtain ⟨N_int, N_bdy, p_int, r_int, q_bdy, C_bdy, hint_prop, hcov⟩ := exists_cross_cover hΩ
  let r_bdy : Fin N_bdy → ℝ := fun j ↦ min (C_bdy j).r (1 / 4)
  have hr_bdy_pos : ∀ j, 0 < r_bdy j := fun j ↦ lt_min (C_bdy j).hr (by norm_num)
  have hr_bdy_le : ∀ j, r_bdy j ≤ 1 / 4 := fun j ↦ min_le_right _ _
  have hr_bdy_C : ∀ j, r_bdy j ≤ (C_bdy j).r := fun j ↦ min_le_left _ _
  -- Extract chart-level Schauder constants for each interior and boundary chart.
  have hB_int_full_ex : ∀ i : Fin N_int, ∃ B > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 2)))
      {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ},
      ContDiffOn ℝ 2 w (ball x₀ (r_int i)) →
      (∀ x ∈ ball x₀ (r_int i), w x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ ball x₀ (r_int i), stationaryDriftOp k w x = f (w x)) →
      (∀ x ∈ ball x₀ (r_int i), ‖k x‖ ≤ M_k) →
      (∀ x ∈ closedBall x₀ (r_int i / 2), ‖∇ w x‖ ≤ B) ∧
      HolderOnWith B.toNNReal (1 / 2) (∇ w) (closedBall x₀ (r_int i / 2)) := fun i ↦ by
    obtain ⟨B, hB, h⟩ := exists_interior_c1Half_ball (d := d) hM_k hM_f (hint_prop i).1
    exact ⟨B, hB, fun x₀ {w} hw1 hw2 hw3 hk3 ↦
      h x₀ hw1 hw2 hw3 hk_cd.continuous.continuousOn hk3 hf_cd.continuous.continuousOn hf_bdd⟩
  have hB_int_qtr_ex : ∀ i : Fin N_int, ∃ B > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 2)))
      {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ},
      ContDiffOn ℝ 2 w (ball x₀ (r_int i / 4)) →
      (∀ x ∈ ball x₀ (r_int i / 4), w x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ ball x₀ (r_int i / 4), stationaryDriftOp k w x = f (w x)) →
      (∀ x ∈ ball x₀ (r_int i / 4), ‖k x‖ ≤ M_k) →
      (∀ x ∈ closedBall x₀ ((r_int i / 4) / 2), ‖∇ w x‖ ≤ B) ∧
      HolderOnWith B.toNNReal (1 / 2) (∇ w) (closedBall x₀ ((r_int i / 4) / 2)) := fun i ↦ by
    obtain ⟨B, hB, h⟩ := exists_interior_c1Half_ball (d := d) hM_k hM_f
      (show 0 < r_int i / 4 by linarith [(hint_prop i).1])
    exact ⟨B, hB, fun x₀ {w} hw1 hw2 hw3 hk3 ↦
      h x₀ hw1 hw2 hw3 hk_cd.continuous.continuousOn hk3 hf_cd.continuous.continuousOn hf_bdd⟩
  have hB_cap_ex : ∀ i : Fin N_int, ∃ B > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 2))) (m : ℕ),
      x₀ 0 = a → ball (cylCrossProj x₀) (r_int i) ⊆ Ω → R_seq m ≤ a - r_int i →
      let v := fun x ↦ oddReflect (0 : Fin (d + 2)) a (fun z ↦ w_seq m z - 1) x + 1
      ContDiffOn ℝ 1 v (ball x₀ (r_int i)) ∧
      (∀ x ∈ ball x₀ (r_int i), |v x| ≤ 2) ∧
      (∀ x ∈ ball x₀ (r_int i), x 0 ≤ a → v x = w_seq m x) ∧
      (∀ x ∈ closedBall x₀ (r_int i / 2), ‖∇ v x‖ ≤ B) ∧
      HolderOnWith B.toNNReal (1 / 2) (∇ v) (closedBall x₀ (r_int i / 2)) := fun i ↦ by
    obtain ⟨B, hB, h⟩ := exists_rightCap_c1Half_ball (Ω := Ω) hM_k hM_f (hint_prop i).1
    exact ⟨B, hB, fun x₀ m hx₀ hcr hlo ↦
      h x₀ (hR_lt m) hx₀ hcr hlo hk_cd.continuous hk_norm hf_cd.continuous hf_bdd
        (hsols m).2.1 (hsols m).2.2.1 (hsols m).2.2.2.1 (hsols m).2.2.2.2⟩
  have hB_lat_full_ex : ∀ j : Fin N_bdy, ∃ B > 0,
      ∀ (y₀ : EuclideanSpace ℝ (Fin (d + 2))) (m : ℕ),
        y₀ (Fin.last (d + 1)) = 0 → ball y₀ (r_bdy j) ⊆ cylTube (C_bdy j) →
        R_seq m ≤ y₀ 0 - r_bdy j → y₀ 0 + r_bdy j ≤ a →
        let v := evenReflect (Fin.last (d + 1)) 0 (w_seq m ∘ cylΦ (C_bdy j))
        ContDiffOn ℝ 1 v (ball y₀ (r_bdy j)) ∧
        (∀ y ∈ ball y₀ (r_bdy j), |v y| ≤ 2) ∧
        (∀ y ∈ closedBall y₀ (r_bdy j / 2), ‖∇ v y‖ ≤ B) ∧
        HolderOnWith B.toNNReal (1 / 2) (∇ v) (closedBall y₀ (r_bdy j / 2)) := fun j ↦ by
    obtain ⟨B, hB, h⟩ := exists_lateral_c1Half_ball (C_bdy j) hM_k hM_f (hr_bdy_pos j)
    exact ⟨B, hB, fun y₀ m hyl hbt hlo hhi ↦
      h y₀ (hR_lt m) hyl hbt hlo hhi hk_cd.continuous hk_norm hf_cd.continuous hf_bdd
        (hsols m).2.1 (hsols m).2.2.1 (hsols m).2.2.2.2⟩
  have hB_lat_qtr_ex : ∀ j : Fin N_bdy, ∃ B > 0,
      ∀ (y₀ : EuclideanSpace ℝ (Fin (d + 2))) (m : ℕ),
        y₀ (Fin.last (d + 1)) = 0 → ball y₀ (r_bdy j / 4) ⊆ cylTube (C_bdy j) →
        R_seq m ≤ y₀ 0 - r_bdy j / 4 → y₀ 0 + r_bdy j / 4 ≤ a →
        let v := evenReflect (Fin.last (d + 1)) 0 (w_seq m ∘ cylΦ (C_bdy j))
        ContDiffOn ℝ 1 v (ball y₀ (r_bdy j / 4)) ∧
        (∀ y ∈ ball y₀ (r_bdy j / 4), |v y| ≤ 2) ∧
        (∀ y ∈ closedBall y₀ ((r_bdy j / 4) / 2), ‖∇ v y‖ ≤ B) ∧
        HolderOnWith B.toNNReal (1 / 2) (∇ v) (closedBall y₀ ((r_bdy j / 4) / 2)) := fun j ↦ by
    obtain ⟨B, hB, h⟩ := exists_lateral_c1Half_ball (C_bdy j) hM_k hM_f
      (show 0 < r_bdy j / 4 by linarith [hr_bdy_pos j])
    exact ⟨B, hB, fun y₀ m hyl hbt hlo hhi ↦
      h y₀ (hR_lt m) hyl hbt hlo hhi hk_cd.continuous hk_norm hf_cd.continuous hf_bdd
        (hsols m).2.1 (hsols m).2.2.1 (hsols m).2.2.2.2⟩
  have hB_cor_ex : ∀ j : Fin N_bdy, ∃ B > 0,
      ∀ (y₀ : EuclideanSpace ℝ (Fin (d + 2))) (m : ℕ),
        y₀ 0 = a → y₀ (Fin.last (d + 1)) = 0 → ball y₀ (r_bdy j) ⊆ cylTube (C_bdy j) →
        R_seq m ≤ a - r_bdy j →
        let v := fun y ↦ cornerReflect a ((fun z ↦ w_seq m z - 1) ∘ cylΦ (C_bdy j)) y + 1
        ContDiffOn ℝ 1 v (ball y₀ (r_bdy j)) ∧
        (∀ y ∈ ball y₀ (r_bdy j), |v y| ≤ 2) ∧
        (∀ y ∈ ball y₀ (r_bdy j), y 0 ≤ a → 0 ≤ y (Fin.last (d + 1)) →
          v y = w_seq m (cylΦ (C_bdy j) y)) ∧
        (∀ y ∈ closedBall y₀ (r_bdy j / 2), ‖∇ v y‖ ≤ B) ∧
        HolderOnWith B.toNNReal (1 / 2) (∇ v) (closedBall y₀ (r_bdy j / 2)) := fun j ↦ by
    obtain ⟨B, hB, h⟩ := exists_corner_c1Half_ball (C_bdy j) hM_k hM_f (hr_bdy_pos j)
    exact ⟨B, hB, fun y₀ m hy0 hyl hbt hlo ↦
      h y₀ (hR_lt m) hy0 hyl hbt hlo hk_cd.continuous hk_norm hf_cd.continuous hf_bdd
        (hsols m).2.1 (hsols m).2.2.1 (hsols m).2.2.2.1 (hsols m).2.2.2.2⟩
  choose B_int_full hB_int_full_pos hB_int_full using hB_int_full_ex
  choose B_int_qtr hB_int_qtr_pos hB_int_qtr using hB_int_qtr_ex
  choose B_cap hB_cap_pos hB_cap using hB_cap_ex
  choose B_lat_full hB_lat_full_pos hB_lat_full using hB_lat_full_ex
  choose B_lat_qtr hB_lat_qtr_pos hB_lat_qtr using hB_lat_qtr_ex
  choose B_cor hB_cor_pos hB_cor using hB_cor_ex
  -- Global translation-invariant gradient bound `C_grad`.
  let C_grad : ℝ :=
    1 + (∑ i : Fin N_int, B_int_full i) + 2 * (∑ j : Fin N_bdy, B_lat_full j)
  have hC_grad_pos : 0 < C_grad := by
    have h1 : 0 ≤ ∑ i : Fin N_int, B_int_full i :=
      Finset.sum_nonneg fun i _ ↦ (hB_int_full_pos i).le
    have h2 : 0 ≤ ∑ j : Fin N_bdy, B_lat_full j :=
      Finset.sum_nonneg fun j _ ↦ (hB_lat_full_pos j).le
    dsimp only [C_grad]; linarith
  have hglobal_grad : ∀ m : ℕ, ∀ x ∈ closure (cylDomain Ω),
      R_seq m + 1 ≤ axialCoord x → axialCoord x ≤ a - 1 → ‖∇ (w_seq m) x‖ ≤ C_grad := by
    intro m x hx_cl hx_lo hx_hi
    have hcp_cl : cylCrossProj x ∈ closure Ω := by
      rwa [closure_cylDomain (Nat.succ_pos _)] at hx_cl
    rcases hcov (cylCrossProj x) hcp_cl with ⟨i, hi⟩ | ⟨j, hj⟩
    · let x₀ : EuclideanSpace ℝ (Fin (d + 2)) := cylCoordInsert (p_int i) (axialCoord x)
      have hsub_slab : ball x₀ (r_int i) ⊆ cylSlab Ω (R_seq m) a := fun z hz ↦ by
        rw [cylSlab_def, cylSlice_def, cylDomain_def]
        have hcp : cylCrossProj z ∈ Ω :=
          (hint_prop i).2.2 (mem_ball.2 <| by
            calc dist (cylCrossProj z) (p_int i)
                = dist (cylCrossProj z) (cylCrossProj x₀) := by
                  rw [cylCrossProj_cylCoordInsert (Nat.succ_pos _)]
              _ ≤ dist z x₀ := dist_cylCrossProj_le_dist z x₀
              _ < r_int i := mem_ball.1 hz)
        have hax : |axialCoord z - axialCoord x| < r_int i := by
          have h1 := (abs_axialCoord_sub_le_dist z x₀).trans_lt (mem_ball.1 hz)
          rwa [axialCoord_cylCoordInsert (Nat.succ_pos _)] at h1
        rw [abs_lt] at hax
        exact ⟨⟨Nat.succ_pos _, hcp⟩, by linarith [(hint_prop i).2.1],
          by linarith [(hint_prop i).2.1]⟩
      obtain ⟨hw2, -, hpde, -⟩ := isStationaryCylSol_iff.1 (hsols m).2.2.2.2
      have hres := hB_int_full i x₀ (w := w_seq m)
        (fun z hz ↦ (hw2 z ((cylSlab_def (n := d + 2) Ω (R_seq m) a) ▸
          hsub_slab hz)).contDiffWithinAt)
        (fun z hz ↦ (hsols m).2.2.1 z (subset_closure (hsub_slab hz)))
        (fun z hz ↦ hpde z ((cylSlab_def (n := d + 2) Ω (R_seq m) a) ▸ hsub_slab hz))
        (fun z hz ↦ hk_norm z (subset_closure (mem_cylSlab_iff.1 (hsub_slab hz)).1))
      have hx_in : x ∈ closedBall x₀ (r_int i / 2) := by
        rw [mem_closedBall]
        have hsq : dist x x₀ ^ 2 ≤ (r_int i / 2) ^ 2 := by
          rw [dist_sq_eq_axial_add_cross, axialCoord_cylCoordInsert (Nat.succ_pos _),
            cylCrossProj_cylCoordInsert (Nat.succ_pos _), sub_self, zero_pow two_ne_zero,
            zero_add]
          have hd : dist (cylCrossProj x) (p_int i) < r_int i / 16 := mem_ball.1 hi
          nlinarith [(hint_prop i).1, dist_nonneg (x := cylCrossProj x) (y := p_int i)]
        exact (sq_le_sq₀ dist_nonneg (by linarith [(hint_prop i).1])).1 hsq
      have hle_sum : B_int_full i ≤ ∑ i' : Fin N_int, B_int_full i' :=
        Finset.single_le_sum (fun i' _ ↦ (hB_int_full_pos i').le) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j' : Fin N_bdy, B_lat_full j' :=
        Finset.sum_nonneg fun j' _ ↦ (hB_lat_full_pos j').le
      exact (hres.1 x hx_in).trans (by dsimp only [C_grad]; linarith)
    · let C := C_bdy j
      let y₀ : EuclideanSpace ℝ (Fin (d + 2)) :=
        cylCoordInsert (0 : EuclideanSpace ℝ (Fin (d + 1))) (axialCoord x)
      have hy₀_cp : cylCrossProj y₀ = 0 := cylCrossProj_cylCoordInsert (Nat.succ_pos _) _ _
      have hy₀_ax : y₀ 0 = axialCoord x := by
        calc y₀ 0 = axialCoord y₀ := by rw [axialCoord_def]; simp
          _ = axialCoord x := axialCoord_cylCoordInsert (Nat.succ_pos (d + 1)) _ _
      have hy₀_last : y₀ (Fin.last (d + 1)) = 0 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) hy₀_cp
        rw [cylCrossProj_apply (Nat.succ_pos _)] at h
        have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
          Fin.ext (by simp [Fin.val_last])
        rw [heq] at h
        exact h.trans (by simp)
      have hres := hB_lat_full j y₀ m hy₀_last (ball_subset_cylTube_of_zero C hy₀_cp (hr_bdy_C j))
        (by linarith [hy₀_ax, hr_bdy_le j]) (by linarith [hy₀_ax, hr_bdy_le j])
      rcases hj with ⟨q, hq, hΦq⟩
      have hq2 : q ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r) :=
        ball_subset_ball (by linarith [hr_bdy_C j, C.hr]) hq
      have hx_img : x ∈ cylImageBig C := by
        rw [mem_cylImageBig_iff C]
        rw [← hΦq, ← C.hU_eq]; exact ⟨q, hq2, rfl⟩
      let y := cylΨ C x
      have hy_cp : cylCrossProj y = q := by
        rw [cylCrossProj_cylΨ C, ← hΦq, C.hΨΦ hq2]
      have hy_ax : axialCoord y = axialCoord x := axialCoord_cylΨ C x
      have hy_ge : 0 ≤ y (Fin.last (d + 1)) := by
        have hq_ge : 0 ≤ q (Fin.last d) := (C.hmem_closure q hq2).1 (hΦq ▸ hcp_cl)
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) hy_cp
        rw [cylCrossProj_apply (Nat.succ_pos _)] at h
        have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
          Fin.ext (by simp [Fin.val_last])
        rwa [← heq, h]
      have hy_in : y ∈ closedBall y₀ (r_bdy j / 2) := by
        rw [mem_closedBall]
        have hsq : dist y y₀ ^ 2 ≤ (r_bdy j / 2) ^ 2 := by
          rw [dist_sq_eq_axial_add_cross, hy_ax, hy_cp, hy₀_cp,
            axialCoord_cylCoordInsert (Nat.succ_pos _), sub_self, zero_pow two_ne_zero, zero_add]
          have hd : dist q 0 < r_bdy j / 16 := mem_ball.1 hq
          nlinarith [hr_bdy_pos j, dist_nonneg (x := q) (y := (0 : EuclideanSpace ℝ (Fin (d + 1))))]
        exact (sq_le_sq₀ dist_nonneg (by linarith [hr_bdy_pos j])).1 hsq
      have hy_ball : y ∈ ball y₀ (r_bdy j) :=
        closedBall_subset_ball (by linarith [hr_bdy_pos j]) hy_in
      -- Compare `‖∇ (w_seq m) x‖` with `2 * ‖∇ v y‖` via `w_seq m = (w_seq m ∘ C.cylΦ) ∘ C.cylΨ`.
      have hball_big : ball y₀ (r_bdy j) ⊆ cylTubeBig C :=
        (ball_subset_cylTube_of_zero C hy₀_cp (hr_bdy_C j)).trans (cylTube_subset_cylTubeBig C)
      have hx_slab : x ∈ closure (cylSlab Ω (R_seq m) a) := by
        rw [closure_cylSlab (Nat.succ_pos _) Ω (hR_lt m)]
        exact ⟨hx_cl, by linarith, by linarith⟩
      have hw_diff : DifferentiableAt ℝ (w_seq m) x :=
        ((hsols m).2.1 x hx_slab).differentiableAt one_ne_zero
      have hΨ_diff : DifferentiableAt ℝ (cylΨ C) x :=
        ((contDiffOn_cylΨ C).contDiffAt
          ((isOpen_cylImageBig C).mem_nhds hx_img)).differentiableAt (by norm_num)
      have hΦ_diff : DifferentiableAt ℝ (cylΦ C) y :=
        ((contDiffOn_cylΦ C).contDiffAt
          ((isOpen_cylTubeBig C).mem_nhds (cylΨ_mapsTo C hx_img))).differentiableAt
          (by norm_num)
      have hev_eq : (w_seq m ∘ cylΦ C) ∘ cylΨ C =ᶠ[𝓝 x] w_seq m := by
        filter_upwards [(isOpen_cylImageBig C).mem_nhds hx_img] with z hz
        exact congrArg (w_seq m) (cylΦ_cylΨ C hz)
      have hfd_eq : fderiv ℝ (w_seq m) x =
          (fderiv ℝ (w_seq m ∘ cylΦ C) y).comp (fderiv ℝ (cylΨ C) x) := by
        rw [← hev_eq.fderiv_eq]
        have hw_diff' : DifferentiableAt ℝ (w_seq m) (cylΦ C y) := by
          rw [cylΦ_cylΨ C hx_img]; exact hw_diff
        exact fderiv_comp x (hw_diff'.comp y hΦ_diff) hΨ_diff
      have hgrad_v : ∇ (evenReflect (Fin.last (d + 1)) 0 (w_seq m ∘ cylΦ C)) y =
          ∇ (w_seq m ∘ cylΦ C) y := by
        have hB_sym : ∀ z ∈ ball y₀ (r_bdy j),
            reflectCoordAt (Fin.last (d + 1)) 0 z ∈ ball y₀ (r_bdy j) :=
          fun z hz ↦ (reflectCoordAt_mem_ball_iff hy₀_last).2 hz
        have hmem_z : ∀ z ∈ ball y₀ (r_bdy j), 0 ≤ z (Fin.last (d + 1)) →
            cylΦ C z ∈ closure (cylSlab Ω (R_seq m) a) := fun z hz hzl ↦ by
          rw [closure_cylSlab (Nat.succ_pos _) Ω (hR_lt m), closure_cylDomain (Nat.succ_pos _)]
          have hz'_ge : 0 ≤ cylCrossProj z (Fin.last d) := by
            rw [cylCrossProj_apply (Nat.succ_pos _)]
            have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
              Fin.ext (by simp [Fin.val_last])
            rwa [heq]
          have hd : |z 0 - y₀ 0| < r_bdy j :=
            (show |z 0 - y₀ 0| ≤ dist z y₀ by
              simpa [axialCoord_def] using abs_axialCoord_sub_le_dist z y₀).trans_lt (mem_ball.1 hz)
          rw [abs_lt] at hd
          have hax : axialCoord (cylΦ C z) = z 0 := by
            rw [axialCoord_cylΦ C, axialCoord_def]; simp
          exact ⟨by rw [Set.mem_preimage, cylCrossProj_cylΦ C]
                    exact (C.hmem_closure _
                      ((mem_cylTubeBig_iff C).1 (hball_big hz))).2 hz'_ge,
            by linarith [hy₀_ax, hr_bdy_le j], by linarith [hy₀_ax, hr_bdy_le j]⟩
        have hcd1 : ∀ z ∈ ball y₀ (r_bdy j), 0 ≤ z (Fin.last (d + 1)) →
            ContDiffAt ℝ 1 (w_seq m ∘ cylΦ C) z := fun z hz hzl ↦
          ((hsols m).2.1 _ (hmem_z z hz hzl)).comp z
            (((contDiffOn_cylΦ C).of_le one_le_two).contDiffAt
              ((isOpen_cylTubeBig C).mem_nhds (hball_big hz)))
        have hneu_z : ∀ z ∈ ball y₀ (r_bdy j), z (Fin.last (d + 1)) = 0 →
            (∇ (w_seq m ∘ cylΦ C) z) (Fin.last (d + 1)) = 0 := fun z hz hzl ↦ by
          have hd : |z 0 - y₀ 0| < r_bdy j :=
            (show |z 0 - y₀ 0| ≤ dist z y₀ by
              simpa [axialCoord_def] using abs_axialCoord_sub_le_dist z y₀).trans_lt (mem_ball.1 hz)
          rw [abs_lt] at hd
          simpa only [sub_zero] using fermi_neumann_zero C (hR_lt m) (hsols m).2.1
            (hsols m).2.2.2.2 0 (hball_big hz) hzl (by linarith [hy₀_ax, hr_bdy_le j])
            (by linarith [hy₀_ax, hr_bdy_le j])
        exact (contDiffOn_evenReflect isOpen_ball hB_sym hcd1 hneu_z).2.1 y hy_ball hy_ge
      have hnorm_w : ‖∇ (w_seq m) x‖ ≤ 2 * B_lat_full j := by
        rw [norm_gradient_eq_norm_fderiv, hfd_eq]
        calc ‖(fderiv ℝ (w_seq m ∘ cylΦ C) y).comp (fderiv ℝ (cylΨ C) x)‖
            ≤ ‖fderiv ℝ (w_seq m ∘ cylΦ C) y‖ * ‖fderiv ℝ (cylΨ C) x‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖∇ (w_seq m ∘ cylΦ C) y‖ * ‖fderiv ℝ (cylΨ C) x‖ := by
              rw [norm_gradient_eq_norm_fderiv]
          _ ≤ B_lat_full j * 2 :=
              mul_le_mul (by rw [← hgrad_v]; exact hres.2.2.1 y hy_in)
                (norm_fderiv_cylΨ_le C hx_img) (norm_nonneg _) (hB_lat_full_pos j).le
          _ = 2 * B_lat_full j := mul_comm _ _
      have hle_sum : B_lat_full j ≤ ∑ j' : Fin N_bdy, B_lat_full j' :=
        Finset.single_le_sum (fun j' _ ↦ (hB_lat_full_pos j').le) (Finset.mem_univ j)
      have h1 : 0 ≤ ∑ i' : Fin N_int, B_int_full i' :=
        Finset.sum_nonneg fun i' _ ↦ (hB_int_full_pos i').le
      exact hnorm_w.trans (by dsimp only [C_grad]; linarith)
  -- Assemble the countable product-structured atlas indexed by `Fin (N_int + N_bdy) × ℕ`.
  let N := N_int + N_bdy
  let e : Fin N ≃ Fin N_int ⊕ Fin N_bdy := finSumFinEquiv.symm
  let W_cross : Fin N → Set (EuclideanSpace ℝ (Fin (d + 1))) := fun c ↦
    match e c with
    | Sum.inl i => ball (p_int i) (r_int i / 16)
    | Sum.inr j => (C_bdy j).Φ '' ball 0 (r_bdy j / 16)
  let R_base : Fin N → ℝ := fun c ↦
    match e c with
    | Sum.inl i => r_int i
    | Sum.inr j => r_bdy j
  let h_step : Fin N → ℝ := fun c ↦ R_base c / 16
  let Ψ_c : Fin N → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) := fun c ↦
    match e c with
    | Sum.inl _ => id
    | Sum.inr j => cylΨ (C_bdy j)
  let y_ck : Fin N → ℕ → EuclideanSpace ℝ (Fin (d + 2)) := fun c k_ax ↦
    let z : ℝ := if k_ax = 0 then a else a - ((k_ax : ℝ) + 3) * h_step c
    match e c with
    | Sum.inl i => cylCoordInsert (p_int i) z
    | Sum.inr _ => cylCoordInsert (0 : EuclideanSpace ℝ (Fin (d + 1))) z
  let R_ck : Fin N → ℕ → ℝ := fun c k_ax ↦
    if k_ax = 0 then R_base c else R_base c / 4
  let ext_ck : Fin N → ℕ → ℕ → EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun c k_ax m ↦
    match e c with
    | Sum.inl _ =>
        if k_ax = 0 then fun x ↦ oddReflect (0 : Fin (d + 2)) a (fun z ↦ w_seq m z - 1) x + 1
        else w_seq m
    | Sum.inr j =>
        if k_ax = 0 then
          fun y ↦ cornerReflect a ((fun z ↦ w_seq m z - 1) ∘ cylΦ (C_bdy j)) y + 1
        else evenReflect (Fin.last (d + 1)) 0 (w_seq m ∘ cylΦ (C_bdy j))
  let B_ck : Fin N → ℕ → ℝ := fun c k_ax ↦
    match e c with
    | Sum.inl i => if k_ax = 0 then B_cap i else B_int_qtr i
    | Sum.inr j => if k_ax = 0 then B_cor j else B_lat_qtr j
  have hM_ck_ex : ∀ c : Fin N, ∀ k_ax : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      R_seq m < (y_ck c k_ax) 0 - R_ck c k_ax := fun c k_ax ↦ by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (hR_bot.eventually (Filter.eventually_lt_atBot ((y_ck c k_ax) 0 - R_ck c k_ax)))
    exact ⟨M, hM⟩
  choose M_ck hM_ck using hM_ck_ex
  have hR_base_pos : ∀ c : Fin N, 0 < R_base c := fun c ↦ by
    dsimp only [R_base]; cases e c with
    | inl i => exact (hint_prop i).1
    | inr j => exact hr_bdy_pos j
  refine ⟨C_grad, N, W_cross, h_step, Ψ_c, y_ck, R_ck, ext_ck, M_ck, B_ck, hC_grad_pos,
    hglobal_grad, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Openness of `W_cross c` and positivity of `h_step c`.
    intro c
    refine ⟨?_, by dsimp only [h_step]; linarith [hR_base_pos c]⟩
    dsimp only [W_cross]; cases h : e c with
    | inl i => exact isOpen_ball
    | inr j => exact isOpen_fermi_image_ball (C_bdy j) (by linarith [hr_bdy_C j, (C_bdy j).hr])
  · -- Coverage of `closure Ω`.
    intro p hp
    rw [mem_iUnion]
    rcases hcov p hp with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine ⟨e.symm (Sum.inl i), ?_⟩
      dsimp only [W_cross]; rw [e.apply_symm_apply]; exact hi
    · refine ⟨e.symm (Sum.inr j), ?_⟩
      dsimp only [W_cross]; rw [e.apply_symm_apply]; exact hj
  · -- `C²` regularity of `Ψ_c c` on `{x | cylCrossProj x ∈ W_cross c}`.
    intro c
    dsimp only [Ψ_c, W_cross]; cases h : e c with
    | inl i => exact contDiffOn_id
    | inr j =>
      refine (contDiffOn_cylΨ (C_bdy j)).mono fun x hx ↦ ?_
      rw [mem_cylImageBig_iff (C_bdy j)]
      rcases hx with ⟨q, hq, hΦq⟩
      rw [← hΦq, ← (C_bdy j).hU_eq]
      exact ⟨q, ball_subset_ball (by linarith [hr_bdy_C j, (C_bdy j).hr]) hq, rfl⟩
  · -- Positivity of `R_ck c j` and `B_ck c j`.
    intro c k_ax
    constructor
    · dsimp only [R_ck]; split_ifs <;> linarith [hR_base_pos c]
    · dsimp only [B_ck]; cases e c with
      | inl i =>
        split_ifs
        · exact hB_cap_pos i
        · exact hB_int_qtr_pos i
      | inr j =>
        split_ifs
        · exact hB_cor_pos j
        · exact hB_lat_qtr_pos j
  · -- `MapsTo (Ψ_c c)` from the product slice into `ball (y_ck c j) (R_ck c j / 2)`.
    intro c k_ax I x ⟨hxW, hxI⟩
    rw [mem_ball]
    have hh : 0 < h_step c := by dsimp only [h_step]; linarith [hR_base_pos c]
    have hax_Ψ : axialCoord (Ψ_c c x) = axialCoord x := by
      dsimp only [Ψ_c]; cases e c with
      | inl _ => rfl
      | inr j => exact axialCoord_cylΨ (C_bdy j) x
    have hcross_dist : dist (cylCrossProj (Ψ_c c x)) (cylCrossProj (y_ck c k_ax)) < h_step c := by
      dsimp only [W_cross, Ψ_c, y_ck, h_step, R_base] at hxW ⊢
      cases h : e c with
      | inl i =>
        rw [h] at hxW
        simpa [cylCrossProj_cylCoordInsert (Nat.succ_pos _)] using mem_ball.1 hxW
      | inr j =>
        rw [h] at hxW
        rcases hxW with ⟨q, hq, hΦq⟩
        have hq2 : q ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * (C_bdy j).r) :=
          ball_subset_ball (by linarith [hr_bdy_C j, (C_bdy j).hr]) hq
        rw [cylCrossProj_cylΨ (C_bdy j), ← hΦq, (C_bdy j).hΨΦ hq2,
          cylCrossProj_cylCoordInsert (Nat.succ_pos _)]
        exact mem_ball.1 hq
    have hy_ax : axialCoord (y_ck c k_ax) =
        if k_ax = 0 then a else a - ((k_ax : ℝ) + 3) * h_step c := by
      dsimp only [y_ck]; cases e c <;> exact axialCoord_cylCoordInsert (Nat.succ_pos _) _ _
    by_cases hk0 : k_ax = 0
    · have hI0 : axialCoord x ∈ Ioo (a - 6 * h_step c) (a + 6 * h_step c) := by
        simpa [I, hk0] using hxI
      have hax_d : |axialCoord (Ψ_c c x) - axialCoord (y_ck c k_ax)| < 6 * h_step c := by
        rw [hax_Ψ, hy_ax, abs_lt]; simp only [hk0, ↓reduceIte]
        exact ⟨by linarith [hI0.1], by linarith [hI0.2]⟩
      have hR0 : R_ck c k_ax / 2 = 8 * h_step c := by
        dsimp only [R_ck, h_step]; simp only [hk0, ↓reduceIte]; ring
      rw [hR0]
      have hsq : dist (Ψ_c c x) (y_ck c k_ax) ^ 2 < (8 * h_step c) ^ 2 := by
        rw [dist_sq_eq_axial_add_cross]
        have h1 : (axialCoord (Ψ_c c x) - axialCoord (y_ck c k_ax)) ^ 2 < (6 * h_step c) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (axialCoord (Ψ_c c x) - axialCoord (y_ck c k_ax))]
        have h2 : dist (cylCrossProj (Ψ_c c x)) (cylCrossProj (y_ck c k_ax)) ^ 2 <
            h_step c ^ 2 := by
          nlinarith [dist_nonneg (x := cylCrossProj (Ψ_c c x)) (y := cylCrossProj (y_ck c k_ax))]
        nlinarith
      exact (sq_lt_sq₀ dist_nonneg (by positivity)).1 hsq
    · have hIk : axialCoord x ∈
          Ioo (a - ((k_ax : ℝ) + 4) * h_step c) (a - ((k_ax : ℝ) + 2) * h_step c) := by
        simpa [I, hk0] using hxI
      have hax_d : |axialCoord (Ψ_c c x) - axialCoord (y_ck c k_ax)| < h_step c := by
        rw [hax_Ψ, hy_ax, abs_lt]; simp only [hk0, ↓reduceIte]
        exact ⟨by linarith [hIk.1], by linarith [hIk.2]⟩
      have hRk : R_ck c k_ax / 2 = 2 * h_step c := by
        dsimp only [R_ck, h_step]; simp only [hk0, ↓reduceIte]; ring
      rw [hRk]
      have hsq : dist (Ψ_c c x) (y_ck c k_ax) ^ 2 < (2 * h_step c) ^ 2 := by
        rw [dist_sq_eq_axial_add_cross]
        have h1 : (axialCoord (Ψ_c c x) - axialCoord (y_ck c k_ax)) ^ 2 < h_step c ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (axialCoord (Ψ_c c x) - axialCoord (y_ck c k_ax))]
        have h2 : dist (cylCrossProj (Ψ_c c x)) (cylCrossProj (y_ck c k_ax)) ^ 2 <
            h_step c ^ 2 := by
          nlinarith [dist_nonneg (x := cylCrossProj (Ψ_c c x)) (y := cylCrossProj (y_ck c k_ax))]
        nlinarith
      exact (sq_lt_sq₀ dist_nonneg (by positivity)).1 hsq
  · -- Uniform `C^{1,1/2}` bounds and agreement with `w_seq m` for `m ≥ M_ck c k_ax`.
    intro c k_ax m hm
    have hm_lt : R_seq m < (y_ck c k_ax) 0 - R_ck c k_ax := hM_ck c k_ax m hm
    dsimp only [W_cross, Ψ_c, y_ck, R_ck, ext_ck, B_ck, h_step, R_base] at hm_lt ⊢
    cases h : e c with
    | inl i =>
      rw [h] at hm_lt
      by_cases hk0 : k_ax = 0
      · simp only [hk0, ↓reduceIte] at hm_lt ⊢
        let y₀ : EuclideanSpace ℝ (Fin (d + 2)) := cylCoordInsert (p_int i) a
        have hy0 : y₀ 0 = a := by
          have := axialCoord_cylCoordInsert (Nat.succ_pos (d + 1)) (p_int i) a
          simpa [axialCoord_def] using this
        have hcp : cylCrossProj y₀ = p_int i :=
          cylCrossProj_cylCoordInsert (Nat.succ_pos _) _ _
        have hres := hB_cap i y₀ m hy0 (hcp ▸ (hint_prop i).2.2) (by linarith [hy0])
        refine ⟨hres.1, hres.2.1, hres.2.2.2.1, hres.2.2.2.2, fun x ⟨⟨hxW, hxI⟩, hxcl⟩ ↦ ?_⟩
        rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a] at hxcl
        have hxle : x (0 : Fin (d + 2)) ≤ a := by simpa [axialCoord_def] using hxcl.2
        have hxB : x ∈ ball y₀ (r_int i) := by
          rw [mem_ball]
          have hsq : dist x y₀ ^ 2 < r_int i ^ 2 := by
            rw [dist_sq_eq_axial_add_cross, axialCoord_cylCoordInsert (Nat.succ_pos _),
              cylCrossProj_cylCoordInsert (Nat.succ_pos _)]
            have hd1 : dist (cylCrossProj x) (p_int i) < r_int i / 16 := mem_ball.1 hxW
            have hd2 : |axialCoord x - a| < 6 * (r_int i / 16) :=
              abs_lt.2 ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
            have h2sq : (axialCoord x - a) ^ 2 < (6 * (r_int i / 16)) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (axialCoord x - a)]
            nlinarith [(hint_prop i).1, dist_nonneg (x := cylCrossProj x) (y := p_int i)]
          exact (sq_lt_sq₀ dist_nonneg (hint_prop i).1.le).1 hsq
        exact hres.2.2.1 x hxB hxle
      · simp only [hk0, ↓reduceIte] at hm_lt ⊢
        let z := a - ((k_ax : ℝ) + 3) * (r_int i / 16)
        have hge1 : (1 : ℝ) ≤ (k_ax : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        let y₀ : EuclideanSpace ℝ (Fin (d + 2)) := cylCoordInsert (p_int i) z
        have hy0 : y₀ 0 = z := by
          have := axialCoord_cylCoordInsert (Nat.succ_pos (d + 1)) (p_int i) z
          simpa [axialCoord_def] using this
        have hsub_slab : ball y₀ (r_int i / 4) ⊆ cylSlab Ω (R_seq m) a := fun x hx ↦ by
          rw [cylSlab_def, cylSlice_def, cylDomain_def]
          have hcp : cylCrossProj x ∈ Ω :=
            (hint_prop i).2.2 (mem_ball.2 <| by
              calc dist (cylCrossProj x) (p_int i)
                  = dist (cylCrossProj x) (cylCrossProj y₀) := by
                    rw [cylCrossProj_cylCoordInsert (Nat.succ_pos _)]
                _ ≤ dist x y₀ := dist_cylCrossProj_le_dist _ _
                _ < r_int i / 4 := mem_ball.1 hx
                _ < r_int i := by linarith [(hint_prop i).1])
          have hax : |axialCoord x - z| < r_int i / 4 := by
            have h1 := (abs_axialCoord_sub_le_dist x y₀).trans_lt (mem_ball.1 hx)
            rwa [axialCoord_cylCoordInsert (Nat.succ_pos _)] at h1
          rw [abs_lt] at hax
          exact ⟨⟨Nat.succ_pos _, hcp⟩, by linarith [hy0],
            by dsimp only [z] at hax; nlinarith [(hint_prop i).1]⟩
        obtain ⟨hw2, -, hpde, -⟩ := isStationaryCylSol_iff.1 (hsols m).2.2.2.2
        have hw2_ball : ContDiffOn ℝ 2 (w_seq m) (ball y₀ (r_int i / 4)) :=
          fun x hx ↦ (hw2 x ((cylSlab_def (n := d + 2) Ω (R_seq m) a) ▸
            hsub_slab hx)).contDiffWithinAt
        have hres := hB_int_qtr i y₀ (w := w_seq m) hw2_ball
          (fun x hx ↦ (hsols m).2.2.1 x (subset_closure (hsub_slab hx)))
          (fun x hx ↦ hpde x ((cylSlab_def (n := d + 2) Ω (R_seq m) a) ▸ hsub_slab hx))
          (fun x hx ↦ hk_norm x (subset_closure (mem_cylSlab_iff.1 (hsub_slab hx)).1))
        refine ⟨hw2_ball.of_le one_le_two,
          fun x hx ↦ ?_, hres.1, hres.2, fun _ _ ↦ rfl⟩
        have hm' := (hsols m).2.2.1 x (subset_closure (hsub_slab hx))
        exact abs_le.2 ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
    | inr j =>
      rw [h] at hm_lt
      let C := C_bdy j
      by_cases hk0 : k_ax = 0
      · simp only [hk0, ↓reduceIte] at hm_lt ⊢
        let y₀ : EuclideanSpace ℝ (Fin (d + 2)) :=
          cylCoordInsert (0 : EuclideanSpace ℝ (Fin (d + 1))) a
        have hy₀_cp : cylCrossProj y₀ = 0 := cylCrossProj_cylCoordInsert (Nat.succ_pos _) _ _
        have hy₀_zero : y₀ 0 = a := by
          calc y₀ 0 = axialCoord y₀ := by rw [axialCoord_def]; simp
            _ = a := axialCoord_cylCoordInsert (Nat.succ_pos (d + 1)) _ _
        have hy₀_last : y₀ (Fin.last (d + 1)) = 0 := by
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) hy₀_cp
          rw [cylCrossProj_apply (Nat.succ_pos _)] at h1
          have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
            Fin.ext (by simp [Fin.val_last])
          rw [heq] at h1
          exact h1.trans (by simp)
        have hres := hB_cor j y₀ m hy₀_zero hy₀_last
          (ball_subset_cylTube_of_zero C hy₀_cp (hr_bdy_C j)) (by linarith [hy₀_zero])
        refine ⟨hres.1, hres.2.1, hres.2.2.2.1, hres.2.2.2.2, fun x ⟨⟨hxW, hxI⟩, hxcl⟩ ↦ ?_⟩
        rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a] at hxcl
        rcases hxW with ⟨q, hq, hΦq⟩
        have hq2 : q ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r) :=
          ball_subset_ball (by linarith [hr_bdy_C j, C.hr]) hq
        have hx_img : x ∈ cylImageBig C := by
          rw [mem_cylImageBig_iff C]; rw [← hΦq, ← C.hU_eq]; exact ⟨q, hq2, rfl⟩
        have hy_cp : cylCrossProj (cylΨ C x) = q := by
          rw [cylCrossProj_cylΨ C, ← hΦq, C.hΨΦ hq2]
        have hy_ax : axialCoord (cylΨ C x) = axialCoord x := axialCoord_cylΨ C x
        have hy0_le : (cylΨ C x) 0 ≤ a := by
          have : axialCoord (cylΨ C x) = (cylΨ C x) 0 := by rw [axialCoord_def]; simp
          linarith [hxcl.2]
        have hyl_ge : 0 ≤ (cylΨ C x) (Fin.last (d + 1)) := by
          have hcp_cl : cylCrossProj x ∈ closure Ω := by
            have h1 := hxcl.1; rwa [closure_cylDomain (Nat.succ_pos _)] at h1
          have hq_ge : 0 ≤ q (Fin.last d) := (C.hmem_closure q hq2).1 (hΦq ▸ hcp_cl)
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) hy_cp
          rw [cylCrossProj_apply (Nat.succ_pos _)] at h1
          have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
            Fin.ext (by simp [Fin.val_last])
          rwa [← heq, h1]
        have hy_ball : cylΨ C x ∈ ball y₀ (r_bdy j) := by
          rw [mem_ball]
          have hsq : dist (cylΨ C x) y₀ ^ 2 < r_bdy j ^ 2 := by
            rw [dist_sq_eq_axial_add_cross, hy_ax, hy_cp, hy₀_cp,
              axialCoord_cylCoordInsert (Nat.succ_pos _)]
            have hd1 : dist q 0 < r_bdy j / 16 := mem_ball.1 hq
            have hd2 : |axialCoord x - a| < 6 * (r_bdy j / 16) :=
              abs_lt.2 ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
            have h2sq : (axialCoord x - a) ^ 2 < (6 * (r_bdy j / 16)) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (axialCoord x - a)]
            have hq_nn : 0 ≤ dist q (0 : EuclideanSpace ℝ (Fin (d + 1))) := dist_nonneg
            nlinarith [hr_bdy_pos j]
          exact (sq_lt_sq₀ dist_nonneg (hr_bdy_pos j).le).1 hsq
        exact (hres.2.2.1 (cylΨ C x) hy_ball hy0_le hyl_ge).trans
          (congrArg (w_seq m) (cylΦ_cylΨ C hx_img))
      · simp only [hk0, ↓reduceIte] at hm_lt ⊢
        let z := a - ((k_ax : ℝ) + 3) * (r_bdy j / 16)
        have hge1 : (1 : ℝ) ≤ (k_ax : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        let y₀ : EuclideanSpace ℝ (Fin (d + 2)) :=
          cylCoordInsert (0 : EuclideanSpace ℝ (Fin (d + 1))) z
        have hy₀_cp : cylCrossProj y₀ = 0 := cylCrossProj_cylCoordInsert (Nat.succ_pos _) _ _
        have hy₀_zero : y₀ 0 = z := by
          calc y₀ 0 = axialCoord y₀ := by rw [axialCoord_def]; simp
            _ = z := axialCoord_cylCoordInsert (Nat.succ_pos (d + 1)) _ _
        have hy₀_last : y₀ (Fin.last (d + 1)) = 0 := by
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) hy₀_cp
          rw [cylCrossProj_apply (Nat.succ_pos _)] at h1
          have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
            Fin.ext (by simp [Fin.val_last])
          rw [heq] at h1
          exact h1.trans (by simp)
        have hres := hB_lat_qtr j y₀ m hy₀_last
          (ball_subset_cylTube_of_zero C hy₀_cp (by linarith [hr_bdy_C j, hr_bdy_pos j]))
          hm_lt.le (by rw [hy₀_zero]; dsimp only [z]; nlinarith [hr_bdy_pos j])
        refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2, fun x ⟨⟨hxW, _⟩, hxcl⟩ ↦ ?_⟩
        rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a] at hxcl
        rcases hxW with ⟨q, hq, hΦq⟩
        have hq2 : q ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r) :=
          ball_subset_ball (by linarith [hr_bdy_C j, C.hr]) hq
        have hx_img : x ∈ cylImageBig C := by
          rw [mem_cylImageBig_iff C]; rw [← hΦq, ← C.hU_eq]; exact ⟨q, hq2, rfl⟩
        have hy_cp : cylCrossProj (cylΨ C x) = q := by
          rw [cylCrossProj_cylΨ C, ← hΦq, C.hΨΦ hq2]
        have hyl_ge : 0 ≤ (cylΨ C x) (Fin.last (d + 1)) := by
          have hcp_cl : cylCrossProj x ∈ closure Ω := by
            have h1 := hxcl.1; rwa [closure_cylDomain (Nat.succ_pos _)] at h1
          have hq_ge : 0 ≤ q (Fin.last d) := (C.hmem_closure q hq2).1 (hΦq ▸ hcp_cl)
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) hy_cp
          rw [cylCrossProj_apply (Nat.succ_pos _)] at h1
          have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
            Fin.ext (by simp [Fin.val_last])
          rwa [← heq, h1]
        rw [evenReflect_of_ge hyl_ge, Function.comp_apply, cylΦ_cylΨ C hx_img]

end

end PDE.SlabEstimates
