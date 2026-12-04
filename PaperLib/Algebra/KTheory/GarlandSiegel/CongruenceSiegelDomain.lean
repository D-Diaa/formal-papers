/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen

/-!
# Borel Measurability of Balanced Siegel Domains and Congruence Fundamental Domains

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`ArithmeticFiniteGen`, `σ`-compact Borel measurability of `BalSiegel`, strict pointwise Borel
fundamental domains for `congElem F₀ N` on `ArchProd F₀ N`, congruence-refined cusp coverings, and
fourth-moment integrability (`12 ≤ N`):

1. **Borel Measurability and Pointwise Fundamental Domains (`measurable_balSiegel`,
   `exists_borel_fund`)**:
   proves `σ`-compact Borel measurability of `BalSiegel` and constructs strict pointwise Borel
   fundamental domains for `congElem F₀ N` on `ArchProd F₀ N`.
2. **Congruence-Refined Cusp Coverings and Fourth-Moment Integrability (`CongCover`,
   `exists_cong_cover`, `moment_cong_fund`, `haar_cong_fund`)**:
   transports the fundamental domain into a finite union of balanced Siegel cusps with positive
   natural-number denominator clearers and proves fourth-moment integrability at `12 ≤ N`.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.UnipotentCocycleGrowth
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.RationalCuspLift
open PaperLib.Algebra.KTheory.GarlandSiegel.BalancedSiegelCover
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelRatioEnvelope
open PaperLib.Algebra.KTheory.GarlandSiegel.ParabolicReturnFinite
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain

/-! ### 1. Borel Measurability of `BalSiegel` and Pointwise Fundamental Domains -/

private theorem closed_iwasawa_nonneg {𝕜 : Type*} [RCLike 𝕜] [ProperSpace 𝕜] (N : ℕ)
    (c₀ : ℝ) {M : ℝ} (hM_nn : 0 ≤ M) (B : ℝ) (n : ℕ) :
    IsClosed
      { gt : Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ) |
          (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
          (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
          ∃ (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜),
            u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
            (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M) ∧
            (∀ i, 0 < d i) ∧
            (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
            k ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
            gt.1.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
              (k : Matrix (Fin N) (Fin N) 𝕜) } := by
  by_cases hB_pos : 0 < B
  · let GBox : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ)) :=
      { g : Matrix.SpecialLinearGroup (Fin N) 𝕜 | ∀ i j, ‖g.1 i j‖ ≤ (n : ℝ) + 1 } ×ˢ
        (Set.univ.pi fun _ : Fin N ↦ Set.Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1))
    have hG_cpt : IsCompact GBox :=
      (compact_slBox 𝕜 N ((n : ℝ) + 1)).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    let PBox : Set (Matrix (Fin N) (Fin N) 𝕜 × (Fin N → ℝ) × Matrix (Fin N) (Fin N) 𝕜) :=
      (Set.univ.pi fun _ : Fin N ↦ Set.univ.pi fun _ : Fin N ↦
        Metric.closedBall (0 : 𝕜) (M + 1)) ×ˢ
      ((Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) (B * ((n : ℝ) + 1))) ×ˢ
        (Set.univ.pi fun _ : Fin N ↦ Set.univ.pi fun _ : Fin N ↦
          Metric.closedBall (0 : 𝕜) 1))
    have hP_cpt : IsCompact PBox :=
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _))
    let R1 : Set ((Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ)) ×
        Matrix (Fin N) (Fin N) 𝕜 × (Fin N → ℝ) × Matrix (Fin N) (Fin N) 𝕜) :=
      ⋂ i : Fin N, { q | q.2.1 i i = 1 }
    let R2 : Set ((Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ)) ×
        Matrix (Fin N) (Fin N) 𝕜 × (Fin N → ℝ) × Matrix (Fin N) (Fin N) 𝕜) :=
      ⋂ (i : Fin N) (j : Fin N) (_ : j < i), { q | q.2.1 i j = 0 }
    let R3 : Set ((Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ)) ×
        Matrix (Fin N) (Fin N) 𝕜 × (Fin N → ℝ) × Matrix (Fin N) (Fin N) 𝕜) :=
      ⋂ (i : Fin N) (j : Fin N) (_ : i < j), { q | ‖q.2.1 i j‖ ≤ M }
    let R4 : Set ((Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ)) ×
        Matrix (Fin N) (Fin N) 𝕜 × (Fin N → ℝ) × Matrix (Fin N) (Fin N) 𝕜) :=
      ⋂ (i : ℕ) (hi : i + 1 < N),
        { q | c₀ * q.2.2.1 ⟨i + 1, hi⟩ ≤ q.2.2.1 ⟨i, Nat.lt_of_succ_lt hi⟩ }
    let R5 : Set ((Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ)) ×
        Matrix (Fin N) (Fin N) 𝕜 × (Fin N → ℝ) × Matrix (Fin N) (Fin N) 𝕜) :=
      ⋂ i : Fin N, { q | B⁻¹ * q.1.2 i ≤ q.2.2.1 i } ∩ { q | q.2.2.1 i ≤ B * q.1.2 i }
    let R6 : Set ((Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ)) ×
        Matrix (Fin N) (Fin N) 𝕜 × (Fin N → ℝ) × Matrix (Fin N) (Fin N) 𝕜) :=
      ⋂ (i : Fin N) (j : Fin N),
        { q | (∑ l : Fin N, star (q.2.2.2 l i) * q.2.2.2 l j) =
            (1 : Matrix (Fin N) (Fin N) 𝕜) i j }
    let R7 : Set ((Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ)) ×
        Matrix (Fin N) (Fin N) 𝕜 × (Fin N → ℝ) × Matrix (Fin N) (Fin N) 𝕜) :=
      ⋂ (i : Fin N) (j : Fin N),
        { q | q.1.1.1 i j =
            ∑ l : Fin N, (∑ m : Fin N, q.2.1 i m *
              Matrix.diagonal (fun s ↦ (q.2.2.1 s : 𝕜)) m l) * q.2.2.2 l j }
    let Rel := R1 ∩ (R2 ∩ (R3 ∩ (R4 ∩ (R5 ∩ (R6 ∩ R7)))))
    have hRel_closed : IsClosed Rel := by
      have h1 : IsClosed R1 :=
        isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const
      have h2 : IsClosed R2 :=
        isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_eq (by fun_prop) continuous_const
      have h3 : IsClosed R3 :=
        isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_le (by fun_prop) continuous_const
      have h4 : IsClosed R4 :=
        isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦
          isClosed_le (by fun_prop) (by fun_prop)
      have h5 : IsClosed R5 :=
        isClosed_iInter fun i ↦
          (isClosed_le (by fun_prop) (by fun_prop)).inter
            (isClosed_le (by fun_prop) (by fun_prop))
      have h6 : IsClosed R6 :=
        isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq (by fun_prop) continuous_const
      have h7 : IsClosed R7 :=
        isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq (by fun_prop) (by fun_prop)
      exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))
    have hTot_cpt : IsCompact ((GBox ×ˢ PBox) ∩ Rel) :=
      (hG_cpt.prod hP_cpt).inter_right hRel_closed
    have himg_eq : Prod.fst '' ((GBox ×ˢ PBox) ∩ Rel) =
        { gt : Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ) |
          (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
          (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
          ∃ (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜),
            u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
            (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M) ∧
            (∀ i, 0 < d i) ∧
            (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
            k ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
            gt.1.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
              (k : Matrix (Fin N) (Fin N) 𝕜) } := by
      ext gt
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨gt, U, d, K⟩, ⟨⟨⟨hgt1, hgt2⟩, _⟩, hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩, rfl⟩
        have hd1 : ∀ i : Fin N, U i i = 1 := fun i ↦ Set.mem_iInter.mp hR1 i
        have hlow : ∀ i j : Fin N, j < i → U i j = 0 :=
          fun i j hji ↦ Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hR2 i) j) hji
        have hupM : ∀ i j : Fin N, i < j → ‖U i j‖ ≤ M :=
          fun i j hij ↦ Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hR3 i) j) hij
        have hdrat : ∀ (i : ℕ) (hi : i + 1 < N),
            c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩ :=
          fun i hi ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hR4 i) hi
        have hdb : ∀ i : Fin N, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i :=
          fun i ↦ Set.mem_iInter.mp hR5 i
        have hu_ut : U.IsUpperUnitriangular := Matrix.isUpperUnitriangular_def U |>.mpr ⟨hlow, hd1⟩
        have hu_unit : IsUnit U :=
          (Matrix.isUnit_iff_isUnit_det U).mpr (hu_ut.det_eq_one ▸ isUnit_one)
        let u : GL (Fin N) 𝕜 := hu_unit.unit
        have hu_mem : u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 :=
          TauCeti.UpperUnitriangularGroup.mem_iff.mpr hu_ut
        have hK_mul : star K * K = 1 := Matrix.ext fun i j ↦ by
          have h : (∑ l : Fin N, star (K l i) * K l j) = (1 : Matrix (Fin N) (Fin N) 𝕜) i j :=
            Set.mem_iInter.mp (Set.mem_iInter.mp hR6 i) j
          simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_apply] using h
        have hK_right : K * star K = 1 := mul_eq_one_comm.mp hK_mul
        let k : GL (Fin N) 𝕜 := ⟨K, star K, hK_right, hK_mul⟩
        have hk_mem : k ∈ unitarySubgroup (GL (Fin N) 𝕜) := by
          rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff']
          exact hK_mul
        have hd_pos : ∀ i : Fin N, 0 < d i := fun i ↦ by
          have ht_pos : 0 < gt.2 i :=
            lt_of_lt_of_le (inv_pos.mpr (by positivity)) (hgt2 i trivial).1
          exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hB_pos) ht_pos) (hdb i).1
        have hg_mat : gt.1.1 =
            (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * K := by
          have hu_coe : (u : Matrix (Fin N) (Fin N) 𝕜) = U := rfl
          rw [hu_coe]
          exact Matrix.ext fun i j ↦ by
            have h : gt.1.1 i j =
                ∑ l : Fin N, (∑ m : Fin N, U i m *
                  Matrix.diagonal (fun s ↦ (d s : 𝕜)) m l) * K l j :=
              Set.mem_iInter.mp (Set.mem_iInter.mp hR7 i) j
            simpa only [Matrix.mul_apply] using h
        exact ⟨hgt1, fun i ↦ hgt2 i trivial, u, d, k, hu_mem, hupM, hd_pos, hdrat, hdb, hk_mem,
          hg_mat⟩
      · rintro ⟨hgt1, hgt2, u, d, k, hu, hupM, hd_pos, hdrat, hdb, hk, hg_eq⟩
        have hu_ut := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
        have hk_mat := Matrix.mem_unitaryGroup_iff'.mp
          (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk)
        refine ⟨(gt, ((u : Matrix _ _ 𝕜), d, (k : Matrix _ _ 𝕜))), ⟨⟨⟨hgt1, fun i _ ↦ hgt2 i⟩,
            ⟨fun i _ j _ ↦ ?_, ⟨fun i _ ↦ ⟨(hd_pos i).le, ?_⟩, fun i _ j _ ↦ ?_⟩⟩⟩,
          Set.mem_iInter.mpr hu_ut.apply_diag,
          Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦
            Set.mem_iInter.mpr fun hji ↦ hu_ut.isUpperTriangular hji,
          Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr (hupM i j),
          Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr (hdrat i),
          Set.mem_iInter.mpr hdb,
          Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ ?_,
          Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ ?_⟩, rfl⟩
        · dsimp only
          rw [Metric.mem_closedBall, dist_zero_right]
          rcases lt_trichotomy i j with hij | rfl | hji
          · linarith [hupM i j hij]
          · rw [hu_ut.apply_diag i, norm_one]
            linarith
          · rw [hu_ut.isUpperTriangular hji, norm_zero]
            linarith
        · exact (hdb i).2.trans (mul_le_mul_of_nonneg_left (hgt2 i).2 hB_pos.le)
        · dsimp only
          rw [Metric.mem_closedBall, dist_zero_right]
          have hjj := congrArg (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ RCLike.re (A j j)) hk_mat
          simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.one_apply_eq, RCLike.one_re, map_sum] at hjj
          have hterm : ∀ l : Fin N,
              RCLike.re (star ((k : Matrix (Fin N) (Fin N) 𝕜) l j) *
                (k : Matrix (Fin N) (Fin N) 𝕜) l j) =
                ‖(k : Matrix (Fin N) (Fin N) 𝕜) l j‖ ^ 2 := fun l ↦ by
            rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
          simp_rw [hterm] at hjj
          have hle : ‖(k : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2 ≤ 1 := by
            rw [← hjj]
            exact Finset.single_le_sum
              (f := fun l : Fin N ↦ ‖(k : Matrix (Fin N) (Fin N) 𝕜) l j‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          nlinarith [norm_nonneg ((k : Matrix (Fin N) (Fin N) 𝕜) i j)]
        · have h := congrFun (congrFun hk_mat i) j
          simpa only [Set.mem_ofPred, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_apply] using h
        · have h := congrFun (congrFun hg_eq i) j
          simpa only [Set.mem_ofPred, Matrix.mul_apply] using h
    rw [← himg_eq]
    exact (hTot_cpt.image continuous_fst).isClosed
  · by_cases hN1 : 1 ≤ N
    · have hemp : { gt : Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ) |
          (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
          (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
          ∃ (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜),
            u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
            (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M) ∧
            (∀ i, 0 < d i) ∧
            (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
            k ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
            gt.1.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
              (k : Matrix (Fin N) (Fin N) 𝕜) } = ∅ := by
        ext gt
        simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hgt2, _, d, _, _, _, hd_pos, _, hdb, _, _⟩
        let i₀ : Fin N := ⟨0, hN1⟩
        have ht_pos : 0 < gt.2 i₀ :=
          lt_of_lt_of_le (inv_pos.mpr (by positivity)) (hgt2 i₀).1
        have hle0 : B * gt.2 i₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hB_pos) ht_pos.le
        linarith [hd_pos i₀, (hdb i₀).2]
      rw [hemp]
      exact isClosed_empty
    · have hN0 : N = 0 := by omega
      subst hN0
      have _ : Subsingleton (Matrix.SpecialLinearGroup (Fin 0) 𝕜 × (Fin 0 → ℝ)) :=
        ⟨fun a b ↦ Prod.ext (Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i))
          (funext fun i ↦ Fin.elim0 i)⟩
      exact Set.subsingleton_of_subsingleton.isClosed

private theorem closed_loc_iwasawa {𝕜 : Type*} [RCLike 𝕜] [ProperSpace 𝕜] (N : ℕ)
    (c₀ M B : ℝ) (n : ℕ) :
    IsClosed
      { gt : Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ) |
          (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
          (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
          ∃ (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜),
            u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
            (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M) ∧
            (∀ i, 0 < d i) ∧
            (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
            k ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
            gt.1.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
              (k : Matrix (Fin N) (Fin N) 𝕜) } := by
  by_cases hM_nn : 0 ≤ M
  · exact closed_iwasawa_nonneg N c₀ hM_nn B n
  · by_cases hN2 : 2 ≤ N
    · have hemp : { gt : Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ) |
          (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
          (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
          ∃ (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜),
            u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
            (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M) ∧
            (∀ i, 0 < d i) ∧
            (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
            k ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
            gt.1.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
              (k : Matrix (Fin N) (Fin N) 𝕜) } = ∅ := by
        ext gt
        simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, u, _, _, _, hupM, _, _, _, _, _⟩
        let i₀ : Fin N := ⟨0, by omega⟩
        let i₁ : Fin N := ⟨1, by omega⟩
        have hlt : i₀ < i₁ := by
          change 0 < 1
          omega
        linarith [hupM i₀ i₁ hlt, norm_nonneg ((u : Matrix (Fin N) (Fin N) 𝕜) i₀ i₁),
          not_le.mp hM_nn]
      rw [hemp]
      exact isClosed_empty
    · have hM0 : ∀ {i j : Fin N}, i < j → False := fun {i j} hij ↦ by omega
      have hEq : { gt : Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ) |
          (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
          (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
          ∃ (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜),
            u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
            (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M) ∧
            (∀ i, 0 < d i) ∧
            (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
            k ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
            gt.1.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
              (k : Matrix (Fin N) (Fin N) 𝕜) } =
          { gt : Matrix.SpecialLinearGroup (Fin N) 𝕜 × (Fin N → ℝ) |
          (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
          (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
          ∃ (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜),
            u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
            (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ 0) ∧
            (∀ i, 0 < d i) ∧
            (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
            k ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
            gt.1.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
              (k : Matrix (Fin N) (Fin N) 𝕜) } := by
        ext gt
        simp only [Set.mem_ofPred]
        refine ⟨?_, ?_⟩
        · rintro ⟨h1, h2, u, d, k, hu, _, hd, hdr, hdb, hk, hg⟩
          exact ⟨h1, h2, u, d, k, hu, fun _ _ hij ↦ False.elim (hM0 hij), hd, hdr, hdb, hk, hg⟩
        · rintro ⟨h1, h2, u, d, k, hu, _, hd, hdr, hdb, hk, hg⟩
          exact ⟨h1, h2, u, d, k, hu, fun _ _ hij ↦ False.elim (hM0 hij), hd, hdr, hdb, hk, hg⟩
      rw [hEq]
      exact closed_iwasawa_nonneg N c₀ le_rfl B n

/-- Borel measurability of `BalSiegel F₀ N c₀ M B` in `ArchProd F₀ N`
(`\label{lem:gs-csd-borel}`). -/
theorem measurable_balSiegel (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (c₀ M B : ℝ) :
    MeasurableSet (BalSiegel F₀ N c₀ M B) := by
  let SliceN (n : ℕ) : Set (ArchProd F₀ N × (Fin N → ℝ)) :=
    { xt | (∀ (w : RealPlace F₀) (i j : Fin N), ‖(xt.1.1 w).1 i j‖ ≤ (n : ℝ) + 1) ∧
        (∀ (w : ComplexPlace F₀) (i j : Fin N), ‖(xt.1.2 w).1 i j‖ ≤ (n : ℝ) + 1) ∧
        (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ xt.2 i ∧ xt.2 i ≤ (n : ℝ) + 1) ∧
        (∀ (i : ℕ) (hi : i + 1 < N), c₀ * xt.2 ⟨i + 1, hi⟩ ≤ xt.2 ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        (∏ i : Fin N, xt.2 i = 1) ∧
        (∀ w : RealPlace F₀, ∃ (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (k : GL (Fin N) ℝ),
          u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ ∧
          (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ M) ∧
          (∀ i, 0 < d i) ∧
          (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
          (∀ i, B⁻¹ * xt.2 i ≤ d i ∧ d i ≤ B * xt.2 i) ∧
          k ∈ unitarySubgroup (GL (Fin N) ℝ) ∧
          (xt.1.1 w).1 = (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun i ↦ d i) *
            (k : Matrix (Fin N) (Fin N) ℝ)) ∧
        (∀ w : ComplexPlace F₀, ∃ (u : GL (Fin N) ℂ) (d : Fin N → ℝ) (k : GL (Fin N) ℂ),
          u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ ∧
          (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ M) ∧
          (∀ i, 0 < d i) ∧
          (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
          (∀ i, B⁻¹ * xt.2 i ≤ d i ∧ d i ≤ B * xt.2 i) ∧
          k ∈ unitarySubgroup (GL (Fin N) ℂ) ∧
          (xt.1.2 w).1 = (u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
            (k : Matrix (Fin N) (Fin N) ℂ)) }
  have hSlice_cpt : ∀ n : ℕ, IsCompact (Prod.fst '' SliceN n) := fun n ↦ by
    let BoxX : Set (ArchProd F₀ N) :=
      (Set.univ.pi fun _ : RealPlace F₀ ↦
        { g : Matrix.SpecialLinearGroup (Fin N) ℝ | ∀ i j, ‖g.1 i j‖ ≤ (n : ℝ) + 1 }) ×ˢ
      (Set.univ.pi fun _ : ComplexPlace F₀ ↦
        { g : Matrix.SpecialLinearGroup (Fin N) ℂ | ∀ i j, ‖g.1 i j‖ ≤ (n : ℝ) + 1 })
    let BoxT : Set (Fin N → ℝ) :=
      Set.univ.pi fun _ : Fin N ↦ Set.Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)
    have hBox_cpt : IsCompact (BoxX ×ˢ BoxT) :=
      ((isCompact_univ_pi fun _ ↦ compact_slBox ℝ N ((n : ℝ) + 1)).prod
        (isCompact_univ_pi fun _ ↦ compact_slBox ℂ N ((n : ℝ) + 1))).prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hsub : SliceN n ⊆ BoxX ×ˢ BoxT := fun xt hxt ↦
      ⟨⟨fun w _ ↦ hxt.1 w, fun w _ ↦ hxt.2.1 w⟩, fun i _ ↦ hxt.2.2.1 i⟩
    have hcl : IsClosed (SliceN n) := by
      have hc1 : IsClosed (⋂ (w : RealPlace F₀) (i : Fin N) (j : Fin N),
          { xt : ArchProd F₀ N × (Fin N → ℝ) | ‖(xt.1.1 w).1 i j‖ ≤ (n : ℝ) + 1 }) :=
        isClosed_iInter fun w ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_le (by fun_prop) continuous_const
      have hc2 : IsClosed (⋂ (w : ComplexPlace F₀) (i : Fin N) (j : Fin N),
          { xt : ArchProd F₀ N × (Fin N → ℝ) | ‖(xt.1.2 w).1 i j‖ ≤ (n : ℝ) + 1 }) :=
        isClosed_iInter fun w ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_le (by fun_prop) continuous_const
      have hc3 : IsClosed (⋂ i : Fin N,
          { xt : ArchProd F₀ N × (Fin N → ℝ) | ((n : ℝ) + 1)⁻¹ ≤ xt.2 i } ∩
            { xt : ArchProd F₀ N × (Fin N → ℝ) | xt.2 i ≤ (n : ℝ) + 1 }) :=
        isClosed_iInter fun i ↦
          (isClosed_le continuous_const (by fun_prop)).inter
            (isClosed_le (by fun_prop) continuous_const)
      have hc4 : IsClosed (⋂ (i : ℕ) (hi : i + 1 < N),
          { xt : ArchProd F₀ N × (Fin N → ℝ) |
            c₀ * xt.2 ⟨i + 1, hi⟩ ≤ xt.2 ⟨i, Nat.lt_of_succ_lt hi⟩ }) :=
        isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦
          isClosed_le (by fun_prop) (by fun_prop)
      have hc5 : IsClosed { xt : ArchProd F₀ N × (Fin N → ℝ) | ∏ i : Fin N, xt.2 i = 1 } :=
        isClosed_eq (by fun_prop) continuous_const
      have hcR : ∀ w : RealPlace F₀, IsClosed
          ((fun xt : ArchProd F₀ N × (Fin N → ℝ) ↦ (xt.1.1 w, xt.2)) ⁻¹'
            { gt : Matrix.SpecialLinearGroup (Fin N) ℝ × (Fin N → ℝ) |
              (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
              (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
              ∃ (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (k : GL (Fin N) ℝ),
                u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ ∧
                (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ M) ∧
                (∀ i, 0 < d i) ∧
                (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
                (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
                k ∈ unitarySubgroup (GL (Fin N) ℝ) ∧
                gt.1.1 = (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun i ↦ d i) *
                  (k : Matrix (Fin N) (Fin N) ℝ) }) := fun w ↦
        (closed_loc_iwasawa (𝕜 := ℝ) N c₀ M B n).preimage (by fun_prop)
      have hcC : ∀ w : ComplexPlace F₀, IsClosed
          ((fun xt : ArchProd F₀ N × (Fin N → ℝ) ↦ (xt.1.2 w, xt.2)) ⁻¹'
            { gt : Matrix.SpecialLinearGroup (Fin N) ℂ × (Fin N → ℝ) |
              (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
              (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
              ∃ (u : GL (Fin N) ℂ) (d : Fin N → ℝ) (k : GL (Fin N) ℂ),
                u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ ∧
                (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ M) ∧
                (∀ i, 0 < d i) ∧
                (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
                (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
                k ∈ unitarySubgroup (GL (Fin N) ℂ) ∧
                gt.1.1 = (u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
                  (k : Matrix (Fin N) (Fin N) ℂ) }) := fun w ↦
        (closed_loc_iwasawa (𝕜 := ℂ) N c₀ M B n).preimage (by fun_prop)
      have hEq_s : SliceN n =
          (⋂ (w : RealPlace F₀) (i : Fin N) (j : Fin N),
            { xt | ‖(xt.1.1 w).1 i j‖ ≤ (n : ℝ) + 1 }) ∩
          ((⋂ (w : ComplexPlace F₀) (i : Fin N) (j : Fin N),
            { xt | ‖(xt.1.2 w).1 i j‖ ≤ (n : ℝ) + 1 }) ∩
          ((⋂ i : Fin N,
            { xt | ((n : ℝ) + 1)⁻¹ ≤ xt.2 i } ∩ { xt | xt.2 i ≤ (n : ℝ) + 1 }) ∩
          ((⋂ (i : ℕ) (hi : i + 1 < N),
            { xt | c₀ * xt.2 ⟨i + 1, hi⟩ ≤ xt.2 ⟨i, Nat.lt_of_succ_lt hi⟩ }) ∩
          ({ xt | ∏ i : Fin N, xt.2 i = 1 } ∩
          ((⋂ w : RealPlace F₀, (fun xt : ArchProd F₀ N × (Fin N → ℝ) ↦ (xt.1.1 w, xt.2)) ⁻¹'
              { gt : Matrix.SpecialLinearGroup (Fin N) ℝ × (Fin N → ℝ) |
                (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
                (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
                ∃ (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (k : GL (Fin N) ℝ),
                  u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ ∧
                  (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ M) ∧
                  (∀ i, 0 < d i) ∧
                  (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
                  (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
                  k ∈ unitarySubgroup (GL (Fin N) ℝ) ∧
                  gt.1.1 = (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun i ↦ d i) *
                    (k : Matrix (Fin N) (Fin N) ℝ) }) ∩
           (⋂ w : ComplexPlace F₀, (fun xt : ArchProd F₀ N × (Fin N → ℝ) ↦ (xt.1.2 w, xt.2)) ⁻¹'
              { gt : Matrix.SpecialLinearGroup (Fin N) ℂ × (Fin N → ℝ) |
                (∀ i j : Fin N, ‖gt.1.1 i j‖ ≤ (n : ℝ) + 1) ∧
                (∀ i : Fin N, ((n : ℝ) + 1)⁻¹ ≤ gt.2 i ∧ gt.2 i ≤ (n : ℝ) + 1) ∧
                ∃ (u : GL (Fin N) ℂ) (d : Fin N → ℝ) (k : GL (Fin N) ℂ),
                  u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ ∧
                  (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ M) ∧
                  (∀ i, 0 < d i) ∧
                  (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
                  (∀ i, B⁻¹ * gt.2 i ≤ d i ∧ d i ≤ B * gt.2 i) ∧
                  k ∈ unitarySubgroup (GL (Fin N) ℂ) ∧
                  gt.1.1 = (u : Matrix (Fin N) (Fin N) ℂ) *
                    Matrix.diagonal (fun i ↦ (d i : ℂ)) *
                    (k : Matrix (Fin N) (Fin N) ℂ) })))))) := by
        ext xt
        simp only [SliceN, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
        refine ⟨fun ⟨h1, h2, h3, h4, h5, hR, hC⟩ ↦
            ⟨h1, h2, h3, h4, h5, fun w ↦ ⟨h1 w, h3, hR w⟩, fun w ↦ ⟨h2 w, h3, hC w⟩⟩,
          fun ⟨h1, h2, h3, h4, h5, hR, hC⟩ ↦
            ⟨h1, h2, h3, h4, h5, fun w ↦ (hR w).2.2, fun w ↦ (hC w).2.2⟩⟩
      rw [hEq_s]
      exact hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter
        ((isClosed_iInter hcR).inter (isClosed_iInter hcC))))))
    exact (hBox_cpt.of_isClosed_subset hcl hsub).image continuous_fst
  have hUnion : BalSiegel F₀ N c₀ M B = ⋃ n : ℕ, Prod.fst '' SliceN n := by
    ext x
    rw [Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht_pos, ht_rat, ht_prod, hsR, hsC⟩
      let Bnd : ℝ :=
        (∑ w : RealPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.1 w).1 i j‖) +
        (∑ w : ComplexPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.2 w).1 i j‖) +
        ∑ i : Fin N, (t i + (t i)⁻¹)
      obtain ⟨n, hn⟩ := exists_nat_gt Bnd
      have hBnd_le : Bnd ≤ (n : ℝ) + 1 := by linarith
      have hn_pos : 0 < (n : ℝ) + 1 := by positivity
      have hnn_R : 0 ≤ ∑ w : RealPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.1 w).1 i j‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          norm_nonneg _
      have hnn_C : 0 ≤ ∑ w : ComplexPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.2 w).1 i j‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          norm_nonneg _
      have hnn_T : 0 ≤ ∑ i : Fin N, (t i + (t i)⁻¹) :=
        Finset.sum_nonneg fun i _ ↦ add_nonneg (ht_pos i).le (inv_pos.mpr (ht_pos i)).le
      refine ⟨n, (x, t), ⟨fun w i j ↦ ?_, fun w i j ↦ ?_, fun i ↦ ⟨?_, ?_⟩,
        ht_rat, ht_prod, hsR, hsC⟩, rfl⟩
      · have h1 := Finset.single_le_sum (f := fun q : Fin N ↦ ‖(x.1 w).1 i q‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
        have h2 := h1.trans (Finset.single_le_sum
          (f := fun p : Fin N ↦ ∑ q : Fin N, ‖(x.1 w).1 p q‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
        have h3 := h2.trans (Finset.single_le_sum
          (f := fun v : RealPlace F₀ ↦ ∑ p : Fin N, ∑ q : Fin N, ‖(x.1 v).1 p q‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ w))
        dsimp only [Bnd] at hBnd_le
        linarith
      · have h1 := Finset.single_le_sum (f := fun q : Fin N ↦ ‖(x.2 w).1 i q‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
        have h2 := h1.trans (Finset.single_le_sum
          (f := fun p : Fin N ↦ ∑ q : Fin N, ‖(x.2 w).1 p q‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
        have h3 := h2.trans (Finset.single_le_sum
          (f := fun v : ComplexPlace F₀ ↦ ∑ p : Fin N, ∑ q : Fin N, ‖(x.2 v).1 p q‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ w))
        dsimp only [Bnd] at hBnd_le
        linarith
      · have ht_inv_le : (t i)⁻¹ ≤ (n : ℝ) + 1 := by
          have hs := Finset.single_le_sum (f := fun l : Fin N ↦ t l + (t l)⁻¹)
            (fun l _ ↦ add_nonneg (ht_pos l).le (inv_pos.mpr (ht_pos l)).le) (Finset.mem_univ i)
          dsimp only [Bnd] at hBnd_le
          linarith [ht_pos i]
        have hm := mul_le_mul_of_nonneg_left ht_inv_le (ht_pos i).le
        rw [mul_inv_cancel₀ (ht_pos i).ne'] at hm
        exact (inv_le_iff_one_le_mul₀ hn_pos).mpr hm
      · have hs := Finset.single_le_sum (f := fun l : Fin N ↦ t l + (t l)⁻¹)
          (fun l _ ↦ add_nonneg (ht_pos l).le (inv_pos.mpr (ht_pos l)).le) (Finset.mem_univ i)
        dsimp only [Bnd] at hBnd_le
        linarith [inv_pos.mpr (ht_pos i)]
    · rintro ⟨n, ⟨_, t⟩, ⟨_, _, ht_box, ht_rat, ht_prod, hsR, hsC⟩, rfl⟩
      exact ⟨t, fun i ↦ lt_of_lt_of_le (inv_pos.mpr (by positivity)) (ht_box i).1,
        ht_rat, ht_prod, hsR, hsC⟩
  rw [hUnion]
  exact MeasurableSet.iUnion fun n ↦ (hSlice_cpt n).isClosed.measurableSet

private theorem countable_cong (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) :
    Countable (congElem F₀ N) := by
  have _ : Countable F₀ :=
    Function.Injective.countable (Module.Basis.ofVectorSpace ℚ F₀).equivFun.injective
  have _ : Countable (𝓞 F₀) :=
    Function.Injective.countable (IsFractionRing.injective (𝓞 F₀) F₀)
  have _ : Countable (Matrix (Fin N) (Fin N) (𝓞 F₀)) :=
    Function.Injective.countable
      (f := fun (A : Matrix (Fin N) (Fin N) (𝓞 F₀)) (i j : Fin N) ↦ A i j)
      fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j
  have _ : Countable (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) := Subtype.countable
  have _ : Countable (elemSubgroup N (𝓞 F₀)) := Subtype.countable
  exact Subtype.countable

/-- **Pointwise Borel Fundamental Domain for `congElem F₀ N`**: there exists a Borel set `ℱ₀ ⊆
ArchProd F₀ N` meeting every left `congElem F₀ N`-orbit in a unique point
(`\label{lem:gs-csd-borel}`). -/
theorem exists_borel_fund (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)] :
    ∃ ℱ₀ : Set (ArchProd F₀ N), MeasurableSet ℱ₀ ∧
      ∀ x : ArchProd F₀ N, ∃! γ : congElem F₀ N, congEmbed F₀ N γ * x ∈ ℱ₀ := by
  classical
  have _ : Countable (congElem F₀ N) := countable_cong F₀ N
  obtain ⟨U₁, hU₁_open, h1_U₁, hU₁_triv⟩ := discrete_cong F₀ N
  let mulInv (p : ArchProd F₀ N × ArchProd F₀ N) : ArchProd F₀ N := p.1 * p.2⁻¹
  have hcont_mi : Continuous mulInv := by
    dsimp only [mulInv]
    fun_prop
  have hmem_pre : ((1 : ArchProd F₀ N), (1 : ArchProd F₀ N)) ∈ mulInv ⁻¹' U₁ := by
    change (1 : ArchProd F₀ N) * (1 : ArchProd F₀ N)⁻¹ ∈ U₁
    simpa using h1_U₁
  rcases isOpen_prod_iff.mp (hU₁_open.preimage hcont_mi) 1 1 hmem_pre with
    ⟨A, B, hA_open, hB_open, h1A, h1B, hAB⟩
  let AB : Set (ArchProd F₀ N) := A ∩ B
  have hAB_open : IsOpen AB := hA_open.inter hB_open
  let V₀ : Set (ArchProd F₀ N) := AB ∩ (fun x : ArchProd F₀ N ↦ x⁻¹) ⁻¹' AB
  have hV₀_open : IsOpen V₀ := hAB_open.inter (hAB_open.preimage continuous_inv)
  have h1_V₀ : (1 : ArchProd F₀ N) ∈ V₀ :=
    ⟨⟨h1A, h1B⟩, by simpa only [Set.mem_preimage, inv_one] using ⟨h1A, h1B⟩⟩
  have hV₀_symm : ∀ v ∈ V₀, v⁻¹ ∈ V₀ := fun v ⟨hv1, hv2⟩ ↦
    ⟨hv2, by simpa only [Set.mem_preimage, inv_inv] using hv1⟩
  have hV₀_diff : ∀ u ∈ V₀, ∀ v ∈ V₀, u * v⁻¹ ∈ U₁ := fun u hu v hv ↦ by
    have hmem : (u, v) ∈ mulInv ⁻¹' U₁ := hAB ⟨hu.1.1, hv.1.2⟩
    exact hmem
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (ArchProd F₀ N)
  have hD_ne : D.Nonempty := hD_dense.nonempty
  obtain ⟨dSeq, hd_range⟩ := hD_count.exists_eq_range hD_ne
  have hd_dense : DenseRange dSeq := by
    rwa [DenseRange, ← hd_range]
  let W (n : ℕ) : Set (ArchProd F₀ N) := (Homeomorph.mulRight (dSeq n)) '' V₀
  have hW_open : ∀ n : ℕ, IsOpen (W n) :=
    fun n ↦ (Homeomorph.mulRight (dSeq n)).isOpenMap V₀ hV₀_open
  have hW_cover : ∀ x : ArchProd F₀ N, ∃ n : ℕ, x ∈ W n := fun x ↦ by
    let U_x : Set (ArchProd F₀ N) := (Homeomorph.mulRight x) '' V₀
    have hUx_open : IsOpen U_x := (Homeomorph.mulRight x).isOpenMap V₀ hV₀_open
    have hUx_ne : U_x.Nonempty := ⟨1 * x, ⟨1, h1_V₀, rfl⟩⟩
    obtain ⟨n, hn⟩ := hd_dense.exists_mem_open hUx_open hUx_ne
    rcases hn with ⟨v, hv, hvx⟩
    refine ⟨n, v⁻¹, hV₀_symm v hv, ?_⟩
    change v⁻¹ * dSeq n = x
    have hvx' : v * x = dSeq n := hvx
    rw [← hvx']
    group
  have hW_disj : ∀ (n : ℕ) {x : ArchProd F₀ N} {γ : congElem F₀ N},
      x ∈ W n → congEmbed F₀ N γ * x ∈ W n → γ = 1 := by
    intro n x γ ⟨v₁, hv₁, hx₁⟩ ⟨v₂, hv₂, hx₂⟩
    change v₁ * dSeq n = x at hx₁
    change v₂ * dSeq n = congEmbed F₀ N γ * x at hx₂
    have hmul_eq : (congEmbed F₀ N γ * v₁) * dSeq n = v₂ * dSeq n := by
      rw [mul_assoc, hx₁, hx₂]
    have hv_eq : congEmbed F₀ N γ * v₁ = v₂ := mul_right_cancel hmul_eq
    have hγ_eq : congEmbed F₀ N γ = v₂ * v₁⁻¹ := by
      rw [← hv_eq]
      group
    exact hU₁_triv γ (hγ_eq ▸ hV₀_diff v₂ hv₂ v₁ hv₁)
  let Orb (n : ℕ) : Set (ArchProd F₀ N) :=
    ⋃ γ : congElem F₀ N, (Homeomorph.mulLeft (congEmbed F₀ N γ)) '' W n
  have hOrb_meas : ∀ n : ℕ, MeasurableSet (Orb n) := fun n ↦
    MeasurableSet.iUnion fun γ ↦
      ((Homeomorph.mulLeft (congEmbed F₀ N γ)).isOpenMap (W n) (hW_open n)).measurableSet
  have hOrb_inv : ∀ (n : ℕ) (δ : congElem F₀ N) (x : ArchProd F₀ N),
      congEmbed F₀ N δ * x ∈ Orb n ↔ x ∈ Orb n := fun n δ x ↦ by
    simp only [Orb, Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨γ, y, hyW, hy_eq⟩
      refine ⟨δ⁻¹ * γ, y, hyW, ?_⟩
      change congEmbed F₀ N (δ⁻¹ * γ) * y = x
      have hy_eq' : congEmbed F₀ N γ * y = congEmbed F₀ N δ * x := hy_eq
      have h1 := congrArg (fun z ↦ (congEmbed F₀ N δ)⁻¹ * z) hy_eq'
      rw [map_mul, map_inv]
      simpa only [mul_assoc, inv_mul_cancel_left] using h1
    · rintro ⟨γ, y, hyW, rfl⟩
      refine ⟨δ * γ, y, hyW, ?_⟩
      change congEmbed F₀ N (δ * γ) * y = congEmbed F₀ N δ * (congEmbed F₀ N γ * y)
      rw [map_mul, mul_assoc]
  let Piece (n : ℕ) : Set (ArchProd F₀ N) := W n \ ⋃ m ∈ Finset.range n, Orb m
  let ℱ₀ : Set (ArchProd F₀ N) := ⋃ n : ℕ, Piece n
  have hℱ₀_meas : MeasurableSet ℱ₀ :=
    MeasurableSet.iUnion fun n ↦ (hW_open n).measurableSet.diff
      (Finset.measurableSet_biUnion (Finset.range n) fun m _ ↦ hOrb_meas m)
  refine ⟨ℱ₀, hℱ₀_meas, fun x ↦ ?_⟩
  have hex_orb : ∃ n : ℕ, x ∈ Orb n := by
    obtain ⟨n, hn⟩ := hW_cover x
    exact ⟨n, Set.mem_iUnion.mpr ⟨1, x, hn, by simp⟩⟩
  let n₀ : ℕ := Nat.find hex_orb
  obtain ⟨δ, y₀, hy₀_W, hy₀_eq⟩ := Set.mem_iUnion.mp (Nat.find_spec hex_orb)
  have hx_eq : congEmbed F₀ N δ⁻¹ * x = y₀ := by
    have hy₀_eq' : congEmbed F₀ N δ * y₀ = x := hy₀_eq
    rw [← hy₀_eq', map_inv]
    group
  have hmem_n₀ : congEmbed F₀ N δ⁻¹ * x ∈ Piece n₀ := by
    refine ⟨hx_eq.symm ▸ hy₀_W, ?_⟩
    rw [Set.mem_iUnion₂]
    rintro ⟨m, hm_range, hm_orb⟩
    have hm_lt : m < n₀ := Finset.mem_range.mp hm_range
    exact Nat.find_min hex_orb hm_lt ((hOrb_inv m δ⁻¹ x).mp hm_orb)
  refine ⟨δ⁻¹, Set.mem_iUnion.mpr ⟨n₀, hmem_n₀⟩, fun γ hγ ↦ ?_⟩
  rcases Set.mem_iUnion.mp hγ with ⟨n₁, hγ_W, hγ_not⟩
  have hn_eq : n₁ = n₀ := by
    rcases lt_trichotomy n₁ n₀ with hlt | rfl | hgt
    · exfalso
      have hx_orb₁ : x ∈ Orb n₁ :=
        (hOrb_inv n₁ γ x).mp (Set.mem_iUnion.mpr ⟨1, congEmbed F₀ N γ * x, hγ_W, by simp⟩)
      exact Nat.find_min hex_orb hlt hx_orb₁
    · rfl
    · exfalso
      have hx_orb₀ : congEmbed F₀ N γ * x ∈ Orb n₀ :=
        (hOrb_inv n₀ γ x).mpr (Nat.find_spec hex_orb)
      exact hγ_not (Set.mem_iUnion₂.mpr ⟨n₀, Finset.mem_range.mpr hgt, hx_orb₀⟩)
  subst hn_eq
  have hrel : congEmbed F₀ N (γ * δ) * (congEmbed F₀ N δ⁻¹ * x) = congEmbed F₀ N γ * x := by
    rw [map_mul, map_inv]
    group
  have hprod1 : γ * δ = 1 := hW_disj n₀ (hx_eq.symm ▸ hy₀_W) (hrel.symm ▸ hγ_W)
  exact eq_inv_of_mul_eq_one_left hprod1

/-! ### 2. Congruence-Refined Cusp Coverings and Fourth-Moment Integrability (`12 ≤ N`) -/

/-- Congruence-refined balanced cusp covering and strict Borel fundamental domain for
`congElem F₀ N` on `ArchProd F₀ N` (`\label{def:gs-csd-cover}`). -/
structure CongCover (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) where
  /-- Number of congruence-refined rational cusps. -/
  numCusps : ℕ
  /-- Consecutive diagonal ratio bound `c₀ > 0`. -/
  ratioParam : ℝ
  /-- Upper-unitriangular entry bound `M ≥ 0`. -/
  unipParam : ℝ
  /-- Cross-place diagonal balancing factor `B ≥ 1`. -/
  balParam : ℝ
  /-- Positivity `0 < ratioParam`. -/
  posRatio : 0 < ratioParam
  /-- Nonnegativity `0 ≤ unipParam`. -/
  nonnegUnip : 0 ≤ unipParam
  /-- Lower bound `1 ≤ balParam`. -/
  oneLeBal : 1 ≤ balParam
  /-- Rational cusp representatives in `GL_N(F₀)`. -/
  ratMat : Fin numCusps → GL (Fin N) F₀
  /-- Determinant-`1` archimedean cusp shifts in `ArchProd F₀ N`. -/
  archMat : Fin numCusps → ArchProd F₀ N
  /-- Nonzero denominator clearers in `𝓞 F₀` for `ratMat a` and `(ratMat a)⁻¹`. -/
  denom : Fin numCusps → 𝓞 F₀
  /-- Nonvanishing `denom a ≠ 0`. -/
  denomNe : ∀ a : Fin numCusps, denom a ≠ 0
  /-- Entrywise integrality of `denom a • ratMat a` and `denom a • (ratMat a)⁻¹`. -/
  denomClear : ∀ (a : Fin numCusps) (i j : Fin N),
    (∃ p : 𝓞 F₀,
      algebraMap (𝓞 F₀) F₀ (denom a) * (ratMat a : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ p) ∧
    (∃ q : 𝓞 F₀,
      algebraMap (𝓞 F₀) F₀ (denom a) *
        (((ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ q)
  /-- Positive natural-number denominator clearers `natDenom a ≥ 1`. -/
  natDenom : Fin numCusps → ℕ
  /-- Positivity `0 < natDenom a`. -/
  natPos : ∀ a : Fin numCusps, 0 < natDenom a
  /-- Entrywise integrality of `(natDenom a) • ratMat a` and `(natDenom a) • (ratMat a)⁻¹`. -/
  natClear : ∀ (a : Fin numCusps) (i j : Fin N),
    (∃ p : 𝓞 F₀,
      (natDenom a : F₀) * (ratMat a : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ p) ∧
    (∃ q : 𝓞 F₀,
      (natDenom a : F₀) *
        (((ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ q)
  /-- Local diagonal scaling factors at real places. -/
  realScale : Fin numCusps → RealPlace F₀ → Fin N → ℝˣ
  /-- Local diagonal scaling factors at complex places. -/
  cpxScale : Fin numCusps → ComplexPlace F₀ → Fin N → ℂˣ
  /-- Unit modulus of real scaling ratios. -/
  realUnit : ∀ (a : Fin numCusps) (w : RealPlace F₀) (i j : Fin N),
    |(realScale a w i : ℝ) * ((realScale a w j)⁻¹ : ℝ)| = 1
  /-- Constancy of complex scaling factors across indices. -/
  cpxSame : ∀ (a : Fin numCusps) (w : ComplexPlace F₀) (i j : Fin N),
    cpxScale a w i = cpxScale a w j
  /-- Exact entrywise relation between `archMat` and `ratMat` at real places. -/
  realEntry : ∀ (a b : Fin numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (w : RealPlace F₀) (i j : Fin N),
    ((archMat b * archEmbed F₀ N γ * (archMat a)⁻¹).1 w).1 i j =
      (realScale b w i : ℝ) *
        realFieldHom w (((ratMat b *
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
            (ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) *
        ((realScale a w j)⁻¹ : ℝ)
  /-- Exact entrywise relation between `archMat` and `ratMat` at complex places. -/
  cpxEntry : ∀ (a b : Fin numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (w : ComplexPlace F₀) (i j : Fin N),
    ((archMat b * archEmbed F₀ N γ * (archMat a)⁻¹).2 w).1 i j =
      (cpxScale b w i : ℂ) *
        cpxFieldHom w (((ratMat b *
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
            (ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) *
        ((cpxScale a w j)⁻¹ : ℂ)
  /-- Global `SL_N(𝓞 F₀)` covering into `BalSiegel`. -/
  cover : ∀ x : ArchProd F₀ N,
    ∃ (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (a : Fin numCusps),
      archMat a * (archEmbed F₀ N γ * x) ∈ BalSiegel F₀ N ratioParam unipParam balParam
  /-- Borel fundamental domain for `congElem F₀ N` inside the union of balanced Siegel cusps. -/
  fundDom : Set (ArchProd F₀ N)
  /-- Borel measurability of `fundDom`. -/
  measFund : @MeasurableSet (ArchProd F₀ N) (borel (ArchProd F₀ N)) fundDom
  /-- Strict pointwise orbit existence and uniqueness on `ArchProd F₀ N`. -/
  orbitUnique : ∀ x : ArchProd F₀ N, ∃! γ : congElem F₀ N, congEmbed F₀ N γ * x ∈ fundDom
  /-- Measurable cusp-region assignment on `ArchProd F₀ N`. -/
  cuspIdx : ArchProd F₀ N → Fin numCusps
  /-- Borel measurability of every cusp slice of `fundDom`. -/
  measSlice : ∀ a : Fin numCusps,
    @MeasurableSet (ArchProd F₀ N) (borel (ArchProd F₀ N)) { q ∈ fundDom | cuspIdx q = a }
  /-- Every point `q ∈ fundDom` maps into `BalSiegel` under `archMat (cuspIdx q)`. -/
  fundSiegel : ∀ q ∈ fundDom,
    archMat (cuspIdx q) * q ∈ BalSiegel F₀ N ratioParam unipParam balParam

/-- Underlying `CuspCover F₀ N` of a `CongCover F₀ N` (`\label{def:gs-csd-cover}`). -/
@[expose]
def asCusp {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) : CuspCover F₀ N where
  numCusps := C.numCusps
  ratioParam := C.ratioParam
  unipParam := C.unipParam
  balParam := C.balParam
  posRatio := C.posRatio
  nonnegUnip := C.nonnegUnip
  oneLeBal := C.oneLeBal
  ratMat := C.ratMat
  archMat := C.archMat
  denom := C.denom
  denomNe := C.denomNe
  denomClear := C.denomClear
  realScale := C.realScale
  cpxScale := C.cpxScale
  realUnit := C.realUnit
  cpxSame := C.cpxSame
  realEntry := C.realEntry
  cpxEntry := C.cpxEntry
  cover := C.cover

/-- Equality of `ratioParam` on `asCusp` (`\label{def:gs-csd-cover}`). -/
@[scoped simp]
theorem asCusp_ratio {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) :
    (asCusp C).ratioParam = C.ratioParam :=
  rfl

/-- **Existence of Congruence-Refined Cusp Coverings and Fundamental Domains (`5 ≤ N`)**
(`\label{thm:gs-csd-main}`). -/
theorem exists_cong_cover (F₀ : Type*) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N) :
    Nonempty (CongCover F₀ N) := by
  classical
  let _ : MeasurableSpace (ArchProd F₀ N) := borel (ArchProd F₀ N)
  have _ : BorelSpace (ArchProd F₀ N) := ⟨rfl⟩
  have hN1 : 1 ≤ N := by omega
  let C₀ := cuspCover F₀ hN1
  let H_sl : Subgroup (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :=
    pureCongThree F₀ N ⊓ elemSubgroup N (𝓞 F₀)
  have _ : H_sl.FiniteIndex := (finite_index_cong F₀ hN).1
  have _ : Finite (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ H_sl) :=
    Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ H_sl) := Fintype.ofFinite _
  let kIdx : ℕ := Fintype.card (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ H_sl)
  let eqvCoset : Fin kIdx ≃ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ H_sl) :=
    (Fintype.equivFin _).symm
  let cosetRep (c : Fin kIdx) : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) :=
    Quotient.out (eqvCoset c)
  let rNew : ℕ := C₀.numCusps * kIdx
  let eqvCusp : Fin rNew ≃ Fin C₀.numCusps × Fin kIdx := finProdFinEquiv.symm
  obtain ⟨_, a_init, _⟩ := C₀.cover 1
  have hk_pos : 0 < kIdx := Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk 1⟩
  have hr_pos : 0 < rNew := Nat.mul_pos (Nat.zero_lt_of_lt a_init.isLt) hk_pos
  let ratNew (a : Fin rNew) : GL (Fin N) F₀ :=
    C₀.ratMat (eqvCusp a).1 *
      Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (cosetRep (eqvCusp a).2).toGL
  let archNew (a : Fin rNew) : ArchProd F₀ N :=
    C₀.archMat (eqvCusp a).1 * archEmbed F₀ N (cosetRep (eqvCusp a).2)
  let denomNew (a : Fin rNew) : 𝓞 F₀ := C₀.denom (eqvCusp a).1
  have hdenom_clear : ∀ (a : Fin rNew) (i j : Fin N),
      (∃ p : 𝓞 F₀, algebraMap (𝓞 F₀) F₀ (denomNew a) *
        (ratNew a : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, algebraMap (𝓞 F₀) F₀ (denomNew a) *
        (((ratNew a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ q) := by
    intro a i j
    set a₀ := (eqvCusp a).1
    set ρ := cosetRep (eqvCusp a).2
    choose P hP using fun p q : Fin N ↦ (C₀.denomClear a₀ p q).1
    choose Q hQ using fun p q : Fin N ↦ (C₀.denomClear a₀ p q).2
    refine ⟨⟨∑ l : Fin N, P i l * ρ.1 l j, ?_⟩, ⟨∑ l : Fin N, (ρ⁻¹).1 i l * Q l j, ?_⟩⟩
    · symm
      rw [map_sum]
      have hrat_eq : (ratNew a : Matrix (Fin N) (Fin N) F₀) =
          (C₀.ratMat a₀ : Matrix (Fin N) (Fin N) F₀) *
            ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) ρ.toGL :
              GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) := by
        dsimp only [ratNew, a₀, ρ]
        rfl
      rw [hrat_eq, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hρ : ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) ρ.toGL : GL (Fin N) F₀) :
          Matrix (Fin N) (Fin N) F₀) l j = algebraMap (𝓞 F₀) F₀ (ρ.1 l j) := rfl
      rw [map_mul, ← hP i l, hρ]
      ring
    · symm
      rw [map_sum]
      have hinv : (ratNew a)⁻¹ =
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (ρ⁻¹).toGL * (C₀.ratMat a₀)⁻¹ := by
        dsimp only [ratNew, a₀, ρ]
        rw [map_inv, map_inv]
        group
      rw [hinv, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hρi : ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (ρ⁻¹).toGL : GL _ F₀) :
          Matrix (Fin N) (Fin N) F₀) i l = algebraMap (𝓞 F₀) F₀ ((ρ⁻¹).1 i l) := rfl
      rw [map_mul, ← hQ l j, hρi]
      ring
  have hnat_ex : ∀ a : Fin rNew,
      ∃ (d : ℕ) (c : 𝓞 F₀), 0 < d ∧ denomNew a * c = (d : 𝓞 F₀) :=
    fun a ↦ clear_nat_denom (C₀.denomNe (eqvCusp a).1)
  choose natDen natCof hnat_pos hnat_eq using hnat_ex
  have hnat_clear : ∀ (a : Fin rNew) (i j : Fin N),
      (∃ p : 𝓞 F₀, (natDen a : F₀) * (ratNew a : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (natDen a : F₀) *
        (((ratNew a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ q) := by
    intro a i j
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hdenom_clear a i j
    have hd_cast : (natDen a : F₀) =
        algebraMap (𝓞 F₀) F₀ (natCof a) * algebraMap (𝓞 F₀) F₀ (denomNew a) := by
      have hm := congrArg (algebraMap (𝓞 F₀) F₀) (hnat_eq a)
      rw [map_mul, map_natCast] at hm
      exact hm.symm.trans (mul_comm _ _)
    exact ⟨⟨natCof a * p, by rw [hd_cast, mul_assoc, hp, ← map_mul]⟩,
      ⟨natCof a * q, by rw [hd_cast, mul_assoc, hq, ← map_mul]⟩⟩
  have hcong_cover : ∀ x : ArchProd F₀ N,
      ∃ (γ : congElem F₀ N) (a : Fin rNew),
        archNew a * (congEmbed F₀ N γ * x) ∈
          BalSiegel F₀ N C₀.ratioParam C₀.unipParam C₀.balParam := by
    intro x
    obtain ⟨γ₀, a₀, hs₀⟩ := C₀.cover x
    let qCos := QuotientGroup.mk (s := H_sl) γ₀
    let c : Fin kIdx := eqvCoset.symm qCos
    have hcos_eq : QuotientGroup.mk (s := H_sl) (cosetRep c) = qCos := by
      dsimp only [cosetRep, c]
      rw [Equiv.apply_symm_apply]
      exact Quotient.out_eq qCos
    have hmem_H : (cosetRep c)⁻¹ * γ₀ ∈ H_sl := QuotientGroup.eq.mp hcos_eq
    let γ_c : congElem F₀ N := ⟨⟨(cosetRep c)⁻¹ * γ₀, hmem_H.2⟩, hmem_H.1⟩
    let a : Fin rNew := eqvCusp.symm (a₀, c)
    refine ⟨γ_c, a, ?_⟩
    have ha_eq : eqvCusp a = (a₀, c) := eqvCusp.apply_symm_apply (a₀, c)
    have hprod_eq : archNew a * (congEmbed F₀ N γ_c * x) =
        C₀.archMat a₀ * (archEmbed F₀ N γ₀ * x) := by
      dsimp only [archNew, congEmbed_apply, γ_c]
      rw [ha_eq]
      dsimp only
      rw [mul_assoc (C₀.archMat a₀), ← mul_assoc (archEmbed F₀ N (cosetRep c)), ← map_mul]
      have hmul_sl : cosetRep c * ((cosetRep c)⁻¹ * γ₀) = γ₀ := mul_inv_cancel_left _ _
      rw [hmul_sl]
    rwa [hprod_eq]
  have hmeas_bal : MeasurableSet (BalSiegel F₀ N C₀.ratioParam C₀.unipParam C₀.balParam) :=
    measurable_balSiegel F₀ N C₀.ratioParam C₀.unipParam C₀.balParam
  let Scusp (a : Fin rNew) : Set (ArchProd F₀ N) :=
    (fun q : ArchProd F₀ N ↦ archNew a * q) ⁻¹'
      BalSiegel F₀ N C₀.ratioParam C₀.unipParam C₀.balParam
  have hScusp_meas : ∀ a : Fin rNew, MeasurableSet (Scusp a) := fun a ↦
    hmeas_bal.preimage
      (show Continuous fun q : ArchProd F₀ N ↦ archNew a * q by fun_prop).measurable
  let Sunion : Set (ArchProd F₀ N) := ⋃ a : Fin rNew, Scusp a
  have hSunion_meas : MeasurableSet Sunion := MeasurableSet.iUnion hScusp_meas
  obtain ⟨ℱ₀, hℱ₀_meas, hℱ₀_uniq⟩ := exists_borel_fund F₀ N
  have _ : Countable (congElem F₀ N) := countable_cong F₀ N
  have hΓ_count : (Set.univ : Set (congElem F₀ N)).Countable := Set.to_countable Set.univ
  obtain ⟨enumCong, henum_range⟩ := hΓ_count.exists_eq_range ⟨1, trivial⟩
  have henum_surj : Function.Surjective enumCong := fun γ ↦ by
    have hmem : γ ∈ Set.range enumCong := henum_range ▸ trivial
    exact hmem
  let Hit (k : ℕ) : Set (ArchProd F₀ N) :=
    ℱ₀ ∩ (fun x : ArchProd F₀ N ↦ congEmbed F₀ N (enumCong k) * x) ⁻¹' Sunion
  have hHit_meas : ∀ k : ℕ, MeasurableSet (Hit k) := fun k ↦
    hℱ₀_meas.inter
      (hSunion_meas.preimage
        (show Continuous fun x : ArchProd F₀ N ↦ congEmbed F₀ N (enumCong k) * x by
          fun_prop).measurable)
  let Slice₀ (k : ℕ) : Set (ArchProd F₀ N) := Hit k \ ⋃ l ∈ Finset.range k, Hit l
  have hSlice₀_meas : ∀ k : ℕ, MeasurableSet (Slice₀ k) :=
    fun k ↦
      (hHit_meas k).diff (Finset.measurableSet_biUnion (Finset.range k) fun l _ ↦ hHit_meas l)
  let fundDom : Set (ArchProd F₀ N) :=
    ⋃ k : ℕ, (Homeomorph.mulLeft (congEmbed F₀ N (enumCong k))) '' Slice₀ k
  have hfund_meas : MeasurableSet fundDom :=
    MeasurableSet.iUnion fun k ↦
      (Homeomorph.mulLeft
        (congEmbed F₀ N (enumCong k))).measurableEmbedding.measurableSet_image.mpr
          (hSlice₀_meas k)
  have hfund_sub : fundDom ⊆ Sunion := by
    rintro q ⟨_, ⟨k, rfl⟩, x, hx_sl, rfl⟩
    exact hx_sl.1.2
  have horbit_uniq : ∀ y : ArchProd F₀ N, ∃! γ : congElem F₀ N,
      congEmbed F₀ N γ * y ∈ fundDom := by
    intro y
    obtain ⟨γ₀, hγ₀_mem, hγ₀_uniq⟩ := hℱ₀_uniq y
    set x₀ := congEmbed F₀ N γ₀ * y
    obtain ⟨γ₁, a₁, ha₁⟩ := hcong_cover x₀
    obtain ⟨k₁, hk₁⟩ := henum_surj γ₁
    have hex_hit : ∃ k : ℕ, x₀ ∈ Hit k :=
      ⟨k₁, hγ₀_mem, Set.mem_iUnion.mpr ⟨a₁, by
        change archNew a₁ * (congEmbed F₀ N (enumCong k₁) * x₀) ∈
          BalSiegel F₀ N C₀.ratioParam C₀.unipParam C₀.balParam
        rwa [hk₁]⟩⟩
    let k₀ : ℕ := Nat.find hex_hit
    have hx₀_slice : x₀ ∈ Slice₀ k₀ := by
      refine ⟨Nat.find_spec hex_hit, ?_⟩
      rw [Set.mem_iUnion₂]
      rintro ⟨l, hl_r, hl_hit⟩
      exact Nat.find_min hex_hit (Finset.mem_range.mp hl_r) hl_hit
    refine ⟨enumCong k₀ * γ₀, Set.mem_iUnion.mpr ⟨k₀, x₀, hx₀_slice, ?_⟩, fun γ' hγ' ↦ ?_⟩
    · change congEmbed F₀ N (enumCong k₀) * (congEmbed F₀ N γ₀ * y) =
        congEmbed F₀ N (enumCong k₀ * γ₀) * y
      rw [map_mul, mul_assoc]
    · rcases Set.mem_iUnion.mp hγ' with ⟨k', x', hx'_sl, hx'_eq⟩
      have hx'_y : congEmbed F₀ N ((enumCong k')⁻¹ * γ') * y = x' := by
        have hx'_eq' : congEmbed F₀ N (enumCong k') * x' = congEmbed F₀ N γ' * y := hx'_eq
        rw [map_mul, map_inv, mul_assoc, ← hx'_eq', inv_mul_cancel_left]
      have hmem_f₀ : congEmbed F₀ N ((enumCong k')⁻¹ * γ') * y ∈ ℱ₀ := by
        rw [hx'_y]
        exact hx'_sl.1.1
      have hγ_eq₀ : (enumCong k')⁻¹ * γ' = γ₀ := hγ₀_uniq _ hmem_f₀
      have hx'_eq_x₀ : x' = x₀ := by
        rw [← hx'_y, hγ_eq₀]
      have hk_eq : k' = k₀ := by
        rcases lt_trichotomy k' k₀ with hlt | rfl | hgt
        · exfalso
          exact hx₀_slice.2 (Set.mem_iUnion₂.mpr ⟨k', Finset.mem_range.mpr hlt,
            hx'_eq_x₀ ▸ hx'_sl.1⟩)
        · rfl
        · exfalso
          exact hx'_sl.2 (Set.mem_iUnion₂.mpr ⟨k₀, Finset.mem_range.mpr hgt,
            hx'_eq_x₀.symm ▸ hx₀_slice.1⟩)
      subst hk_eq
      have hmul := congrArg (fun g ↦ enumCong k₀ * g) hγ_eq₀
      simpa only [mul_inv_cancel_left] using hmul
  let hasCusp (q : ArchProd F₀ N) : Prop := ∃ m : ℕ, ∃ hm : m < rNew, q ∈ Scusp ⟨m, hm⟩
  let cuspIdx (q : ArchProd F₀ N) : Fin rNew :=
    if h : hasCusp q then ⟨Nat.find h, (Nat.find_spec h).1⟩ else ⟨0, hr_pos⟩
  have hfund_has : ∀ q ∈ fundDom, hasCusp q := fun q hq ↦ by
    rcases Set.mem_iUnion.mp (hfund_sub hq) with ⟨a, ha⟩
    exact ⟨a.1, a.2, ha⟩
  have hfund_siegel : ∀ q ∈ fundDom,
      archNew (cuspIdx q) * q ∈ BalSiegel F₀ N C₀.ratioParam C₀.unipParam C₀.balParam := by
    intro q hq
    have hh := hfund_has q hq
    have hc_eq : cuspIdx q = ⟨Nat.find hh, (Nat.find_spec hh).1⟩ :=
      dite_eq_left_of_eq_true (eq_true hh)
    rw [hc_eq]
    exact (Nat.find_spec hh).2
  have hmeas_slice : ∀ a : Fin rNew, MeasurableSet { q ∈ fundDom | cuspIdx q = a } := fun a ↦ by
    have hset_eq : { q ∈ fundDom | cuspIdx q = a } =
        (fundDom ∩ Scusp a) \ ⋃ m : Fin a.1, Scusp ⟨m.1, m.2.trans a.2⟩ := by
      ext q
      simp only [Set.mem_ofPred, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion, not_exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨hq_f, hq_c⟩
        have hh := hfund_has q hq_f
        have hfind_eq : Nat.find hh = a.1 := by
          have hc_eq : cuspIdx q = ⟨Nat.find hh, (Nat.find_spec hh).1⟩ :=
            dite_eq_left_of_eq_true (eq_true hh)
          rw [hc_eq] at hq_c
          exact congrArg Fin.val hq_c
        have ha_sc : q ∈ Scusp a := by
          have hspec := (Nat.find_spec hh).2
          have hfin_eq : (⟨Nat.find hh, (Nat.find_spec hh).1⟩ : Fin rNew) = a := Fin.ext hfind_eq
          rwa [hfin_eq] at hspec
        refine ⟨⟨hq_f, ha_sc⟩, fun m hm_sc ↦ ?_⟩
        have hlt : m.1 < Nat.find hh := hfind_eq.symm ▸ m.2
        exact Nat.find_min hh hlt ⟨m.2.trans a.2, hm_sc⟩
      · rintro ⟨⟨hq_f, ha_sc⟩, hnot_lt⟩
        refine ⟨hq_f, ?_⟩
        have hh := hfund_has q hq_f
        have hc_eq : cuspIdx q = ⟨Nat.find hh, (Nat.find_spec hh).1⟩ :=
          dite_eq_left_of_eq_true (eq_true hh)
        rw [hc_eq]
        apply Fin.ext
        exact (Nat.find_eq_iff hh).mpr ⟨⟨a.2, ha_sc⟩,
          fun m hm ⟨_, hm_sc⟩ ↦ hnot_lt ⟨m, hm⟩ hm_sc⟩
    rw [hset_eq]
    exact (hfund_meas.inter (hScusp_meas a)).diff
      (MeasurableSet.iUnion fun m ↦ hScusp_meas ⟨m.1, m.2.trans a.2⟩)
  exact ⟨{
    numCusps := rNew
    ratioParam := C₀.ratioParam
    unipParam := C₀.unipParam
    balParam := C₀.balParam
    posRatio := C₀.posRatio
    nonnegUnip := C₀.nonnegUnip
    oneLeBal := C₀.oneLeBal
    ratMat := ratNew
    archMat := archNew
    denom := denomNew
    denomNe := fun a ↦ C₀.denomNe (eqvCusp a).1
    denomClear := hdenom_clear
    natDenom := natDen
    natPos := hnat_pos
    natClear := hnat_clear
    realScale := fun a ↦ C₀.realScale (eqvCusp a).1
    cpxScale := fun a ↦ C₀.cpxScale (eqvCusp a).1
    realUnit := fun a ↦ C₀.realUnit (eqvCusp a).1
    cpxSame := fun a ↦ C₀.cpxSame (eqvCusp a).1
    realEntry := fun a b γ w i j ↦ by
      have h1 : archNew b * archEmbed F₀ N γ * (archNew a)⁻¹ =
          C₀.archMat (eqvCusp b).1 *
            archEmbed F₀ N (cosetRep (eqvCusp b).2 * γ * (cosetRep (eqvCusp a).2)⁻¹) *
            (C₀.archMat (eqvCusp a).1)⁻¹ := by
        dsimp only [archNew]
        rw [map_mul, map_mul, map_inv]
        group
      have h2 : ratNew b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
            (ratNew a)⁻¹ =
          C₀.ratMat (eqvCusp b).1 *
            Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀)
              (cosetRep (eqvCusp b).2 * γ * (cosetRep (eqvCusp a).2)⁻¹).toGL *
            (C₀.ratMat (eqvCusp a).1)⁻¹ := by
        dsimp only [ratNew]
        rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
        group
      rw [h1, h2]
      exact C₀.realEntry (eqvCusp a).1 (eqvCusp b).1 _ w i j
    cpxEntry := fun a b γ w i j ↦ by
      have h1 : archNew b * archEmbed F₀ N γ * (archNew a)⁻¹ =
          C₀.archMat (eqvCusp b).1 *
            archEmbed F₀ N (cosetRep (eqvCusp b).2 * γ * (cosetRep (eqvCusp a).2)⁻¹) *
            (C₀.archMat (eqvCusp a).1)⁻¹ := by
        dsimp only [archNew]
        rw [map_mul, map_mul, map_inv]
        group
      have h2 : ratNew b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
            (ratNew a)⁻¹ =
          C₀.ratMat (eqvCusp b).1 *
            Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀)
              (cosetRep (eqvCusp b).2 * γ * (cosetRep (eqvCusp a).2)⁻¹).toGL *
            (C₀.ratMat (eqvCusp a).1)⁻¹ := by
        dsimp only [ratNew]
        rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
        group
      rw [h1, h2]
      exact C₀.cpxEntry (eqvCusp a).1 (eqvCusp b).1 _ w i j
    cover := fun x ↦ by
      obtain ⟨γ_c, a, ha⟩ := hcong_cover x
      exact ⟨γ_c.1.1, a, ha⟩
    fundDom := fundDom
    measFund := hfund_meas
    orbitUnique := horbit_uniq
    cuspIdx := cuspIdx
    measSlice := hmeas_slice
    fundSiegel := hfund_siegel }⟩

/-- Chosen congruence-refined cusp covering `congCover` (`\label{thm:gs-csd-main}`). -/
@[expose]
def congCover (F₀ : Type*) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N) : CongCover F₀ N :=
  Classical.choice (exists_cong_cover F₀ hN)

/-- Positivity of `(congCover ...).ratioParam` (`\label{thm:gs-csd-main}`). -/
@[scoped simp]
theorem congCover_pos (F₀ : Type*) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N) :
    0 < (congCover F₀ hN).ratioParam :=
  (congCover F₀ hN).posRatio

/-- **Fourth-Moment Integrability on `C.fundDom` (`12 ≤ N`)**: for every `C : CongCover F₀ N` and
any Borel left Haar measure `μ` on `ArchProd F₀ N`, `fourthArch` is integrable over `C.fundDom`
(`\label{thm:gs-csd-main}`). -/
theorem moment_cong_fund {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 12 ≤ N)
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) :
    (∫⁻ q in C.fundDom, fourthArch q ∂μ) < ⊤ := by
  have hsub : C.fundDom ⊆
      ⋃ a : Fin C.numCusps,
        (C.archMat a)⁻¹ • BalSiegel F₀ N C.ratioParam C.unipParam C.balParam := by
    intro q hq
    refine Set.mem_iUnion.mpr ⟨C.cuspIdx q, C.archMat (C.cuspIdx q) * q, C.fundSiegel q hq, ?_⟩
    change (C.archMat (C.cuspIdx q))⁻¹ * (C.archMat (C.cuspIdx q) * q) = q
    group
  calc ∫⁻ q in C.fundDom, fourthArch q ∂μ
      ≤ ∫⁻ q in ⋃ a : Fin C.numCusps,
          (C.archMat a)⁻¹ • BalSiegel F₀ N C.ratioParam C.unipParam C.balParam,
          fourthArch q ∂μ := lintegral_mono_set hsub
    _ ≤ ∑ a : Fin C.numCusps,
          ∫⁻ q in (C.archMat a)⁻¹ • BalSiegel F₀ N C.ratioParam C.unipParam C.balParam,
            fourthArch q ∂μ :=
        (lintegral_iUnion_le _ _).trans_eq
          (tsum_eq_sum fun a ha ↦ False.elim (ha (Finset.mem_univ a)))
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun a _ ↦
        moment_shift_siegel F₀ hN μ (C.archMat a) C.posRatio C.nonnegUnip

/-- **Finite Covolume of `C.fundDom` (`12 ≤ N`)**: every `C : CongCover F₀ N` has `μ C.fundDom < ⊤`
(`\label{thm:gs-csd-main}`). -/
theorem haar_cong_fund {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) :
    μ C.fundDom < ⊤ := by
  calc μ C.fundDom
      = ∫⁻ _ in C.fundDom, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ q in C.fundDom, fourthArch q ∂μ := lintegral_mono one_le_fourthArch
    _ < ⊤ := moment_cong_fund hN μ C

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness exercising `measurable_balSiegel` and `exists_borel_fund` over `ℚ` at rank `12`
(`\label{prop:gs-csd-ground}`). -/
theorem ground_cong_domain :
    @MeasurableSet (ArchProd ℚ 12) (borel (ArchProd ℚ 12)) (BalSiegel ℚ 12 1 0 1) ∧
      ∃ ℱ₀ : Set (ArchProd ℚ 12), @MeasurableSet (ArchProd ℚ 12) (borel (ArchProd ℚ 12)) ℱ₀ ∧
        ∀ x : ArchProd ℚ 12, ∃! γ : congElem ℚ 12, congEmbed ℚ 12 γ * x ∈ ℱ₀ := by
  let _ : MeasurableSpace (ArchProd ℚ 12) := borel (ArchProd ℚ 12)
  have _ : BorelSpace (ArchProd ℚ 12) := ⟨rfl⟩
  exact ⟨measurable_balSiegel ℚ 12 1 0 1, exists_borel_fund ℚ 12⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain

end
