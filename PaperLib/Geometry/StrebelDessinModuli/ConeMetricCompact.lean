module

public import PaperLib.Geometry.StrebelDessinModuli.ConeMetricContinuity
public import PaperLib.Geometry.StrebelDessinModuli.ConeRatParam

import Mathlib.Topology.Sequences

/-!
# Sequential Compactness of Strebel Differentials under Metric Convergence

Establishes that if a sequence of `(3π, 3π, 3π, 3π)` cone spherical metrics converges pointwise on
the Gaussian-rational grid `ℚ + i ℚ` to a limit cone spherical metric `gStar`, then the moduli
classes of the corresponding unit-residue four-simple-zero Strebel differentials converge in
`StrebelFourSimpleZeroModuli`.

## Main declarations

* `tendsto_ofQuadDiff_of_tendsto_rat`: sequential continuity of `ofQuadDiff ∘ strebelOfConeMetric`
  with respect to pointwise convergence on `ℚ + i ℚ`.
-/

public noncomputable section

open Complex Filter Function Matrix Metric OnePoint Set Topology
open PaperLib.Geometry.StrebelDessinModuli
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

/-! ### 1. Diagonal-Cone Elimination and Pole-Cross-Ratio Convergence -/

private lemma all_antiDiag_of_rat_limit {gStar : FourThreePiConeMetric} (B : SlitDevAtlas gStar)
    {W : GL (Fin 2) ℂ} (hW : IsSU2 W)
    {qSeq : ℕ → {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}}
    {PSeq ZSeq : ℕ → Fin 4 → ℂ × ℂ} {PStar ZStar : Fin 4 → ℂ × ℂ}
    {MSeq : ℕ → ℝ} {MStar : ℝ} {uSeq : ℕ → ℂ} {uStar : ℂ}
    (hP_unit : ∀ k j, isUnitVec (PSeq k j)) (hPStar_unit : ∀ j, isUnitVec (PStar j))
    (hZStar_unit : ∀ j, isUnitVec (ZStar j))
    (hP_inj : ∀ k, Function.Injective (fun j ↦ homPoint (PSeq k j)))
    (hP_mem : ∀ k x, x ∈ (qSeq k).1.poleFinset ↔ ∃ j : Fin 4, homPoint (PSeq k j) = x)
    (hq_coeff : ∀ k (z : ℂ), (z : OnePoint ℂ) ∉ (qSeq k).1.poleFinset →
      (qSeq k).1.coeff affineChart z = (MSeq k : ℂ) * uSeq k * ratFun (PSeq k) (ZSeq k) z)
    (hP_lim : Tendsto PSeq atTop (𝓝 PStar))
    (hZ_lim : Tendsto ZSeq atTop (𝓝 ZStar))
    (hM_lim : Tendsto MSeq atTop (𝓝 MStar)) (hMStar : 0 < MStar)
    (hu_lim : Tendsto uSeq atTop (𝓝 uStar)) (huStar : ‖uStar‖ = 1)
    (hR' : ∀ i : Fin 4, IsDiagOrAntiDiagSU2 ((B.conj W hW).R i))
    (hall_aff : ∀ z : ℂ,
      (qRat ((MStar : ℂ) * uStar) PStar ZStar).coeff affineChart =ᶠ[𝓝[≠] z]
        (B.conj W hW).quadDiff.coeff affineChart)
    (hord_eq : ∀ x : OnePoint ℂ,
      (qRat ((MStar : ℂ) * uStar) PStar ZStar).order x = (B.conj W hW).quadDiff.order x) :
    ∀ i : Fin 4, IsAntiDiagSU2 ((B.conj W hW).R i) := by
  classical
  let B' : SlitDevAtlas gStar := B.conj W hW
  have hB'_s : ∀ i : Fin 4, B'.s i = B.s i := fun _ ↦ rfl
  have hcStar_ne : (MStar : ℂ) * uStar ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hMStar.ne') ?_
    intro h0; simp [h0] at huStar
  let mC : Fin 4 → ℕ := fun i ↦
    (Finset.univ.filter (fun j : Fin 4 ↦ homPoint (ZStar j) = (B.s i : OnePoint ℂ))).card
  let kC : Fin 4 → ℕ := fun i ↦
    (Finset.univ.filter (fun j : Fin 4 ↦ homPoint (PStar j) = (B.s i : OnePoint ℂ))).card
  have hord_cone : ∀ i : Fin 4,
      B'.quadDiff.order (B.s i : OnePoint ℂ) = (((mC i : ℤ) - 2 * (kC i : ℤ) : ℤ) : WithTop ℤ) := by
    intro i
    rw [← hord_eq (B.s i : OnePoint ℂ), order_qRat (by decide) hcStar_ne hPStar_unit hZStar_unit]
  -- For every diagonal cone, `kC i ≠ 1` (since `-1/(4π²) ≠ -9/(16π²)`), hence `mC i ≥ 2`.
  have hm_ge_two_of_diag : ∀ i : Fin 4, IsDiagSU2 (B'.R i) → 2 ≤ mC i := by
    intro i hdiag
    have hord_d : B'.quadDiff.order (B.s i : OnePoint ℂ) = ((-2 : ℤ) : WithTop ℤ) :=
      (B'.quadDiff_at_cone_diag hR' hdiag).2
    have hrel : (mC i : ℤ) - 2 * (kC i : ℤ) = -2 := by
      have := (hord_cone i).symm.trans hord_d
      exact WithTop.coe_eq_coe.mp this
    have hk_ne_one : kC i ≠ 1 := by
      intro hk1
      obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hk1
      have hj₀_mem : homPoint (PStar j₀) = (B.s i : OnePoint ℂ) := by
        have h1 : j₀ ∈ Finset.univ.filter
            (fun j : Fin 4 ↦ homPoint (PStar j) = (B.s i : OnePoint ℂ)) := by
          rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
        exact (Finset.mem_filter.mp h1).2
      have hother_ne : ∀ j : Fin 4, j ≠ j₀ → homPoint (PStar j) ≠ (B.s i : OnePoint ℂ) := by
        intro j hj heq
        have h1 : j ∈ ({j₀} : Finset (Fin 4)) := by
          rw [← hj₀_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩
        exact hj (Finset.mem_singleton.mp h1)
      have hP2_ne : (PStar j₀).2 ≠ 0 := by
        intro h0; rw [homPoint_of_snd_eq_zero h0] at hj₀_mem
        exact (OnePoint.coe_ne_infty _).symm hj₀_mem
      have hBs_eq : (PStar j₀).1 / (PStar j₀).2 = B.s i := by
        rw [homPoint_of_snd_ne_zero hP2_ne, OnePoint.coe_eq_coe] at hj₀_mem
        exact hj₀_mem
      let G : ℂ → (Fin 4 → ℂ × ℂ) → (Fin 4 → ℂ × ℂ) → ℂ → ℂ := fun c P Z z ↦
        c * (∏ j : Fin 4, homLin (Z j) z) /
          ((P j₀).2 ^ 2 * ∏ j ∈ Finset.univ.erase j₀, homLin (P j) z ^ 2)
      -- Value of `G` at the limit equals `-9 / (16 π²)`.
      have hdenStar_ne : (PStar j₀).2 ^ 2 *
          ∏ j ∈ Finset.univ.erase j₀, homLin (PStar j) (B.s i) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hP2_ne) (Finset.prod_ne_zero_iff.mpr fun j hj ↦
          pow_ne_zero 2 fun h0 ↦ hother_ne j (Finset.ne_of_mem_erase hj)
            ((homLin_eq_zero_iff (hPStar_unit j) (B.s i)).mp h0).symm)
      have hGStar_cont : ContinuousAt (G ((MStar : ℂ) * uStar) PStar ZStar) (B.s i) := by
        unfold G
        exact (continuousAt_const.mul ((continuous_finsetProd _ fun j _ ↦
          continuous_homLin (ZStar j)).continuousAt)).div
          (continuousAt_const.mul ((continuous_finsetProd _ fun j _ ↦
            (continuous_homLin (PStar j)).pow 2).continuousAt))
          hdenStar_ne
      have hGStar_eq_ne : ∀ z : ℂ, z ≠ B.s i →
          (z - B.s i) ^ 2 * (qRat ((MStar : ℂ) * uStar) PStar ZStar).coeff affineChart z =
            G ((MStar : ℂ) * uStar) PStar ZStar z := fun z hz ↦ by
        rw [coeff_qRat_affineChart, ratFun_def]; unfold G
        have hfac : homLin (PStar j₀) z = (PStar j₀).2 * (z - B.s i) := by
          rw [homLin_def, ← hBs_eq]; field_simp [hP2_ne]
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ homLin (PStar j) z ^ 2)
          (Finset.mem_univ j₀),
          hfac, mul_pow]
        have hzs : (z - B.s i) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz)
        by_cases hD : (PStar j₀).2 ^ 2 * ∏ j ∈ Finset.univ.erase j₀, homLin (PStar j) z ^ 2 = 0
        · have hD2 : (PStar j₀).2 ^ 2 * (z - B.s i) ^ 2 *
              ∏ j ∈ Finset.univ.erase j₀, homLin (PStar j) z ^ 2 = 0 := by
            calc _ = (z - B.s i) ^ 2 * ((PStar j₀).2 ^ 2 *
                  ∏ j ∈ Finset.univ.erase j₀, homLin (PStar j) z ^ 2) := by ring
              _ = 0 := by rw [hD, mul_zero]
          rw [hD, hD2]; simp
        · field_simp [hzs, hD]
      have hGStar_lim : Tendsto (G ((MStar : ℂ) * uStar) PStar ZStar) (𝓝[≠] B.s i)
          (𝓝 (-(9 / (16 * (Real.pi : ℂ) ^ 2)))) := by
        refine (B'.quadDiff_diag_residue hR' hdiag).congr' ?_
        filter_upwards [hall_aff (B.s i), self_mem_nhdsWithin] with z hz hzs
        rw [hB'_s i, ← hz, hGStar_eq_ne z hzs]
      have hGStar_val : G ((MStar : ℂ) * uStar) PStar ZStar (B.s i) =
          -(9 / (16 * (Real.pi : ℂ) ^ 2)) :=
        tendsto_nhds_unique (hGStar_cont.tendsto.mono_left nhdsWithin_le_nhds) hGStar_lim
      -- Eventually `(PSeq k j₀).2 ≠ 0`, `pSeq k → B.s i`, and `G_k (pSeq k) = -1 / (4 π²)`.
      let pSeq : ℕ → ℂ := fun k ↦ (PSeq k j₀).1 / (PSeq k j₀).2
      have hP2_lim : Tendsto (fun k ↦ (PSeq k j₀).2) atTop (𝓝 (PStar j₀).2) :=
        continuous_snd.continuousAt.tendsto.comp
          ((continuous_apply j₀).continuousAt.tendsto.comp hP_lim)
      have hP1_lim : Tendsto (fun k ↦ (PSeq k j₀).1) atTop (𝓝 (PStar j₀).1) :=
        continuous_fst.continuousAt.tendsto.comp
          ((continuous_apply j₀).continuousAt.tendsto.comp hP_lim)
      have hp_lim : Tendsto pSeq atTop (𝓝 (B.s i)) := by
        rw [← hBs_eq]; exact hP1_lim.div hP2_lim hP2_ne
      have hGk_lim : Tendsto (fun k ↦ G ((MSeq k : ℂ) * uSeq k) (PSeq k) (ZSeq k) (pSeq k))
          atTop (𝓝 (G ((MStar : ℂ) * uStar) PStar ZStar (B.s i))) := by
        unfold G
        have hnum : Tendsto (fun k ↦ ((MSeq k : ℂ) * uSeq k) *
            ∏ j : Fin 4, homLin (ZSeq k j) (pSeq k))
            atTop (𝓝 (((MStar : ℂ) * uStar) * ∏ j : Fin 4, homLin (ZStar j) (B.s i))) := by
          refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp hM_lim).mul hu_lim).mul ?_
          refine tendsto_finsetProd _ fun j _ ↦ ?_
          simp only [homLin_def]
          exact ((continuous_snd.continuousAt.tendsto.comp
            ((continuous_apply j).continuousAt.tendsto.comp hZ_lim)).mul hp_lim).sub
            (continuous_fst.continuousAt.tendsto.comp
              ((continuous_apply j).continuousAt.tendsto.comp hZ_lim))
        have hden : Tendsto (fun k ↦ (PSeq k j₀).2 ^ 2 *
            ∏ j ∈ Finset.univ.erase j₀, homLin (PSeq k j) (pSeq k) ^ 2)
            atTop (𝓝 ((PStar j₀).2 ^ 2 *
              ∏ j ∈ Finset.univ.erase j₀, homLin (PStar j) (B.s i) ^ 2)) := by
          refine (hP2_lim.pow 2).mul ?_
          refine tendsto_finsetProd _ fun j _ ↦ ?_
          simp only [homLin_def]
          exact (((continuous_snd.continuousAt.tendsto.comp
            ((continuous_apply j).continuousAt.tendsto.comp hP_lim)).mul hp_lim).sub
            (continuous_fst.continuousAt.tendsto.comp
              ((continuous_apply j).continuousAt.tendsto.comp hP_lim))).pow 2
        exact hnum.div hden hdenStar_ne
      have hev_val : ∀ᶠ k in atTop,
          G ((MSeq k : ℂ) * uSeq k) (PSeq k) (ZSeq k) (pSeq k) =
            -(1 / (4 * (Real.pi : ℂ) ^ 2)) := by
        filter_upwards [hP2_lim.eventually_ne hP2_ne] with k hk2
        have hpk_hom : homPoint (PSeq k j₀) = (pSeq k : OnePoint ℂ) := by
          rw [homPoint_of_snd_ne_zero hk2]
        have hdenk_ne : (PSeq k j₀).2 ^ 2 *
            ∏ j ∈ Finset.univ.erase j₀, homLin (PSeq k j) (pSeq k) ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 hk2) (Finset.prod_ne_zero_iff.mpr fun j hj ↦
            pow_ne_zero 2 fun h0 ↦ Finset.ne_of_mem_erase hj (hP_inj k (by
              dsimp only
              rw [hpk_hom, ← (homLin_eq_zero_iff (hP_unit k j) (pSeq k)).mp h0])))
        have hGk_an : AnalyticAt ℂ (G ((MSeq k : ℂ) * uSeq k) (PSeq k) (ZSeq k)) (pSeq k) := by
          have hnum_an : AnalyticAt ℂ (fun z ↦ (MSeq k : ℂ) * uSeq k *
              ∏ j : Fin 4, homLin (ZSeq k j) z) (pSeq k) :=
            analyticAt_const.mul ((Finset.analyticAt_prod Finset.univ
              (fun j _ ↦ analyticAt_homLin (ZSeq k j) (pSeq k))).congr
                (Filter.Eventually.of_forall fun z ↦ Finset.prod_apply z _ _))
          have hden_an : AnalyticAt ℂ (fun z ↦ (PSeq k j₀).2 ^ 2 *
              ∏ j ∈ Finset.univ.erase j₀, homLin (PSeq k j) z ^ 2) (pSeq k) :=
            analyticAt_const.mul ((Finset.analyticAt_prod (Finset.univ.erase j₀)
              (fun j _ ↦ (analyticAt_homLin (PSeq k j) (pSeq k)).pow 2)).congr
                (Filter.Eventually.of_forall fun z ↦ by
                  simp only [Finset.prod_apply, Pi.pow_apply]))
          exact hnum_an.div hden_an hdenk_ne
        have hS_fin : (((↑) : ℂ → OnePoint ℂ) ⁻¹'
            ((qSeq k).1.poleFinset : Set (OnePoint ℂ))).Finite :=
          (qSeq k).1.poleFinset.finite_toSet.preimage OnePoint.coe_injective.injOn
        have hev_res : (fun z ↦ (z - pSeq k) * (qSeq k).1.coeff affineChart z) =ᶠ[𝓝[≠] pSeq k]
            fun z ↦ G ((MSeq k : ℂ) * uSeq k) (PSeq k) (ZSeq k) z / (z - pSeq k) ^ (0 + 1) := by
          filter_upwards [eventually_nhdsWithin_avoid_finite hS_fin (pSeq k),
            self_mem_nhdsWithin] with z hzP hzp
          rw [hq_coeff k z hzP]
          rw [ratFun_def]; unfold G
          have hfac : homLin (PSeq k j₀) z = (PSeq k j₀).2 * (z - pSeq k) := by
            rw [homLin_def]; simp only [pSeq]; field_simp [hk2]
          have hD_ne : (PSeq k j₀).2 ^ 2 *
              ∏ j ∈ Finset.univ.erase j₀, homLin (PSeq k j) z ^ 2 ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 hk2) (Finset.prod_ne_zero_iff.mpr fun j _ ↦
              pow_ne_zero 2 fun h0 ↦ hzP ((hP_mem k _).mpr ⟨j,
                ((homLin_eq_zero_iff (hP_unit k j) z).mp h0).symm⟩))
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ homLin (PSeq k j) z ^ 2)
            (Finset.mem_univ j₀), hfac, mul_pow, zero_add, pow_one]
          have hzp' : z - pSeq k ≠ 0 := sub_ne_zero.mpr hzp
          field_simp [hzp', hD_ne]
        have hqres_eq : (qSeq k).1.quadResidue (pSeq k : OnePoint ℂ) =
            G ((MSeq k : ℂ) * uSeq k) (PSeq k) (ZSeq k) (pSeq k) := by
          rw [QuadraticDifferential.quadResidue_def, OnePoint.chartAt_coe,
            OnePoint.affineChart_coe, Contour.residue_congr_nhdsNE hev_res,
            Contour.residue_div_sub_pow_of_analyticAt hGk_an 0]
          simp
        obtain ⟨P₀, _, hst, _⟩ := (qSeq k).2
        have hp_mem : (pSeq k : OnePoint ℂ) ∈ P₀ := by
          rw [← hst.poleFinset_eq, hP_mem k]; exact ⟨j₀, hpk_hom⟩
        have hring := (hst.isStrebelRingPole hp_mem).2.2.2
        rw [hqres_eq] at hring
        rw [hring]
        simp only [Complex.ofReal_one]
        rw [div_pow, one_pow, mul_pow]
        norm_num
      have heq_res : -(1 / (4 * (Real.pi : ℂ) ^ 2)) = -(9 / (16 * (Real.pi : ℂ) ^ 2)) :=
        tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_val.mono fun _ h ↦ h.symm))
          (hGStar_val ▸ hGk_lim)
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h49 := congrArg (fun t ↦ -(16 * (Real.pi : ℂ) ^ 2) * t) heq_res
      field_simp [hpi] at h49
      norm_num at h49
    omega
  have hm_ge_one : ∀ i : Fin 4, 1 ≤ mC i := fun i ↦ by
    rcases hR' i with hdiag | hanti
    · exact le_trans (by norm_num) (hm_ge_two_of_diag i hdiag)
    · have hord_a : B'.quadDiff.order (B.s i : OnePoint ℂ) = ((1 : ℤ) : WithTop ℤ) :=
        (B'.quadDiff_at_cone_antiDiag hR' hanti).2
      have hrel : (mC i : ℤ) - 2 * (kC i : ℤ) = 1 :=
        WithTop.coe_eq_coe.mp ((hord_cone i).symm.trans hord_a)
      omega
  have hsum_le : ∑ i : Fin 4, mC i ≤ 4 := by
    let F : Fin 4 → Finset (Fin 4) := fun i ↦
      Finset.univ.filter (fun j : Fin 4 ↦ homPoint (ZStar j) = (B.s i : OnePoint ℂ))
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin 4)) F := fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun a ha1 ha2 ↦ hij (B.s_inj (OnePoint.coe_injective
        (((Finset.mem_filter.mp ha1).2).symm.trans (Finset.mem_filter.mp ha2).2)))
    calc ∑ i : Fin 4, mC i = (Finset.univ.biUnion F).card :=
          (Finset.card_biUnion (fun i _ j _ hij ↦ hdisj (mem_univ i) (mem_univ j) hij)).symm
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 4 := by simp
  intro i₀
  rcases hR' i₀ with hdiag | hanti
  · exfalso
    have hge2 : 2 ≤ mC i₀ := hm_ge_two_of_diag i₀ hdiag
    have hge5 : 5 ≤ ∑ i : Fin 4, mC i := by
      rw [← Finset.add_sum_erase Finset.univ mC (Finset.mem_univ i₀)]
      have hrest : 3 ≤ ∑ i ∈ Finset.univ.erase i₀, mC i := by
        calc 3 = ∑ _i ∈ Finset.univ.erase i₀, 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀)]; simp
          _ ≤ ∑ i ∈ Finset.univ.erase i₀, mC i :=
              Finset.sum_le_sum fun i _ ↦ hm_ge_one i
      omega
    omega
  · exact hanti

private lemma legendre_param_of_poles
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitFourSimpleZeroStrebel q)
    {P : Fin 4 → ℂ × ℂ} (hP_unit : ∀ j, isUnitVec (P j))
    (hP_inj : Function.Injective (fun j ↦ homPoint (P j)))
    (hP_mem : ∀ x, x ∈ q.poleFinset ↔ ∃ j : Fin 4, homPoint (P j) = x) :
    have h01 : hDet (P 0) (P 1) ≠ 0 :=
      mt (hDet_eq_zero_iff (hP_unit 0) (hP_unit 1)).mp (fun h ↦ by cases hP_inj h)
    have h12 : hDet (P 1) (P 2) ≠ 0 :=
      mt (hDet_eq_zero_iff (hP_unit 1) (hP_unit 2)).mp (fun h ↦ by cases hP_inj h)
    have h02 : hDet (P 0) (P 2) ≠ 0 :=
      mt (hDet_eq_zero_iff (hP_unit 0) (hP_unit 2)).mp (fun h ↦ by cases hP_inj h)
    let A : GL (Fin 2) ℂ := mobOfThree (P 0) (P 1) (P 2) h01 h12 h02
    let w : ℂ := homCrossRatio (P 0) (P 1) (P 2) (P 3)
    ∃ (μ : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1)
      (hstL : IsUnitFourSimpleZeroStrebel (fourPoleQuadDiff w μ)),
      q.pullback (mobiusDiffeomorph A) = fourPoleQuadDiff w μ ∧
      StrebelFourSimpleZeroModuli.ofQuadDiff ⟨q, hq⟩ =
        StrebelFourSimpleZeroModuli.mk ⟨w, μ, hw0, hw1, hstL⟩ := by
  intro h01 h12 h02 A w
  have h23 : hDet (P 2) (P 3) ≠ 0 :=
    mt (hDet_eq_zero_iff (hP_unit 2) (hP_unit 3)).mp (fun h ↦ by cases hP_inj h)
  have h30 : hDet (P 3) (P 0) ≠ 0 :=
    mt (hDet_eq_zero_iff (hP_unit 3) (hP_unit 0)).mp (fun h ↦ by cases hP_inj h)
  have hw0 : w ≠ 0 := div_ne_zero (mul_ne_zero h12 h30) (mul_ne_zero h01 h23)
  have hA0 : A • ((0 : ℂ) : OnePoint ℂ) = homPoint (P 0) := mobOfThree_smul_zero h01 h12 h02
  have hA1 : A • ((1 : ℂ) : OnePoint ℂ) = homPoint (P 1) := mobOfThree_smul_one h01 h12 h02
  have hAinf : A • (∞ : OnePoint ℂ) = homPoint (P 2) := mobOfThree_smul_infty h01 h12 h02
  have hAw : A • (w : OnePoint ℂ) = homPoint (P 3) := mobOfThree_smul_homCrossRatio h01 h12 h02 h23
  have hw1 : w ≠ 1 := fun h ↦ by
    have h13 : homPoint (P 3) = homPoint (P 1) := by rw [← hAw, h, hA1]
    exact absurd (hP_inj h13) (by decide)
  have hq_pb : IsUnitFourSimpleZeroStrebel (q.pullback (mobiusDiffeomorph A)) :=
    hq.pullback_mobiusDiffeomorph A
  obtain ⟨P₀, _, hst, _⟩ := hq
  have hPeq : q.poleFinset = P₀ := hst.poleFinset_eq
  have hmap : ∀ x : OnePoint ℂ, x ∈ fourPoleSet w ↔ A • x ∈ P₀ := fun x ↦ by
    rw [mem_fourPoleSet, ← hPeq, hP_mem]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, hA0.symm⟩
      · exact ⟨1, hA1.symm⟩
      · exact ⟨3, hAw.symm⟩
      · exact ⟨2, hAinf.symm⟩
    · rintro ⟨j, hj⟩
      fin_cases j
      · left; exact MulAction.injective A (hj.symm.trans hA0.symm)
      · right; left; exact MulAction.injective A (hj.symm.trans hA1.symm)
      · right; right; right; exact MulAction.injective A (hj.symm.trans hAinf.symm)
      · right; right; left; exact MulAction.injective A (hj.symm.trans hAw.symm)
  have hmap_eq : P₀.map (mobiusDiffeomorph A).symm.toEquiv.toEmbedding = fourPoleSet w := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmap _).mpr (by
        change (mobiusDiffeomorph A) ((mobiusDiffeomorph A).symm y) ∈ P₀
        rw [(mobiusDiffeomorph A).apply_symm_apply]
        exact hy)
    · intro hx
      exact ⟨A • x, (hmap x).mp hx, (mobiusDiffeomorph A).symm_apply_apply x⟩
  have hst' : (q.pullback (mobiusDiffeomorph A)).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1) := by
    rw [← hmap_eq]; exact hst.pullback_diffeomorph (mobiusDiffeomorph A)
  obtain ⟨μ, hμ_eq, _⟩ := existsUnique_fourPoleQuadDiff hw0 hw1 hst'.meromorphicAt
    (fun x hx ↦ hst'.holomorphicAt_of_notMem hx) (fun p hp ↦ hst'.isStrebelRingPole hp)
    (fun p hp ↦ hst'.apply_eq_zero hp)
  have hq'_st : IsUnitFourSimpleZeroStrebel (fourPoleQuadDiff w μ) := hμ_eq ▸ hq_pb
  refine ⟨μ, hw0, hw1, hq'_st, hμ_eq, ?_⟩
  rw [← StrebelFourSimpleZeroModuli.ofQuadDiff_fourPoleQuadDiff ⟨w, μ, hw0, hw1, hq'_st⟩,
    StrebelFourSimpleZeroModuli.ofQuadDiff_eq_iff]
  exact ⟨A, hμ_eq.symm⟩

private lemma mu_eq_of_fourPole_coeff {w μ z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzw : z ≠ w) :
    μ = 2 * z + z * (z - 1) * (z - w) *
      (-(4 * (Real.pi : ℂ) ^ 2) * (fourPoleQuadDiff w μ).coeff affineChart z -
        (1 / z ^ 2 + 1 / (z - 1) ^ 2 + 1 / (z - w) ^ 2)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
  rw [coeff_fourPoleQuadDiff_affineChart]
  simp only [fourPoleNumerator_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_ofNat]
  field_simp [hpi, hz0, hz1', hzw']
  ring

private lemma tendsto_ofQuadDiff_of_rat_limit {gStar : FourThreePiConeMetric}
    {qSeq : ℕ → {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}}
    {PSeq ZSeq : ℕ → Fin 4 → ℂ × ℂ} {PStar ZStar : Fin 4 → ℂ × ℂ}
    {MSeq : ℕ → ℝ} {MStar : ℝ} {uSeq : ℕ → ℂ} {uStar : ℂ}
    (hP_unit : ∀ k j, isUnitVec (PSeq k j)) (hPStar_unit : ∀ j, isUnitVec (PStar j))
    (hZStar_unit : ∀ j, isUnitVec (ZStar j))
    (hP_inj : ∀ k, Function.Injective (fun j ↦ homPoint (PSeq k j)))
    (hP_mem : ∀ k x, x ∈ (qSeq k).1.poleFinset ↔ ∃ j : Fin 4, homPoint (PSeq k j) = x)
    (hq_coeff : ∀ k (z : ℂ), (z : OnePoint ℂ) ∉ (qSeq k).1.poleFinset →
      (qSeq k).1.coeff affineChart z = (MSeq k : ℂ) * uSeq k * ratFun (PSeq k) (ZSeq k) z)
    (hP_lim : Tendsto PSeq atTop (𝓝 PStar))
    (hZ_lim : Tendsto ZSeq atTop (𝓝 ZStar))
    (hM_lim : Tendsto MSeq atTop (𝓝 MStar)) (hMStar : 0 < MStar)
    (hu_lim : Tendsto uSeq atTop (𝓝 uStar)) (huStar : ‖uStar‖ = 1)
    (hall_aff : ∀ z : ℂ,
      (qRat ((MStar : ℂ) * uStar) PStar ZStar).coeff affineChart =ᶠ[𝓝[≠] z]
        (strebelOfConeMetric gStar).1.coeff affineChart)
    (hord_eq : ∀ x : OnePoint ℂ,
      (qRat ((MStar : ℂ) * uStar) PStar ZStar).order x =
        (strebelOfConeMetric gStar).1.order x) :
    Tendsto (fun k ↦ StrebelFourSimpleZeroModuli.ofQuadDiff (qSeq k))
      atTop (𝓝 (StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric gStar))) := by
  classical
  let qStar := strebelOfConeMetric gStar
  obtain ⟨P₀, hP₀_card, hstStar, _⟩ := qStar.2
  have hPStar_eq : qStar.1.poleFinset = P₀ := hstStar.poleFinset_eq
  have hcStar_ne : (MStar : ℂ) * uStar ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hMStar.ne') ?_
    intro h0; simp [h0] at huStar
  -- All four limiting poles are distinct and equal `qStar.1.poleFinset`.
  have hsub_pole : qStar.1.poleFinset ⊆ Finset.univ.image (fun j : Fin 4 ↦ homPoint (PStar j)) := by
    intro x hx
    have hord_x : (qRat ((MStar : ℂ) * uStar) PStar ZStar).order x = ((-2 : ℤ) : WithTop ℤ) := by
      rw [hord_eq x, (hstStar.isStrebelRingPole (hPStar_eq ▸ hx)).2.2.1]
    rw [order_qRat (by decide) hcStar_ne hPStar_unit hZStar_unit x] at hord_x
    have hrel : ((Finset.univ.filter (fun j : Fin 4 ↦ homPoint (ZStar j) = x)).card : ℤ) -
        2 * ((Finset.univ.filter (fun j : Fin 4 ↦ homPoint (PStar j) = x)).card : ℤ) = -2 :=
      WithTop.coe_eq_coe.mp hord_x
    have hpos : 0 < (Finset.univ.filter (fun j : Fin 4 ↦ homPoint (PStar j) = x)).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
  have himg_eq : Finset.univ.image (fun j : Fin 4 ↦ homPoint (PStar j)) = qStar.1.poleFinset :=
    (Finset.eq_of_subset_of_card_le hsub_pole (by
      calc (Finset.univ.image (fun j : Fin 4 ↦ homPoint (PStar j))).card
          ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
        _ = 4 := by simp
        _ = qStar.1.poleFinset.card := (hPStar_eq ▸ hP₀_card).symm)).symm
  have hPStar_inj : Function.Injective (fun j : Fin 4 ↦ homPoint (PStar j)) := by
    have hcard : (Finset.univ.image (fun j : Fin 4 ↦ homPoint (PStar j))).card =
        (Finset.univ : Finset (Fin 4)).card := by
      rw [himg_eq, hPStar_eq, hP₀_card]; simp
    intro i j hij
    exact Finset.card_image_iff.mp hcard (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hPStar_mem : ∀ x, x ∈ qStar.1.poleFinset ↔ ∃ j : Fin 4, homPoint (PStar j) = x := fun x ↦ by
    rw [← himg_eq, Finset.mem_image]; simp
  have h01Star : hDet (PStar 0) (PStar 1) ≠ 0 :=
    mt (hDet_eq_zero_iff (hPStar_unit 0) (hPStar_unit 1)).mp (fun h ↦ by cases hPStar_inj h)
  have h12Star : hDet (PStar 1) (PStar 2) ≠ 0 :=
    mt (hDet_eq_zero_iff (hPStar_unit 1) (hPStar_unit 2)).mp (fun h ↦ by cases hPStar_inj h)
  have h02Star : hDet (PStar 0) (PStar 2) ≠ 0 :=
    mt (hDet_eq_zero_iff (hPStar_unit 0) (hPStar_unit 2)).mp (fun h ↦ by cases hPStar_inj h)
  have h23Star : hDet (PStar 2) (PStar 3) ≠ 0 :=
    mt (hDet_eq_zero_iff (hPStar_unit 2) (hPStar_unit 3)).mp (fun h ↦ by cases hPStar_inj h)
  let AStar : GL (Fin 2) ℂ := mobOfThree (PStar 0) (PStar 1) (PStar 2) h01Star h12Star h02Star
  let wStar : ℂ := homCrossRatio (PStar 0) (PStar 1) (PStar 2) (PStar 3)
  obtain ⟨μStar, hw0Star, hw1Star, hstLStar, hpbStar, hmodStar⟩ :=
    legendre_param_of_poles qStar.2 hPStar_unit hPStar_inj hPStar_mem
  have hleg_k : ∀ k, ∃ (μ : ℂ) (hw0 : homCrossRatio (PSeq k 0) (PSeq k 1) (PSeq k 2) (PSeq k 3) ≠ 0)
      (hw1 : homCrossRatio (PSeq k 0) (PSeq k 1) (PSeq k 2) (PSeq k 3) ≠ 1)
      (hstL : IsUnitFourSimpleZeroStrebel
        (fourPoleQuadDiff (homCrossRatio (PSeq k 0) (PSeq k 1) (PSeq k 2) (PSeq k 3)) μ)),
      (qSeq k).1.pullback (mobiusDiffeomorph (mobOfThree (PSeq k 0) (PSeq k 1) (PSeq k 2)
        (mt (hDet_eq_zero_iff (hP_unit k 0) (hP_unit k 1)).mp (fun h ↦ by cases hP_inj k h))
        (mt (hDet_eq_zero_iff (hP_unit k 1) (hP_unit k 2)).mp (fun h ↦ by cases hP_inj k h))
        (mt (hDet_eq_zero_iff (hP_unit k 0) (hP_unit k 2)).mp (fun h ↦ by cases hP_inj k h)))) =
        fourPoleQuadDiff (homCrossRatio (PSeq k 0) (PSeq k 1) (PSeq k 2) (PSeq k 3)) μ ∧
      StrebelFourSimpleZeroModuli.ofQuadDiff (qSeq k) =
        StrebelFourSimpleZeroModuli.mk
          ⟨homCrossRatio (PSeq k 0) (PSeq k 1) (PSeq k 2) (PSeq k 3), μ, hw0, hw1, hstL⟩ :=
    fun k ↦ legendre_param_of_poles (qSeq k).2 (hP_unit k) (hP_inj k) (hP_mem k)
  choose μSeq hw0Seq hw1Seq hstLSeq hpbSeq hmodSeq using hleg_k
  let wSeq : ℕ → ℂ := fun k ↦ homCrossRatio (PSeq k 0) (PSeq k 1) (PSeq k 2) (PSeq k 3)
  let ASeq : ℕ → GL (Fin 2) ℂ := fun k ↦ mobOfThree (PSeq k 0) (PSeq k 1) (PSeq k 2)
    (mt (hDet_eq_zero_iff (hP_unit k 0) (hP_unit k 1)).mp (fun h ↦ by cases hP_inj k h))
    (mt (hDet_eq_zero_iff (hP_unit k 1) (hP_unit k 2)).mp (fun h ↦ by cases hP_inj k h))
    (mt (hDet_eq_zero_iff (hP_unit k 0) (hP_unit k 2)).mp (fun h ↦ by cases hP_inj k h))
  -- Convergence of `hDet`, `wSeq`, and matrix entries of `ASeq`.
  have hhDet_lim : ∀ i j : Fin 4,
      Tendsto (fun k ↦ hDet (PSeq k i) (PSeq k j)) atTop (𝓝 (hDet (PStar i) (PStar j))) := by
    intro i j
    simp only [hDet_def]
    have hPi : Tendsto (fun k ↦ PSeq k i) atTop (𝓝 (PStar i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hP_lim
    have hPj : Tendsto (fun k ↦ PSeq k j) atTop (𝓝 (PStar j)) :=
      (continuous_apply j).continuousAt.tendsto.comp hP_lim
    exact ((continuous_fst.continuousAt.tendsto.comp hPi).mul
      (continuous_snd.continuousAt.tendsto.comp hPj)).sub
      ((continuous_snd.continuousAt.tendsto.comp hPi).mul
        (continuous_fst.continuousAt.tendsto.comp hPj))
  have hw_lim : Tendsto wSeq atTop (𝓝 wStar) := by
    simp only [wSeq, wStar, homCrossRatio_def]
    exact ((hhDet_lim 1 2).mul (hhDet_lim 3 0)).div
      ((hhDet_lim 0 1).mul (hhDet_lim 2 3)) (mul_ne_zero h01Star h23Star)
  have hA_ent : ∀ r c : Fin 2, Tendsto (fun k ↦ ASeq k r c) atTop (𝓝 (AStar r c)) := by
    intro r c
    have hP0 : Tendsto (fun k ↦ PSeq k 0) atTop (𝓝 (PStar 0)) :=
      (continuous_apply 0).continuousAt.tendsto.comp hP_lim
    have hP2 : Tendsto (fun k ↦ PSeq k 2) atTop (𝓝 (PStar 2)) :=
      (continuous_apply 2).continuousAt.tendsto.comp hP_lim
    fin_cases r <;> fin_cases c
    · change Tendsto (fun k ↦ ASeq k 0 0) atTop (𝓝 (AStar 0 0))
      simpa only [ASeq, AStar, mobOfThree_00, Function.comp_apply] using
        (hhDet_lim 0 1).mul (continuous_fst.continuousAt.tendsto.comp hP2)
    · change Tendsto (fun k ↦ ASeq k 0 1) atTop (𝓝 (AStar 0 1))
      simpa only [ASeq, AStar, mobOfThree_01, Function.comp_apply] using
        (hhDet_lim 1 2).mul (continuous_fst.continuousAt.tendsto.comp hP0)
    · change Tendsto (fun k ↦ ASeq k 1 0) atTop (𝓝 (AStar 1 0))
      simpa only [ASeq, AStar, mobOfThree_10, Function.comp_apply] using
        (hhDet_lim 0 1).mul (continuous_snd.continuousAt.tendsto.comp hP2)
    · change Tendsto (fun k ↦ ASeq k 1 1) atTop (𝓝 (AStar 1 1))
      simpa only [ASeq, AStar, mobOfThree_11, Function.comp_apply] using
        (hhDet_lim 1 2).mul (continuous_snd.continuousAt.tendsto.comp hP0)
  -- Pick one safe test point `zt` avoiding `{0, 1, wStar}` and the pole of `AStar`.
  have hex_zt : ∃ zt : ℂ, zt ≠ 0 ∧ zt ≠ 1 ∧ zt ≠ wStar ∧ AStar 1 0 * zt + AStar 1 1 ≠ 0 := by
    let bad : Set ℂ := {0, 1, wStar} ∪ {z : ℂ | AStar 1 0 * z + AStar 1 1 = 0}
    have hbad_fin : bad.Finite := by
      refine (Set.toFinite ({0, 1, wStar} : Set ℂ)).union ?_
      by_cases h10 : AStar 1 0 = 0
      · have h11 : AStar 1 1 ≠ 0 := by
          intro h11
          have hdet := Matrix.GeneralLinearGroup.det_ne_zero AStar
          rw [Matrix.det_fin_two, h10, h11] at hdet; simp at hdet
        exact Set.Finite.subset Set.finite_empty fun z hz ↦ absurd (by simpa [h10] using hz) h11
      · refine (Set.finite_singleton (-(AStar 1 1) / AStar 1 0)).subset fun z hz ↦ ?_
        have h1 : AStar 1 0 * z + AStar 1 1 = 0 := hz
        simp only [Set.mem_singleton_iff]
        field_simp [h10]; linear_combination h1
    obtain ⟨zt, -, hzt⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    exact ⟨zt, fun h ↦ hzt (Or.inl (Or.inl h)),
      fun h ↦ hzt (Or.inl (Or.inr (Or.inl h))),
      fun h ↦ hzt (Or.inl (Or.inr (Or.inr h))),
      fun h ↦ hzt (Or.inr h)⟩
  obtain ⟨zt, hzt0, hzt1, hztw, hzt_den⟩ := hex_zt
  -- Show `(fourPoleQuadDiff (wSeq k) (μSeq k)).coeff affineChart zt` converges to
  -- `(fourPoleQuadDiff wStar μStar).coeff affineChart zt`.
  let evalA : GL (Fin 2) ℂ → ℂ := fun g ↦ (g 0 0 * zt + g 0 1) / (g 1 0 * zt + g 1 1)
  let derivA : GL (Fin 2) ℂ → ℂ := fun g ↦
    (g : Matrix (Fin 2) (Fin 2) ℂ).det / (g 1 0 * zt + g 1 1) ^ 2
  have hden_lim : Tendsto (fun k ↦ ASeq k 1 0 * zt + ASeq k 1 1) atTop
      (𝓝 (AStar 1 0 * zt + AStar 1 1)) :=
    ((hA_ent 1 0).mul tendsto_const_nhds).add (hA_ent 1 1)
  have heval_lim : Tendsto (fun k ↦ evalA (ASeq k)) atTop (𝓝 (evalA AStar)) :=
    (((hA_ent 0 0).mul tendsto_const_nhds).add (hA_ent 0 1)).div hden_lim hzt_den
  have hdet_lim : Tendsto (fun k ↦ (ASeq k : Matrix (Fin 2) (Fin 2) ℂ).det) atTop
      (𝓝 (AStar : Matrix (Fin 2) (Fin 2) ℂ).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hA_ent 0 0).mul (hA_ent 1 1)).sub ((hA_ent 0 1).mul (hA_ent 1 0))
  have hderiv_lim : Tendsto (fun k ↦ derivA (ASeq k)) atTop (𝓝 (derivA AStar)) :=
    hdet_lim.div (hden_lim.pow 2) (pow_ne_zero 2 hzt_den)
  have hevalStar_notP : (evalA AStar : OnePoint ℂ) ∉ qStar.1.poleFinset := by
    intro hmem
    obtain ⟨j, hj⟩ := (hPStar_mem _).mp hmem
    have hsm : AStar • (zt : OnePoint ℂ) = (evalA AStar : OnePoint ℂ) := by
      rw [OnePoint.smul_some_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hzt_den]
    have hA0 := mobOfThree_smul_zero h01Star h12Star h02Star
    have hA1 := mobOfThree_smul_one h01Star h12Star h02Star
    have hAinf := mobOfThree_smul_infty h01Star h12Star h02Star
    have hAw := mobOfThree_smul_homCrossRatio h01Star h12Star h02Star h23Star
    fin_cases j
    · exact hzt0 (OnePoint.coe_injective
        (MulAction.injective AStar (hsm.trans (hj.symm.trans hA0.symm))))
    · exact hzt1 (OnePoint.coe_injective
        (MulAction.injective AStar (hsm.trans (hj.symm.trans hA1.symm))))
    · exact OnePoint.coe_ne_infty zt
        (MulAction.injective AStar (hsm.trans (hj.symm.trans hAinf.symm)))
    · exact hztw (OnePoint.coe_injective
        (MulAction.injective AStar (hsm.trans (hj.symm.trans hAw.symm))))
  have hdenRatStar : ∏ j : Fin 4, homLin (PStar j) (evalA AStar) ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 fun h0 ↦
      hevalStar_notP ((hPStar_mem _).mpr ⟨j,
        ((homLin_eq_zero_iff (hPStar_unit j) (evalA AStar)).mp h0).symm⟩)
  have hrat_lim : Tendsto (fun k ↦ (MSeq k : ℂ) * uSeq k *
      ratFun (PSeq k) (ZSeq k) (evalA (ASeq k)) *
      derivA (ASeq k) ^ 2) atTop
      (𝓝 ((MStar : ℂ) * uStar * ratFun PStar ZStar (evalA AStar) * derivA AStar ^ 2)) := by
    refine (((Complex.continuous_ofReal.continuousAt.tendsto.comp hM_lim).mul hu_lim).mul ?_).mul
      (hderiv_lim.pow 2)
    simp only [ratFun_def]
    refine (tendsto_finsetProd _ fun j _ ↦ ?_).div (tendsto_finsetProd _ fun j _ ↦ ?_) hdenRatStar
    · simp only [homLin_def]
      exact ((continuous_snd.continuousAt.tendsto.comp
        ((continuous_apply j).continuousAt.tendsto.comp hZ_lim)).mul heval_lim).sub
        (continuous_fst.continuousAt.tendsto.comp
          ((continuous_apply j).continuousAt.tendsto.comp hZ_lim))
    · simp only [homLin_def]
      exact (((continuous_snd.continuousAt.tendsto.comp
        ((continuous_apply j).continuousAt.tendsto.comp hP_lim)).mul heval_lim).sub
        (continuous_fst.continuousAt.tendsto.comp
          ((continuous_apply j).continuousAt.tendsto.comp hP_lim))).pow 2
  have hStar_coeff : (fourPoleQuadDiff wStar μStar).coeff affineChart zt =
      (MStar : ℂ) * uStar * ratFun PStar ZStar (evalA AStar) * derivA AStar ^ 2 := by
    rw [← hpbStar, coeff_pullback_mobius qStar.1 AStar hzt_den]
    congr 1
    have hq_cont : ContinuousAt (qStar.1.coeff affineChart) (evalA AStar) := by
      have hhol := hstStar.holomorphicAt_of_notMem (hPStar_eq ▸ hevalStar_notP)
      rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe,
        OnePoint.affineChart_coe] at hhol
      exact hhol.continuousAt
    have hr_cont : ContinuousAt (qRat ((MStar : ℂ) * uStar) PStar ZStar |>.coeff affineChart)
        (evalA AStar) := by
      have hfun : (qRat ((MStar : ℂ) * uStar) PStar ZStar).coeff affineChart =
          fun t ↦ (MStar : ℂ) * uStar * ratFun PStar ZStar t :=
        funext fun t ↦ coeff_qRat_affineChart _ _ _ t
      rw [hfun]
      simp only [ratFun_def]
      exact continuousAt_const.mul (((continuous_finsetProd _ fun j _ ↦
        continuous_homLin (ZStar j)).continuousAt).div
        ((continuous_finsetProd _ fun j _ ↦
          (continuous_homLin (PStar j)).pow 2).continuousAt) hdenRatStar)
    have heq_pt : (qRat ((MStar : ℂ) * uStar) PStar ZStar).coeff affineChart (evalA AStar) =
        qStar.1.coeff affineChart (evalA AStar) :=
      tendsto_nhds_unique (hr_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {evalA AStar}ᶜ)))
        ((hq_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {evalA AStar}ᶜ))).congr'
          (hall_aff (evalA AStar)).symm)
    rw [← heq_pt, coeff_qRat_affineChart]
  have hfp_lim : Tendsto (fun k ↦ (fourPoleQuadDiff (wSeq k) (μSeq k)).coeff affineChart zt)
      atTop (𝓝 ((fourPoleQuadDiff wStar μStar).coeff affineChart zt)) := by
    rw [hStar_coeff]
    refine hrat_lim.congr' ?_
    filter_upwards [hden_lim.eventually_ne hzt_den, hw_lim.eventually_ne hztw.symm] with k hdk hwk
    have heval_notP : (evalA (ASeq k) : OnePoint ℂ) ∉ (qSeq k).1.poleFinset := by
      intro hmem
      obtain ⟨j, hj⟩ := (hP_mem k _).mp hmem
      have hsm : ASeq k • (zt : OnePoint ℂ) = (evalA (ASeq k) : OnePoint ℂ) := by
        rw [OnePoint.smul_some_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hdk]
      have h01k : hDet (PSeq k 0) (PSeq k 1) ≠ 0 :=
        mt (hDet_eq_zero_iff (hP_unit k 0) (hP_unit k 1)).mp (fun h ↦ by cases hP_inj k h)
      have h12k : hDet (PSeq k 1) (PSeq k 2) ≠ 0 :=
        mt (hDet_eq_zero_iff (hP_unit k 1) (hP_unit k 2)).mp (fun h ↦ by cases hP_inj k h)
      have h02k : hDet (PSeq k 0) (PSeq k 2) ≠ 0 :=
        mt (hDet_eq_zero_iff (hP_unit k 0) (hP_unit k 2)).mp (fun h ↦ by cases hP_inj k h)
      have h23k : hDet (PSeq k 2) (PSeq k 3) ≠ 0 :=
        mt (hDet_eq_zero_iff (hP_unit k 2) (hP_unit k 3)).mp (fun h ↦ by cases hP_inj k h)
      fin_cases j
      · exact hzt0 (OnePoint.coe_injective (MulAction.injective (ASeq k)
          (hsm.trans (hj.symm.trans (mobOfThree_smul_zero h01k h12k h02k).symm))))
      · exact hzt1 (OnePoint.coe_injective (MulAction.injective (ASeq k)
          (hsm.trans (hj.symm.trans (mobOfThree_smul_one h01k h12k h02k).symm))))
      · exact OnePoint.coe_ne_infty zt (MulAction.injective (ASeq k)
          (hsm.trans (hj.symm.trans (mobOfThree_smul_infty h01k h12k h02k).symm)))
      · exact hwk.symm (OnePoint.coe_injective (MulAction.injective (ASeq k)
          (hsm.trans (hj.symm.trans (mobOfThree_smul_homCrossRatio h01k h12k h02k h23k).symm))))
    rw [← hpbSeq k, coeff_pullback_mobius (qSeq k).1 (ASeq k) hdk, hq_coeff k _ heval_notP]
  have hμ_lim : Tendsto μSeq atTop (𝓝 μStar) := by
    have hform : Tendsto (fun k ↦ 2 * zt + zt * (zt - 1) * (zt - wSeq k) *
        (-(4 * (Real.pi : ℂ) ^ 2) * (fourPoleQuadDiff (wSeq k) (μSeq k)).coeff affineChart zt -
          (1 / zt ^ 2 + 1 / (zt - 1) ^ 2 + 1 / (zt - wSeq k) ^ 2)))
        atTop (𝓝 (2 * zt + zt * (zt - 1) * (zt - wStar) *
          (-(4 * (Real.pi : ℂ) ^ 2) * (fourPoleQuadDiff wStar μStar).coeff affineChart zt -
            (1 / zt ^ 2 + 1 / (zt - 1) ^ 2 + 1 / (zt - wStar) ^ 2)))) := by
      refine tendsto_const_nhds.add
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hw_lim)).mul ?_)
      refine (tendsto_const_nhds.mul hfp_lim).sub (tendsto_const_nhds.add ?_)
      exact tendsto_const_nhds.div ((tendsto_const_nhds.sub hw_lim).pow 2)
        (pow_ne_zero 2 (sub_ne_zero.mpr hztw))
    rw [← mu_eq_of_fourPole_coeff hzt0 hzt1 hztw] at hform
    refine hform.congr' ?_
    filter_upwards [hw_lim.eventually_ne hztw.symm] with k hwk
    exact (mu_eq_of_fourPole_coeff hzt0 hzt1 hwk.symm).symm
  let pSeqL : ℕ → LegendreFourSimpleZeroStrebel := fun k ↦
    ⟨wSeq k, μSeq k, hw0Seq k, hw1Seq k, hstLSeq k⟩
  let pStarL : LegendreFourSimpleZeroStrebel := ⟨wStar, μStar, hw0Star, hw1Star, hstLStar⟩
  have hpL_lim : Tendsto pSeqL atTop (𝓝 pStarL) :=
    tendsto_legendreFourSimpleZeroStrebel_iff.mpr (hw_lim.prodMk_nhds hμ_lim)
  have hmk_lim : Tendsto (fun k ↦ StrebelFourSimpleZeroModuli.mk (pSeqL k))
      atTop (𝓝 (StrebelFourSimpleZeroModuli.mk pStarL)) :=
    continuous_quot_mk.continuousAt.tendsto.comp hpL_lim
  have hmodSeq' : ∀ k, StrebelFourSimpleZeroModuli.ofQuadDiff (qSeq k) =
      StrebelFourSimpleZeroModuli.mk (pSeqL k) := hmodSeq
  have hmodStar' : StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric gStar) =
      StrebelFourSimpleZeroModuli.mk pStarL := hmodStar
  simpa only [hmodSeq', hmodStar'] using hmk_lim

private lemma z₀_mem_slitPlaneOf {g : FourThreePiConeMetric} (B : SlitDevAtlas g) :
    B.z₀ ∈ slitPlaneOf B.s B.u := by
  rw [mem_slitPlaneOf_iff]
  intro i hi
  have hneg : B.z₀ - B.s i = -(‖B.s i - B.z₀‖ : ℂ) * B.u i := by
    linear_combination -B.s_sub_z₀ i
  have h1 : (B.z₀ - B.s i) * star (B.u i) = -(‖B.s i - B.z₀‖ : ℂ) := by
    rw [hneg, mul_assoc, B.u_mul_star i, mul_one]
  have hre : 0 ≤ ((B.z₀ - B.s i) * star (B.u i)).re := hi.1
  rw [h1] at hre
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  linarith [B.s_dist_pos i]

private lemma eventually_homLin_ne_on_closedBall {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {VSeq : ℕ → Fin 4 → ℂ × ℂ} {VStar : Fin 4 → ℂ × ℂ}
    (hVlim : Tendsto VSeq atTop (𝓝 VStar))
    (hVne : ∀ z ∈ closedBall z₀ r, ∀ j : Fin 4, homLin (VStar j) z ≠ 0) :
    ∀ᶠ k in atTop, ∀ z ∈ closedBall z₀ r, ∀ j : Fin 4, homLin (VSeq k j) z ≠ 0 := by
  have hmin : ∀ j : Fin 4, ∃ m > 0, ∀ z ∈ closedBall z₀ r, m ≤ ‖homLin (VStar j) z‖ :=
    fun j ↦ by
    obtain ⟨z₁, hz₁, hle⟩ := (isCompact_closedBall z₀ r).exists_isMinOn
      (nonempty_closedBall.mpr hr.le) (continuous_homLin (VStar j)).norm.continuousOn
    exact ⟨‖homLin (VStar j) z₁‖, norm_pos_iff.mpr (hVne z₁ hz₁ j), fun z hz ↦ hle hz⟩
  choose mf hmf_pos hmf_le using hmin
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty mf
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hmf_pos j
  let Rz : ℝ := ‖z₀‖ + r + 1
  let δ : ℝ := m / (2 * (Rz + 1))
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [hVlim.eventually (Metric.ball_mem_nhds VStar hδ_pos)] with k hk z hz j h0
  have hdist : dist (VSeq k j) (VStar j) < δ :=
    lt_of_le_of_lt (dist_le_pi_dist (VSeq k) VStar j) hk
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : ‖(VSeq k j).1 - (VStar j).1‖ < δ := by simpa [dist_eq_norm] using hdist.1
  have h2 : ‖(VSeq k j).2 - (VStar j).2‖ < δ := by simpa [dist_eq_norm] using hdist.2
  have hz_bd : ‖z‖ ≤ Rz := by
    have hzr : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
    linarith
  have hdiff : ‖homLin (VSeq k j) z - homLin (VStar j) z‖ ≤ m / 2 := by
    have heq : homLin (VSeq k j) z - homLin (VStar j) z =
        ((VSeq k j).2 - (VStar j).2) * z - ((VSeq k j).1 - (VStar j).1) := by
      rw [homLin_def, homLin_def]; ring
    rw [heq]
    calc ‖((VSeq k j).2 - (VStar j).2) * z - ((VSeq k j).1 - (VStar j).1)‖
        ≤ ‖(VSeq k j).2 - (VStar j).2‖ * ‖z‖ + ‖(VSeq k j).1 - (VStar j).1‖ := by
          simpa only [norm_mul] using
            norm_sub_le (((VSeq k j).2 - (VStar j).2) * z) ((VSeq k j).1 - (VStar j).1)
      _ ≤ δ * Rz + δ := by nlinarith [norm_nonneg z]
      _ = m / 2 := by simp only [δ]; field_simp [show Rz + 1 ≠ 0 by positivity]
  have hrev : ‖homLin (VStar j) z‖ ≤ ‖homLin (VSeq k j) z - homLin (VStar j) z‖ := by
    rw [h0, zero_sub, norm_neg]
  have hle_j : m ≤ ‖homLin (VStar j) z‖ :=
    (Finset.inf'_le mf (Finset.mem_univ j)).trans (hmf_le j z hz)
  linarith

private lemma one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma elim_M_top {M D₁ D₂ H₁ H₂ ρ₁ ρ₂ b : ℕ → ℝ}
    {D₁Star D₂Star H₁Star H₂Star ρ₁Star ρ₂Star : ℝ} {N₁ : ℕ}
    (hM_pos : ∀ k, 0 < M k) (hD₁_nn : ∀ k, 0 ≤ D₁ k) (hD₂_nn : ∀ k, 0 ≤ D₂ k)
    (hρ₁_pos : 0 < ρ₁Star) (hρ₂_pos : 0 < ρ₂Star) (hH_ne : H₁Star ≠ H₂Star)
    (hM_top : Tendsto M atTop atTop)
    (hρ₁_lim : Tendsto ρ₁ atTop (𝓝 ρ₁Star)) (hρ₂_lim : Tendsto ρ₂ atTop (𝓝 ρ₂Star))
    (hH₁_lim : Tendsto H₁ atTop (𝓝 H₁Star)) (hH₂_lim : Tendsto H₂ atTop (𝓝 H₂Star))
    (hD₁_lim : Tendsto D₁ atTop (𝓝 D₁Star)) (hD₂_lim : Tendsto D₂ atTop (𝓝 D₂Star))
    (hform₁ : ∀ k ≥ N₁, ρ₁ k = M k * D₁ k / (Real.cosh (b k + Real.sqrt (M k) * H₁ k)) ^ 2)
    (hform₂ : ∀ k ≥ N₁, ρ₂ k = M k * D₂ k / (Real.cosh (b k + Real.sqrt (M k) * H₂ k)) ^ 2) :
    False := by
  have hsqrt_top : Tendsto (fun k ↦ Real.sqrt (M k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hM_top
  let c₀ : ℝ := |H₁Star - H₂Star| / 2
  have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hH_ne))
  have hdiff_lim : Tendsto (fun k ↦ |H₁ k - H₂ k|) atTop (𝓝 |H₁Star - H₂Star|) :=
    continuous_abs.continuousAt.tendsto.comp (hH₁_lim.sub hH₂_lim)
  have hdiff_ev : ∀ᶠ k in atTop, c₀ ≤ |H₁ k - H₂ k| :=
    (hdiff_lim.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hH_ne))))).mono
      fun _ h ↦ h.le
  have hmin_lim : Tendsto (fun k ↦ min (ρ₁ k) (ρ₂ k)) atTop (𝓝 (min ρ₁Star ρ₂Star)) :=
    hρ₁_lim.min hρ₂_lim
  have hup_lim : Tendsto (fun k ↦ 24 * max (D₁ k) (D₂ k) / (c₀ ^ 3 * Real.sqrt (M k)))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun k ↦ 24 * max (D₁ k) (D₂ k)) atTop (𝓝 (24 * max D₁Star D₂Star)) :=
      tendsto_const_nhds.mul (hD₁_lim.max hD₂_lim)
    have hden : Tendsto (fun k ↦ c₀ ^ 3 * Real.sqrt (M k)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (pow_pos hc₀_pos 3) hsqrt_top
    exact hnum.div_atTop hden
  have hcosh_bound : ∀ (mVal D x : ℝ), 0 < mVal → 0 ≤ D → (c₀ / 2) * Real.sqrt mVal ≤ |x| →
      mVal * D / (Real.cosh x) ^ 2 ≤ 24 * D / (c₀ ^ 3 * Real.sqrt mVal) := by
    intro mVal D x hMp hDp hx
    have hsM : 0 < Real.sqrt mVal := Real.sqrt_pos.mpr hMp
    have ht_nonneg : 0 ≤ 2 * |x| := by positivity
    have hexp_cosh : Real.exp |x| / 2 ≤ Real.cosh x := by
      rw [Real.cosh_eq]
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]; linarith [Real.exp_pos (-x)]
      · rw [abs_of_neg hx0]; linarith [Real.exp_pos x]
    have hsq_cosh : Real.exp (2 * |x|) / 4 ≤ (Real.cosh x) ^ 2 := by
      have h1 : (Real.exp |x| / 2) ^ 2 ≤ (Real.cosh x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp_cosh 2
      have h2 : (Real.exp |x| / 2) ^ 2 = Real.exp (2 * |x|) / 4 := by
        rw [div_pow, sq, ← Real.exp_add, two_mul]; norm_num
      linarith
    have hpow_exp : (2 * |x|) ^ 3 / 6 ≤ Real.exp (2 * |x|) := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (2 * |x|) ht_nonneg 3
    have hcx : c₀ * Real.sqrt mVal ≤ 2 * |x| := by linarith
    have hcube : (c₀ * Real.sqrt mVal) ^ 3 / 24 ≤ (Real.cosh x) ^ 2 := by
      have h1 : (c₀ * Real.sqrt mVal) ^ 3 ≤ (2 * |x|) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hcx 3
      linarith
    have hcs_pos : 0 < (c₀ * Real.sqrt mVal) ^ 3 / 24 := by positivity
    have hstep : mVal * D / (Real.cosh x) ^ 2 ≤ mVal * D / ((c₀ * Real.sqrt mVal) ^ 3 / 24) :=
      div_le_div_of_nonneg_left (by positivity) hcs_pos hcube
    have halg : mVal * D / ((c₀ * Real.sqrt mVal) ^ 3 / 24) =
        24 * D / (c₀ ^ 3 * Real.sqrt mVal) := by
      have hsq : Real.sqrt mVal * Real.sqrt mVal = mVal := Real.mul_self_sqrt hMp.le
      rw [mul_pow]
      have hpow3 : Real.sqrt mVal ^ 3 = mVal * Real.sqrt mVal := by
        calc Real.sqrt mVal ^ 3 = (Real.sqrt mVal * Real.sqrt mVal) * Real.sqrt mVal := by ring
          _ = mVal * Real.sqrt mVal := by rw [hsq]
      rw [hpow3, div_div_eq_mul_div,
        show mVal * D * 24 = mVal * (24 * D) by ring,
        show c₀ ^ 3 * (mVal * Real.sqrt mVal) = mVal * (c₀ ^ 3 * Real.sqrt mVal) by ring,
        mul_div_mul_left _ _ hMp.ne']
    linarith
  have hle_ev : ∀ᶠ k in atTop,
      min (ρ₁ k) (ρ₂ k) ≤ 24 * max (D₁ k) (D₂ k) / (c₀ ^ 3 * Real.sqrt (M k)) := by
    filter_upwards [eventually_ge_atTop N₁, hdiff_ev] with k hk hdk
    let x₁ : ℝ := b k + Real.sqrt (M k) * H₁ k
    let x₂ : ℝ := b k + Real.sqrt (M k) * H₂ k
    have hMk : 0 < M k := hM_pos k
    have hsub_x : |x₁ - x₂| = Real.sqrt (M k) * |H₁ k - H₂ k| := by
      have : x₁ - x₂ = Real.sqrt (M k) * (H₁ k - H₂ k) := by simp only [x₁, x₂]; ring
      rw [this, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsum_abs : c₀ * Real.sqrt (M k) ≤ |x₁| + |x₂| := by
      calc c₀ * Real.sqrt (M k)
          ≤ |H₁ k - H₂ k| * Real.sqrt (M k) :=
            mul_le_mul_of_nonneg_right hdk (Real.sqrt_nonneg _)
        _ = |x₁ - x₂| := by rw [hsub_x, mul_comm]
        _ ≤ |x₁| + |x₂| := abs_sub x₁ x₂
    rcases le_or_gt ((c₀ / 2) * Real.sqrt (M k)) |x₁| with hx₁ | hx₁
    · calc min (ρ₁ k) (ρ₂ k) ≤ ρ₁ k := min_le_left _ _
        _ = M k * D₁ k / (Real.cosh x₁) ^ 2 := hform₁ k hk
        _ ≤ 24 * D₁ k / (c₀ ^ 3 * Real.sqrt (M k)) := hcosh_bound _ _ x₁ hMk (hD₁_nn k) hx₁
        _ ≤ 24 * max (D₁ k) (D₂ k) / (c₀ ^ 3 * Real.sqrt (M k)) := by gcongr; exact le_max_left _ _
    · have hx₂ : (c₀ / 2) * Real.sqrt (M k) ≤ |x₂| := by linarith
      calc min (ρ₁ k) (ρ₂ k) ≤ ρ₂ k := min_le_right _ _
        _ = M k * D₂ k / (Real.cosh x₂) ^ 2 := hform₂ k hk
        _ ≤ 24 * D₂ k / (c₀ ^ 3 * Real.sqrt (M k)) := hcosh_bound _ _ x₂ hMk (hD₂_nn k) hx₂
        _ ≤ 24 * max (D₁ k) (D₂ k) / (c₀ ^ 3 * Real.sqrt (M k)) := by gcongr; exact le_max_right _ _
  have hle0 : min ρ₁Star ρ₂Star ≤ 0 := le_of_tendsto_of_tendsto hmin_lim hup_lim hle_ev
  linarith [lt_min hρ₁_pos hρ₂_pos]

private lemma exists_bStar_of_M_pos {M D₁ H₁ ρ₁ b : ℕ → ℝ}
    {MStar D₁Star H₁Star ρ₁Star : ℝ} {N₁ : ℕ}
    (hρ₁_pos : 0 < ρ₁Star)
    (hM_lim : Tendsto M atTop (𝓝 MStar))
    (hρ₁_lim : Tendsto ρ₁ atTop (𝓝 ρ₁Star))
    (hH₁_lim : Tendsto H₁ atTop (𝓝 H₁Star))
    (hD₁_lim : Tendsto D₁ atTop (𝓝 D₁Star))
    (hform₁ : ∀ k ≥ N₁, ρ₁ k = M k * D₁ k / (Real.cosh (b k + Real.sqrt (M k) * H₁ k)) ^ 2) :
    ∃ (bStar : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun k ↦ b (ψ k + N₁)) atTop (𝓝 bStar) := by
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (M k)) atTop (𝓝 (Real.sqrt MStar)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hM_lim
  have hb_bd : ∃ C : ℝ, ∀ k ≥ N₁, |b k| ≤ C := by
    have hcosh_lim : Tendsto (fun k ↦ (Real.cosh (b k + Real.sqrt (M k) * H₁ k)) ^ 2) atTop
        (𝓝 (MStar * D₁Star / ρ₁Star)) := by
      have hq : Tendsto (fun k ↦ M k * D₁ k / ρ₁ k) atTop (𝓝 (MStar * D₁Star / ρ₁Star)) :=
        (hM_lim.mul hD₁_lim).div hρ₁_lim hρ₁_pos.ne'
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop N₁,
        hρ₁_lim.eventually (Ioi_mem_nhds (half_lt_self hρ₁_pos))] with k hk hρk
      have hρ_ne : ρ₁ k ≠ 0 := by linarith
      have hnum_ne : M k * D₁ k ≠ 0 := by
        intro h0; rw [hform₁ k hk, h0, zero_div] at hρ_ne; exact hρ_ne rfl
      rw [hform₁ k hk, div_div_eq_mul_div, mul_div_cancel_left₀ _ hnum_ne]
    let Lc : ℝ := MStar * D₁Star / ρ₁Star
    have hshift_lim : Tendsto (fun k ↦ Real.sqrt (M k) * H₁ k) atTop
        (𝓝 (Real.sqrt MStar * H₁Star)) := hsqrt_lim.mul hH₁_lim
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((hcosh_lim.eventually (Iio_mem_nhds (by linarith :
        Lc < Lc + 1))).and (hshift_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one)))
    let B0 : ℝ := 2 * (max (Lc + 1) 1) + (|Real.sqrt MStar * H₁Star| + 1)
    let B1 : ℝ := (Finset.range (max N₁ N₂ + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (fun k ↦ |b k|)
    refine ⟨max B0 B1, fun k hk ↦ ?_⟩
    by_cases hk2 : k < max N₁ N₂ + 1
    · exact (Finset.le_sup' (fun j ↦ |b j|) (Finset.mem_range.mpr hk2)).trans (le_max_right _ _)
    · have hk2' : N₂ ≤ k := by omega
      obtain ⟨hc_lt, hs_lt⟩ := hN₂ k hk2'
      let x : ℝ := b k + Real.sqrt (M k) * H₁ k
      have hcosh_le : Real.cosh x ≤ max (Lc + 1) 1 := by
        have h1 : 1 ≤ Real.cosh x := one_le_cosh_real x
        have h2 : (Real.cosh x) ^ 2 ≤ (max (Lc + 1) 1) ^ 2 := by
          have hle1 : Lc + 1 ≤ max (Lc + 1) 1 := le_max_left _ _
          have hm1 : 1 ≤ max (Lc + 1) 1 := le_max_right _ _
          nlinarith
        nlinarith [Real.cosh_pos x, le_max_right (Lc + 1) 1]
      have hx_le : |x| ≤ 2 * max (Lc + 1) 1 := by
        have hexp : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
        have hce : Real.exp |x| / 2 ≤ Real.cosh x := by
          rw [Real.cosh_eq]
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]; linarith [Real.exp_pos (-x)]
          · rw [abs_of_neg hx0]; linarith [Real.exp_pos x]
        linarith
      have hs_bd : |Real.sqrt (M k) * H₁ k| ≤ |Real.sqrt MStar * H₁Star| + 1 := by
        rw [Real.dist_eq] at hs_lt
        have := abs_sub_abs_le_abs_sub (Real.sqrt (M k) * H₁ k) (Real.sqrt MStar * H₁Star)
        linarith
      have hbk : |b k| ≤ |x| + |Real.sqrt (M k) * H₁ k| := by
        have : b k = x - Real.sqrt (M k) * H₁ k := by simp only [x]; ring
        rw [this]; exact abs_sub _ _
      exact (by linarith : |b k| ≤ B0).trans (le_max_left _ _)
  obtain ⟨Cb, hCb⟩ := hb_bd
  obtain ⟨bStar, -, ψ, hψ_mono, hb_lim⟩ :=
    (isCompact_Icc (a := -Cb) (b := Cb)).tendsto_subseq (x := fun k ↦ b (k + N₁)) (fun k ↦
      abs_le.mp (hCb (k + N₁) (Nat.le_add_left N₁ k)))
  exact ⟨bStar, ψ, hψ_mono, hb_lim⟩

private lemma devMap_of_M_pos {gStar : FourThreePiConeMetric} (B : SlitDevAtlas gStar)
    {z₀ : ℂ} {r MStar bStar : ℝ} (hr : 0 < r) (hMStar_pos : 0 < MStar)
    (hball_slit : ball z₀ r ⊆ slitPlaneOf B.s B.u)
    {PStar ZStar : Fin 4 → ℂ × ℂ} {uStar : ℂ} {HStar : ℂ → ℂ}
    (hHStar_diff : DifferentiableOn ℂ HStar (ball z₀ r))
    (hHStar_sq : ∀ z ∈ ball z₀ r,
      deriv HStar z ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) * uStar * ratFun PStar ZStar z)
    (hrat_eq : ∀ a b : ℚ, ((a : ℂ) + (b : ℂ) * I) ∈ ball z₀ r →
      gStar.1.density ((a : ℂ) + (b : ℂ) * I) =
        MStar * ‖deriv HStar ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 /
          (Real.cosh (bStar + Real.sqrt MStar * (HStar ((a : ℂ) + (b : ℂ) * I)).re)) ^ 2) :
    ∃ (W : GL (Fin 2) ℂ) (_ : IsSU2 W), ∀ z ∈ ball z₀ r,
      (qRat ((MStar : ℂ) * uStar) PStar ZStar).coeff affineChart z =
        quadDiffOfDev (fun t ↦ W • B.f t) z := by
  let sMS : ℝ := Real.sqrt MStar
  let fInf : ℂ → OnePoint ℂ := fun z ↦
    (Complex.exp ((bStar : ℂ) + (sMS : ℂ) * HStar z) : OnePoint ℂ)
  have hdens_star : ∀ z ∈ ball z₀ r,
      gStar.1.density z = MStar * ‖deriv HStar z‖ ^ 2 /
        (Real.cosh (bStar + sMS * (HStar z).re)) ^ 2 := by
    intro z hz
    have hcontL : ContinuousAt gStar.1.density z := by
      have hns : (z : OnePoint ℂ) ∉ gStar.1.divisor.support := B.slit_avoid z (hball_slit hz)
      have hpos_ev : ∀ᶠ w in 𝓝 z, 0 < gStar.1.density w := by
        have hopen : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹'
            (gStar.1.divisor.support : Set (OnePoint ℂ))ᶜ) :=
          gStar.1.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage
            OnePoint.continuous_coe
        exact Filter.mem_of_superset (hopen.mem_nhds hns) fun w hw ↦ gStar.1.density_pos w hw
      exact (Real.continuous_exp.continuousAt.comp
        (gStar.1.smooth_log_density z hns).continuousAt).congr
        (hpos_ev.mono fun _ hw ↦ Real.exp_log hw)
    have hcontR : ContinuousAt (fun w ↦ MStar * ‖deriv HStar w‖ ^ 2 /
        (Real.cosh (bStar + sMS * (HStar w).re)) ^ 2) z := by
      have hd_cont : ContinuousAt (deriv HStar) z :=
        (hHStar_diff.analyticOnNhd isOpen_ball z hz).deriv.continuousAt
      have hH_cont : ContinuousAt HStar z :=
        (hHStar_diff.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
      refine (continuousAt_const.mul (hd_cont.norm.pow 2)).div
        ((Real.continuous_cosh.pow 2).continuousAt.comp
          (continuousAt_const.add (continuousAt_const.mul
            (Complex.continuous_re.continuousAt.comp hH_cont))))
        (pow_ne_zero 2 (Real.cosh_pos _).ne')
    let D : Set ℂ := ball z₀ r ∩ range (fun p : ℚ × ℚ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
    have hcl : z ∈ closure D := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, ⟨hyB, hyε⟩, hyR⟩ := dense_gaussRat.inter_open_nonempty
        (ball z₀ r ∩ ball z ε) (isOpen_ball.inter isOpen_ball) ⟨z, hz, mem_ball_self hε⟩
      exact ⟨y, ⟨hyB, hyR⟩, by simpa [dist_comm] using hyε⟩
    have hne_bot : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    refine tendsto_nhds_unique (hcontL.tendsto.mono_left (nhdsWithin_le_nhds (s := D)))
      ((hcontR.tendsto.mono_left (nhdsWithin_le_nhds (s := D))).congr' ?_)
    refine eventually_nhdsWithin_of_forall fun w hw ↦ ?_
    rcases hw with ⟨hwB, ⟨⟨a, b⟩, rfl⟩⟩
    exact (hrat_eq a b hwB).symm
  have hder_exp : ∀ z ∈ ball z₀ r,
      deriv (fun w ↦ Complex.exp ((bStar : ℂ) + (sMS : ℂ) * HStar w)) z =
        Complex.exp ((bStar : ℂ) + (sMS : ℂ) * HStar z) * ((sMS : ℂ) * deriv HStar z) :=
    fun z hz ↦ ((((hHStar_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul
      (sMS : ℂ)).const_add (bStar : ℂ)).cexp).deriv
  have hfInf_dev : IsSphericalDevMap gStar.1.density fInf (ball z₀ r) := by
    refine ⟨fun z hz ↦ ?_, fun z hz _ ↦ ?_, fun _ _ h ↦ absurd h (OnePoint.coe_ne_infty _)⟩
    · exact ((OnePoint.contMDiff_coe (𝕜 := ℂ) _).mdifferentiableAt (by simp)).comp z
        (((differentiableAt_const (bStar : ℂ)).add
          ((differentiableAt_const (sMS : ℂ)).mul
            (hHStar_diff.differentiableAt (isOpen_ball.mem_nhds hz)))).cexp.mdifferentiableAt)
          |>.mdifferentiableWithinAt
    · have haff : affineChart ∘ fInf = fun w ↦ Complex.exp ((bStar : ℂ) + (sMS : ℂ) * HStar w) :=
        funext fun w ↦ OnePoint.affineChart_coe _
      have hnorm_sMS : ‖(sMS : ℂ)‖ ^ 2 = MStar := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hMStar_pos.le]
      rw [haff, OnePoint.affineChart_coe, hder_exp z hz, roundSphereDensity_exp_mul, norm_mul,
        mul_pow, hnorm_sMS, hdens_star z hz]
      simp
  have hρ_ball : ∀ z ∈ ball z₀ r, 0 < gStar.1.density z := fun z hz ↦
    gStar.1.density_pos z (B.slit_avoid z (hball_slit hz))
  obtain ⟨W, hW, hW_eq⟩ := psu2_rigidity_onePoint isOpen_ball (convex_ball z₀ r).isPreconnected
    ⟨z₀, mem_ball_self hr⟩ hρ_ball (B.f_dev.mono hball_slit) hfInf_dev
  refine ⟨W, hW, fun z hz ↦ ?_⟩
  have hev : (fun t ↦ W • B.f t) =ᶠ[𝓝 z] fInf :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun t ht ↦ (hW_eq t ht).symm
  rw [quadDiffOfDev_congr hev]
  change _ = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
    (deriv (affineChart ∘ fInf) z / affineChart (fInf z)) ^ 2
  have haff : affineChart ∘ fInf = fun w ↦ Complex.exp ((bStar : ℂ) + (sMS : ℂ) * HStar w) :=
    funext fun w ↦ OnePoint.affineChart_coe _
  have hsMS_sq : (sMS : ℂ) ^ 2 = (MStar : ℂ) := by exact_mod_cast Real.sq_sqrt hMStar_pos.le
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [haff, OnePoint.affineChart_coe, hder_exp z hz,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
    mul_pow, hsMS_sq, hHStar_sq z hz, coeff_qRat_affineChart]
  field_simp [hpi]

private lemma differentiableOn_const_mul_ratFun {c : ℂ} {P Z : Fin 4 → ℂ × ℂ} {s : Set ℂ}
    (hP : ∀ z ∈ s, ∀ j : Fin 4, homLin (P j) z ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ c * ratFun P Z z) s := fun z hz ↦ by
  have hden_ne : ∏ j : Fin 4, homLin (P j) z ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (hP z hz j)
  simp only [ratFun_def]
  exact ((differentiableAt_const _).mul
    (((HasDerivAt.fun_finsetProd fun j _ ↦
        (differentiable_homLin (Z j) z).hasDerivAt).differentiableAt).div
      ((HasDerivAt.fun_finsetProd fun j _ ↦
        ((differentiable_homLin (P j)).pow 2 z).hasDerivAt).differentiableAt)
        hden_ne)).differentiableWithinAt

private lemma exists_good_ball_of_slit {gStar : FourThreePiConeMetric} (B : SlitDevAtlas gStar)
    {PStar ZStar : Fin 4 → ℂ × ℂ} {uStar : ℂ}
    (hPStar_unit : ∀ j, isUnitVec (PStar j)) (hZStar_unit : ∀ j, isUnitVec (ZStar j))
    (huStar_ne : uStar ≠ 0) :
    ∃ (z₀ : ℂ) (r : ℝ), 0 < r ∧ closedBall z₀ r ⊆ slitPlaneOf B.s B.u ∧
      (∀ z ∈ closedBall z₀ r, z ≠ 0) ∧
      (∀ z ∈ closedBall z₀ r, ∀ j : Fin 4, homLin (PStar j) z ≠ 0) ∧
      (∀ z ∈ closedBall z₀ r, ∀ j : Fin 4, homLin (ZStar j) z ≠ 0) ∧
      -(4 * (Real.pi : ℂ) ^ 2) * uStar * ratFun PStar ZStar z₀ ≠ 0 ∧
      ∀ z ∈ closedBall z₀ r,
        ‖(-(4 * (Real.pi : ℂ) ^ 2) * uStar * ratFun PStar ZStar z) /
          (-(4 * (Real.pi : ℂ) ^ 2) * uStar * ratFun PStar ZStar z₀) - 1‖ ≤ 1 / 4 := by
  let FStar : ℂ → ℂ := fun z ↦ -(4 * (Real.pi : ℂ) ^ 2) * uStar * ratFun PStar ZStar z
  let Sbad : Set ℂ := {0} ∪
    ((↑) : ℂ → OnePoint ℂ) ⁻¹' (Set.range (fun j ↦ homPoint (PStar j)) ∪
      Set.range (fun j ↦ homPoint (ZStar j)))
  have hSbad_fin : Sbad.Finite :=
    (Set.finite_singleton 0).union
      (((Set.finite_range _).union (Set.finite_range _)).preimage OnePoint.coe_injective.injOn)
  have hslit_open : IsOpen (slitPlaneOf B.s B.u) := isOpen_slitPlaneOf B.s B.u
  have hz₀_ex : ∃ z₀ ∈ slitPlaneOf B.s B.u, z₀ ∉ Sbad := by
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hslit_open B.z₀ (z₀_mem_slitPlaneOf B)
    have hinf_ball : (ball B.z₀ ρ).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦
        B.z₀ + (((ρ / ((n : ℝ) + 2)) : ℝ) : ℂ)) (fun m n h ↦ ?_) (fun n ↦ ?_)
      · have h1 : (ρ / ((m : ℝ) + 2)) = (ρ / ((n : ℝ) + 2)) :=
          Complex.ofReal_injective (add_left_cancel h)
        have h2 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
          have hm : (m : ℝ) + 2 ≠ 0 := by positivity
          have hn : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hm, hn] at h1
          exact h1.symm
        exact_mod_cast (show (m : ℝ) = (n : ℝ) by linarith)
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) < (n : ℝ) + 2 := by linarith
        nlinarith
    obtain ⟨z₀, hz₀B, hz₀not⟩ := (hinf_ball.sdiff hSbad_fin).nonempty
    exact ⟨z₀, hρ_sub hz₀B, hz₀not⟩
  obtain ⟨z₀, hz₀_slit, hz₀_notbad⟩ := hz₀_ex
  have hFStar_ne : FStar z₀ ≠ 0 := by
    have hpi : -(4 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    simp only [FStar, ratFun_def]
    refine mul_ne_zero (mul_ne_zero hpi huStar_ne) (div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦
        hz₀_notbad (Or.inr (Or.inr ⟨j, ((homLin_eq_zero_iff (hZStar_unit j) z₀).mp h0).symm⟩)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 fun h0 ↦
        hz₀_notbad (Or.inr (Or.inl ⟨j, ((homLin_eq_zero_iff (hPStar_unit j) z₀).mp h0).symm⟩))))
  have hFStar_cont : ContinuousAt FStar z₀ := by
    have hden_ne : ∏ j : Fin 4, homLin (PStar j) z₀ ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 fun h0 ↦
        hz₀_notbad (Or.inr (Or.inl ⟨j, ((homLin_eq_zero_iff (hPStar_unit j) z₀).mp h0).symm⟩))
    simp only [FStar, ratFun_def]
    exact continuousAt_const.mul (((continuous_finsetProd _ fun j _ ↦
      continuous_homLin (ZStar j)).continuousAt).div
      ((continuous_finsetProd _ fun j _ ↦
        (continuous_homLin (PStar j)).pow 2).continuousAt) hden_ne)
  have hopen_good : slitPlaneOf B.s B.u ∩ Sbadᶜ ∩
      {z : ℂ | ‖FStar z / FStar z₀ - 1‖ < 1 / 4} ∈ 𝓝 z₀ := by
    refine Filter.inter_mem (Filter.inter_mem (hslit_open.mem_nhds hz₀_slit)
      (hSbad_fin.isClosed.isOpen_compl.mem_nhds hz₀_notbad)) ?_
    have hc : ContinuousAt (fun z ↦ ‖FStar z / FStar z₀ - 1‖) z₀ :=
      ((hFStar_cont.div_const (FStar z₀)).sub continuousAt_const).norm
    exact hc.eventually (Iio_mem_nhds (by simp [div_self hFStar_ne]))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hopen_good
  let r : ℝ := r₂ / 2
  have hr : 0 < r := half_pos hr₂_pos
  have hcb_sub : closedBall z₀ r ⊆ ball z₀ r₂ :=
    closedBall_subset_ball (by simp only [r]; linarith)
  have hcb_notbad : ∀ z ∈ closedBall z₀ r, z ∉ Sbad := fun z hz ↦ (hr₂_sub (hcb_sub hz)).1.2
  exact ⟨z₀, r, hr, fun z hz ↦ (hr₂_sub (hcb_sub hz)).1.1,
    fun z hz h0 ↦ hcb_notbad z hz (Or.inl h0),
    fun z hz j h0 ↦ hcb_notbad z hz
      (Or.inr (Or.inl ⟨j, ((homLin_eq_zero_iff (hPStar_unit j) z).mp h0).symm⟩)),
    fun z hz j h0 ↦ hcb_notbad z hz
      (Or.inr (Or.inr ⟨j, ((homLin_eq_zero_iff (hZStar_unit j) z).mp h0).symm⟩)),
    hFStar_ne, fun z hz ↦ (hr₂_sub (hcb_sub hz)).2.le⟩

private lemma tendsto_of_devMap_eqOn_ball {gStar : FourThreePiConeMetric} (B : SlitDevAtlas gStar)
    {W : GL (Fin 2) ℂ} (hW : IsSU2 W) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball_slit : ball z₀ r ⊆ slitPlaneOf B.s B.u)
    {qSeq : ℕ → {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}}
    {PSeq ZSeq : ℕ → Fin 4 → ℂ × ℂ} {PStar ZStar : Fin 4 → ℂ × ℂ}
    {MSeq : ℕ → ℝ} {MStar : ℝ} {uSeq : ℕ → ℂ} {uStar : ℂ}
    (hP_unit : ∀ k j, isUnitVec (PSeq k j)) (hPStar_unit : ∀ j, isUnitVec (PStar j))
    (hZStar_unit : ∀ j, isUnitVec (ZStar j))
    (hP_inj : ∀ k, Function.Injective (fun j ↦ homPoint (PSeq k j)))
    (hP_mem : ∀ k x, x ∈ (qSeq k).1.poleFinset ↔ ∃ j : Fin 4, homPoint (PSeq k j) = x)
    (hq_coeff : ∀ k (z : ℂ), (z : OnePoint ℂ) ∉ (qSeq k).1.poleFinset →
      (qSeq k).1.coeff affineChart z = (MSeq k : ℂ) * uSeq k * ratFun (PSeq k) (ZSeq k) z)
    (hP_lim : Tendsto PSeq atTop (𝓝 PStar)) (hZ_lim : Tendsto ZSeq atTop (𝓝 ZStar))
    (hM_lim : Tendsto MSeq atTop (𝓝 MStar)) (hMStar : 0 < MStar)
    (hu_lim : Tendsto uSeq atTop (𝓝 uStar)) (huStar : ‖uStar‖ = 1)
    (hqInf_eq : ∀ z ∈ ball z₀ r,
      (qRat ((MStar : ℂ) * uStar) PStar ZStar).coeff affineChart z =
        quadDiffOfDev (fun t ↦ W • B.f t) z) :
    Tendsto (fun k ↦ StrebelFourSimpleZeroModuli.ofQuadDiff (qSeq k))
      atTop (𝓝 (StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric gStar))) := by
  let B' : SlitDevAtlas gStar := B.conj W hW
  obtain ⟨hR', hall_aff', hord_eq'⟩ :=
    B.isDiagOrAntiDiag_conj_of_meromorphic_eqOn_ball hW
      (meromorphicAt_qRat ((MStar : ℂ) * uStar) PStar ZStar) hr hball_slit hqInf_eq
  have hanti' : ∀ i : Fin 4, IsAntiDiagSU2 (B'.R i) :=
    all_antiDiag_of_rat_limit B hW hP_unit hPStar_unit hZStar_unit hP_inj hP_mem hq_coeff
      hP_lim hZ_lim hM_lim hMStar hu_lim huStar hR' hall_aff' hord_eq'
  obtain ⟨hqB', hmetB'⟩ :=
    PaperLib.Geometry.StrebelDessinModuli.quadDiff_isStrebel_and_metric_eq B'
      (B.conj_A_inf_zero W hW) hanti'
  have hB'_eq_st : (strebelOfConeMetric gStar).1 = B'.quadDiff := by
    have h1 : strebelOfConeMetric gStar = ⟨B'.quadDiff, hqB'⟩ :=
      (congrArg strebelOfConeMetric hmetB'.symm).trans (strebelOfConeMetric_strebelConeMetric _)
    exact congrArg Subtype.val h1
  exact tendsto_ofQuadDiff_of_rat_limit hP_unit hPStar_unit hZStar_unit hP_inj hP_mem hq_coeff
    hP_lim hZ_lim hM_lim hMStar hu_lim huStar
    (fun z ↦ hB'_eq_st.symm ▸ hall_aff' z) (fun x ↦ hB'_eq_st.symm ▸ hord_eq' x)

private lemma exists_exp_density_on_ball (g : FourThreePiConeMetric)
    {z₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M) {P Z : Fin 4 → ℂ × ℂ} {u : ℂ} {H : ℂ → ℂ}
    (havoid : ∀ z ∈ ball z₀ r,
      (z : OnePoint ℂ) ∉ (strebelOfConeMetric g).1.poleFinset ∧
      (z : OnePoint ℂ) ∉ (strebelOfConeMetric g).1.zeroFinset)
    (hq_coeff : ∀ z : ℂ, (z : OnePoint ℂ) ∉ (strebelOfConeMetric g).1.poleFinset →
      (strebelOfConeMetric g).1.coeff affineChart z = (M : ℂ) * u * ratFun P Z z)
    (hH_diff : DifferentiableOn ℂ H (ball z₀ r))
    (hH_sq : ∀ z ∈ ball z₀ r, deriv H z ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) * u * ratFun P Z z) :
    ∃ b : ℝ, ∀ z ∈ ball z₀ r,
      g.1.density z = M * ‖deriv H z‖ ^ 2 / (Real.cosh (b + Real.sqrt M * (H z).re)) ^ 2 := by
  let sM : ℝ := Real.sqrt M
  have hHk_diff : DifferentiableOn ℂ (fun z ↦ (sM : ℂ) * H z) (ball z₀ r) :=
    hH_diff.const_mul (sM : ℂ)
  have hder : ∀ z ∈ ball z₀ r, deriv (fun t ↦ (sM : ℂ) * H t) z = (sM : ℂ) * deriv H z :=
    fun z hz ↦
      ((hH_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul (sM : ℂ)).deriv
  have hHk_sq : ∀ z ∈ ball z₀ r,
      (deriv (fun t ↦ (sM : ℂ) * H t) z) ^ 2 =
        -(4 * (Real.pi : ℂ) ^ 2) * (strebelOfConeMetric g).1.coeff affineChart z := by
    intro z hz
    have hsM_sq : (sM : ℂ) ^ 2 = (M : ℂ) := by exact_mod_cast Real.sq_sqrt hM.le
    rw [hder z hz, mul_pow, hsM_sq, hH_sq z hz, hq_coeff z (havoid z hz).1]
    ring
  obtain ⟨P₀, _, hst, _⟩ := (strebelOfConeMetric g).2
  let D : RingAtlas (strebelOfConeMetric g).1 P₀ := RingAtlas.ofIsStrebelOn hst
  have havoid' : ∀ z ∈ ball z₀ r,
      (z : OnePoint ℂ) ∉ P₀ ∧ (z : OnePoint ℂ) ∉ (strebelOfConeMetric g).1.zeroFinset :=
    fun z hz ↦ ⟨hst.poleFinset_eq ▸ (havoid z hz).1, (havoid z hz).2⟩
  obtain ⟨b, _, hdens⟩ := exists_exp_devMap_on_ball hst D hr havoid' hHk_diff hHk_sq
  refine ⟨b, fun z hz ↦ ?_⟩
  have hnorm_sM : ‖(sM : ℂ)‖ ^ 2 = M := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hM.le]
  have hre : ((sM : ℂ) * H z).re = sM * (H z).re := by simp
  have hd := hdens z hz
  rw [← strebelConeMetric_density_eq (strebelOfConeMetric g) hst D,
    strebelConeMetric_strebelOfConeMetric g, hder z hz, norm_mul, mul_pow, hnorm_sM, hre] at hd
  exact hd

private lemma rat_limit_of_M_pos {gSeq : ℕ → FourThreePiConeMetric} {gStar : FourThreePiConeMetric}
    {MSeq bSeq : ℕ → ℝ} {HSeq : ℕ → ℂ → ℂ} {HStar : ℂ → ℂ} {z₀ : ℂ} {r MStar bStar : ℝ}
    {N₀ N₁ : ℕ} {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ)
    (hcb_ne0 : ∀ z ∈ closedBall z₀ r, z ≠ 0)
    (hlim : ∀ a b : ℚ, ((a : ℂ) + (b : ℂ) * I) ≠ 0 →
      Tendsto (fun k ↦ (gSeq k).1.density ((a : ℂ) + (b : ℂ) * I))
        atTop (𝓝 (gStar.1.density ((a : ℂ) + (b : ℂ) * I))))
    (hM_shift : Tendsto (fun k ↦ MSeq (k + N₀)) atTop (𝓝 MStar))
    (hb_lim : Tendsto (fun k ↦ bSeq (ψ k + N₁)) atTop (𝓝 bStar))
    (hH_unif : TendstoUniformlyOn HSeq HStar atTop (ball z₀ r))
    (hdH_unif : TendstoUniformlyOn (fun k ↦ deriv (HSeq k)) (deriv HStar) atTop (ball z₀ r))
    (hbSeq : ∀ k ≥ N₁, ∀ z ∈ ball z₀ r,
      (gSeq (k + N₀)).1.density z =
        MSeq (k + N₀) * ‖deriv (HSeq k) z‖ ^ 2 /
          (Real.cosh (bSeq k + Real.sqrt (MSeq (k + N₀)) * (HSeq k z).re)) ^ 2) :
    ∀ a b : ℚ, ((a : ℂ) + (b : ℂ) * I) ∈ ball z₀ r →
      gStar.1.density ((a : ℂ) + (b : ℂ) * I) =
        MStar * ‖deriv HStar ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 /
          (Real.cosh (bStar + Real.sqrt MStar * (HStar ((a : ℂ) + (b : ℂ) * I)).re)) ^ 2 := by
  intro a b hzB
  let d : ℂ := (a : ℂ) + (b : ℂ) * I
  let idx : ℕ → ℕ := fun k ↦ ψ k + N₁
  have hidx_top : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat N₁).comp hψ_mono.tendsto_atTop
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (MSeq (k + N₀))) atTop (𝓝 (Real.sqrt MStar)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hM_shift
  have hLHS : Tendsto (fun k ↦ (gSeq (idx k + N₀)).1.density d) atTop (𝓝 (gStar.1.density d)) :=
    (hlim a b (hcb_ne0 d (ball_subset_closedBall hzB))).comp
      ((tendsto_add_atTop_nat N₀).comp hidx_top)
  have hRHS : Tendsto (fun k ↦ MSeq (idx k + N₀) * ‖deriv (HSeq (idx k)) d‖ ^ 2 /
      (Real.cosh (bSeq (idx k) + Real.sqrt (MSeq (idx k + N₀)) * (HSeq (idx k) d).re)) ^ 2)
      atTop (𝓝 (MStar * ‖deriv HStar d‖ ^ 2 /
        (Real.cosh (bStar + Real.sqrt MStar * (HStar d).re)) ^ 2)) := by
    have h1 := hM_shift.comp hidx_top
    have h2 := ((continuous_norm.pow 2).continuousAt.tendsto.comp
      (hdH_unif.tendsto_at hzB)).comp hidx_top
    have h3 := hsqrt_lim.comp hidx_top
    have h4 := (Complex.continuous_re.continuousAt.tendsto.comp
      (hH_unif.tendsto_at hzB)).comp hidx_top
    have hcosh_l := (Real.continuous_cosh.pow 2).continuousAt.tendsto.comp
      (hb_lim.add (h3.mul h4))
    exact (h1.mul h2).div hcosh_l (pow_ne_zero 2 (Real.cosh_pos _).ne')
  exact tendsto_nhds_unique hLHS
    (hRHS.congr fun k ↦ (hbSeq (idx k) (Nat.le_add_left N₁ (ψ k)) d hzB).symm)

private lemma tendsto_ofQuadDiff_of_PZu_tendsto
    {gSeq : ℕ → FourThreePiConeMetric} {gStar : FourThreePiConeMetric}
    (hinf : (∞ : OnePoint ℂ) ∉ gStar.1.divisor.support)
    (hlim : ∀ a b : ℚ, ((a : ℂ) + (b : ℂ) * I) ≠ 0 →
      Tendsto (fun k ↦ (gSeq k).1.density ((a : ℂ) + (b : ℂ) * I))
        atTop (𝓝 (gStar.1.density ((a : ℂ) + (b : ℂ) * I))))
    {PSeq ZSeq : ℕ → Fin 4 → ℂ × ℂ} {PStar ZStar : Fin 4 → ℂ × ℂ}
    {MSeq : ℕ → ℝ} {uSeq : ℕ → ℂ} {uStar : ℂ}
    (hP_unit : ∀ k j, isUnitVec (PSeq k j)) (hZ_unit : ∀ k j, isUnitVec (ZSeq k j))
    (hPStar_unit : ∀ j, isUnitVec (PStar j)) (hZStar_unit : ∀ j, isUnitVec (ZStar j))
    (hM_pos : ∀ k, 0 < MSeq k) (huStar : ‖uStar‖ = 1)
    (hP_inj : ∀ k, Function.Injective (fun j ↦ homPoint (PSeq k j)))
    (hP_mem : ∀ k x, x ∈ (strebelOfConeMetric (gSeq k)).1.poleFinset ↔
      ∃ j : Fin 4, homPoint (PSeq k j) = x)
    (hZ_mem : ∀ k x, x ∈ (strebelOfConeMetric (gSeq k)).1.zeroFinset ↔
      ∃ j : Fin 4, homPoint (ZSeq k j) = x)
    (hq_coeff : ∀ k (z : ℂ), (z : OnePoint ℂ) ∉ (strebelOfConeMetric (gSeq k)).1.poleFinset →
      (strebelOfConeMetric (gSeq k)).1.coeff affineChart z =
        (MSeq k : ℂ) * uSeq k * ratFun (PSeq k) (ZSeq k) z)
    (hP_lim : Tendsto PSeq atTop (𝓝 PStar)) (hZ_lim : Tendsto ZSeq atTop (𝓝 ZStar))
    (hu_lim : Tendsto uSeq atTop (𝓝 uStar))
    (htri : Tendsto MSeq atTop (𝓝 0) ∨ Tendsto MSeq atTop atTop ∨
      ∃ MStar > 0, Tendsto MSeq atTop (𝓝 MStar)) :
    Tendsto (fun k ↦ StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric (gSeq k)))
      atTop (𝓝 (StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric gStar))) := by
  have huStar_ne : uStar ≠ 0 := by intro h0; simp [h0] at huStar
  obtain ⟨B⟩ := exists_slitDevAtlas gStar hinf
  obtain ⟨z₀, r, hr, hcb_slit, hcb_ne0, hPStar_den_ne, hZStar_den_ne, hFStar_ne, hcb_close⟩ :=
    exists_good_ball_of_slit B hPStar_unit hZStar_unit huStar_ne
  let FStar : ℂ → ℂ := fun z ↦ -(4 * (Real.pi : ℂ) ^ 2) * uStar * ratFun PStar ZStar z
  let FSeq : ℕ → ℂ → ℂ := fun k z ↦
    -(4 * (Real.pi : ℂ) ^ 2) * uSeq k * ratFun (PSeq k) (ZSeq k) z
  have hev_avoid : ∀ᶠ k in atTop, ∀ z ∈ closedBall z₀ r,
      (z : OnePoint ℂ) ∉ (strebelOfConeMetric (gSeq k)).1.poleFinset ∧
      (z : OnePoint ℂ) ∉ (strebelOfConeMetric (gSeq k)).1.zeroFinset := by
    filter_upwards [eventually_homLin_ne_on_closedBall hr hP_lim hPStar_den_ne,
      eventually_homLin_ne_on_closedBall hr hZ_lim hZStar_den_ne] with k hPk hZk z hz
    exact ⟨fun hmem ↦ by
        obtain ⟨j, hj⟩ := (hP_mem k _).mp hmem
        exact hPk z hz j ((homLin_eq_zero_iff (hP_unit k j) z).mpr hj.symm),
      fun hmem ↦ by
        obtain ⟨j, hj⟩ := (hZ_mem k _).mp hmem
        exact hZk z hz j ((homLin_eq_zero_iff (hZ_unit k j) z).mpr hj.symm)⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_avoid
  have hFStar_diff : DifferentiableOn ℂ FStar (ball z₀ r) :=
    differentiableOn_const_mul_ratFun fun z hz j ↦ hPStar_den_ne z (ball_subset_closedBall hz) j
  have hFSeq'_diff : ∀ k, DifferentiableOn ℂ (FSeq (k + N₀)) (ball z₀ r) := fun k ↦
    differentiableOn_const_mul_ratFun fun z hz j h0 ↦
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k) z (ball_subset_closedBall hz)).1
        ((hP_mem (k + N₀) _).mpr ⟨j, ((homLin_eq_zero_iff (hP_unit (k + N₀) j) z).mp h0).symm⟩)
  have hF_unif : TendstoUniformlyOn (fun k ↦ FSeq (k + N₀)) FStar atTop (closedBall z₀ r) :=
    fun u hu ↦ (tendsto_add_atTop_nat N₀).eventually
      (tendstoUniformlyOn_ratFun hr hP_lim hZ_lim
        (hu_lim.const_mul (-(4 * (Real.pi : ℂ) ^ 2))) hPStar_den_ne u hu)
  obtain ⟨N₁, HSeq, HStar, hHStar_diff, hHStar_sq, hHSeq_spec, hH_unif, hdH_unif⟩ :=
    exists_uniform_sqrt_primitive hr hFSeq'_diff hFStar_diff hFStar_ne hcb_close hF_unif
  have hex_b : ∀ k, ∃ b : ℝ, k ≥ N₁ → ∀ z ∈ ball z₀ r,
      (gSeq (k + N₀)).1.density z =
        MSeq (k + N₀) * ‖deriv (HSeq k) z‖ ^ 2 /
          (Real.cosh (b + Real.sqrt (MSeq (k + N₀)) * (HSeq k z).re)) ^ 2 := fun k ↦ by
    by_cases hk : k ≥ N₁
    · obtain ⟨b, hb⟩ := exists_exp_density_on_ball (gSeq (k + N₀)) hr (hM_pos (k + N₀))
        (fun z hz ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k) z (ball_subset_closedBall hz))
        (hq_coeff (k + N₀)) (hHSeq_spec k hk).1 (hHSeq_spec k hk).2
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  obtain ⟨bSeq, hbSeq⟩ := Classical.skolem.mp hex_b
  have hdHStar_ne : deriv HStar z₀ ≠ 0 := by
    intro h0
    have := hHStar_sq z₀ (mem_ball_self hr)
    rw [h0, zero_pow two_ne_zero] at this
    exact hFStar_ne this.symm
  obtain ⟨a₁, b₁, a₂, b₂, hd₁_ball, hd₂_ball, hre_ne⟩ :=
    exists_two_rat_re_ne hr hHStar_diff hdHStar_ne
  let d₁ : ℂ := (a₁ : ℂ) + (b₁ : ℂ) * I
  let d₂ : ℂ := (a₂ : ℂ) + (b₂ : ℂ) * I
  have hρ₁_pos : 0 < gStar.1.density d₁ :=
    gStar.1.density_pos d₁ (B.slit_avoid d₁ (hcb_slit (ball_subset_closedBall hd₁_ball)))
  have hρ₂_pos : 0 < gStar.1.density d₂ :=
    gStar.1.density_pos d₂ (B.slit_avoid d₂ (hcb_slit (ball_subset_closedBall hd₂_ball)))
  have hρ₁_lim : Tendsto (fun k ↦ (gSeq (k + N₀)).1.density d₁) atTop (𝓝 (gStar.1.density d₁)) :=
    (hlim a₁ b₁ (hcb_ne0 d₁ (ball_subset_closedBall hd₁_ball))).comp (tendsto_add_atTop_nat N₀)
  have hρ₂_lim : Tendsto (fun k ↦ (gSeq (k + N₀)).1.density d₂) atTop (𝓝 (gStar.1.density d₂)) :=
    (hlim a₂ b₂ (hcb_ne0 d₂ (ball_subset_closedBall hd₂_ball))).comp (tendsto_add_atTop_nat N₀)
  have hH₁_lim : Tendsto (fun k ↦ (HSeq k d₁).re) atTop (𝓝 (HStar d₁).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hH_unif.tendsto_at hd₁_ball)
  have hH₂_lim : Tendsto (fun k ↦ (HSeq k d₂).re) atTop (𝓝 (HStar d₂).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hH_unif.tendsto_at hd₂_ball)
  have hdH₁_lim : Tendsto (fun k ↦ ‖deriv (HSeq k) d₁‖ ^ 2) atTop (𝓝 (‖deriv HStar d₁‖ ^ 2)) :=
    ((continuous_norm.pow 2).continuousAt.tendsto).comp (hdH_unif.tendsto_at hd₁_ball)
  have hdH₂_lim : Tendsto (fun k ↦ ‖deriv (HSeq k) d₂‖ ^ 2) atTop (𝓝 (‖deriv HStar d₂‖ ^ 2)) :=
    ((continuous_norm.pow 2).continuousAt.tendsto).comp (hdH_unif.tendsto_at hd₂_ball)
  rcases htri with hM_zero | hM_top | ⟨MStar, hMStar_pos, hM_lim⟩
  · exfalso
    have hprod_lim : Tendsto (fun k ↦ MSeq (k + N₀) * ‖deriv (HSeq k) d₁‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hM_zero.comp (tendsto_add_atTop_nat N₀)).mul hdH₁_lim
    have hle_ev : ∀ᶠ k in atTop,
        (gSeq (k + N₀)).1.density d₁ ≤ MSeq (k + N₀) * ‖deriv (HSeq k) d₁‖ ^ 2 := by
      filter_upwards [eventually_ge_atTop N₁] with k hk
      rw [hbSeq k hk d₁ hd₁_ball]
      have h1 := one_le_cosh_real (bSeq k + Real.sqrt (MSeq (k + N₀)) * (HSeq k d₁).re)
      exact div_le_self (mul_nonneg (hM_pos _).le (sq_nonneg _))
        (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h1 2)
    exact not_le.mpr hρ₁_pos (le_of_tendsto_of_tendsto hρ₁_lim hprod_lim hle_ev)
  · exfalso
    exact elim_M_top (fun k ↦ hM_pos (k + N₀)) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      hρ₁_pos hρ₂_pos hre_ne (hM_top.comp (tendsto_add_atTop_nat N₀))
      hρ₁_lim hρ₂_lim hH₁_lim hH₂_lim hdH₁_lim hdH₂_lim
      (fun k hk ↦ hbSeq k hk d₁ hd₁_ball) (fun k hk ↦ hbSeq k hk d₂ hd₂_ball)
  · have hM_shift : Tendsto (fun k ↦ MSeq (k + N₀)) atTop (𝓝 MStar) :=
      hM_lim.comp (tendsto_add_atTop_nat N₀)
    obtain ⟨bStar, ψ, hψ_mono, hb_lim⟩ :=
      exists_bStar_of_M_pos hρ₁_pos hM_shift hρ₁_lim hH₁_lim hdH₁_lim
        (fun k hk ↦ hbSeq k hk d₁ hd₁_ball)
    have hrat_eq := rat_limit_of_M_pos hψ_mono hcb_ne0 hlim hM_shift hb_lim hH_unif hdH_unif hbSeq
    have hball_slit : ball z₀ r ⊆ slitPlaneOf B.s B.u := ball_subset_closedBall.trans hcb_slit
    obtain ⟨W, hW, hqInf_eq⟩ := devMap_of_M_pos B hr hMStar_pos hball_slit hHStar_diff hHStar_sq
      hrat_eq
    exact tendsto_of_devMap_eqOn_ball B hW hr hball_slit
      hP_unit hPStar_unit hZStar_unit hP_inj hP_mem hq_coeff
      hP_lim hZ_lim hM_lim hMStar_pos hu_lim huStar hqInf_eq

private lemma tendsto_ofQuadDiff_of_tendsto_rat_of_infty_notMem
    (gSeq : ℕ → FourThreePiConeMetric) (gStar : FourThreePiConeMetric)
    (hinf : (∞ : OnePoint ℂ) ∉ gStar.1.divisor.support)
    (hlim : ∀ a b : ℚ, ((a : ℂ) + (b : ℂ) * I) ≠ 0 →
      Tendsto (fun n ↦ (gSeq n).1.density ((a : ℂ) + (b : ℂ) * I))
        atTop (𝓝 (gStar.1.density ((a : ℂ) + (b : ℂ) * I)))) :
    Tendsto (fun n ↦ StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric (gSeq n)))
      atTop (𝓝 (StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric gStar))) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hex_param : ∀ k, ∃ (P Z : Fin 4 → ℂ × ℂ) (M : ℝ) (u : ℂ),
      (∀ j, isUnitVec (P j)) ∧ (∀ j, isUnitVec (Z j)) ∧ 0 < M ∧ ‖u‖ = 1 ∧
      Function.Injective (fun j ↦ homPoint (P j)) ∧
      (∀ x : OnePoint ℂ, x ∈ (strebelOfConeMetric (gSeq (ns k))).1.poleFinset ↔
        ∃ j : Fin 4, homPoint (P j) = x) ∧
      (∀ x : OnePoint ℂ, x ∈ (strebelOfConeMetric (gSeq (ns k))).1.zeroFinset ↔
        ∃ j : Fin 4, homPoint (Z j) = x) ∧
      (∀ z : ℂ, (z : OnePoint ℂ) ∉ (strebelOfConeMetric (gSeq (ns k))).1.poleFinset →
        (strebelOfConeMetric (gSeq (ns k))).1.coeff affineChart z =
          (M : ℂ) * u * ratFun P Z z) := fun k ↦ by
    obtain ⟨P₀, hP₀_card, hst, _⟩ := (strebelOfConeMetric (gSeq (ns k))).2
    have hPeq := hst.poleFinset_eq
    obtain ⟨_, P, Z, M, u, h1, h2, h3, h4, h5, h6, h7, _, h9⟩ :=
      exists_rat_param hst.meromorphicAt hst.order_ne_top
        (fun x hx ↦ hst.holomorphicAt_of_notMem (hPeq ▸ hx))
        (fun x hx ↦ (hst.isStrebelRingPole (hPeq ▸ hx)).2.2.1)
        (hPeq ▸ hP₀_card)
    exact ⟨P, Z, M, u, h1, h2, h3, h4, h5, h6, h7, h9⟩
  choose P₁ Z₁ M₁ u₁ hP₁_unit hZ₁_unit hM₁_pos hu₁_norm hP₁_inj hP₁_mem hZ₁_mem hq₁_coeff
    using hex_param
  let K_P : Set (Fin 4 → ℂ × ℂ) := Set.univ.pi fun _ ↦ {v : ℂ × ℂ | isUnitVec v}
  have hcomp_prod : IsCompact (K_P ×ˢ (K_P ×ˢ Metric.sphere (0 : ℂ) 1)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_isUnitVec).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_isUnitVec).prod (isCompact_sphere 0 1))
  have hmem_prod : ∀ k, (P₁ k, (Z₁ k, u₁ k)) ∈ K_P ×ˢ (K_P ×ˢ Metric.sphere (0 : ℂ) 1) := fun k ↦
    ⟨fun j _ ↦ hP₁_unit k j, fun j _ ↦ hZ₁_unit k j, by simpa using hu₁_norm k⟩
  obtain ⟨⟨PStar, ZStar, uStar⟩, ⟨hPStar_K, hZStar_K, huStar_S1⟩, φ₁, hφ₁, hlim_PZu⟩ :=
    hcomp_prod.tendsto_subseq hmem_prod
  obtain ⟨φ₂, hφ₂, htri⟩ := trichotomy_pos_seq (fun k ↦ hM₁_pos (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁.comp hφ₂
  refine ⟨φ, tendsto_ofQuadDiff_of_PZu_tendsto hinf
    (fun a b hab ↦ ((hlim a b hab).comp hns).comp hφ_mono.tendsto_atTop)
    (fun k j ↦ hP₁_unit (φ k) j) (fun k j ↦ hZ₁_unit (φ k) j)
    (fun j ↦ hPStar_K j (mem_univ j)) (fun j ↦ hZStar_K j (mem_univ j))
    (fun k ↦ hM₁_pos (φ k)) (by simpa using huStar_S1)
    (fun k ↦ hP₁_inj (φ k)) (fun k x ↦ hP₁_mem (φ k) x) (fun k x ↦ hZ₁_mem (φ k) x)
    (fun k z hz ↦ hq₁_coeff (φ k) z hz)
    ((continuous_fst.continuousAt.tendsto.comp hlim_PZu).comp hφ₂.tendsto_atTop)
    ((continuous_fst.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hlim_PZu)).comp hφ₂.tendsto_atTop)
    ((continuous_snd.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hlim_PZu)).comp hφ₂.tendsto_atTop) htri⟩

/-! ### 6. General Sequential Continuity via Rational-Shift Möbius Pullback -/

private lemma density_pullback_eq_uncond (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ) {z : ℂ}
    (hd : A 1 0 * z + A 1 1 ≠ 0) :
    (g.pullback A).density z =
      g.density ((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)) *
        ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det / (A 1 0 * z + A 1 1) ^ 2‖ ^ 2 := by
  by_cases hns : A • (z : OnePoint ℂ) ∉ g.divisor.support
  · exact g.density_pullback_of_den_ne_zero A hns hd
  · push Not at hns
    have hz_supp : (z : OnePoint ℂ) ∈ (g.pullback A).divisor.support := by
      rwa [Finsupp.mem_support_iff, ConeSphericalMetric.divisor_pullback_apply,
        ← Finsupp.mem_support_iff]
    have hsm : A • (z : OnePoint ℂ) = (((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : ℂ) :
        OnePoint ℂ) := by
      rw [OnePoint.smul_some_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    rw [(g.pullback A).density_eq_zero z hz_supp, g.density_eq_zero _ (hsm ▸ hns), zero_mul]

/-- If a sequence of `(3π, 3π, 3π, 3π)` cone spherical metrics `gSeq n` converges pointwise on the
Gaussian-rational grid `ℚ + i ℚ` to `gStar`, then the moduli classes of the corresponding Strebel
differentials `strebelOfConeMetric (gSeq n)` converge to that of `strebelOfConeMetric gStar`. -/
theorem tendsto_ofQuadDiff_of_tendsto_rat
    (gSeq : ℕ → FourThreePiConeMetric) (gStar : FourThreePiConeMetric)
    (hlim : ∀ a b : ℚ, Tendsto (fun n ↦ (gSeq n).1.density ((a : ℂ) + (b : ℂ) * I))
      atTop (𝓝 (gStar.1.density ((a : ℂ) + (b : ℂ) * I)))) :
    Tendsto (fun n ↦ StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric (gSeq n)))
      atTop (𝓝 (StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric gStar))) := by
  -- Pick a rational `a₀ : ℚ` avoiding `gStar.1.divisor.support` and pull back by `z ↦ a₀ + z⁻¹`.
  have hex_a0 : ∃ a₀ : ℚ, ((a₀ : ℂ) : OnePoint ℂ) ∉ gStar.1.divisor.support := by
    let S : Set ℚ := (fun a : ℚ ↦ ((a : ℂ) : OnePoint ℂ)) ⁻¹'
      (gStar.1.divisor.support : Set (OnePoint ℂ))
    have hS_fin : S.Finite := gStar.1.divisor.support.finite_toSet.preimage
      (OnePoint.coe_injective.comp Rat.cast_injective).injOn
    obtain ⟨a₀, _, ha₀⟩ := (Set.infinite_univ.sdiff hS_fin).nonempty
    exact ⟨a₀, ha₀⟩
  obtain ⟨a₀, ha₀⟩ := hex_a0
  let A : GL (Fin 2) ℂ := mkGL2 (a₀ : ℂ) 1 1 0 (by norm_num)
  have hA_inf : A • (∞ : OnePoint ℂ) = ((a₀ : ℂ) : OnePoint ℂ) := by
    rw [OnePoint.smul_infty_eq_ite]; simp [A]
  have hinf_pb : (∞ : OnePoint ℂ) ∉ (gStar.pullback A).1.divisor.support := by
    rw [FourThreePiConeMetric.val_pullback, Finsupp.mem_support_iff,
      ConeSphericalMetric.divisor_pullback_apply, hA_inf, ← Finsupp.mem_support_iff]
    exact ha₀
  have hlim_pb : ∀ a b : ℚ, ((a : ℂ) + (b : ℂ) * I) ≠ 0 →
      Tendsto (fun n ↦ ((gSeq n).pullback A).1.density ((a : ℂ) + (b : ℂ) * I))
        atTop (𝓝 ((gStar.pullback A).1.density ((a : ℂ) + (b : ℂ) * I))) := by
    intro a b hz0
    let z : ℂ := (a : ℂ) + (b : ℂ) * I
    have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := by
      intro h0
      have hr : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 0 := by exact_mod_cast h0
      have ha : (a : ℝ) = 0 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
      have hb : (b : ℝ) = 0 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
      have haq : a = 0 := by exact_mod_cast ha
      have hbq : b = 0 := by exact_mod_cast hb
      exact hz0 (by simp [haq, hbq])
    let a' : ℚ := a₀ + a / (a ^ 2 + b ^ 2)
    let b' : ℚ := -(b / (a ^ 2 + b ^ 2))
    have hAz_den : A 1 0 * z + A 1 1 ≠ 0 := by simpa [A, z] using hz0
    have hAz_val : (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) = (a' : ℂ) + (b' : ℂ) * I := by
      have h1 : (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) = ((a₀ : ℂ) * z + 1) / z := by
        simp [A]
      rw [h1]
      have habC : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hab_ne
      have hz_conj : z * ((a : ℂ) - (b : ℂ) * I) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
        simp only [z]; ring_nf; rw [Complex.I_sq]; ring
      have hinv : (1 : ℂ) / z = ((a : ℂ) - (b : ℂ) * I) / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
        rw [div_eq_div_iff hz0 habC]; linear_combination -hz_conj
      calc ((a₀ : ℂ) * z + 1) / z = (a₀ : ℂ) + 1 / z := by
            rw [add_div, mul_div_cancel_right₀ _ hz0]
        _ = (a₀ : ℂ) + ((a : ℂ) - (b : ℂ) * I) / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by rw [hinv]
        _ = (a' : ℂ) + (b' : ℂ) * I := by
          simp only [a', b']; push_cast; field_simp [habC]; ring
    have hpb_eq : ∀ g : FourThreePiConeMetric,
        (g.pullback A).1.density z =
          g.1.density ((a' : ℂ) + (b' : ℂ) * I) *
            ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det / (A 1 0 * z + A 1 1) ^ 2‖ ^ 2 := fun g ↦ by
      rw [FourThreePiConeMetric.val_pullback, density_pullback_eq_uncond g.1 A hAz_den, hAz_val]
    simp only [z] at hpb_eq
    simpa only [hpb_eq] using (hlim a' b').mul_const _
  have hof_pb : ∀ g : FourThreePiConeMetric,
      StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric (g.pullback A)) =
        StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric g) := fun g ↦ by
    rw [StrebelFourSimpleZeroModuli.ofQuadDiff_eq_iff]
    exact QuadraticDifferential.IsMobiusEquiv.symm ⟨A, strebelOfConeMetric_pullback g A⟩
  have hres := tendsto_ofQuadDiff_of_tendsto_rat_of_infty_notMem
    (fun n ↦ (gSeq n).pullback A) (gStar.pullback A) hinf_pb hlim_pb
  simpa only [hof_pb] using hres

end TauCeti.RiemannSurface
