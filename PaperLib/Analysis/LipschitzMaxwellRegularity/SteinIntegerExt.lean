module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinMollify

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integer-Order Stein Epigraph Sobolev Extension

This module upgrades the smooth epigraph extension theorem from `SteinSmoothExt` to arbitrary
bounded-support real $H^k(\mathrm{epi}(\varphi))$ Sobolev jets by approximating with the
cone-shifted smooth mollifiers from `SteinMollify` and passing to the $L^2(\mathbb{R}^3)$ limit
via Hilbert completeness.

## Main declarations

* `MeasureTheory.steinEpigraphExt_sub_ae`: almost-everywhere subtraction linearity of
  `steinEpigraphExt` on $L^2(\mathrm{epi}(\varphi))$.
* `MeasureTheory.steinEpigraphExt_integer_jet`: integer-order epigraph Sobolev extension with
  exact-order homogeneous $L^2$ derivative bounds whenever $k + 1 \le N$.
-/

public section

noncomputable section

namespace MeasureTheory

section SteinIntegerExtension

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-- Cauchy-Schwarz inequality in $L^2(\mathbb{R}^3)$: $|\int f g| \le \|f\|_{L^2} \|g\|_{L^2}$. -/
private lemma abs_integral_mul_le_lpNorm_mul {f g : Euclid3 → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ x : Euclid3, f x * g x| ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  have hinner : ⟪hg.toLp g, hf.toLp f⟫_ℝ = ∫ x : Euclid3, f x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [RCLike.inner_apply, hfx, hgx]
  rw [← hinner]
  calc |⟪hg.toLp g, hf.toLp f⟫_ℝ|
      ≤ ‖hg.toLp g‖ * ‖hf.toLp f‖ := abs_real_inner_le_norm _ _
    _ = lpNorm f 2 volume * lpNorm g 2 volume := by
        rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm, mul_comm]

/-- Almost-everywhere congruence for real `lpNorm`. -/
private lemma lpNorm_congr_ae' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (h : f =ᵐ[μ] g) : lpNorm f 2 μ = lpNorm g 2 μ := by
  rw [← toReal_eLpNorm, eLpNorm_congr_ae h, toReal_eLpNorm]

/-- Almost-everywhere subtraction linearity of `steinEpigraphExt` on $L^2(\mathrm{epi}(\varphi))$.
-/
theorem steinEpigraphExt_sub_ae {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (N : ℕ) {f g : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (epigraph3 φ)))
    (hg : MemLp g 2 (volume.restrict (epigraph3 φ))) :
    steinEpigraphExt φ M N (f - g) =ᵐ[volume]
      steinEpigraphExt φ M N f - steinEpigraphExt φ M N g := by
  have hsub : f - g = f + (-1 : ℝ) • g := by ext x; simp [sub_eq_add_neg]
  rw [hsub]
  refine (steinEpigraphExt_add_ae hM hφ N hf (hg.const_smul (-1))).trans ?_
  refine EventuallyEq.of_eq (funext fun x ↦ ?_)
  rw [Pi.add_apply, Pi.sub_apply, steinEpigraphExt_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Integer-order Stein epigraph Sobolev extension with exact-order homogeneous $L^2$ derivative
bounds for any bounded-support $H^k(\mathrm{epi}(\varphi))$ jet whenever `k + 1 ≤ N`. -/
theorem steinEpigraphExt_integer_jet {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (k N : ℕ) (hkN : k + 1 ≤ N) :
    ∃ C ≥ 0, ∀ (u : Euclid3 → ℝ) (U : multiIndicesLe 3 k → Euclid3 → ℝ),
      HasRealSobolevJetOn (epigraph3 φ) k u U →
      (∃ R : ℝ, ∀ᵐ x ∂volume.restrict (epigraph3 φ), R < ‖x‖ → u x = 0) →
      ∃ U_ext : multiIndicesLe 3 k → Euclid3 → ℝ,
        HasRealSobolevJetOn univ k (steinEpigraphExt φ M N u) U_ext ∧
        (∀ α : multiIndicesLe 3 k, U_ext α =ᵐ[volume.restrict (epigraph3 φ)] U α) ∧
        ∀ (m : ℕ) (hm : m ≤ k) (α : multiIndicesLe 3 k), multiIndexAbs α.1 = m →
          lpNorm (U_ext α) 2 volume ≤
            C * ∑ γ : multiIndicesEq 3 m,
              lpNorm (U ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans hm)⟩) 2
                (volume.restrict (epigraph3 φ)) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  obtain ⟨C, hC_nn, hsmooth⟩ := steinEpigraphExt_smooth_deriv_jet hM hφ k N hkN
  obtain ⟨C₀, hC₀_nn, hl2_ext⟩ := steinEpigraphExt_l2_bound hM hφ N
  refine ⟨C, hC_nn, fun u U hjet ⟨R, hR⟩ ↦ ?_⟩
  obtain ⟨hjet_all, _⟩ := hasRealSobolevJetOn_iff.mp hjet
  have hu_lp : MemLp u 2 (volume.restrict (epigraph3 φ)) := hjet.memLp
  have hEu_lp : MemLp (steinEpigraphExt φ M N u) 2 volume := (hl2_ext u hu_lp).1
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
  have ht_tend : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall ht_pos)
  let un : ℕ → Euclid3 → ℝ := fun n ↦ steinShiftedMollify φ M (t n) u
  have hun_cd : ∀ n, ContDiff ℝ ∞ (un n) := fun n ↦
    contDiff_steinShiftedMollify hM hφ (ht_pos n) hu_lp
  have hun_cs : ∀ n, HasCompactSupport (un n) := fun n ↦
    hasCompactSupport_steinShiftedMollify hM hφ (ht_pos n) hR
  have hun_lp : ∀ n, MemLp (un n) 2 (volume.restrict (epigraph3 φ)) := fun n ↦
    (memLp_and_lpNorm_steinShiftedMollify_le hM hφ (ht_pos n) hu_lp).1
  have hun_deriv : ∀ n (α : multiIndicesLe 3 k),
      EqOn (multiIndexPartialDeriv α.1 (un n)) (steinShiftedMollify φ M (t n) (U α))
        (epigraph3 φ) := fun n α _ hx ↦
    multiIndexPartialDeriv_steinShiftedMollify_on_epigraph3 hM hφ (ht_pos n)
      (hjet_all α).1 hu_lp hx
  have hun_lp_deriv_le : ∀ n (α : multiIndicesLe 3 k),
      lpNorm (multiIndexPartialDeriv α.1 (un n)) 2 (volume.restrict (epigraph3 φ)) ≤
        lpNorm (U α) 2 (volume.restrict (epigraph3 φ)) := by
    intro n α
    have hae : multiIndexPartialDeriv α.1 (un n) =ᵐ[volume.restrict (epigraph3 φ)]
        steinShiftedMollify φ M (t n) (U α) :=
      (ae_restrict_iff' (isOpen_epigraph3 hφc).measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ hun_deriv n α hx)
    rw [lpNorm_congr_ae' hae]
    exact (memLp_and_lpNorm_steinShiftedMollify_le hM hφ (ht_pos n) (hjet_all α).2).2
  have hF_ex : ∀ n, ∃ F : multiIndicesLe 3 k → Euclid3 → ℝ,
      (∀ α, HasMultiIndexWeakDeriv univ α.1 (steinEpigraphExt φ M N (un n)) (F α)) ∧
      (∀ α, MemLp (F α) 2 volume) ∧
      (∀ α, EqOn (F α) (multiIndexPartialDeriv α.1 (un n)) (epigraph3 φ)) ∧
      (F ⟨0, by simp⟩ = steinEpigraphExt φ M N (un n)) ∧
      (∀ (m : ℕ) (_ : m ≤ k) (α : multiIndicesLe 3 k), multiIndexAbs α.1 = m →
        lpNorm (F α) 2 volume ≤ C * ∑ γ : multiIndicesEq 3 m,
          lpNorm (multiIndexPartialDeriv γ.1 (un n)) 2 (volume.restrict (epigraph3 φ))) := by
    intro n
    obtain ⟨F, h1, h2, h3, h4, _, _, h7⟩ := hsmooth (un n) (hun_cd n) (hun_cs n)
    exact ⟨F, h1, h2, h3, h4, h7⟩
  let F : ℕ → multiIndicesLe 3 k → Euclid3 → ℝ := fun n ↦ Classical.choose (hF_ex n)
  have hF_wd : ∀ n α, HasMultiIndexWeakDeriv univ α.1 (steinEpigraphExt φ M N (un n)) (F n α) :=
    fun n ↦ (Classical.choose_spec (hF_ex n)).1
  have hF_lp : ∀ n α, MemLp (F n α) 2 volume :=
    fun n ↦ (Classical.choose_spec (hF_ex n)).2.1
  have hF_epi : ∀ n α, EqOn (F n α) (multiIndexPartialDeriv α.1 (un n)) (epigraph3 φ) :=
    fun n ↦ (Classical.choose_spec (hF_ex n)).2.2.1
  have hF_zero : ∀ n, F n ⟨0, by simp⟩ = steinEpigraphExt φ M N (un n) :=
    fun n ↦ (Classical.choose_spec (hF_ex n)).2.2.2.1
  have hF_bd : ∀ n (m : ℕ) (_ : m ≤ k) (α : multiIndicesLe 3 k), multiIndexAbs α.1 = m →
      lpNorm (F n α) 2 volume ≤ C * ∑ γ : multiIndicesEq 3 m,
        lpNorm (multiIndexPartialDeriv γ.1 (un n)) 2 (volume.restrict (epigraph3 φ)) :=
    fun n ↦ (Classical.choose_spec (hF_ex n)).2.2.2.2
  have hdiff_bd : ∀ n l (α : multiIndicesLe 3 k),
      lpNorm (F n α - F l α) 2 volume ≤
        C * ∑ γ : multiIndicesEq 3 (multiIndexAbs α.1),
          (lpNorm (steinShiftedMollify φ M (t n)
              (U ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩) -
              U ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
            2 (volume.restrict (epigraph3 φ)) +
           lpNorm (steinShiftedMollify φ M (t l)
              (U ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩) -
              U ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
            2 (volume.restrict (epigraph3 φ))) := by
    intro n l α
    obtain ⟨G, hG_wd, _, _, _, _, _, hG_bd⟩ :=
      hsmooth (un n - un l) ((hun_cd n).sub (hun_cd l)) ((hun_cs n).sub (hun_cs l))
    have hEsub : steinEpigraphExt φ M N (un n - un l) =ᵐ[volume.restrict univ]
        steinEpigraphExt φ M N (un n) - steinEpigraphExt φ M N (un l) := by
      rw [Measure.restrict_univ]
      exact steinEpigraphExt_sub_ae hM hφ N (hun_lp n) (hun_lp l)
    have hG_ae : F n α - F l α =ᵐ[volume] G α := by
      have h1 := ((hF_wd n α).sub (hF_wd l α)).ae_eq isOpen_univ
        ((hG_wd α).congr_ae hEsub EventuallyEq.rfl)
      rwa [Measure.restrict_univ] at h1
    rw [lpNorm_congr_ae' hG_ae]
    calc lpNorm (G α) 2 volume
        ≤ C * ∑ γ : multiIndicesEq 3 (multiIndexAbs α.1),
            lpNorm (multiIndexPartialDeriv γ.1 (un n - un l)) 2
              (volume.restrict (epigraph3 φ)) :=
          hG_bd (multiIndexAbs α.1) (mem_multiIndicesLe.mp α.2) α rfl
      _ ≤ C * ∑ γ : multiIndicesEq 3 (multiIndexAbs α.1),
            (lpNorm (steinShiftedMollify φ M (t n)
                (U ⟨γ.1, mem_multiIndicesLe.mpr
                  ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩) -
                U ⟨γ.1, mem_multiIndicesLe.mpr
                  ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
              2 (volume.restrict (epigraph3 φ)) +
             lpNorm (steinShiftedMollify φ M (t l)
                (U ⟨γ.1, mem_multiIndicesLe.mpr
                  ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩) -
                U ⟨γ.1, mem_multiIndicesLe.mpr
                  ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
              2 (volume.restrict (epigraph3 φ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ ↦ ?_) hC_nn
          let γ' : multiIndicesLe 3 k := ⟨γ.1, mem_multiIndicesLe.mpr
            ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩
          have hsub_eq : multiIndexPartialDeriv γ.1 (un n - un l) =ᵐ[volume.restrict (epigraph3 φ)]
              (steinShiftedMollify φ M (t n) (U γ') - U γ') -
                (steinShiftedMollify φ M (t l) (U γ') - U γ') := by
            rw [EventuallyEq, ae_restrict_iff' (isOpen_epigraph3 hφc).measurableSet]
            refine Eventually.of_forall fun x hx ↦ ?_
            have hlin : multiIndexPartialDeriv γ.1 (un n - un l) x =
                multiIndexPartialDeriv γ.1 (un n) x - multiIndexPartialDeriv γ.1 (un l) x := by
              have h1 := multiIndexPartialDeriv_add_fun_on isOpen_univ γ.1
                ((hun_cd n).contDiffOn) ((hun_cd l).neg.contDiffOn) (mem_univ x)
              have hneg : multiIndexPartialDeriv γ.1 (fun y ↦ -un l y) x =
                  -multiIndexPartialDeriv γ.1 (un l) x := by
                have h2 := multiIndexPartialDeriv_const_mul_on isOpen_univ γ.1 (-1 : ℝ)
                  (hun_cd l).contDiffOn (mem_univ x)
                have hneg_eq : (fun y ↦ -un l y) = fun y ↦ (-1 : ℝ) * un l y := by ext y; simp
                rw [hneg_eq, h2]; ring
              have hsub_eq' : un n - un l = fun y ↦ un n y + -un l y := by
                ext y; simp [sub_eq_add_neg]
              rw [hsub_eq', h1, hneg]; ring
            rw [hlin, hun_deriv n γ' hx, hun_deriv l γ' hx]
            simp only [Pi.sub_apply]; ring
          rw [lpNorm_congr_ae' hsub_eq]
          have hmn := (memLp_and_lpNorm_steinShiftedMollify_le hM hφ (ht_pos n)
            (hjet_all γ').2).1.sub (hjet_all γ').2
          exact lpNorm_sub_le hmn one_le_two
  have hcauchy : ∀ α : multiIndicesLe 3 k,
      CauchySeq (fun n : ℕ ↦ (hF_lp n α).toLp (F n α)) := by
    intro α
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let S_idx := (Finset.univ : Finset (multiIndicesEq 3 (multiIndexAbs α.1)))
    let K : ℝ := 2 * (C + 1) * ((S_idx.card : ℝ) + 1)
    have hK_pos : 0 < K := by positivity
    have hconv : ∀ γ : multiIndicesEq 3 (multiIndexAbs α.1),
        Tendsto (fun n : ℕ ↦
          lpNorm (steinShiftedMollify φ M (t n)
            (U ⟨γ.1, mem_multiIndicesLe.mpr
              ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩) -
            U ⟨γ.1, mem_multiIndicesLe.mpr
              ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
            2 (volume.restrict (epigraph3 φ))) atTop (𝓝 0) :=
      fun γ ↦ (tendsto_lpNorm_steinShiftedMollify_sub hM hφ (hjet_all _).2).comp ht_tend
    have hall : ∀ᶠ n in atTop, ∀ γ : multiIndicesEq 3 (multiIndexAbs α.1),
        lpNorm (steinShiftedMollify φ M (t n)
          (U ⟨γ.1, mem_multiIndicesLe.mpr
            ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩) -
          U ⟨γ.1, mem_multiIndicesLe.mpr
            ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
          2 (volume.restrict (epigraph3 φ)) < ε / K := by
      rw [eventually_all]
      intro γ
      have hev := (Metric.tendsto_atTop.mp (hconv γ)) (ε / K) (div_pos hε hK_pos)
      obtain ⟨Nγ, hNγ⟩ := hev
      rw [Filter.eventually_atTop]
      refine ⟨Nγ, fun n hn ↦ ?_⟩
      simpa [Real.dist_eq, abs_of_nonneg lpNorm_nonneg] using hNγ n hn
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hall
    refine ⟨N0, fun n hn l hl ↦ ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub (hF_lp n α) (hF_lp l α), Lp.norm_toLp, toReal_eLpNorm]
    have hsum_lt : ∑ γ : multiIndicesEq 3 (multiIndexAbs α.1),
        (lpNorm (steinShiftedMollify φ M (t n)
            (U ⟨γ.1, mem_multiIndicesLe.mpr
              ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩) -
            U ⟨γ.1, mem_multiIndicesLe.mpr
              ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
          2 (volume.restrict (epigraph3 φ)) +
         lpNorm (steinShiftedMollify φ M (t l)
            (U ⟨γ.1, mem_multiIndicesLe.mpr
              ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩) -
            U ⟨γ.1, mem_multiIndicesLe.mpr
              ((mem_multiIndicesEq.mp γ.2).le.trans (mem_multiIndicesLe.mp α.2))⟩)
          2 (volume.restrict (epigraph3 φ))) ≤
        (S_idx.card : ℝ) * (2 * (ε / K)) := by
      calc _ ≤ ∑ _γ : multiIndicesEq 3 (multiIndexAbs α.1), (2 * (ε / K)) :=
            Finset.sum_le_sum fun γ _ ↦ by linarith [hN0 n hn γ, hN0 l hl γ]
        _ = (S_idx.card : ℝ) * (2 * (ε / K)) := by simp [S_idx]
    calc lpNorm (F n α - F l α) 2 volume
        ≤ C * ((S_idx.card : ℝ) * (2 * (ε / K))) :=
          (hdiff_bd n l α).trans (mul_le_mul_of_nonneg_left hsum_lt hC_nn)
      _ = (2 * C * (S_idx.card : ℝ)) / K * ε := by ring
      _ < 1 * ε := by
          refine mul_lt_mul_of_pos_right ?_ hε
          rw [div_lt_one hK_pos]
          have hcard : (0 : ℝ) ≤ (S_idx.card : ℝ) := Nat.cast_nonneg _
          dsimp only [K]; nlinarith
      _ = ε := one_mul ε
  have hlim_ex : ∀ α : multiIndicesLe 3 k,
      ∃ g : Lp ℝ 2 volume, Tendsto (fun n ↦ (hF_lp n α).toLp (F n α)) atTop (𝓝 g) :=
    fun α ↦ cauchySeq_tendsto_of_complete (hcauchy α)
  let gLim : multiIndicesLe 3 k → Lp ℝ 2 volume := fun α ↦ Classical.choose (hlim_ex α)
  have hgLim_tend : ∀ α, Tendsto (fun n ↦ (hF_lp n α).toLp (F n α)) atTop (𝓝 (gLim α)) :=
    fun α ↦ Classical.choose_spec (hlim_ex α)
  let U_ext : multiIndicesLe 3 k → Euclid3 → ℝ := fun α ↦ (gLim α : Euclid3 → ℝ)
  have hU_ext_lp : ∀ α, MemLp (U_ext α) 2 volume := fun α ↦ Lp.memLp (gLim α)
  have hU_ext_tend_lpNorm : ∀ α,
      Tendsto (fun n ↦ lpNorm (F n α - U_ext α) 2 volume) atTop (𝓝 0) := by
    intro α
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (hgLim_tend α))
    refine ht.congr fun n ↦ ?_
    have heq : (hF_lp n α).toLp (F n α) - gLim α =
        ((hF_lp n α).sub (hU_ext_lp α)).toLp (F n α - U_ext α) := by
      rw [MemLp.toLp_sub (hF_lp n α) (hU_ext_lp α), Lp.toLp_coeFn]
    rw [heq, Lp.norm_toLp, toReal_eLpNorm]
  have hEu_tend : Tendsto (fun n ↦ lpNorm (steinEpigraphExt φ M N (un n) -
      steinEpigraphExt φ M N u) 2 volume) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n ↦ C₀ * lpNorm (un n - u) 2 (volume.restrict (epigraph3 φ)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_lpNorm_steinShiftedMollify_sub hM hφ hu_lp).comp ht_tend).const_mul C₀
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) ht0
    rw [lpNorm_congr_ae' (steinEpigraphExt_sub_ae hM hφ N (hun_lp n) hu_lp).symm]
    exact (hl2_ext (un n - u) ((hun_lp n).sub hu_lp)).2
  have hU_ext_zero : U_ext ⟨0, by simp⟩ =ᵐ[volume.restrict univ] steinEpigraphExt φ M N u := by
    rw [Measure.restrict_univ]
    have ht1 : Tendsto (fun n ↦ (hF_lp n ⟨0, by simp⟩).toLp (F n ⟨0, by simp⟩)) atTop
        (𝓝 (hEu_lp.toLp (steinEpigraphExt φ M N u))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine hEu_tend.congr fun n ↦ ?_
      have heq : (hF_lp n ⟨0, by simp⟩).toLp (F n ⟨0, by simp⟩) -
          hEu_lp.toLp (steinEpigraphExt φ M N u) =
          ((hF_lp n ⟨0, by simp⟩).sub hEu_lp).toLp
            (F n ⟨0, by simp⟩ - steinEpigraphExt φ M N u) :=
        (MemLp.toLp_sub (hF_lp n ⟨0, by simp⟩) hEu_lp).symm
      rw [heq, Lp.norm_toLp, toReal_eLpNorm, hF_zero n]
    have hg0 : gLim ⟨0, by simp⟩ = hEu_lp.toLp (steinEpigraphExt φ M N u) :=
      tendsto_nhds_unique (hgLim_tend ⟨0, by simp⟩) ht1
    simpa [U_ext, hg0] using hEu_lp.coeFn_toLp
  have hU_ext_wd : ∀ α : multiIndicesLe 3 k,
      HasMultiIndexWeakDeriv univ α.1 (steinEpigraphExt φ M N u) (U_ext α) := by
    intro α
    refine ⟨(hEu_lp.locallyIntegrable one_le_two).locallyIntegrableOn univ,
      ((hU_ext_lp α).locallyIntegrable one_le_two).locallyIntegrableOn univ, fun ψ hψ ↦ ?_⟩
    simp only [Measure.restrict_univ]
    have hψ_lp : MemLp ψ 2 volume := hψ.2.1.continuous.memLp_of_hasCompactSupport hψ.1
    have hαψ_lp : MemLp (multiIndexPartialDeriv α.1 ψ) 2 volume :=
      (contDiff_multiIndexPartialDeriv α.1 hψ.2.1).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_multiIndexPartialDeriv α.1 hψ.1)
    have hL_tend : Tendsto (fun n ↦ ∫ x : Euclid3,
        steinEpigraphExt φ M N (un n) x * multiIndexPartialDeriv α.1 ψ x) atTop
        (𝓝 (∫ x : Euclid3, steinEpigraphExt φ M N u x * multiIndexPartialDeriv α.1 ψ x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have ht0 : Tendsto (fun n ↦ lpNorm (steinEpigraphExt φ M N (un n) -
          steinEpigraphExt φ M N u) 2 volume *
          lpNorm (multiIndexPartialDeriv α.1 ψ) 2 volume) atTop (𝓝 0) := by
        simpa using hEu_tend.mul_const (lpNorm (multiIndexPartialDeriv α.1 ψ) 2 volume)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht0
      have hint1 : Integrable (fun x ↦ steinEpigraphExt φ M N (un n) x *
          multiIndexPartialDeriv α.1 ψ x) volume :=
        (hl2_ext (un n) (hun_lp n)).1.integrable_mul hαψ_lp
      have hint2 : Integrable (fun x ↦ steinEpigraphExt φ M N u x *
          multiIndexPartialDeriv α.1 ψ x) volume :=
        hEu_lp.integrable_mul hαψ_lp
      rw [Real.norm_eq_abs, ← integral_sub hint1 hint2]
      have hrew : (fun x ↦ steinEpigraphExt φ M N (un n) x * multiIndexPartialDeriv α.1 ψ x -
          steinEpigraphExt φ M N u x * multiIndexPartialDeriv α.1 ψ x) =
          fun x ↦ (steinEpigraphExt φ M N (un n) - steinEpigraphExt φ M N u) x *
            multiIndexPartialDeriv α.1 ψ x := by ext x; simp [sub_mul]
      rw [hrew]
      exact abs_integral_mul_le_lpNorm_mul ((hl2_ext (un n) (hun_lp n)).1.sub hEu_lp) hαψ_lp
    have hR_tend : Tendsto (fun n ↦ (-1 : ℝ) ^ multiIndexAbs α.1 *
        ∫ x : Euclid3, F n α x * ψ x) atTop
        (𝓝 ((-1 : ℝ) ^ multiIndexAbs α.1 * ∫ x : Euclid3, U_ext α x * ψ x)) := by
      refine Tendsto.const_mul _ ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have ht0 : Tendsto (fun n ↦ lpNorm (F n α - U_ext α) 2 volume * lpNorm ψ 2 volume)
          atTop (𝓝 0) := by
        simpa using (hU_ext_tend_lpNorm α).mul_const (lpNorm ψ 2 volume)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht0
      have hint1 : Integrable (fun x ↦ F n α x * ψ x) volume := (hF_lp n α).integrable_mul hψ_lp
      have hint2 : Integrable (fun x ↦ U_ext α x * ψ x) volume :=
        (hU_ext_lp α).integrable_mul hψ_lp
      rw [Real.norm_eq_abs, ← integral_sub hint1 hint2]
      have hrew : (fun x ↦ F n α x * ψ x - U_ext α x * ψ x) =
          fun x ↦ (F n α - U_ext α) x * ψ x := by ext x; simp [sub_mul]
      rw [hrew]
      exact abs_integral_mul_le_lpNorm_mul ((hF_lp n α).sub (hU_ext_lp α)) hψ_lp
    have hEq_n : ∀ n, (∫ x : Euclid3,
        steinEpigraphExt φ M N (un n) x * multiIndexPartialDeriv α.1 ψ x) =
        (-1 : ℝ) ^ multiIndexAbs α.1 * ∫ x : Euclid3, F n α x * ψ x := by
      intro n
      have h1 := (hF_wd n α).2.2 ψ hψ
      simpa [Measure.restrict_univ] using h1
    exact tendsto_nhds_unique (hL_tend.congr fun n ↦ hEq_n n) hR_tend
  have hU_ext_epi : ∀ α : multiIndicesLe 3 k, U_ext α =ᵐ[volume.restrict (epigraph3 φ)] U α := by
    intro α
    have hdiff0 : lpNorm (U_ext α - U α) 2 (volume.restrict (epigraph3 φ)) = 0 := by
      have ht_sum : Tendsto (fun n ↦
          lpNorm (F n α - U_ext α) 2 volume +
          lpNorm (steinShiftedMollify φ M (t n) (U α) - U α) 2
            (volume.restrict (epigraph3 φ))) atTop (𝓝 0) := by
        simpa using (hU_ext_tend_lpNorm α).add
          ((tendsto_lpNorm_steinShiftedMollify_sub hM hφ (hjet_all α).2).comp ht_tend)
      refine le_antisymm (ge_of_tendsto ht_sum (Eventually.of_forall fun n ↦ ?_)) lpNorm_nonneg
      have hF_ae : F n α =ᵐ[volume.restrict (epigraph3 φ)] steinShiftedMollify φ M (t n) (U α) :=
        (ae_restrict_iff' (isOpen_epigraph3 hφc).measurableSet).mpr
          (Eventually.of_forall fun x hx ↦ (hF_epi n α hx).trans (hun_deriv n α hx))
      have hrew : U_ext α - U α =ᵐ[volume.restrict (epigraph3 φ)]
          (U_ext α - F n α) + (steinShiftedMollify φ M (t n) (U α) - U α) :=
        hF_ae.mono fun x hx ↦ by simp only [Pi.sub_apply, Pi.add_apply, hx]; ring
      rw [lpNorm_congr_ae' hrew]
      have h1 : lpNorm (U_ext α - F n α) 2 (volume.restrict (epigraph3 φ)) ≤
          lpNorm (F n α - U_ext α) 2 volume := by
        have hneg : U_ext α - F n α = -(F n α - U_ext α) := by ext x; simp
        rw [hneg, lpNorm_neg, ← toReal_eLpNorm, ← toReal_eLpNorm]
        exact ENNReal.toReal_mono ((hF_lp n α).sub (hU_ext_lp α)).eLpNorm_ne_top
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
      have htri := lpNorm_add_le
        (((hU_ext_lp α).restrict (epigraph3 φ)).sub ((hF_lp n α).restrict (epigraph3 φ)))
        (g := steinShiftedMollify φ M (t n) (U α) - U α) one_le_two
      linarith
    have hsub_lp : MemLp (U_ext α - U α) 2 (volume.restrict (epigraph3 φ)) :=
      ((hU_ext_lp α).restrict (epigraph3 φ)).sub (hjet_all α).2
    have hzero := (lpNorm_eq_zero hsub_lp two_ne_zero).mp hdiff0
    exact hzero.mono fun x hx ↦ sub_eq_zero.mp hx
  refine ⟨U_ext, hasRealSobolevJetOn_iff.mpr
    ⟨fun α ↦ ⟨hU_ext_wd α, by rw [Measure.restrict_univ]; exact hU_ext_lp α⟩, hU_ext_zero⟩,
    hU_ext_epi, fun m hm α hαm ↦ ?_⟩
  have hnorm_tend : Tendsto (fun n ↦ lpNorm (F n α) 2 volume) atTop
      (𝓝 (lpNorm (U_ext α) 2 volume)) := by
    have ht := (continuous_norm.tendsto (gLim α)).comp (hgLim_tend α)
    have hlim_eq : ‖gLim α‖ = lpNorm (U_ext α) 2 volume := by
      rw [Lp.norm_def, toReal_eLpNorm]
    rw [hlim_eq] at ht
    exact ht.congr fun n ↦ by simp [Lp.norm_toLp, toReal_eLpNorm]
  refine le_of_tendsto hnorm_tend (Eventually.of_forall fun n ↦ ?_)
  calc lpNorm (F n α) 2 volume
      ≤ C * ∑ γ : multiIndicesEq 3 m,
          lpNorm (multiIndexPartialDeriv γ.1 (un n)) 2 (volume.restrict (epigraph3 φ)) :=
        hF_bd n m hm α hαm
    _ ≤ C * ∑ γ : multiIndicesEq 3 m,
          lpNorm (U ⟨γ.1, mem_multiIndicesLe.mpr
            ((mem_multiIndicesEq.mp γ.2).le.trans hm)⟩) 2 (volume.restrict (epigraph3 φ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun γ _ ↦ hun_lp_deriv_le n ⟨γ.1, mem_multiIndicesLe.mpr
            ((mem_multiIndicesEq.mp γ.2).le.trans hm)⟩) hC_nn

end SteinIntegerExtension

end MeasureTheory
