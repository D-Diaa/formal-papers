module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy
public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundState.Defs
public import PaperLib.Analysis.Sobolev.CoordRegularity

import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import PaperLib.Analysis.SemilinearEllipticSplitting.DirectionalVirial
import PaperLib.Analysis.SemilinearEllipticSplitting.FrequencyMonotonicity
import PaperLib.Analysis.SemilinearEllipticSplitting.RadialDivergence
import PaperLib.Analysis.Sobolev.WholeSpaceSobolev

/-!
# Unique Continuation and Proof of Esteban--Lions Nonexistence

Proves `ucp_dim_one`, `ucp_dim_ge_two`, and `estebanLions_monotone_nonexistence_proof`.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric PaperLib.Sobolev Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2
local notation "∇" => gradient

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### 1D unique continuation from a positive-measure zero set -/

private lemma integral_abs_sub_pow {t₀ t : ℝ} (n : ℕ) :
    ∫ s in (min t₀ t)..(max t₀ t), |s - t₀| ^ n =
      |t - t₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rcases le_total t₀ t with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hcongr : ∫ s in t₀..t, |s - t₀| ^ n = ∫ s in t₀..t, (s - t₀) ^ n := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hle] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    rw [hcongr]
    have hderiv : ∀ s ∈ uIcc t₀ t,
        HasDerivAt (fun x : ℝ ↦ (x - t₀) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
          ((s - t₀) ^ n) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x - t₀) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (s - t₀) ^ n) s := by
        simpa only [mul_one, Nat.add_sub_cancel] using
          ((hasDerivAt_id' s).sub_const t₀).fun_pow (n + 1)
      exact (h1.div_const ((n + 1 : ℕ) : ℝ)).congr_deriv (mul_div_cancel_left₀ _ hn1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_id.sub continuous_const).pow n).intervalIntegrable _ _)]
    simp [zero_pow (Nat.succ_ne_zero n)]
  · rw [min_eq_right hle, max_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hcongr : ∫ s in t..t₀, |s - t₀| ^ n = ∫ s in t..t₀, (t₀ - s) ^ n := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hle] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
    rw [hcongr]
    have hderiv : ∀ s ∈ uIcc t t₀,
        HasDerivAt (fun x : ℝ ↦ -((t₀ - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
          ((t₀ - s) ^ n) s := fun s _ ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ t₀ - x) (-1) s :=
        (hasDerivAt_const s t₀).sub (hasDerivAt_id s) |>.congr_deriv (by ring)
      have h1 : HasDerivAt (fun x : ℝ ↦ (t₀ - x) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (t₀ - s) ^ n * (-1)) s := by
        simpa only [Nat.add_sub_cancel] using hsub.fun_pow (n + 1)
      exact ((h1.div_const ((n + 1 : ℕ) : ℝ)).neg).congr_deriv (by field_simp [hn1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub continuous_id).pow n).intervalIntegrable _ _)]
    simp [zero_pow (Nat.succ_ne_zero n)]

private lemma abs_intervalIntegral_le_min_max {h g : ℝ → ℝ} {a b : ℝ}
    (hh : IntervalIntegrable h volume a b) (hg : IntervalIntegrable g volume a b)
    (hle : ∀ᵐ s ∂(volume.restrict (Ioc (min a b) (max a b))), |h s| ≤ g s) :
    |∫ s in a..b, h s| ≤ ∫ s in (min a b)..(max a b), g s := by
  have hab : min a b ≤ max a b := min_le_max
  have h1 : |∫ s in a..b, h s| = |∫ s in (min a b)..(max a b), h s| := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, abs_neg]
  rw [h1, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have hh_int : IntegrableOn h (Ioc (min a b) (max a b)) volume := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]; exact hh.1
    · rw [min_eq_right h, max_eq_left h]; exact hh.2
  have hg_int : IntegrableOn g (Ioc (min a b) (max a b)) volume := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]; exact hg.1
    · rw [min_eq_right h, max_eq_left h]; exact hg.2
  calc |∫ s in Ioc (min a b) (max a b), h s|
      ≤ ∫ s in Ioc (min a b) (max a b), |h s| := abs_integral_le_integral_abs
    _ ≤ ∫ s in Ioc (min a b) (max a b), g s := integral_mono_ae hh_int.abs hg_int hle

/-- One-dimensional unique continuation from a positive-measure zero set. -/
theorem ucp_dim_one {u : ℝ^[1] → ℝ} {g : Fin 1 → Fin 1 → ℝ^[1] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin 1, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin 1, HasWeakLineDerivOn volume ⊤Ω[1]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hzero : 0 < volume {x : ℝ^[1] | u x = 0})
    (hlap : ∀ (x₀ : ℝ^[1]) {R : ℝ}, 0 < R → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ x ∂(volume.restrict (ball x₀ R)), |∑ i : Fin 1, g i i x| ≤ M * |u x|) :
    ∀ x : ℝ^[1], u x = 0 := by
  let e : ℝ ≃ₗᵢ[ℝ] ℝ^[1] :=
    { toFun := fun t ↦ t • PiLp.single 2 (0 : Fin 1) (1 : ℝ)
      invFun := fun x ↦ x 0
      map_add' := fun s t ↦ add_smul s t _
      map_smul' := fun c t ↦ by rw [smul_eq_mul, mul_smul, RingHom.id_apply]
      left_inv := fun t ↦ by simp [PiLp.smul_apply]
      right_inv := fun x ↦ by
        ext i; fin_cases i; simp [PiLp.smul_apply]
      norm_map' := fun t ↦ by
        change ‖t • (PiLp.single 2 (0 : Fin 1) (1 : ℝ) : ℝ^[1])‖ = ‖t‖
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one] }
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  have he1 : e 1 = PiLp.single 2 (0 : Fin 1) (1 : ℝ) := one_smul ℝ _
  set f : ℝ → ℝ := u ∘ e
  set f' : ℝ → ℝ := deriv f
  set f'' : ℝ → ℝ := g 0 0 ∘ e
  have hf_cd : ContDiff ℝ 1 f := hu.comp e.toContinuousLinearEquiv.contDiff
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (fderiv ℝ u (e t) (PiLp.single 2 (0 : Fin 1) (1 : ℝ))) t :=
    fun t ↦ by
      have he_d : HasDerivAt e (PiLp.single 2 (0 : Fin 1) (1 : ℝ)) t := by
        rw [← he1]
        exact (e.toContinuousLinearMap.hasFDerivAt (x := t)).hasDerivAt
      exact (hu.differentiable one_ne_zero (e t)).hasFDerivAt.comp_hasDerivAt t he_d
  have hf'_eq : f' = fun t ↦ fderiv ℝ u (e t) (PiLp.single 2 (0 : Fin 1) (1 : ℝ)) :=
    funext fun t ↦ (hf_deriv t).deriv
  have hf'_cont : Continuous f' := hf_cd.continuous_deriv le_rfl
  have hwf : HasWeakFDerivOn volume ⊤Ω[1]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 (0 : Fin 1) (1 : ℝ)))
      (fun x ↦ g 0 0 x • (e.symm : ℝ^[1] →L[ℝ] ℝ)) := by
    rw [hasWeakFDerivOn_iff]
    intro w
    have hw : w = e.symm w • PiLp.single 2 (0 : Fin 1) (1 : ℝ) := (e.right_inv w).symm
    have hwd_smul := (hg_wd 0 0).smul_direction (e.symm w)
    rw [← hw] at hwd_smul
    refine hwd_smul.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    have he_symm_w : (e.symm : ℝ^[1] →L[ℝ] ℝ) w = e.symm w := rfl
    dsimp only
    rw [Pi.smul_apply, smul_apply, he_symm_w, smul_eq_mul, smul_eq_mul, mul_comm]
  have hf'_wd : HasWeakLineDerivOn volume (⊤ : Opens ℝ) f' f'' 1 := by
    have hcomp := hwf.comp_continuousLinearEquiv e.toContinuousLinearEquiv he_mp
      (mapsTo_univ (e : ℝ → ℝ^[1]) ((⊤ : Opens ℝ) : Set ℝ))
    have hline := hcomp.hasWeakLineDerivOn (1 : ℝ)
    have hfn : ((fun x ↦ fderiv ℝ u x (PiLp.single 2 (0 : Fin 1) (1 : ℝ))) ∘
        e.toContinuousLinearEquiv) = f' := hf'_eq.symm
    rw [hfn] at hline
    refine hline.congr_ae_deriv (Eventually.of_forall fun t ↦ ?_)
    change (g 0 0 (e t) • (e.symm : ℝ^[1] →L[ℝ] ℝ)) (e 1) = g 0 0 (e t)
    rw [smul_apply]
    have h1 : (e.symm : ℝ^[1] →L[ℝ] ℝ) (e 1) = 1 := e.left_inv 1
    rw [h1, smul_eq_mul, mul_one]
  have hf''_mem : MemLp f'' 2 volume := (hg_mem 0 0).comp_measurePreserving he_mp
  have hf''_intOn : ∀ a b : ℝ, IntegrableOn f'' (Ioo a b) volume := fun a b ↦ by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) := ⟨by simp⟩
    exact (hf''_mem.restrict (Ioo a b)).integrable one_le_two
  have hf'_ftc : ∀ s t : ℝ, f' t - f' s = ∫ r in s..t, f'' r := fun s t ↦ by
    set a := min s t - 1
    set b := max s t + 1
    have hwd_ab : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f' f'' 1 :=
      hf'_wd.mono le_top
    have hs : s ∈ Icc a b := ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    have ht : t ∈ Icc a b := ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
    exact (hwd_ab.integral_eq_sub (hf''_intOn a b) hf'_cont.continuousOn EventuallyEq.rfl
      hs ht).symm
  have hf_zero_pos : 0 < volume {t : ℝ | f t = 0} := by
    have hmeas : MeasurableSet {x : ℝ^[1] | u x = 0} :=
      (isClosed_singleton.preimage hu.continuous).measurableSet
    have hpre : e ⁻¹' {x : ℝ^[1] | u x = 0} = {t : ℝ | f t = 0} := rfl
    rwa [← hpre, he_mp.measure_preimage hmeas.nullMeasurableSet]
  have hexists_n : ∃ n : ℕ, 0 < volume ({t : ℝ | f t = 0} ∩ Icc (-(n : ℝ)) (n : ℝ)) := by
    by_contra h
    push Not at h
    have hcov : {t : ℝ | f t = 0} ⊆ ⋃ n : ℕ, ({t : ℝ | f t = 0} ∩ Icc (-(n : ℝ)) (n : ℝ)) := by
      intro t ht
      obtain ⟨n, hn⟩ := exists_nat_ge |t|
      exact mem_iUnion.mpr ⟨n, ht, neg_le.mp ((neg_le_abs t).trans hn), (le_abs_self t).trans hn⟩
    have hnull : volume (⋃ n : ℕ, ({t : ℝ | f t = 0} ∩ Icc (-(n : ℝ)) (n : ℝ))) = 0 :=
      measure_iUnion_null fun n ↦ le_antisymm (h n) bot_le
    exact hf_zero_pos.ne' (le_antisymm ((measure_mono hcov).trans hnull.le) bot_le)
  obtain ⟨n₀, hn₀_pos⟩ := hexists_n
  set K : Set ℝ := Icc (-(n₀ : ℝ)) (n₀ : ℝ)
  set S : Set ℝ := {t : ℝ | f t = 0} ∩ K
  have hS_inf : S.Infinite := fun hfin ↦ hn₀_pos.ne' (hfin.measure_zero volume)
  have hK_comp : IsCompact K := isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hS_sub_inf : (((↑) : K → ℝ) ⁻¹' S).Infinite := by
    refine hS_inf.mono ?_ |>.of_image (f := (↑))
    intro t ht; exact ⟨⟨t, ht.2⟩, ht, rfl⟩
  obtain ⟨⟨t₀, ht₀K⟩, hacc⟩ := hS_sub_inf.exists_accPt_principal
  have hfreq : ∃ᶠ t in 𝓝[≠] t₀, f t = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    have hV' : ((↑) : K → ℝ) ⁻¹' V ∈ 𝓝 (⟨t₀, ht₀K⟩ : K) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hV
    rw [accPt_iff_nhds] at hacc
    obtain ⟨⟨y, hyK⟩, ⟨hyV, hyS⟩, hyne⟩ := hacc (((↑) : K → ℝ) ⁻¹' V) hV'
    exact ⟨y, hVU ⟨hyV, fun h ↦ hyne (Subtype.ext h)⟩, hyS.1⟩
  have hft₀ : f t₀ = 0 := by
    by_contra hne
    have hev : ∀ᶠ t in 𝓝[≠] t₀, f t ≠ 0 :=
      nhdsWithin_le_nhds (hf_cd.continuous.continuousAt.eventually_ne hne)
    exact hfreq hev
  have hf't₀ : f' t₀ = 0 := by
    by_contra hne
    have hlim : Tendsto (slope f t₀) (𝓝[≠] t₀) (𝓝 (f' t₀)) := by
      have hd : HasDerivAt f (f' t₀) t₀ := by rw [hf'_eq]; exact hf_deriv t₀
      exact hasDerivAt_iff_tendsto_slope.mp hd
    have hev : ∀ᶠ t in 𝓝[≠] t₀, slope f t₀ t ≠ 0 :=
      hlim.eventually (isOpen_ne.mem_nhds hne)
    have hev2 : ∀ᶠ t in 𝓝[≠] t₀, f t ≠ 0 :=
      hev.mono fun t ht hf0 ↦ ht (by rw [slope_def_field, hf0, hft₀, sub_self, zero_div])
    exact hfreq hev2
  intro x₀
  set R : ℝ := max |t₀| |x₀ 0| + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨M, hM, hlap_R⟩ := hlap 0 (show 0 < R + 1 by linarith)
  set L : ℝ := max M 1
  have hL_ge : 1 ≤ L := le_max_right M 1
  have hM_le_L : M ≤ L := le_max_left M 1
  have hf''_ae : ∀ᵐ t : ℝ, |t| < R + 1 → |f'' t| ≤ L * |f t| := by
    rw [ae_restrict_iff' measurableSet_ball] at hlap_R
    filter_upwards [he_mp.quasiMeasurePreserving.ae hlap_R] with t ht htR
    have he_ball : e t ∈ ball (0 : ℝ^[1]) (R + 1) := by
      rw [mem_ball_zero_iff, e.norm_map, Real.norm_eq_abs]; exact htR
    have h1 := ht he_ball
    rw [Fin.sum_univ_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hM_le_L (abs_nonneg _))
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (hf_cd.continuous.abs.add hf'_cont.abs).continuousOn
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hbase : ∀ t ∈ Icc (-R) R, |f t| + |f' t| ≤ C := fun t ht ↦ by
    have h1 : ‖|f t| + |f' t|‖ ≤ C₀ := hC₀ t ht
    rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at h1
    exact h1.trans (le_max_left C₀ 0)
  have ht₀_mem : t₀ ∈ Icc (-R) R :=
    ⟨by linarith [neg_le_abs t₀, le_max_left |t₀| |x₀ 0|],
     by linarith [le_abs_self t₀, le_max_left |t₀| |x₀ 0|]⟩
  have hpicard : ∀ n : ℕ, ∀ t ∈ Icc (-R) R,
      |f t| + |f' t| ≤ C * ((L + 1) * |t - t₀|) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht; simpa using hbase t ht
    | succ n ih =>
      intro t ht
      have hsub_Icc : Icc (min t₀ t) (max t₀ t) ⊆ Icc (-R) R :=
        Icc_subset_Icc (le_min ht₀_mem.1 ht.1) (max_le ht₀_mem.2 ht.2)
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hK_nn : 0 ≤ C * (L + 1) ^ n / (n.factorial : ℝ) := by positivity
      have hint_pow : IntervalIntegrable
          (fun s : ℝ ↦ (C * (L + 1) ^ n / (n.factorial : ℝ)) * |s - t₀| ^ n) volume t₀ t :=
        (continuous_const.mul ((continuous_id.sub continuous_const).abs.pow n)).intervalIntegrable
          _ _
      have hf_eq : f t = ∫ s in t₀..t, f' s := by
        have hd : ∀ s ∈ uIcc t₀ t, HasDerivAt f (f' s) s := fun s _ ↦ by
          rw [hf'_eq]; exact hf_deriv s
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hf'_cont.intervalIntegrable _ _)
        linarith [hft₀]
      have hf'_eq_int : f' t = ∫ s in t₀..t, f'' s := by
        have h := hf'_ftc t₀ t; linarith [hf't₀]
      have hf_le : |f t| ≤ (C * (L + 1) ^ n / (n.factorial : ℝ)) *
          (|t - t₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
        rw [hf_eq]
        calc |∫ s in t₀..t, f' s|
            ≤ ∫ s in (min t₀ t)..(max t₀ t),
                (C * (L + 1) ^ n / (n.factorial : ℝ)) * |s - t₀| ^ n := by
              refine abs_intervalIntegral_le_min_max (hf'_cont.intervalIntegrable _ _) hint_pow ?_
              rw [ae_restrict_iff' measurableSet_Ioc]
              refine Eventually.of_forall fun s hs ↦ ?_
              have hsR : s ∈ Icc (-R) R := hsub_Icc ⟨hs.1.le, hs.2⟩
              have hih := ih s hsR
              rw [mul_pow, mul_div_assoc] at hih
              have hrew : C * ((L + 1) ^ n * |s - t₀| ^ n / (n.factorial : ℝ)) =
                  (C * (L + 1) ^ n / (n.factorial : ℝ)) * |s - t₀| ^ n := by ring
              linarith [abs_nonneg (f s)]
          _ = (C * (L + 1) ^ n / (n.factorial : ℝ)) *
                (|t - t₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
              rw [intervalIntegral.integral_const_mul, integral_abs_sub_pow]
      have hf''_int_t : IntervalIntegrable f'' volume t₀ t := by
        have h1 := hf''_intOn (-R - 1) (R + 1)
        refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -R - 1 ≤ R + 1)).2 h1
          |>.mono_set ?_
        rw [uIcc_of_le (by linarith : -R - 1 ≤ R + 1)]
        exact uIcc_subset_Icc ⟨by linarith [ht₀_mem.1], by linarith [ht₀_mem.2]⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hf'_le : |f' t| ≤ L * (C * (L + 1) ^ n / (n.factorial : ℝ)) *
          (|t - t₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
        rw [hf'_eq_int]
        calc |∫ s in t₀..t, f'' s|
            ≤ ∫ s in (min t₀ t)..(max t₀ t),
                (L * (C * (L + 1) ^ n / (n.factorial : ℝ))) * |s - t₀| ^ n := by
              refine abs_intervalIntegral_le_min_max hf''_int_t
                ((continuous_const.mul
                  ((continuous_id.sub continuous_const).abs.pow n)).intervalIntegrable _ _) ?_
              rw [ae_restrict_iff' measurableSet_Ioc]
              filter_upwards [hf''_ae] with s hs_lap hs
              have hsR : s ∈ Icc (-R) R := hsub_Icc ⟨hs.1.le, hs.2⟩
              have hs_lt : |s| < R + 1 := abs_lt.mpr ⟨by linarith [hsR.1], by linarith [hsR.2]⟩
              have hih := ih s hsR
              have hfs : |f s| ≤ (C * (L + 1) ^ n / (n.factorial : ℝ)) * |s - t₀| ^ n := by
                rw [mul_pow] at hih
                have hrew : C * ((L + 1) ^ n * |s - t₀| ^ n) / (n.factorial : ℝ) =
                    (C * (L + 1) ^ n / (n.factorial : ℝ)) * |s - t₀| ^ n := by ring
                linarith [abs_nonneg (f' s)]
              calc |f'' s| ≤ L * |f s| := hs_lap hs_lt
                _ ≤ L * ((C * (L + 1) ^ n / (n.factorial : ℝ)) * |s - t₀| ^ n) :=
                    mul_le_mul_of_nonneg_left hfs (by linarith)
                _ = (L * (C * (L + 1) ^ n / (n.factorial : ℝ))) * |s - t₀| ^ n := by ring
          _ = L * (C * (L + 1) ^ n / (n.factorial : ℝ)) *
                (|t - t₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
              rw [intervalIntegral.integral_const_mul, integral_abs_sub_pow]
      have hfac_succ : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      calc |f t| + |f' t|
          ≤ (C * (L + 1) ^ n / (n.factorial : ℝ)) *
              (|t - t₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) +
            L * (C * (L + 1) ^ n / (n.factorial : ℝ)) *
              (|t - t₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := add_le_add hf_le hf'_le
        _ = C * ((L + 1) * |t - t₀|) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            rw [hfac_succ, mul_pow, pow_succ]
            have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
            field_simp [hfac_pos.ne', hn1]
            ring
  have hx₀_mem : x₀ 0 ∈ Icc (-R) R :=
    ⟨by linarith [neg_le_abs (x₀ 0), le_max_right |t₀| |x₀ 0|],
     by linarith [le_abs_self (x₀ 0), le_max_right |t₀| |x₀ 0|]⟩
  have hlim0 : Tendsto (fun n : ℕ ↦ C * ((L + 1) * |x₀ 0 - t₀|) ^ n / (n.factorial : ℝ))
      atTop (𝓝 0) := by
    have h := (FloorSemiring.tendsto_pow_div_factorial_atTop ((L + 1) * |x₀ 0 - t₀|)).const_mul C
    simpa only [mul_zero, mul_div_assoc] using h
  have hle0 : |f (x₀ 0)| + |f' (x₀ 0)| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun n ↦ hpicard n (x₀ 0) hx₀_mem
  have hfx0 : f (x₀ 0) = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (f' (x₀ 0))])
    (abs_nonneg _))
  have hx₀_eq : x₀ = e (x₀ 0) := (e.right_inv x₀).symm
  rw [hx₀_eq]
  exact hfx0

/-! ### Higher-dimensional ($N \ge 2$) weak and strong unique continuation -/

private lemma integral_sq_ball_pos_of_ne_zero {N : ℕ} {u : ℝ^[N] → ℝ} (hu : Continuous u)
    {r : ℝ} {x : ℝ^[N]} (hx : x ∈ ball (0 : ℝ^[N]) r) (hux : u x ≠ 0) :
    0 < ∫ y in ball (0 : ℝ^[N]) r, u y ^ 2 := by
  have hsub_open : IsOpen (ball (0 : ℝ^[N]) r ∩ {y : ℝ^[N] | |u x| / 2 < |u y|}) :=
    isOpen_ball.inter (isOpen_lt continuous_const hu.abs)
  have hx_mem : x ∈ ball (0 : ℝ^[N]) r ∩ {y : ℝ^[N] | |u x| / 2 < |u y|} :=
    ⟨hx, by change |u x| / 2 < |u x|; linarith [abs_pos.mpr hux]⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hsub_open x hx_mem
  have hball_sub : ball x δ ⊆ ball (0 : ℝ^[N]) r := fun y hy ↦ (hδ_sub hy).1
  have hint_r : IntegrableOn (fun y : ℝ^[N] ↦ u y ^ 2) (ball (0 : ℝ^[N]) r) volume :=
    (hu.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
      ball_subset_closedBall
  have hmono : ∫ y in ball x δ, (|u x| / 2) ^ 2 ≤ ∫ y in ball x δ, u y ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hint_r.mono_set hball_sub) measurableSet_ball fun y hy ↦ ?_
    have hgt : |u x| / 2 < |u y| := (hδ_sub hy).2
    nlinarith [sq_abs (u y), abs_nonneg (u x)]
  have hmono2 : ∫ y in ball x δ, u y ^ 2 ≤ ∫ y in ball (0 : ℝ^[N]) r, u y ^ 2 :=
    setIntegral_mono_set hint_r (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hball_sub)
  have hconst : ∫ _ in ball x δ, (|u x| / 2) ^ 2 =
      volume.real (ball x δ) * (|u x| / 2) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul]
  have hpos_vol : 0 < volume.real (ball x δ) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hδ_pos).ne' measure_ball_lt_top.ne
  have hpos_val : 0 < (|u x| / 2) ^ 2 := sq_pos_of_pos (half_pos (abs_pos.mpr hux))
  linarith [mul_pos hpos_vol hpos_val]

private lemma exists_sphere_sq_pos_of_ne_zero {N : ℕ} (hN : 1 ≤ N) {u : ℝ^[N] → ℝ}
    (hu : Continuous u) {r₀ : ℝ} {x : ℝ^[N]} (hx : x ∈ ball (0 : ℝ^[N]) r₀) (hux : u x ≠ 0) :
    ∃ r₁ ∈ Ioo (0 : ℝ) r₀, 0 < r₁ ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (r₁ • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere := by
  have hpos := integral_sq_ball_pos_of_ne_zero hu hx hux
  have hint : IntegrableOn (fun y : ℝ^[N] ↦ u y ^ 2) (ball (0 : ℝ^[N]) r₀) volume :=
    (hu.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
      ball_subset_closedBall
  rw [setIntegral_ball_eq_polar hN hint] at hpos
  by_contra hall
  push Not at hall
  have hzero : ∫ t in Ioo (0 : ℝ) r₀, t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ le_antisymm (hall t ht) ?_
    exact mul_nonneg (pow_nonneg ht.1.le _) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

private lemma translate_c1h2_solution {N : ℕ} {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i)
    {x₀ : ℝ^[N]} {R M : ℝ}
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball x₀ R)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|) :
    let u' : ℝ^[N] → ℝ := fun y ↦ u (y + x₀)
    let g' : Fin N → Fin N → ℝ^[N] → ℝ := fun i j y ↦ g i j (y + x₀)
    ContDiff ℝ 1 u' ∧
    (∀ i j : Fin N, MemLp (g' i j) 2 volume) ∧
    (∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun y ↦ fderiv ℝ u' y (PiLp.single 2 i (1 : ℝ))) (g' i j) (PiLp.single 2 j (1 : ℝ))) ∧
    (∀ i j : Fin N, g' i j =ᵐ[volume] g' j i) ∧
    (∀ᵐ y ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R)),
      |∑ i : Fin N, g' i i y| ≤ M * |u' y|) := by
  intro u' g'
  have hmp : MeasurePreserving (fun y : ℝ^[N] ↦ y + x₀) volume volume :=
    measurePreserving_add_right volume x₀
  refine ⟨hu.comp (contDiff_id.add contDiff_const),
    fun i j ↦ (hg_mem i j).comp_measurePreserving hmp, fun i j ↦ ?_,
    fun i j ↦ hmp.quasiMeasurePreserving.ae_eq_comp (hg_symm i j), ?_⟩
  · have hcomp := (hg_wd i j).comp_add_right (V := ⊤Ω[N]) (h := x₀) (mapsTo_univ _ _)
    have hfd : (fun y : ℝ^[N] ↦ fderiv ℝ u' y (PiLp.single 2 i (1 : ℝ))) =
        fun y ↦ fderiv ℝ u (y + x₀) (PiLp.single 2 i (1 : ℝ)) :=
      funext fun y ↦ by rw [fderiv_comp_add_right]
    rwa [hfd]
  · rw [ae_restrict_iff' measurableSet_ball] at hlap ⊢
    filter_upwards [hmp.quasiMeasurePreserving.ae hlap] with y hy hy_ball
    have hyx : y + x₀ ∈ ball x₀ R := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hy_ball
    exact hy hyx

/-- Weak unique continuation on $B_{r_0}(0)$ ($N \ge 2$) from vanishing on $B_{a_0}(0)$. -/
private lemma weak_ucp_ball {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i)
    {R_max M r₀ a₀ : ℝ} (hM : 0 ≤ M)
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R_max)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|)
    (ha₀_pos : 0 < a₀) (ha₀_lt : a₀ < r₀) (hr₀_one : r₀ ≤ 1) (hr₀_R : r₀ ≤ R_max)
    (hMr₀ : M * r₀ ^ 2 ≤ 1 / 2)
    (hzero : ∀ x ∈ ball (0 : ℝ^[N]) a₀, u x = 0) :
    ∀ x ∈ ball (0 : ℝ^[N]) r₀, u x = 0 := by
  have hN1 : 1 ≤ N := by omega
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx_ball, hux⟩ := hnot
  set h : ℝ → ℝ := fun t ↦
    ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
  set H : ℝ → ℝ := fun t ↦ t ^ (N - 1) * h t
  obtain ⟨r₁, hr₁_ioo, hHr₁_pos⟩ := exists_sphere_sq_pos_of_ne_zero hN1 hu.continuous hx_ball hux
  have hh_cont : Continuous h := continuous_sphere_integral_of_continuous (hu.continuous.pow 2)
  have hH_cont : Continuous H := (continuous_pow (N - 1)).mul hh_cont
  have hH_zero_small : ∀ t ∈ Ico (0 : ℝ) a₀, H t = 0 := fun t ht ↦ by
    have hht : h t = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
      have hmem : t • ω.1 ∈ ball (0 : ℝ^[N]) a₀ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, mem_sphere_zero_iff_norm.mp ω.2,
          mul_one]
        exact ht.2
      dsimp only; rw [hzero _ hmem, zero_pow two_ne_zero]; rfl
    dsimp only [H]; rw [hht, mul_zero]
  have ha₀_le_r₁ : a₀ ≤ r₁ := by
    by_contra hlt
    exact hHr₁_pos.ne' (hH_zero_small r₁ ⟨hr₁_ioo.1.le, not_le.mp hlt⟩)
  set Z : Set ℝ := Icc (0 : ℝ) r₁ ∩ {t : ℝ | H t = 0}
  have hZ_nonempty : Z.Nonempty :=
    ⟨a₀ / 2, ⟨by linarith, by linarith⟩, hH_zero_small (a₀ / 2) ⟨by linarith, by linarith⟩⟩
  have hZ_bdd : BddAbove Z := ⟨r₁, fun _ ht ↦ ht.1.2⟩
  have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage hH_cont)
  set t₀ : ℝ := sSup Z
  have ht₀_mem : t₀ ∈ Z := hZ_closed.csSup_mem hZ_nonempty hZ_bdd
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (half_pos ha₀_pos)
    (le_csSup hZ_bdd ⟨⟨by linarith, by linarith⟩,
      hH_zero_small (a₀ / 2) ⟨by linarith, by linarith⟩⟩)
  have ht₀_lt : t₀ < r₁ := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦
    hHr₁_pos.ne' (heq ▸ ht₀_mem.2)
  have hH_pos : ∀ t ∈ Ioc t₀ r₁, 0 < H t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans ht₀_pos ht.1
    have hnn : 0 ≤ H t := mul_nonneg (pow_nonneg ht_pos.le _) (integral_nonneg fun _ ↦ sq_nonneg _)
    refine lt_of_le_of_ne hnn fun heq ↦ ?_
    have htle : t ≤ t₀ := le_csSup hZ_bdd ⟨⟨ht_pos.le, ht.2⟩, heq.symm⟩
    linarith [ht.1]
  have hr₁_one : r₁ ≤ 1 := hr₁_ioo.2.le.trans hr₀_one
  have hr₁_R : r₁ ≤ R_max := hr₁_ioo.2.le.trans hr₀_R
  have hMr₁ : M * r₁ ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hr₁_ioo.1]) hr₁_ioo.2.le) hM).trans hMr₀
  have ⟨hK_pos, hgrowth⟩ := sphere_sq_growth_bound hN hu hg_mem hg_wd hg_symm hM hlap
    hr₁_one hr₁_R hMr₁ ht₀_pos.le ht₀_lt hH_pos
  set K : ℝ := Real.exp ((2 * (N : ℝ) + 2) * M * r₁) *
    (r₁ * ((∫ y in ball (0 : ℝ^[N]) r₁, ‖∇ u y‖ ^ 2) +
      (∫ y in ball (0 : ℝ^[N]) r₁, u y * ∑ i : Fin N, g i i y)) / H r₁ + 1)
  have hht₀ : h t₀ = 0 := by
    have h0 : t₀ ^ (N - 1) * h t₀ = 0 := ht₀_mem.2
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ ht₀_pos.ne')
  have hlim : Tendsto (fun r : ℝ ↦ (r₁ / r) ^ (2 * K) * h r) (𝓝[>] t₀) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (r₁ / r) ^ (2 * K)) (𝓝[>] t₀) (𝓝 ((r₁ / t₀) ^ (2 * K))) := by
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      exact (continuousAt_const.div continuousAt_id ht₀_pos.ne').rpow_const
        (Or.inl (div_pos (lt_trans ht₀_pos ht₀_lt) ht₀_pos).ne')
    have h2 : Tendsto h (𝓝[>] t₀) (𝓝 0) := by
      rw [← hht₀]; exact hh_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h1.mul h2
  have hev : ∀ᶠ r in 𝓝[>] t₀, h r₁ ≤ (r₁ / r) ^ (2 * K) * h r := by
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with r hr
    exact (hgrowth r r₁ hr.1 hr.2.le le_rfl).1
  have hhr₁_le : h r₁ ≤ 0 := ge_of_tendsto hlim hev
  have hHr₁_le : H r₁ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr₁_ioo.1.le _) hhr₁_le
  linarith

private lemma cutoff_fderiv_sq_integral_le {N : ℕ} (hN : 2 ≤ N) {u : ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u) {C_cut : ℝ}
    (hC_cut : ∀ {R : ℝ}, 0 < R → ∀ (x w : ℝ^[N]),
      |lineDeriv ℝ (smoothRadialCutoff (N := N) R) x w| ≤ (C_cut / R) * ‖w‖)
    {r : ℝ} (hr_pos : 0 < r) :
    r ^ 2 * ∫ x : ℝ^[N], ‖fderiv ℝ (fun y ↦ smoothRadialCutoff r y * u y) x‖ ^ 2 ≤
      2 * C_cut ^ 2 * (∫ x in ball (0 : ℝ^[N]) (2 * r), u x ^ 2) +
      2 * r ^ 2 * (∫ x in ball (0 : ℝ^[N]) (2 * r), ‖∇ u x‖ ^ 2) := by
  have : Nontrivial ℝ^[N] := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; omega
  set w_r : ℝ^[N] → ℝ := fun y ↦ smoothRadialCutoff r y * u y
  have hχ_cd : ContDiff ℝ 1 (smoothRadialCutoff (N := N) r) :=
    (contDiff_smoothRadialCutoff hr_pos).of_le (by simp)
  have hw_cd : ContDiff ℝ 1 w_r := hχ_cd.mul hu
  have hw_supp : HasCompactSupport w_r := (hasCompactSupport_smoothRadialCutoff hr_pos).mul_right
  have htsupp : tsupport w_r ⊆ closedBall (0 : ℝ^[N]) (2 * r) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [Function.mem_support] at hx
    have hχne : smoothRadialCutoff r x ≠ 0 := fun h0 ↦ hx (by dsimp only [w_r]; rw [h0, zero_mul])
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    exact hχne (smoothRadialCutoff_eq_zero_of_two_mul_le_norm hr_pos hnot.le)
  have hpt : ∀ x : ℝ^[N], ‖fderiv ℝ w_r x‖ ^ 2 ≤
      2 * (C_cut / r) ^ 2 * u x ^ 2 + 2 * ‖∇ u x‖ ^ 2 := fun x ↦ by
    have hdχ := (hχ_cd.differentiable one_ne_zero x).hasFDerivAt
    have hdu := (hu.differentiable one_ne_zero x).hasFDerivAt
    have hdw : fderiv ℝ w_r x =
        smoothRadialCutoff r x • fderiv ℝ u x + u x • fderiv ℝ (smoothRadialCutoff r) x :=
      (hdχ.mul hdu).fderiv
    have hχ_op : ‖fderiv ℝ (smoothRadialCutoff r) x‖ ≤ C_cut / r := by
      have hC_nn : 0 ≤ C_cut / r := by
        have h0 := hC_cut hr_pos x (PiLp.single 2 ⟨0, by omega⟩ (1 : ℝ))
        rw [PiLp.norm_single, norm_one, mul_one] at h0
        exact (abs_nonneg _).trans h0
      refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun v ↦ ?_
      rw [← (hχ_cd.differentiable one_ne_zero x).lineDeriv_eq_fderiv, Real.norm_eq_abs]
      exact hC_cut hr_pos x v
    have hu_op : ‖fderiv ℝ u x‖ ≤ ‖∇ u x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [Real.norm_eq_abs, ← inner_gradient_left]
      exact abs_real_inner_le_norm (∇ u x) v
    have hnorm : ‖fderiv ℝ w_r x‖ ≤ (C_cut / r) * |u x| + ‖∇ u x‖ := by
      rw [hdw]
      have h1 : ‖smoothRadialCutoff r x • fderiv ℝ u x + u x • fderiv ℝ (smoothRadialCutoff r) x‖ ≤
          ‖smoothRadialCutoff r x • fderiv ℝ u x‖ + ‖u x • fderiv ℝ (smoothRadialCutoff r) x‖ :=
        norm_add_le _ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (smoothRadialCutoff_nonneg r x),
        Real.norm_eq_abs] at h1
      have h2 : smoothRadialCutoff r x * ‖fderiv ℝ u x‖ ≤ ‖∇ u x‖ :=
        (mul_le_of_le_one_left (norm_nonneg _) (smoothRadialCutoff_le_one r x)).trans hu_op
      have h3 : |u x| * ‖fderiv ℝ (smoothRadialCutoff r) x‖ ≤ (C_cut / r) * |u x| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hχ_op (abs_nonneg _)
      linarith
    have hsq := sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ w_r x)]) hnorm
    nlinarith [sq_nonneg ((C_cut / r) * |u x| - ‖∇ u x‖), sq_abs (u x)]
  have hsupp_fd : ∀ x : ℝ^[N], x ∉ closedBall (0 : ℝ^[N]) (2 * r) → fderiv ℝ w_r x = 0 :=
    fun x hx ↦ fderiv_of_notMem_tsupport ℝ fun h ↦ hx (htsupp h)
  have heq_ball : ∫ x : ℝ^[N], ‖fderiv ℝ w_r x‖ ^ 2 =
      ∫ x in ball (0 : ℝ^[N]) (2 * r), ‖fderiv ℝ w_r x‖ ^ 2 := by
    have hclosed : ∫ x : ℝ^[N], ‖fderiv ℝ w_r x‖ ^ 2 =
        ∫ x in closedBall (0 : ℝ^[N]) (2 * r), ‖fderiv ℝ w_r x‖ ^ 2 := by
      rw [← setIntegral_univ, ← integral_indicator measurableSet_closedBall,
        ← integral_indicator MeasurableSet.univ]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ closedBall (0 : ℝ^[N]) (2 * r)
      · simp [hx]
      · simp [hx, hsupp_fd x hx]
    rw [hclosed]
    have hae_set : (ball (0 : ℝ^[N]) (2 * r) : Set ℝ^[N]) =ᵐ[volume]
        closedBall (0 : ℝ^[N]) (2 * r) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (sdiff_eq_empty.mpr ball_subset_closedBall).subset measure_empty,
        ?_⟩
      rw [closedBall_sdiff_ball]
      exact Measure.addHaar_sphere_of_ne_zero volume 0 (by linarith)
    exact (setIntegral_congr_set hae_set).symm
  have hint_u : IntegrableOn (fun x : ℝ^[N] ↦ u x ^ 2) (ball (0 : ℝ^[N]) (2 * r)) volume :=
    (hu.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
      ball_subset_closedBall
  have hint_g : IntegrableOn (fun x : ℝ^[N] ↦ ‖∇ u x‖ ^ 2) (ball (0 : ℝ^[N]) (2 * r)) volume :=
    ((continuous_gradient_of_contDiff hu).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  have hint_w : IntegrableOn (fun x : ℝ^[N] ↦ ‖fderiv ℝ w_r x‖ ^ 2)
      (ball (0 : ℝ^[N]) (2 * r)) volume :=
    ((hw_cd.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  have hint_le : ∫ x in ball (0 : ℝ^[N]) (2 * r), ‖fderiv ℝ w_r x‖ ^ 2 ≤
      2 * (C_cut / r) ^ 2 * (∫ x in ball (0 : ℝ^[N]) (2 * r), u x ^ 2) +
      2 * (∫ x in ball (0 : ℝ^[N]) (2 * r), ‖∇ u x‖ ^ 2) := by
    have h1 := setIntegral_mono_on hint_w
      (show IntegrableOn (fun x : ℝ^[N] ↦ 2 * (C_cut / r) ^ 2 * u x ^ 2 + 2 * ‖∇ u x‖ ^ 2)
        (ball (0 : ℝ^[N]) (2 * r)) volume from
        (hint_u.const_mul (2 * (C_cut / r) ^ 2)).add (hint_g.const_mul 2))
      measurableSet_ball fun x _ ↦ hpt x
    rw [integral_add (hint_u.const_mul _) (hint_g.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  rw [heq_ball]
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
  calc r ^ 2 * ∫ x in ball (0 : ℝ^[N]) (2 * r), ‖fderiv ℝ w_r x‖ ^ 2
      ≤ r ^ 2 * (2 * (C_cut / r) ^ 2 * (∫ x in ball (0 : ℝ^[N]) (2 * r), u x ^ 2) +
          2 * (∫ x in ball (0 : ℝ^[N]) (2 * r), ‖∇ u x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg r)
    _ = 2 * C_cut ^ 2 * (∫ x in ball (0 : ℝ^[N]) (2 * r), u x ^ 2) +
        2 * r ^ 2 * (∫ x in ball (0 : ℝ^[N]) (2 * r), ‖∇ u x‖ ^ 2) := by
        field_simp [hr_pos.ne']

private lemma holder_sobolev_ball_sq_bound {N : ℕ} (hN : 2 ≤ N) {u : ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u) {r : ℝ} (hr_pos : 0 < r) :
    let δ : ℝ := 1 / (4 * (N : ℝ))
    let ω_N : ℝ := volume.real (ball (0 : ℝ^[N]) 1)
    let C_sob : ℝ := (N : ℝ)⁻¹ * ω_N ^ (-(N : ℝ)⁻¹) *
      ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ)
    let F_r : Set ℝ^[N] := closedBall (0 : ℝ^[N]) r \ {x : ℝ^[N] | u x = 0}
    ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 ≤
      (C_sob ^ 2 * ((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) * ω_N ^ (2 / (N : ℝ))) *
        (volume.real F_r / volume.real (closedBall (0 : ℝ^[N]) r)) ^ (2 * δ) *
        (r ^ 2 * ∫ x : ℝ^[N], ‖fderiv ℝ (fun y ↦ smoothRadialCutoff r y * u y) x‖ ^ 2) := by
  intro δ ω_N C_sob F_r
  have : Nontrivial ℝ^[N] := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h2N1_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt : δ < (N : ℝ)⁻¹ := by
    dsimp only [δ]
    rw [one_div, inv_lt_inv₀ (by positivity) hN_pos]; linarith
  have hω_pos : 0 < ω_N :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : ℝ^[N]) one_pos).ne' measure_ball_lt_top.ne
  set r₁ : ℝ := 2 * (N : ℝ)
  set r₂ : ℝ := 2 * (N : ℝ) / (2 * (N : ℝ) - 1)
  have hr₁_gt : 1 < r₁ := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; dsimp only [r₁]; linarith
  have hr₂_pos : 0 < r₂ := div_pos (by positivity) h2N1_pos
  have hconj : r₁.HolderConjugate r₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr₁_gt, ?_⟩
    dsimp only [r₁, r₂]
    field_simp [hN_pos.ne', h2N1_pos.ne']; ring
  set q_nn : ℝ≥0 := ⟨2 * r₂, by positivity⟩
  have hq_pos : (0 : ℝ) < (q_nn : ℝ) := show (0 : ℝ) < 2 * r₂ by positivity
  have hpq_le : (2 : ℝ≥0) ≤ q_nn := by
    change (2 : ℝ) ≤ 2 * r₂
    have : 1 ≤ r₂ := by
      dsimp only [r₂]; rw [le_div_iff₀ h2N1_pos]; linarith
    linarith
  have hδ_eq : ((2 : ℝ≥0) : ℝ)⁻¹ - (q_nn : ℝ)⁻¹ = δ := by
    change (2 : ℝ)⁻¹ - (2 * (2 * (N : ℝ) / (2 * (N : ℝ) - 1)))⁻¹ = 1 / (4 * (N : ℝ))
    field_simp [hN_pos.ne', h2N1_pos.ne']; ring
  set w_r : ℝ^[N] → ℝ := fun y ↦ smoothRadialCutoff r y * u y
  have hw_cd : ContDiff ℝ 1 w_r := ((contDiff_smoothRadialCutoff hr_pos).of_le (by simp)).mul hu
  have hw_supp : HasCompactSupport w_r := (hasCompactSupport_smoothRadialCutoff hr_pos).mul_right
  have htsupp : tsupport w_r ⊆ closedBall (0 : ℝ^[N]) (2 * r) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    exact hx (by dsimp only [w_r]; rw [smoothRadialCutoff_eq_zero_of_two_mul_le_norm hr_pos hnot.le,
      zero_mul])
  have hF_meas : MeasurableSet F_r :=
    measurableSet_closedBall.diff (isClosed_singleton.preimage hu.continuous).measurableSet
  have hF_fin : volume F_r ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono sdiff_subset)
  set f₁ : ℝ^[N] → ℝ := F_r.indicator (fun _ ↦ (1 : ℝ))
  set f₂ : ℝ^[N] → ℝ := fun x ↦ w_r x ^ 2
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal r₁) volume :=
    memLp_indicator_const _ hF_meas.nullMeasurableSet (1 : ℝ) (Or.inr hF_fin)
  have hf₂_supp : HasCompactSupport f₂ := hw_supp.comp_left (zero_pow two_ne_zero)
  have hf₂_mem : MemLp f₂ (ENNReal.ofReal r₂) volume :=
    (hw_cd.continuous.pow 2).memLp_of_hasCompactSupport hf₂_supp
  have hprod_int : Integrable (fun x : ℝ^[N] ↦ f₁ x * f₂ x) volume := by
    have heq : (fun x : ℝ^[N] ↦ f₁ x * f₂ x) = F_r.indicator f₂ := funext fun x ↦ by
      by_cases hx : x ∈ F_r
      · simp [f₁, indicator_of_mem hx]
      · simp [f₁, indicator_of_notMem hx]
    rw [heq]
    exact ((hw_cd.continuous.pow 2).integrable_of_hasCompactSupport hf₂_supp).indicator hF_meas
  have hint_u : IntegrableOn (fun x : ℝ^[N] ↦ u x ^ 2) (ball (0 : ℝ^[N]) r) volume :=
    (hu.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
      ball_subset_closedBall
  have hball_le_full : ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 ≤ ∫ x : ℝ^[N], f₁ x * f₂ x := by
    calc ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2
        ≤ ∫ x in ball (0 : ℝ^[N]) r, f₁ x * f₂ x := by
          refine setIntegral_mono_on hint_u hprod_int.integrableOn measurableSet_ball fun x hx ↦ ?_
          by_cases hux : u x = 0
          · rw [hux, zero_pow two_ne_zero]
            exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x) (sq_nonneg _)
          · have hxF : x ∈ F_r := ⟨ball_subset_closedBall hx, hux⟩
            have hχ1 : smoothRadialCutoff r x = 1 :=
              smoothRadialCutoff_eq_one_of_norm_le hr_pos (mem_ball_zero_iff.mp hx).le
            simp only [f₁, f₂, w_r, indicator_of_mem hxF, hχ1, one_mul, le_refl]
      _ ≤ ∫ x : ℝ^[N], f₁ x * f₂ x :=
          setIntegral_le_integral hprod_int (Eventually.of_forall fun x ↦
            mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x) (sq_nonneg _))
  have hholder : ∫ x : ℝ^[N], f₁ x * f₂ x ≤
      (∫ x : ℝ^[N], f₁ x ^ r₁) ^ (1 / r₁) * (∫ x : ℝ^[N], f₂ x ^ r₂) ^ (1 / r₂) :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (Eventually.of_forall fun x ↦ sq_nonneg (w_r x)) hf₁_mem hf₂_mem
  have hf₁_int : ∫ x : ℝ^[N], f₁ x ^ r₁ = volume.real F_r := by
    have heq : (fun x : ℝ^[N] ↦ f₁ x ^ r₁) = F_r.indicator 1 := funext fun x ↦ by
      by_cases hx : x ∈ F_r
      · simp [f₁, indicator_of_mem hx]
      · simp [f₁, indicator_of_notMem hx, Real.zero_rpow (by linarith : r₁ ≠ 0)]
    rw [heq, integral_indicator_one hF_meas]
  have hf₂_eq_eLp : (∫ x : ℝ^[N], f₂ x ^ r₂) ^ (1 / r₂) =
      (eLpNorm w_r (q_nn : ℝ≥0∞) volume).toReal ^ 2 := by
    have hw_mem : MemLp w_r (q_nn : ℝ≥0∞) volume :=
      hw_cd.continuous.memLp_of_hasCompactSupport hw_supp
    have hq_ne0 : (q_nn : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have h1 : ∫ x : ℝ^[N], f₂ x ^ r₂ =
        (∫⁻ x : ℝ^[N], ‖w_r x‖ₑ ^ (q_nn : ℝ)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (sq_nonneg _) _)
        ((hw_cd.continuous.pow 2).rpow_const fun x ↦ Or.inr hr₂_pos.le).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      have hpow : f₂ x ^ r₂ = ‖w_r x‖ ^ (q_nn : ℝ) := by
        dsimp only [f₂]
        rw [Real.norm_eq_abs, ← sq_abs (w_r x), ← Real.rpow_two |w_r x|,
          ← Real.rpow_mul (abs_nonneg _)]
        rfl
      rw [hpow, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]
    rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.coe_ne_top
      hw_mem.aestronglyMeasurable, ENNReal.coe_toReal, ← ENNReal.toReal_rpow,
      ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]
    congr 1
    change 1 / r₂ = 1 / (2 * r₂) * 2
    field_simp [hr₂_pos.ne']
  have hsob := eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv_of_lt (μ := volume)
    hw_cd hw_supp measurableSet_closedBall htsupp (p := 2) (q := q_nn)
    (by norm_num) hpq_le hδ_eq (by rw [finrank_euclideanSpace_fin]; exact hδ_lt)
  rw [finrank_euclideanSpace_fin] at hsob
  have hC_sob_nn : 0 ≤ C_sob := by
    have : 0 ≤ 1 - δ := by
      have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
      linarith
    have : 0 < (N : ℝ)⁻¹ - δ := sub_pos.mpr hδ_lt
    dsimp only [C_sob]; positivity
  have hfd_mem : MemLp (fderiv ℝ w_r) (2 : ℝ≥0) volume :=
    (hw_cd.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hw_supp.fderiv ℝ)
  have hrhs_ne_top : ENNReal.ofReal C_sob *
      volume (closedBall (0 : ℝ^[N]) (2 * r)) ^ ((N : ℝ)⁻¹ - δ) *
      eLpNorm (fderiv ℝ w_r) (2 : ℝ≥0) volume ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hfd_mem.eLpNorm_ne_top
    exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hδ_lt.le) measure_closedBall_lt_top.ne
  have hsob_real : (eLpNorm w_r (q_nn : ℝ≥0∞) volume).toReal ≤
      C_sob * volume.real (closedBall (0 : ℝ^[N]) (2 * r)) ^ ((N : ℝ)⁻¹ - δ) *
        (eLpNorm (fderiv ℝ w_r) (2 : ℝ≥0) volume).toReal := by
    have h := ENNReal.toReal_mono hrhs_ne_top hsob
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_sob_nn,
      ← ENNReal.toReal_rpow, ← measureReal_def] at h
    exact h
  have hfd_sq : (eLpNorm (fderiv ℝ w_r) (2 : ℝ≥0) volume).toReal ^ 2 =
      ∫ x : ℝ^[N], ‖fderiv ℝ w_r x‖ ^ 2 := by
    have h2ne0 : ((2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne0 ENNReal.coe_ne_top
      hfd_mem.aestronglyMeasurable, ENNReal.coe_toReal, ← ENNReal.toReal_rpow,
      ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hw_cd.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ofReal_norm]
    norm_num
  have hsob_sq : (eLpNorm w_r (q_nn : ℝ≥0∞) volume).toReal ^ 2 ≤
      C_sob ^ 2 * volume.real (closedBall (0 : ℝ^[N]) (2 * r)) ^ (2 / (N : ℝ) - 2 * δ) *
        ∫ x : ℝ^[N], ‖fderiv ℝ w_r x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hsob_real 2
    rw [mul_pow, mul_pow, hfd_sq, ← Real.rpow_two (volume.real _ ^ _),
      ← Real.rpow_mul measureReal_nonneg] at hsq
    have hexp : ((N : ℝ)⁻¹ - δ) * 2 = 2 / (N : ℝ) - 2 * δ := by ring
    rwa [hexp] at hsq
  have hvol_r : volume.real (closedBall (0 : ℝ^[N]) r) = r ^ N * ω_N := by
    rw [Measure.addHaar_real_closedBall volume (0 : ℝ^[N]) hr_pos.le, finrank_euclideanSpace_fin]
  have hvol_2r : volume.real (closedBall (0 : ℝ^[N]) (2 * r)) =
      (2 : ℝ) ^ N * volume.real (closedBall (0 : ℝ^[N]) r) := by
    rw [Measure.addHaar_real_closedBall volume (0 : ℝ^[N]) (by linarith),
      finrank_euclideanSpace_fin, hvol_r, mul_pow]; ring
  have hvol_r_pos : 0 < volume.real (closedBall (0 : ℝ^[N]) r) := by
    rw [hvol_r]; exact mul_pos (pow_pos hr_pos N) hω_pos
  have h1r1 : 1 / r₁ = 2 * δ := by
    dsimp only [r₁, δ]; field_simp [hN_pos.ne']; ring
  have hmeas_alg : volume.real F_r ^ (1 / r₁) *
      volume.real (closedBall (0 : ℝ^[N]) (2 * r)) ^ (2 / (N : ℝ) - 2 * δ) =
      ((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) * ω_N ^ (2 / (N : ℝ)) *
        (volume.real F_r / volume.real (closedBall (0 : ℝ^[N]) r)) ^ (2 * δ) * r ^ 2 := by
    rw [h1r1, hvol_2r, Real.mul_rpow (by positivity) hvol_r_pos.le]
    have hF_split : volume.real F_r =
        (volume.real F_r / volume.real (closedBall (0 : ℝ^[N]) r)) *
          volume.real (closedBall (0 : ℝ^[N]) r) := by
      field_simp [hvol_r_pos.ne']
    conv_lhs => rw [hF_split, Real.mul_rpow (div_nonneg measureReal_nonneg hvol_r_pos.le)
      hvol_r_pos.le]
    have hcombine : volume.real (closedBall (0 : ℝ^[N]) r) ^ (2 * δ) *
        volume.real (closedBall (0 : ℝ^[N]) r) ^ (2 / (N : ℝ) - 2 * δ) =
        r ^ 2 * ω_N ^ (2 / (N : ℝ)) := by
      rw [← Real.rpow_add hvol_r_pos]
      have hadd : 2 * δ + (2 / (N : ℝ) - 2 * δ) = 2 / (N : ℝ) := by ring
      rw [hadd, hvol_r, Real.mul_rpow (pow_nonneg hr_pos.le N) hω_pos.le,
        ← Real.rpow_natCast r N, ← Real.rpow_mul hr_pos.le]
      have hmul : (N : ℝ) * (2 / (N : ℝ)) = (2 : ℝ) := by field_simp [hN_pos.ne']
      rw [hmul, Real.rpow_two]
    calc (volume.real F_r / volume.real (closedBall (0 : ℝ^[N]) r)) ^ (2 * δ) *
          volume.real (closedBall (0 : ℝ^[N]) r) ^ (2 * δ) *
          (((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) *
            volume.real (closedBall (0 : ℝ^[N]) r) ^ (2 / (N : ℝ) - 2 * δ))
        = ((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) *
          (volume.real F_r / volume.real (closedBall (0 : ℝ^[N]) r)) ^ (2 * δ) *
          (volume.real (closedBall (0 : ℝ^[N]) r) ^ (2 * δ) *
            volume.real (closedBall (0 : ℝ^[N]) r) ^ (2 / (N : ℝ) - 2 * δ)) := by ring
      _ = ((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) *
          (volume.real F_r / volume.real (closedBall (0 : ℝ^[N]) r)) ^ (2 * δ) *
          (r ^ 2 * ω_N ^ (2 / (N : ℝ))) := by rw [hcombine]
      _ = ((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) * ω_N ^ (2 / (N : ℝ)) *
          (volume.real F_r / volume.real (closedBall (0 : ℝ^[N]) r)) ^ (2 * δ) * r ^ 2 := by ring
  calc ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2
      ≤ ∫ x : ℝ^[N], f₁ x * f₂ x := hball_le_full
    _ ≤ volume.real F_r ^ (1 / r₁) * (eLpNorm w_r (q_nn : ℝ≥0∞) volume).toReal ^ 2 := by
        rw [← hf₁_int, ← hf₂_eq_eLp]; exact hholder
    _ ≤ volume.real F_r ^ (1 / r₁) *
          (C_sob ^ 2 * volume.real (closedBall (0 : ℝ^[N]) (2 * r)) ^ (2 / (N : ℝ) - 2 * δ) *
            ∫ x : ℝ^[N], ‖fderiv ℝ w_r x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsob_sq (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    _ = C_sob ^ 2 * (volume.real F_r ^ (1 / r₁) *
          volume.real (closedBall (0 : ℝ^[N]) (2 * r)) ^ (2 / (N : ℝ) - 2 * δ)) *
          ∫ x : ℝ^[N], ‖fderiv ℝ w_r x‖ ^ 2 := by ring
    _ = (C_sob ^ 2 * ((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) * ω_N ^ (2 / (N : ℝ))) *
          (volume.real F_r / volume.real (closedBall (0 : ℝ^[N]) r)) ^ (2 * δ) *
          (r ^ 2 * ∫ x : ℝ^[N], ‖fderiv ℝ w_r x‖ ^ 2) := by rw [hmeas_alg]; ring

/-- Strong unique continuation ($N \ge 2$) at a Lebesgue density point of $\{u = 0\}$. -/
private lemma strong_ucp_density_point {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i)
    {R_max M : ℝ} (hM : 0 ≤ M) (hR_pos : 0 < R_max)
    (hlap : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball (0 : ℝ^[N]) R_max)),
      |∑ i : Fin N, g i i x| ≤ M * |u x|)
    (hdens : Tendsto (fun r : ℝ ↦
        volume ({x : ℝ^[N] | u x = 0} ∩ closedBall (0 : ℝ^[N]) r) /
          volume (closedBall (0 : ℝ^[N]) r)) (𝓝[>] 0) (𝓝 1)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ ball (0 : ℝ^[N]) r₀, u x = 0 := by
  have hN1 : 1 ≤ N := by omega
  set r₀ : ℝ := min 1 (min R_max (1 / (2 * (M + 1))))
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; exact lt_min one_pos (lt_min hR_pos (by positivity))
  have hr₀_one : r₀ ≤ 1 := min_le_left _ _
  have hr₀_R : r₀ ≤ R_max := (min_le_right _ _).trans (min_le_left _ _)
  have hMr₀ : M * r₀ ^ 2 ≤ 1 / 2 := by
    have hr₀_M : r₀ ≤ 1 / (2 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hr₀_sq : r₀ ^ 2 ≤ r₀ := by nlinarith
    have h1 : M * r₀ ^ 2 ≤ M * (1 / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_left (hr₀_sq.trans hr₀_M) hM
    have h2 : M * (1 / (2 * (M + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact h1.trans h2
  refine ⟨r₀, hr₀_pos, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨x_ne, hx_ne_ball, hux_ne⟩ := hnot
  set h : ℝ → ℝ := fun t ↦
    ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.1) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere
  set H : ℝ → ℝ := fun t ↦ t ^ (N - 1) * h t
  obtain ⟨r₁, hr₁_ioo, hHr₁_pos⟩ :=
    exists_sphere_sq_pos_of_ne_zero hN1 hu.continuous hx_ne_ball hux_ne
  have hr₁_one : r₁ ≤ 1 := hr₁_ioo.2.le.trans hr₀_one
  have hr₁_R : r₁ ≤ R_max := hr₁_ioo.2.le.trans hr₀_R
  have hMr₁ : M * r₁ ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hr₁_ioo.1]) hr₁_ioo.2.le) hM).trans hMr₀
  have hH_pos : ∀ t ∈ Ioc (0 : ℝ) r₁, 0 < H t := fun t ht ↦ by
    have hnn : 0 ≤ H t := mul_nonneg (pow_nonneg ht.1.le _) (integral_nonneg fun _ ↦ sq_nonneg _)
    refine lt_of_le_of_ne hnn fun heq ↦ ?_
    have hht0 : h t = 0 := (mul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero _ ht.1.ne')
    have hMt : M * t ^ 2 ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [ht.1, hr₁_ioo.1]) ht.2) hM).trans hMr₁
    have hball_t := zero_on_ball_of_sphere_sq_eq_zero hN hu hg_mem hg_wd hlap ht.1
      (ht.2.trans hr₁_R) hMt hht0
    have hball_r₀ := weak_ucp_ball hN hu hg_mem hg_wd hg_symm hM hlap ht.1
      (lt_of_le_of_lt ht.2 hr₁_ioo.2) hr₀_one hr₀_R hMr₀
      (fun y hy ↦ hball_t y (ball_subset_closedBall hy))
    exact hux_ne (hball_r₀ x_ne hx_ne_ball)
  obtain ⟨C_d, C_p, hCd_pos, hCp_pos, hdoub_rev⟩ :=
    ball_sq_doubling_and_reverse_poincare hN hu hg_mem hg_wd hg_symm hM hlap
      hr₁_ioo.1 hr₁_one hr₁_R hMr₁ hH_pos
  obtain ⟨C_cut, hCcut_nn, hCcut⟩ := exists_bound_lineDeriv_smoothRadialCutoff (N := N)
  set δ : ℝ := 1 / (4 * (N : ℝ))
  set ω_N : ℝ := volume.real (ball (0 : ℝ^[N]) 1)
  set C_sob : ℝ := (N : ℝ)⁻¹ * ω_N ^ (-(N : ℝ)⁻¹) * ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ)
  set C_tot : ℝ := (C_sob ^ 2 * ((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) * ω_N ^ (2 / (N : ℝ))) *
    (2 * C_cut ^ 2 * C_d + 2 * C_p)
  set Z : Set ℝ^[N] := {x : ℝ^[N] | u x = 0}
  have hZ_meas : MeasurableSet Z := (isClosed_singleton.preimage hu.continuous).measurableSet
  set ρ_fn : ℝ → ℝ := fun r ↦
    volume.real (closedBall (0 : ℝ^[N]) r \ Z) / volume.real (closedBall (0 : ℝ^[N]) r)
  have h1_le : ∀ r : ℝ, 0 < r → 2 * r ≤ r₁ → 1 ≤ C_tot * ρ_fn r ^ (2 * δ) := by
    intro r hr_pos h2r_le
    have hU_pos : 0 < ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := by
      have hH_half := hH_pos (r / 2) ⟨half_pos hr_pos, by linarith⟩
      by_contra hle
      have hU0 : ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
      have hu0 : ∀ y ∈ ball (0 : ℝ^[N]) r, u y = 0 := fun y hy ↦ by
        by_contra hne
        exact (integral_sq_ball_pos_of_ne_zero hu.continuous hy hne).ne' hU0
      have hh0 : h (r / 2) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
        have hmem : (r / 2) • ω.1 ∈ ball (0 : ℝ^[N]) r := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le,
            mem_sphere_zero_iff_norm.mp ω.2, mul_one]; linarith
        dsimp only; rw [hu0 _ hmem, zero_pow two_ne_zero]; rfl
      have : H (r / 2) = 0 := by dsimp only [H]; rw [hh0, mul_zero]
      linarith
    have ⟨hdoub, hrev⟩ := hdoub_rev r hr_pos h2r_le
    have hcut := cutoff_fderiv_sq_integral_le hN hu hCcut hr_pos
    have hgrad_le : r ^ 2 * ∫ x : ℝ^[N], ‖fderiv ℝ (fun y ↦ smoothRadialCutoff r y * u y) x‖ ^ 2 ≤
        (2 * C_cut ^ 2 * C_d + 2 * C_p) * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := by
      have h1 : 2 * C_cut ^ 2 * ∫ x in ball (0 : ℝ^[N]) (2 * r), u x ^ 2 ≤
          2 * C_cut ^ 2 * (C_d * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2) :=
        mul_le_mul_of_nonneg_left hdoub (by positivity)
      linarith
    have hsob := holder_sobolev_ball_sq_bound hN hu hr_pos
    have hpref_nn : 0 ≤ (C_sob ^ 2 * ((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) *
        ω_N ^ (2 / (N : ℝ))) * ρ_fn r ^ (2 * δ) := by
      have hω_nn : 0 ≤ ω_N := measureReal_nonneg
      have hρ_nn : 0 ≤ ρ_fn r := div_nonneg measureReal_nonneg measureReal_nonneg
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hω_nn _))
        (Real.rpow_nonneg hρ_nn _)
    have hmain : ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 ≤
        C_tot * ρ_fn r ^ (2 * δ) * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := by
      calc ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2
          ≤ (C_sob ^ 2 * ((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) * ω_N ^ (2 / (N : ℝ))) *
              ρ_fn r ^ (2 * δ) *
              (r ^ 2 * ∫ x : ℝ^[N], ‖fderiv ℝ (fun y ↦ smoothRadialCutoff r y * u y) x‖ ^ 2) := hsob
        _ ≤ (C_sob ^ 2 * ((2 : ℝ) ^ N) ^ (2 / (N : ℝ) - 2 * δ) * ω_N ^ (2 / (N : ℝ))) *
              ρ_fn r ^ (2 * δ) *
              ((2 * C_cut ^ 2 * C_d + 2 * C_p) * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2) :=
            mul_le_mul_of_nonneg_left hgrad_le hpref_nn
        _ = C_tot * ρ_fn r ^ (2 * δ) * ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 := by
            dsimp only [C_tot]; ring
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hmain) hU_pos
  have hρ_lim : Tendsto ρ_fn (𝓝[>] 0) (𝓝 0) := by
    have htoReal : Tendsto (fun r : ℝ ↦
        (volume (Z ∩ closedBall (0 : ℝ^[N]) r) / volume (closedBall (0 : ℝ^[N]) r)).toReal)
        (𝓝[>] 0) (𝓝 1) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hdens
      simpa only [Function.comp_def, ENNReal.toReal_one] using h
    have hsub : Tendsto (fun r : ℝ ↦
        1 - (volume (Z ∩ closedBall (0 : ℝ^[N]) r) / volume (closedBall (0 : ℝ^[N]) r)).toReal)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub htoReal
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hvol_pos : 0 < volume.real (closedBall (0 : ℝ^[N]) r) :=
      ENNReal.toReal_pos
        (lt_of_lt_of_le (measure_ball_pos volume (0 : ℝ^[N]) hr)
          (measure_mono ball_subset_closedBall)).ne'
        measure_closedBall_lt_top.ne
    have hdiff_eq : closedBall (0 : ℝ^[N]) r \ Z =
        closedBall (0 : ℝ^[N]) r \ (Z ∩ closedBall (0 : ℝ^[N]) r) := by
      ext x; simp
    have hmeas_diff : volume.real (closedBall (0 : ℝ^[N]) r \ Z) =
        volume.real (closedBall (0 : ℝ^[N]) r) - volume.real (Z ∩ closedBall (0 : ℝ^[N]) r) := by
      rw [hdiff_eq, measureReal_sdiff inter_subset_right
        (hZ_meas.inter measurableSet_closedBall) measure_closedBall_lt_top.ne]
    dsimp only [ρ_fn]
    rw [ENNReal.toReal_div, hmeas_diff, sub_div, div_self hvol_pos.ne']
    rfl
  have h2δ_pos : 0 < 2 * δ := by dsimp only [δ]; positivity
  have hrhs_lim : Tendsto (fun r : ℝ ↦ C_tot * ρ_fn r ^ (2 * δ)) (𝓝[>] 0) (𝓝 0) := by
    have hpow := (Real.continuous_rpow_const h2δ_pos.le).continuousAt.tendsto.comp hρ_lim
    simpa only [Function.comp_def, Real.zero_rpow h2δ_pos.ne', mul_zero] using hpow.const_mul C_tot
  have hev : ∀ᶠ r in 𝓝[>] 0, 1 ≤ C_tot * ρ_fn r ^ (2 * δ) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr₁_ioo.1)] with r hr
    exact h1_le r hr.1 (by linarith [hr.2])
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hrhs_lim hev
  linarith

/-- Global unique continuation in dimension $N \ge 2$ from a positive-measure zero set. -/
theorem ucp_dim_ge_two {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i)
    (hzero : 0 < volume {x : ℝ^[N] | u x = 0})
    (hlap : ∀ (x₀ : ℝ^[N]) {R : ℝ}, 0 < R → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ x ∂(volume.restrict (ball x₀ R)), |∑ i : Fin N, g i i x| ≤ M * |u x|) :
    ∀ x : ℝ^[N], u x = 0 := by
  set Z : Set ℝ^[N] := {x : ℝ^[N] | u x = 0}
  have hZ_meas : MeasurableSet Z := (isClosed_singleton.preimage hu.continuous).measurableSet
  set U : Set ℝ^[N] := interior Z
  have hU_nonempty : U.Nonempty := by
    have hae := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ^[N]) Z
    have hexists : ∃ x₀ : ℝ^[N],
        Tendsto (fun r : ℝ ↦ volume (Z ∩ closedBall x₀ r) / volume (closedBall x₀ r))
          (𝓝[>] 0) (𝓝 1) := by
      by_contra hno
      push Not at hno
      have hfalse : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict Z), False :=
        hae.mono fun x hx ↦ hno x hx
      rw [ae_iff] at hfalse
      have hvol0 : volume Z = 0 := by
        simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hfalse
      exact hzero.ne' hvol0
    obtain ⟨x₀, hx₀_dens⟩ := hexists
    obtain ⟨M, hM, hlap_x₀⟩ := hlap x₀ one_pos
    obtain ⟨hu', hg_mem', hg_wd', hg_symm', hlap'⟩ :=
      translate_c1h2_solution hu hg_mem hg_wd hg_symm hlap_x₀
    have hdens' : Tendsto (fun r : ℝ ↦
        volume ({y : ℝ^[N] | u (y + x₀) = 0} ∩ closedBall (0 : ℝ^[N]) r) /
          volume (closedBall (0 : ℝ^[N]) r)) (𝓝[>] 0) (𝓝 1) := by
      refine hx₀_dens.congr fun r ↦ ?_
      have hmp : MeasurePreserving (fun y : ℝ^[N] ↦ y + x₀) volume volume :=
        measurePreserving_add_right volume x₀
      have hpre1 : (fun y : ℝ^[N] ↦ y + x₀) ⁻¹' (Z ∩ closedBall x₀ r) =
          {y : ℝ^[N] | u (y + x₀) = 0} ∩ closedBall (0 : ℝ^[N]) r := by
        ext y; simp [Z, mem_closedBall, dist_eq_norm]
      have hpre2 : (fun y : ℝ^[N] ↦ y + x₀) ⁻¹' closedBall x₀ r =
          closedBall (0 : ℝ^[N]) r := by
        ext y; simp [mem_closedBall, dist_eq_norm]
      rw [← hpre1, ← hpre2,
        hmp.measure_preimage (hZ_meas.inter measurableSet_closedBall).nullMeasurableSet,
        hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet]
    obtain ⟨r₀, hr₀_pos, hzero'⟩ := strong_ucp_density_point hN hu' hg_mem' hg_wd' hg_symm'
      hM one_pos hlap' hdens'
    refine ⟨x₀, mem_interior.mpr ⟨ball x₀ r₀, fun y hy ↦ ?_, isOpen_ball, mem_ball_self hr₀_pos⟩⟩
    change u y = 0
    have hy0 : y - x₀ ∈ ball (0 : ℝ^[N]) r₀ := by
      simpa only [mem_ball, dist_eq_norm, sub_zero] using hy
    simpa only [sub_add_cancel] using hzero' (y - x₀) hy0
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro x₁ hx₁
    obtain ⟨M, hM, hlap_x₁⟩ := hlap x₁ one_pos
    set r₀ : ℝ := min 1 (1 / (2 * (M + 1)))
    have hr₀_pos : 0 < r₀ := lt_min one_pos (by positivity)
    have hr₀_one : r₀ ≤ 1 := min_le_left _ _
    have hMr₀ : M * r₀ ^ 2 ≤ 1 / 2 := by
      have hr₀_M : r₀ ≤ 1 / (2 * (M + 1)) := min_le_right _ _
      have hr₀_sq : r₀ ^ 2 ≤ r₀ := by nlinarith
      have h1 : M * r₀ ^ 2 ≤ M * (1 / (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_left (hr₀_sq.trans hr₀_M) hM
      have h2 : M * (1 / (2 * (M + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact h1.trans h2
    set r₁ : ℝ := r₀ / 3
    have hr₁_pos : 0 < r₁ := by positivity
    obtain ⟨y, hyU, hydist⟩ := Metric.mem_closure_iff.mp hx₁ r₁ hr₁_pos
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior y hyU
    set a₀ : ℝ := min δ r₁
    have ha₀_pos : 0 < a₀ := lt_min hδ_pos hr₁_pos
    have hball_sub : ball y (2 * r₁) ⊆ ball x₁ 1 := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      have htri := dist_triangle z y x₁
      rw [dist_comm] at hydist
      have h3r₁ : 3 * r₁ = r₀ := by dsimp only [r₁]; ring
      linarith
    have hlap_y : ∀ᵐ z ∂((volume : Measure ℝ^[N]).restrict (ball y (2 * r₁))),
        |∑ i : Fin N, g i i z| ≤ M * |u z| :=
      ae_restrict_of_ae_restrict_of_subset hball_sub hlap_x₁
    obtain ⟨hu', hg_mem', hg_wd', hg_symm', hlap'⟩ :=
      translate_c1h2_solution hu hg_mem hg_wd hg_symm hlap_y
    have hzero_a₀ : ∀ w ∈ ball (0 : ℝ^[N]) a₀, u (w + y) = 0 := fun w hw ↦ by
      refine interior_subset (hδ_sub ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (min_le_left δ r₁)
    have hM2r₁ : M * (2 * r₁) ^ 2 ≤ 1 / 2 := by
      have hle : (2 * r₁) ^ 2 ≤ r₀ ^ 2 := by
        dsimp only [r₁]; nlinarith
      exact (mul_le_mul_of_nonneg_left hle hM).trans hMr₀
    have hzero_2r₁ := weak_ucp_ball hN hu' hg_mem' hg_wd' hg_symm' hM hlap' ha₀_pos
      (lt_of_le_of_lt (min_le_right δ r₁) (by linarith)) (by dsimp only [r₁]; linarith) le_rfl
      hM2r₁ hzero_a₀
    refine mem_interior.mpr ⟨ball y (2 * r₁), fun z hz ↦ ?_, isOpen_ball, ?_⟩
    · change u z = 0
      have hz0 : z - y ∈ ball (0 : ℝ^[N]) (2 * r₁) := by
        simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
      simpa only [sub_add_cancel] using hzero_2r₁ (z - y) hz0
    · rw [mem_ball]; linarith
  have hU_univ : U = univ := (isClopen_iff.mp ⟨hU_closed, isOpen_interior⟩).resolve_left
    hU_nonempty.ne_empty
  intro x
  have hxU : x ∈ U := hU_univ ▸ mem_univ x
  exact interior_subset hxU

/-! ### Complete proof under standard Lean axioms of Esteban--Lions directional monotonicity
nonexistence -/

/-- Pure-proof under standard Lean axioms of `TauCeti.estebanLions_monotone_nonexistence`. -/
theorem estebanLions_monotone_nonexistence_proof {N : ℕ} {p ρ lam : ℝ}
    {ν : ℝ^[N]} {ℓ : ℝ≥0∞} {V d_V : ℝ^[N] → ℝ}
    (hp : IsEnergySubcritical N p) (hρ : 0 < ρ)
    (hℓ : max (1 : ℝ≥0∞) (ENNReal.ofReal ((N : ℝ) / 2)) ≤ ℓ) (hℓ2 : N = 2 → ℓ ≠ 1)
    (hV : MemLp V ⊤ volume) (hdV : MemLp d_V ℓ volume)
    (hwd : HasWeakLineDerivOn volume ⊤Ω[N] V d_V ν)
    (hnonneg : ∀ᵐ x : ℝ^[N], 0 ≤ d_V x) (hne : ¬(d_V =ᵐ[volume] 0))
    {u : H₀¹(⊤Ω[N])} (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_reg : PaperLib.Sobolev.HasC1H2CoordRep u) :
    ¬ IsWeakSchrodingerSol ⊤Ω[N] p lam (-V) u := by
  intro hsol
  obtain ⟨u_rep, g, hu_cd, hu_ae, hg, hg_symm, hzero, hlap⟩ :=
    exists_c1h2_zeroSet_pos_and_laplacian_bound hp hℓ hℓ2 hV hdV hwd hnonneg hne hu_reg hsol
  have hN1 : 1 ≤ N := (isEnergySubcritical_iff.mp hp).1
  have hu_zero : ∀ x : ℝ^[N], u_rep x = 0 := by
    by_cases hN2 : 2 ≤ N
    · exact ucp_dim_ge_two hN2 hu_cd (fun i j ↦ (hg i j).1) (fun i j ↦ (hg i j).2)
        hg_symm hzero hlap
    · have hN_eq : N = 1 := by omega
      subst hN_eq
      exact ucp_dim_one hu_cd (fun i j ↦ (hg i j).1) (fun i j ↦ (hg i j).2) hzero hlap
  have hae_top : ae ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])) = ae volume := by
    simp [Opens.coe_top]
  have hval_ae : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])]
      (0 : ℝ^[N] → ℝ) := by
    rw [hae_top]
    exact hu_ae.trans (Eventually.of_forall hu_zero)
  have hval_zero : W1p.value (u : H¹(⊤Ω[N])) = 0 := by
    apply Lp.ext
    exact hval_ae.trans (Lp.coeFn_zero _ _ _).symm
  have hρ_eq : ρ = 0 := by
    rw [← mem_massSphere_iff.mp hu_sph, hval_zero, norm_zero]
  linarith

end TauCeti
end

