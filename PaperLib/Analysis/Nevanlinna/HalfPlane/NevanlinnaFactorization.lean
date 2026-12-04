module

public import PaperLib.Analysis.Nevanlinna.HalfPlane.BlaschkeProduct
public import PaperLib.Analysis.Nevanlinna.HalfPlane.BoundedTypeIntegrability
public import PaperLib.Analysis.Nevanlinna.HalfPlane.Characteristics
public import PaperLib.Analysis.Nevanlinna.HalfPlane.PoissonLogIntegral
public import Mathlib.Analysis.Meromorphic.Order

import PaperLib.Analysis.Complex.PoissonKernelUHP
import PaperLib.Analysis.Nevanlinna.HalfPlane.HarmonicMajorization
import PaperLib.Analysis.Nevanlinna.HalfPlane.Identities
import PaperLib.Analysis.Nevanlinna.HalfPlane.PolarIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Nevanlinna Factorization Theorem on the Upper Half-Plane

This module proves Nevanlinna's classical factorization theorem for functions of bounded
characteristic on the closed upper half-plane (Nevanlinna 1925, Satz 1):

* `ValueDistribution.exists_nevanlinna_factorization_of_uhpCharacteristic_bddAbove` factors every
  nondegenerate function `f` meromorphic on an open neighborhood `G ⊇ {z : ℂ | 0 ≤ z.im}` with
  `uhpCharacteristic f G r ≤ C` (`1 ≤ r`) as
  `θ * (uhpBlaschkeProd p₀ z / uhpBlaschkeProd p_inf z) * O_f z * Complex.exp (Complex.I * a * z)`
  where `‖θ‖ = 1`, `a : ℝ`, `p₀` and `p_inf` satisfy the Blaschke condition in `ℍ` (with `p_inf`
  supported at poles of `f`), and `O_f` is a nonvanishing holomorphic outer factor with
  `Real.log ‖O_f z‖ = ∫ t, poissonKernelUHP z t * Real.log ‖f (t : ℂ)‖`.

## Main declarations

* `ValueDistribution.exists_nevanlinna_factorization_of_uhpCharacteristic_bddAbove`
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory MeromorphicOn Metric PaperLib.Analysis.Complex
  Real Set Topology
open PaperLib.ValueDistribution
open scoped Interval

namespace ValueDistribution

private lemma add_I_ne_zero_of_im_gt {w : ℂ} (hw : (-1 / 2 : ℝ) < w.im) : w + Complex.I ≠ 0 :=
  fun h ↦ by have him := congrArg Complex.im h; simp at him; linarith

private lemma ofReal_add_I_ne_zero (t : ℝ) : (t : ℂ) + Complex.I ≠ 0 :=
  add_I_ne_zero_of_im_gt (by simp; norm_num)

private lemma ae_ne_real (c : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ c :=
  ae_iff.mpr (by simp)

private lemma uhpClosure_subset_cc_nf {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) :
    {z : ℂ | 0 ≤ z.im} ⊆ connectedComponentIn G Complex.I :=
  (convex_halfSpace_im_ge (r := (0 : ℝ))).isPreconnected.subset_connectedComponentIn (by simp) hG

private lemma summable_sigma_fin_of_nonneg {α : Type*} {n : α → ℕ} {f : α → ℝ}
    (hf_nn : ∀ a : α, 0 ≤ f a) (hf_sum : Summable (fun a : α ↦ (n a : ℝ) * f a)) :
    Summable (fun k : Σ a : α, Fin (n a) ↦ f k.1) := by
  classical
  refine summable_of_sum_le (fun k ↦ hf_nn k.1) (c := ∑' a : α, (n a : ℝ) * f a) fun s ↦ ?_
  let A : Finset α := s.image Sigma.fst
  let B : Finset (Σ a : α, Fin (n a)) := A.sigma fun a ↦ Finset.univ
  have hs_sub : s ⊆ B := fun k hk ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hk, Finset.mem_univ _⟩
  calc ∑ k ∈ s, f k.1
      ≤ ∑ k ∈ B, f k.1 := Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun k _ _ ↦ hf_nn k.1
    _ = ∑ a ∈ A, ∑ _ : Fin (n a), f a := by
        rw [show B = A.sigma fun a ↦ Finset.univ from rfl, Finset.sum_sigma]
    _ = ∑ a ∈ A, (n a : ℝ) * f a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑' a : α, (n a : ℝ) * f a :=
        hf_sum.sum_le_tsum A fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (hf_nn a)

private lemma countable_fin_sigma_eq_count {α : Type*} {n : α → ℕ} {f : α → ℂ}
    (hf_inj : Function.Injective f) (z₀ : ℂ) (a₀ : α) (ha₀ : f a₀ = z₀) :
    {k : Σ a : α, Fin (n a) | f k.1 = z₀}.Finite ∧
    ∀ hfin : {k : Σ a : α, Fin (n a) | f k.1 = z₀}.Finite,
      hfin.toFinset.card = n a₀ := by
  classical
  have hset : {k : Σ a : α, Fin (n a) | f k.1 = z₀} =
      Set.range (fun j : Fin (n a₀) ↦ (⟨a₀, j⟩ : Σ a : α, Fin (n a))) := by
    ext ⟨a, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro h
      have ha : a = a₀ := hf_inj (h.trans ha₀.symm)
      subst ha
      exact ⟨j, rfl⟩
    · rintro ⟨j', hj⟩
      have ha : a = a₀ := (congrArg Sigma.fst hj).symm
      rw [ha, ha₀]
  refine ⟨hset ▸ Set.finite_range _, fun hfin ↦ ?_⟩
  have heq : hfin.toFinset = Finset.univ.image
      (fun j : Fin (n a₀) ↦ (⟨a₀, j⟩ : Σ a : α, Fin (n a))) := by
    ext k
    simp [hset]
  rw [heq, Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by simpa using h,
    Finset.card_univ, Fintype.card_fin]

private lemma uhpPoleMult_inv_sub_uhpPoleMult_eq_divisor {f : ℂ → ℂ} {G : Set ℂ}
    (hf : MeromorphicOn f G) {z₀ : ℂ} (hz₀ : z₀ ∈ G) (hntop : meromorphicOrderAt f z₀ ≠ ⊤) :
    (uhpPoleMult f⁻¹ G z₀ : ℤ) - (uhpPoleMult f G z₀ : ℤ) = divisor f G z₀ := by
  have hdiv_inv : divisor f⁻¹ G z₀ = -divisor f G z₀ := by
    rw [divisor_apply hf.inv hz₀, divisor_apply hf hz₀, meromorphicOrderAt_inv]
    lift meromorphicOrderAt f z₀ to ℤ using hntop with d hd
    simp
  rw [uhpPoleMult_def, uhpPoleMult_def, hdiv_inv, neg_neg]
  omega

private lemma meromorphicOrderAt_uhpBlaschkeProd_sigma {f : ℂ → ℂ} {G : Set ℂ}
    {p : (Σ w : {w : ℂ // 0 < w.im}, Fin (uhpPoleMult f G w.1)) → ℂ}
    (hp_def : ∀ k, p k = k.1.1) (hp_im : ∀ k, 0 < (p k).im)
    (hsum : Summable (fun k ↦ (p k).im / (1 + ‖p k‖ ^ 2)))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    meromorphicOrderAt (uhpBlaschkeProd p) z₀ = (uhpPoleMult f G z₀ : ℤ) := by
  have han : AnalyticAt ℂ (uhpBlaschkeProd p) z₀ :=
    analyticOnNhd_uhpBlaschkeProd hp_im hsum z₀ hz₀
  rw [han.meromorphicOrderAt_eq]
  have hord_nat : analyticOrderAt (uhpBlaschkeProd p) z₀ = (uhpPoleMult f G z₀ : ℕ∞) := by
    by_cases hm0 : uhpPoleMult f G z₀ = 0
    · have hne : uhpBlaschkeProd p z₀ ≠ 0 := by
        rw [ne_eq, uhpBlaschkeProd_eq_zero_iff hp_im hsum hz₀]
        rintro ⟨⟨w, j⟩, hw⟩
        have hweq : w.1 = z₀ := (hp_def ⟨w, j⟩).symm.trans hw.symm
        rw [hweq] at j
        exact Fin.elim0 (hm0 ▸ j)
      rw [hm0, Nat.cast_zero]
      exact han.analyticOrderAt_eq_zero.mpr hne
    · have hfin_and := countable_fin_sigma_eq_count
        (n := fun w : {w : ℂ // 0 < w.im} ↦ uhpPoleMult f G w.1)
        (f := fun w : {w : ℂ // 0 < w.im} ↦ w.1) Subtype.val_injective z₀ ⟨z₀, hz₀⟩ rfl
      have hset_eq : {k | p k = z₀} = {k | k.1.1 = z₀} := by
        ext k; simp [hp_def k]
      have hfin : ({k | p k = z₀}).Finite := hset_eq ▸ hfin_and.1
      have hcard := analyticOrderNatAt_uhpBlaschkeProd hp_im hsum hz₀ hfin
      have heq_card : hfin.toFinset.card = uhpPoleMult f G z₀ := by
        have h1 : hfin.toFinset = hfin_and.1.toFinset := by
          ext k; simp [Set.Finite.mem_toFinset, hp_def k]
        rw [h1]
        exact hfin_and.2 hfin_and.1
      rw [heq_card] at hcard
      have hnt : analyticOrderAt (uhpBlaschkeProd p) z₀ ≠ ⊤ := fun htop ↦ by
        have hz : analyticOrderNatAt (uhpBlaschkeProd p) z₀ = 0 := by
          simp [analyticOrderNatAt, htop]
        exact hm0 (hcard ▸ hz)
      rw [← Nat.cast_analyticOrderNatAt hnt, hcard]
  rw [hord_nat]; rfl

private lemma uhp_countable_divisor_support {F : ℂ → ℂ} {G₀ : Set ℂ}
    (hUhp : UpperHalfPlane.upperHalfPlaneSet ⊆ G₀) :
    (UpperHalfPlane.upperHalfPlaneSet ∩ Function.support (divisor F G₀)).Countable := by
  let K : ℕ → Set ℂ := fun n ↦
    closedBall (0 : ℂ) ((n : ℝ) + 1) ∩ {z : ℂ | 1 / ((n : ℝ) + 1) ≤ z.im}
  have hK_cpt : ∀ n : ℕ, IsCompact (K n) := fun n ↦
    (isCompact_closedBall (0 : ℂ) _).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  have hK_sub : ∀ n : ℕ, K n ⊆ UpperHalfPlane.upperHalfPlaneSet := fun n z hz ↦
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hz.2
  have hK_fin : ∀ n : ℕ, (K n ∩ Function.support (divisor F G₀)).Finite := fun n ↦
    MeromorphicOn.divisor_finite_inter_support_of_isCompact (hK_cpt n)
      ((hK_sub n).trans hUhp) subset_rfl
  have hcov : UpperHalfPlane.upperHalfPlaneSet ∩ Function.support (divisor F G₀) ⊆
      ⋃ n : ℕ, (K n ∩ Function.support (divisor F G₀)) := fun z ⟨hz, hsup⟩ ↦ by
    have hzim : 0 < z.im := hz
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge ‖z‖
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge (1 / z.im)
    refine Set.mem_iUnion.mpr ⟨max n₁ n₂, ⟨⟨?_, ?_⟩, hsup⟩⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hn₁.trans (by exact_mod_cast (le_max_left n₁ n₂).trans (Nat.le_succ _))
    · change 1 / (((max n₁ n₂ : ℕ) : ℝ) + 1) ≤ z.im
      have h1 : (1 / z.im) ≤ ((max n₁ n₂ : ℕ) : ℝ) + 1 :=
        hn₂.trans (by exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_succ _))
      exact (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ hzim).mp h1 |>.trans_eq (mul_comm _ _))
  exact (Set.countable_iUnion fun n ↦ (hK_fin n).countable).mono hcov

/-- **Nevanlinna's factorization theorem on `ℍ` (Nevanlinna 1925, Satz 1)**: every nondegenerate
function `f` meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}` with
`uhpCharacteristic f G r ≤ C` (`1 ≤ r`) factors codiscretely on `ℍ` (and pointwise wherever `f`
is analytic in `ℍ`) as `θ * (B₀ z / B_inf z) * O_f z * Complex.exp (Complex.I * a * z)`, where
`‖θ‖ = 1`, `a : ℝ`, `B₀` and `B_inf` are upper half-plane Blaschke products (with `p_inf`
supported at poles of `f` in `ℍ`), and `O_f` is nonvanishing holomorphic on `ℍ` with
`Real.log ‖O_f z‖ = ∫ t, poissonKernelUHP z t * Real.log ‖f (t : ℂ)‖`. -/
theorem exists_nevanlinna_factorization_of_uhpCharacteristic_bddAbove
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf : MeromorphicOn f G)
    (hntop : ∀ w ∈ connectedComponentIn G Complex.I, meromorphicOrderAt f w ≠ ⊤)
    {C : ℝ} (hC : ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C) :
    ∃ (ι₀ ι_inf : Type) (p₀ : ι₀ → ℂ) (p_inf : ι_inf → ℂ)
      (O_f : ℂ → ℂ) (θ : ℂ) (a : ℝ),
      (∀ k : ι₀, 0 < (p₀ k).im) ∧
      Summable (fun k : ι₀ ↦ (p₀ k).im / (1 + ‖p₀ k‖ ^ 2)) ∧
      (∀ k : ι_inf, 0 < (p_inf k).im) ∧
      Summable (fun k : ι_inf ↦ (p_inf k).im / (1 + ‖p_inf k‖ ^ 2)) ∧
      (∀ k : ι_inf, ¬ AnalyticAt ℂ f (p_inf k)) ∧
      AnalyticOnNhd ℂ O_f UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, O_f z ≠ 0 ∧
        Real.log ‖O_f z‖ =
          ∫ t : ℝ, poissonKernelUHP z t * Real.log ‖f (t : ℂ)‖) ∧
      ‖θ‖ = 1 ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, AnalyticAt ℂ f z →
        f z = θ * (uhpBlaschkeProd p₀ z / uhpBlaschkeProd p_inf z) * O_f z *
          Complex.exp (Complex.I * (a : ℂ) * z)) ∧
      (f =ᶠ[codiscreteWithin UpperHalfPlane.upperHalfPlaneSet] fun z ↦
        θ * (uhpBlaschkeProd p₀ z / uhpBlaschkeProd p_inf z) * O_f z *
          Complex.exp (Complex.I * (a : ℂ) * z)) := by
  let G₀ : Set ℂ := connectedComponentIn G Complex.I
  have hG₀_open : IsOpen G₀ := hGo.connectedComponentIn
  have hG₀ : {z : ℂ | 0 ≤ z.im} ⊆ G₀ := uhpClosure_subset_cc_nf hG
  have hf₀ : MeromorphicOn f G₀ := hf.mono_set (connectedComponentIn_subset G Complex.I)
  let F : ℂ → ℂ := toMeromorphicNFOn f G₀
  have hF_nf : MeromorphicNFOn F G₀ := meromorphicNFOn_toMeromorphicNFOn f G₀
  have hF_m : MeromorphicOn F G₀ := hF_nf.meromorphicOn
  obtain ⟨C₁, _, hC₁⟩ := PaperLib.ValueDistribution.uhpCharacteristic_inv_abs_sub_le hGo hG hf
  let ι₀ := Σ (w : {w : ℂ // 0 < w.im}), Fin (uhpPoleMult f⁻¹ G w.1)
  let ι_inf := Σ (w : {w : ℂ // 0 < w.im}), Fin (uhpPoleMult f G w.1)
  let p₀ : ι₀ → ℂ := fun k ↦ k.1.1
  let p_inf : ι_inf → ℂ := fun k ↦ k.1.1
  have hp₀_im : ∀ k : ι₀, 0 < (p₀ k).im := fun k ↦ k.1.2
  have hp_inf_im : ∀ k : ι_inf, 0 < (p_inf k).im := fun k ↦ k.1.2
  have hsum_inf : Summable (fun k : ι_inf ↦ (p_inf k).im / (1 + ‖p_inf k‖ ^ 2)) :=
    summable_sigma_fin_of_nonneg (fun w ↦ div_nonneg w.2.le (by positivity))
      (summable_uhpPoleMult_mul_im_div_of_uhpCharacteristic_bddAbove hG hC)
  have hsum_0 : Summable (fun k : ι₀ ↦ (p₀ k).im / (1 + ‖p₀ k‖ ^ 2)) :=
    summable_sigma_fin_of_nonneg (fun w ↦ div_nonneg w.2.le (by positivity))
      (summable_uhpPoleMult_mul_im_div_of_uhpCharacteristic_bddAbove hG
        (C := C + C₁) fun r hr ↦ by linarith [hC r hr, (abs_le.mp (hC₁ r hr)).2])
  have hp_inf_sing : ∀ k : ι_inf, ¬ AnalyticAt ℂ f (p_inf k) := fun ⟨w, j⟩ han ↦ by
    have hm0 := uhpPoleMult_eq_zero_of_analyticAt (G := G) han
    rw [hm0] at j
    exact Fin.elim0 j
  let B₀ : ℂ → ℂ := uhpBlaschkeProd p₀
  let B_inf : ℂ → ℂ := uhpBlaschkeProd p_inf
  have hB₀_an : AnalyticOnNhd ℂ B₀ UpperHalfPlane.upperHalfPlaneSet :=
    analyticOnNhd_uhpBlaschkeProd hp₀_im hsum_0
  have hB_inf_an : AnalyticOnNhd ℂ B_inf UpperHalfPlane.upperHalfPlaneSet :=
    analyticOnNhd_uhpBlaschkeProd hp_inf_im hsum_inf
  let u : ℝ → ℝ := fun t ↦ Real.log ‖f (t : ℂ)‖
  have hu : Integrable (fun t : ℝ ↦ u t / (1 + t ^ 2)) volume :=
    integrable_log_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove hGo hG hf hC
  obtain ⟨H₀, hH₀_an, hH₀_re⟩ := exists_analyticOnNhd_re_eq_poissonIntegralUHP_of_integrable hu
  let O_f : ℂ → ℂ := fun z ↦ Complex.exp (H₀ z)
  have hOf_an : AnalyticOnNhd ℂ O_f UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦
    (hH₀_an z hz).cexp
  have hOf_prop : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, O_f z ≠ 0 ∧
      Real.log ‖O_f z‖ = ∫ t : ℝ, poissonKernelUHP z t * Real.log ‖f (t : ℂ)‖ := fun z hz ↦
    ⟨Complex.exp_ne_zero _, by
      dsimp only [O_f]
      rw [Complex.norm_exp, Real.log_exp, hH₀_re z hz]⟩
  let g : ℂ → ℂ := fun z ↦ (F z * B_inf z) / (B₀ z * O_f z)
  have hUhp_sub : UpperHalfPlane.upperHalfPlaneSet ⊆ G₀ := fun z hz ↦
    hG₀ (show (0 : ℝ) < z.im from hz).le
  have hg_m : MeromorphicOn g UpperHalfPlane.upperHalfPlaneSet :=
    ((hF_m.mono_set hUhp_sub).mul hB_inf_an.meromorphicOn).div
      (hB₀_an.meromorphicOn.mul hOf_an.meromorphicOn)
  have hg_ord0 : ∀ z₀ ∈ UpperHalfPlane.upperHalfPlaneSet, meromorphicOrderAt g z₀ = 0 :=
    fun z₀ hz₀ ↦ by
      have hz₀_G₀ : z₀ ∈ G₀ := hUhp_sub hz₀
      have hz₀_G : z₀ ∈ G := connectedComponentIn_subset G Complex.I hz₀_G₀
      have hFz₀_m : MeromorphicAt F z₀ := hF_m z₀ hz₀_G₀
      have hB_inf_m : MeromorphicAt B_inf z₀ := (hB_inf_an z₀ hz₀).meromorphicAt
      have hB₀_m : MeromorphicAt B₀ z₀ := (hB₀_an z₀ hz₀).meromorphicAt
      have hOf_m : MeromorphicAt O_f z₀ := (hOf_an z₀ hz₀).meromorphicAt
      rw [show g = (F * B_inf) / (B₀ * O_f) from rfl, meromorphicOrderAt_div (hFz₀_m.mul hB_inf_m)
        (hB₀_m.mul hOf_m), meromorphicOrderAt_mul hFz₀_m hB_inf_m,
        meromorphicOrderAt_mul hB₀_m hOf_m]
      have hord_F : meromorphicOrderAt F z₀ = (divisor f G z₀ : WithTop ℤ) := by
        rw [meromorphicOrderAt_toMeromorphicNFOn hf₀ hz₀_G₀, divisor_apply hf hz₀_G]
        have hnt := hntop z₀ hz₀_G₀
        lift meromorphicOrderAt f z₀ to ℤ using hnt with d hd
        simp
      have hord_B_inf : meromorphicOrderAt B_inf z₀ = (uhpPoleMult f G z₀ : ℤ) :=
        meromorphicOrderAt_uhpBlaschkeProd_sigma (fun _ ↦ rfl) hp_inf_im hsum_inf hz₀
      have hord_B₀ : meromorphicOrderAt B₀ z₀ = (uhpPoleMult f⁻¹ G z₀ : ℤ) :=
        meromorphicOrderAt_uhpBlaschkeProd_sigma (fun _ ↦ rfl) hp₀_im hsum_0 hz₀
      have hord_Of : meromorphicOrderAt O_f z₀ = 0 := by
        rw [(hOf_an z₀ hz₀).meromorphicOrderAt_eq,
          (hOf_an z₀ hz₀).analyticOrderAt_eq_zero.mpr (hOf_prop z₀ hz₀).1]
        rfl
      rw [hord_F, hord_B_inf, hord_B₀, hord_Of, add_zero]
      have hid := uhpPoleMult_inv_sub_uhpPoleMult_eq_divisor hf hz₀_G (hntop z₀ hz₀_G₀)
      norm_cast
      omega
  let G_hol : ℂ → ℂ := toMeromorphicNFOn g UpperHalfPlane.upperHalfPlaneSet
  have hGhol_nf : MeromorphicNFOn G_hol UpperHalfPlane.upperHalfPlaneSet :=
    meromorphicNFOn_toMeromorphicNFOn g UpperHalfPlane.upperHalfPlaneSet
  have hGhol_an : AnalyticOnNhd ℂ G_hol UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦
    (hGhol_nf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
      rw [meromorphicOrderAt_toMeromorphicNFOn hg_m hz, hg_ord0 z hz]
  have hGhol_ne0 : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, G_hol z ≠ 0 := fun z hz h0 ↦ by
    have hord := meromorphicOrderAt_toMeromorphicNFOn hg_m hz
    rw [hg_ord0 z hz, (hGhol_an z hz).meromorphicOrderAt_eq] at hord
    have h1 : analyticOrderAt G_hol z ≠ 0 :=
      (hGhol_an z hz).analyticOrderAt_eq_zero.not.mpr (not_not.mpr h0)
    rcases eq_or_ne (analyticOrderAt G_hol z) ⊤ with htop | hnt
    · rw [htop] at hord; simp at hord
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
      rw [← hn] at hord h1
      have hn0 : n = 0 := by
        have : (n : ℤ) = 0 := WithTop.coe_inj.mp (by simpa using hord)
        exact_mod_cast this
      exact h1 (by simp [hn0])
  have hGhol_eq_g_of : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      AnalyticAt ℂ f z → f z ≠ 0 → B₀ z ≠ 0 → B_inf z ≠ 0 → G_hol z = g z :=
    fun z hz hfz hfz0 hB0z hBiz ↦ by
      have hg_an : AnalyticAt ℂ g z := by
        have hF_ev : F =ᶠ[𝓝 z] f := by
          filter_upwards [(hG₀_open.inter (isOpen_analyticAt ℂ f)).mem_nhds
            ⟨hUhp_sub hz, hfz⟩] with w hw
          dsimp only [F]
          simp only [toMeromorphicNFOn, hf₀, ↓reduceDIte, hw.1]
          exact congrFun (toMeromorphicNFAt_eq_self.2 hw.2.meromorphicNFAt) w
        have hF_an : AnalyticAt ℂ F z := hfz.congr hF_ev.symm
        exact (hF_an.mul (hB_inf_an z hz)).div ((hB₀_an z hz).mul (hOf_an z hz))
          (mul_ne_zero hB0z (hOf_prop z hz).1)
      dsimp only [G_hol]
      simp only [toMeromorphicNFOn, hg_m, ↓reduceDIte, show z ∈ UpperHalfPlane.upperHalfPlaneSet
        from hz]
      exact congrFun (toMeromorphicNFAt_eq_self.2 hg_an.meromorphicNFAt) z
  let h_ext : ℂ → ℝ := fun z ↦ if 0 < z.im then Real.log ‖G_hol z‖ else 0
  have hh_harm : HarmonicOnNhd h_ext {z : ℂ | 0 < z.im} := fun z (hz : 0 < z.im) ↦ by
    refine (harmonicAt_congr_nhds ?_).2 ((hGhol_an z hz).harmonicAt_log_norm (hGhol_ne0 z hz))
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w (hw : 0 < w.im)
    simp only [h_ext, hw, ↓reduceIte]
  have hh_real : ∀ t : ℝ, h_ext (t : ℂ) = 0 := fun t ↦ by simp [h_ext]
  have hh_cont : ContinuousOn h_ext {z : ℂ | 0 ≤ z.im} := by
    intro z₀ (hz₀ : 0 ≤ z₀.im)
    by_cases hpos : 0 < z₀.im
    · exact ((hh_harm z₀ hpos).1.continuousAt).continuousWithinAt
    · have him0 : z₀.im = 0 := le_antisymm (not_lt.mp hpos) hz₀
      let t₀ : ℝ := z₀.re
      have hz₀_eq : z₀ = (t₀ : ℂ) := Complex.ext rfl (by simp [him0, t₀])
      rw [hz₀_eq]
      have ht₀_G₀ : (t₀ : ℂ) ∈ G₀ := hG₀ (by simp)
      have hnt_t₀ := hntop (t₀ : ℂ) ht₀_G₀
      lift meromorphicOrderAt f (t₀ : ℂ) to ℤ using hnt_t₀ with k hk
      obtain ⟨g₀, hg₀_an, hg₀_ne, hfev⟩ :=
        (meromorphicOrderAt_eq_int_iff (hf₀ (t₀ : ℂ) ht₀_G₀)).mp hk.symm
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.mp hG₀_open (t₀ : ℂ) ht₀_G₀
      obtain ⟨δ₂, hδ₂, hδ₂_an⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ g₀) (t₀ : ℂ) hg₀_an
      obtain ⟨δ₂', hδ₂', hδ₂'_ne⟩ := Metric.mem_nhds_iff.mp
        (hg₀_an.continuousAt.eventually_ne hg₀_ne)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hfev
      obtain ⟨δ₃, hδ₃, hδ₃_eq⟩ := hfev
      let δ : ℝ := min δ₁ (min δ₂ (min δ₂' δ₃))
      have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₂' hδ₃))
      have hball_prop : ∀ z ∈ ball (t₀ : ℂ) δ \ {(t₀ : ℂ)},
          AnalyticAt ℂ f z ∧ f z ≠ 0 ∧ f z = (z - (t₀ : ℂ)) ^ k * g₀ z := fun z ⟨hzb, hzne⟩ ↦ by
        have hopen_punc : IsOpen (ball (t₀ : ℂ) δ \ {(t₀ : ℂ)}) :=
          Metric.isOpen_ball.sdiff isClosed_singleton
        have heq_f : f =ᶠ[𝓝 z] fun w ↦ (w - (t₀ : ℂ)) ^ k * g₀ w := by
          filter_upwards [hopen_punc.mem_nhds ⟨hzb, hzne⟩] with w ⟨hwb, hwne⟩
          have hw3 : dist w (t₀ : ℂ) < δ₃ :=
            (Metric.mem_ball.mp hwb).trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          simpa [smul_eq_mul] using hδ₃_eq hw3 hwne
        have hz2 : z ∈ ball (t₀ : ℂ) δ₂ :=
          Metric.mem_ball.mpr ((Metric.mem_ball.mp hzb).trans_le
            ((min_le_right _ _).trans (min_le_left _ _)))
        have hz2' : z ∈ ball (t₀ : ℂ) δ₂' :=
          Metric.mem_ball.mpr ((Metric.mem_ball.mp hzb).trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        have hg₀_az : AnalyticAt ℂ g₀ z := hδ₂_an hz2
        have hg₀_nz : g₀ z ≠ 0 := hδ₂'_ne hz2'
        have hzsub_ne : z - (t₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
        have hpow_an : AnalyticAt ℂ (fun w : ℂ ↦ (w - (t₀ : ℂ)) ^ k) z :=
          (analyticAt_id.sub analyticAt_const).zpow hzsub_ne
        have hpow_ne : (z - (t₀ : ℂ)) ^ k ≠ 0 := zpow_ne_zero k hzsub_ne
        exact ⟨(hpow_an.mul hg₀_az).congr heq_f.symm,
          by rw [heq_f.eq_of_nhds]; exact mul_ne_zero hpow_ne hg₀_nz,
          heq_f.eq_of_nhds⟩
      have havoid_0 : ∀ j : ι₀, p₀ j ∉ ball (t₀ : ℂ) δ := fun j hj ↦ by
        have hne_t₀ : p₀ j ≠ (t₀ : ℂ) := fun h ↦ by
          have := congrArg Complex.im h
          simp only [Complex.ofReal_im] at this
          linarith [hp₀_im j]
        have hp_prop := hball_prop (p₀ j) ⟨hj, hne_t₀⟩
        have hm0 := uhpPoleMult_eq_zero_of_analyticAt (G := G) (hp_prop.1.inv hp_prop.2.1)
        rcases j with ⟨w, m⟩
        dsimp only [p₀] at hm0
        rw [hm0] at m
        exact Fin.elim0 m
      have havoid_inf : ∀ j : ι_inf, p_inf j ∉ ball (t₀ : ℂ) δ := fun j hj ↦ by
        have hne_t₀ : p_inf j ≠ (t₀ : ℂ) := fun h ↦ by
          have := congrArg Complex.im h
          simp only [Complex.ofReal_im] at this
          linarith [hp_inf_im j]
        exact hp_inf_sing j (hball_prop (p_inf j) ⟨hj, hne_t₀⟩).1
      obtain ⟨hB₀_an_t₀, hB₀_norm_t₀⟩ :=
        uhpBlaschkeProd_analyticAt_ofReal hp₀_im hsum_0 ⟨δ, hδ_pos, havoid_0⟩
      obtain ⟨hBi_an_t₀, hBi_norm_t₀⟩ :=
        uhpBlaschkeProd_analyticAt_ofReal hp_inf_im hsum_inf ⟨δ, hδ_pos, havoid_inf⟩
      let u₂ : ℝ → ℝ := fun t ↦
        if t = t₀ then Real.log ‖g₀ (t₀ : ℂ)‖ + (k : ℝ) * Real.log ‖(t₀ : ℂ) + Complex.I‖
        else u t - (k : ℝ) * Real.log ‖((t : ℂ) - (t₀ : ℂ)) / ((t : ℂ) + Complex.I)‖
      have hu₂_eq_near : ∀ t ∈ Metric.ball t₀ δ,
          u₂ t = Real.log ‖g₀ (t : ℂ)‖ + (k : ℝ) * Real.log ‖(t : ℂ) + Complex.I‖ := fun t ht ↦ by
        by_cases hteq : t = t₀
        · subst hteq; simp [u₂]
        · have htc_ball : (t : ℂ) ∈ ball (t₀ : ℂ) δ \ {(t₀ : ℂ)} :=
            ⟨Metric.mem_ball.mpr (by
              rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact Metric.mem_ball.mp ht), fun h ↦ hteq (Complex.ofReal_injective h)⟩
          have hfp := hball_prop (t : ℂ) htc_ball
          have htc_ne : (t : ℂ) - (t₀ : ℂ) ≠ 0 := sub_ne_zero.mpr htc_ball.2
          have htc_I : (t : ℂ) + Complex.I ≠ 0 := ofReal_add_I_ne_zero t
          have hz2' : (t : ℂ) ∈ ball (t₀ : ℂ) δ₂' :=
            Metric.mem_ball.mpr ((Metric.mem_ball.mp htc_ball.1).trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          have hg₀_t_ne : g₀ (t : ℂ) ≠ 0 := hδ₂'_ne hz2'
          simp only [u₂, hteq, ↓reduceIte, u]
          rw [hfp.2.2, norm_mul, norm_zpow,
            Real.log_mul (zpow_ne_zero k (norm_ne_zero_iff.mpr htc_ne))
              (norm_ne_zero_iff.mpr hg₀_t_ne),
            Real.log_zpow, norm_div,
            Real.log_div (norm_ne_zero_iff.mpr htc_ne) (norm_ne_zero_iff.mpr htc_I)]
          ring
      have hu₂_cont : ContinuousAt u₂ t₀ := by
        have hc : ContinuousAt (fun t : ℝ ↦
            Real.log ‖g₀ (t : ℂ)‖ + (k : ℝ) * Real.log ‖(t : ℂ) + Complex.I‖) t₀ := by
          refine ContinuousAt.add ?_ (continuousAt_const.mul ?_)
          · exact ((hg₀_an.continuousAt.comp Complex.continuous_ofReal.continuousAt).norm.log
              (norm_ne_zero_iff.mpr hg₀_ne))
          · exact ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).norm.log
              (norm_ne_zero_iff.mpr (ofReal_add_I_ne_zero t₀)))
        refine hc.congr ?_
        filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with t ht
        exact (hu₂_eq_near t ht).symm
      have hu₂_int : Integrable (fun t : ℝ ↦ u₂ t / (1 + t ^ 2)) volume := by
        have hlog_int : Integrable (fun t : ℝ ↦
            Real.log ‖((t : ℂ) - (t₀ : ℂ)) / ((t : ℂ) + Complex.I)‖ / (1 + t ^ 2)) volume := by
          have hi := (Complex.poissonIntegralUHP_log_norm_sub_div_add_I (a := (t₀ : ℂ))
            (z := Complex.I) (by simp) (by simp)).1
          refine (hi.const_mul Real.pi).congr (.of_forall fun t ↦ ?_)
          have hP : poissonKernelUHP Complex.I t = 1 / (Real.pi * (1 + t ^ 2)) := by
            rw [poissonKernelUHP_def]
            simp only [Complex.I_re, Complex.I_im, zero_sub, neg_sq]
            field_simp [Real.pi_pos.ne']; ring
          dsimp only; rw [hP]; field_simp [Real.pi_pos.ne']
        refine (hu.sub (hlog_int.const_mul (k : ℝ))).congr ?_
        filter_upwards [ae_ne_real t₀] with t hne
        simp only [Pi.sub_apply, u₂, hne, ↓reduceIte]; ring
      have hlim_upper : Tendsto h_ext (𝓝[{z : ℂ | 0 < z.im}] (t₀ : ℂ)) (𝓝 0) := by
        have hP_lim := tendsto_poissonIntegralUHP_of_integrable hu₂_int hu₂_cont
        have hg₀_lim : Tendsto (fun z : ℂ ↦
            Real.log ‖g₀ z‖ + (k : ℝ) * Real.log ‖z + Complex.I‖) (𝓝 (t₀ : ℂ))
            (𝓝 (u₂ t₀)) := by
          have h1 : ContinuousAt (fun z : ℂ ↦
              Real.log ‖g₀ z‖ + (k : ℝ) * Real.log ‖z + Complex.I‖) (t₀ : ℂ) :=
            (hg₀_an.continuousAt.norm.log (norm_ne_zero_iff.mpr hg₀_ne)).add
              (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).norm.log
                (norm_ne_zero_iff.mpr (ofReal_add_I_ne_zero t₀))))
          simpa [hu₂_eq_near t₀ (Metric.mem_ball_self hδ_pos)] using h1.tendsto
        have hB₀_lim : Tendsto (fun z : ℂ ↦ Real.log ‖B₀ z‖) (𝓝 (t₀ : ℂ)) (𝓝 0) := by
          have h1 : ContinuousAt (fun z : ℂ ↦ Real.log ‖B₀ z‖) (t₀ : ℂ) :=
            hB₀_an_t₀.continuousAt.norm.log (by rw [hB₀_norm_t₀]; norm_num)
          have ht := h1.tendsto
          rwa [show B₀ (t₀ : ℂ) = uhpBlaschkeProd p₀ (t₀ : ℂ) from rfl,
            hB₀_norm_t₀, Real.log_one] at ht
        have hBi_lim : Tendsto (fun z : ℂ ↦ Real.log ‖B_inf z‖) (𝓝 (t₀ : ℂ)) (𝓝 0) := by
          have h1 : ContinuousAt (fun z : ℂ ↦ Real.log ‖B_inf z‖) (t₀ : ℂ) :=
            hBi_an_t₀.continuousAt.norm.log (by rw [hBi_norm_t₀]; norm_num)
          have ht := h1.tendsto
          rwa [show B_inf (t₀ : ℂ) = uhpBlaschkeProd p_inf (t₀ : ℂ) from rfl,
            hBi_norm_t₀, Real.log_one] at ht
        have hcomb := (((hg₀_lim.mono_left nhdsWithin_le_nhds).add
          (hBi_lim.mono_left nhdsWithin_le_nhds)).sub
          (hB₀_lim.mono_left nhdsWithin_le_nhds)).sub hP_lim
        rw [add_zero, sub_zero, sub_self] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [inter_mem_nhdsWithin {z : ℂ | 0 < z.im}
          (Metric.ball_mem_nhds (t₀ : ℂ) hδ_pos)] with z ⟨hz_im, hz_ball⟩
        have hne_t₀ : z ≠ (t₀ : ℂ) := fun h ↦ by
          have := congrArg Complex.im h
          simp only [Complex.ofReal_im] at this
          linarith [show 0 < z.im from hz_im]
        have hfp := hball_prop z ⟨hz_ball, hne_t₀⟩
        have hB₀_ne : B₀ z ≠ 0 := by
          rw [ne_eq, uhpBlaschkeProd_eq_zero_iff hp₀_im hsum_0 hz_im]
          rintro ⟨j, rfl⟩
          exact havoid_0 j hz_ball
        have hBi_ne : B_inf z ≠ 0 := by
          rw [ne_eq, uhpBlaschkeProd_eq_zero_iff hp_inf_im hsum_inf hz_im]
          rintro ⟨j, rfl⟩
          exact havoid_inf j hz_ball
        have hz2' : z ∈ ball (t₀ : ℂ) δ₂' :=
          Metric.mem_ball.mpr ((Metric.mem_ball.mp hz_ball).trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        have hg₀_zne : g₀ z ≠ 0 := hδ₂'_ne hz2'
        have hzI_ne : z + Complex.I ≠ 0 :=
          add_I_ne_zero_of_im_gt (by linarith [show 0 < z.im from hz_im])
        have hG_eq : G_hol z = ((z - (t₀ : ℂ)) ^ k * g₀ z * B_inf z) / (B₀ z * O_f z) := by
          rw [hGhol_eq_g_of z hz_im hfp.1 hfp.2.1 hB₀_ne hBi_ne]
          dsimp only [g]
          have hFz_eq : F z = f z := by
            dsimp only [F]
            simp only [toMeromorphicNFOn, hf₀, ↓reduceDIte, hUhp_sub hz_im]
            exact congrFun (toMeromorphicNFAt_eq_self.2 hfp.1.meromorphicNFAt) z
          rw [hFz_eq, hfp.2.2]
        have hlog_G : h_ext z =
            Real.log ‖(z - (t₀ : ℂ)) ^ k * g₀ z‖ + Real.log ‖B_inf z‖ -
              Real.log ‖B₀ z‖ - Real.log ‖O_f z‖ := by
          have hpow_ne : ‖(z - (t₀ : ℂ)) ^ k‖ ≠ 0 :=
            norm_ne_zero_iff.mpr (zpow_ne_zero k (sub_ne_zero.mpr hne_t₀))
          have hg₀_nz : ‖g₀ z‖ ≠ 0 := norm_ne_zero_iff.mpr hg₀_zne
          have hBi_nz : ‖B_inf z‖ ≠ 0 := norm_ne_zero_iff.mpr hBi_ne
          have hB₀_nz : ‖B₀ z‖ ≠ 0 := norm_ne_zero_iff.mpr hB₀_ne
          have hOf_nz : ‖O_f z‖ ≠ 0 := norm_ne_zero_iff.mpr (hOf_prop z hz_im).1
          simp only [h_ext, show 0 < z.im from hz_im, ↓reduceIte, hG_eq, norm_div, norm_mul]
          rw [Real.log_div (mul_ne_zero (mul_ne_zero hpow_ne hg₀_nz) hBi_nz)
              (mul_ne_zero hB₀_nz hOf_nz),
            Real.log_mul (mul_ne_zero hpow_ne hg₀_nz) hBi_nz,
            Real.log_mul hB₀_nz hOf_nz]
          ring
        have hOf_split : Real.log ‖O_f z‖ =
            (k : ℝ) * Real.log ‖(z - (t₀ : ℂ)) / (z + Complex.I)‖ +
              ∫ t : ℝ, poissonKernelUHP z t * u₂ t := by
          rw [(hOf_prop z hz_im).2]
          have hP_log := Complex.poissonIntegralUHP_log_norm_sub_div_add_I (a := (t₀ : ℂ))
            (by simp) hz_im
          have hPu₂ : Integrable (fun t : ℝ ↦ poissonKernelUHP z t * u₂ t) volume := by
            have hu_P : Integrable (fun t : ℝ ↦ poissonKernelUHP z t * u t) volume := by
              have hP_bd : ∃ C_P : ℝ, 0 ≤ C_P ∧
                  ∀ t : ℝ, poissonKernelUHP z t ≤ C_P / (1 + t ^ 2) := by
                have hz_pos : 0 < z.im := hz_im
                let C_P : ℝ := (2 / Real.pi) * max ((1 + 4 * z.re ^ 2) / z.im) z.im
                refine ⟨C_P, by positivity, fun t ↦ ?_⟩
                have hnum : 1 + t ^ 2 ≤ 2 * (z.re - t) ^ 2 + (1 + 4 * z.re ^ 2) := by
                  nlinarith [sq_nonneg (t - 2 * z.re), sq_nonneg t, sq_nonneg z.re]
                have h1 : 1 + 4 * z.re ^ 2 ≤ z.im * max ((1 + 4 * z.re ^ 2) / z.im) z.im := by
                  calc 1 + 4 * z.re ^ 2 = z.im * ((1 + 4 * z.re ^ 2) / z.im) :=
                        (mul_div_cancel₀ _ hz_pos.ne').symm
                    _ ≤ z.im * max ((1 + 4 * z.re ^ 2) / z.im) z.im :=
                        mul_le_mul_of_nonneg_left (le_max_left _ _) hz_pos.le
                have h2 : z.im ≤ max ((1 + 4 * z.re ^ 2) / z.im) z.im := le_max_right _ _
                have h3 : z.im * (2 * (z.re - t) ^ 2) ≤
                    (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im) * (z.re - t) ^ 2 := by
                  nlinarith [sq_nonneg (z.re - t)]
                have h4 : z.im * (1 + 4 * z.re ^ 2) ≤
                    (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im) * z.im ^ 2 := by
                  nlinarith [sq_nonneg z.im, h1]
                have hratio : z.im * (1 + t ^ 2) ≤
                    (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im) *
                      ((z.re - t) ^ 2 + z.im ^ 2) := by
                  nlinarith [mul_le_mul_of_nonneg_left hnum hz_pos.le]
                have hratio' : (1 / Real.pi) * (z.im * (1 + t ^ 2)) ≤
                    (1 / Real.pi) * (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im *
                      ((z.re - t) ^ 2 + z.im ^ 2)) :=
                  mul_le_mul_of_nonneg_left hratio (by positivity)
                rw [poissonKernelUHP_def, ← mul_div_assoc,
                  div_le_div_iff₀ (by positivity) (by positivity)]
                calc 1 / Real.pi * z.im * (1 + t ^ 2)
                    = (1 / Real.pi) * (z.im * (1 + t ^ 2)) := by ring
                  _ ≤ (1 / Real.pi) * (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im *
                        ((z.re - t) ^ 2 + z.im ^ 2)) := hratio'
                  _ = C_P * ((z.re - t) ^ 2 + z.im ^ 2) := by dsimp only [C_P]; ring
              obtain ⟨C_P, hCP_nn, hCP⟩ := hP_bd
              have hu_meas : AEStronglyMeasurable u volume := by
                have h2 : Continuous (fun t : ℝ ↦ 1 + t ^ 2) :=
                  continuous_const.add (continuous_pow 2)
                refine (hu.aestronglyMeasurable.mul h2.aestronglyMeasurable).congr
                  (.of_forall fun t ↦ ?_)
                exact div_mul_cancel₀ _ (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
              refine (hu.norm.const_mul C_P).mono'
                ((integrable_poissonKernelUHP hz_im).aestronglyMeasurable.mul hu_meas)
                (.of_forall fun t ↦ ?_)
              have hP_nn := poissonKernelUHP_nonneg hz_im t
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP_nn]
              calc poissonKernelUHP z t * |u t|
                  ≤ (C_P / (1 + t ^ 2)) * |u t| := by gcongr; exact hCP t
                _ = C_P * ‖u t / (1 + t ^ 2)‖ := by
                    rw [Real.norm_eq_abs, abs_div,
                      abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]; ring
            refine (hu_P.sub (hP_log.1.const_mul (k : ℝ))).congr ?_
            filter_upwards [ae_ne_real t₀] with t hne
            simp only [Pi.sub_apply, u₂, hne, ↓reduceIte]; ring
          have hsum_int : ∫ t : ℝ, poissonKernelUHP z t * u t =
              ∫ t : ℝ, ((k : ℝ) * (poissonKernelUHP z t *
                Real.log ‖((t : ℂ) - (t₀ : ℂ)) / ((t : ℂ) + Complex.I)‖) +
                poissonKernelUHP z t * u₂ t) := by
            refine integral_congr_ae ?_
            filter_upwards [ae_ne_real t₀] with t hne
            simp only [u₂, hne, ↓reduceIte]; ring
          rw [hsum_int, integral_add (hP_log.1.const_mul (k : ℝ)) hPu₂, integral_const_mul,
            hP_log.2]
        rw [hlog_G, hOf_split, norm_mul, norm_zpow,
          Real.log_mul (zpow_ne_zero k (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_t₀)))
            (norm_ne_zero_iff.mpr hg₀_zne),
          Real.log_zpow, norm_div,
          Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_t₀))
            (norm_ne_zero_iff.mpr hzI_ne)]
        ring
      have hsplit : {z : ℂ | 0 ≤ z.im} = {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im = 0} := by
        ext z; change 0 ≤ z.im ↔ 0 < z.im ∨ z.im = 0; exact le_iff_lt_or_eq.trans (by tauto)
      rw [hsplit]
      refine ContinuousWithinAt.union ?_ ?_
      · rw [ContinuousWithinAt, show h_ext (t₀ : ℂ) = 0 from hh_real t₀]
        exact hlim_upper
      · rw [ContinuousWithinAt, show h_ext (t₀ : ℂ) = 0 from hh_real t₀]
        exact tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with z (hz : z.im = 0)
          simp [h_ext, hz])
  have hh_arc_bdd : ∃ C_arc : ℝ, ∀ᶠ r in atTop,
      uhpArcAvg (fun z ↦ max (h_ext z) 0) r ≤ C_arc := by
    have hu_abs_int : Integrable (fun t : ℝ ↦ |u t| / (1 + t ^ 2)) volume := by
      refine hu.norm.congr (.of_forall fun t ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    let C_arc : ℝ := max 0 C + 4 * ∑' k : ι₀, (p₀ k).im / (1 + ‖p₀ k‖ ^ 2) +
      (10 / Real.pi) * ∫ t : ℝ, |u t| / (1 + t ^ 2)
    refine ⟨C_arc, eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have h1_le := uhpArcAvg_neg_log_norm_uhpBlaschkeProd_le hp₀_im hsum_0 hr
    have h2_le := Complex.uhpArcAvg_poissonIntegralUHP_abs_le hu hr
    have h3_int := intervalIntegrable_uhpProximityArc hG₀ hF_m hr_pos.le
    let bad_set : Set ℂ := ({z : ℂ | ¬ AnalyticAt ℂ f z} ∩ {z : ℂ | 0 ≤ z.im}) ∪
      Set.range p₀ ∪ Set.range p_inf ∪ {z : ℂ | z ∈ UpperHalfPlane.upperHalfPlaneSet ∧ F z = 0}
    have hbad_count : bad_set.Countable := by
      obtain ⟨hC_cnt, _, _⟩ := exists_countable_toMeromorphicNFOn_eq hGo hG hf
      have hc₀ : Countable ι₀ := by
        have hsupp : Function.support (fun k : ι₀ ↦ (p₀ k).im / (1 + ‖p₀ k‖ ^ 2)) = Set.univ := by
          ext k; simp only [Function.mem_support, Set.mem_univ, iff_true]
          exact (div_pos (hp₀_im k) (by positivity)).ne'
        have hc := hsum_0.countable_support; rw [hsupp] at hc
        exact Set.countable_univ_iff.mp hc
      have hc_inf : Countable ι_inf := by
        have hsupp : Function.support (fun k : ι_inf ↦ (p_inf k).im / (1 + ‖p_inf k‖ ^ 2)) =
            Set.univ := by
          ext k; simp only [Function.mem_support, Set.mem_univ, iff_true]
          exact (div_pos (hp_inf_im k) (by positivity)).ne'
        have hc := hsum_inf.countable_support; rw [hsupp] at hc
        exact Set.countable_univ_iff.mp hc
      have hzero_cnt : ({z : ℂ | z ∈ UpperHalfPlane.upperHalfPlaneSet ∧ F z = 0}).Countable := by
        have hsub : {z : ℂ | z ∈ UpperHalfPlane.upperHalfPlaneSet ∧ F z = 0} ⊆
            UpperHalfPlane.upperHalfPlaneSet ∩ Function.support (divisor F G₀) :=
          fun z ⟨hz, hz0⟩ ↦ by
          refine ⟨hz, ?_⟩
          rw [Function.mem_support, divisor_apply hF_m (hUhp_sub hz)]
          intro hdiv
          have hord0 : meromorphicOrderAt F z = 0 := by
            have hnt : meromorphicOrderAt F z ≠ ⊤ := by
              rw [meromorphicOrderAt_toMeromorphicNFOn hf₀ (hUhp_sub hz)]
              exact hntop z (hUhp_sub hz)
            lift meromorphicOrderAt F z to ℤ using hnt with d hd
            simp at hdiv
            simp [hdiv]
          have hFa : AnalyticAt ℂ F z :=
            (hF_nf (hUhp_sub hz)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hord0])
          have hne0 : F z ≠ 0 := fun h ↦ by
            have h1 := hFa.analyticOrderAt_eq_zero.not.mpr (not_not.mpr h)
            have h2 := hFa.meromorphicOrderAt_eq
            rw [hord0] at h2
            rcases eq_or_ne (analyticOrderAt F z) ⊤ with htop | hnt
            · rw [htop] at h2; simp at h2
            · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
              rw [← hn] at h1 h2
              have hn0 : n = 0 := by
                have : (n : ℤ) = 0 := WithTop.coe_inj.mp (by simpa using h2.symm)
                exact_mod_cast this
              exact h1 (by simp [hn0])
          exact hne0 hz0
        exact (uhp_countable_divisor_support hUhp_sub).mono hsub
      exact ((hC_cnt.union (Set.countable_range p₀)).union
        (Set.countable_range p_inf)).union hzero_cnt
    have hinj_arc : Set.InjOn (uhpPolarPt r) (Set.Ioo 0 Real.pi) := fun x hx y hy heq ↦
      Real.strictAntiOn_cos.injOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩
        (mul_left_cancel₀ hr_pos.ne' <| by
          simpa [uhpPolarPt_def, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re heq)
    have hbad_arc_cnt : (Set.Ioo 0 Real.pi ∩ ((uhpPolarPt r) ⁻¹' bad_set)).Countable :=
      Set.MapsTo.countable_of_injOn (f := uhpPolarPt r) (fun _ h ↦ h.2)
        (hinj_arc.mono Set.inter_subset_left) hbad_count
    have hm_bad : (volume.restrict (Set.Ioc 0 Real.pi))
        ((Set.Ioo 0 Real.pi ∩ ((uhpPolarPt r) ⁻¹' bad_set)) ∪ {Real.pi}) = 0 :=
      le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq
        ((hbad_arc_cnt.union (Set.countable_singleton _)).measure_zero _))
    let RHS : ℝ → ℝ := fun θ ↦
      Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ +
      (-Real.log ‖B₀ (uhpPolarPt r θ)‖) * Real.sin θ +
      |∫ t : ℝ, poissonKernelUHP (uhpPolarPt r θ) t * u t| * Real.sin θ
    have hae_le : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 Real.pi)),
        max (h_ext (uhpPolarPt r θ)) 0 * Real.sin θ ≤ RHS θ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        measure_eq_zero_iff_ae_notMem.mp hm_bad] with θ hθ_ioc hθ_nb
      have hθ_ne_pi : θ ≠ Real.pi := fun h ↦ hθ_nb (Or.inr h)
      have hθ_oo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ_ioc.1, lt_of_le_of_ne hθ_ioc.2 hθ_ne_pi⟩
      have hz_im : 0 < (uhpPolarPt r θ).im := by
        rw [uhpPolarPt_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero, Complex.exp_ofReal_mul_I_im]
        exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ_oo.1 hθ_oo.2)
      have hnbad : uhpPolarPt r θ ∉ bad_set := fun hc ↦
        hθ_nb (Or.inl ⟨hθ_oo, hc⟩)
      have han_f : AnalyticAt ℂ f (uhpPolarPt r θ) := by
        by_contra hna
        exact hnbad (Or.inl (Or.inl (Or.inl ⟨hna, hz_im.le⟩)))
      have hB₀_ne : B₀ (uhpPolarPt r θ) ≠ 0 := by
        rw [ne_eq, uhpBlaschkeProd_eq_zero_iff hp₀_im hsum_0 hz_im]
        rintro ⟨k, hk⟩
        exact hnbad (Or.inl (Or.inl (Or.inr ⟨k, hk.symm⟩)))
      have hBi_ne : B_inf (uhpPolarPt r θ) ≠ 0 := by
        rw [ne_eq, uhpBlaschkeProd_eq_zero_iff hp_inf_im hsum_inf hz_im]
        rintro ⟨k, hk⟩
        exact hnbad (Or.inl (Or.inr ⟨k, hk.symm⟩))
      have hF_ne : F (uhpPolarPt r θ) ≠ 0 := fun h0 ↦ hnbad (Or.inr ⟨hz_im, h0⟩)
      have hFz_eq : F (uhpPolarPt r θ) = f (uhpPolarPt r θ) := by
        dsimp only [F]
        simp only [toMeromorphicNFOn, hf₀, ↓reduceDIte, hUhp_sub hz_im]
        exact congrFun (toMeromorphicNFAt_eq_self.2 han_f.meromorphicNFAt) _
      have hG_eq := hGhol_eq_g_of (uhpPolarPt r θ) hz_im han_f (hFz_eq ▸ hF_ne) hB₀_ne hBi_ne
      have hBi_log_le : Real.log ‖B_inf (uhpPolarPt r θ)‖ ≤ 0 :=
        Real.log_nonpos (norm_nonneg _) (norm_uhpBlaschkeProd_le_one hp_inf_im hsum_inf hz_im)
      have h_eq : h_ext (uhpPolarPt r θ) =
          Real.log ‖F (uhpPolarPt r θ)‖ + (-Real.log ‖B₀ (uhpPolarPt r θ)‖) +
            Real.log ‖B_inf (uhpPolarPt r θ)‖ -
              ∫ t : ℝ, poissonKernelUHP (uhpPolarPt r θ) t * u t := by
        simp only [h_ext, show 0 < (uhpPolarPt r θ).im from hz_im, ↓reduceIte, hG_eq, g,
          norm_div, norm_mul]
        rw [Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hF_ne) (norm_ne_zero_iff.mpr hBi_ne))
            (mul_ne_zero (norm_ne_zero_iff.mpr hB₀_ne)
              (norm_ne_zero_iff.mpr (hOf_prop _ hz_im).1)),
          Real.log_mul (norm_ne_zero_iff.mpr hF_ne) (norm_ne_zero_iff.mpr hBi_ne),
          Real.log_mul (norm_ne_zero_iff.mpr hB₀_ne)
            (norm_ne_zero_iff.mpr (hOf_prop _ hz_im).1),
          (hOf_prop _ hz_im).2]
        ring
      have hle_pt : max (h_ext (uhpPolarPt r θ)) 0 ≤
          Real.posLog ‖F (uhpPolarPt r θ)‖ + (-Real.log ‖B₀ (uhpPolarPt r θ)‖) +
            |∫ t : ℝ, poissonKernelUHP (uhpPolarPt r θ) t * u t| := by
        have h1 : Real.log ‖F (uhpPolarPt r θ)‖ ≤ Real.posLog ‖F (uhpPolarPt r θ)‖ := by
          rw [Real.posLog_apply]; exact le_max_right _ _
        have h2 : 0 ≤ -Real.log ‖B₀ (uhpPolarPt r θ)‖ :=
          neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
            (norm_uhpBlaschkeProd_le_one hp₀_im hsum_0 hz_im))
        have h3 : -(∫ t : ℝ, poissonKernelUHP (uhpPolarPt r θ) t * u t) ≤
            |∫ t : ℝ, poissonKernelUHP (uhpPolarPt r θ) t * u t| := neg_le_abs _
        exact max_le (by linarith [h_eq, hBi_log_le, h1, h3])
          (add_nonneg (add_nonneg Real.posLog_nonneg h2) (abs_nonneg _))
      have hsin_nn := Real.sin_nonneg_of_mem_Icc ⟨hθ_oo.1.le, hθ_oo.2.le⟩
      calc max (h_ext (uhpPolarPt r θ)) 0 * Real.sin θ
          ≤ (Real.posLog ‖F (uhpPolarPt r θ)‖ + (-Real.log ‖B₀ (uhpPolarPt r θ)‖) +
              |∫ t : ℝ, poissonKernelUHP (uhpPolarPt r θ) t * u t|) * Real.sin θ :=
            mul_le_mul_of_nonneg_right hle_pt hsin_nn
        _ = RHS θ := by dsimp only [RHS]; ring
    have hLHS_int : IntervalIntegrable
        (fun θ ↦ max (h_ext (uhpPolarPt r θ)) 0 * Real.sin θ) volume 0 Real.pi := by
      have hc : ContinuousOn (fun θ : ℝ ↦ max (h_ext (uhpPolarPt r θ)) 0 * Real.sin θ)
          (Set.uIcc 0 Real.pi) := by
        rw [Set.uIcc_of_le Real.pi_pos.le]
        have hp_c : Continuous (uhpPolarPt r) := by
          rw [show uhpPolarPt r = fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from
            funext (uhpPolarPt_def r)]
          exact continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp
        have hmaps : MapsTo (uhpPolarPt r) (Set.Icc 0 Real.pi) {z : ℂ | 0 ≤ z.im} :=
          fun θ hθ ↦ uhpPolarPt_im_nonneg hr_pos.le hθ
        exact ((continuous_id.max continuous_const).continuousOn.comp
          (hh_cont.comp hp_c.continuousOn hmaps) fun _ _ ↦ Set.mem_univ _).mul
          Real.continuous_sin.continuousOn
      exact hc.intervalIntegrable
    have h3_int' : IntervalIntegrable
        (fun θ ↦ Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ) volume 0 Real.pi := by
      simpa [uhpPolarPt_def] using h3_int
    have hRHS_int : IntervalIntegrable RHS volume 0 Real.pi :=
      (h3_int'.add h1_le.1).add h2_le.1
    have hint_mono : ∫ θ in (0 : ℝ)..Real.pi, max (h_ext (uhpPolarPt r θ)) 0 * Real.sin θ ≤
        ∫ θ in (0 : ℝ)..Real.pi, RHS θ := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le]
      exact MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hLHS_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hRHS_int) hae_le
    have hRHS_split : (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi, RHS θ =
        uhpProximityArc F r + uhpArcAvg (fun z ↦ -Real.log ‖B₀ z‖) r +
          uhpArcAvg (fun z ↦ |∫ t : ℝ, poissonKernelUHP z t * u t|) r := by
      have hsum_i := intervalIntegral.integral_add (h3_int'.add h1_le.1) h2_le.1
      have hsum_i2 := intervalIntegral.integral_add h3_int' h1_le.1
      change (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi,
        ((Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ +
          (-Real.log ‖B₀ (uhpPolarPt r θ)‖) * Real.sin θ) +
          |∫ t : ℝ, poissonKernelUHP (uhpPolarPt r θ) t * u t| * Real.sin θ) = _
      rw [hsum_i, hsum_i2, uhpProximityArc_def, uhpArcAvg_def, uhpArcAvg_def]
      have hcon1 : ∫ θ in (0 : ℝ)..Real.pi, Real.posLog ‖F (uhpPolarPt r θ)‖ * Real.sin θ =
          ∫ θ in (0 : ℝ)..Real.pi,
            Real.posLog ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ * Real.sin θ :=
        intervalIntegral.integral_congr fun θ _ ↦ by simp [uhpPolarPt_def]
      have hcon2 : ∫ θ in (0 : ℝ)..Real.pi, (-Real.log ‖B₀ (uhpPolarPt r θ)‖) * Real.sin θ =
          ∫ θ in (0 : ℝ)..Real.pi,
            (-Real.log ‖B₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) * Real.sin θ :=
        intervalIntegral.integral_congr fun θ _ ↦ by simp [uhpPolarPt_def]
      have hcon3 : ∫ θ in (0 : ℝ)..Real.pi,
            |∫ t : ℝ, poissonKernelUHP (uhpPolarPt r θ) t * u t| * Real.sin θ =
          ∫ θ in (0 : ℝ)..Real.pi,
            |∫ t : ℝ, poissonKernelUHP ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) t * u t| *
              Real.sin θ :=
        intervalIntegral.integral_congr fun θ _ ↦ by simp [uhpPolarPt_def]
      rw [hcon1, hcon2, hcon3]; ring
    have hF_arc_le : uhpProximityArc F r ≤ C := by
      rw [uhpProximityArc_toMeromorphicNFOn hG₀_open hG₀ hf₀ hr_pos.le]
      have hS := hC r hr
      rw [← uhpCharacteristic_connectedComponentIn_I hG hf r, uhpCharacteristic_def] at hS
      have hA_nn : 0 ≤ uhpProximityReal f r := by
        rw [uhpProximityReal_def]
        refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr fun t ht ↦ ?_)
        have hker : 0 ≤ 1 / t ^ 2 - 1 / r ^ 2 := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le (sq_pos_of_pos (zero_lt_one.trans_le ht.1))
            (pow_le_pow_left₀ (zero_le_one.trans ht.1) ht.2 2)
        exact mul_nonneg hker (add_nonneg Real.posLog_nonneg Real.posLog_nonneg)
      have hC_nn := uhpCounting_nonneg f G₀ hr
      linarith
    rw [uhpArcAvg_def]
    have hcon_lhs : ∫ θ in (0 : ℝ)..Real.pi,
          max (h_ext ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) 0 * Real.sin θ =
        ∫ θ in (0 : ℝ)..Real.pi, max (h_ext (uhpPolarPt r θ)) 0 * Real.sin θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by simp [uhpPolarPt_def]
    rw [hcon_lhs]
    calc (2 / (Real.pi * r)) *
          ∫ θ in (0 : ℝ)..Real.pi, max (h_ext (uhpPolarPt r θ)) 0 * Real.sin θ
        ≤ (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi, RHS θ :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = uhpProximityArc F r + uhpArcAvg (fun z ↦ -Real.log ‖B₀ z‖) r +
            uhpArcAvg (fun z ↦ |∫ t : ℝ, poissonKernelUHP z t * u t|) r := hRHS_split
      _ ≤ max 0 C + 4 * ∑' k : ι₀, (p₀ k).im / (1 + ‖p₀ k‖ ^ 2) +
            (10 / Real.pi) * ∫ t : ℝ, |u t| / (1 + t ^ 2) := by
          linarith [hF_arc_le, le_max_right (0 : ℝ) C, h1_le.2, h2_le.2]
  obtain ⟨c, hc_eq⟩ := harmonic_eq_linear_im_of_eq_zero_ofReal_of_arcAvg_isBigO hh_harm hh_cont
    hh_real hh_arc_bdd
  let a : ℝ := -c
  let Q : ℂ → ℂ := fun z ↦ G_hol z / Complex.exp (Complex.I * (a : ℂ) * z)
  have hQ_diff : DifferentiableOn ℂ Q UpperHalfPlane.upperHalfPlaneSet :=
    hGhol_an.differentiableOn.div
      ((differentiable_const _ |>.mul differentiable_id).cexp.differentiableOn)
      fun _ _ ↦ Complex.exp_ne_zero _
  have hQ_norm : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖Q z‖ = 1 := fun z hz ↦ by
    have hz_pos : 0 < z.im := hz
    have hnorm_G : ‖G_hol z‖ = Real.exp (c * z.im) := by
      have heq := hc_eq z hz_pos.le
      simp only [h_ext, hz_pos, ↓reduceIte] at heq
      rw [← Real.exp_log (norm_pos_iff.mpr (hGhol_ne0 z hz)), heq]
    have hnorm_E : ‖Complex.exp (Complex.I * (a : ℂ) * z)‖ = Real.exp (c * z.im) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      dsimp only [a]
      ring
    rw [show Q z = G_hol z / Complex.exp (Complex.I * (a : ℂ) * z) from rfl, norm_div,
      hnorm_G, hnorm_E, div_self (Real.exp_pos _).ne']
  have hUhp_conn : IsPreconnected UpperHalfPlane.upperHalfPlaneSet := by
    have hconv : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := fun x hx y hy u v hu hv _ ↦ by
      change 0 < (u • x + v • y).im
      have him : (u • x + v • y).im = u * x.im + v * y.im := by simp [Complex.real_smul]
      rw [him]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        subst hv1; simpa using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hx)
          (mul_nonneg hv (show 0 < y.im from hy).le)
    exact hconv.isPreconnected
  have hQ_max : IsMaxOn (norm ∘ Q) UpperHalfPlane.upperHalfPlaneSet Complex.I := fun z hz ↦ by
    change ‖Q z‖ ≤ ‖Q Complex.I‖
    rw [hQ_norm z hz, hQ_norm Complex.I (by simp)]
  have hQ_const : Set.EqOn Q (Function.const ℂ (Q Complex.I)) UpperHalfPlane.upperHalfPlaneSet :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUhp_conn UpperHalfPlane.isOpen_upperHalfPlaneSet
      hQ_diff (by simp) hQ_max
  let θ : ℂ := Q Complex.I
  have hθ_norm : ‖θ‖ = 1 := hQ_norm Complex.I (by simp)
  have hpt_an : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, AnalyticAt ℂ f z →
      f z = θ * (B₀ z / B_inf z) * O_f z * Complex.exp (Complex.I * (a : ℂ) * z) :=
    fun z hz hfz ↦ by
      have hBi_ne : B_inf z ≠ 0 := by
        rw [ne_eq, uhpBlaschkeProd_eq_zero_iff hp_inf_im hsum_inf hz]
        rintro ⟨k, hk⟩
        exact hp_inf_sing k (hk ▸ hfz)
      by_cases hfz0 : f z = 0
      · have hm0 : 0 < uhpPoleMult f⁻¹ G z := by
          have hz_G₀ : z ∈ G₀ := hUhp_sub hz
          have hz_G : z ∈ G := connectedComponentIn_subset G Complex.I hz_G₀
          have hnt_z := hntop z hz_G₀
          have hord_pos : 0 < meromorphicOrderAt f z := by
            have := hfz.meromorphicOrderAt_nonneg
            rcases eq_or_lt_of_le this with h0 | hpos
            · exfalso
              rw [hfz.meromorphicOrderAt_eq] at h0
              have h0' : analyticOrderAt f z = 0 := by
                rcases eq_or_ne (analyticOrderAt f z) ⊤ with htop | hnt
                · rw [htop] at h0; simp at h0
                · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
                  rw [← hn] at h0
                  have hn0 : n = 0 := by
                    have : (n : ℤ) = 0 := WithTop.coe_inj.mp (by simpa using h0.symm)
                    exact_mod_cast this
                  simp [← hn, hn0]
              exact absurd (hfz.analyticOrderAt_eq_zero.mp h0') (not_not.mpr hfz0)
            · exact hpos
          have hdiv_pos : 0 < divisor f G z := by
            rw [divisor_apply hf hz_G]
            lift meromorphicOrderAt f z to ℤ using hnt_z with d hd
            exact WithTop.coe_lt_coe.mp hord_pos
          have hdiv_inv : divisor f⁻¹ G z = -divisor f G z := by
            rw [divisor_apply hf.inv hz_G, divisor_apply hf hz_G, meromorphicOrderAt_inv]
            lift meromorphicOrderAt f z to ℤ using hnt_z with d hd
            simp
          rw [uhpPoleMult_def, hdiv_inv, neg_neg]
          omega
        have hB₀_zero : B₀ z = 0 := by
          rw [uhpBlaschkeProd_eq_zero_iff hp₀_im hsum_0 hz]
          exact ⟨⟨⟨z, hz⟩, ⟨0, hm0⟩⟩, rfl⟩
        rw [hfz0, hB₀_zero, zero_div, mul_zero, zero_mul, zero_mul]
      · have hB₀_ne : B₀ z ≠ 0 := by
          rw [ne_eq, uhpBlaschkeProd_eq_zero_iff hp₀_im hsum_0 hz]
          rintro ⟨⟨w, m⟩, hw⟩
          have hweq : w.1 = z := hw.symm
          have hm0 := uhpPoleMult_eq_zero_of_analyticAt (G := G) (hfz.inv hfz0)
          rw [← hweq] at hm0
          rw [hm0] at m
          exact Fin.elim0 m
        have hFz_eq : F z = f z := by
          dsimp only [F]
          simp only [toMeromorphicNFOn, hf₀, ↓reduceDIte, hUhp_sub hz]
          exact congrFun (toMeromorphicNFAt_eq_self.2 hfz.meromorphicNFAt) z
        have hG_eq := hGhol_eq_g_of z hz hfz hfz0 hB₀_ne hBi_ne
        have hQ_eq : Q z = θ := hQ_const hz
        have hG_sol : G_hol z = θ * Complex.exp (Complex.I * (a : ℂ) * z) := by
          dsimp only [Q] at hQ_eq
          exact (div_eq_iff (Complex.exp_ne_zero _)).mp hQ_eq
        rw [hG_eq] at hG_sol
        dsimp only [g] at hG_sol
        rw [hFz_eq] at hG_sol
        have hden : B₀ z * O_f z ≠ 0 := mul_ne_zero hB₀_ne (hOf_prop z hz).1
        have hmul := (div_eq_iff hden).mp hG_sol
        have hid : f z = (f z * B_inf z) / B_inf z := by field_simp [hBi_ne]
        rw [hid, hmul]
        field_simp [hBi_ne]
  refine ⟨ι₀, ι_inf, p₀, p_inf, O_f, θ, a, hp₀_im, hsum_0, hp_inf_im, hsum_inf, hp_inf_sing,
    hOf_an, hOf_prop, hθ_norm, hpt_an, ?_⟩
  have hcod_an : {z : ℂ | AnalyticAt ℂ f z} ∈
      codiscreteWithin UpperHalfPlane.upperHalfPlaneSet :=
    Filter.codiscreteWithin_mono hUhp_sub hf₀.analyticAt_mem_codiscreteWithin
  filter_upwards [Filter.self_mem_codiscreteWithin UpperHalfPlane.upperHalfPlaneSet,
    hcod_an] with z hz hfz
  exact hpt_an z hz hfz

end ValueDistribution
