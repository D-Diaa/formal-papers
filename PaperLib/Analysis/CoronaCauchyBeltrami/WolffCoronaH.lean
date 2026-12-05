module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra

import PaperLib.Analysis.CoronaCauchyBeltrami.PolarGreen
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffEstimate
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Wirtinger.DolbeaultLemma
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Fourier.Hardy.Basic
import TauCeti.Analysis.Fourier.Hardy.DiskFunction
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-! # Wolff's $\bar{\partial}$ Proof of Carleson's Corona Theorem
Pure-proof under standard Lean axioms of Carleson's corona theorem on the open unit disc $B(0, 1)$
and the weak-$*$
density of point-evaluation characters in $\mathfrak{M}(H^\infty_b(B(0, 1)))$, following
Tom Wolff's 1979 $\bar{\partial}$ proof (Garnett, *Bounded Analytic Functions*, Ch. VIII §2).
## Main declarations
- `Complex.carleson_corona_ball_pure`: proved under standard Lean axioms, Carleson corona theorem
  on $B(0, 1)$.
- `Complex.denseRange_evalCharacter_ball_pure`: proved under standard Lean axioms, weak-$*$
  density of `evalCharacter` in `characterSpace ℂ (HInftyBanachAlg (Metric.ball (0 : ℂ) 1))`. -/

@[expose] public section

open Set Metric Filter MeasureTheory Topology BoundedContinuousFunction
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Polynomial factorization and Wolff's $L^1$ duality estimate -/

section PolynomialFactorizationAndDuality

private lemma norm_blaschke_factor_on_circle {α z : ℂ} (hz : ‖z‖ = 1) (hα : ‖α‖ < 1) :
    ‖(z - α) / (1 - conj α * z)‖ = 1 := by
  have hden : 1 - conj α * z ≠ 0 := by
    intro h0
    have h1 : conj α * z = 1 := (sub_eq_zero.mp h0).symm
    have h2 : ‖conj α * z‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, Complex.norm_conj, hz, mul_one] at h2
    linarith
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hz_mul : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have hrel : z - α = z * conj (1 - conj α * z) := by
    simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    linear_combination α * hz_mul
  rw [hrel, norm_mul, hz, one_mul, Complex.norm_conj]

private lemma poly_factor_on_disc {p : Polynomial ℂ} (hp : p ≠ 0)
    (hno_root : ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0) {R : ℝ} (hR : 1 < R) :
    ∃ R' : ℝ, 1 < R' ∧ R' ≤ R ∧
      ∃ H₁ H₂ : ℂ → ℂ,
        DifferentiableOn ℂ H₁ (ball (0 : ℂ) R') ∧
        DifferentiableOn ℂ H₂ (ball (0 : ℂ) R') ∧
        H₁ 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) R', H₁ z * H₂ z = z * p.eval z) ∧
        (∀ t : ℝ, ‖H₁ (circPt t)‖ ^ 2 = ‖circPt t * p.eval (circPt t)‖ ∧
          ‖H₂ (circPt t)‖ ^ 2 = ‖circPt t * p.eval (circPt t)‖) := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hprod : p = Polynomial.C p.leadingCoeff *
      (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    hsplit.eq_prod_roots
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  let inRoots : Multiset ℂ := p.roots.filter fun α ↦ ‖α‖ < 1
  let outRoots : Multiset ℂ := p.roots.filter fun α ↦ 1 < ‖α‖
  have hroots_ne_one : ∀ α ∈ p.roots, ‖α‖ ≠ 1 := fun α hα h1 ↦
    hno_root α h1 ((Polynomial.mem_roots hp).mp hα)
  have hroots_part : p.roots = inRoots + outRoots := by
    ext α
    simp only [inRoots, outRoots, Multiset.count_add, Multiset.count_filter]
    by_cases hα : α ∈ p.roots
    · rcases lt_or_gt_of_ne (hroots_ne_one α hα) with hlt | hgt
      · simp [hlt, hlt.not_gt]
      · simp [hgt, hgt.not_gt]
    · simp [Multiset.count_eq_zero.mpr hα]
  -- Choose `R' ∈ (1, R]` avoiding poles `1 / conj α` (`α ∈ inRoots`) and `outRoots`.
  have hex_R' : ∃ R' : ℝ, 1 < R' ∧ R' ≤ R ∧
      (∀ α ∈ inRoots, ∀ z ∈ ball (0 : ℂ) R', 1 - conj α * z ≠ 0) ∧
      (∀ α ∈ outRoots, ∀ z ∈ ball (0 : ℂ) R', z - α ≠ 0) := by
    let S_bad : Finset ℝ :=
      (inRoots.toFinset.filter (· ≠ 0)).image (fun α : ℂ ↦ ‖α‖⁻¹) ∪
        outRoots.toFinset.image (fun α : ℂ ↦ ‖α‖)
    have hgt1 : ∀ r ∈ S_bad, 1 < r := by
      intro r hr
      rcases Finset.mem_union.mp hr with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨α, hα, rfl⟩
        rcases Finset.mem_filter.mp hα with ⟨hαin, hα0⟩
        have hlt : ‖α‖ < 1 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hαin)).2
        exact one_lt_inv₀ (norm_pos_iff.mpr hα0) |>.mpr hlt
      · rcases Finset.mem_image.mp h2 with ⟨α, hα, rfl⟩
        exact (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hα)).2
    obtain ⟨M, hM1, hMle⟩ : ∃ M : ℝ, 1 < M ∧ M ≤ R ∧ ∀ r ∈ S_bad, M ≤ r := by
      by_cases hne : S_bad.Nonempty
      · refine ⟨min R (S_bad.min' hne), lt_min hR (hgt1 _ (Finset.min'_mem S_bad hne)),
          min_le_left _ _, fun r hr ↦ (min_le_right _ _).trans (Finset.min'_le S_bad r hr)⟩
      · refine ⟨R, hR, le_rfl, fun r hr ↦ (hne ⟨r, hr⟩).elim⟩
    refine ⟨M, hM1, hMle.1, fun α hα z hz h0 ↦ ?_, fun α hα z hz h0 ↦ ?_⟩
    · have hα0 : α ≠ 0 := by
        rintro rfl; simp at h0
      have hmem : ‖α‖⁻¹ ∈ S_bad := Finset.mem_union_left _ <| Finset.mem_image.mpr
        ⟨α, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hα, hα0⟩, rfl⟩
      have hM_le : M ≤ ‖α‖⁻¹ := hMle.2 _ hmem
      have hz_lt : ‖z‖ < ‖α‖⁻¹ := (mem_ball_zero_iff.mp hz).trans_le hM_le
      have hprod_lt : ‖conj α * z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        calc ‖α‖ * ‖z‖ < ‖α‖ * ‖α‖⁻¹ := mul_lt_mul_of_pos_left hz_lt (norm_pos_iff.mpr hα0)
          _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hα0)
      have : conj α * z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hprod_lt
      exact lt_irrefl 1 hprod_lt
    · have hmem : ‖α‖ ∈ S_bad := Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr hα, rfl⟩
      have hz_lt : ‖z‖ < ‖α‖ := (mem_ball_zero_iff.mp hz).trans_le (hMle.2 _ hmem)
      rw [sub_eq_zero.mp h0] at hz_lt
      exact lt_irrefl _ hz_lt
  obtain ⟨R', hR'1, hR'R, hin_ne, hout_ne⟩ := hex_R'
  let B : ℂ → ℂ := fun z ↦ (inRoots.map fun α ↦ (z - α) / (1 - conj α * z)).prod
  let F : ℂ → ℂ := fun z ↦
    p.leadingCoeff * (inRoots.map fun α ↦ 1 - conj α * z).prod *
      (outRoots.map fun α ↦ z - α).prod
  have hB_hol : DifferentiableOn ℂ B (ball (0 : ℂ) R') := by
    suffices ∀ m : Multiset ℂ, (∀ α ∈ m, ∀ z ∈ ball (0 : ℂ) R', 1 - conj α * z ≠ 0) →
        DifferentiableOn ℂ (fun z ↦ (m.map fun α ↦ (z - α) / (1 - conj α * z)).prod)
          (ball (0 : ℂ) R') from this inRoots hin_ne
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons α s ih =>
      intro hm
      have hα : DifferentiableOn ℂ (fun z ↦ (z - α) / (1 - conj α * z)) (ball (0 : ℂ) R') :=
        (differentiableOn_id.sub (differentiableOn_const α)).div
          ((differentiableOn_const 1).sub ((differentiableOn_const (conj α)).mul
            differentiableOn_id))
          (fun z hz ↦ hm α (Multiset.mem_cons_self α s) z hz)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact hα.mul (ih fun β hβ ↦ hm β (Multiset.mem_cons_of_mem hβ))
  have hF_hol : DifferentiableOn ℂ F (ball (0 : ℂ) R') := by
    have h1 : ∀ m : Multiset ℂ,
        DifferentiableOn ℂ (fun z ↦ (m.map fun α ↦ 1 - conj α * z).prod) (ball (0 : ℂ) R') := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons α s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact ((differentiableOn_const 1).sub
          ((differentiableOn_const (conj α)).mul differentiableOn_id)).mul ih
    have h2 : ∀ m : Multiset ℂ,
        DifferentiableOn ℂ (fun z ↦ (m.map fun α ↦ z - α).prod) (ball (0 : ℂ) R') := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons α s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact (differentiableOn_id.sub (differentiableOn_const α)).mul ih
    exact ((differentiableOn_const p.leadingCoeff).mul (h1 inRoots)).mul (h2 outRoots)
  have hF_ne : (0 : ℂ) ∉ F '' ball (0 : ℂ) R' := by
    rintro ⟨z, hz, hFz⟩
    have h1 : (inRoots.map fun α ↦ 1 - conj α * z).prod ≠ 0 :=
      Multiset.prod_ne_zero fun hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨α, hα, h0⟩
        exact hin_ne α hα z hz h0
    have h2 : (outRoots.map fun α ↦ z - α).prod ≠ 0 :=
      Multiset.prod_ne_zero fun hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨α, hα, h0⟩
        exact hout_ne α hα z hz h0
    exact mul_ne_zero (mul_ne_zero hlc h1) h2 hFz
  have hsc : IsSimplyConnected (ball (0 : ℂ) R') := by
    have : ContractibleSpace (ball (0 : ℂ) R') :=
      (convex_ball (0 : ℂ) R').contractibleSpace ⟨0, mem_ball_self (zero_lt_one.trans hR'1)⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨g, hg_hol, hg_sq⟩ :=
    TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball hF_hol hF_ne two_ne_zero
  have hBF : ∀ z ∈ ball (0 : ℂ) R', B z * F z = p.eval z := by
    intro z hz
    have hcancel : ∀ m : Multiset ℂ, (∀ α ∈ m, 1 - conj α * z ≠ 0) →
        (m.map fun α ↦ (z - α) / (1 - conj α * z)).prod *
          (m.map fun α ↦ 1 - conj α * z).prod = (m.map fun α ↦ z - α).prod := by
      intro m
      induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons α s ih =>
        intro hm
        have hα := hm α (Multiset.mem_cons_self α s)
        simp only [Multiset.map_cons, Multiset.prod_cons]
        calc ((z - α) / (1 - conj α * z) * (s.map fun β ↦ (z - β) / (1 - conj β * z)).prod) *
              ((1 - conj α * z) * (s.map fun β ↦ 1 - conj β * z).prod)
            = ((z - α) / (1 - conj α * z) * (1 - conj α * z)) *
                ((s.map fun β ↦ (z - β) / (1 - conj β * z)).prod *
                  (s.map fun β ↦ 1 - conj β * z).prod) := by ring
          _ = (z - α) * (s.map fun β ↦ z - β).prod := by
              rw [div_mul_cancel₀ _ hα, ih fun β hβ ↦ hm β (Multiset.mem_cons_of_mem hβ)]
    have heval : p.eval z = p.leadingCoeff *
        ((inRoots.map fun α ↦ z - α).prod * (outRoots.map fun α ↦ z - α).prod) := by
      conv_lhs => rw [hprod]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, hroots_part,
        Multiset.map_add, Multiset.map_add, Multiset.prod_add]
      congr 1; simp [Multiset.map_map]
    calc B z * F z
        = p.leadingCoeff *
            ((B z * (inRoots.map fun α ↦ 1 - conj α * z).prod) *
              (outRoots.map fun α ↦ z - α).prod) := by dsimp only [B, F]; ring
      _ = p.leadingCoeff *
            ((inRoots.map fun α ↦ z - α).prod * (outRoots.map fun α ↦ z - α).prod) := by
          rw [hcancel inRoots fun α hα ↦ hin_ne α hα z hz]
      _ = p.eval z := heval.symm
  have hB_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖B z‖ = 1 := by
    intro z hz
    suffices ∀ m : Multiset ℂ, (∀ α ∈ m, ‖α‖ < 1) →
        ‖(m.map fun α ↦ (z - α) / (1 - conj α * z)).prod‖ = 1 from
      this inRoots fun α hα ↦ (Multiset.mem_filter.mp hα).2
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons α s ih =>
      intro hm
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      rw [norm_blaschke_factor_on_circle hz (hm α (Multiset.mem_cons_self α s)),
        ih fun β hβ ↦ hm β (Multiset.mem_cons_of_mem hβ), mul_one]
  refine ⟨R', hR'1, hR'R, fun z ↦ z * B z * g z, g,
    (differentiableOn_id.mul hB_hol).mul hg_hol, hg_hol, by simp, fun z hz ↦ ?_, fun t ↦ ?_⟩
  · have hsq : g z ^ 2 = F z := hg_sq hz
    calc z * B z * g z * g z = z * (B z * (g z ^ 2)) := by ring
      _ = z * (B z * F z) := by rw [hsq]
      _ = z * p.eval z := by rw [hBF z hz]
  · have hmem : circPt t ∈ ball (0 : ℂ) R' := by
      rw [mem_ball_zero_iff, norm_circPt]; exact hR'1
    have hFnorm : ‖F (circPt t)‖ = ‖circPt t * p.eval (circPt t)‖ := by
      have h1 := congr_arg norm (hBF (circPt t) hmem)
      rw [norm_mul, hB_norm (circPt t) (norm_circPt t), one_mul] at h1
      calc ‖F (circPt t)‖ = ‖p.eval (circPt t)‖ := h1
        _ = 1 * ‖p.eval (circPt t)‖ := (one_mul _).symm
        _ = ‖circPt t * p.eval (circPt t)‖ := by rw [norm_mul, norm_circPt]
    have hgnorm : ‖g (circPt t)‖ ^ 2 = ‖circPt t * p.eval (circPt t)‖ := by
      have hsq : g (circPt t) ^ 2 = F (circPt t) := hg_sq hmem
      rw [← norm_pow, hsq, hFnorm]
    refine ⟨?_, hgnorm⟩
    rw [norm_mul, norm_mul, norm_circPt, hB_norm (circPt t) (norm_circPt t), one_mul, one_mul,
      hgnorm]

private lemma wolff_poly_l1_bound {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 1 < R)
    {f : Fin n → ℂ → ℂ} (hf_hol : ∀ l, DifferentiableOn ℂ (f l) (ball (0 : ℂ) R))
    (hf_le : ∀ l, ∀ z ∈ ball (0 : ℂ) R, ‖f l z‖ ≤ 1)
    {u0 G : ℂ → ℂ} (hu0 : ContDiffOn ℝ 2 u0 (ball (0 : ℂ) R))
    (hG_cd : ContDiffOn ℝ 2 G (ball (0 : ℂ) R))
    (hsol : ∀ z ∈ ball (0 : ℂ) R, wDBar u0 z = G z)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hG_le : ∀ z ∈ ball (0 : ℂ) R, ‖G z‖ ≤ A * Real.sqrt (gradSqSum f z))
    (hwDG_le : ∀ z ∈ ball (0 : ℂ) R, ‖wD G z‖ ≤ B * gradSqSum f z)
    (p : Polynomial ℂ) :
    ‖∫ t in (0 : ℝ)..1, u0 (circPt t) * (circPt t * p.eval (circPt t))‖ ≤
      (4 * (n : ℝ) * B + 4 * Real.sqrt n * A) *
        ∫ t in (0 : ℝ)..1, ‖circPt t * p.eval (circPt t)‖ := by
  by_cases hp : p = 0
  · subst hp; simp
  have hbound_no_root : ∀ q : Polynomial ℂ, q ≠ 0 →
      (∀ z : ℂ, ‖z‖ = 1 → q.eval z ≠ 0) →
      ‖∫ t in (0 : ℝ)..1, u0 (circPt t) * (circPt t * q.eval (circPt t))‖ ≤
        (4 * (n : ℝ) * B + 4 * Real.sqrt n * A) *
          ∫ t in (0 : ℝ)..1, ‖circPt t * q.eval (circPt t)‖ := by
    intro q hq hq_circ
    obtain ⟨R', hR'1, hR'R, H₁, H₂, hH₁, hH₂, hH₁0, hHprod, hHbdry⟩ :=
      poly_factor_on_disc hq hq_circ hR
    have hsub : ball (0 : ℂ) R' ⊆ ball (0 : ℂ) R := ball_subset_ball hR'R
    let u : ℂ → ℂ := fun z ↦ u0 z * (H₁ z * H₂ z)
    have hu_cd : ContDiffOn ℝ 2 u (ball (0 : ℂ) R') :=
      (hu0.mono hsub).mul ((contDiffOn_real_of_hol hH₁).mul (contDiffOn_real_of_hol hH₂))
    have hpg := polar_green_identity hR'1 hu_cd
    have hu0_val : u 0 = 0 := by simp [u, hH₁0]
    rw [hu0_val, sub_zero] at hpg
    have hlhs : (∫ t in (0 : ℝ)..1, u (circPt t)) =
        ∫ t in (0 : ℝ)..1, u0 (circPt t) * (circPt t * q.eval (circPt t)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hmem : circPt t ∈ ball (0 : ℂ) R' := by
        rw [mem_ball_zero_iff, norm_circPt]; exact hR'1
      simp only [u, hHprod (circPt t) hmem]
    rw [hlhs] at hpg
    -- Compute `wD (wDBar u)` on `ball 0 R'`.
    have hwD_wDBar_u : ∀ z ∈ ball (0 : ℂ) R',
        wD (wDBar u) z =
          wD G z * (H₁ z * H₂ z) + G z * (deriv H₁ z * H₂ z + H₁ z * deriv H₂ z) := by
      intro z hz
      have hbar_ev : wDBar u =ᶠ[𝓝 z] fun w ↦ G w * (H₁ w * H₂ w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        have hu0w : DifferentiableAt ℝ u0 w :=
          (hu0.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (hsub hw))
        have hprodC : DifferentiableAt ℂ (fun ζ ↦ H₁ ζ * H₂ ζ) w :=
          (hH₁.mul hH₂).differentiableAt (isOpen_ball.mem_nhds hw)
        rw [wDBar_mul hu0w (hprodC.restrictScalars ℝ), wDBar_of_differentiableAt hprodC,
          mul_zero, zero_add, hsol w (hsub hw)]
      rw [wD_congr_of_eventuallyEq hbar_ev]
      have hGz : DifferentiableAt ℝ G z :=
        (hG_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (hsub hz))
      have hH₁z : DifferentiableAt ℂ H₁ z := hH₁.differentiableAt (isOpen_ball.mem_nhds hz)
      have hH₂z : DifferentiableAt ℂ H₂ z := hH₂.differentiableAt (isOpen_ball.mem_nhds hz)
      have hprodC : DifferentiableAt ℂ (fun ζ ↦ H₁ ζ * H₂ ζ) z := hH₁z.mul hH₂z
      have hd : deriv (fun ζ ↦ H₁ ζ * H₂ ζ) z = deriv H₁ z * H₂ z + H₁ z * deriv H₂ z :=
        (hH₁z.hasDerivAt.mul hH₂z.hasDerivAt).deriv
      rw [wD_mul hGz (hprodC.restrictScalars ℝ), wD_of_differentiableAt hprodC, hd]
      ring
    -- Pointwise AM-GM majorant of `‖wD (wDBar u) z‖`.
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    let cD : ℝ := B / 2 + A / (4 * Real.sqrt n)
    let cH : ℝ := A * Real.sqrt n
    let maj : ℂ → ℝ := fun z ↦
      cD * (gradSqSum f z * ‖H₁ z‖ ^ 2 + gradSqSum f z * ‖H₂ z‖ ^ 2) +
        cH * (‖deriv H₁ z‖ ^ 2 + ‖deriv H₂ z‖ ^ 2)
    have hpt_maj : ∀ z ∈ ball (0 : ℂ) R', ‖wD (wDBar u) z‖ ≤ maj z := by
      intro z hz
      rw [hwD_wDBar_u z hz]
      have hDnn : 0 ≤ gradSqSum f z := gradSqSum_nonneg f z
      have htri : ‖wD G z * (H₁ z * H₂ z) + G z * (deriv H₁ z * H₂ z + H₁ z * deriv H₂ z)‖ ≤
          B * gradSqSum f z * ‖H₁ z‖ * ‖H₂ z‖ +
            A * Real.sqrt (gradSqSum f z) * ‖deriv H₁ z‖ * ‖H₂ z‖ +
            A * Real.sqrt (gradSqSum f z) * ‖H₁ z‖ * ‖deriv H₂ z‖ := by
        have h1 := norm_add_le (wD G z * (H₁ z * H₂ z))
          (G z * (deriv H₁ z * H₂ z + H₁ z * deriv H₂ z))
        have h2 : ‖wD G z * (H₁ z * H₂ z)‖ ≤ B * gradSqSum f z * ‖H₁ z‖ * ‖H₂ z‖ := by
          rw [norm_mul, norm_mul]
          have := mul_le_mul_of_nonneg_right (hwDG_le z (hsub hz))
            (mul_nonneg (norm_nonneg (H₁ z)) (norm_nonneg (H₂ z)))
          linarith
        have h3 : ‖G z * (deriv H₁ z * H₂ z + H₁ z * deriv H₂ z)‖ ≤
            A * Real.sqrt (gradSqSum f z) * ‖deriv H₁ z‖ * ‖H₂ z‖ +
              A * Real.sqrt (gradSqSum f z) * ‖H₁ z‖ * ‖deriv H₂ z‖ := by
          rw [norm_mul]
          have hadd := (norm_add_le (deriv H₁ z * H₂ z) (H₁ z * deriv H₂ z)).trans_eq
            (by rw [norm_mul, norm_mul])
          have := mul_le_mul (hG_le z (hsub hz)) hadd (norm_nonneg _)
            (mul_nonneg hA (Real.sqrt_nonneg _))
          linarith
        linarith
      -- AM-GM bounds for the three cross terms.
      have ham1 : gradSqSum f z * ‖H₁ z‖ * ‖H₂ z‖ ≤
          (1 / 2) * (gradSqSum f z * ‖H₁ z‖ ^ 2 + gradSqSum f z * ‖H₂ z‖ ^ 2) := by
        nlinarith [sq_nonneg (‖H₁ z‖ - ‖H₂ z‖)]
      have ham2 : Real.sqrt (gradSqSum f z) * ‖deriv H₁ z‖ * ‖H₂ z‖ ≤
          Real.sqrt n * ‖deriv H₁ z‖ ^ 2 +
            (1 / (4 * Real.sqrt n)) * (gradSqSum f z * ‖H₂ z‖ ^ 2) := by
        have hsq : Real.sqrt (gradSqSum f z) ^ 2 = gradSqSum f z := Real.sq_sqrt hDnn
        have h0 := sq_nonneg (2 * Real.sqrt n * ‖deriv H₁ z‖ -
          Real.sqrt (gradSqSum f z) * ‖H₂ z‖)
        have hmul : 4 * Real.sqrt n * (Real.sqrt (gradSqSum f z) * ‖deriv H₁ z‖ * ‖H₂ z‖) ≤
            4 * Real.sqrt n * (Real.sqrt n * ‖deriv H₁ z‖ ^ 2) +
              gradSqSum f z * ‖H₂ z‖ ^ 2 := by
          nlinarith [hsq]
        have hpos : 0 < 4 * Real.sqrt n := by positivity
        calc Real.sqrt (gradSqSum f z) * ‖deriv H₁ z‖ * ‖H₂ z‖
            = (4 * Real.sqrt n)⁻¹ *
                (4 * Real.sqrt n * (Real.sqrt (gradSqSum f z) * ‖deriv H₁ z‖ * ‖H₂ z‖)) := by
              field_simp [hpos.ne']
          _ ≤ (4 * Real.sqrt n)⁻¹ * (4 * Real.sqrt n * (Real.sqrt n * ‖deriv H₁ z‖ ^ 2) +
                gradSqSum f z * ‖H₂ z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
          _ = Real.sqrt n * ‖deriv H₁ z‖ ^ 2 +
                (1 / (4 * Real.sqrt n)) * (gradSqSum f z * ‖H₂ z‖ ^ 2) := by
              field_simp [hpos.ne']
      have ham3 : Real.sqrt (gradSqSum f z) * ‖H₁ z‖ * ‖deriv H₂ z‖ ≤
          Real.sqrt n * ‖deriv H₂ z‖ ^ 2 +
            (1 / (4 * Real.sqrt n)) * (gradSqSum f z * ‖H₁ z‖ ^ 2) := by
        have hsq : Real.sqrt (gradSqSum f z) ^ 2 = gradSqSum f z := Real.sq_sqrt hDnn
        have h0 := sq_nonneg (2 * Real.sqrt n * ‖deriv H₂ z‖ -
          Real.sqrt (gradSqSum f z) * ‖H₁ z‖)
        have hmul : 4 * Real.sqrt n * (Real.sqrt (gradSqSum f z) * ‖H₁ z‖ * ‖deriv H₂ z‖) ≤
            4 * Real.sqrt n * (Real.sqrt n * ‖deriv H₂ z‖ ^ 2) +
              gradSqSum f z * ‖H₁ z‖ ^ 2 := by
          nlinarith [hsq]
        have hpos : 0 < 4 * Real.sqrt n := by positivity
        calc Real.sqrt (gradSqSum f z) * ‖H₁ z‖ * ‖deriv H₂ z‖
            = (4 * Real.sqrt n)⁻¹ *
                (4 * Real.sqrt n * (Real.sqrt (gradSqSum f z) * ‖H₁ z‖ * ‖deriv H₂ z‖)) := by
              field_simp [hpos.ne']
          _ ≤ (4 * Real.sqrt n)⁻¹ * (4 * Real.sqrt n * (Real.sqrt n * ‖deriv H₂ z‖ ^ 2) +
                gradSqSum f z * ‖H₁ z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
          _ = Real.sqrt n * ‖deriv H₂ z‖ ^ 2 +
                (1 / (4 * Real.sqrt n)) * (gradSqSum f z * ‖H₁ z‖ ^ 2) := by
              field_simp [hpos.ne']
      dsimp only [maj, cD, cH]
      have hB1 := mul_le_mul_of_nonneg_left ham1 hB
      have hA2 := mul_le_mul_of_nonneg_left ham2 hA
      have hA3 := mul_le_mul_of_nonneg_left ham3 hA
      have hcomb : B * ((1 / 2) * (gradSqSum f z * ‖H₁ z‖ ^ 2 + gradSqSum f z * ‖H₂ z‖ ^ 2)) +
          A * (Real.sqrt n * ‖deriv H₁ z‖ ^ 2 +
            (1 / (4 * Real.sqrt n)) * (gradSqSum f z * ‖H₂ z‖ ^ 2)) +
          A * (Real.sqrt n * ‖deriv H₂ z‖ ^ 2 +
            (1 / (4 * Real.sqrt n)) * (gradSqSum f z * ‖H₁ z‖ ^ 2)) =
          (B / 2 + A / (4 * Real.sqrt n)) *
            (gradSqSum f z * ‖H₁ z‖ ^ 2 + gradSqSum f z * ‖H₂ z‖ ^ 2) +
          A * Real.sqrt n * (‖deriv H₁ z‖ ^ 2 + ‖deriv H₂ z‖ ^ 2) := by ring
      linarith
    -- Integrate the majorant over `[0, 1] × [0, 1]`.
    have hD_cont : ContinuousOn (gradSqSum f) (ball (0 : ℂ) R') :=
      continuousOn_finsetSum _ fun l _ ↦
        ((((hf_hol l).mono hsub).deriv isOpen_ball).continuousOn.norm).pow 2
    have hF1_c : ContinuousOn (fun z ↦ gradSqSum f z * ‖H₁ z‖ ^ 2) (ball (0 : ℂ) R') :=
      hD_cont.mul (hH₁.continuousOn.norm.pow 2)
    have hF2_c : ContinuousOn (fun z ↦ gradSqSum f z * ‖H₂ z‖ ^ 2) (ball (0 : ℂ) R') :=
      hD_cont.mul (hH₂.continuousOn.norm.pow 2)
    have hF3_c : ContinuousOn (fun z ↦ ‖deriv H₁ z‖ ^ 2) (ball (0 : ℂ) R') :=
      ((hH₁.deriv isOpen_ball).continuousOn.norm).pow 2
    have hF4_c : ContinuousOn (fun z ↦ ‖deriv H₂ z‖ ^ 2) (ball (0 : ℂ) R') :=
      ((hH₂.deriv isOpen_ball).continuousOn.norm).pow 2
    have hmaj_c : ContinuousOn maj (ball (0 : ℂ) R') :=
      (continuousOn_const.mul (hF1_c.add hF2_c)).add (continuousOn_const.mul (hF3_c.add hF4_c))
    have hnorm_pg :
        ‖∫ t in (0 : ℝ)..1, u0 (circPt t) * (circPt t * q.eval (circPt t))‖ ≤
          4 * ∫ r in (0 : ℝ)..1,
            r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1, maj ((r : ℂ) * circPt t) := by
      rw [hpg, norm_mul, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun r hr ↦ ?_) (intervalIntegrable_polar_weight hR'1 hmaj_c))
      have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (r_mul_log_inv_nonneg hrI)]
      refine mul_le_mul_of_nonneg_left ?_ (r_mul_log_inv_nonneg hrI)
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun t _ ↦ hpt_maj _ (by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circPt,
            mul_one, abs_of_nonneg hrI.1]
          exact hrI.2.trans_lt hR'1))
        ((continuousOn_polar_circle hR'1 hmaj_c hrI).intervalIntegrable 0 1)
    -- Split the majorant integral into the 4 pieces and apply Littlewood-Paley + Wolff.
    have hint1 := intervalIntegrable_polar_weight hR'1 hF1_c
    have hint2 := intervalIntegrable_polar_weight hR'1 hF2_c
    have hint3 := intervalIntegrable_polar_weight hR'1 hF3_c
    have hint4 := intervalIntegrable_polar_weight hR'1 hF4_c
    have hsplit_maj :
        4 * ∫ r in (0 : ℝ)..1,
            r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1, maj ((r : ℂ) * circPt t) =
          cD * (4 * ∫ r in (0 : ℝ)..1,
              r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1,
                gradSqSum f ((r : ℂ) * circPt t) * ‖H₁ ((r : ℂ) * circPt t)‖ ^ 2) +
          cD * (4 * ∫ r in (0 : ℝ)..1,
              r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1,
                gradSqSum f ((r : ℂ) * circPt t) * ‖H₂ ((r : ℂ) * circPt t)‖ ^ 2) +
          cH * (4 * ∫ r in (0 : ℝ)..1,
              r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1, ‖deriv H₁ ((r : ℂ) * circPt t)‖ ^ 2) +
          cH * (4 * ∫ r in (0 : ℝ)..1,
              r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1, ‖deriv H₂ ((r : ℂ) * circPt t)‖ ^ 2) := by
      have hcongr : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
          r * Real.log (1 / r) * (∫ t in (0 : ℝ)..1, maj ((r : ℂ) * circPt t)) =
            cD * (r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1,
                gradSqSum f ((r : ℂ) * circPt t) * ‖H₁ ((r : ℂ) * circPt t)‖ ^ 2) +
            cD * (r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1,
                gradSqSum f ((r : ℂ) * circPt t) * ‖H₂ ((r : ℂ) * circPt t)‖ ^ 2) +
            cH * (r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1,
                ‖deriv H₁ ((r : ℂ) * circPt t)‖ ^ 2) +
            cH * (r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1,
                ‖deriv H₂ ((r : ℂ) * circPt t)‖ ^ 2) := by
        intro r hr
        rw [Set.uIcc_of_le zero_le_one] at hr
        have hi1 := (continuousOn_polar_circle hR'1 hF1_c hr).intervalIntegrable (μ := volume) 0 1
        have hi2 := (continuousOn_polar_circle hR'1 hF2_c hr).intervalIntegrable (μ := volume) 0 1
        have hi3 := (continuousOn_polar_circle hR'1 hF3_c hr).intervalIntegrable (μ := volume) 0 1
        have hi4 := (continuousOn_polar_circle hR'1 hF4_c hr).intervalIntegrable (μ := volume) 0 1
        have hinner : (∫ t in (0 : ℝ)..1, maj ((r : ℂ) * circPt t)) =
            cD * ((∫ t in (0 : ℝ)..1,
                gradSqSum f ((r : ℂ) * circPt t) * ‖H₁ ((r : ℂ) * circPt t)‖ ^ 2) +
              (∫ t in (0 : ℝ)..1,
                gradSqSum f ((r : ℂ) * circPt t) * ‖H₂ ((r : ℂ) * circPt t)‖ ^ 2)) +
            cH * ((∫ t in (0 : ℝ)..1, ‖deriv H₁ ((r : ℂ) * circPt t)‖ ^ 2) +
              (∫ t in (0 : ℝ)..1, ‖deriv H₂ ((r : ℂ) * circPt t)‖ ^ 2)) := by
          dsimp only [maj]
          rw [intervalIntegral.integral_add ((hi1.add hi2).const_mul cD)
              ((hi3.add hi4).const_mul cH),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hi3 hi4]
        rw [hinner]; ring
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (((hint1.const_mul cD).add (hint2.const_mul cD)).add
          (hint3.const_mul cH)) (hint4.const_mul cH),
        intervalIntegral.integral_add ((hint1.const_mul cD).add (hint2.const_mul cD))
          (hint3.const_mul cH),
        intervalIntegral.integral_add (hint1.const_mul cD) (hint2.const_mul cD),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    set L : ℝ := ∫ t in (0 : ℝ)..1, ‖circPt t * q.eval (circPt t)‖
    have hH₁_L : (∫ t in (0 : ℝ)..1, ‖H₁ (circPt t)‖ ^ 2) = L :=
      intervalIntegral.integral_congr fun t _ ↦ (hHbdry t).1
    have hH₂_L : (∫ t in (0 : ℝ)..1, ‖H₂ (circPt t)‖ ^ 2) = L :=
      intervalIntegral.integral_congr fun t _ ↦ (hHbdry t).2
    have hW1 := wolff_subharmonic_bound hR'1 (fun l ↦ (hf_hol l).mono hsub)
      (fun l z hz ↦ hf_le l z (hsub hz)) hH₁
    have hW2 := wolff_subharmonic_bound hR'1 (fun l ↦ (hf_hol l).mono hsub)
      (fun l z hz ↦ hf_le l z (hsub hz)) hH₂
    have hLP1 := littlewood_paley_le hR'1 hH₁
    have hLP2 := littlewood_paley_le hR'1 hH₂
    rw [hH₁_L] at hW1 hLP1
    rw [hH₂_L] at hW2 hLP2
    have hcD_nn : 0 ≤ cD := by dsimp only [cD]; positivity
    have hcH_nn : 0 ≤ cH := by dsimp only [cH]; positivity
    have hfinal :
        cD * (4 * (n : ℝ) * L) + cD * (4 * (n : ℝ) * L) + cH * L + cH * L =
          (4 * (n : ℝ) * B + 4 * Real.sqrt n * A) * L := by
      have hdiv : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
        rw [div_eq_iff hsn_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg n)]
      dsimp only [cD, cH]
      calc (B / 2 + A / (4 * Real.sqrt n)) * (4 * (n : ℝ) * L) +
              (B / 2 + A / (4 * Real.sqrt n)) * (4 * (n : ℝ) * L) +
              A * Real.sqrt n * L + A * Real.sqrt n * L
          = 4 * (n : ℝ) * B * L + 2 * A * ((n : ℝ) / Real.sqrt n) * L +
              2 * A * Real.sqrt n * L := by ring
        _ = (4 * (n : ℝ) * B + 4 * Real.sqrt n * A) * L := by rw [hdiv]; ring
    calc ‖∫ t in (0 : ℝ)..1, u0 (circPt t) * (circPt t * q.eval (circPt t))‖
        ≤ 4 * ∫ r in (0 : ℝ)..1,
            r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1, maj ((r : ℂ) * circPt t) := hnorm_pg
      _ = _ := hsplit_maj
      _ ≤ cD * (4 * (n : ℝ) * L) + cD * (4 * (n : ℝ) * L) + cH * L + cH * L := by
          simp_rw [gradSqSum_def]
          linarith [mul_le_mul_of_nonneg_left hW1 hcD_nn, mul_le_mul_of_nonneg_left hW2 hcD_nn,
            mul_le_mul_of_nonneg_left hLP1 hcH_nn, mul_le_mul_of_nonneg_left hLP2 hcH_nn]
      _ = (4 * (n : ℝ) * B + 4 * Real.sqrt n * A) * L := hfinal
  -- Approximate `p` by dilated polynomials `p(ρ z)` (`ρ → 1⁻`) avoiding unit-circle roots.
  have hρ_ev : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 < ρ ∧ ρ < 1 ∧
      ∀ z : ℂ, ‖z‖ = 1 → p.eval ((ρ : ℂ) * z) ≠ 0 := by
    let S_rad : Finset ℝ := (p.roots.toFinset.image fun α : ℂ ↦ ‖α‖).filter (· < 1)
    obtain ⟨ρ₀, hρ₀_lt, hρ₀_ge⟩ : ∃ ρ₀ : ℝ, ρ₀ < 1 ∧ 0 ≤ ρ₀ ∧ ∀ r ∈ S_rad, r ≤ ρ₀ := by
      by_cases hne : S_rad.Nonempty
      · refine ⟨max 0 (S_rad.max' hne), max_lt zero_lt_one
          ((Finset.mem_filter.mp (Finset.max'_mem S_rad hne)).2), le_max_left _ _,
          fun r hr ↦ (Finset.le_max' S_rad r hr).trans (le_max_right _ _)⟩
      · refine ⟨0, zero_lt_one, le_rfl, fun r hr ↦ (hne ⟨r, hr⟩).elim⟩
    filter_upwards [Ioo_mem_nhdsLT hρ₀_lt] with ρ hρ
    refine ⟨lt_of_le_of_lt hρ₀_ge.1 hρ.1, hρ.2, fun z hz hzero ↦ ?_⟩
    have hmem : (ρ : ℂ) * z ∈ p.roots := (Polynomial.mem_roots hp).mpr hzero
    have hnorm : ‖(ρ : ℂ) * z‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one,
        abs_of_pos (lt_of_le_of_lt hρ₀_ge.1 hρ.1)]
    have hrad : ρ ∈ S_rad := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(ρ : ℂ) * z, Multiset.mem_toFinset.mpr hmem, hnorm⟩, hρ.2⟩
    linarith [hρ₀_ge.2 ρ hrad, hρ.1]
  have hineq_ev : ∀ᶠ ρ : ℝ in 𝓝[<] 1,
      ‖∫ t in (0 : ℝ)..1, u0 (circPt t) * (circPt t * p.eval ((ρ : ℂ) * circPt t))‖ ≤
        (4 * (n : ℝ) * B + 4 * Real.sqrt n * A) *
          ∫ t in (0 : ℝ)..1, ‖circPt t * p.eval ((ρ : ℂ) * circPt t)‖ := by
    filter_upwards [hρ_ev] with ρ ⟨hρ0, _, hno⟩
    let q : Polynomial ℂ := p.comp (Polynomial.C (ρ : ℂ) * Polynomial.X)
    have hq_eval : ∀ z : ℂ, q.eval z = p.eval ((ρ : ℂ) * z) := fun z ↦ by
      simp [q, Polynomial.eval_comp]
    have hq_ne : q ≠ 0 := by
      intro h0
      have := hno 1 norm_one
      rw [← hq_eval 1, h0, Polynomial.eval_zero] at this
      exact this rfl
    simpa only [hq_eval] using hbound_no_root q hq_ne fun z hz ↦ by
      rw [hq_eval]; exact hno z hz
  -- Pass to the limit `ρ → 1⁻` using continuity of parametric integrals on `[0, 1]`.
  have hcirc_c : Continuous circPt := (contDiff_circPt (n := 1)).continuous
  have hcont_lhs : ContinuousOn
      (fun ρ : ℝ ↦ ‖∫ t in (0 : ℝ)..1,
        u0 (circPt t) * (circPt t * p.eval ((ρ : ℂ) * circPt t))‖) (Set.Icc 0 1) := by
    have hcont2 : Continuous (fun r_t : ℝ × ℝ ↦
        u0 (circPt r_t.2) * (circPt r_t.2 * p.eval ((r_t.1 : ℂ) * circPt r_t.2))) := by
      have hu0_c : Continuous (fun t : ℝ ↦ u0 (circPt t)) :=
        (hu0.continuousOn).comp_continuous hcirc_c fun t ↦ by
          rw [mem_ball_zero_iff, norm_circPt]; exact hR
      exact (hu0_c.comp continuous_snd).mul
        ((hcirc_c.comp continuous_snd).mul
          (p.continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
            (hcirc_c.comp continuous_snd))))
    refine ContinuousOn.norm fun r₀ hr₀ ↦ ?_
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hcont2.continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_ ?_ ?_
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun ρ _ ↦
        (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun ρ hρ ↦
        Eventually.of_forall fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hK (ρ, t) ⟨hρ, ht.1.le, ht.2⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ ↦
        (hcont2.comp (continuous_id.prodMk continuous_const)).continuousAt.continuousWithinAt
  have hcont_rhs : ContinuousOn
      (fun ρ : ℝ ↦ (4 * (n : ℝ) * B + 4 * Real.sqrt n * A) *
        ∫ t in (0 : ℝ)..1, ‖circPt t * p.eval ((ρ : ℂ) * circPt t)‖) (Set.Icc 0 1) := by
    have hcont2 : Continuous (fun r_t : ℝ × ℝ ↦
        ‖circPt r_t.2 * p.eval ((r_t.1 : ℂ) * circPt r_t.2)‖) :=
      ((hcirc_c.comp continuous_snd).mul
        (p.continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
          (hcirc_c.comp continuous_snd)))).norm
    refine continuousOn_const.mul fun r₀ hr₀ ↦ ?_
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hcont2.continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_ ?_ ?_
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun ρ _ ↦
        (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun ρ hρ ↦
        Eventually.of_forall fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hK (ρ, t) ⟨hρ, ht.1.le, ht.2⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ ↦
        (hcont2.comp (continuous_id.prodMk continuous_const)).continuousAt.continuousWithinAt
  have hlim_l : Tendsto (fun ρ : ℝ ↦ ‖∫ t in (0 : ℝ)..1,
        u0 (circPt t) * (circPt t * p.eval ((ρ : ℂ) * circPt t))‖) (𝓝[<] 1)
      (𝓝 ‖∫ t in (0 : ℝ)..1, u0 (circPt t) * (circPt t * p.eval (circPt t))‖) := by
    have h2 : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc 0 1] 1 :=
      le_inf nhdsWithin_le_nhds <| Filter.le_principal_iff.mpr <|
        Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
    simpa only [Complex.ofReal_one, one_mul] using (hcont_lhs 1 ⟨zero_le_one, le_rfl⟩).mono_left h2
  have hlim_r : Tendsto (fun ρ : ℝ ↦ (4 * (n : ℝ) * B + 4 * Real.sqrt n * A) *
        ∫ t in (0 : ℝ)..1, ‖circPt t * p.eval ((ρ : ℂ) * circPt t)‖) (𝓝[<] 1)
      (𝓝 ((4 * (n : ℝ) * B + 4 * Real.sqrt n * A) *
        ∫ t in (0 : ℝ)..1, ‖circPt t * p.eval (circPt t)‖)) := by
    have h2 : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc 0 1] 1 :=
      le_inf nhdsWithin_le_nhds <| Filter.le_principal_iff.mpr <|
        Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
    simpa only [Complex.ofReal_one, one_mul] using (hcont_rhs 1 ⟨zero_le_one, le_rfl⟩).mono_left h2
  exact le_of_tendsto_of_tendsto hlim_l hlim_r hineq_ev

end PolynomialFactorizationAndDuality

/-! ### Hahn–Banach $L^\infty$ correction, Poisson bound, and smooth corona -/

section HahnBanachAndSmoothCorona

private lemma fourier_nat_eq_toCircle_pow (k : ℕ) (s : UnitAddCircle) :
    fourier (T := 1) (k : ℤ) s = (AddCircle.toCircle s : ℂ) ^ k := by
  induction s using QuotientAddGroup.induction_on with
  | H t =>
    rw [fourier_coe_apply, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; ring

private lemma integral_haar_eq_interval (g : UnitAddCircle → ℂ) :
    ∫ s : UnitAddCircle, g s ∂AddCircle.haarAddCircle =
      ∫ t in (0 : ℝ)..1, g (t : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  simp

private lemma integral_haar_real_eq_interval (g : UnitAddCircle → ℝ) :
    ∫ s : UnitAddCircle, g s ∂AddCircle.haarAddCircle =
      ∫ t in (0 : ℝ)..1, g (t : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  simp

private lemma continuous_memLp_haar {E : Type*} [NormedAddCommGroup E] {f : UnitAddCircle → E}
    (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p (AddCircle.haarAddCircle (T := 1)) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun s ↦ hB s trivial)

private lemma continuous_integrable_haar {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} (hf : Continuous f) :
    Integrable f (AddCircle.haarAddCircle (T := 1)) :=
  memLp_one_iff_integrable.mp (continuous_memLp_haar hf 1)

private lemma memLp_mul_continuous_haar {f g : UnitAddCircle → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p (AddCircle.haarAddCircle (T := 1))) (hg : Continuous g) :
    MemLp (fun s ↦ f s * g s) p (AddCircle.haarAddCircle (T := 1)) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine (hf.const_smul (max B 0)).mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ ?_)
  rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right B 0),
    mul_comm ‖f s‖]
  exact mul_le_mul_of_nonneg_right ((hB s trivial).trans (le_max_left B 0)) (norm_nonneg (f s))

private lemma exists_hardy_boundary_correction {u0 : ℂ → ℂ} {R M : ℝ} (hR : 1 < R)
    (hM : 0 ≤ M) (hu0 : ContinuousOn u0 (ball (0 : ℂ) R))
    (hbound : ∀ p : Polynomial ℂ,
      ‖∫ t in (0 : ℝ)..1, u0 (circPt t) * (circPt t * p.eval (circPt t))‖ ≤
        M * ∫ t in (0 : ℝ)..1, ‖circPt t * p.eval (circPt t)‖) :
    ∃ (x : TauCeti.HardySpace) (ϕ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
      (∀ᵐ s ∂AddCircle.haarAddCircle (T := 1),
        (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) s =
          u0 (AddCircle.toCircle s) - ϕ s) ∧
      (∀ᵐ s ∂AddCircle.haarAddCircle (T := 1), ‖ϕ s‖ ≤ M) := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
  let v : UnitAddCircle → ℂ := fun s ↦ u0 (AddCircle.toCircle s)
  have hv_cont : Continuous v :=
    hu0.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun s ↦ by
      rw [mem_ball_zero_iff]; simp [hR]
  have hv_memLp2 : MemLp v 2 μ := continuous_memLp_haar hv_cont 2
  let v2 : Lp ℂ 2 μ := hv_memLp2.toLp v
  let mode1 (m : ℕ) : Lp ℂ 1 μ := fourierLp (T := 1) 1 ((m + 1 : ℕ) : ℤ)
  let W : Submodule ℂ (Lp ℂ 1 μ) := Submodule.span ℂ (Set.range mode1)
  have hv_mul_int : ∀ g : Lp ℂ 1 μ, Integrable (fun s ↦ v s * g s) μ := fun g ↦
    (memLp_one_iff_integrable.mp (memLp_mul_continuous_haar (Lp.memLp g) hv_cont)).congr
      (Eventually.of_forall fun s ↦ mul_comm _ _)
  let Λ₀_lin : W →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ ∫ s, v s * (g : Lp ℂ 1 μ) s ∂μ
      map_add' := fun g₁ g₂ ↦ by
        have hae : (fun s ↦ v s * ((g₁ + g₂ : W) : Lp ℂ 1 μ) s) =ᵐ[μ]
            fun s ↦ v s * (g₁ : Lp ℂ 1 μ) s + v s * (g₂ : Lp ℂ 1 μ) s := by
          filter_upwards [Lp.coeFn_add (g₁ : Lp ℂ 1 μ) (g₂ : Lp ℂ 1 μ)] with s hs
          simp only [Submodule.coe_add, hs, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (hv_mul_int _) (hv_mul_int _)]
      map_smul' := fun c g ↦ by
        have hae : (fun s ↦ v s * ((c • g : W) : Lp ℂ 1 μ) s) =ᵐ[μ]
            fun s ↦ c • (v s * (g : Lp ℂ 1 μ) s) := by
          filter_upwards [Lp.coeFn_smul c (g : Lp ℂ 1 μ)] with s hs
          simp only [Submodule.coe_smul_of_tower, hs, Pi.smul_apply, smul_eq_mul]
          ring
        rw [integral_congr_ae hae, integral_smul, RingHom.id_apply] }
  have hΛ₀_bound : ∀ g : W, ‖Λ₀_lin g‖ ≤ M * ‖g‖ := by
    intro ⟨g, hg⟩
    -- Express `g ∈ W` as a polynomial in `toCircle` divisible by `z`.
    have hex_poly : ∃ p : Polynomial ℂ,
        ∀ᵐ s ∂μ, g s = (AddCircle.toCircle s : ℂ) * p.eval (AddCircle.toCircle s : ℂ) := by
      induction hg using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨m, rfl⟩
        refine ⟨Polynomial.X ^ m, ?_⟩
        filter_upwards [coeFn_fourierLp (T := 1) (p := 1) ((m + 1 : ℕ) : ℤ)] with s hs
        rw [hs, fourier_nat_eq_toCircle_pow, Polynomial.eval_pow, Polynomial.eval_X, pow_succ']
      | zero =>
        refine ⟨0, ?_⟩
        filter_upwards [Lp.coeFn_zero ℂ 1 μ] with s hs
        rw [hs, Pi.zero_apply, Polynomial.eval_zero, mul_zero]
      | add x y _ _ ihx ihy =>
        rcases ihx with ⟨px, hpx⟩
        rcases ihy with ⟨py, hpy⟩
        refine ⟨px + py, ?_⟩
        filter_upwards [Lp.coeFn_add x y, hpx, hpy] with s hs h1 h2
        rw [hs, Pi.add_apply, h1, h2, Polynomial.eval_add, mul_add]
      | smul c x _ ihx =>
        rcases ihx with ⟨px, hpx⟩
        refine ⟨Polynomial.C c * px, ?_⟩
        filter_upwards [Lp.coeFn_smul c x, hpx] with s hs h1
        rw [hs, Pi.smul_apply, smul_eq_mul, h1, Polynomial.eval_mul, Polynomial.eval_C]
        ring
    rcases hex_poly with ⟨p, hp_ae⟩
    have hlhs_eq : Λ₀_lin ⟨g, hg⟩ =
        ∫ t in (0 : ℝ)..1, u0 (circPt t) * (circPt t * p.eval (circPt t)) := by
      change ∫ s, v s * g s ∂μ = _
      have hae : (fun s ↦ v s * g s) =ᵐ[μ]
          fun s ↦ u0 (AddCircle.toCircle s) *
            ((AddCircle.toCircle s : ℂ) * p.eval (AddCircle.toCircle s : ℂ)) := by
        filter_upwards [hp_ae] with s hs; simp [v, hs]
      rw [integral_congr_ae hae, integral_haar_eq_interval]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [← circPt_eq_toCircle]
    have hnorm_eq : ‖(⟨g, hg⟩ : W)‖ = ∫ t in (0 : ℝ)..1, ‖circPt t * p.eval (circPt t)‖ := by
      change ‖g‖ = _
      rw [L1.norm_eq_integral_norm]
      have hae : (fun s ↦ ‖g s‖) =ᵐ[μ]
          fun s ↦ ‖(AddCircle.toCircle s : ℂ) * p.eval (AddCircle.toCircle s : ℂ)‖ := by
        filter_upwards [hp_ae] with s hs; rw [hs]
      rw [integral_congr_ae hae, integral_haar_real_eq_interval]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [← circPt_eq_toCircle]
    rw [hlhs_eq, hnorm_eq]
    exact hbound p
  let Λ₀ : StrongDual ℂ W := Λ₀_lin.mkContinuous M hΛ₀_bound
  have hΛ₀_norm : ‖Λ₀‖ ≤ M := Λ₀_lin.mkContinuous_norm_le hM hΛ₀_bound
  obtain ⟨Λ, hΛ_ext, hΛ_norm_eq⟩ := exists_extension_norm_eq W Λ₀
  have hΛ_norm : ‖Λ‖ ≤ M := hΛ_norm_eq.le.trans hΛ₀_norm
  -- Inclusion `Lp ℂ 2 μ →L[ℂ] Lp ℂ 1 μ` (contractive since `μ univ = 1`).
  have hincl_mem : ∀ f : Lp ℂ 2 μ, MemLp f 1 μ := fun f ↦
    (Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let ι_lin : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 1 μ :=
    { toFun := fun f ↦ (hincl_mem f).toLp f
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(hincl_mem (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((hincl_mem f).toLp f) ((hincl_mem g).toLp g),
          (hincl_mem f).coeFn_toLp, (hincl_mem g).coeFn_toLp] with s h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(hincl_mem (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((hincl_mem f).toLp f), (hincl_mem f).coeFn_toLp] with s h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4] }
  have hι_norm : ∀ f : Lp ℂ 2 μ, ‖ι_lin f‖ ≤ 1 * ‖f‖ := fun f ↦ by
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    have h1 : eLpNorm (ι_lin f) 1 μ = eLpNorm f 1 μ := eLpNorm_congr_ae (hincl_mem f).coeFn_toLp
    rw [h1]
    have hle : eLpNorm f 1 μ ≤ eLpNorm f 2 μ := by
      simpa using eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hle
  let ι : Lp ℂ 2 μ →L[ℂ] Lp ℂ 1 μ := ι_lin.mkContinuous 1 hι_norm
  let Λ₂ : StrongDual ℂ (Lp ℂ 2 μ) := Λ.comp ι
  let ϕ : Lp ℂ 2 μ := (MeasureTheory.Lp.dualEquiv ℂ μ 2 2 (by norm_num) (by norm_num)).symm Λ₂
  -- Bound `‖ϕ‖_∞ ≤ M` via `eLpNorm_top_le_of_forall_enorm_integral_mul_le`.
  have hϕ_top : eLpNorm ϕ ∞ μ ≤ ENNReal.ofReal M := by
    refine (Lp.aestronglyMeasurable ϕ).eLpNorm_top_le_of_forall_enorm_integral_mul_le fun g hg1 ↦ ?_
    have hg2 : MemLp g 2 μ := (g.memLp_top μ).mono_exponent le_top
    let g₂ : Lp ℂ 2 μ := hg2.toLp g
    have hint_eq : ∫ s, ϕ s * g s ∂μ = Λ (ι g₂) := by
      have hae : (fun s ↦ ϕ s * g s) =ᵐ[μ] fun s ↦ ϕ s * g₂ s := by
        filter_upwards [hg2.coeFn_toLp] with s hs; rw [hs]
      rw [integral_congr_ae hae, MeasureTheory.Lp.integral_dualEquiv_symm_mul]
      rfl
    have hιg_norm : ‖ι g₂‖ = (eLpNorm g 1 μ).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hincl_mem g₂).coeFn_toLp, hg2.coeFn_toLp] with s h1 h2
      exact h1.trans h2
    have hnorm_le : ‖∫ s, ϕ s * g s ∂μ‖ ≤ M * (eLpNorm g 1 μ).toReal := by
      rw [hint_eq]
      calc ‖Λ (ι g₂)‖ ≤ ‖Λ‖ * ‖ι g₂‖ := Λ.le_opNorm _
        _ ≤ M * (eLpNorm g 1 μ).toReal := by
            rw [hιg_norm]; gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hg1.eLpNorm_ne_top, ← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  have hϕ_ae : ∀ᵐ s ∂μ, ‖ϕ s‖ ≤ M := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable ϕ)] at hϕ_top
    filter_upwards [ae_le_eLpNormEssSup (f := (ϕ : UnitAddCircle → ℂ)) (μ := μ)] with s hs
    have h1 : ‖ϕ s‖ₑ ≤ ENNReal.ofReal M := hs.trans hϕ_top
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM] at h1
  -- Show `v2 - ϕ ∈ TauCeti.hardySubmodule`.
  have hmem_hardy : v2 - ϕ ∈ TauCeti.hardySubmodule := by
    rw [TauCeti.mem_hardySubmodule_iff]
    intro k hk
    let m : ℕ := (-k - 1).toNat
    have hmk : -k = ((m + 1 : ℕ) : ℤ) := by omega
    rw [fourierCoeff, hmk]
    let e2 : Lp ℂ 2 μ := fourierLp (T := 1) 2 ((m + 1 : ℕ) : ℤ)
    have hιe2 : ι e2 = mode1 m := by
      rw [Lp.ext_iff]
      filter_upwards [(hincl_mem e2).coeFn_toLp,
        coeFn_fourierLp (T := 1) (p := 2) ((m + 1 : ℕ) : ℤ),
        coeFn_fourierLp (T := 1) (p := 1) ((m + 1 : ℕ) : ℤ)] with s h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    have hae_sub : (fun s ↦ fourier (T := 1) ((m + 1 : ℕ) : ℤ) s • (v2 - ϕ) s) =ᵐ[μ]
        fun s ↦ v s * (mode1 m) s - ϕ s * e2 s := by
      filter_upwards [Lp.coeFn_sub v2 ϕ, hv_memLp2.coeFn_toLp,
        coeFn_fourierLp (T := 1) (p := 1) ((m + 1 : ℕ) : ℤ),
        coeFn_fourierLp (T := 1) (p := 2) ((m + 1 : ℕ) : ℤ)] with s hsub hv hm1 hm2
      dsimp only [v2, mode1, e2]
      rw [hsub, Pi.sub_apply, hv, smul_eq_mul, hm1, hm2]
      ring
    have hint1 : Integrable (fun s ↦ v s * (mode1 m) s) μ := hv_mul_int (mode1 m)
    have hint2 : Integrable (fun s ↦ ϕ s * e2 s) μ :=
      (Lp.memLp ϕ).integrable_mul (Lp.memLp e2)
    rw [integral_congr_ae hae_sub, integral_sub hint1 hint2]
    have hI1 : ∫ s, v s * (mode1 m) s ∂μ = Λ (mode1 m) := by
      have hmW : mode1 m ∈ W := Submodule.subset_span ⟨m, rfl⟩
      exact (hΛ_ext ⟨mode1 m, hmW⟩).symm
    have hI2 : ∫ s, ϕ s * e2 s ∂μ = Λ (mode1 m) := by
      rw [MeasureTheory.Lp.integral_dualEquiv_symm_mul]
      change Λ (ι e2) = Λ (mode1 m)
      rw [hιe2]
    rw [hI1, hI2, sub_self]
  refine ⟨⟨v2 - ϕ, hmem_hardy⟩, ϕ, ?_, hϕ_ae⟩
  filter_upwards [Lp.coeFn_sub v2 ϕ, hv_memLp2.coeFn_toLp] with s hsub hv
  dsimp only [v2]
  rw [hsub, Pi.sub_apply, hv]

private lemma integral_haar_poissonKernel {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ s : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle s : ℂ)
      ∂AddCircle.haarAddCircle = 1 := by
  have h1 : DiffContOnCl ℂ (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) :=
    (differentiableOn_const (1 : ℂ)).diffContOnCl
  have havg := h1.circleAverage_poissonKernel_smul hw
  have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (poissonKernel 0 w • fun _ : ℂ ↦ (1 : ℂ)) 0 1
  have hreal : ∫ s : UnitAddCircle,
      ((poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℝ) : ℂ) ∂AddCircle.haarAddCircle = 1 := by
    rw [← havg, ← hhaar]
    congr 1; ext s
    change (poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℂ) =
      poissonKernel 0 w (((1 : ℝ) : ℂ) * (AddCircle.toCircle s : ℂ) + 0) • (1 : ℂ)
    simp [Complex.real_smul]
  have hof : ∫ s : UnitAddCircle,
      ((poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℝ) : ℂ) ∂AddCircle.haarAddCircle =
      ((∫ s : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle s : ℂ)
        ∂AddCircle.haarAddCircle : ℝ) : ℂ) := integral_ofReal
  exact Complex.ofReal_injective (hof.symm.trans hreal)

private lemma holomorphic_norm_le_of_l2_boundary {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {g_bdry : UnitAddCircle → ℂ} (hmem : MemLp g_bdry 2 (AddCircle.haarAddCircle (T := 1)))
    {C : ℝ}
    (hae : ∀ᵐ s ∂AddCircle.haarAddCircle (T := 1), ‖g_bdry s‖ ≤ C)
    (hlim : Tendsto (fun r : ℝ ↦
        eLpNorm (fun s : UnitAddCircle ↦
          g ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - g_bdry s)
          2 (AddCircle.haarAddCircle (T := 1)))
        (𝓝[<] 1) (𝓝 0)) :
    ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
  intro w hw
  let P : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 w (AddCircle.toCircle s : ℂ)
  have hP_cont : Continuous P := by
    have hw_not_mem : w ∉ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact (mem_ball_zero_iff.mp hw).ne
    exact (TauCeti.continuousOn_poissonKernel hw_not_mem).comp_continuous
      (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun s ↦ by
        rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hP_memLp : MemLp (fun s ↦ (P s : ℂ)) 2 μ :=
    continuous_memLp_haar (Complex.continuous_ofReal.comp hP_cont) 2
  have hP_bdry_int : Integrable (fun s ↦ (P s : ℂ) * g_bdry s) μ :=
    hP_memLp.integrable_mul hmem
  have hrepr : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∫ s, (P s : ℂ) * g ((r : ℂ) * (AddCircle.toCircle s : ℂ)) ∂μ = g ((r : ℂ) * w) := by
    intro r ⟨hr0, hr1⟩
    let gr : ℂ → ℂ := fun z ↦ g ((r : ℂ) * z)
    have hmap : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (closedBall (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr1
    have hgr_diff : DiffContOnCl ℂ gr (ball (0 : ℂ) 1) := by
      refine ⟨hg.comp (differentiableOn_const (r : ℂ) |>.mul differentiableOn_id)
          (hmap.mono_left ball_subset_closedBall), ?_⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hg.continuousOn.comp (continuousOn_const.mul continuousOn_id) hmap
    have havg := hgr_diff.circleAverage_poissonKernel_smul hw
    have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (poissonKernel 0 w • gr) 0 1
    change _ = gr w
    rw [← havg, ← hhaar]
    congr 1; ext s
    change (P s : ℂ) * g ((r : ℂ) * (AddCircle.toCircle s : ℂ)) =
      poissonKernel 0 w (((1 : ℝ) : ℂ) * (AddCircle.toCircle s : ℂ) + 0) •
        gr (((1 : ℝ) : ℂ) * (AddCircle.toCircle s : ℂ) + 0)
    simp [P, gr, Complex.real_smul]
  have hlim_rhs : Tendsto (fun r : ℝ ↦ g ((r : ℂ) * w)) (𝓝[<] 1) (𝓝 (g w)) := by
    have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) (𝓝[<] 1) (𝓝 ((1 : ℂ) * w)) :=
      ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
    rw [one_mul] at h1
    exact (hg.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp h1
  have hlim_lhs : Tendsto (fun r : ℝ ↦ ∫ s, (P s : ℂ) * g ((r : ℂ) * (AddCircle.toCircle s : ℂ)) ∂μ)
      (𝓝[<] 1) (𝓝 (∫ s, (P s : ℂ) * g_bdry s ∂μ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hmul_lim : Tendsto (fun r : ℝ ↦
        eLpNorm (fun s ↦ (P s : ℂ)) 2 μ *
          eLpNorm (fun s : UnitAddCircle ↦
            g ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - g_bdry s) 2 μ)
        (𝓝[<] 1) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hP_memLp.eLpNorm_ne_top)
    have hlt_ev := hmul_lim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    filter_upwards [hlt_ev, Ioo_mem_nhdsLT zero_lt_one] with r hr ⟨hr0, hr1⟩
    have hgr_cont : Continuous (fun s : UnitAddCircle ↦
        (P s : ℂ) * g ((r : ℂ) * (AddCircle.toCircle s : ℂ))) := by
      refine (Complex.continuous_ofReal.comp hP_cont).mul
        (hg.continuousOn.comp_continuous
          (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
          fun s ↦ ?_)
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      simp [hr1]
    have hsub : (∫ s, (P s : ℂ) * g ((r : ℂ) * (AddCircle.toCircle s : ℂ)) ∂μ) -
        (∫ s, (P s : ℂ) * g_bdry s ∂μ) =
        ∫ s, (P s : ℂ) * (g ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - g_bdry s) ∂μ := by
      rw [← integral_sub (continuous_integrable_haar hgr_cont) hP_bdry_int]
      congr 1; ext s; ring
    rw [dist_eq_norm, hsub]
    have he := (TauCeti.enorm_integral_mul_le (p := 2) (q := 2) (μ := μ)
      (u := fun s ↦ (P s : ℂ))
      (v := fun s ↦ g ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - g_bdry s)).trans_lt hr
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at he
  have hgw : g w = ∫ s, (P s : ℂ) * g_bdry s ∂μ := by
    refine tendsto_nhds_unique hlim_rhs (hlim_lhs.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hrepr r hr
  have hP_nn : ∀ s : UnitAddCircle, 0 ≤ P s := fun s ↦
    TauCeti.poissonKernel_nonneg (by
      rw [sub_zero, sub_zero, Circle.norm_coe]
      exact (mem_ball_zero_iff.mp hw).le)
  rw [hgw]
  calc ‖∫ s, (P s : ℂ) * g_bdry s ∂μ‖
      ≤ ∫ s, ‖(P s : ℂ) * g_bdry s‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, P s * C ∂μ := by
        refine integral_mono_ae hP_bdry_int.norm
          (continuous_integrable_haar (hP_cont.mul continuous_const)) ?_
        filter_upwards [hae] with s hs
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP_nn s)]
        exact mul_le_mul_of_nonneg_left hs (hP_nn s)
    _ = (∫ s, P s ∂μ) * C := integral_mul_const C P
    _ = C := by rw [integral_haar_poissonKernel hw, one_mul]

private lemma tendsto_eLpNorm_zero_of_continuousOn_ball {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hF : ContinuousOn F (ball (0 : ℂ) R)) :
    Tendsto (fun r : ℝ ↦
        eLpNorm (fun s : UnitAddCircle ↦
          F ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - F (AddCircle.toCircle s))
          2 (AddCircle.haarAddCircle (T := 1)))
        (𝓝[<] 1) (𝓝 0) := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
  have hcont : ContinuousOn
      (fun p : ℝ × UnitAddCircle ↦ F ((p.1 : ℂ) * (AddCircle.toCircle p.2 : ℂ)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    hF.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
      ((continuous_subtype_val.comp AddCircle.continuous_toCircle).comp
        continuous_snd)).continuousOn
      fun p hp ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hp.1.1]
        simpa using hp.1.2.trans_lt hR
  have hunif : UniformContinuousOn
      (fun p : ℝ × UnitAddCircle ↦ F ((p.1 : ℂ) * (AddCircle.toCircle p.2 : ℂ)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous hcont
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ_r, hδ_r_pos, hδ_r_le⟩ : ∃ δ_r : ℝ, 0 < δ_r ∧ ENNReal.ofReal δ_r ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη, hη_dist⟩ := hunif δ_r hδ_r_pos
  filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 hη))] with r hr
  have hr0 : 0 ≤ r := (le_max_left 0 (1 - η)).trans hr.1.le
  have hr_dist : dist r 1 < η := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
    linarith [(le_max_right 0 (1 - η)).trans_lt hr.1]
  have hpt : ∀ s : UnitAddCircle,
      ‖F ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - F (AddCircle.toCircle s)‖ ≤ δ_r := fun s ↦ by
    have h1 := hη_dist (r, s) ⟨⟨hr0, hr.2.le⟩, trivial⟩ (1, s) ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
      (by simpa [Prod.dist_eq] using hr_dist)
    simpa [dist_eq_norm] using h1.le
  have hm : AEStronglyMeasurable (fun s : UnitAddCircle ↦
      F ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - F (AddCircle.toCircle s)) μ := by
    have hcirc : Continuous (fun s : UnitAddCircle ↦ (AddCircle.toCircle s : ℂ)) :=
      continuous_subtype_val.comp AddCircle.continuous_toCircle
    have hrcirc : Continuous (fun s : UnitAddCircle ↦ (r : ℂ) * (AddCircle.toCircle s : ℂ)) :=
      continuous_const.mul hcirc
    refine ((hF.comp_continuous hrcirc fun s ↦ ?_).sub
      (hF.comp_continuous hcirc fun s ↦ ?_)).aestronglyMeasurable
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      simpa using hr.2.trans hR
    · rw [mem_ball_zero_iff]; simp [hR]
  have hle : eLpNorm (fun s : UnitAddCircle ↦
        F ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - F (AddCircle.toCircle s)) 2 μ ≤
      ENNReal.ofReal δ_r := by
    simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := 2) hm (Eventually.of_forall hpt)
  exact hle.trans hδ_r_le

private lemma tendsto_eLpNorm_sub_hardy {u0 : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hu0 : ContinuousOn u0 (ball (0 : ℂ) R)) (x : TauCeti.HardySpace)
    (ϕ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    (hx_ae : ∀ᵐ s ∂AddCircle.haarAddCircle (T := 1),
      (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) s = u0 (AddCircle.toCircle s) - ϕ s) :
    Tendsto (fun r : ℝ ↦
        eLpNorm (fun s : UnitAddCircle ↦
          (u0 ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
            x.diskFunction ((r : ℂ) * (AddCircle.toCircle s : ℂ))) - ϕ s)
          2 (AddCircle.haarAddCircle (T := 1)))
      (𝓝[<] 1) (𝓝 0) := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
  have h1 := tendsto_eLpNorm_zero_of_continuousOn_ball hR hu0
  have h2 := x.tendsto_eLpNorm_diskFunction_sub
  have hsum_top : Tendsto (fun r : ℝ ↦
        eLpNorm (fun s : UnitAddCircle ↦
          u0 ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - u0 (AddCircle.toCircle s)) 2 μ +
        eLpNorm (fun s : UnitAddCircle ↦
          x.diskFunction ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
            (x : Lp ℂ 2 μ) s) 2 μ) (𝓝[<] 1) (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_top
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
  let U : UnitAddCircle → ℂ := fun s ↦
    u0 ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - u0 (AddCircle.toCircle s)
  let V : UnitAddCircle → ℂ := fun s ↦
    x.diskFunction ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - (x : Lp ℂ 2 μ) s
  have hae_eq : (fun s : UnitAddCircle ↦
        (u0 ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
          x.diskFunction ((r : ℂ) * (AddCircle.toCircle s : ℂ))) - ϕ s) =ᵐ[μ] U - V := by
    filter_upwards [hx_ae] with s hs
    dsimp only [U, V, Pi.sub_apply]; rw [hs]; ring
  rw [eLpNorm_congr_ae hae_eq]
  exact eLpNorm_sub_le (by norm_num)

private lemma tendsto_eLpNorm_koszul_prod {a₁ a₂ fk : ℂ → ℂ} {R M : ℝ} (hR : 1 < R) (hM : 0 ≤ M)
    (ha₁_c : ContinuousOn a₁ (ball (0 : ℂ) 1)) (ha₂_c : ContinuousOn a₂ (ball (0 : ℂ) 1))
    (hfk_c : ContinuousOn fk (ball (0 : ℂ) R)) (hfk_le : ∀ z ∈ ball (0 : ℂ) R, ‖fk z‖ ≤ 1)
    {ϕ₁ ϕ₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hϕ₁ : ∀ᵐ s ∂AddCircle.haarAddCircle (T := 1), ‖ϕ₁ s‖ ≤ M)
    (hϕ₂ : ∀ᵐ s ∂AddCircle.haarAddCircle (T := 1), ‖ϕ₂ s‖ ≤ M)
    (hlim₁ : Tendsto (fun r : ℝ ↦
        eLpNorm (fun s : UnitAddCircle ↦
          a₁ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - ϕ₁ s)
          2 (AddCircle.haarAddCircle (T := 1))) (𝓝[<] 1) (𝓝 0))
    (hlim₂ : Tendsto (fun r : ℝ ↦
        eLpNorm (fun s : UnitAddCircle ↦
          a₂ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - ϕ₂ s)
          2 (AddCircle.haarAddCircle (T := 1))) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦
        eLpNorm (fun s : UnitAddCircle ↦
          (a₁ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
            a₂ ((r : ℂ) * (AddCircle.toCircle s : ℂ))) *
            fk ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
          (ϕ₁ s - ϕ₂ s) * fk (AddCircle.toCircle s))
          2 (AddCircle.haarAddCircle (T := 1))) (𝓝[<] 1) (𝓝 0) := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
  have hsub1 : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := Metric.ball_subset_ball hR.le
  have hcirc : Continuous (fun s : UnitAddCircle ↦ (AddCircle.toCircle s : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hfk_bd : Continuous (fun s : UnitAddCircle ↦ fk (AddCircle.toCircle s)) :=
    hfk_c.comp_continuous hcirc fun s ↦ by rw [mem_ball_zero_iff]; simp [hR]
  have hfk_lim := tendsto_eLpNorm_zero_of_continuousOn_ball hR hfk_c
  have hrhs_lim : Tendsto (fun r : ℝ ↦
        eLpNorm (fun s : UnitAddCircle ↦ a₁ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - ϕ₁ s) 2 μ +
        eLpNorm (fun s : UnitAddCircle ↦ a₂ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - ϕ₂ s) 2 μ +
        ENNReal.ofReal (2 * M) * eLpNorm (fun s : UnitAddCircle ↦
          fk ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - fk (AddCircle.toCircle s)) 2 μ)
      (𝓝[<] 1) (𝓝 0) := by
    have h3 : Tendsto (fun r : ℝ ↦
          ENNReal.ofReal (2 * M) * eLpNorm (fun s : UnitAddCircle ↦
            fk ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - fk (AddCircle.toCircle s)) 2 μ)
        (𝓝[<] 1) (𝓝 0) := by
      rw [← mul_zero (ENNReal.ofReal (2 * M))]
      exact ENNReal.Tendsto.const_mul hfk_lim (Or.inr ENNReal.ofReal_ne_top)
    simpa using (hlim₁.add hlim₂).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hr1 : ∀ s : UnitAddCircle,
      (r : ℂ) * (AddCircle.toCircle s : ℂ) ∈ ball (0 : ℂ) 1 := fun s ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    simpa using hr.2
  have hrcirc : Continuous (fun s : UnitAddCircle ↦ (r : ℂ) * (AddCircle.toCircle s : ℂ)) :=
    continuous_const.mul hcirc
  have hfk_r : Continuous (fun s : UnitAddCircle ↦ fk ((r : ℂ) * (AddCircle.toCircle s : ℂ))) :=
    hfk_c.comp_continuous hrcirc fun s ↦ hsub1 (hr1 s)
  let A1 : UnitAddCircle → ℂ := fun s ↦
    (a₁ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - ϕ₁ s) * fk ((r : ℂ) * (AddCircle.toCircle s : ℂ))
  let A2 : UnitAddCircle → ℂ := fun s ↦
    -((a₂ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - ϕ₂ s) *
      fk ((r : ℂ) * (AddCircle.toCircle s : ℂ)))
  let A3 : UnitAddCircle → ℂ := fun s ↦
    (ϕ₁ s - ϕ₂ s) * (fk ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - fk (AddCircle.toCircle s))
  have hdecomp : (fun s : UnitAddCircle ↦
        (a₁ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - a₂ ((r : ℂ) * (AddCircle.toCircle s : ℂ))) *
          fk ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
        (ϕ₁ s - ϕ₂ s) * fk (AddCircle.toCircle s)) = (A1 + A2) + A3 := by
    ext s; dsimp only [A1, A2, A3, Pi.add_apply]; ring
  have hA1_m : AEStronglyMeasurable A1 μ :=
    (((ha₁_c.comp_continuous hrcirc hr1).aestronglyMeasurable).sub
      (Lp.aestronglyMeasurable _)).mul hfk_r.aestronglyMeasurable
  have hA2_m : AEStronglyMeasurable A2 μ :=
    ((((ha₂_c.comp_continuous hrcirc hr1).aestronglyMeasurable).sub
      (Lp.aestronglyMeasurable _)).mul hfk_r.aestronglyMeasurable).neg
  have hA3_m : AEStronglyMeasurable A3 μ :=
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).mul
      (hfk_r.sub hfk_bd).aestronglyMeasurable
  have hle1 : eLpNorm A1 2 μ ≤
      eLpNorm (fun s : UnitAddCircle ↦ a₁ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - ϕ₁ s) 2 μ := by
    refine eLpNorm_mono hA1_m fun s ↦ ?_
    dsimp only [A1]; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hfk_le _ (hsub1 (hr1 s))) (norm_nonneg _)).trans_eq
      (mul_one _)
  have hle2 : eLpNorm A2 2 μ ≤
      eLpNorm (fun s : UnitAddCircle ↦ a₂ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - ϕ₂ s) 2 μ := by
    refine eLpNorm_mono hA2_m fun s ↦ ?_
    dsimp only [A2]; rw [norm_neg, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hfk_le _ (hsub1 (hr1 s))) (norm_nonneg _)).trans_eq
      (mul_one _)
  have hle3 : eLpNorm A3 2 μ ≤
      ENNReal.ofReal (2 * M) * eLpNorm (fun s : UnitAddCircle ↦
        fk ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - fk (AddCircle.toCircle s)) 2 μ := by
    let dfk : UnitAddCircle → ℂ := fun s ↦
      fk ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - fk (AddCircle.toCircle s)
    have hae3 : ∀ᵐ s ∂μ, ‖A3 s‖ ≤ ‖((2 * M : ℝ) • dfk) s‖ := by
      filter_upwards [hϕ₁, hϕ₂] with s h1 h2
      dsimp only [A3, dfk, Pi.smul_apply]
      rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsub : ‖ϕ₁ s - ϕ₂ s‖ ≤ 2 * M := by
        have := (norm_sub_le (ϕ₁ s) (ϕ₂ s)).trans (add_le_add h1 h2); linarith
      exact mul_le_mul_of_nonneg_right hsub (norm_nonneg _)
    calc eLpNorm A3 2 μ
        ≤ eLpNorm ((2 * M : ℝ) • dfk) 2 μ := eLpNorm_mono_ae hA3_m hae3
      _ = ENNReal.ofReal (2 * M) * eLpNorm dfk 2 μ := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
  rw [hdecomp]
  exact (eLpNorm_add_le (by norm_num)).trans
    ((add_le_add (eLpNorm_add_le (by norm_num)) le_rfl).trans
      (add_le_add (add_le_add hle1 hle2) hle3))

private lemma smooth_corona_ball {n : ℕ} (hn : 0 < n) {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {f : Fin n → ℂ → ℂ} (hf_hol : ∀ l, DifferentiableOn ℂ (f l) (ball (0 : ℂ) R))
    (hf_le : ∀ l, ∀ z ∈ ball (0 : ℂ) R, ‖f l z‖ ≤ 1)
    (hf_low : ∀ z ∈ ball (0 : ℂ) R, ∃ l : Fin n, δ ≤ ‖f l z‖) :
    let M : ℝ := 4 * (n : ℝ) * (6 * δ⁻¹ ^ 4) + 4 * Real.sqrt n * (2 * δ⁻¹ ^ 3)
    ∃ g : Fin n → ℂ → ℂ,
      (∀ j, DifferentiableOn ℂ (g j) (ball (0 : ℂ) 1)) ∧
      (∀ j, ∀ z ∈ ball (0 : ℂ) 1, ‖g j z‖ ≤ δ⁻¹ + 2 * (n : ℝ) * M) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∑ j : Fin n, f j z * g j z = 1) := by
  intro M
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨hφ_cd, hG_cd, hnorm_φ, hnorm_G, hnorm_wD_G, hsum_one, hsum_dbar_zero⟩ :=
    koszul_properties hδ hf_hol hf_low
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
  -- For each `(j, k)`, solve `\bar∂ u0 = G j k` and obtain Hardy correction `x j k`, `ϕ j k`.
  have hsolve : ∀ j k : Fin n,
      ∃ (u0 : ℂ → ℂ) (x : TauCeti.HardySpace) (ϕ : Lp ℂ 2 μ),
        ContDiffOn ℝ 2 u0 (ball (0 : ℂ) R) ∧
        (∀ z ∈ ball (0 : ℂ) R, wDBar u0 z = koszulForm f j k z) ∧
        (∀ᵐ s ∂μ, (x : Lp ℂ 2 μ) s = u0 (AddCircle.toCircle s) - ϕ s) ∧
        (∀ᵐ s ∂μ, ‖ϕ s‖ ≤ M) := by
    intro j k
    obtain ⟨u0, hu0_cd, hu0_bar⟩ :=
      TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_of_ball
        (n := 2) (by norm_num) (hG_cd j k)
    have hpoly : ∀ p : Polynomial ℂ,
        ‖∫ t in (0 : ℝ)..1, u0 (circPt t) * (circPt t * p.eval (circPt t))‖ ≤
          M * ∫ t in (0 : ℝ)..1, ‖circPt t * p.eval (circPt t)‖ :=
      wolff_poly_l1_bound hn hR hf_hol hf_le hu0_cd (hG_cd j k) hu0_bar
        (by positivity) (by positivity) (hnorm_G j k) (hnorm_wD_G j k)
    obtain ⟨x, ϕ, hx_ae, hϕ_ae⟩ :=
      exists_hardy_boundary_correction hR hM hu0_cd.continuousOn hpoly
    exact ⟨u0, x, ϕ, hu0_cd, hu0_bar, hx_ae, hϕ_ae⟩
  choose u0 x ϕ hu0_cd hu0_bar hx_ae hϕ_ae using hsolve
  let a : Fin n → Fin n → ℂ → ℂ := fun j k z ↦ u0 j k z - (x j k).diskFunction z
  let g : Fin n → ℂ → ℂ := fun j z ↦
    koszulPhiH f j z + ∑ k : Fin n, (a j k z - a k j z) * f k z
  have hsub1 : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := ball_subset_ball hR.le
  -- 1. Holomorphy of `g j` on `ball 0 1` via `wDBar (g j) = 0`.
  have hg_hol : ∀ j, DifferentiableOn ℂ (g j) (ball (0 : ℂ) 1) := by
    intro j z hz
    have hzR : z ∈ ball (0 : ℂ) R := hsub1 hz
    have hφj_d : DifferentiableAt ℝ (koszulPhiH f j) z :=
      ((hφ_cd j).differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hzR)
    have ha_d : ∀ i l : Fin n, DifferentiableAt ℝ (a i l) z := fun i l ↦
      (((hu0_cd i l).differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds hzR)).sub
        (((x i l).differentiableOn_diskFunction.differentiableAt
          (isOpen_ball.mem_nhds hz)).restrictScalars ℝ)
    have ha_bar : ∀ i l : Fin n, wDBar (a i l) z = koszulForm f i l z := fun i l ↦ by
      have hu_d := ((hu0_cd i l).differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds hzR)
      have hx_d := (x i l).differentiableOn_diskFunction.differentiableAt (isOpen_ball.mem_nhds hz)
      rw [show a i l = u0 i l - (x i l).diskFunction from rfl,
        wDBar_sub hu_d (hx_d.restrictScalars ℝ), hu0_bar i l z hzR,
        wDBar_of_differentiableAt hx_d, sub_zero]
    have hterm_d : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun w ↦ (a j k w - a k j w) * f k w) z := fun k _ ↦
      ((ha_d j k).sub (ha_d k j)).mul
        (((hf_hol k).differentiableAt (isOpen_ball.mem_nhds hzR)).restrictScalars ℝ)
    have hsum_d : DifferentiableAt ℝ (fun w ↦ ∑ k : Fin n, (a j k w - a k j w) * f k w) z :=
      DifferentiableAt.fun_sum hterm_d
    have hgR : DifferentiableAt ℝ (g j) z := hφj_d.add hsum_d
    have hbar0 : wDBar (g j) z = 0 := by
      rw [show g j = koszulPhiH f j + fun w ↦ ∑ k : Fin n, (a j k w - a k j w) * f k w from rfl,
        wDBar_add hφj_d hsum_d, wDBar_sum Finset.univ hterm_d]
      have hts : ∀ k : Fin n, wDBar (fun w ↦ (a j k w - a k j w) * f k w) z =
          koszulPhiH f j z * (wDBar (koszulPhiH f k) z * f k z) -
            wDBar (koszulPhiH f j) z * (f k z * koszulPhiH f k z) := fun k ↦ by
        have hfk := (hf_hol k).differentiableAt (isOpen_ball.mem_nhds hzR)
        have hsub_d : DifferentiableAt ℝ (fun w ↦ a j k w - a k j w) z := (ha_d j k).sub (ha_d k j)
        rw [wDBar_mul hsub_d (hfk.restrictScalars ℝ),
          wDBar_of_differentiableAt hfk, mul_zero, zero_add,
          show (fun w ↦ a j k w - a k j w) = a j k - a k j from rfl,
          wDBar_sub (ha_d j k) (ha_d k j), ha_bar j k, ha_bar k j, koszulForm_def, koszulForm_def]
        ring
      simp_rw [hts, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_dbar_zero z hzR,
        hsum_one z hzR]
      ring
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hgR).mpr
      hbar0).differentiableWithinAt
  -- 2. Bezout identity `∑ j, f j z * g j z = 1`.
  have hg_sum : ∀ z ∈ ball (0 : ℂ) 1, ∑ j : Fin n, f j z * g j z = 1 := by
    intro z hz
    have hanti : ∑ j : Fin n, ∑ k : Fin n, f j z * ((a j k z - a k j z) * f k z) = 0 := by
      have hswap : ∑ j : Fin n, ∑ k : Fin n, f j z * ((a j k z - a k j z) * f k z) =
          -(∑ j : Fin n, ∑ k : Fin n, f j z * ((a j k z - a k j z) * f k z)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 :
          (2 : ℂ) * (∑ j : Fin n, ∑ k : Fin n, f j z * ((a j k z - a k j z) * f k z)) = 0 := by
        linear_combination hswap
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    simp_rw [g, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum_one z (hsub1 hz), hanti, add_zero]
  -- 3. Uniform norm bound via `holomorphic_norm_le_of_l2_boundary`.
  have hg_le : ∀ j, ∀ z ∈ ball (0 : ℂ) 1, ‖g j z‖ ≤ δ⁻¹ + 2 * (n : ℝ) * M := by
    intro j
    let g_bdry : UnitAddCircle → ℂ := fun s ↦
      koszulPhiH f j (AddCircle.toCircle s) +
        ∑ k : Fin n, (ϕ j k s - ϕ k j s) * f k (AddCircle.toCircle s)
    have hfk_cont : ∀ k, Continuous (fun s : UnitAddCircle ↦ f k (AddCircle.toCircle s)) :=
      fun k ↦ (hf_hol k).continuousOn.comp_continuous
        (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun s ↦ by
          rw [mem_ball_zero_iff]; simp [hR]
    have hφj_cont : Continuous (fun s : UnitAddCircle ↦ koszulPhiH f j (AddCircle.toCircle s)) :=
      (hφ_cd j).continuousOn.comp_continuous
        (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun s ↦ by
          rw [mem_ball_zero_iff]; simp [hR]
    have hmem_bdry : MemLp g_bdry 2 μ := by
      refine (continuous_memLp_haar hφj_cont 2).add (memLp_finsetSum Finset.univ fun k _ ↦ ?_)
      exact memLp_mul_continuous_haar ((Lp.memLp (ϕ j k)).sub (Lp.memLp (ϕ k j))) (hfk_cont k)
    have hae_bdry : ∀ᵐ s ∂μ, ‖g_bdry s‖ ≤ δ⁻¹ + 2 * (n : ℝ) * M := by
      have hall_ϕ : ∀ᵐ s ∂μ, ∀ k : Fin n, ‖ϕ j k s‖ ≤ M ∧ ‖ϕ k j s‖ ≤ M :=
        ae_all_iff.mpr fun k ↦ (hϕ_ae j k).and (hϕ_ae k j)
      filter_upwards [hall_ϕ] with s hs
      have hmem_s : (AddCircle.toCircle s : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff]; simp [hR]
      calc ‖g_bdry s‖
          ≤ ‖koszulPhiH f j (AddCircle.toCircle s)‖ +
              ∑ k : Fin n, ‖(ϕ j k s - ϕ k j s) * f k (AddCircle.toCircle s)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ δ⁻¹ + ∑ _k : Fin n, (2 * M) := by
            refine add_le_add (hnorm_φ j _ hmem_s) (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [norm_mul]
            have hsub_le : ‖ϕ j k s - ϕ k j s‖ ≤ 2 * M := by
              have := (norm_sub_le (ϕ j k s) (ϕ k j s)).trans (add_le_add (hs k).1 (hs k).2)
              linarith
            exact (mul_le_mul_of_nonneg_left (hf_le k _ hmem_s) (norm_nonneg _)).trans
              (by simpa using hsub_le)
        _ = δ⁻¹ + 2 * (n : ℝ) * M := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    -- Prove `L²` convergence of `g j (r * toCircle ·) - g_bdry → 0`.
    have ha_cont : ∀ i l : Fin n, ContinuousOn (a i l) (ball (0 : ℂ) 1) := fun i l ↦
      ((hu0_cd i l).continuousOn.mono hsub1).sub (x i l).differentiableOn_diskFunction.continuousOn
    have ha_lim : ∀ i l : Fin n,
        Tendsto (fun r : ℝ ↦
            eLpNorm (fun s : UnitAddCircle ↦
              a i l ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - ϕ i l s) 2 μ)
          (𝓝[<] 1) (𝓝 0) :=
      fun i l ↦ tendsto_eLpNorm_sub_hardy hR (hu0_cd i l).continuousOn (x i l) (ϕ i l) (hx_ae i l)
    have hterm_lim : ∀ k : Fin n,
        Tendsto (fun r : ℝ ↦
            eLpNorm (fun s : UnitAddCircle ↦
              (a j k ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
                a k j ((r : ℂ) * (AddCircle.toCircle s : ℂ))) *
                f k ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
              (ϕ j k s - ϕ k j s) * f k (AddCircle.toCircle s)) 2 μ)
          (𝓝[<] 1) (𝓝 0) := fun k ↦
      tendsto_eLpNorm_koszul_prod hR hM (ha_cont j k) (ha_cont k j) (hf_hol k).continuousOn
        (hf_le k) (hϕ_ae j k) (hϕ_ae k j) (ha_lim j k) (ha_lim k j)
    have hg_lim : Tendsto (fun r : ℝ ↦
          eLpNorm (fun s : UnitAddCircle ↦
            g j ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - g_bdry s) 2 μ)
        (𝓝[<] 1) (𝓝 0) := by
      have hφ_lim := tendsto_eLpNorm_zero_of_continuousOn_ball hR (hφ_cd j).continuousOn
      have hsum_lim : Tendsto (fun r : ℝ ↦
            ∑ k : Fin n, eLpNorm (fun s : UnitAddCircle ↦
              (a j k ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
                a k j ((r : ℂ) * (AddCircle.toCircle s : ℂ))) *
                f k ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
              (ϕ j k s - ϕ k j s) * f k (AddCircle.toCircle s)) 2 μ)
          (𝓝[<] 1) (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun k _ ↦ hterm_lim k
      have htop_lim : Tendsto (fun r : ℝ ↦
            eLpNorm (fun s : UnitAddCircle ↦
              koszulPhiH f j ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
                koszulPhiH f j (AddCircle.toCircle s)) 2 μ +
            ∑ k : Fin n, eLpNorm (fun s : UnitAddCircle ↦
              (a j k ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
                a k j ((r : ℂ) * (AddCircle.toCircle s : ℂ))) *
                f k ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
              (ϕ j k s - ϕ k j s) * f k (AddCircle.toCircle s)) 2 μ) (𝓝[<] 1) (𝓝 0) := by
        simpa using hφ_lim.add hsum_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_lim
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
      let T : Fin n → UnitAddCircle → ℂ := fun k s ↦
        (a j k ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
          a k j ((r : ℂ) * (AddCircle.toCircle s : ℂ))) *
          f k ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
        (ϕ j k s - ϕ k j s) * f k (AddCircle.toCircle s)
      have hdiff_eq : (fun s : UnitAddCircle ↦
            g j ((r : ℂ) * (AddCircle.toCircle s : ℂ)) - g_bdry s) =
          (fun s ↦ koszulPhiH f j ((r : ℂ) * (AddCircle.toCircle s : ℂ)) -
              koszulPhiH f j (AddCircle.toCircle s)) + ∑ k : Fin n, T k := by
        ext s; dsimp only [g, g_bdry, T, Pi.add_apply]
        rw [Finset.sum_apply, Finset.sum_sub_distrib]; ring
      rw [hdiff_eq]
      exact (eLpNorm_add_le (by norm_num)).trans
        (add_le_add le_rfl (eLpNorm_sum_le (s := Finset.univ) (f := T) (by norm_num)))
    exact holomorphic_norm_le_of_l2_boundary (hg_hol j) hmem_bdry hae_bdry hg_lim
  exact ⟨g, hg_hol, hg_le, hg_sum⟩

end HahnBanachAndSmoothCorona

/-! ### Montel normal-family limit and (under standard Lean axioms) Carleson corona theorem -/

section MontelLimitAndCoronaTheorem
/-- standard Lean axioms Carleson corona theorem on the open unit disc $B(0, 1)$, proved via
Tom Wolff's
$\bar{\partial}$ method (`smooth_corona_ball`) and Montel's normal-family compactness theorem
(`TauCeti.montel`). -/
theorem carleson_corona_ball_pure {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn (Metric.ball (0 : ℂ) 1) δ f →
        HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) C f := by
  let M : ℝ := 4 * (n : ℝ) * (6 * δ⁻¹ ^ 4) + 4 * Real.sqrt n * (2 * δ⁻¹ ^ 3)
  let C : ℝ := δ⁻¹ + 2 * (n : ℝ) * M
  have hC0 : 0 ≤ C := by dsimp only [C, M]; positivity
  refine ⟨C, hC0, fun f hf ↦ ?_⟩
  rcases hf with ⟨_, _, hf_bh, hf_le, hf_low⟩
  have hf_hol : ∀ j : Fin n, DifferentiableOn ℂ (f j) (ball (0 : ℂ) 1) :=
    fun j ↦ (hf_bh j).1
  -- Dilate `f` to `f_m(z) = f(r_m z)` with `r_m = 1 - (m + 2)⁻¹ → 1⁻`.
  let r : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by
    dsimp only [r]
    have h2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hinv : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
    linarith
  have hr_lt1 : ∀ m : ℕ, r m < 1 := fun m ↦ by
    dsimp only [r]
    have : 0 < ((m : ℝ) + 2)⁻¹ := by positivity
    linarith
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub h0
  have hsol_m : ∀ m : ℕ,
      ∃ g : Fin n → ℂ → ℂ,
        (∀ j, DifferentiableOn ℂ (g j) (ball (0 : ℂ) 1)) ∧
        (∀ j, ∀ z ∈ ball (0 : ℂ) 1, ‖g j z‖ ≤ C) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ∑ j : Fin n, f j ((r m : ℂ) * z) * g j z = 1) := by
    intro m
    have hR : 1 < (r m)⁻¹ := one_lt_inv_iff₀.mpr ⟨hr_pos m, hr_lt1 m⟩
    have hmap : MapsTo (fun z : ℂ ↦ (r m : ℂ) * z) (ball (0 : ℂ) (r m)⁻¹) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos m)]
      calc r m * ‖z‖ < r m * (r m)⁻¹ := mul_lt_mul_of_pos_left hz (hr_pos m)
        _ = 1 := mul_inv_cancel₀ (hr_pos m).ne'
    have hfm_hol : ∀ l, DifferentiableOn ℂ (fun z ↦ f l ((r m : ℂ) * z)) (ball (0 : ℂ) (r m)⁻¹) :=
      fun l ↦ (hf_hol l).comp ((differentiable_const _).mul differentiable_id).differentiableOn hmap
    have hfm_le : ∀ l, ∀ z ∈ ball (0 : ℂ) (r m)⁻¹, ‖f l ((r m : ℂ) * z)‖ ≤ 1 :=
      fun l z hz ↦ hf_le l _ (hmap hz)
    have hfm_low : ∀ z ∈ ball (0 : ℂ) (r m)⁻¹, ∃ l : Fin n, δ ≤ ‖f l ((r m : ℂ) * z)‖ :=
      fun z hz ↦ hf_low _ (hmap hz)
    exact smooth_corona_ball hn hδ hR hfm_hol hfm_le hfm_low
  choose gm hgm_hol hgm_le hgm_sum using hsol_m
  -- Apply Montel's theorem to the `Fin n → ℂ`-valued family `F m z j := gm m j z`.
  let F : ℕ → ℂ → (Fin n → ℂ) := fun m z j ↦ gm m j z
  have hF_hol : ∀ m : ℕ, DifferentiableOn ℂ (F m) (ball (0 : ℂ) 1) :=
    fun m ↦ differentiableOn_pi.mpr (hgm_hol m)
  have hF_lb : TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := C) fun m z hz ↦
      (pi_norm_le_iff_of_nonneg hC0).mpr fun j ↦ hgm_le m j z hz
  obtain ⟨φ, G, hφ_mono, hG_hol, hG_lim⟩ := TauCeti.montel isOpen_ball hF_hol hF_lb
  let g : Fin n → ℂ → ℂ := fun j z ↦ G z j
  have hg_hol : ∀ j : Fin n, DifferentiableOn ℂ (g j) (ball (0 : ℂ) 1) :=
    differentiableOn_pi.mp hG_hol
  have hg_le : ∀ j : Fin n, ∀ z ∈ ball (0 : ℂ) 1, ‖g j z‖ ≤ C := by
    intro j z hz
    have hpt : Tendsto (fun m ↦ gm (φ m) j z) atTop (𝓝 (g j z)) :=
      (continuous_apply j).continuousAt.tendsto.comp (hG_lim.tendsto_at hz)
    exact le_of_tendsto hpt.norm (Eventually.of_forall fun m ↦ hgm_le (φ m) j z hz)
  have hg_sum : ∀ z ∈ ball (0 : ℂ) 1, ∑ j : Fin n, f j z * g j z = 1 := by
    intro z hz
    have hr_sub : Tendsto (fun m ↦ (r (φ m) : ℂ) * z) atTop (𝓝 z) := by
      have h1 := (Complex.continuous_ofReal.tendsto 1).comp (hr_lim.comp hφ_mono.tendsto_atTop)
      simpa using h1.mul tendsto_const_nhds
    have hprod_lim : ∀ j : Fin n,
        Tendsto (fun m ↦ f j ((r (φ m) : ℂ) * z) * gm (φ m) j z) atTop (𝓝 (f j z * g j z)) := by
      intro j
      have hf_at : ContinuousAt (f j) z :=
        ((hf_hol j).differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
      have hfj : Tendsto (fun m ↦ f j ((r (φ m) : ℂ) * z)) atTop (𝓝 (f j z)) :=
        hf_at.tendsto.comp hr_sub
      have hgj : Tendsto (fun m ↦ gm (φ m) j z) atTop (𝓝 (g j z)) :=
        (continuous_apply j).continuousAt.tendsto.comp (hG_lim.tendsto_at hz)
      exact hfj.mul hgj
    have hsum_lim :
        Tendsto (fun m ↦ ∑ j : Fin n, f j ((r (φ m) : ℂ) * z) * gm (φ m) j z)
          atTop (𝓝 (∑ j : Fin n, f j z * g j z)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ hprod_lim j
    have hconst : (fun m ↦ ∑ j : Fin n, f j ((r (φ m) : ℂ) * z) * gm (φ m) j z) = fun _ ↦ 1 :=
      funext fun m ↦ hgm_sum (φ m) z hz
    rw [hconst] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  exact ⟨hC0, g, fun j ↦ ⟨hg_hol j, C, hC0, hg_le j⟩, hg_le, hg_sum⟩

/-- Under standard Lean axioms, weak-$*$ density of point-evaluation characters `evalCharacter` in
the Gelfand maximal ideal space `characterSpace ℂ (HInftyBanachAlg (Metric.ball (0 : ℂ) 1))`. -/
theorem denseRange_evalCharacter_ball_pure :
    DenseRange (evalCharacter (Ω := Metric.ball (0 : ℂ) 1)) := by
  refine (denseRange_eval_iff_corona_bezout _).mpr fun n hn F δ hδ hlow ↦ ?_
  have hlow_ext : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∃ j : Fin n, δ ≤ ‖bcfZeroExtend (F j).1 z‖ := fun z hz ↦ by
    rcases hlow ⟨z, hz⟩ with ⟨j, hj⟩
    exact ⟨j, by rwa [bcfZeroExtend_of_mem (F j).1 hz]⟩
  obtain ⟨g, hg_hol, hg_sum⟩ :=
    exists_bezout_of_forall_isCoronaTupleOn hn hδ
      (fun j ↦ isBoundedHolomorphicOn_bcfZeroExtend (F j)) hlow_ext
      fun δ' hδ' f' hf' ↦ by
        obtain ⟨C, _, hsol⟩ := carleson_corona_ball_pure hn hδ'
        exact ⟨C, hsol f' hf'⟩
  refine ⟨fun j ↦ toHInftyBanachAlg (hg_hol j), Subtype.ext ?_⟩
  ext z
  have hsum := hg_sum z.1 z.2
  simp only [bcfZeroExtend_of_mem _ z.2] at hsum
  simpa [AddSubmonoidClass.coe_finsetSum] using hsum

end MontelLimitAndCoronaTheorem

end Complex
