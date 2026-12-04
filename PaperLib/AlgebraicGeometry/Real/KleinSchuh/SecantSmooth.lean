module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.SecantSpecial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Secant 1-Form Local Analysis at Smooth Points off `L₀`

This module analyzes the continuous secant 1-form `s₂` on `C.Normalization` at smooth points off
the reference line `L₀ = {X₁ = 0}`:

* smooth real points off `L₀` (`secantOneForm_at_smooth_real_off_L0`): `s₂` vanishes iff the point
  is a real inflection point (`pR ∈ realFlexSet C.F`), where the zero is isolated of index `+1`;
* smooth non-real points off `L₀` (`secantOneForm_at_smooth_nonreal_off_L0`): every zero has its
  real secant line in `nonSplitBitangentSet C.F`, and the zero is isolated of index `+1`.
-/

public section

open scoped Topology ComplexConjugate Matrix LinearAlgebra.Projectivization Manifold
open Filter Metric Set MvPolynomial

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### Fréchet-derivative local index helpers -/

private theorem localIndex_and_isolated_of_conjAddTwoId {C : NodalPlaneCurve}
    (s : ContinuousOneForm C.Normalization) {y : C.Normalization} (L : C.LocalImmersion y)
    {a : ℂ} (ha : a ≠ 0)
    (h0 : s.repr L.φ (L.φ.1.symm 0) = 0)
    (hfd : HasFDerivAt (fun z ↦ s.repr L.φ (L.φ.1.symm z)) (a • conjAddTwoId) 0) :
    s.localIndex y = 1 ∧ ∀ᶠ x in 𝓝 y, s.toSection x = 0 → x = y := by
  let c : ℂ := 2 * a
  have hc_ne : c ≠ 0 := mul_ne_zero two_ne_zero ha
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfd).bound
    (half_pos (norm_pos_iff.mpr ha))
  have hlt : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ‖s.repr L.φ (L.φ.1.symm z) - c * z ^ 1‖ < ‖c‖ * ‖z‖ ^ 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hlo] with z hz hz_ne
    have hbd : ‖s.repr L.φ (L.φ.1.symm z) - a * (conj z + 2 * z)‖ ≤ ‖a‖ / 2 * ‖z‖ := by
      simpa [zero_add, h0, sub_zero, smul_apply, conjAddTwoId_apply, smul_eq_mul] using hz
    have hsplit : s.repr L.φ (L.φ.1.symm z) - c * z ^ 1 =
        (s.repr L.φ (L.φ.1.symm z) - a * (conj z + 2 * z)) + a * conj z := by
      simp only [c, pow_one]; ring
    have htri : ‖s.repr L.φ (L.φ.1.symm z) - c * z ^ 1‖ ≤
        ‖s.repr L.φ (L.φ.1.symm z) - a * (conj z + 2 * z)‖ + ‖a‖ * ‖z‖ := by
      rw [hsplit]
      calc ‖(s.repr L.φ (L.φ.1.symm z) - a * (conj z + 2 * z)) + a * conj z‖
          ≤ ‖s.repr L.φ (L.φ.1.symm z) - a * (conj z + 2 * z)‖ + ‖a * conj z‖ := norm_add_le _ _
        _ = ‖s.repr L.φ (L.φ.1.symm z) - a * (conj z + 2 * z)‖ + ‖a‖ * ‖z‖ := by
            rw [norm_mul, Complex.norm_conj]
    have hc_norm : ‖c‖ = 2 * ‖a‖ := by simp [c]
    have hprod_pos : 0 < ‖a‖ * ‖z‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hz_ne)
    rw [pow_one] at htri ⊢
    rw [pow_one, hc_norm]
    linarith
  have hind : s.localIndex y = 1 := by
    simpa using localIndex_eq_pow_of_eventually_lt s L.φ L.hy L.hφy hc_ne (k := 1) le_rfl hlt
  have hisol : ∀ᶠ x in 𝓝 y, s.toSection x = 0 → x = y := by
    refine isolated_zero_of_eventually_ne s L ?_
    filter_upwards [hlt] with z hz h0'
    simp only [h0', zero_sub, norm_neg, pow_one, norm_mul] at hz
    exact lt_irrefl _ hz
  exact ⟨hind, hisol⟩

private theorem localIndex_and_isolated_of_smul_id {C : NodalPlaneCurve}
    (s : ContinuousOneForm C.Normalization) {y : C.Normalization} (L : C.LocalImmersion y)
    {c : ℂ} (hc : c ≠ 0)
    (h0 : s.repr L.φ (L.φ.1.symm 0) = 0)
    (hfd : HasFDerivAt (fun z ↦ s.repr L.φ (L.φ.1.symm z))
      (c • ContinuousLinearMap.id ℝ ℂ) 0) :
    s.localIndex y = 1 ∧ ∀ᶠ x in 𝓝 y, s.toSection x = 0 → x = y := by
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfd).bound
    (half_pos (norm_pos_iff.mpr hc))
  have hlt : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ‖s.repr L.φ (L.φ.1.symm z) - c * z ^ 1‖ < ‖c‖ * ‖z‖ ^ 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hlo] with z hz hz_ne
    have hbd : ‖s.repr L.φ (L.φ.1.symm z) - c * z‖ ≤ ‖c‖ / 2 * ‖z‖ := by
      simpa [zero_add, h0, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using hz
    rw [pow_one, pow_one]
    have hprod_pos : 0 < ‖c‖ * ‖z‖ := mul_pos (norm_pos_iff.mpr hc) (norm_pos_iff.mpr hz_ne)
    linarith
  have hind : s.localIndex y = 1 := by
    simpa using localIndex_eq_pow_of_eventually_lt s L.φ L.hy L.hφy hc (k := 1) le_rfl hlt
  have hisol : ∀ᶠ x in 𝓝 y, s.toSection x = 0 → x = y := by
    refine isolated_zero_of_eventually_ne s L ?_
    filter_upwards [hlt] with z hz h0'
    simp only [h0', zero_sub, norm_neg, pow_one, norm_mul] at hz
    exact lt_irrefl _ hz
  exact ⟨hind, hisol⟩

/-! ### Polynomial root multiplicity helpers -/

theorem two_le_rootMultiplicity_of_eval_deriv {P : Polynomial ℂ} (hP : P ≠ 0) {z : ℂ}
    (h0 : P.eval z = 0) (h1 : P.derivative.eval z = 0) :
    2 ≤ P.rootMultiplicity z := by
  rw [Polynomial.le_rootMultiplicity_iff hP]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hQ0 : Q.eval z = 0 := by
    have hd := congrArg (fun f : Polynomial ℂ ↦ f.derivative.eval z) hQ
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
      h1] at hd
    exact hd.symm
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
  exact ⟨R, by rw [hQ, hR]; ring⟩

private theorem three_le_rootMultiplicity_of_eval_deriv2 {P : Polynomial ℂ} (hP : P ≠ 0) {z : ℂ}
    (h0 : P.eval z = 0) (h1 : P.derivative.eval z = 0)
    (h2 : P.derivative.derivative.eval z = 0) :
    3 ≤ P.rootMultiplicity z := by
  rw [Polynomial.le_rootMultiplicity_iff hP]
  have hdvd2 : (Polynomial.X - Polynomial.C z) ^ 2 ∣ P :=
    (Polynomial.le_rootMultiplicity_iff hP).mp (two_le_rootMultiplicity_of_eval_deriv hP h0 h1)
  obtain ⟨R, hR⟩ := hdvd2
  have hR0 : R.eval z = 0 := by
    have hder1 : P.derivative =
        2 * (Polynomial.X - Polynomial.C z) * R +
          (Polynomial.X - Polynomial.C z) ^ 2 * R.derivative := by
      rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C]
      simp only [Nat.cast_ofNat, Polynomial.C_ofNat, Nat.add_one_sub_one, pow_one, sub_zero,
        mul_one]
    have hder2 : P.derivative.derivative =
        2 * R + 4 * (Polynomial.X - Polynomial.C z) * R.derivative +
          (Polynomial.X - Polynomial.C z) ^ 2 * R.derivative.derivative := by
      rw [hder1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C]
      simp only [Polynomial.derivative_ofNat, zero_mul, sub_zero, zero_add, mul_one,
        Nat.cast_ofNat, Polynomial.C_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hev := congrArg (Polynomial.eval z) hder2
    simp only [h2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, sub_self,
      mul_zero, zero_mul, zero_pow two_ne_zero, add_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left two_ne_zero
  obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hR0
  exact ⟨S, by rw [hR, hS]; ring⟩

theorem eval_and_deriv_of_two_le_rootMultiplicity {P : Polynomial ℂ} {z : ℂ}
    (hmult : 2 ≤ P.rootMultiplicity z) :
    P.eval z = 0 ∧ P.derivative.eval z = 0 := by
  have hdvd : (Polynomial.X - Polynomial.C z) ^ 2 ∣ P :=
    (pow_dvd_pow _ hmult).trans (Polynomial.pow_rootMultiplicity_dvd P z)
  obtain ⟨R, hR⟩ := hdvd
  constructor
  · rw [hR]; simp
  · have hder : P.derivative =
        2 * (Polynomial.X - Polynomial.C z) * R +
          (Polynomial.X - Polynomial.C z) ^ 2 * R.derivative := by
      rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C]
      simp only [Nat.cast_ofNat, Polynomial.C_ofNat, Nat.add_one_sub_one, pow_one, sub_zero,
        mul_one]
    rw [hder]; simp

theorem rootMultiplicity_conj_map_real {P : Polynomial ℝ} (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).rootMultiplicity (conj z) =
      (P.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  have hmap : Polynomial.map (starRingEnd ℂ) (P.map (algebraMap ℝ ℂ)) =
      P.map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]; congr 1; ext r; simp
  have h := Polynomial.eq_rootMultiplicity_map (p := P.map (algebraMap ℝ ℂ))
    (f := starRingEnd ℂ) (RingHom.injective (starRingEnd ℂ)) z
  simpa only [hmap] using h.symm

/-! ### Smooth real points off `L₀` (real inflections) -/

/-- At a smooth real point `y = incl q` off `L₀`, `s₂` vanishes iff `pR ∈ realFlexSet C.F`, in
which case the zero is isolated of index `+1`. -/
theorem secantOneForm_at_smooth_real_off_L0 {C : NodalPlaneCurve}
    (hflex_simple : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      eval v C.F = 0 → ¬ IsSingularPoint C.F v →
        eval v (firstPolar w C.F) = 0 → hessianQuad C.F v w = 0 → cubicDirDeriv C.F v w ≠ 0)
    (Q : GenericSecantFrame C (secantAvoidSet C))
    {s₂ : ContinuousOneForm C.Normalization}
    (hs₂_shift : ∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
        L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
          s₂.repr L.φ (L.φ.1.symm z) = secantVal C Q (L.φ.1.symm z) L')
    (q : C.SmoothLocus) {pR : ℙ ℝ (Fin 3 → ℝ)} (hq_real : q.1 = Projectivization.embedReal pR)
    (L_in : C.LocalImmersion (TauCeti.PunctureFilling.incl C.branchMap q))
    (hw1_in_ne : secantLift Q L_in.γ 0 1 ≠ 0) :
    (s₂.toSection (TauCeti.PunctureFilling.incl C.branchMap q) = 0 ↔
      pR ∈ _root_.AlgebraicGeometry.realFlexSet C.F) ∧
    (pR ∈ _root_.AlgebraicGeometry.realFlexSet C.F →
      s₂.localIndex (TauCeti.PunctureFilling.incl C.branchMap q) = 1 ∧
      ∀ᶠ x in 𝓝 (TauCeti.PunctureFilling.incl C.branchMap q),
        s₂.toSection x = 0 → x = TauCeti.PunctureFilling.incl C.branchMap q) := by
  let y₀ : C.Normalization := TauCeti.PunctureFilling.incl C.branchMap q
  obtain ⟨L₀, hconj₀⟩ := C.exists_realLocalImmersion_smooth hq_real
  let w := secantLift Q L₀.γ
  obtain ⟨hw_an, hw0_ne, _, hw_li⟩ := secantLift_props Q L₀
  have hw1_ne : w 0 1 ≠ 0 := by
    obtain ⟨lam, _, _, _, hlam_ne, hw_rel, _, _⟩ := immersion_jet_change Q L_in L₀
    change secantLift Q L₀.γ 0 1 ≠ 0
    rw [hw_rel]; simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hlam_ne hw1_in_ne
  have hniso_y : ¬ ∃ pR' ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
      C.resolve y₀ = Projectivization.embedReal pR' := by
    rintro ⟨pR', hpR', hres⟩
    rw [C.resolve_incl] at hres
    induction pR' using Projectivization.ind with | h v hv =>
    exact q.2.2 (hres ▸
      _root_.AlgebraicGeometry.embedReal_mem_projComplexSingularSet_of_isSingularPoint
        C.hF hv ((_root_.AlgebraicGeometry.mem_isolatedRealNodeSet_mk C.hF v hv).mp hpR').1)
  obtain ⟨H, hH_cont, hH0, hH_ev, hH_fd⟩ := secantVal_realSymmetric_local Q L₀ hconj₀ hniso_y
  have hdamp0_pos : 0 < acnodeDamping (acnodePts C Q) (w 0) :=
    lt_of_le_of_ne (acnodeDamping_nonneg _ _)
      (Ne.symm (mt (acnodeDamping_eq_zero_iff_isolated Q L₀).mp hniso_y))
  let P : ℂ → ℂ := fun z ↦ (acnodeDamping (acnodePts C Q) (w z) : ℂ) * conj (w z 1)
  have hP_cont : ContinuousAt P 0 :=
    (Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_acnodeDamping (acnodePts C Q) (acnodePts_ne_zero C Q)
        (fun k ↦ (hw_an k).continuousAt) hw0_ne)).mul
      (Complex.continuous_conj.continuousAt.comp (hw_an 1).continuousAt)
  have hP0_ne : P 0 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hdamp0_pos.ne') ((map_ne_zero _).mpr hw1_ne)
  have hrepr_ev : ∀ᶠ z in 𝓝 (0 : ℂ), s₂.repr L₀.φ (L₀.φ.1.symm z) = P z * H z := by
    filter_upwards [L₀.eventually_shift, hs₂_shift y₀ L₀, hH_ev] with z ⟨L', hφ, hγ, _⟩ h1 h2
    rw [h1 L' hφ hγ, h2 L' hφ hγ]
    dsimp only [P, w]; ring
  have hpt0 : L₀.φ.1.symm 0 = y₀ := by rw [← L₀.hφy, L₀.φ.1.left_inv L₀.hy]
  have hrepr0 : s₂.repr L₀.φ y₀ = P 0 * H 0 := by
    have h := hrepr_ev.self_of_nhds
    rwa [hpt0] at h
  have hdet_inv : Q.QC⁻¹.1.det ≠ 0 := by
    have h1 : Q.QC⁻¹.1.det * Q.QC.1.det = 1 := by
      rw [← Matrix.det_mul, show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul, Matrix.det_one]
    exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  have hden0_ne : (normSq3 (wedge3 (w 0) (deriv w 0)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (normSq3_pos ((wedge3_ne_zero_iff_linearIndependent _ _).mpr hw_li)).ne'
  have hzero_iff_det :
      s₂.toSection y₀ = 0 ↔ det3C (L₀.γ 0) (deriv L₀.γ 0) (deriv (deriv L₀.γ) 0) = 0 := by
    rw [s₂.toSection_eq_zero_iff L₀.φ L₀.hy, hrepr0, mul_eq_zero, or_iff_right hP0_ne, hH0,
      div_eq_zero_iff, or_iff_left hden0_ne, mul_eq_zero,
      or_iff_right (neg_ne_zero.mpr Complex.I_ne_zero)]
    rw [secantLift_deriv_eq Q L₀.hγ_anal, secantLift_deriv2_eq Q L₀.hγ_anal,
      secantLift_apply Q L₀.γ 0, det3C_mulVec_eq, mul_eq_zero, or_iff_right hdet_inv]
  have hzero_ev : ∀ᶠ z in 𝓝 (0 : ℂ), eval (L₀.γ z) C.FC = 0 := by
    filter_upwards [L₀.hγ_ev] with z ⟨_, hne, hres⟩
    exact (C.mem_complexCurveSet_mk (L₀.γ z) hne).mp
      (hres ▸ C.resolve_mem_complexCurveSet _)
  have ⟨h1, h2, h3⟩ := curve_deriv_identities L₀.hγ_anal hzero_ev
  have hF0 : eval (L₀.γ 0) C.FC = 0 := hzero_ev.self_of_nhds
  have hp0 : eval (L₀.γ 0) (firstPolar (L₀.γ 0) C.FC) = 0 := by
    rw [eval_firstPolar_self C.hFC, hF0, smul_zero]
  have hp_comb : ∀ a b : ℂ,
      eval (L₀.γ 0) (firstPolar (a • L₀.γ 0 + b • deriv L₀.γ 0) C.FC) = 0 := fun a b ↦ by
    simp only [eval_firstPolar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i : Fin 3, L₀.γ 0 i * eval (L₀.γ 0) (pderiv i C.FC) = 0 by
          simpa [eval_firstPolar] using hp0,
      show ∑ i : Fin 3, deriv L₀.γ 0 i * eval (L₀.γ 0) (pderiv i C.FC) = 0 by
          simpa [eval_firstPolar] using h1,
      mul_zero, mul_zero, add_zero]
  let vR : Fin 3 → ℝ := fun k ↦ (L₀.γ 0 k).re
  let wR : Fin 3 → ℝ := fun k ↦ (deriv L₀.γ 0 k).re
  have hv_eq : Complex.ofRealHom ∘ vR = L₀.γ 0 := funext fun k ↦ by
    have hre := (real_val_and_deriv_of_conj_symm (L₀.hγ_anal k).differentiableAt
      (hconj₀.mono fun z hz ↦ hz k)).1
    exact Complex.ext rfl (by simp [vR, hre])
  have hw_eq : Complex.ofRealHom ∘ wR = deriv L₀.γ 0 := funext fun k ↦ by
    have hre := (real_val_and_deriv_of_conj_symm (L₀.hγ_anal k).differentiableAt
      (hconj₀.mono fun z hz ↦ hz k)).2
    rw [← deriv_pi_apply (fun j ↦ (L₀.hγ_anal j).differentiableAt) k] at hre
    exact Complex.ext rfl (by simp [wR, hre])
  have hliR : LinearIndependent ℝ ![vR, wR] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hgC : ∑ j : Fin 2, ((g j : ℝ) : ℂ) • (![L₀.γ 0, deriv L₀.γ 0] j) = 0 := by
      ext k; have hk := congr_fun hg k
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hv_eq, ← hw_eq, Function.comp_apply,
        Complex.ofRealHom_eq_coe] at hk ⊢
      exact_mod_cast hk
    exact Complex.ofReal_eq_zero.mp (Fintype.linearIndependent_iff.mp L₀.hγ_li _ hgC i)
  have hvR_ne : vR ≠ 0 := fun h0 ↦ L₀.hγ0_ne (by rw [← hv_eq, h0]; ext k; simp)
  have hpR_eq : pR = Projectivization.mk ℝ vR hvR_ne := by
    apply Projectivization.embedReal_injective
    rw [← hq_real, ← C.resolve_incl q, ← L₀.hγ0_eq, Projectivization.embedReal_mk]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [hv_eq]⟩
  have hcoe : (algebraMap ℝ ℂ : ℝ →+* ℂ) = Complex.ofRealHom := rfl
  have hv0R : eval vR C.F = 0 := Complex.ofReal_eq_zero.mp (by
    rw [← eval_map_ofReal_comp, ← NodalPlaneCurve.FC_eq, hv_eq]; exact hF0)
  have hnsR : ¬ IsSingularPoint C.F vR := fun hs ↦ q.2.2 (by
    rw [hq_real, hpR_eq]
    exact _root_.AlgebraicGeometry.embedReal_mem_projComplexSingularSet_of_isSingularPoint
      C.hF hvR_ne hs)
  have hpolR : eval vR (firstPolar wR C.F) = 0 := Complex.ofReal_eq_zero.mp (by
    rw [← eval_map_ofReal_comp, map_firstPolar, ← NodalPlaneCurve.FC_eq, hcoe, hv_eq, hw_eq]
    exact h1)
  have hdet_iff_flex :
      det3C (L₀.γ 0) (deriv L₀.γ 0) (deriv (deriv L₀.γ) 0) = 0 ↔
        pR ∈ _root_.AlgebraicGeometry.realFlexSet C.F := by
    constructor
    · intro hdet0
      obtain ⟨α, β, hγ2⟩ := (det3C_eq_zero_iff_mem_span L₀.hγ_li).mp hdet0
      have hhess0 : hessianQuad C.FC (L₀.γ 0) (deriv L₀.γ 0) = 0 := by
        have hp2 : eval (L₀.γ 0) (firstPolar (deriv (deriv L₀.γ) 0) C.FC) = 0 := by
          rw [hγ2]; exact hp_comb α β
        linear_combination h2 - hp2
      rw [hpR_eq, _root_.AlgebraicGeometry.mem_realFlexSet_mk C.hF vR hvR_ne]
      exact ⟨hv0R, hnsR, wR, hliR, hpolR, Complex.ofReal_eq_zero.mp (by
        rw [hessianQuad_def, hessianBilin_def, ← eval_map_ofReal_comp, map_firstPolar,
          map_firstPolar, ← NodalPlaneCurve.FC_eq, hcoe, hv_eq, hw_eq]
        exact hhess0)⟩
    · intro hflex
      rw [hpR_eq, _root_.AlgebraicGeometry.mem_realFlexSet_mk C.hF vR hvR_ne] at hflex
      obtain ⟨_, _, uR, hli_uR, hpol_uR, hhess_uR⟩ := hflex
      let g : Fin 3 → ℂ := fun k ↦ eval (L₀.γ 0) (pderiv k C.FC)
      have hg_ne : g ≠ 0 := fun hg0 ↦ hnsR ⟨hv0R, fun k ↦ by
        have hk : eval (L₀.γ 0) (pderiv k C.FC) = 0 := congr_fun hg0 k
        rw [← hv_eq, NodalPlaneCurve.FC_eq, pderiv_map, eval_map_ofReal_comp] at hk
        exact Complex.ofReal_eq_zero.mp hk⟩
      let uC : Fin 3 → ℂ := Complex.ofRealHom ∘ uR
      have hdot_v : ∑ k : Fin 3, L₀.γ 0 k * g k = 0 := by
        simpa [eval_firstPolar, g] using hp0
      have hdot_d1 : ∑ k : Fin 3, deriv L₀.γ 0 k * g k = 0 := by
        simpa [eval_firstPolar, g] using h1
      have hdot_u : ∑ k : Fin 3, uC k * g k = 0 := by
        have hp : eval (L₀.γ 0) (firstPolar uC C.FC) = 0 := by
          rw [← hv_eq, NodalPlaneCurve.FC_eq]
          change eval (Complex.ofRealHom ∘ vR)
            (firstPolar (algebraMap ℝ ℂ ∘ uR) (MvPolynomial.map (algebraMap ℝ ℂ) C.F)) = 0
          rw [← map_firstPolar, eval_map_ofReal_comp, hpol_uR, Complex.ofReal_zero]
        simpa [eval_firstPolar, g] using hp
      have hdet_u : det3C (L₀.γ 0) (deriv L₀.γ 0) uC = 0 :=
        det3C_eq_zero_of_orthogonal hg_ne hdot_v hdot_d1 hdot_u
      obtain ⟨α, β, huC⟩ := (det3C_eq_zero_iff_mem_span L₀.hγ_li).mp hdet_u
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        rw [hβ0, zero_smul, add_zero, ← hv_eq] at huC
        have hliC : LinearIndependent ℂ ![Complex.ofRealHom ∘ vR, uC] := by
          refine Fintype.linearIndependent_iff.mpr fun f hf m ↦ ?_
          have hre : ∑ j : Fin 2, (f j).re • (![vR, uR] j) = 0 := by
            ext k; simpa [Fin.sum_univ_two, uC] using congrArg Complex.re (congr_fun hf k)
          have him : ∑ j : Fin 2, (f j).im • (![vR, uR] j) = 0 := by
            ext k; simpa [Fin.sum_univ_two, uC] using congrArg Complex.im (congr_fun hf k)
          exact Complex.ext (Fintype.linearIndependent_iff.mp hli_uR _ hre m)
            (Fintype.linearIndependent_iff.mp hli_uR _ him m)
        have hsum : ∑ j : Fin 2, (![α, -1] j) • (![Complex.ofRealHom ∘ vR, uC] j) = 0 := by
          simp [Fin.sum_univ_two, huC]
        exact neg_ne_zero.mpr (one_ne_zero (α := ℂ))
          (by simpa using Fintype.linearIndependent_iff.mp hliC ![α, -1] hsum 1)
      have hhess_uC : hessianQuad C.FC (L₀.γ 0) uC = 0 := by
        rw [← hv_eq, hessianQuad_def, hessianBilin_def, NodalPlaneCurve.FC_eq]
        change eval (Complex.ofRealHom ∘ vR)
          (firstPolar (algebraMap ℝ ℂ ∘ uR)
            (firstPolar (algebraMap ℝ ℂ ∘ uR) (MvPolynomial.map (algebraMap ℝ ℂ) C.F))) = 0
        rw [← map_firstPolar, ← map_firstPolar, eval_map_ofReal_comp]
        change ((hessianQuad C.F vR uR : ℝ) : ℂ) = 0
        rw [hhess_uR, Complex.ofReal_zero]
      have hhess_d1 : hessianQuad C.FC (L₀.γ 0) (deriv L₀.γ 0) = 0 := by
        have hexp : hessianQuad C.FC (L₀.γ 0) (α • L₀.γ 0 + β • deriv L₀.γ 0) =
            α ^ 2 * hessianQuad C.FC (L₀.γ 0) (L₀.γ 0) +
            2 * α * β * hessianBilin C.FC (L₀.γ 0) (L₀.γ 0) (deriv L₀.γ 0) +
            β ^ 2 * hessianQuad C.FC (L₀.γ 0) (deriv L₀.γ 0) := by
          simp only [hessianQuad_def, hessianBilin_eq_sum, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          have hsym : ∑ j : Fin 3, ∑ k : Fin 3,
                deriv L₀.γ 0 j * L₀.γ 0 k * eval (L₀.γ 0) (pderiv j (pderiv k C.FC)) =
              ∑ j : Fin 3, ∑ k : Fin 3,
                L₀.γ 0 j * deriv L₀.γ 0 k * eval (L₀.γ 0) (pderiv j (pderiv k C.FC)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pderiv_comm]; ring
          have hsplit : ∑ j : Fin 3, ∑ k : Fin 3,
                (α * L₀.γ 0 j + β * deriv L₀.γ 0 j) * (α * L₀.γ 0 k + β * deriv L₀.γ 0 k) *
                  eval (L₀.γ 0) (pderiv j (pderiv k C.FC)) =
              α ^ 2 * (∑ j : Fin 3, ∑ k : Fin 3, L₀.γ 0 j * L₀.γ 0 k *
                eval (L₀.γ 0) (pderiv j (pderiv k C.FC))) +
              α * β * (∑ j : Fin 3, ∑ k : Fin 3, L₀.γ 0 j * deriv L₀.γ 0 k *
                eval (L₀.γ 0) (pderiv j (pderiv k C.FC))) +
              α * β * (∑ j : Fin 3, ∑ k : Fin 3, deriv L₀.γ 0 j * L₀.γ 0 k *
                eval (L₀.γ 0) (pderiv j (pderiv k C.FC))) +
              β ^ 2 * (∑ j : Fin 3, ∑ k : Fin 3, deriv L₀.γ 0 j * deriv L₀.γ 0 k *
                eval (L₀.γ 0) (pderiv j (pderiv k C.FC))) := by
            simp_rw [Finset.mul_sum]; simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hsplit, hsym]; ring
        have hvv : hessianQuad C.FC (L₀.γ 0) (L₀.γ 0) = 0 := by
          rw [hessianQuad_def, hessianBilin_self_left C.hFC, eval_firstPolar_self C.hFC, hF0,
            smul_zero, smul_zero]
        have hvd : hessianBilin C.FC (L₀.γ 0) (L₀.γ 0) (deriv L₀.γ 0) = 0 := by
          rw [hessianBilin_self_left C.hFC, h1, smul_zero]
        rw [huC, hexp, hvv, hvd] at hhess_uC
        exact (mul_eq_zero.mp (by linear_combination hhess_uC)).resolve_left (pow_ne_zero 2 hβ_ne)
      have hdot_d2 : ∑ k : Fin 3, deriv (deriv L₀.γ) 0 k * g k = 0 := by
        have hp2 : eval (L₀.γ 0) (firstPolar (deriv (deriv L₀.γ) 0) C.FC) = 0 := by
          linear_combination h2 - hhess_d1
        simpa [eval_firstPolar, g] using hp2
      exact det3C_eq_zero_of_orthogonal hg_ne hdot_v hdot_d1 hdot_d2
  refine ⟨hzero_iff_det.trans hdet_iff_flex, fun hflex ↦ ?_⟩
  have hdetγ0 : det3C (L₀.γ 0) (deriv L₀.γ 0) (deriv (deriv L₀.γ) 0) = 0 := hdet_iff_flex.mpr hflex
  have hdetw0 : det3C (w 0) (deriv w 0) (deriv (deriv w) 0) = 0 := by
    dsimp only [w]
    rw [secantLift_deriv_eq Q L₀.hγ_anal, secantLift_deriv2_eq Q L₀.hγ_anal,
      secantLift_apply Q L₀.γ 0, det3C_mulVec_eq, hdetγ0, mul_zero]
  have hdetγ3_ne : det3C (L₀.γ 0) (deriv L₀.γ 0) (deriv (deriv (deriv L₀.γ)) 0) ≠ 0 := by
    intro hdet3
    obtain ⟨α, β, hγ2⟩ := (det3C_eq_zero_iff_mem_span L₀.hγ_li).mp hdetγ0
    obtain ⟨α', β', hγ3⟩ := (det3C_eq_zero_iff_mem_span L₀.hγ_li).mp hdet3
    have hhess0 : hessianQuad C.FC (L₀.γ 0) (deriv L₀.γ 0) = 0 := by
      have hp2 : eval (L₀.γ 0) (firstPolar (deriv (deriv L₀.γ) 0) C.FC) = 0 := by
        rw [hγ2]; exact hp_comb α β
      linear_combination h2 - hp2
    have hbil0 : hessianBilin C.FC (L₀.γ 0) (deriv L₀.γ 0) (deriv (deriv L₀.γ) 0) = 0 := by
      rw [hγ2]
      have hlin : hessianBilin C.FC (L₀.γ 0) (deriv L₀.γ 0) (α • L₀.γ 0 + β • deriv L₀.γ 0) =
          α * hessianBilin C.FC (L₀.γ 0) (deriv L₀.γ 0) (L₀.γ 0) +
            β * hessianQuad C.FC (L₀.γ 0) (deriv L₀.γ 0) := by
        simp only [hessianQuad_def, hessianBilin_eq_sum, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hlin, hhess0, mul_zero, add_zero, hessianBilin_symm, hessianBilin_self_left C.hFC,
        h1, smul_zero, mul_zero]
    have hcub0 : cubicDirDeriv C.FC (L₀.γ 0) (deriv L₀.γ 0) = 0 := by
      have hp3 : eval (L₀.γ 0) (firstPolar (deriv (deriv (deriv L₀.γ)) 0) C.FC) = 0 := by
        rw [hγ3]; exact hp_comb α' β'
      linear_combination h3 - hp3 - 3 * hbil0
    have hhessR : hessianQuad C.F vR wR = 0 := Complex.ofReal_eq_zero.mp (by
      rw [hessianQuad_def, hessianBilin_def, ← eval_map_ofReal_comp, map_firstPolar,
        map_firstPolar, ← NodalPlaneCurve.FC_eq, hcoe, hv_eq, hw_eq]
      exact hhess0)
    have hcubR : cubicDirDeriv C.F vR wR = 0 := Complex.ofReal_eq_zero.mp (by
      rw [cubicDirDeriv_def, ← eval_map_ofReal_comp, map_firstPolar, map_firstPolar,
        map_firstPolar, ← NodalPlaneCurve.FC_eq, hcoe, hv_eq, hw_eq]
      exact hcub0)
    exact hflex_simple vR wR hliR hv0R hnsR hpolR hhessR hcubR
  have hdetw3_ne : det3C (w 0) (deriv w 0) (deriv (deriv (deriv w)) 0) ≠ 0 := by
    dsimp only [w]
    rw [secantLift_deriv_eq Q L₀.hγ_anal, secantLift_deriv3_eq Q L₀.hγ_anal,
      secantLift_apply Q L₀.γ 0, det3C_mulVec_eq]
    exact mul_ne_zero hdet_inv hdetγ3_ne
  have hH0_zero : H 0 = 0 := by rw [hH0, hdetw0, mul_zero, zero_div]
  let a_H : ℂ := (-Complex.I / 3) * det3C (w 0) (deriv w 0) (deriv (deriv (deriv w)) 0) /
    (normSq3 (wedge3 (w 0) (deriv w 0)) : ℂ)
  have haH_ne : a_H ≠ 0 :=
    div_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))
      hdetw3_ne) hden0_ne
  have hfd_PH : HasFDerivAt (fun z ↦ P z * H z) ((P 0 * a_H) • conjAddTwoId) 0 := by
    simpa only [smul_smul] using hasFDerivAt_mul_of_zero hP_cont hH0_zero (hH_fd hdetw0)
  have hfd_s₂ :
      HasFDerivAt (fun z ↦ s₂.repr L₀.φ (L₀.φ.1.symm z)) ((P 0 * a_H) • conjAddTwoId) 0 :=
    hfd_PH.congr_of_eventuallyEq hrepr_ev
  exact localIndex_and_isolated_of_conjAddTwoId s₂ L₀ (mul_ne_zero hP0_ne haH_ne)
    (by rw [hpt0, hrepr0, hH0_zero, mul_zero]) hfd_s₂

/-! ### Real secant lines and smooth non-real points off `L₀` (non-split bitangents) -/

/-- Cross product in `ℝ³`. -/
def realCross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem realCross_eq (a b : Fin 3 → ℝ) :
    realCross a b =
      ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by
  rw [realCross]

theorem wedge3_self_conj_eq_realCross (v : Fin 3 → ℂ) :
    wedge3 v (fun k ↦ conj (v k)) =
      (-2 * Complex.I) •
        (Complex.ofRealHom ∘ realCross (fun k ↦ (v k).re) (fun k ↦ (v k).im)) := by
  ext k
  fin_cases k <;>
    simp only [wedge3_eq, realCross, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Complex.ofRealHom_eq_coe] <;>
    apply Complex.ext <;> simp <;> ring

theorem realCross_ne_zero_iff_linearIndependent {a b : Fin 3 → ℝ} :
    realCross a b ≠ 0 ↔ LinearIndependent ℝ ![a, b] := by
  have hweq : wedge3 (Complex.ofRealHom ∘ a) (Complex.ofRealHom ∘ b) =
      Complex.ofRealHom ∘ realCross a b := by
    ext k; fin_cases k <;> simp [wedge3_eq, realCross]
  constructor
  · intro hne
    have hw_ne : wedge3 (Complex.ofRealHom ∘ a) (Complex.ofRealHom ∘ b) ≠ 0 := by
      rw [hweq]; intro h0; apply hne; ext k
      exact Complex.ofReal_eq_zero.mp (congr_fun h0 k)
    have hliC := (wedge3_ne_zero_iff_linearIndependent _ _).mp hw_ne
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hgC :
        ∑ j : Fin 2, ((g j : ℝ) : ℂ) • (![Complex.ofRealHom ∘ a, Complex.ofRealHom ∘ b] j) =
          0 := by
      ext k; have hk := congr_fun hg k
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply,
        Complex.ofRealHom_eq_coe] at hk ⊢
      exact_mod_cast hk
    exact Complex.ofReal_eq_zero.mp (Fintype.linearIndependent_iff.mp hliC _ hgC i)
  · intro hli h0
    have hliC : LinearIndependent ℂ ![Complex.ofRealHom ∘ a, Complex.ofRealHom ∘ b] := by
      refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
      have hre : ∑ j : Fin 2, (g j).re • (![a, b] j) = 0 := by
        ext k; simpa [Fin.sum_univ_two] using congrArg Complex.re (congr_fun hg k)
      have him : ∑ j : Fin 2, (g j).im • (![a, b] j) = 0 := by
        ext k; simpa [Fin.sum_univ_two] using congrArg Complex.im (congr_fun hg k)
      exact Complex.ext (Fintype.linearIndependent_iff.mp hli _ hre i)
        (Fintype.linearIndependent_iff.mp hli _ him i)
    have hw_ne := (wedge3_ne_zero_iff_linearIndependent _ _).mpr hliC
    apply hw_ne; rw [hweq, h0]; ext k; simp

theorem realCross_ne_zero_of_not_real {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hnr : Projectivization.mk ℂ v hv ∉ Set.range (Projectivization.embedReal (σ := Fin 3))) :
    realCross (fun k ↦ (v k).re) (fun k ↦ (v k).im) ≠ 0 := by
  intro h0
  apply hnr
  rw [mem_range_embedReal_iff_wedge3_eq_zero hv, wedge3_self_conj_eq_realCross, h0]
  ext k; simp

private theorem realCross_smul_eq (c : ℂ) (v : Fin 3 → ℂ) :
    realCross (fun k ↦ ((c • v) k).re) (fun k ↦ ((c • v) k).im) =
      Complex.normSq c • realCross (fun k ↦ (v k).re) (fun k ↦ (v k).im) := by
  have hw := wedge3_self_conj_eq_realCross (c • v)
  have hw' : wedge3 (c • v) (fun k ↦ conj ((c • v) k)) =
      (Complex.normSq c : ℂ) • wedge3 v (fun k ↦ conj (v k)) := by
    have hconj_smul : (fun k ↦ conj ((c • v) k)) = conj c • (fun k ↦ conj (v k)) := by
      ext k; simp
    rw [hconj_smul, wedge3_smul_left, wedge3_smul_right, smul_smul, Complex.mul_conj]
  rw [hw', wedge3_self_conj_eq_realCross, smul_comm] at hw
  have hsc : (-2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have h1 := smul_right_injective (Fin 3 → ℂ) hsc hw
  ext k
  have hk := congr_fun h1 k
  simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul] at hk
  exact_mod_cast hk.symm

private theorem exists_rep_complex (p : ℙ ℂ (Fin 3 → ℂ)) :
    ∃ (v : Fin 3 → ℂ) (hv : v ≠ 0), p = Projectivization.mk ℂ v hv := by
  induction p using Projectivization.ind with | h v hv => exact ⟨v, hv, rfl⟩

/-- The unique real projective line (in dual coordinates) passing through a non-real complex
projective point `p` and its complex conjugate `p̄`. -/
noncomputable def realSecantLine (p : ℙ ℂ (Fin 3 → ℂ))
    (hnr : p ∉ Set.range (Projectivization.embedReal (σ := Fin 3))) : ℙ ℝ (Fin 3 → ℝ) :=
  let v := Classical.choose (exists_rep_complex p)
  let hv := (Classical.choose_spec (exists_rep_complex p)).1
  let hmk := (Classical.choose_spec (exists_rep_complex p)).2
  Projectivization.mk ℝ (realCross (fun k ↦ (v k).re) (fun k ↦ (v k).im))
    (realCross_ne_zero_of_not_real hv (hmk ▸ hnr))

theorem realSecantLine_mk {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hnr : Projectivization.mk ℂ v hv ∉ Set.range (Projectivization.embedReal (σ := Fin 3))) :
    realSecantLine (Projectivization.mk ℂ v hv) hnr =
      Projectivization.mk ℝ (realCross (fun k ↦ (v k).re) (fun k ↦ (v k).im))
        (realCross_ne_zero_of_not_real hv hnr) := by
  unfold realSecantLine
  set v₀ := Classical.choose (exists_rep_complex (Projectivization.mk ℂ v hv))
  have hv₀ := (Classical.choose_spec (exists_rep_complex (Projectivization.mk ℂ v hv))).1
  have hmk := (Classical.choose_spec (exists_rep_complex (Projectivization.mk ℂ v hv))).2
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
  have hc_ne : c ≠ 0 := fun h0 ↦ hv (by rw [← hc, h0, zero_smul])
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨(Complex.normSq c)⁻¹, ?_⟩
  have hcr := realCross_smul_eq c v₀
  rw [hc] at hcr
  rw [hcr, inv_smul_smul₀ (Complex.normSq_pos.mpr hc_ne).ne']

theorem projDualLine_eq_mk_realCross {u w : Fin 3 → ℝ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hli : LinearIndependent ℝ ![u, w]) {ℓ : ℙ ℝ (Fin 3 → ℝ)}
    (hu_mem : Projectivization.mk ℝ u hu ∈ _root_.AlgebraicGeometry.projDualLine ℓ)
    (hw_mem : Projectivization.mk ℝ w hw ∈ _root_.AlgebraicGeometry.projDualLine ℓ) :
    ℓ = Projectivization.mk ℝ (realCross u w)
      (realCross_ne_zero_iff_linearIndependent.mpr hli) := by
  induction ℓ using Projectivization.ind with | h a ha =>
  rw [_root_.AlgebraicGeometry.mem_projDualLine_mk ha hu] at hu_mem
  rw [_root_.AlgebraicGeometry.mem_projDualLine_mk ha hw] at hw_mem
  have hcr_ne : realCross u w ≠ 0 := realCross_ne_zero_iff_linearIndependent.mpr hli
  have h012 : ∀ (x : Fin 3 → ℝ), (∑ i : Fin 3, x i * u i = 0) → (∑ i : Fin 3, x i * w i = 0) →
      ∃ c : ℝ, c • realCross u w = x := fun x hxu hxw ↦ by
    simp only [Fin.sum_univ_three] at hxu hxw
    have hdet : ∀ (j k : Fin 3), x k * realCross u w j - x j * realCross u w k = 0 := fun j k ↦ by
      fin_cases j <;> fin_cases k <;> simp only [realCross, Fin.mk_zero, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · ring
      · linear_combination -u 2 * hxw + w 2 * hxu
      · linear_combination u 1 * hxw - w 1 * hxu
      · linear_combination u 2 * hxw - w 2 * hxu
      · ring
      · linear_combination -u 0 * hxw + w 0 * hxu
      · linear_combination -u 1 * hxw + w 1 * hxu
      · linear_combination u 0 * hxw - w 0 * hxu
      · ring
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, realCross u w j ≠ 0 := by
      by_contra hall; push Not at hall; exact hcr_ne (funext hall)
    refine ⟨x j / realCross u w j, funext fun k ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hj]
    linear_combination -(hdet j k)
  obtain ⟨c, hc⟩ := h012 a hu_mem hw_mem
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c, hc⟩

theorem realSecantLine_of_comb {u w : Fin 3 → ℝ} (hli : LinearIndependent ℝ ![u, w])
    {z : ℂ} (hz : z.im ≠ 0) :
    let v : Fin 3 → ℂ := Complex.ofRealHom ∘ u + z • (Complex.ofRealHom ∘ w)
    ∃ (hv : v ≠ 0)
      (hnr : Projectivization.mk ℂ v hv ∉ Set.range (Projectivization.embedReal (σ := Fin 3))),
      realSecantLine (Projectivization.mk ℂ v hv) hnr =
        Projectivization.mk ℝ (realCross u w)
          (realCross_ne_zero_iff_linearIndependent.mpr hli) := by
  intro v
  have hre : (fun k ↦ (v k).re) = u + z.re • w := by ext k; simp [v]
  have him : (fun k ↦ (v k).im) = z.im • w := by ext k; simp [v]
  have hcr : realCross (fun k ↦ (v k).re) (fun k ↦ (v k).im) = z.im • realCross u w := by
    rw [hre, him]
    ext k; fin_cases k <;> simp [realCross, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hcr_ne : realCross (fun k ↦ (v k).re) (fun k ↦ (v k).im) ≠ 0 := by
    rw [hcr]; exact smul_ne_zero hz (realCross_ne_zero_iff_linearIndependent.mpr hli)
  have hv : v ≠ 0 := fun h0 ↦ hcr_ne (by simp [h0, realCross])
  have hnr : Projectivization.mk ℂ v hv ∉ Set.range (Projectivization.embedReal (σ := Fin 3)) := by
    rw [mem_range_embedReal_iff_wedge3_eq_zero hv, wedge3_self_conj_eq_realCross]
    intro h0
    have h1 := smul_right_injective (Fin 3 → ℂ) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (h0.trans (smul_zero _).symm)
    exact hcr_ne (funext fun k ↦ Complex.ofReal_eq_zero.mp (congr_fun h1 k))
  refine ⟨hv, hnr, ?_⟩
  rw [realSecantLine_mk hv hnr]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨z.im, hcr.symm⟩

private theorem hasFDerivAt_det3C_w_conj_dw {w : ℂ → Fin 3 → ℂ}
    (hw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ w z k) 0)
    (hdet0 : det3C (w 0) (fun k ↦ conj (w 0 k)) (deriv w 0) = 0)
    (hwedge0 : wedge3 (w 0) (fun k ↦ conj (w 0 k)) ≠ 0) :
    HasFDerivAt (fun z ↦ det3C (w z) (fun k ↦ conj (w z k)) (deriv w z))
      (det3C (w 0) (fun k ↦ conj (w 0 k)) (deriv (deriv w) 0) •
        ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hw_all : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hw_an k).eventually_analyticAt
  have hdw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv w z k) 0 := fun k ↦
    ((hw_an k).deriv).congr (hw_all.mono fun z hz ↦
      (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
  have hfd_w : ∀ k : Fin 3, HasFDerivAt (fun z ↦ w z k)
      (deriv w 0 k • ContinuousLinearMap.id ℝ ℂ) 0 := fun k ↦ by
    have hd : HasDerivAt (fun z ↦ w z k) (deriv w 0 k) 0 := by
      rw [deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt) k]
      exact (hw_an k).differentiableAt.hasDerivAt
    have hfr := hd.hasFDerivAt.restrictScalars ℝ
    convert hfr using 1; ext h; simp [mul_comm]
  have hfd_cw : ∀ k : Fin 3, HasFDerivAt (fun z ↦ conj (w z k))
      (conj (deriv w 0 k) • Complex.conjCLE.toContinuousLinearMap) 0 := fun k ↦ by
    have hcomp := Complex.conjCLE.hasFDerivAt.comp (0 : ℂ) (hfd_w k)
    have hfn : (Complex.conjCLE ∘ fun z ↦ w z k) = fun z ↦ conj (w z k) := by ext z; rfl
    rw [hfn] at hcomp
    convert hcomp using 1
    ext h; simp [ContinuousLinearMap.comp_apply]
  have hfd_dw : ∀ k : Fin 3, HasFDerivAt (fun z ↦ deriv w z k)
      (deriv (deriv w) 0 k • ContinuousLinearMap.id ℝ ℂ) 0 := fun k ↦ by
    have hd : HasDerivAt (fun z ↦ deriv w z k) (deriv (deriv w) 0 k) 0 := by
      rw [deriv_pi_apply (fun j ↦ (hdw_an j).differentiableAt) k]
      exact (hdw_an k).differentiableAt.hasDerivAt
    have hfr := hd.hasFDerivAt.restrictScalars ℝ
    convert hfr using 1; ext h; simp [mul_comm]
  have hterm : ∀ (i j k : Fin 3),
      HasFDerivAt (fun z ↦ w z i * (conj (w z j) * deriv w z k))
        ((deriv w 0 i * (conj (w 0 j) * deriv w 0 k) +
            w 0 i * (conj (w 0 j) * deriv (deriv w) 0 k)) • ContinuousLinearMap.id ℝ ℂ +
          (w 0 i * (conj (deriv w 0 j) * deriv w 0 k)) •
            Complex.conjCLE.toContinuousLinearMap) 0 := fun i j k ↦ by
    have hjk := (hfd_cw j).mul (hfd_dw k)
    have hijk := (hfd_w i).mul hjk
    convert hijk using 1
    ext h
    simp only [add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
    ring
  have hminor : ∀ (i j k : Fin 3),
      HasFDerivAt (fun z ↦ w z i * (conj (w z j) * deriv w z k - conj (w z k) * deriv w z j))
        (((deriv w 0 i * (conj (w 0 j) * deriv w 0 k - conj (w 0 k) * deriv w 0 j)) +
            (w 0 i * (conj (w 0 j) * deriv (deriv w) 0 k -
              conj (w 0 k) * deriv (deriv w) 0 j))) • ContinuousLinearMap.id ℝ ℂ +
          (w 0 i * (conj (deriv w 0 j) * deriv w 0 k - conj (deriv w 0 k) * deriv w 0 j)) •
            Complex.conjCLE.toContinuousLinearMap) 0 := fun i j k ↦ by
    have hsub := (hterm i j k).sub (hterm i k j)
    have hfun : (fun z ↦ w z i * (conj (w z j) * deriv w z k - conj (w z k) * deriv w z j)) =
        fun z ↦ w z i * (conj (w z j) * deriv w z k) -
          w z i * (conj (w z k) * deriv w z j) := by ext z; ring
    rw [hfun]
    convert hsub using 1
    ext h
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
    ring
  have hfd_raw := ((hminor 0 1 2).sub (hminor 1 0 2)).add (hminor 2 0 1)
  have hdet_fun : (fun z ↦ det3C (w z) (fun k ↦ conj (w z k)) (deriv w z)) =
      fun z ↦
        w z 0 * (conj (w z 1) * deriv w z 2 - conj (w z 2) * deriv w z 1) -
        w z 1 * (conj (w z 0) * deriv w z 2 - conj (w z 2) * deriv w z 0) +
        w z 2 * (conj (w z 0) * deriv w z 1 - conj (w z 1) * deriv w z 0) := by
    ext z; simp [det3C_eq]
  rw [hdet_fun]
  have hconj_coeff_zero :
      det3C (w 0) (fun k ↦ conj (deriv w 0 k)) (deriv w 0) = 0 := by
    have hli := (wedge3_ne_zero_iff_linearIndependent _ _).mp hwedge0
    obtain ⟨α, β, hdw⟩ := (det3C_eq_zero_iff_mem_span hli).mp hdet0
    have hcdw : (fun k ↦ conj (deriv w 0 k)) =
        conj α • (fun k ↦ conj (w 0 k)) + conj β • w 0 := by
      ext k; rw [hdw]; simp
    rw [hcdw, hdw]
    simp only [det3C_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hfirst_zero :
      det3C (deriv w 0) (fun k ↦ conj (w 0 k)) (deriv w 0) = 0 := by
    simp only [det3C_eq]; ring
  convert hfd_raw using 1
  ext h
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
  have h1 : deriv w 0 0 * (conj (w 0 1) * deriv w 0 2 - conj (w 0 2) * deriv w 0 1) -
      deriv w 0 1 * (conj (w 0 0) * deriv w 0 2 - conj (w 0 2) * deriv w 0 0) +
      deriv w 0 2 * (conj (w 0 0) * deriv w 0 1 - conj (w 0 1) * deriv w 0 0) = 0 := by
    simpa [det3C_eq] using hfirst_zero
  have h2 : w 0 0 * (conj (deriv w 0 1) * deriv w 0 2 - conj (deriv w 0 2) * deriv w 0 1) -
      w 0 1 * (conj (deriv w 0 0) * deriv w 0 2 - conj (deriv w 0 2) * deriv w 0 0) +
      w 0 2 * (conj (deriv w 0 0) * deriv w 0 1 - conj (deriv w 0 1) * deriv w 0 0) = 0 := by
    simpa [det3C_eq] using hconj_coeff_zero
  simp only [det3C_eq]
  linear_combination -(h * h1) - (conj h * h2)

/-- At a smooth non-real zero `y = incl q` off `L₀`, the real secant line belongs to
`nonSplitBitangentSet C.F`, and the zero is isolated of index `+1`. -/
theorem secantOneForm_at_smooth_nonreal_off_L0 {C : NodalPlaneCurve}
    (hno_line : ∀ u w : Fin 3 → ℂ, LinearIndependent ℂ ![u, w] →
      ∃ z : ℂ, eval (u + z • w) (MvPolynomial.map (algebraMap ℝ ℂ) C.F) ≠ 0)
    (hbit_gen : _root_.AlgebraicGeometry.HasGenericNonSplitBitangents C.F)
    (Q : GenericSecantFrame C (secantAvoidSet C))
    {s₂ : ContinuousOneForm C.Normalization}
    (hs₂_val : ∀ (y : C.Normalization) (L : C.LocalImmersion y),
      s₂.repr L.φ y = secantVal C Q y L)
    (hs₂_shift : ∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
        L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
          s₂.repr L.φ (L.φ.1.symm z) = secantVal C Q (L.φ.1.symm z) L')
    (q : C.SmoothLocus)
    (hnr : q.1 ∉ Set.range (Projectivization.embedReal (σ := Fin 3)))
    (L : C.LocalImmersion (TauCeti.PunctureFilling.incl C.branchMap q))
    (hw1_ne : secantLift Q L.γ 0 1 ≠ 0)
    (hzero : s₂.toSection (TauCeti.PunctureFilling.incl C.branchMap q) = 0) :
    realSecantLine q.1 hnr ∈ _root_.AlgebraicGeometry.nonSplitBitangentSet C.F ∧
    s₂.localIndex (TauCeti.PunctureFilling.incl C.branchMap q) = 1 ∧
    ∀ᶠ x in 𝓝 (TauCeti.PunctureFilling.incl C.branchMap q),
      s₂.toSection x = 0 → x = TauCeti.PunctureFilling.incl C.branchMap q := by
  let y₀ : C.Normalization := TauCeti.PunctureFilling.incl C.branchMap q
  let w := secantLift Q L.γ
  obtain ⟨hw_an, hw0_ne, _, _⟩ := secantLift_props Q L
  have hres_nr : C.resolve y₀ ∉ Set.range (Projectivization.embedReal (σ := Fin 3)) := by
    rwa [C.resolve_incl]
  have hwedge0_ne : wedge3 (w 0) (fun k ↦ conj (w 0 k)) ≠ 0 := by
    intro h0; apply hres_nr
    rw [← L.hγ0_eq, mem_range_embedReal_secantLift_iff Q L.hγ0_ne, ← secantLift_apply Q L.γ 0]
    exact h0
  have hdamp0_pos : 0 < acnodeDamping (acnodePts C Q) (w 0) :=
    lt_of_le_of_ne (acnodeDamping_nonneg _ _)
      (Ne.symm (mt (acnodeDamping_eq_zero_iff_isolated Q L).mp
        fun ⟨pR, _, hres⟩ ↦ hres_nr ⟨pR, hres.symm⟩))
  have hden0_ne : ((normSq3 (wedge3 (w 0) (fun k ↦ conj (w 0 k))) / 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (normSq3_pos hwedge0_ne) (by norm_num)).ne'
  have hdet_w0 : det3C (w 0) (fun k ↦ conj (w 0 k)) (deriv w 0) = 0 := by
    have h0 := (s₂.toSection_eq_zero_iff L.φ L.hy).mp hzero
    rw [hs₂_val y₀ L, secantVal_of_not_real C Q L hres_nr, secantRaw_eq, secantRatio_eq] at h0
    simp only [LinearMap.proj_apply] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hdamp0_pos.ne')
    have h2 := (mul_eq_zero.mp h1).resolve_left ((map_ne_zero _).mpr hw1_ne)
    have h3 := (div_eq_zero_iff.mp h2).resolve_right hden0_ne
    exact (mul_eq_zero.mp h3).resolve_left
      (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have hdet_inv : Q.QC⁻¹.1.det ≠ 0 := by
    have h1 : Q.QC⁻¹.1.det * Q.QC.1.det = 1 := by
      rw [← Matrix.det_mul, show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul, Matrix.det_one]
    exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  have hcw0 : (fun k ↦ conj (w 0 k)) = Q.QC⁻¹.1.mulVec (fun k ↦ conj (L.γ 0 k)) := by
    dsimp only [w]; rw [secantLift_conj Q L.γ 0, secantLift_apply]
  have hdet_γ0 : det3C (L.γ 0) (fun k ↦ conj (L.γ 0 k)) (deriv L.γ 0) = 0 := by
    rw [hcw0, secantLift_deriv_eq Q L.hγ_anal,
      show w 0 = Q.QC⁻¹.1.mulVec (L.γ 0) from secantLift_apply Q L.γ 0, det3C_mulVec_eq] at hdet_w0
    exact (mul_eq_zero.mp hdet_w0).resolve_left hdet_inv
  let uR : Fin 3 → ℝ := fun k ↦ (L.γ 0 k).re
  let wR : Fin 3 → ℝ := fun k ↦ (L.γ 0 k).im
  have hnr_γ : Projectivization.mk ℂ (L.γ 0) L.hγ0_ne ∉
      Set.range (Projectivization.embedReal (σ := Fin 3)) := by
    rwa [L.hγ0_eq]
  have hcr_ne : realCross uR wR ≠ 0 := realCross_ne_zero_of_not_real L.hγ0_ne hnr_γ
  have hliR : LinearIndependent ℝ ![uR, wR] := realCross_ne_zero_iff_linearIndependent.mp hcr_ne
  have hliC_uw : LinearIndependent ℂ ![Complex.ofRealHom ∘ uR, Complex.ofRealHom ∘ wR] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hre : ∑ j : Fin 2, (g j).re • (![uR, wR] j) = 0 := by
      ext k; simpa [Fin.sum_univ_two] using congrArg Complex.re (congr_fun hg k)
    have him : ∑ j : Fin 2, (g j).im • (![uR, wR] j) = 0 := by
      ext k; simpa [Fin.sum_univ_two] using congrArg Complex.im (congr_fun hg k)
    exact Complex.ext (Fintype.linearIndependent_iff.mp hliR _ hre i)
      (Fintype.linearIndependent_iff.mp hliR _ him i)
  have hline_ne : restrictProjLine C.F uR wR ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := hno_line _ _ hliC_uw
    apply hz
    have hev : ((restrictProjLine C.F uR wR).map (algebraMap ℝ ℂ)).eval z = 0 := by
      rw [h0]; simp
    rwa [map_restrictProjLine, eval_restrictProjLine] at hev
  obtain ⟨t₀, ht₀_pos, ht₀_ne⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ eval (uR + t₀ • wR) C.F ≠ 0 := by
    have hfin : ((restrictProjLine C.F uR wR).roots.toFinset : Set ℝ).Finite :=
      Finset.finite_toSet _
    obtain ⟨t₀, ht₀_mem, ht₀_nmem⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finite hfin
    refine ⟨t₀, ht₀_mem, fun h0 ↦ ht₀_nmem ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hline_ne, Polynomial.IsRoot.def,
      eval_restrictProjLine]
    exact h0
  let u₀ : Fin 3 → ℝ := uR
  let w₀ : Fin 3 → ℝ := uR + t₀ • wR
  have hli₀ : LinearIndependent ℝ ![u₀, w₀] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hsum : ∑ j : Fin 2, (![g 0 + g 1, g 1 * t₀] j) • (![uR, wR] j) = 0 := by
      ext k; have hk := congr_fun hg k
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u₀, w₀] at hk ⊢
      linear_combination hk
    have h0 := Fintype.linearIndependent_iff.mp hliR ![g 0 + g 1, g 1 * t₀] hsum
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (by simpa using h0 1)).resolve_right ht₀_pos.ne'
    have hg0 : g 0 = 0 := by simpa [hg1] using h0 0
    fin_cases i <;> assumption
  let z₀ : ℂ := Complex.I / ((t₀ : ℂ) - Complex.I)
  have hden_t0 : (t₀ : ℂ) - Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  have hz0_im : z₀.im ≠ 0 := by
    have him : z₀.im = t₀ / (t₀ ^ 2 + 1) := by
      simp only [z₀, Complex.div_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
      ring
    rw [him]
    exact div_ne_zero ht₀_pos.ne' (by positivity)
  let c₀ : ℂ := ((t₀ : ℂ) - Complex.I) / (t₀ : ℂ)
  have hc0_ne : c₀ ≠ 0 := div_ne_zero hden_t0 (Complex.ofReal_ne_zero.mpr ht₀_pos.ne')
  let v₀ : Fin 3 → ℂ := Complex.ofRealHom ∘ u₀ + z₀ • (Complex.ofRealHom ∘ w₀)
  have hγ0_eq_c0 : L.γ 0 = c₀ • v₀ := by
    ext k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply,
      Complex.ofRealHom_eq_coe, c₀, v₀, u₀, w₀, uR, wR, z₀]
    push_cast
    have ht0C : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_pos.ne'
    set a := (L.γ 0 k).re
    set b := (L.γ 0 k).im
    have hre_im : L.γ 0 k = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im (L.γ 0 k)).symm
    rw [hre_im]; field_simp [hden_t0, ht0C]; ring
  have hzero_ev : ∀ᶠ z in 𝓝 (0 : ℂ), eval (L.γ z) C.FC = 0 := by
    filter_upwards [L.hγ_ev] with z ⟨_, hne, hres⟩
    exact (C.mem_complexCurveSet_mk (L.γ z) hne).mp (hres ▸ C.resolve_mem_complexCurveSet _)
  have ⟨h1, h2, _⟩ := curve_deriv_identities L.hγ_anal hzero_ev
  have hF0 : eval (L.γ 0) C.FC = 0 := hzero_ev.self_of_nhds
  have hp0 : eval (L.γ 0) (firstPolar (L.γ 0) C.FC) = 0 := by
    rw [eval_firstPolar_self C.hFC, hF0, smul_zero]
  have hli_vconj : LinearIndependent ℂ ![L.γ 0, fun k ↦ conj (L.γ 0 k)] := by
    rw [← wedge3_ne_zero_iff_linearIndependent]
    intro h0; apply hnr_γ
    rw [mem_range_embedReal_iff_wedge3_eq_zero L.hγ0_ne]; exact h0
  have hconj_eq_span :
      (fun k ↦ conj (L.γ 0 k)) =
        (conj c₀ / c₀) • L.γ 0 + (conj c₀ * (conj z₀ - z₀)) • (Complex.ofRealHom ∘ w₀) := by
    ext k
    have hck : conj (L.γ 0 k) = conj c₀ * ((u₀ k : ℂ) + conj z₀ * (w₀ k : ℂ)) := by
      rw [hγ0_eq_c0]; simp [v₀]
    have hk : L.γ 0 k = c₀ * ((u₀ k : ℂ) + z₀ * (w₀ k : ℂ)) := by
      rw [hγ0_eq_c0]; simp [v₀]
    rw [hck, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hk]
    simp only [smul_eq_mul, Function.comp_apply, Complex.ofRealHom_eq_coe]
    field_simp [hc0_ne]; ring
  obtain ⟨α₁, β₁, hdv_raw⟩ := (det3C_eq_zero_iff_mem_span hli_vconj).mp hdet_γ0
  let a₁ : ℂ := α₁ + β₁ * (conj c₀ / c₀)
  let b₁ : ℂ := β₁ * (conj c₀ * (conj z₀ - z₀))
  have hdv : deriv L.γ 0 = a₁ • L.γ 0 + b₁ • (Complex.ofRealHom ∘ w₀) := by
    rw [hdv_raw, hconj_eq_span]; ext k; simp [a₁, b₁]; ring
  have hb1_ne : b₁ ≠ 0 := by
    intro hb10
    rw [hb10, zero_smul, add_zero] at hdv
    have hsum : ∑ j : Fin 2, (![a₁, -1] j) • (![L.γ 0, deriv L.γ 0] j) = 0 := by
      simp [Fin.sum_univ_two, hdv]
    exact neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa using Fintype.linearIndependent_iff.mp L.hγ_li ![a₁, -1] hsum 1)
  have hpol_w0 : eval (L.γ 0) (firstPolar (Complex.ofRealHom ∘ w₀) C.FC) = 0 := by
    have hlin : eval (L.γ 0) (firstPolar (a₁ • L.γ 0 + b₁ • (Complex.ofRealHom ∘ w₀)) C.FC) =
        a₁ * eval (L.γ 0) (firstPolar (L.γ 0) C.FC) +
          b₁ * eval (L.γ 0) (firstPolar (Complex.ofRealHom ∘ w₀) C.FC) := by
      simp only [eval_firstPolar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdv, hlin, hp0, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left hb1_ne
  let P_line : Polynomial ℂ := (restrictProjLine C.F u₀ w₀).map (algebraMap ℝ ℂ)
  have hP_line_ne : P_line ≠ 0 :=
    Polynomial.map_ne_zero (natDegree_restrictProjLine_eq C.hF (u := u₀) ht₀_ne).2
  have hv0_alg : (algebraMap ℝ ℂ ∘ u₀) + z₀ • (algebraMap ℝ ℂ ∘ w₀) = v₀ := by ext k; rfl
  have hw0_alg : (algebraMap ℝ ℂ ∘ w₀) = Complex.ofRealHom ∘ w₀ := by ext k; rfl
  have hP_eval : P_line.eval z₀ = 0 := by
    dsimp only [P_line]
    rw [map_restrictProjLine, eval_restrictProjLine, hv0_alg, ← NodalPlaneCurve.FC_eq]
    rw [hγ0_eq_c0, isHomogeneous_eval_smul C.hFC] at hF0
    exact (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero _ hc0_ne)
  have hP_der : P_line.derivative.eval z₀ = 0 := by
    dsimp only [P_line]
    rw [map_restrictProjLine, eval_derivative_restrictProjLine, hv0_alg, hw0_alg,
      ← NodalPlaneCurve.FC_eq]
    rw [hγ0_eq_c0, isHomogeneous_eval_smul (isHomogeneous_firstPolar C.hFC _)] at hpol_w0
    exact (mul_eq_zero.mp hpol_w0).resolve_left (pow_ne_zero _ hc0_ne)
  have hmult2 : 2 ≤ P_line.rootMultiplicity z₀ :=
    two_le_rootMultiplicity_of_eval_deriv hP_line_ne hP_eval hP_der
  have hv0_nsing : ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) C.F)
      (fun i ↦ (u₀ i : ℂ) + z₀ * (w₀ i : ℂ)) := by
    intro hs
    have hs_γ : IsSingularPoint C.FC (L.γ 0) := by
      rw [hγ0_eq_c0, isSingularPoint_smul_of_isHomogeneous C.hFC hc0_ne, NodalPlaneCurve.FC_eq]
      exact hs
    exact q.2.2 (by
      rw [← C.resolve_incl q, ← L.hγ0_eq,
        _root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF _ L.hγ0_ne,
        ← NodalPlaneCurve.FC_eq]
      exact hs_γ)
  have hu0_ne : u₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
    simpa using Fintype.linearIndependent_iff.mp hli₀ ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0)
  have hw0_R_ne : w₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
    simpa using Fintype.linearIndependent_iff.mp hli₀ ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
  have hline_bit : realSecantLine q.1 hnr ∈ _root_.AlgebraicGeometry.nonSplitBitangentSet C.F := by
    have hq_eq : q.1 = Projectivization.mk ℂ (L.γ 0) L.hγ0_ne := by
      rw [← C.resolve_incl q, ← L.hγ0_eq]
    have hsec_eq : realSecantLine q.1 hnr =
        Projectivization.mk ℝ (realCross uR wR) hcr_ne := by
      convert realSecantLine_mk L.hγ0_ne hnr_γ
    rw [_root_.AlgebraicGeometry.mem_nonSplitBitangentSet_iff,
      _root_.AlgebraicGeometry.hasNonSplitBitangentOnLine_iff, hsec_eq]
    refine ⟨u₀, w₀, hu0_ne, hw0_R_ne, ?_, ?_, hli₀, ht₀_ne, z₀, hz0_im, hmult2, hv0_nsing⟩
    · rw [_root_.AlgebraicGeometry.mem_projDualLine_mk hcr_ne hu0_ne]
      simp [realCross, Fin.sum_univ_three, u₀]; ring
    · rw [_root_.AlgebraicGeometry.mem_projDualLine_mk hcr_ne hw0_R_ne]
      simp [realCross, Fin.sum_univ_three, w₀]; ring
  have hdet_γ2_ne : det3C (L.γ 0) (fun k ↦ conj (L.γ 0 k)) (deriv (deriv L.γ) 0) ≠ 0 := by
    intro hdet2
    obtain ⟨α₂, β₂, hd2_raw⟩ := (det3C_eq_zero_iff_mem_span hli_vconj).mp hdet2
    let a₂ : ℂ := α₂ + β₂ * (conj c₀ / c₀)
    let b₂ : ℂ := β₂ * (conj c₀ * (conj z₀ - z₀))
    have hd2 : deriv (deriv L.γ) 0 = a₂ • L.γ 0 + b₂ • (Complex.ofRealHom ∘ w₀) := by
      rw [hd2_raw, hconj_eq_span]; ext k; simp [a₂, b₂]; ring
    have hp2 : eval (L.γ 0) (firstPolar (deriv (deriv L.γ) 0) C.FC) = 0 := by
      rw [hd2]
      simp only [eval_firstPolar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show ∑ i : Fin 3, L.γ 0 i * eval (L.γ 0) (pderiv i C.FC) = 0 by
            simpa [eval_firstPolar] using hp0,
        show ∑ i : Fin 3, (Complex.ofRealHom ∘ w₀) i * eval (L.γ 0) (pderiv i C.FC) = 0 by
            simpa [eval_firstPolar] using hpol_w0,
        mul_zero, mul_zero, add_zero]
    have hhess_d1 : hessianQuad C.FC (L.γ 0) (deriv L.γ 0) = 0 := by
      linear_combination h2 - hp2
    have hhess_w0 : hessianQuad C.FC (L.γ 0) (Complex.ofRealHom ∘ w₀) = 0 := by
      have hexp : hessianQuad C.FC (L.γ 0) (a₁ • L.γ 0 + b₁ • (Complex.ofRealHom ∘ w₀)) =
          a₁ ^ 2 * hessianQuad C.FC (L.γ 0) (L.γ 0) +
          2 * a₁ * b₁ * hessianBilin C.FC (L.γ 0) (L.γ 0) (Complex.ofRealHom ∘ w₀) +
          b₁ ^ 2 * hessianQuad C.FC (L.γ 0) (Complex.ofRealHom ∘ w₀) := by
        simp only [hessianQuad_def, hessianBilin_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsym : ∑ j : Fin 3, ∑ k : Fin 3,
              (Complex.ofRealHom ∘ w₀) j * L.γ 0 k * eval (L.γ 0) (pderiv j (pderiv k C.FC)) =
            ∑ j : Fin 3, ∑ k : Fin 3,
              L.γ 0 j * (Complex.ofRealHom ∘ w₀) k * eval (L.γ 0) (pderiv j (pderiv k C.FC)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pderiv_comm]; ring
        have hsplit : ∑ j : Fin 3, ∑ k : Fin 3,
              (a₁ * L.γ 0 j + b₁ * (Complex.ofRealHom ∘ w₀) j) *
                (a₁ * L.γ 0 k + b₁ * (Complex.ofRealHom ∘ w₀) k) *
                eval (L.γ 0) (pderiv j (pderiv k C.FC)) =
            a₁ ^ 2 * (∑ j : Fin 3, ∑ k : Fin 3, L.γ 0 j * L.γ 0 k *
              eval (L.γ 0) (pderiv j (pderiv k C.FC))) +
            a₁ * b₁ * (∑ j : Fin 3, ∑ k : Fin 3, L.γ 0 j * (Complex.ofRealHom ∘ w₀) k *
              eval (L.γ 0) (pderiv j (pderiv k C.FC))) +
            a₁ * b₁ * (∑ j : Fin 3, ∑ k : Fin 3, (Complex.ofRealHom ∘ w₀) j * L.γ 0 k *
              eval (L.γ 0) (pderiv j (pderiv k C.FC))) +
            b₁ ^ 2 * (∑ j : Fin 3, ∑ k : Fin 3,
              (Complex.ofRealHom ∘ w₀) j * (Complex.ofRealHom ∘ w₀) k *
              eval (L.γ 0) (pderiv j (pderiv k C.FC))) := by
          simp_rw [Finset.mul_sum]; simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsplit, hsym]; ring
      have hvv : hessianQuad C.FC (L.γ 0) (L.γ 0) = 0 := by
        rw [hessianQuad_def, hessianBilin_self_left C.hFC, eval_firstPolar_self C.hFC, hF0,
          smul_zero, smul_zero]
      have hvw : hessianBilin C.FC (L.γ 0) (L.γ 0) (Complex.ofRealHom ∘ w₀) = 0 := by
        rw [hessianBilin_self_left C.hFC, hpol_w0, smul_zero]
      rw [hdv, hexp, hvv, hvw] at hhess_d1
      exact (mul_eq_zero.mp (by linear_combination hhess_d1)).resolve_left (pow_ne_zero 2 hb1_ne)
    have hP_der2 : P_line.derivative.derivative.eval z₀ = 0 := by
      dsimp only [P_line]
      rw [map_restrictProjLine, derivative_restrictProjLine, eval_derivative_restrictProjLine,
        hv0_alg, hw0_alg, ← NodalPlaneCurve.FC_eq, ← hessianBilin_def, ← hessianQuad_def]
      rw [hγ0_eq_c0, hessianQuad_smul_left C.hFC] at hhess_w0
      exact (mul_eq_zero.mp hhess_w0).resolve_left (pow_ne_zero _ hc0_ne)
    have hmult3 : 3 ≤ P_line.rootMultiplicity z₀ :=
      three_le_rootMultiplicity_of_eval_deriv2 hP_line_ne hP_eval hP_der hP_der2
    have hmult_eq2 : P_line.rootMultiplicity z₀ = 2 :=
      (hbit_gen u₀ w₀ hli₀ ht₀_ne).1 z₀ hz0_im hv0_nsing hmult2
    omega
  have hdet_w2_ne : det3C (w 0) (fun k ↦ conj (w 0 k)) (deriv (deriv w) 0) ≠ 0 := by
    rw [hcw0, secantLift_deriv2_eq Q L.hγ_anal,
      show w 0 = Q.QC⁻¹.1.mulVec (L.γ 0) from secantLift_apply Q L.γ 0, det3C_mulVec_eq]
    exact mul_ne_zero hdet_inv hdet_γ2_ne
  have hw_all : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hw_an k).eventually_analyticAt
  have hwedge_cont : ∀ k : Fin 3,
      ContinuousAt (fun z ↦ wedge3 (w z) (fun j ↦ conj (w z j)) k) 0 := fun k ↦ by
    have heq : (fun z ↦ wedge3 (w z) (fun j ↦ conj (w z j)) k) =
        fun z ↦ match k with
          | 0 => w z 1 * conj (w z 2) - w z 2 * conj (w z 1)
          | 1 => w z 2 * conj (w z 0) - w z 0 * conj (w z 2)
          | 2 => w z 0 * conj (w z 1) - w z 1 * conj (w z 0) := by
      ext z; fin_cases k <;> simp [wedge3_eq]
    rw [heq]; fin_cases k
    · exact ((hw_an 1).continuousAt.mul (Complex.continuous_conj.continuousAt.comp
        (hw_an 2).continuousAt)).sub ((hw_an 2).continuousAt.mul
        (Complex.continuous_conj.continuousAt.comp (hw_an 1).continuousAt))
    · exact ((hw_an 2).continuousAt.mul (Complex.continuous_conj.continuousAt.comp
        (hw_an 0).continuousAt)).sub ((hw_an 0).continuousAt.mul
        (Complex.continuous_conj.continuousAt.comp (hw_an 2).continuousAt))
    · exact ((hw_an 0).continuousAt.mul (Complex.continuous_conj.continuousAt.comp
        (hw_an 1).continuousAt)).sub ((hw_an 1).continuousAt.mul
        (Complex.continuous_conj.continuousAt.comp (hw_an 0).continuousAt))
  have hwedge_ev : ∀ᶠ z in 𝓝 (0 : ℂ), wedge3 (w z) (fun j ↦ conj (w z j)) ≠ 0 := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, wedge3 (w 0) (fun j ↦ conj (w 0 j)) k ≠ 0 := by
      by_contra hall; push Not at hall; exact hwedge0_ne (funext hall)
    filter_upwards [(hwedge_cont k).eventually_ne hk] with z hz h0
    exact hz (by simp [h0])
  let A : ℂ → ℂ := fun z ↦
    (acnodeDamping (acnodePts C Q) (w z) : ℂ) *
      (conj (w z 1) * (1 / (2 * Complex.I)) /
        ((normSq3 (wedge3 (w z) (fun j ↦ conj (w z j))) / 4 : ℝ) : ℂ))
  let N : ℂ → ℂ := fun z ↦ det3C (w z) (fun j ↦ conj (w z j)) (deriv w z)
  have hA_cont : ContinuousAt A 0 :=
    (Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_acnodeDamping (acnodePts C Q) (acnodePts_ne_zero C Q)
        (fun k ↦ (hw_an k).continuousAt) hw0_ne)).mul
      (((Complex.continuous_conj.continuousAt.comp (hw_an 1).continuousAt).mul
        continuousAt_const).div
        (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_normSq3 hwedge_cont).div_const 4)) hden0_ne)
  have hA0_ne : A 0 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hdamp0_pos.ne')
      (div_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hw1_ne)
        (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))) hden0_ne)
  have hrepr_ev : ∀ᶠ z in 𝓝 (0 : ℂ), s₂.repr L.φ (L.φ.1.symm z) = A z * N z := by
    filter_upwards [L.eventually_shift, hs₂_shift y₀ L, L.hγ_ev, hw_all, hwedge_ev]
      with z ⟨L', hφ, hγ, _⟩ hrep ⟨_, hγz_ne, hres_z⟩ hwa hwz
    rw [hrep L' hφ hγ]
    have hnr_z : C.resolve (L.φ.1.symm z) ∉
        Set.range (Projectivization.embedReal (σ := Fin 3)) := by
      rw [hres_z, mem_range_embedReal_secantLift_iff Q hγz_ne, ← secantLift_apply Q L.γ z]
      exact hwz
    have h0' : secantLift Q L'.γ 0 = w z := by simp [w, secantLift_apply, hγ]
    have hd' : deriv (secantLift Q L'.γ) 0 = deriv w z := by
      have hfn : secantLift Q L'.γ = fun t ↦ w (z + t) := by
        ext t k; simp [w, secantLift_apply, hγ]
      rw [hfn]; ext k
      have hcomp : ∀ j : Fin 3, HasDerivAt (fun t ↦ w (z + t) j)
          (deriv (fun u ↦ w u j) z) 0 := fun j ↦ by
        have hd0 : HasDerivAt (fun u ↦ w u j) (deriv (fun u ↦ w u j) z) (z + (0 : ℂ)) := by
          rw [add_zero]; exact (hwa j).differentiableAt.hasDerivAt
        simpa [Function.comp_def, mul_one] using
          HasDerivAt.comp (0 : ℂ) hd0 ((hasDerivAt_id (0 : ℂ)).const_add z)
      rw [deriv_pi_apply (fun j ↦ (hcomp j).differentiableAt) k, (hcomp k).deriv,
        deriv_pi_apply (fun j ↦ (hwa j).differentiableAt) k]
    rw [secantVal_of_not_real C Q L' hnr_z, h0', hd', secantRaw_eq, secantRatio_eq]
    dsimp only [A, N, w]
    simp only [LinearMap.proj_apply]
    ring
  have hfd_AN : HasFDerivAt (fun z ↦ A z * N z)
      ((A 0 * det3C (w 0) (fun k ↦ conj (w 0 k)) (deriv (deriv w) 0)) •
        ContinuousLinearMap.id ℝ ℂ) 0 := by
    simpa only [smul_smul] using
      hasFDerivAt_mul_of_zero hA_cont hdet_w0
        (hasFDerivAt_det3C_w_conj_dw hw_an hdet_w0 hwedge0_ne)
  have hfd_s₂ := hfd_AN.congr_of_eventuallyEq hrepr_ev
  have hpt0 : L.φ.1.symm 0 = y₀ := by rw [← L.hφy, L.φ.1.left_inv L.hy]
  have ⟨hind, hisol⟩ := localIndex_and_isolated_of_smul_id s₂ L
    (mul_ne_zero hA0_ne hdet_w2_ne)
    (by rw [hpt0, (s₂.toSection_eq_zero_iff L.φ L.hy).mp hzero]) hfd_s₂
  exact ⟨hline_bit, hind, hisol⟩

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
