module

public import PaperLib.Analysis.SectorialCalculus.ExtendedCalculus

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Unbounded $H^\infty$-Functional Calculus, McIntosh–CDMY Equivalence, and Imaginary Powers

Unbounded $H^\infty(\Sigma_\theta)$ functional calculus $f(A) = \varphi(A)^{-1}(f\varphi)(A)$ for
injective and dense-range sectorial operators on complex Banach spaces, the McIntosh–CDMY
boundedness equivalence with exact constant preservation, reflexive reduction of bounded
$H^\infty$-calculus via $\overline{\mathrm{ran}\, A}$ and $A + P$, and imaginary powers $A^{is}$.

## Main declarations

- Unbounded $H^\infty(\Sigma_\theta)$ calculus: `LinearPMap.unboundedSectorCalc`,
  `LinearPMap.mem_domain_unboundedSectorCalc_iff`,
  `LinearPMap.sectorCalc_regularizer_unboundedSectorCalc_apply`,
  `LinearPMap.isClosed_unboundedSectorCalc`,
  `LinearPMap.IsSectorialOfAngle.domain_unboundedSectorCalc_eq_top_iff`,
  `LinearPMap.IsSectorialOfAngle.unboundedSectorCalc_eq_sectorCalc`,
  `LinearPMap.IsSectorialOfAngle.unboundedSectorCalc_sectorCalc_apply`,
  `LinearPMap.IsSectorialOfAngle.unboundedSectorCalc_hInftyRestrict`.
- McIntosh–CDMY characterization: `LinearPMap.boundedSectorCalc`,
  `LinearPMap.HasBoundedHInftyCalculus.norm_boundedSectorCalc_le`,
  `LinearPMap.IsSectorialOfAngle.hasBoundedHInftyCalculus_tfae`,
  `LinearPMap.IsSectorialOfAngle.forall_domain_unboundedSectorCalc_eq_top_iff`.
- Reflexive reduction:
  `LinearPMap.IsSectorialOfAngle.hasBoundedHInftyCalculus_iff_rangeClosurePart`,
  `LinearPMap.IsSectorialOfAngle.hasBoundedHInftyCalculus_iff_kerProjPerturb`.
- Imaginary powers: `LinearPMap.imaginaryPower`, `LinearPMap.boundedImaginaryPower`,
  `LinearPMap.HasBoundedHInftyCalculus.norm_boundedImaginaryPower_le`.
- Positive and negative witnesses on `diagOneTwoPMap` and `negIdPMap`.

## Source correspondence

- Haase Ch. 2 & 5; Hytönen–van Neerven–Veraar–Weis Vol. II Ch. 10; McIntosh (1986); CDMY (1996);
  Chen–Sun arXiv:1207.1174 §1.2 (`th:HinftyCalculus`, `rk:HinftyCalculusReflexiveSpace`,
  `rk:HinftyCalculusImaginaryPowers`).
-/

public section

open Filter MeasureTheory Metric Set Topology

/-! ### Private regularizer-power, contour, and scalar-operator helpers -/

section PrivateHelpers

private noncomputable abbrev rayOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →ₗ.[ℂ] X) (γ : ℝ) (f : ℂ → ℂ) (t : ℝ) : X →L[ℂ] X :=
  (f (Complex.sectorRay γ t) * Complex.exp ((γ : ℂ) * Complex.I)) •
    A.resolvent (Complex.sectorRay γ t)

private lemma dunfordSectorIntegral_eq_rayOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →ₗ.[ℂ] X) (γ : ℝ) (f : ℂ → ℂ) :
    A.dunfordSectorIntegral γ f = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∫ t in Set.Ioi (0 : ℝ), rayOp A (-γ) f t - rayOp A γ f t := by
  simp only [LinearPMap.dunfordSectorIntegral_def, rayOp, Complex.ofReal_neg, neg_mul]

private lemma integrableOn_rayOp_pm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →ₗ.[ℂ] X} {ω θ γ : ℝ} (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγθ : γ < θ)
    (hθ : θ ≤ Real.pi) {f : ℂ → ℂ} (hdec : Complex.IsSectorDecay θ f)
    (hcont : ContinuousOn f (Complex.openSector θ)) :
    IntegrableOn (rayOp A (-γ) f) (Set.Ioi 0) ∧ IntegrableOn (rayOp A γ f) (Set.Ioi 0) :=
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  ⟨hA.integrableOn_dunfordRay (γ := -γ) (by rwa [abs_neg, abs_of_pos hγ0])
      (by rwa [abs_neg, abs_of_pos hγ0]) hθ hdec hcont,
   hA.integrableOn_dunfordRay (γ := γ) (by rwa [abs_of_pos hγ0])
      (by rwa [abs_of_pos hγ0]) hθ hdec hcont⟩

private lemma sectorCalc_apply_eq_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {A : X →ₗ.[ℂ] X} {ω θ γ : ℝ} (hA : A.IsSectorialOfAngle ω) (hωθ : ω < θ)
    (hθ : θ ≤ Real.pi) (hγ : γ ∈ Set.Ioo ω θ) {f : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hf : f ∈ Complex.HInftyZeroIdeal θ) (x : X) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) x =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ t in Set.Ioi (0 : ℝ),
        (rayOp A (-γ) (Complex.bcfZeroExtend f.1) t x -
          rayOp A γ (Complex.bcfZeroExtend f.1) t x) := by
  have ⟨hi1, hi2⟩ := integrableOn_rayOp_pm hA hγ.1 hγ.2 hθ
    (Complex.mem_hInftyZeroIdeal_iff.mp hf) f.2.continuousOn
  have hint : IntegrableOn (fun t ↦ rayOp A (-γ) (Complex.bcfZeroExtend f.1) t -
      rayOp A γ (Complex.bcfZeroExtend f.1) t) (Set.Ioi 0) := hi1.sub hi2
  rw [hA.sectorCalc_eq_dunfordSectorIntegral hωθ hθ hγ hf, dunfordSectorIntegral_eq_rayOp,
    _root_.smul_apply]
  congr 1
  exact ((ContinuousLinearMap.apply ℂ X x).integral_comp_comm hint).symm

private lemma sectorCalc_hInfty_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →ₗ.[ℂ] X} {ω θ : ℝ} (hA : A.IsSectorialOfAngle ω) (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {p q : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hp : p ∈ Complex.HInftyZeroIdeal θ) (hq : q ∈ Complex.HInftyZeroIdeal θ) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (p + q).1) =
      A.sectorCalc ω θ (Complex.bcfZeroExtend p.1) +
        A.sectorCalc ω θ (Complex.bcfZeroExtend q.1) := by
  rw [LinearPMap.sectorCalc_congr hA.nonneg hωθ fun z hz ↦ Complex.bcfZeroExtend_add_of_mem p q hz]
  exact LinearPMap.sectorCalc_add hA hωθ hθ (Complex.mem_hInftyZeroIdeal_iff.mp hp)
    p.2.continuousOn (Complex.mem_hInftyZeroIdeal_iff.mp hq) q.2.continuousOn

private lemma sectorCalc_hInfty_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →ₗ.[ℂ] X} {ω θ : ℝ} (hA : A.IsSectorialOfAngle ω) (hωθ : ω < θ)
    (a : ℂ) (p : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (a • p).1) =
      a • A.sectorCalc ω θ (Complex.bcfZeroExtend p.1) := by
  rw [LinearPMap.sectorCalc_congr hA.nonneg hωθ fun z hz ↦ Complex.bcfZeroExtend_smul_of_mem a p hz,
    LinearPMap.sectorCalc_smul]

private noncomputable def ofClosedDomainEqTop {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {B : X →ₗ.[ℂ] X} (hcl : B.IsClosed) (hdom : B.domain = ⊤) : X →L[ℂ] X :=
  let g : X →ₗ[ℂ] X :=
    { toFun := fun x ↦ B ⟨x, hdom ▸ Submodule.mem_top⟩
      map_add' := fun x y ↦ B.map_add ⟨x, _⟩ ⟨y, _⟩
      map_smul' := fun c x ↦ by simpa using B.map_smul c ⟨x, hdom ▸ Submodule.mem_top⟩ }
  ContinuousLinearMap.ofIsClosedGraph (g := g) <| by
    have heq : (g.graph : Set (X × X)) = (B.graph : Set (X × X)) := by
      ext p; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff]
      refine ⟨fun hp ↦ ⟨⟨p.1, hdom ▸ Submodule.mem_top⟩, rfl, hp.symm⟩, fun ⟨x, hx1, hx2⟩ ↦ ?_⟩
      change p.2 = B ⟨p.1, _⟩; rw [← hx2]; congr 1; exact Subtype.ext hx1
    rw [heq]; exact hcl

private lemma ofClosedDomainEqTop_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {B : X →ₗ.[ℂ] X} (hcl : B.IsClosed) (hdom : B.domain = ⊤) (x : X) :
    ofClosedDomainEqTop hcl hdom x = B ⟨x, hdom ▸ Submodule.mem_top⟩ := rfl

private lemma sectorRegularizer_val_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z / (1 + z) ^ 2 ∈ Complex.slitPlane := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have h1z : 1 + z ≠ 0 := fun h0 ↦ by
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h0
    rcases hz with hre | him <;> simp [hz1] at *; linarith
  set w : ℂ := z + 2 + z⁻¹
  have hw_eq : (z / (1 + z) ^ 2)⁻¹ = w := by dsimp only [w]; field_simp [hz0, h1z]; ring
  have hw_slit : w ∈ Complex.slitPlane := by
    by_cases him : z.im = 0
    · left
      have hre : 0 < z.re := hz.resolve_right (not_not.mpr him)
      have hinv : 0 < z⁻¹.re := by rw [Complex.inv_re]; exact div_pos hre hns
      simp only [w, Complex.add_re, Complex.re_ofNat]; linarith
    · by_cases hns1 : Complex.normSq z = 1
      · left
        have h1 : z.re * z.re + z.im * z.im = 1 := by simpa [Complex.normSq_apply] using hns1
        have hinv : z⁻¹.re = z.re := by rw [Complex.inv_re, hns1, div_one]
        simp only [w, Complex.add_re, Complex.re_ofNat, hinv]; nlinarith [sq_pos_of_ne_zero him]
      · right
        have hmul : w.im = z.im * (1 - (Complex.normSq z)⁻¹) := by
          simp only [w, Complex.add_im, Complex.im_ofNat, add_zero, Complex.inv_im]; ring
        rw [hmul]; exact mul_ne_zero him (sub_ne_zero.mpr fun h1 ↦ hns1 <| by
          simpa using (congrArg Inv.inv h1).symm)
  have hres : w⁻¹ ∈ Complex.slitPlane := by
    have hw0 : 0 < Complex.normSq w := Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero hw_slit)
    rcases hw_slit with hre | him
    · left; rw [Complex.inv_re]; exact div_pos hre hw0
    · right; rw [Complex.inv_im]; exact div_ne_zero (neg_ne_zero.mpr him) hw0.ne'
  rwa [← hw_eq, inv_inv] at hres

private noncomputable def sectorRegularizerPow (θ : ℝ) (hθ : θ < Real.pi) (ε : ℝ) (hε : 0 < ε) :
    Complex.HInftyBanachAlg (Complex.openSector θ) :=
  Complex.toHInftyBanachAlg
    (f := fun z : ℂ ↦ Complex.exp ((ε : ℂ) * Complex.log (z / (1 + z) ^ 2))) <| by
    have hφ_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z / (1 + z) ^ 2) (Complex.openSector θ) :=
      (Complex.sectorRegularizer θ hθ).2.congr fun z hz ↦ by
        rw [Complex.bcfZeroExtend_of_mem _ hz, Complex.coe_sectorRegularizer_apply]
    have hslit : ∀ z ∈ Complex.openSector θ, z / (1 + z) ^ 2 ∈ Complex.slitPlane := fun z hz ↦
      sectorRegularizer_val_mem_slitPlane (Complex.openSector_subset_slitPlane hθ.le hz)
    refine ⟨fun z hz ↦ (((hφ_diff.differentiableAt
        ((Complex.isOpen_openSector θ).mem_nhds hz)).clog (hslit z hz)).const_mul
          (ε : ℂ)).cexp.differentiableWithinAt,
      ‖Complex.sectorRegularizer θ hθ‖ ^ ε, Real.rpow_nonneg (norm_nonneg _) _, fun z hz ↦ ?_⟩
    have hne : z / (1 + z) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (hslit z hz)
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.log_re, mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hne)]
    exact Real.rpow_le_rpow (norm_nonneg _) (by
      simpa [Complex.bcfZeroExtend_of_mem _ hz, Complex.coe_sectorRegularizer_apply] using
        Complex.norm_bcfZeroExtend_le_of_mem_openSector (Complex.sectorRegularizer θ hθ) hz) hε.le

private lemma coe_sectorRegularizerPow_apply (θ : ℝ) (hθ : θ < Real.pi) (ε : ℝ) (hε : 0 < ε)
    (z : Complex.openSector θ) :
    (sectorRegularizerPow θ hθ ε hε).1 z =
      Complex.exp ((ε : ℂ) * Complex.log (z.1 / (1 + z.1) ^ 2)) := rfl

private lemma sectorRegularizerPow_pow_succ (θ : ℝ) (hθ : θ < Real.pi) (n : ℕ) :
    sectorRegularizerPow θ hθ (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity) ^ (n + 1) =
      Complex.sectorRegularizer θ hθ := by
  ext z
  simp only [Subalgebra.coe_pow, FunLike.coe_pow, Pi.pow_apply, coe_sectorRegularizerPow_apply,
    Complex.coe_sectorRegularizer_apply, ← Complex.exp_nat_mul]
  have hne : z.1 / (1 + z.1) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero
    (sectorRegularizer_val_mem_slitPlane (Complex.openSector_subset_slitPlane hθ.le z.2))
  have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [← mul_assoc, show ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) = 1 by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hn0],
    one_mul, Complex.exp_log hne]

private lemma norm_sectorRegularizerPow_val {θ : ℝ} (hθ : θ < Real.pi) {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ Complex.openSector θ) :
    ‖Complex.bcfZeroExtend (sectorRegularizerPow θ hθ ε hε).1 z‖ = ‖z / (1 + z) ^ 2‖ ^ ε := by
  have hne : z / (1 + z) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero
    (sectorRegularizer_val_mem_slitPlane (Complex.openSector_subset_slitPlane hθ.le hz))
  rw [Complex.bcfZeroExtend_of_mem _ hz, coe_sectorRegularizerPow_apply, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hne), mul_comm]

private lemma norm_sectorRegularizerPow_le {θ : ℝ} (hθ : θ < Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ‖sectorRegularizerPow θ hθ ε hε‖ ≤ ‖Complex.sectorRegularizer θ hθ‖ ^ ε := by
  refine (BoundedContinuousFunction.norm_le (Real.rpow_nonneg (norm_nonneg _) _)).mpr fun z ↦ ?_
  have heq := norm_sectorRegularizerPow_val hθ hε z.2
  rw [Complex.bcfZeroExtend_of_mem _ z.2] at heq
  exact heq.le.trans (Real.rpow_le_rpow (norm_nonneg _) (by
    simpa [Complex.bcfZeroExtend_of_mem _ z.2, Complex.coe_sectorRegularizer_apply] using
      Complex.norm_bcfZeroExtend_le_of_mem_openSector (Complex.sectorRegularizer θ hθ) z.2) hε.le)

private lemma sectorRegularizerPow_mem_hInftyZeroIdeal {θ : ℝ} (hθ : θ < Real.pi)
    {ε : ℝ} (hε : 0 < ε) :
    sectorRegularizerPow θ hθ ε hε ∈ Complex.HInftyZeroIdeal θ := by
  obtain ⟨s, hs, c, hc, hb⟩ := Complex.isSectorDecay_iff.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ))
  rw [Complex.mem_hInftyZeroIdeal_iff, Complex.isSectorDecay_iff]
  refine ⟨ε * s, mul_pos hε hs, c ^ ε, Real.rpow_pos_of_pos hc ε, fun z hz ↦ ?_⟩
  rw [norm_sectorRegularizerPow_val hθ hε hz]
  have hzb := hb z hz
  rw [Complex.bcfZeroExtend_of_mem _ hz, Complex.coe_sectorRegularizer_apply] at hzb
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hzb hε.le
  rw [Real.mul_rpow hc.le (by positivity),
    Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (by positivity), mul_comm s ε,
    show 2 * s * ε = 2 * (ε * s) by ring] at hpow
  exact hpow

private lemma exists_norm_sectorCalc_mul_regularizer_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X →ₗ.[ℂ] X} {ω θ : ℝ} (hA : A.IsSectorialOfAngle ω)
    (hωθ : ω < θ) (hθ : θ < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Complex.HInftyBanachAlg (Complex.openSector θ),
      ‖A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ hθ).1)‖ ≤
        C * ‖f‖ := by
  set φ := Complex.sectorRegularizer θ hθ
  have hφ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ
  set γ : ℝ := (ω + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have ⟨hi1, hi2⟩ := integrableOn_rayOp_pm hA hωγ hγθ hθ.le
    (Complex.mem_hInftyZeroIdeal_iff.mp hφ) φ.2.continuousOn
  set Iφ : ℝ := ∫ t in Set.Ioi (0 : ℝ), (‖rayOp A (-γ) (Complex.bcfZeroExtend φ.1) t‖ +
    ‖rayOp A γ (Complex.bcfZeroExtend φ.1) t‖)
  have hIφ0 : 0 ≤ Iφ := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  refine ⟨(2 * Real.pi)⁻¹ * Iφ, by positivity, fun f ↦ ?_⟩
  have ⟨hj1, hj2⟩ := integrableOn_rayOp_pm hA hωγ hγθ hθ.le
    (Complex.mem_hInftyZeroIdeal_iff.mp (Ideal.mul_mem_left _ f hφ)) (f * φ).2.continuousOn
  rw [LinearPMap.sectorCalc_def, dunfordSectorIntegral_eq_rayOp, norm_smul, norm_inv, norm_mul,
    norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <|
    (setIntegral_mono_on (hj1.sub hj2).norm ((hi1.norm.add hi2.norm).const_mul ‖f‖)
      measurableSet_Ioi fun t (ht : 0 < t) ↦ (norm_sub_le _ _).trans <| by
        have hpt : ∀ α : ℝ, |α| = γ → ‖rayOp A α (Complex.bcfZeroExtend (f * φ).1) t‖ ≤
            ‖f‖ * ‖rayOp A α (Complex.bcfZeroExtend φ.1) t‖ := fun α hα ↦ by
          have hz := Complex.sectorRay_mem_openSector (γ := α) (θ := θ) ht (by linarith)
          dsimp only [rayOp]
          rw [Complex.bcfZeroExtend_mul_of_mem f φ hz, mul_assoc, ← smul_smul, norm_smul]
          exact mul_le_mul_of_nonneg_right (Complex.norm_bcfZeroExtend_le_of_mem_openSector f hz)
            (norm_nonneg _)
        have h1 := hpt (-γ) (by rw [abs_neg, abs_of_pos hγ0])
        have h2 := hpt γ (abs_of_pos hγ0); dsimp only [Pi.add_apply]; linarith
    ).trans_eq (by rw [integral_const_mul, mul_comm]; rfl))
    (inv_nonneg.mpr (by linarith [Real.pi_pos]))

private lemma tendsto_sectorCalc_mul_regularizerPow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X →ₗ.[ℂ] X} {ω θ : ℝ} (hA : A.IsSectorialOfAngle ω)
    (hωθ : ω < θ) (hθ : θ < Real.pi) {g : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hg : g ∈ Complex.HInftyZeroIdeal θ) :
    Tendsto (fun n : ℕ ↦ A.sectorCalc ω θ (Complex.bcfZeroExtend
        (sectorRegularizerPow θ hθ (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity) * g).1))
      atTop (𝓝 (A.sectorCalc ω θ (Complex.bcfZeroExtend g.1))) := by
  set p : ℕ → Complex.HInftyBanachAlg (Complex.openSector θ) :=
    fun n ↦ sectorRegularizerPow θ hθ (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)
  set γ : ℝ := (ω + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have ⟨hi1, hi2⟩ := integrableOn_rayOp_pm hA hωγ hγθ hθ.le
    (Complex.mem_hInftyZeroIdeal_iff.mp hg) g.2.continuousOn
  set M : ℝ := max 1 ‖Complex.sectorRegularizer θ hθ‖
  have hε_lim : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simp_rw [LinearPMap.sectorCalc_def, dunfordSectorIntegral_eq_rayOp]
  refine Tendsto.const_smul ?_ _
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ M * (‖rayOp A (-γ) (Complex.bcfZeroExtend g.1) t‖ +
      ‖rayOp A γ (Complex.bcfZeroExtend g.1) t‖))
    (Eventually.of_forall fun n ↦
      let ⟨hj1, hj2⟩ := integrableOn_rayOp_pm hA hωγ hγθ hθ.le (Complex.mem_hInftyZeroIdeal_iff.mp
        (Ideal.mul_mem_left _ (p n) hg)) (p n * g).2.continuousOn
      (hj1.sub hj2).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hpt : ∀ α : ℝ, |α| = γ → ‖rayOp A α (Complex.bcfZeroExtend (p n * g).1) t‖ ≤
          M * ‖rayOp A α (Complex.bcfZeroExtend g.1) t‖ := fun α hα ↦ by
        have hz := Complex.sectorRay_mem_openSector (γ := α) (θ := θ) ht (by linarith)
        dsimp only [rayOp]
        rw [Complex.bcfZeroExtend_mul_of_mem _ g hz, mul_assoc, ← smul_smul, norm_smul]
        have hpn : ‖Complex.bcfZeroExtend (p n).1 (Complex.sectorRay α t)‖ ≤ M := calc
          _ ≤ ‖p n‖ := Complex.norm_bcfZeroExtend_le_of_mem_openSector _ hz
          _ ≤ ‖Complex.sectorRegularizer θ hθ‖ ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
              norm_sectorRegularizerPow_le hθ (by positivity)
          _ ≤ M ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
              Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) (by positivity)
          _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
              (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n))
          _ = M := Real.rpow_one M
        exact mul_le_mul_of_nonneg_right hpn (norm_nonneg _)
      have h1 := hpt (-γ) (by rw [abs_neg, abs_of_pos hγ0])
      have h2 := hpt γ (abs_of_pos hγ0); exact (norm_sub_le _ _).trans (by linarith))
    ((hi1.norm.add hi2.norm).const_mul M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hpt_lim : ∀ α : ℝ, |α| = γ →
      Tendsto (fun n : ℕ ↦ rayOp A α (Complex.bcfZeroExtend (p n * g).1) t)
        atTop (𝓝 (rayOp A α (Complex.bcfZeroExtend g.1) t)) := fun α hα ↦ by
    have hz := Complex.sectorRay_mem_openSector (γ := α) (θ := θ) ht (by linarith)
    have hpow_lim : Tendsto (fun n : ℕ ↦ Complex.bcfZeroExtend (p n).1 (Complex.sectorRay α t))
        atTop (𝓝 (1 : ℂ)) := by
      simp_rw [Complex.bcfZeroExtend_of_mem _ hz, p, coe_sectorRegularizerPow_apply]
      have h0 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
          Complex.log (Complex.sectorRay α t / (1 + Complex.sectorRay α t) ^ 2)))
          atTop (𝓝 (0 : ℂ)) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hε_lim).mul_const _
      simpa [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp h0
    have h1 : Tendsto (fun n : ℕ ↦ Complex.bcfZeroExtend (p n).1 (Complex.sectorRay α t) •
        rayOp A α (Complex.bcfZeroExtend g.1) t)
        atTop (𝓝 (rayOp A α (Complex.bcfZeroExtend g.1) t)) := by
      simpa only [one_smul] using
        hpow_lim.smul (tendsto_const_nhds (x := rayOp A α (Complex.bcfZeroExtend g.1) t))
    refine h1.congr fun n ↦ ?_
    dsimp only [rayOp]; rw [Complex.bcfZeroExtend_mul_of_mem (p n) g hz, mul_assoc, smul_smul]
  exact (hpt_lim (-γ) (by rw [abs_neg, abs_of_pos hγ0])).sub (hpt_lim γ (abs_of_pos hγ0))

private lemma norm_div_sub_one_le {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {z : ℂ} (hz : z ∉ Complex.closedSector θ) : ‖z / (z - 1)‖ ≤ (Real.sin θ)⁻¹ := by
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz; obtain ⟨hz0, harg⟩ := hz
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have h1le : (1 : ℝ) ≤ (Real.sin θ)⁻¹ := (one_le_inv₀ hsin_pos).mpr (Real.sin_le_one θ)
  rcases le_or_gt z.re 0 with hre | hre
  · have hnorm_le : ‖z‖ ≤ ‖z - 1‖ := by
      have hsq : ‖z‖ ^ 2 ≤ ‖z - 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        nlinarith
      nlinarith [norm_nonneg z, norm_nonneg (z - 1)]
    rw [norm_div]
    exact ((div_le_one (lt_of_lt_of_le (norm_pos_iff.mpr hz0) hnorm_le)).mpr hnorm_le).trans h1le
  · have harg_lt : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hsin_abs : Real.sin |z.arg| = |Real.sin z.arg| := by
      have hpi := abs_le.mp (Complex.abs_arg_le_pi z)
      rcases le_or_gt 0 z.arg with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hpi.2)]
      · have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -z.arg) (by linarith)
        rw [Real.sin_neg] at hsn; rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]
    have hsin_le : Real.sin θ ≤ |Real.sin z.arg| :=
      hsin_abs ▸ Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) harg_lt.le harg.le
    have him_eq : |z.im| = ‖z‖ * |Real.sin z.arg| := by
      simpa only [abs_mul, abs_norm] using (congrArg abs (Complex.norm_mul_sin_arg z)).symm
    have hlb : Real.sin θ * ‖z‖ ≤ ‖z - 1‖ :=
      (mul_le_mul_of_nonneg_right hsin_le (norm_nonneg _)).trans <| by
        rw [mul_comm, ← him_eq]; simpa using Complex.abs_im_le_norm (z - 1)
    have hpos : 0 < ‖z - 1‖ := lt_of_lt_of_le (mul_pos hsin_pos (norm_pos_iff.mpr hz0)) hlb
    rw [norm_div, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hsin_pos]; linarith

private noncomputable def idComplexPMap : ℂ →ₗ.[ℂ] ℂ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤

private lemma isResolventAt_idComplexPMap {z : ℂ} (hz : z ≠ 1) :
    LinearPMap.IsResolventAt idComplexPMap z ((z - 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ) := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
  · change z * ((z - 1)⁻¹ * y) - (z - 1)⁻¹ * y = y; linear_combination y * mul_inv_cancel₀ hz1
  · change (z - 1)⁻¹ * (z * (x : ℂ) - (x : ℂ)) = (x : ℂ)
    linear_combination (x : ℂ) * inv_mul_cancel₀ hz1

private lemma isSectorialOfAngle_idComplexPMap : idComplexPMap.IsSectorialOfAngle 0 := by
  have h1 : (1 : ℂ) ∈ Complex.closedSector 0 := Complex.mem_closedSector_iff.mpr (Or.inr (by simp))
  rw [LinearPMap.isSectorialOfAngle_iff]
  refine ⟨le_rfl, Real.pi_pos,
    LinearPMap.isClosed_of_mem_resolventSet
      (isResolventAt_idComplexPMap (z := -1) (by norm_num)).mem_resolventSet,
    by simpa only [idComplexPMap, LinearMap.toPMap_domain, Submodule.top_coe] using
      (dense_univ : Dense (Set.univ : Set ℂ)),
    fun z hz ↦ by
      by_contra hnot
      exact (idComplexPMap.mem_spectrum_iff z).mp hz
        (isResolventAt_idComplexPMap fun heq ↦ hnot (by rwa [heq])).mem_resolventSet,
    fun θ hθ0 hθπ ↦ ⟨(Real.sin θ)⁻¹, inv_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ),
      fun z hz ↦ ?_⟩⟩
  have hz1 : z ≠ 1 := fun heq ↦ hz (Complex.closedSector_mono hθ0.le (by rwa [heq]))
  rw [LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_idComplexPMap hz1),
    smul_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, ← div_eq_mul_inv]
  exact norm_div_sub_one_le hθ0 hθπ hz

private lemma hasBoundedHInftyCalculus_idComplexPMap {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    idComplexPMap.HasBoundedHInftyCalculus 0 θ :=
  isSectorialOfAngle_idComplexPMap.hasBoundedHInftyCalculus_of_bounded_invertible hθ0 hθ
    (isResolventAt_idComplexPMap (z := 0) (by norm_num)).mem_resolventSet
    (T := ContinuousLinearMap.id ℂ ℂ) fun _ ↦ rfl

end PrivateHelpers

/-! ### Unbounded $H^\infty(\Sigma_\theta)$ functional calculus -/

namespace LinearPMap

section UnboundedCalculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private noncomputable def unboundedSectorCalcOfInj {Tφ Tfφ : X →L[ℂ] X}
    (hker : LinearMap.ker (Tφ : X →ₗ[ℂ] X) = ⊥) : X →ₗ.[ℂ] X :=
  let D := (LinearMap.range (Tφ : X →ₗ[ℂ] X)).comap (Tfφ : X →ₗ[ℂ] X)
  have hspec : ∀ u : D, Tφ (Classical.choose u.2) = Tfφ u.1 := fun u ↦ Classical.choose_spec u.2
  { domain := D
    toFun :=
      { toFun := fun x ↦ Classical.choose x.2
        map_add' := fun x y ↦ LinearMap.ker_eq_bot.mp hker <| by
          change Tφ (Classical.choose (x + y).2) = Tφ (Classical.choose x.2 + Classical.choose y.2)
          rw [Tφ.map_add, hspec (x + y), hspec x, hspec y]; exact Tfφ.map_add x.1 y.1
        map_smul' := fun c x ↦ LinearMap.ker_eq_bot.mp hker <| by
          change Tφ (Classical.choose (c • x).2) = Tφ (c • Classical.choose x.2)
          rw [Tφ.map_smul, hspec (c • x), hspec x]; exact Tfφ.map_smul c x.1 } }

/-- The unbounded $H^\infty(\Sigma_\theta)$ functional calculus
$f(A) = \varphi(A)^{-1} (f\varphi)(A)$, where $\varphi(z) = z(1+z)^{-2}$ is the canonical
regularizer on $\Sigma_\theta$ ($\theta < \pi$). When $\varphi(A)$ is injective, the domain is
$\{x \in X \mid (f\varphi)(A) x \in \mathrm{ran}\,\varphi(A)\}$ and $f(A) x$ is the unique
$y \in X$ satisfying $\varphi(A) y = (f\varphi)(A) x$; otherwise it defaults to `0`. -/
noncomputable def unboundedSectorCalc (A : X →ₗ.[ℂ] X) (ω θ : ℝ) (hθ : θ < Real.pi)
    (f : Complex.HInftyBanachAlg (Complex.openSector θ)) : X →ₗ.[ℂ] X := by
  classical
  let φ := Complex.sectorRegularizer θ hθ
  let Tφ := A.sectorCalc ω θ (Complex.bcfZeroExtend φ.1)
  let Tfφ := A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).1)
  exact if hker : LinearMap.ker (Tφ : X →ₗ[ℂ] X) = ⊥ then
    unboundedSectorCalcOfInj (Tfφ := Tfφ) hker
  else 0

private lemma unboundedSectorCalc_eq_ofInj {A : X →ₗ.[ℂ] X} {ω θ : ℝ} {hθ : θ < Real.pi}
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hker : LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) = ⊥) :
    A.unboundedSectorCalc ω θ hθ f = unboundedSectorCalcOfInj
      (Tfφ := A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ hθ).1))
      hker := by
  classical
  dsimp only [unboundedSectorCalc]
  split_ifs with h
  · rfl
  · exact (h hker).elim

lemma unboundedSectorCalc_def (A : X →ₗ.[ℂ] X) (ω θ : ℝ) (hθ : θ < Real.pi)
    (f : Complex.HInftyBanachAlg (Complex.openSector θ))
    (hker : LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) = ⊥) :
    (A.unboundedSectorCalc ω θ hθ f).domain =
      (LinearMap.range (A.sectorCalc ω θ
        (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X)).comap
        (A.sectorCalc ω θ
          (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) := by
  rw [unboundedSectorCalc_eq_ofInj hker]; rfl

lemma mem_domain_unboundedSectorCalc_iff {A : X →ₗ.[ℂ] X} {ω θ : ℝ} {hθ : θ < Real.pi}
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hker : LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) = ⊥) (x : X) :
    x ∈ (A.unboundedSectorCalc ω θ hθ f).domain ↔
      A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ hθ).1) x ∈
        LinearMap.range (A.sectorCalc ω θ
          (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) := by
  rw [unboundedSectorCalc_def A ω θ hθ f hker]; rfl

/-- Fundamental defining relation $\varphi(A)(f(A) x) = (f\varphi)(A) x$ for $x \in D(f(A))$. -/
theorem sectorCalc_regularizer_unboundedSectorCalc_apply {A : X →ₗ.[ℂ] X} {ω θ : ℝ}
    {hθ : θ < Real.pi} {f : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hker : LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) = ⊥)
    (x : (A.unboundedSectorCalc ω θ hθ f).domain) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1)
        (A.unboundedSectorCalc ω θ hθ f x) =
      A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ hθ).1) (x : X) := by
  have hEq := unboundedSectorCalc_eq_ofInj (f := f) hker
  revert x; rw [hEq]; intro x; exact Classical.choose_spec x.2

/-- Uniqueness characterization of `unboundedSectorCalc`: if $\varphi(A) y = (f\varphi)(A) x$,
then $f(A) x = y$. -/
theorem unboundedSectorCalc_apply_eq {A : X →ₗ.[ℂ] X} {ω θ : ℝ} {hθ : θ < Real.pi}
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hker : LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) = ⊥)
    {x y : X} (hx : x ∈ (A.unboundedSectorCalc ω θ hθ f).domain)
    (heq : A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) y =
      A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ hθ).1) x) :
    A.unboundedSectorCalc ω θ hθ f ⟨x, hx⟩ = y :=
  LinearMap.ker_eq_bot.mp hker <|
    (sectorCalc_regularizer_unboundedSectorCalc_apply hker ⟨x, hx⟩).trans heq.symm

/-- Graph characterization: $(x, y) \in \mathrm{graph}(f(A))$ iff
$\varphi(A) y = (f\varphi)(A) x$. -/
theorem mem_graph_unboundedSectorCalc_iff {A : X →ₗ.[ℂ] X} {ω θ : ℝ} {hθ : θ < Real.pi}
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hker : LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) = ⊥)
    (p : X × X) :
    p ∈ (A.unboundedSectorCalc ω θ hθ f).graph ↔
      A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) p.2 =
        A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ hθ).1) p.1 := by
  rw [mem_graph_iff]
  refine ⟨fun ⟨x, hx1, hx2⟩ ↦ by
      rw [← hx1, ← hx2]; exact sectorCalc_regularizer_unboundedSectorCalc_apply hker x,
    fun h ↦ ?_⟩
  have hx : p.1 ∈ (A.unboundedSectorCalc ω θ hθ f).domain :=
    (mem_domain_unboundedSectorCalc_iff hker p.1).mpr (LinearMap.mem_range.mpr ⟨p.2, h⟩)
  exact ⟨⟨p.1, hx⟩, rfl, unboundedSectorCalc_apply_eq hker hx h⟩

/-- The unbounded functional calculus operator $f(A)$ is closed whenever $\varphi(A)$ is
injective. -/
theorem isClosed_unboundedSectorCalc {A : X →ₗ.[ℂ] X} {ω θ : ℝ} {hθ : θ < Real.pi}
    (f : Complex.HInftyBanachAlg (Complex.openSector θ))
    (hker : LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) = ⊥) :
    (A.unboundedSectorCalc ω θ hθ f).IsClosed := by
  have hgraph : ((A.unboundedSectorCalc ω θ hθ f).graph : Set (X × X)) =
      {p : X × X | A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) p.2 =
        A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ hθ).1) p.1} :=
    Set.ext (mem_graph_unboundedSectorCalc_iff hker)
  rw [LinearPMap.IsClosed, hgraph]
  exact isClosed_eq ((A.sectorCalc ω θ _).continuous.comp continuous_snd)
    ((A.sectorCalc ω θ _).continuous.comp continuous_fst)

/-- For $f = 0$, $0(A)$ is the globally defined zero operator whenever $\varphi(A)$ is injective. -/
theorem unboundedSectorCalc_zero {A : X →ₗ.[ℂ] X} {ω θ : ℝ} {hθ : θ < Real.pi}
    (hker : LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) = ⊥) :
    A.unboundedSectorCalc ω θ hθ 0 = (0 : X →ₗ[ℂ] X).toPMap ⊤ := by
  have h0 : Complex.bcfZeroExtend ((0 : Complex.HInftyBanachAlg (Complex.openSector θ)) *
      Complex.sectorRegularizer θ hθ).1 = 0 := by
    ext z; rw [zero_mul]; by_cases hz : z ∈ Complex.openSector θ <;>
      simp [Complex.bcfZeroExtend_of_mem, Complex.bcfZeroExtend_of_notMem, hz]
  refine LinearPMap.ext (eq_top_iff.mpr fun x _ ↦ (mem_domain_unboundedSectorCalc_iff hker x).mpr
      (LinearMap.mem_range.mpr ⟨0, by rw [h0, sectorCalc_zero]; simp⟩)) fun x hx _ ↦ by
    simpa using unboundedSectorCalc_apply_eq hker hx (y := 0) (by rw [h0, sectorCalc_zero]; simp)

/-- For $f = 1$, $1(A)$ is the globally defined identity operator whenever $\varphi(A)$ is
injective. -/
theorem unboundedSectorCalc_one {A : X →ₗ.[ℂ] X} {ω θ : ℝ} {hθ : θ < Real.pi}
    (hker : LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1) : X →ₗ[ℂ] X) = ⊥) :
    A.unboundedSectorCalc ω θ hθ 1 = (LinearMap.id : X →ₗ[ℂ] X).toPMap ⊤ :=
  LinearPMap.ext (eq_top_iff.mpr fun x _ ↦ (mem_domain_unboundedSectorCalc_iff hker x).mpr
      (LinearMap.mem_range.mpr ⟨x, by rw [one_mul]; rfl⟩)) fun x hx _ ↦ by
    simpa using unboundedSectorCalc_apply_eq hker hx (y := x) (by rw [one_mul])

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- For an injective sectorial operator $A$ of angle $\omega$ on a complex Banach space and
$\omega < \theta < \pi$, $x \in D(f(A))$ iff $(f\varphi)(A) x \in D(A) \cap \mathrm{ran}\, A$. -/
theorem mem_domain_unboundedSectorCalc_iff_mem_domain_inf_range [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hker : A.ker = ⊥) (f : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : X) :
    x ∈ (A.unboundedSectorCalc ω θ hθ f).domain ↔
      A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ hθ).1) x ∈
        A.domain ⊓ LinearMap.range A.toFun := by
  rw [mem_domain_unboundedSectorCalc_iff (hA.ker_sectorCalc_sectorRegularizer_eq_bot hωθ hθ hker),
    hA.range_sectorCalc_sectorRegularizer_eq_domain_inf_range hωθ hθ]

private lemma sectorCalc_regularizer_mul_eq [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (f : Complex.HInftyBanachAlg (Complex.openSector θ))
    {g : Complex.HInftyBanachAlg (Complex.openSector θ)} (hg : g ∈ Complex.HInftyZeroIdeal θ)
    (x : X) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).1)
        (A.sectorCalc ω θ (Complex.bcfZeroExtend (f * g).1) x) =
      A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ hθ).1)
        (A.sectorCalc ω θ (Complex.bcfZeroExtend g.1) x) := by
  set φ := Complex.sectorRegularizer θ hθ
  have hφ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ
  change ((A.sectorCalc ω θ (Complex.bcfZeroExtend φ.1)).comp
      (A.sectorCalc ω θ (Complex.bcfZeroExtend (f * g).1))) x =
    ((A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).1)).comp
      (A.sectorCalc ω θ (Complex.bcfZeroExtend g.1))) x
  rw [← hA.sectorCalc_mul hωθ hθ.le hφ (Ideal.mul_mem_left _ f hg),
    ← hA.sectorCalc_mul hωθ hθ.le (Ideal.mul_mem_left _ f hφ) hg,
    show φ * (f * g) = (f * φ) * g by ring]

/-- For $f \in H^\infty(\Sigma_\theta)$, $g \in H^\infty_0(\Sigma_\theta)$, and $x \in X$,
the vector $g(A) x$ lies in $D(f(A))$. -/
theorem unboundedSectorCalc_mul_sectorCalc_mem_domain [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hker : A.ker = ⊥) (f : Complex.HInftyBanachAlg (Complex.openSector θ))
    {g : Complex.HInftyBanachAlg (Complex.openSector θ)} (hg : g ∈ Complex.HInftyZeroIdeal θ)
    (x : X) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend g.1) x ∈ (A.unboundedSectorCalc ω θ hθ f).domain :=
  (mem_domain_unboundedSectorCalc_iff
    (hA.ker_sectorCalc_sectorRegularizer_eq_bot hωθ hθ hker) _).mpr
    (LinearMap.mem_range.mpr ⟨_, hA.sectorCalc_regularizer_mul_eq hωθ hθ f hg x⟩)

/-- Multiplicative composition law $f(A)(g(A) x) = (fg)(A) x$ for $f \in H^\infty(\Sigma_\theta)$
and $g \in H^\infty_0(\Sigma_\theta)$. -/
theorem unboundedSectorCalc_sectorCalc_apply [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hker : A.ker = ⊥) (f : Complex.HInftyBanachAlg (Complex.openSector θ))
    {g : Complex.HInftyBanachAlg (Complex.openSector θ)} (hg : g ∈ Complex.HInftyZeroIdeal θ)
    (x : X) :
    A.unboundedSectorCalc ω θ hθ f
        ⟨A.sectorCalc ω θ (Complex.bcfZeroExtend g.1) x,
          hA.unboundedSectorCalc_mul_sectorCalc_mem_domain hωθ hθ hker f hg x⟩ =
      A.sectorCalc ω θ (Complex.bcfZeroExtend (f * g).1) x :=
  unboundedSectorCalc_apply_eq (hA.ker_sectorCalc_sectorRegularizer_eq_bot hωθ hθ hker) _
    (hA.sectorCalc_regularizer_mul_eq hωθ hθ f hg x)

/-- For an injective sectorial operator $A$, $D(A) \cap \mathrm{ran}\, A \subseteq D(f(A))$. -/
theorem domain_inf_range_le_domain_unboundedSectorCalc [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hker : A.ker = ⊥) (f : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.domain ⊓ LinearMap.range A.toFun ≤ (A.unboundedSectorCalc ω θ hθ f).domain := by
  rw [← hA.range_sectorCalc_sectorRegularizer_eq_domain_inf_range hωθ hθ]
  rintro _ ⟨u, rfl⟩
  exact hA.unboundedSectorCalc_mul_sectorCalc_mem_domain hωθ hθ hker f
    (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ) u

/-- For a sectorial operator $A$ with dense range, every $f(A)$ ($f \in H^\infty(\Sigma_\theta)$)
is densely defined. -/
theorem dense_domain_unboundedSectorCalc [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hrange : Dense (LinearMap.range A.toFun : Set X))
    (f : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    Dense ((A.unboundedSectorCalc ω θ hθ f).domain : Set X) :=
  (hA.dense_domain_inf_range hrange).mono (hA.domain_inf_range_le_domain_unboundedSectorCalc
    hωθ hθ (hA.ker_eq_bot_of_dense_range hrange) f)

/-- On $H^\infty_0(\Sigma_\theta)$, `unboundedSectorCalc` agrees globally with `sectorCalc`. -/
theorem unboundedSectorCalc_eq_sectorCalc [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hker : A.ker = ⊥) {f : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hf : f ∈ Complex.HInftyZeroIdeal θ) :
    A.unboundedSectorCalc ω θ hθ f =
      (A.sectorCalc ω θ (Complex.bcfZeroExtend f.1)).toLinearMap.toPMap ⊤ := by
  set φ := Complex.sectorRegularizer θ hθ
  have hkerφ := hA.ker_sectorCalc_sectorRegularizer_eq_bot hωθ hθ hker
  have hcomm : ∀ x : X, A.sectorCalc ω θ (Complex.bcfZeroExtend φ.1)
      (A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) x) =
      A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).1) x := fun x ↦ by
    change ((A.sectorCalc ω θ (Complex.bcfZeroExtend φ.1)).comp
      (A.sectorCalc ω θ (Complex.bcfZeroExtend f.1))) x = _
    rw [← hA.sectorCalc_mul hωθ hθ.le (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ) hf,
      mul_comm φ f]
  exact LinearPMap.ext (eq_top_iff.mpr fun x _ ↦
      (mem_domain_unboundedSectorCalc_iff hkerφ x).mpr (LinearMap.mem_range.mpr ⟨_, hcomm x⟩))
    fun x hx _ ↦ by simpa using unboundedSectorCalc_apply_eq hkerφ hx (hcomm x)

/-- For a sectorial operator $A$ with dense range on a complex Banach space, $D(f(A)) = X$ if and
only if $f(A)$ extends to a bounded linear operator on $X$. -/
theorem domain_unboundedSectorCalc_eq_top_iff [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hrange : Dense (LinearMap.range A.toFun : Set X))
    (f : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    (A.unboundedSectorCalc ω θ hθ f).domain = ⊤ ↔
      ∃ T : X →L[ℂ] X, ∀ x : (A.unboundedSectorCalc ω θ hθ f).domain,
        A.unboundedSectorCalc ω θ hθ f x = T x := by
  have hcl := isClosed_unboundedSectorCalc f
    (hA.ker_sectorCalc_sectorRegularizer_eq_bot_of_dense_range hωθ hθ hrange)
  refine ⟨fun hdom ↦ ⟨ofClosedDomainEqTop hcl hdom, fun x ↦ by rw [ofClosedDomainEqTop_apply]⟩,
    fun ⟨T, hT⟩ ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hsub : (fun y : X ↦ (y, T y)) '' ((A.unboundedSectorCalc ω θ hθ f).domain : Set X) ⊆
      ((A.unboundedSectorCalc ω θ hθ f).graph : Set (X × X)) := by
    rintro _ ⟨u, hu, rfl⟩; exact (mem_graph_iff _).mpr ⟨⟨u, hu⟩, rfl, hT ⟨u, hu⟩⟩
  have hmem : (x, T x) ∈ ((A.unboundedSectorCalc ω θ hθ f).graph : Set (X × X)) :=
    hcl.closure_eq ▸ (closure_mono hsub) (image_closure_subset_closure_image
      (continuous_id.prodMk T.continuous)
      ⟨x, hA.dense_domain_unboundedSectorCalc hωθ hθ hrange f x, rfl⟩)
  obtain ⟨u, hu, _⟩ := (mem_graph_iff _).mp hmem; dsimp only at hu; exact hu ▸ u.2

/-- Angle-restriction compatibility: restricting $f \in H^\infty(\Sigma_{\theta_2})$ to
$\Sigma_{\theta_1}$ ($\omega < \theta_1 \le \theta_2 < \pi$) yields the same operator. -/
theorem unboundedSectorCalc_hInftyRestrict [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ₁ θ₂ : ℝ} (hωθ₁ : ω < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < Real.pi) (f : Complex.HInftyBanachAlg (Complex.openSector θ₂)) :
    A.unboundedSectorCalc ω θ₁ (hθ₁₂.trans_lt hθ₂) (Complex.hInftyRestrict hθ₁₂ f) =
      A.unboundedSectorCalc ω θ₂ hθ₂ f := by
  have hθ₁ : θ₁ < Real.pi := hθ₁₂.trans_lt hθ₂
  have hφ_res : Complex.hInftyRestrict hθ₁₂ (Complex.sectorRegularizer θ₂ hθ₂) =
      Complex.sectorRegularizer θ₁ hθ₁ := by
    ext z; simp [Complex.coe_hInftyRestrict_apply, Complex.coe_sectorRegularizer_apply]
  have hTφ : A.sectorCalc ω θ₁ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ₁ hθ₁).1) =
      A.sectorCalc ω θ₂ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ₂ hθ₂).1) :=
    hφ_res ▸ hA.sectorCalc_hInftyRestrict hωθ₁ hθ₁₂ hθ₂.le
      (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ₂ hθ₂)
  have hTfφ : A.sectorCalc ω θ₁ (Complex.bcfZeroExtend
        (Complex.hInftyRestrict hθ₁₂ f * Complex.sectorRegularizer θ₁ hθ₁).1) =
      A.sectorCalc ω θ₂ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ₂ hθ₂).1) := by
    rw [← hφ_res, ← map_mul]; exact hA.sectorCalc_hInftyRestrict hωθ₁ hθ₁₂ hθ₂.le
      (Ideal.mul_mem_left _ f (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ₂ hθ₂))
  by_cases hker : LinearMap.ker (A.sectorCalc ω θ₂
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ₂ hθ₂).1) : X →ₗ[ℂ] X) = ⊥
  · have hker₁ : LinearMap.ker (A.sectorCalc ω θ₁
        (Complex.bcfZeroExtend (Complex.sectorRegularizer θ₁ hθ₁).1) : X →ₗ[ℂ] X) = ⊥ :=
      hTφ.symm ▸ hker
    refine LinearPMap.ext (by ext x; rw [mem_domain_unboundedSectorCalc_iff hker₁,
        mem_domain_unboundedSectorCalc_iff hker, hTφ, hTfφ]) fun x hx hy ↦
      unboundedSectorCalc_apply_eq hker₁ hx <| by
        rw [hTφ, hTfφ]; exact sectorCalc_regularizer_unboundedSectorCalc_apply hker ⟨x, hy⟩
  · have hker₁ : LinearMap.ker (A.sectorCalc ω θ₁
        (Complex.bcfZeroExtend (Complex.sectorRegularizer θ₁ hθ₁).1) : X →ₗ[ℂ] X) ≠ ⊥ :=
      hTφ.symm ▸ hker
    classical
    dsimp only [unboundedSectorCalc]
    split_ifs <;> first | rfl | contradiction

end IsSectorialOfAngle

end UnboundedCalculus

/-! ### McIntosh–CDMY boundedness characterization -/

section McIntoshCDMY

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma mem_domain_and_norm_unboundedSectorCalc_le [CompleteSpace X]
    {A : X →ₗ.[ℂ] X} {ω θ : ℝ} (h : A.HasBoundedHInftyCalculus ω θ)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) {K : ℝ}
    (hbound : ∀ g ∈ Complex.HInftyZeroIdeal θ,
      ‖A.sectorCalc ω θ (Complex.bcfZeroExtend g.1)‖ ≤ K * ‖g‖)
    (f : Complex.HInftyBanachAlg (Complex.openSector θ)) (y : X) :
    ∃ hy : y ∈ (A.unboundedSectorCalc ω θ h.lt_pi f).domain,
      ‖A.unboundedSectorCalc ω θ h.lt_pi f ⟨y, hy⟩‖ ≤ K * ‖f‖ * ‖y‖ := by
  have hA := h.isSectorialOfAngle; have hωθ := h.angle_lt; have hθ := h.lt_pi
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  set φ := Complex.sectorRegularizer θ hθ
  set Tφ := A.sectorCalc ω θ (Complex.bcfZeroExtend φ.1)
  set B := A.unboundedSectorCalc ω θ hθ f
  have hφ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ
  have hker := hA.ker_eq_bot_of_dense_range hrange
  have hkerφ := hA.ker_sectorCalc_sectorRegularizer_eq_bot hωθ hθ hker
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr (Complex.sectorRegularizer_ne_zero hθ0 hθ)
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hbound φ hφ)) hφ_pos
  have hmem : ∀ u : X, Tφ u ∈ B.domain :=
    fun u ↦ hA.unboundedSectorCalc_mul_sectorCalc_mem_domain hωθ hθ hker f hφ u
  have hreg_bound : ∀ u : X, ‖B ⟨Tφ u, hmem u⟩‖ ≤ K * ‖f‖ * ‖Tφ u‖ := fun u ↦ by
    change ‖A.unboundedSectorCalc ω θ hθ f ⟨Tφ u, hmem u⟩‖ ≤ K * ‖f‖ * ‖Tφ u‖
    rw [hA.unboundedSectorCalc_sectorCalc_apply hωθ hθ hker f hφ u]
    set p : ℕ → Complex.HInftyBanachAlg (Complex.openSector θ) :=
      fun n ↦ sectorRegularizerPow θ hθ (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)
    have hlim_lhs : Tendsto
        (fun n : ℕ ↦ ‖A.sectorCalc ω θ (Complex.bcfZeroExtend (p n * (f * φ)).1) u‖)
        atTop (𝓝 ‖A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).1) u‖) :=
      (((ContinuousLinearMap.apply ℂ X u).continuous.tendsto _).comp
        (tendsto_sectorCalc_mul_regularizerPow hA hωθ hθ (Ideal.mul_mem_left _ f hφ))).norm
    have hlim_rhs : Tendsto (fun n : ℕ ↦ K * ‖f‖ * ‖φ‖ ^ (((n + 1 : ℕ) : ℝ)⁻¹) * ‖Tφ u‖)
        atTop (𝓝 (K * ‖f‖ * ‖Tφ u‖)) := by
      have hε : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hrp : Tendsto (fun n : ℕ ↦ ‖φ‖ ^ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 (1 : ℝ)) := by
        simpa [Function.comp_def, Real.rpow_zero] using
          (Real.continuousAt_const_rpow hφ_pos.ne').tendsto.comp hε
      simpa only [mul_one] using (hrp.const_mul (K * ‖f‖)).mul_const _
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have hfp_mem : f * p n ∈ Complex.HInftyZeroIdeal θ :=
      Ideal.mul_mem_left _ f (sectorRegularizerPow_mem_hInftyZeroIdeal hθ (by positivity))
    have hfac : A.sectorCalc ω θ (Complex.bcfZeroExtend (p n * (f * φ)).1) u =
        A.sectorCalc ω θ (Complex.bcfZeroExtend (f * p n).1) (Tφ u) := by
      rw [show p n * (f * φ) = (f * p n) * φ by ring, hA.sectorCalc_mul hωθ hθ.le hfp_mem hφ]; rfl
    rw [hfac]
    calc ‖A.sectorCalc ω θ (Complex.bcfZeroExtend (f * p n).1) (Tφ u)‖
        ≤ ‖A.sectorCalc ω θ (Complex.bcfZeroExtend (f * p n).1)‖ * ‖Tφ u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * ‖f * p n‖) * ‖Tφ u‖ :=
          mul_le_mul_of_nonneg_right (hbound (f * p n) hfp_mem) (norm_nonneg _)
      _ ≤ (K * (‖f‖ * ‖p n‖)) * ‖Tφ u‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_mul_le f (p n)) hK) (norm_nonneg _)
      _ ≤ (K * (‖f‖ * ‖φ‖ ^ (((n + 1 : ℕ) : ℝ)⁻¹))) * ‖Tφ u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (norm_sectorRegularizerPow_le hθ (by positivity)) (norm_nonneg f)) hK) (norm_nonneg _)
      _ = K * ‖f‖ * ‖φ‖ ^ (((n + 1 : ℕ) : ℝ)⁻¹) * ‖Tφ u‖ := by ring
  obtain ⟨xseq, hx_mem, hx_lim⟩ := mem_closure_iff_seq_limit.mp
    (hA.dense_range_sectorCalc_sectorRegularizer hωθ hθ hrange y)
  choose useq huseq using fun n : ℕ ↦ LinearMap.mem_range.mp (hx_mem n)
  have huseq' : ∀ n : ℕ, Tφ (useq n) = xseq n := huseq
  set yseq : ℕ → X := fun n ↦ B ⟨xseq n, huseq' n ▸ hmem (useq n)⟩
  have hy_norm : ∀ n : ℕ, ‖yseq n‖ ≤ K * ‖f‖ * ‖xseq n‖ := fun n ↦ by
    dsimp only [yseq]; rw [show (⟨xseq n, huseq' n ▸ hmem (useq n)⟩ : B.domain) =
      ⟨Tφ (useq n), hmem (useq n)⟩ from Subtype.ext (huseq' n).symm, ← huseq' n]
    exact hreg_bound (useq n)
  have hy_sub : ∀ n m : ℕ, ‖yseq n - yseq m‖ ≤ K * ‖f‖ * ‖xseq n - xseq m‖ := fun n m ↦ by
    have hsub_eq : Tφ (useq n - useq m) = xseq n - xseq m := by rw [Tφ.map_sub, huseq' n, huseq' m]
    have hdiff : yseq n - yseq m = B ⟨Tφ (useq n - useq m), hmem (useq n - useq m)⟩ := by
      rw [← B.map_sub]; congr 1; exact Subtype.ext hsub_eq.symm
    rw [hdiff, ← hsub_eq]; exact hreg_bound (useq n - useq m)
  have hcauchy : CauchySeq yseq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx_lim.cauchySeq (ε / (K * ‖f‖ + 1)) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]; have hd := hN n hn m hm; rw [dist_eq_norm] at hd
    have hpos : 0 < K * ‖f‖ + 1 := by positivity
    calc ‖yseq n - yseq m‖ ≤ K * ‖f‖ * ‖xseq n - xseq m‖ := hy_sub n m
      _ ≤ (K * ‖f‖ + 1) * ‖xseq n - xseq m‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (K * ‖f‖ + 1) * (ε / (K * ‖f‖ + 1)) := mul_lt_mul_of_pos_left hd hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hgraph_mem : (y, z) ∈ (B.graph : Set (X × X)) :=
    (isClosed_unboundedSectorCalc f hkerφ).mem_of_tendsto (hx_lim.prodMk_nhds hz_lim)
      (Eventually.of_forall fun n ↦ (mem_graph_iff _).mpr ⟨_, rfl, rfl⟩)
  obtain ⟨u, hu1, hu2⟩ := (mem_graph_iff _).mp hgraph_mem; dsimp only at hu1 hu2
  refine ⟨hu1 ▸ u.2, ?_⟩
  rw [show B ⟨y, hu1 ▸ u.2⟩ = z by rw [← hu2]; congr 1; exact Subtype.ext hu1.symm]
  exact le_of_tendsto_of_tendsto hz_lim.norm (hx_lim.norm.const_mul (K * ‖f‖))
    (Eventually.of_forall hy_norm)

namespace HasBoundedHInftyCalculus

variable {A : X →ₗ.[ℂ] X} {ω θ : ℝ}

/-- If a dense-range sectorial operator $A$ admits a bounded $H^\infty(\Sigma_\theta)$ functional
calculus, then every $f(A)$ ($f \in H^\infty(\Sigma_\theta)$) is everywhere defined. -/
theorem domain_unboundedSectorCalc_eq_top [CompleteSpace X]
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    (f : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    (A.unboundedSectorCalc ω θ h.lt_pi f).domain = ⊤ := by
  obtain ⟨_, _, hbound⟩ := h.exists_bound
  exact eq_top_iff.mpr fun y _ ↦
    (mem_domain_and_norm_unboundedSectorCalc_le h hrange hbound f y).1

end HasBoundedHInftyCalculus

/-- The canonical bounded operator $f(A) \in \mathcal{B}(X)$ for $f \in H^\infty(\Sigma_\theta)$,
when $A$ has dense range and admits a bounded $H^\infty(\Sigma_\theta)$ functional calculus. -/
noncomputable def boundedSectorCalc [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    (f : Complex.HInftyBanachAlg (Complex.openSector θ)) : X →L[ℂ] X :=
  ofClosedDomainEqTop
    (isClosed_unboundedSectorCalc f
      (h.isSectorialOfAngle.ker_sectorCalc_sectorRegularizer_eq_bot_of_dense_range
        h.angle_lt h.lt_pi hrange))
    (h.domain_unboundedSectorCalc_eq_top hrange f)

lemma boundedSectorCalc_def [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    (f : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : X) :
    A.boundedSectorCalc h hrange f x =
      A.unboundedSectorCalc ω θ h.lt_pi f
        ⟨x, (h.domain_unboundedSectorCalc_eq_top hrange f) ▸ Submodule.mem_top⟩ := by rfl

@[simp, grind =]
lemma boundedSectorCalc_apply [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    (f : Complex.HInftyBanachAlg (Complex.openSector θ))
    (x : (A.unboundedSectorCalc ω θ h.lt_pi f).domain) :
    A.boundedSectorCalc h hrange f (x : X) = A.unboundedSectorCalc ω θ h.lt_pi f x := by
  rw [boundedSectorCalc_def]

/-- Defining regularizer identity $\varphi(A) f(A) = (f\varphi)(A)$ for `boundedSectorCalc`. -/
theorem sectorCalc_regularizer_comp_boundedSectorCalc [CompleteSpace X] (A : X →ₗ.[ℂ] X)
    {ω θ : ℝ} (h : A.HasBoundedHInftyCalculus ω θ)
    (hrange : Dense (LinearMap.range A.toFun : Set X))
    (f : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    (A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ h.lt_pi).1)).comp
        (A.boundedSectorCalc h hrange f) =
      A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ h.lt_pi).1) := by
  ext x; rw [ContinuousLinearMap.comp_apply, boundedSectorCalc_def]
  exact sectorCalc_regularizer_unboundedSectorCalc_apply
    (h.isSectorialOfAngle.ker_sectorCalc_sectorRegularizer_eq_bot_of_dense_range
      h.angle_lt h.lt_pi hrange) _

private lemma eq_boundedSectorCalc_of_comp [CompleteSpace X] {A : X →ₗ.[ℂ] X} {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)} {S : X →L[ℂ] X}
    (hS : (A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ h.lt_pi).1)).comp
        S = A.sectorCalc ω θ (Complex.bcfZeroExtend (f * Complex.sectorRegularizer θ h.lt_pi).1)) :
    A.boundedSectorCalc h hrange f = S := by
  ext x
  apply LinearMap.ker_eq_bot.mp
    (h.isSectorialOfAngle.ker_sectorCalc_sectorRegularizer_eq_bot_of_dense_range
      h.angle_lt h.lt_pi hrange)
  change ((A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ h.lt_pi).1)).comp
      (A.boundedSectorCalc h hrange f)) x =
    ((A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ h.lt_pi).1)).comp S) x
  rw [sectorCalc_regularizer_comp_boundedSectorCalc, hS]

/-- On $H^\infty_0(\Sigma_\theta)$, `boundedSectorCalc` coincides with `sectorCalc`. -/
theorem boundedSectorCalc_eq_sectorCalc [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)} (hf : f ∈ Complex.HInftyZeroIdeal θ) :
    A.boundedSectorCalc h hrange f = A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) :=
  eq_boundedSectorCalc_of_comp h hrange <| by
    rw [← h.isSectorialOfAngle.sectorCalc_mul h.angle_lt h.lt_pi.le
      (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ h.lt_pi) hf, mul_comm]

@[simp]
lemma boundedSectorCalc_zero [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X)) :
    A.boundedSectorCalc h hrange 0 = 0 := by
  rw [boundedSectorCalc_eq_sectorCalc A h hrange (Ideal.zero_mem _)]
  have h0 : Complex.bcfZeroExtend (0 : Complex.HInftyBanachAlg (Complex.openSector θ)).1 = 0 := by
    ext z; by_cases hz : z ∈ Complex.openSector θ <;>
      simp [Complex.bcfZeroExtend_of_mem, Complex.bcfZeroExtend_of_notMem, hz]
  rw [h0, sectorCalc_zero]

@[simp]
lemma boundedSectorCalc_one [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X)) :
    A.boundedSectorCalc h hrange 1 = ContinuousLinearMap.id ℂ X :=
  eq_boundedSectorCalc_of_comp h hrange (by rw [ContinuousLinearMap.comp_id, one_mul])

lemma boundedSectorCalc_add [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    (f g : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.boundedSectorCalc h hrange (f + g) =
      A.boundedSectorCalc h hrange f + A.boundedSectorCalc h hrange g :=
  eq_boundedSectorCalc_of_comp h hrange <| by
    have hφ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ h.lt_pi
    rw [ContinuousLinearMap.comp_add, sectorCalc_regularizer_comp_boundedSectorCalc,
      sectorCalc_regularizer_comp_boundedSectorCalc, add_mul,
      sectorCalc_hInfty_add h.isSectorialOfAngle h.angle_lt h.lt_pi.le
        (Ideal.mul_mem_left _ f hφ) (Ideal.mul_mem_left _ g hφ)]

lemma boundedSectorCalc_smul [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    (c : ℂ) (f : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.boundedSectorCalc h hrange (c • f) = c • A.boundedSectorCalc h hrange f :=
  eq_boundedSectorCalc_of_comp h hrange <| by
    rw [ContinuousLinearMap.comp_smul, sectorCalc_regularizer_comp_boundedSectorCalc,
      smul_mul_assoc, sectorCalc_hInfty_smul h.isSectorialOfAngle h.angle_lt]

/-- Multiplicativity of the bounded $H^\infty(\Sigma_\theta)$ functional calculus:
$(fg)(A) = f(A) \circ g(A)$ for all $f, g \in H^\infty(\Sigma_\theta)$. -/
theorem boundedSectorCalc_mul [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    (f g : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.boundedSectorCalc h hrange (f * g) =
      (A.boundedSectorCalc h hrange f).comp (A.boundedSectorCalc h hrange g) := by
  have hA := h.isSectorialOfAngle
  set φ := Complex.sectorRegularizer θ h.lt_pi
  have hφ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ h.lt_pi
  have hkerφ := hA.ker_sectorCalc_sectorRegularizer_eq_bot_of_dense_range h.angle_lt h.lt_pi hrange
  set Tφ := A.sectorCalc ω θ (Complex.bcfZeroExtend φ.1)
  have hreg : ∀ k : Complex.HInftyBanachAlg (Complex.openSector θ),
      Tφ.comp (A.boundedSectorCalc h hrange k) =
        A.sectorCalc ω θ (Complex.bcfZeroExtend (k * φ).1) :=
    sectorCalc_regularizer_comp_boundedSectorCalc A h hrange
  have hcomm : Tφ.comp (A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).1)) =
      (A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).1)).comp Tφ := by
    rw [← hA.sectorCalc_mul h.angle_lt h.lt_pi.le hφ (Ideal.mul_mem_left _ f hφ),
      ← hA.sectorCalc_mul h.angle_lt h.lt_pi.le (Ideal.mul_mem_left _ f hφ) hφ, mul_comm φ]
  refine eq_boundedSectorCalc_of_comp h hrange ?_
  ext x; apply LinearMap.ker_eq_bot.mp hkerφ
  change (Tφ.comp ((Tφ.comp (A.boundedSectorCalc h hrange f)).comp
      (A.boundedSectorCalc h hrange g))) x =
    (Tφ.comp (A.sectorCalc ω θ (Complex.bcfZeroExtend (f * g * φ).1))) x
  rw [hreg f, ← ContinuousLinearMap.comp_assoc Tφ, hcomm, ContinuousLinearMap.comp_assoc, hreg g,
    ← hA.sectorCalc_mul h.angle_lt h.lt_pi.le (Ideal.mul_mem_left _ f hφ)
      (Ideal.mul_mem_left _ g hφ),
    ← hA.sectorCalc_mul h.angle_lt h.lt_pi.le hφ (Ideal.mul_mem_left _ (f * g) hφ),
    show (f * φ) * (g * φ) = φ * (f * g * φ) by ring]

namespace HasBoundedHInftyCalculus

variable {A : X →ₗ.[ℂ] X} {ω θ : ℝ}

/-- **Exact constant preservation**: if $\|g(A)\| \le K \|g\|_{H^\infty(\Sigma_\theta)}$ for all
$g \in H^\infty_0(\Sigma_\theta)$, then $\|f(A)\| \le K \|f\|_{H^\infty(\Sigma_\theta)}$ for
every $f \in H^\infty(\Sigma_\theta)$ with the exact same constant $K$. -/
theorem norm_boundedSectorCalc_le [CompleteSpace X] (h : A.HasBoundedHInftyCalculus ω θ)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) {K : ℝ}
    (hbound : ∀ g ∈ Complex.HInftyZeroIdeal θ,
      ‖A.sectorCalc ω θ (Complex.bcfZeroExtend g.1)‖ ≤ K * ‖g‖)
    (f : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    ‖A.boundedSectorCalc h hrange f‖ ≤ K * ‖f‖ := by
  have hθ0 : 0 < θ := lt_of_le_of_lt h.isSectorialOfAngle.nonneg h.angle_lt
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hbound _ (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ h.lt_pi)))
    (norm_pos_iff.mpr (Complex.sectorRegularizer_ne_zero hθ0 h.lt_pi))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg f)) fun y ↦ ?_
  obtain ⟨hy, hle⟩ := mem_domain_and_norm_unboundedSectorCalc_le h hrange hbound f y
  rwa [← boundedSectorCalc_apply A h hrange f ⟨y, hy⟩] at hle

end HasBoundedHInftyCalculus

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- **McIntosh–CDMY characterization of bounded $H^\infty(\Sigma_\theta)$ functional calculus**:
for a dense-range sectorial operator $A$ of angle $\omega$ on a complex Banach space and
$\omega < \theta < \pi$, boundedness of the $H^\infty(\Sigma_\theta)$-calculus is equivalent to
every $f(A)$ having full domain $X$, every $f(A)$ extending to a bounded operator on $X$, and
uniformly bounded extensions $\|f(A)\| \le K \|f\|_{H^\infty(\Sigma_\theta)}$. -/
theorem hasBoundedHInftyCalculus_tfae [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) :
    List.TFAE
      [A.HasBoundedHInftyCalculus ω θ,
       ∀ f : Complex.HInftyBanachAlg (Complex.openSector θ),
         (A.unboundedSectorCalc ω θ hθ f).domain = ⊤,
       ∀ f : Complex.HInftyBanachAlg (Complex.openSector θ),
         ∃ T : X →L[ℂ] X, ∀ x : (A.unboundedSectorCalc ω θ hθ f).domain,
           A.unboundedSectorCalc ω θ hθ f x = T x,
       ∃ K > 0, ∀ f : Complex.HInftyBanachAlg (Complex.openSector θ),
         ∃ T : X →L[ℂ] X, ‖T‖ ≤ K * ‖f‖ ∧
           ∀ x : (A.unboundedSectorCalc ω θ hθ f).domain,
             A.unboundedSectorCalc ω θ hθ f x = T x] := by
  tfae_have 1 → 4 := fun h ↦ by
    obtain ⟨K, hK, hbound⟩ := h.exists_bound
    exact ⟨K, hK, fun f ↦ ⟨A.boundedSectorCalc h hrange f,
      h.norm_boundedSectorCalc_le hrange hbound f,
      fun x ↦ (boundedSectorCalc_apply A h hrange f x).symm⟩⟩
  tfae_have 4 → 3 := fun ⟨_, _, h4⟩ f ↦ let ⟨T, _, hT⟩ := h4 f; ⟨T, hT⟩
  tfae_have 3 → 2 := fun h3 f ↦
    (hA.domain_unboundedSectorCalc_eq_top_iff hωθ hθ hrange f).mpr (h3 f)
  tfae_have 2 → 1 := fun h2 ↦ by
    set φ := Complex.sectorRegularizer θ hθ
    have hφ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ
    have hker := hA.ker_eq_bot_of_dense_range hrange
    have hkerφ := hA.ker_sectorCalc_sectorRegularizer_eq_bot hωθ hθ hker
    set Tφ := A.sectorCalc ω θ (Complex.bcfZeroExtend φ.1)
    choose Φ hΦ using fun f ↦ (hA.domain_unboundedSectorCalc_eq_top_iff hωθ hθ hrange f).mp (h2 f)
    have hTφΦ : ∀ f : Complex.HInftyBanachAlg (Complex.openSector θ),
        Tφ.comp (Φ f) = A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).1) := fun f ↦ by
      ext x; rw [ContinuousLinearMap.comp_apply, ← hΦ f ⟨x, (h2 f) ▸ Submodule.mem_top⟩]
      exact sectorCalc_regularizer_unboundedSectorCalc_apply hkerφ _
    have huniq : ∀ {f : Complex.HInftyBanachAlg (Complex.openSector θ)} {S : X →L[ℂ] X},
        Tφ.comp S = A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).1) → S = Φ f :=
      fun {f S} hS ↦ by
        ext x; apply LinearMap.ker_eq_bot.mp hkerφ
        change (Tφ.comp S) x = (Tφ.comp (Φ f)) x; rw [hS, hTφΦ f]
    let Φlin : Complex.HInftyBanachAlg (Complex.openSector θ) →ₗ[ℂ] (X →L[ℂ] X) :=
      { toFun := Φ
        map_add' := fun f g ↦ (huniq <| by
          rw [ContinuousLinearMap.comp_add, hTφΦ f, hTφΦ g, add_mul,
            sectorCalc_hInfty_add hA hωθ hθ.le
              (Ideal.mul_mem_left _ f hφ) (Ideal.mul_mem_left _ g hφ)]).symm
        map_smul' := fun c f ↦ (huniq <| by
          rw [ContinuousLinearMap.comp_smul, hTφΦ f, smul_mul_assoc,
            sectorCalc_hInfty_smul hA hωθ]; rfl).symm }
    obtain ⟨C, _, hCbound⟩ := exists_norm_sectorCalc_mul_regularizer_le hA hωθ hθ
    let Mφ : Complex.HInftyBanachAlg (Complex.openSector θ) →L[ℂ] (X →L[ℂ] X) :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).1)
          map_add' := fun f g ↦ by
            rw [add_mul, sectorCalc_hInfty_add hA hωθ hθ.le
              (Ideal.mul_mem_left _ f hφ) (Ideal.mul_mem_left _ g hφ)]
          map_smul' := fun c f ↦ by rw [smul_mul_assoc, sectorCalc_hInfty_smul hA hωθ]; rfl }
        C hCbound
    have hgraph_cl : _root_.IsClosed (Φlin.graph :
        Set (Complex.HInftyBanachAlg (Complex.openSector θ) × (X →L[ℂ] X))) := by
      have heq : (Φlin.graph : Set (Complex.HInftyBanachAlg (Complex.openSector θ) × (X →L[ℂ] X))) =
          {p | Tφ.comp p.2 = Mφ p.1} := by
        ext p; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
        exact ⟨fun hp ↦ hp ▸ hTφΦ p.1, fun hp ↦ huniq hp⟩
      rw [heq]; exact isClosed_eq
        ((ContinuousLinearMap.compL ℂ X X X Tφ).continuous.comp continuous_snd)
        (Mφ.continuous.comp continuous_fst)
    obtain ⟨K, hK, hKbound⟩ :=
      SemilinearMapClass.bound_of_continuous Φlin (Φlin.continuous_of_isClosed_graph hgraph_cl)
    rw [hasBoundedHInftyCalculus_iff]
    refine ⟨hA, hωθ, hθ, K, hK, fun f hf ↦ ?_⟩
    have hfeq : A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) = Φ f := by
      have heq := hA.unboundedSectorCalc_eq_sectorCalc hωθ hθ hker hf
      ext x; have hx : x ∈ (A.unboundedSectorCalc ω θ hθ f).domain := (h2 f) ▸ Submodule.mem_top
      rw [← hΦ f ⟨x, hx⟩]
      exact ((LinearPMap.ext_iff.mp heq).2 (x := x) (hf := hx) (hg := Submodule.mem_top)).symm
    rw [hfeq]; exact hKbound f
  tfae_finish

/-- A dense-range sectorial operator $A$ of angle $\omega$ on a complex Banach space admits a
bounded $H^\infty(\Sigma_\theta)$ calculus ($\omega < \theta < \pi$) iff every $f(A)$ has full
domain $X$. -/
theorem forall_domain_unboundedSectorCalc_eq_top_iff [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) :
    (∀ f : Complex.HInftyBanachAlg (Complex.openSector θ),
        (A.unboundedSectorCalc ω θ hθ f).domain = ⊤) ↔
      A.HasBoundedHInftyCalculus ω θ :=
  (hA.hasBoundedHInftyCalculus_tfae hωθ hθ hrange).out 2 1

end IsSectorialOfAngle

end McIntoshCDMY

/-! ### Reflexive reduction of bounded $H^\infty$-calculus -/

section ReflexiveHInftyReduction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- For every sectorial operator $A$ of angle $\omega$, every $f \in H^\infty_0(\Sigma_\theta)$
($\omega < \theta \le \pi$), and every $u \in \ker A$, $f(A) u = 0$. -/
theorem sectorCalc_apply_of_mem_ker [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)} (hf : f ∈ Complex.HInftyZeroIdeal θ)
    {u : X} (hu : u ∈ A.ker) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) u = 0 := by
  by_cases hu0 : u = 0
  · rw [hu0, ContinuousLinearMap.map_zero]
  set θ' : ℝ := (ω + θ) / 2
  have hωθ' : ω < θ' := by dsimp only [θ']; linarith
  have hθ'θ : θ' ≤ θ := by dsimp only [θ']; linarith
  have hθ'π : θ' < Real.pi := by dsimp only [θ']; linarith [hA.lt_pi]
  rw [← hA.sectorCalc_hInftyRestrict hωθ' hθ'θ hθ hf]
  set f' := Complex.hInftyRestrict hθ'θ f
  have hf' := Complex.hInftyRestrict_mem_hInftyZeroIdeal hθ'θ hf
  have hφu : A.sectorCalc ω θ' (Complex.bcfZeroExtend (Complex.sectorRegularizer θ' hθ'π).1) u =
      0 := by
    obtain ⟨v, hv1, hv2⟩ := mem_ker_iff.mp hu
    rw [hv1, hA.sectorCalc_sectorRegularizer_apply_of_mem_domain hωθ' hθ'π v, hv2,
      ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero]
  have hres_ker : ∀ {z : ℂ}, z ∈ A.resolventSet → z ≠ 0 → A.resolvent z u = z⁻¹ • u :=
    fun {z} hz hz0 ↦ by
      obtain ⟨v, hv1, hv2⟩ := mem_ker_iff.mp hu
      have h := resolvent_smul_sub_apply hz v
      rw [hv2, sub_zero, ← hv1, ContinuousLinearMap.map_smul] at h
      simpa only [inv_smul_smul₀ hz0] using congrArg (fun x : X ↦ z⁻¹ • x) h
  have hscalar : ∀ {g : Complex.HInftyBanachAlg (Complex.openSector θ')},
      g ∈ Complex.HInftyZeroIdeal θ' →
        ∃ c : ℂ, A.sectorCalc ω θ' (Complex.bcfZeroExtend g.1) u = c • u := fun {g} hg ↦ by
    set γ : ℝ := (ω + θ') / 2
    have hωγ : ω < γ := by dsimp only [γ]; linarith
    have hγθ' : γ < θ' := by dsimp only [γ]; linarith
    have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
    refine ⟨(2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        (Complex.bcfZeroExtend g.1 (Complex.sectorRay (-γ) t) / (t : ℂ) -
          Complex.bcfZeroExtend g.1 (Complex.sectorRay γ t) / (t : ℂ)), ?_⟩
    rw [sectorCalc_apply_eq_integral hA hωθ' hθ'π.le ⟨hωγ, hγθ'⟩ hg u, mul_smul]
    congr 1; rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hev : ∀ α : ℝ, |α| = γ → rayOp A α (Complex.bcfZeroExtend g.1) t u =
        (Complex.bcfZeroExtend g.1 (Complex.sectorRay α t) / (t : ℂ)) • u := fun α hα ↦ by
      have hres := hA.mem_resolventSet
        (Complex.sectorRay_notMem_closedSector ht (by linarith) (by linarith))
      have hne : Complex.sectorRay α t ≠ 0 :=
        (Complex.mem_openSector_iff.mp
          (Complex.sectorRay_mem_openSector (θ := θ') ht (by linarith))).1
      dsimp only [rayOp]
      rw [_root_.smul_apply, hres_ker hres hne, smul_smul, Complex.sectorRay_def, mul_inv,
        mul_comm (t : ℂ)⁻¹, ← mul_assoc, mul_assoc (Complex.bcfZeroExtend g.1 _),
        mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one, div_eq_mul_inv]
    rw [hev (-γ) (by rw [abs_neg, abs_of_pos hγ0]), hev γ (abs_of_pos hγ0), sub_smul]
  set p : ℕ → Complex.HInftyBanachAlg (Complex.openSector θ') :=
    fun n ↦ sectorRegularizerPow θ' hθ'π (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)
  have hpu : ∀ n : ℕ, A.sectorCalc ω θ' (Complex.bcfZeroExtend (p n).1) u = 0 := fun n ↦ by
    have hpn : p n ∈ Complex.HInftyZeroIdeal θ' :=
      sectorRegularizerPow_mem_hInftyZeroIdeal hθ'π (by positivity)
    obtain ⟨c, hc⟩ := hscalar hpn
    have hpow : ∀ k : ℕ,
        A.sectorCalc ω θ' (Complex.bcfZeroExtend ((p n) ^ (k + 1)).1) u = c ^ (k + 1) • u := by
      intro k; induction k with
      | zero => simpa using hc
      | succ k ih =>
        rw [pow_succ, hA.sectorCalc_mul hωθ' hθ'π.le
            (Ideal.pow_mem_of_mem _ hpn _ (Nat.succ_pos k)) hpn,
          ContinuousLinearMap.comp_apply, hc, ContinuousLinearMap.map_smul, ih, smul_smul,
          mul_comm, ← pow_succ]
    have hzero : c ^ (n + 1) • u = 0 := by
      rw [← hpow n, sectorRegularizerPow_pow_succ θ' hθ'π n, hφu]
    rw [hc, eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hzero).resolve_right hu0), zero_smul]
  have hlim := ((ContinuousLinearMap.apply ℂ X u).continuous.tendsto _).comp
    (tendsto_sectorCalc_mul_regularizerPow hA hωθ' hθ'π hf')
  have hseq0 : ∀ n : ℕ, A.sectorCalc ω θ' (Complex.bcfZeroExtend (p n * f').1) u = 0 := fun n ↦ by
    rw [mul_comm, hA.sectorCalc_mul hωθ' hθ'π.le hf'
        (sectorRegularizerPow_mem_hInftyZeroIdeal hθ'π (by positivity)),
      ContinuousLinearMap.comp_apply, hpu n, ContinuousLinearMap.map_zero]
  exact tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (0 : X))).congr fun n ↦ (hseq0 n).symm)

/-- On $\overline{\mathrm{ran}\, A}$, the Dunford–Riesz calculus of `rangeClosurePart` agrees
with the restriction of the Dunford–Riesz calculus of $A$. -/
theorem sectorCalc_rangeClosurePart_apply [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)} (hf : f ∈ Complex.HInftyZeroIdeal θ)
    (y : (LinearMap.range A.toFun).topologicalClosure) :
    ((A.rangeClosurePart.sectorCalc ω θ (Complex.bcfZeroExtend f.1) y :
        (LinearMap.range A.toFun).topologicalClosure) : X) =
      A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) (y : X) := by
  let Y := (LinearMap.range A.toFun).topologicalClosure
  let ι : Y →L[ℂ] X := Submodule.subtypeL Y
  set γ : ℝ := (ω + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have ⟨hiY1, hiY2⟩ := integrableOn_rayOp_pm hA.isSectorialOfAngle_rangeClosurePart hωγ hγθ hθ
    (Complex.mem_hInftyZeroIdeal_iff.mp hf) f.2.continuousOn
  have hintY : IntegrableOn (fun t ↦ rayOp A.rangeClosurePart (-γ) (Complex.bcfZeroExtend f.1) t y
      - rayOp A.rangeClosurePart γ (Complex.bcfZeroExtend f.1) t y) (Set.Ioi 0) :=
    (ContinuousLinearMap.apply ℂ Y y).integrable_comp (hiY1.sub hiY2)
  change ι (A.rangeClosurePart.sectorCalc ω θ (Complex.bcfZeroExtend f.1) y) = _
  rw [sectorCalc_apply_eq_integral hA.isSectorialOfAngle_rangeClosurePart hωθ hθ ⟨hωγ, hγθ⟩ hf y,
    sectorCalc_apply_eq_integral hA hωθ hθ ⟨hωγ, hγθ⟩ hf (y : X), ι.map_smul]
  congr 1; rw [← ι.integral_comp_comm hintY]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hray_eq : ∀ α : ℝ, |α| = γ →
      ι (rayOp A.rangeClosurePart α (Complex.bcfZeroExtend f.1) t y) =
        rayOp A α (Complex.bcfZeroExtend f.1) t (y : X) := fun α hα ↦ by
    have hres := hA.mem_resolventSet
      (Complex.sectorRay_notMem_closedSector ht (by linarith) (by linarith))
    dsimp only [rayOp]; rw [_root_.smul_apply, _root_.smul_apply, ι.map_smul]
    congr 1; exact resolvent_rangeClosurePart_apply hres y
  rw [ι.map_sub, hray_eq (-γ) (by rw [abs_neg, abs_of_pos hγ0]), hray_eq γ (abs_of_pos hγ0)]

/-- **Reflexive reduction to $\overline{\mathrm{ran}\, A}$**: on a reflexive complex Banach space,
a sectorial operator $A$ of angle $\omega$ admits a bounded $H^\infty(\Sigma_\theta)$ functional
calculus iff its restriction `rangeClosurePart` to $\overline{\mathrm{ran}\, A}$ does. -/
theorem hasBoundedHInftyCalculus_iff_rangeClosurePart (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) {θ : ℝ} :
    A.HasBoundedHInftyCalculus ω θ ↔ A.rangeClosurePart.HasBoundedHInftyCalculus ω θ := by
  let _ : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual href
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨K, hK, hbound⟩ := h.exists_bound
    rw [hasBoundedHInftyCalculus_iff]
    refine ⟨hA.isSectorialOfAngle_rangeClosurePart, h.angle_lt, h.lt_pi, K, hK, fun f hf ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK.le (norm_nonneg f)) fun y ↦ ?_⟩
    calc ‖A.rangeClosurePart.sectorCalc ω θ (Complex.bcfZeroExtend f.1) y‖
        = ‖A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) (y : X)‖ := by
          rw [← hA.sectorCalc_rangeClosurePart_apply h.angle_lt h.lt_pi.le hf y]; rfl
      _ ≤ ‖A.sectorCalc ω θ (Complex.bcfZeroExtend f.1)‖ * ‖(y : X)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖f‖ * ‖y‖ := mul_le_mul_of_nonneg_right (hbound f hf) (norm_nonneg y)
  · obtain ⟨K, hK, hbound⟩ := h.exists_bound
    let P := hA.kerProj href; let M : ℝ := K * (1 + ‖P‖)
    rw [hasBoundedHInftyCalculus_iff]
    refine ⟨hA, h.angle_lt, h.lt_pi, M, mul_pos hK (by positivity), fun f hf ↦
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_pos hK (by positivity)).le (norm_nonneg f)) fun x ↦ ?_⟩
    let y : (LinearMap.range A.toFun).topologicalClosure :=
      ⟨x - P x, hA.sub_kerProj_mem_closure_range href x⟩
    have hfx : A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) x =
        A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) (y : X) := by
      rw [show (y : X) = x - P x from rfl, ContinuousLinearMap.map_sub,
        hA.sectorCalc_apply_of_mem_ker h.angle_lt h.lt_pi.le hf (hA.kerProj_mem_ker href x),
        sub_zero]
    have hy_le : ‖y‖ ≤ (1 + ‖P‖) * ‖x‖ := by
      change ‖x - P x‖ ≤ (1 + ‖P‖) * ‖x‖; linarith [norm_sub_le x (P x), P.le_opNorm x]
    calc ‖A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) x‖
        = ‖A.rangeClosurePart.sectorCalc ω θ (Complex.bcfZeroExtend f.1) y‖ := by
          rw [hfx, ← hA.sectorCalc_rangeClosurePart_apply h.angle_lt h.lt_pi.le hf y]; rfl
      _ ≤ ‖A.rangeClosurePart.sectorCalc ω θ (Complex.bcfZeroExtend f.1)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * ‖f‖) * ((1 + ‖P‖) * ‖x‖) :=
          mul_le_mul (hbound f hf) hy_le (norm_nonneg y) (mul_nonneg hK.le (norm_nonneg f))
      _ = M * ‖f‖ * ‖x‖ := by dsimp only [M]; ring

private lemma sectorCalc_kerProjPerturb_eq [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)} (hf : f ∈ Complex.HInftyZeroIdeal θ) :
    (hA.kerProjPerturb href).sectorCalc ω θ (Complex.bcfZeroExtend f.1) =
      (idComplexPMap.sectorCalc 0 θ (Complex.bcfZeroExtend f.1) 1) • hA.kerProj href +
        A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) := by
  set P := hA.kerProj href; set γ : ℝ := (ω + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  have ⟨hiA1, hiA2⟩ := integrableOn_rayOp_pm hA hωγ hγθ hθ
    (Complex.mem_hInftyZeroIdeal_iff.mp hf) f.2.continuousOn
  have ⟨hi1, hi2⟩ := integrableOn_rayOp_pm isSectorialOfAngle_idComplexPMap hγ0 hγθ hθ
    (Complex.mem_hInftyZeroIdeal_iff.mp hf) f.2.continuousOn
  ext x
  have hfx : A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) (x - P x) =
      A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) x := by
    rw [ContinuousLinearMap.map_sub,
      hA.sectorCalc_apply_of_mem_ker hωθ hθ hf (hA.kerProj_mem_ker href x), sub_zero]
  have hint1 : IntegrableOn (fun t ↦ (rayOp idComplexPMap (-γ) (Complex.bcfZeroExtend f.1) t 1 -
      rayOp idComplexPMap γ (Complex.bcfZeroExtend f.1) t 1) • P x) (Set.Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).integrable_comp (hi1.sub hi2)).smul_const (P x)
  have hint2 : IntegrableOn (fun t ↦ rayOp A (-γ) (Complex.bcfZeroExtend f.1) t (x - P x) -
      rayOp A γ (Complex.bcfZeroExtend f.1) t (x - P x)) (Set.Ioi 0) :=
    (ContinuousLinearMap.apply ℂ X (x - P x)).integrable_comp (hiA1.sub hiA2)
  rw [_root_.add_apply, _root_.smul_apply, ← hfx,
    sectorCalc_apply_eq_integral (hA.isSectorialOfAngle_kerProjPerturb href) hωθ hθ ⟨hωγ, hγθ⟩ hf x,
    sectorCalc_apply_eq_integral isSectorialOfAngle_idComplexPMap hθ0 hθ ⟨hγ0, hγθ⟩ hf (1 : ℂ),
    sectorCalc_apply_eq_integral hA hωθ hθ ⟨hωγ, hγθ⟩ hf (x - P x), smul_assoc, ← smul_add]
  congr 1; rw [← integral_smul_const, ← integral_add hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hpt : ∀ α : ℝ, |α| = γ →
      rayOp (hA.kerProjPerturb href) α (Complex.bcfZeroExtend f.1) t x =
        (rayOp idComplexPMap α (Complex.bcfZeroExtend f.1) t (1 : ℂ)) • P x +
          rayOp A α (Complex.bcfZeroExtend f.1) t (x - P x) := fun α hα ↦ by
    have hnot : Complex.sectorRay α t ∉ Complex.closedSector ω :=
      Complex.sectorRay_notMem_closedSector ht (by linarith) (by linarith)
    have hne1 : Complex.sectorRay α t ≠ 1 := fun h1 ↦
      hnot (h1 ▸ Complex.mem_closedSector_iff.mpr (Or.inr (by simp [hA.nonneg])))
    dsimp only [rayOp]
    rw [_root_.smul_apply, _root_.smul_apply, _root_.smul_apply,
      hA.resolvent_kerProjPerturb_apply href (hA.mem_resolventSet hnot) hne1 x,
      resolvent_eq_of_isResolventAt (isResolventAt_idComplexPMap hne1),
      _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_one,
      smul_add, smul_smul]
  rw [hpt (-γ) (by rw [abs_neg, abs_of_pos hγ0]), hpt γ (abs_of_pos hγ0), sub_smul]; abel

/-- **Reflexive reduction to $A + P$**: on a reflexive complex Banach space, a sectorial operator
$A$ of angle $\omega$ admits a bounded $H^\infty(\Sigma_\theta)$ functional calculus iff its
injective dense-range perturbation `kerProjPerturb` ($A + P$) does. -/
theorem hasBoundedHInftyCalculus_iff_kerProjPerturb (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) {θ : ℝ} :
    A.HasBoundedHInftyCalculus ω θ ↔ (hA.kerProjPerturb href).HasBoundedHInftyCalculus ω θ := by
  let _ : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual href
  have hterm : ∀ {C : ℝ}, (∀ f ∈ Complex.HInftyZeroIdeal θ,
      ‖idComplexPMap.sectorCalc 0 θ (Complex.bcfZeroExtend f.1)‖ ≤ C * ‖f‖) →
      ∀ f ∈ Complex.HInftyZeroIdeal θ,
        ‖(idComplexPMap.sectorCalc 0 θ (Complex.bcfZeroExtend f.1) 1) • hA.kerProj href‖ ≤
          C * ‖hA.kerProj href‖ * ‖f‖ := fun hCb f hf ↦ by
    rw [norm_smul]
    have hid := (idComplexPMap.sectorCalc 0 θ (Complex.bcfZeroExtend f.1)).le_opNorm 1
    rw [norm_one, mul_one] at hid
    exact (mul_le_mul_of_nonneg_right (hid.trans (hCb f hf)) (norm_nonneg _)).trans_eq (by ring)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨K, hK, hbound⟩ := h.exists_bound
    obtain ⟨C, hC, hCb⟩ := (hasBoundedHInftyCalculus_idComplexPMap
      (lt_of_le_of_lt hA.nonneg h.angle_lt) h.lt_pi).exists_bound
    rw [hasBoundedHInftyCalculus_iff]
    refine ⟨hA.isSectorialOfAngle_kerProjPerturb href, h.angle_lt, h.lt_pi,
      C * ‖hA.kerProj href‖ + K, by positivity, fun f hf ↦ ?_⟩
    rw [hA.sectorCalc_kerProjPerturb_eq href h.angle_lt h.lt_pi.le hf]
    exact (norm_add_le _ _).trans ((add_le_add (hterm hCb f hf) (hbound f hf)).trans_eq (by ring))
  · obtain ⟨K, hK, hbound⟩ := h.exists_bound
    obtain ⟨C, hC, hCb⟩ := (hasBoundedHInftyCalculus_idComplexPMap
      (lt_of_le_of_lt hA.nonneg h.angle_lt) h.lt_pi).exists_bound
    rw [hasBoundedHInftyCalculus_iff]
    refine ⟨hA, h.angle_lt, h.lt_pi, C * ‖hA.kerProj href‖ + K, by positivity, fun f hf ↦ ?_⟩
    have hsub : A.sectorCalc ω θ (Complex.bcfZeroExtend f.1) =
        (hA.kerProjPerturb href).sectorCalc ω θ (Complex.bcfZeroExtend f.1) -
          (idComplexPMap.sectorCalc 0 θ (Complex.bcfZeroExtend f.1) 1) • hA.kerProj href := by
      rw [hA.sectorCalc_kerProjPerturb_eq href h.angle_lt h.lt_pi.le hf]; abel
    rw [hsub]
    exact (norm_sub_le _ _).trans ((add_le_add (hbound f hf) (hterm hCb f hf)).trans_eq (by ring))

end IsSectorialOfAngle

end ReflexiveHInftyReduction

/-! ### Imaginary powers $A^{is}$ -/

section ImaginaryPowers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The (in general unbounded) imaginary power $A^{is} = f_s(A)$ of $A$, defined via
`unboundedSectorCalc` on $f_s(z) = z^{is} \in H^\infty(\Sigma_\theta)$ ($\theta < \pi$). -/
noncomputable def imaginaryPower (A : X →ₗ.[ℂ] X) (ω θ s : ℝ) (hθ : θ < Real.pi) :
    X →ₗ.[ℂ] X :=
  A.unboundedSectorCalc ω θ hθ (Complex.imaginaryPowerSymbol θ hθ.le s)

lemma imaginaryPower_def (A : X →ₗ.[ℂ] X) (ω θ s : ℝ) (hθ : θ < Real.pi) :
    A.imaginaryPower ω θ s hθ =
      A.unboundedSectorCalc ω θ hθ (Complex.imaginaryPowerSymbol θ hθ.le s) := by rfl

/-- The bounded imaginary power $A^{is} \in \mathcal{B}(X)$ when $A$ has dense range and admits
a bounded $H^\infty(\Sigma_\theta)$ functional calculus. -/
noncomputable def boundedImaginaryPower [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    (s : ℝ) : X →L[ℂ] X :=
  A.boundedSectorCalc h hrange (Complex.imaginaryPowerSymbol θ h.lt_pi.le s)

lemma boundedImaginaryPower_def [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    (s : ℝ) :
    A.boundedImaginaryPower h hrange s =
      A.boundedSectorCalc h hrange (Complex.imaginaryPowerSymbol θ h.lt_pi.le s) := by rfl

@[simp, grind =]
lemma boundedImaginaryPower_apply [CompleteSpace X] (A : X →ₗ.[ℂ] X) {ω θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) (hrange : Dense (LinearMap.range A.toFun : Set X))
    (s : ℝ) (x : (A.imaginaryPower ω θ s h.lt_pi).domain) :
    A.boundedImaginaryPower h hrange s (x : X) = A.imaginaryPower ω θ s h.lt_pi x :=
  boundedSectorCalc_apply A h hrange (Complex.imaginaryPowerSymbol θ h.lt_pi.le s) x

namespace HasBoundedHInftyCalculus

variable {A : X →ₗ.[ℂ] X} {ω θ : ℝ}

/-- If a dense-range sectorial operator $A$ admits a bounded $H^\infty(\Sigma_\theta)$ calculus,
then every imaginary power $A^{is}$ ($s \in \mathbb{R}$) has full domain $X$. -/
theorem domain_imaginaryPower_eq_top [CompleteSpace X] (h : A.HasBoundedHInftyCalculus ω θ)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) (s : ℝ) :
    (A.imaginaryPower ω θ s h.lt_pi).domain = ⊤ :=
  h.domain_unboundedSectorCalc_eq_top hrange (Complex.imaginaryPowerSymbol θ h.lt_pi.le s)

/-- Norm bound on bounded imaginary powers: if $\|g(A)\| \le K \|g\|_{H^\infty(\Sigma_\theta)}$
on $H^\infty_0(\Sigma_\theta)$, then $\|A^{is}\| \le K e^{\theta |s|}$ for every
$s \in \mathbb{R}$. -/
theorem norm_boundedImaginaryPower_le [CompleteSpace X] (h : A.HasBoundedHInftyCalculus ω θ)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) {K : ℝ}
    (hbound : ∀ g ∈ Complex.HInftyZeroIdeal θ,
      ‖A.sectorCalc ω θ (Complex.bcfZeroExtend g.1)‖ ≤ K * ‖g‖) (s : ℝ) :
    ‖A.boundedImaginaryPower h hrange s‖ ≤ K * Real.exp (θ * |s|) := by
  have hθ0 : 0 < θ := lt_of_le_of_lt h.isSectorialOfAngle.nonneg h.angle_lt
  rw [boundedImaginaryPower_def, ← Complex.norm_imaginaryPowerSymbol hθ0 h.lt_pi.le s]
  exact h.norm_boundedSectorCalc_le hrange hbound _

/-- The zeroth bounded imaginary power is the identity: $A^{i\cdot 0} = I$. -/
@[simp]
lemma boundedImaginaryPower_zero [CompleteSpace X] (h : A.HasBoundedHInftyCalculus ω θ)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) :
    A.boundedImaginaryPower h hrange 0 = ContinuousLinearMap.id ℂ X := by
  rw [boundedImaginaryPower_def,
    show Complex.imaginaryPowerSymbol θ h.lt_pi.le 0 = 1 by
      ext z; simp [Complex.coe_imaginaryPowerSymbol_apply],
    boundedSectorCalc_one]

/-- Group law for bounded imaginary powers: $A^{i(s+t)} = A^{is} \circ A^{it}$. -/
theorem boundedImaginaryPower_add [CompleteSpace X] (h : A.HasBoundedHInftyCalculus ω θ)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) (s t : ℝ) :
    A.boundedImaginaryPower h hrange (s + t) =
      (A.boundedImaginaryPower h hrange s).comp (A.boundedImaginaryPower h hrange t) := by
  rw [boundedImaginaryPower_def, boundedImaginaryPower_def, boundedImaginaryPower_def,
    ← boundedSectorCalc_mul]
  congr 1; ext z
  simp only [Subalgebra.coe_mul, FunLike.coe_mul, Pi.mul_apply,
    Complex.coe_imaginaryPowerSymbol_apply]
  rw [Complex.ofReal_add, add_mul, Complex.cpow_add _ _ (Complex.mem_openSector_iff.mp z.2).1]

end HasBoundedHInftyCalculus

end ImaginaryPowers

/-! ### Non-vacuity positive and negative witnesses -/

section Witnesses

/-- Positive witness: `diagOneTwoPMap` ($\mathrm{diag}(1, 2)$ on $\mathbb{C}^2$) has dense range. -/
theorem dense_range_diagOneTwoPMap :
    Dense (LinearMap.range diagOneTwoPMap.toFun : Set (EuclideanSpace ℂ (Fin 2))) :=
  isSectorialOfAngle_diagOneTwoPMap.ker_eq_bot_iff_dense_range_hilbert.mp ker_diagOneTwoPMap

/-- Positive witness: for every $0 < \theta < \pi$ and $f \in H^\infty(\Sigma_\theta)$,
$f(\mathrm{diag}(1, 2))$ has full domain. -/
theorem domain_unboundedSectorCalc_diagOneTwoPMap {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    (diagOneTwoPMap.unboundedSectorCalc 0 θ hθ f).domain = ⊤ :=
  (hasBoundedHInftyCalculus_diagOneTwoPMap hθ0 hθ).domain_unboundedSectorCalc_eq_top
    dense_range_diagOneTwoPMap f

/-- Positive witness: `diagOneTwoPMap` admits everywhere-defined bounded imaginary powers with
exponential norm bound $K e^{\theta |s|}$ for every $0 < \theta < \pi$. -/
theorem boundedImaginaryPower_diagOneTwoPMap_norm_le {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    ∃ K > 0, ∀ s : ℝ,
      (diagOneTwoPMap.imaginaryPower 0 θ s hθ).domain = ⊤ ∧
        ‖diagOneTwoPMap.boundedImaginaryPower (hasBoundedHInftyCalculus_diagOneTwoPMap hθ0 hθ)
            dense_range_diagOneTwoPMap s‖ ≤ K * Real.exp (θ * |s|) := by
  have h := hasBoundedHInftyCalculus_diagOneTwoPMap hθ0 hθ
  obtain ⟨K, hK, hbound⟩ := h.exists_bound
  exact ⟨K, hK, fun s ↦ ⟨h.domain_imaginaryPower_eq_top dense_range_diagOneTwoPMap s,
    h.norm_boundedImaginaryPower_le dense_range_diagOneTwoPMap hbound s⟩⟩

/-- Positive witness: `diagOneTwoPMap.rangeClosurePart` admits a bounded $H^\infty(\Sigma_\theta)$
functional calculus for every $0 < \theta < \pi$. -/
theorem hasBoundedHInftyCalculus_rangeClosurePart_diagOneTwoPMap {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    diagOneTwoPMap.rangeClosurePart.HasBoundedHInftyCalculus 0 θ :=
  (isSectorialOfAngle_diagOneTwoPMap.hasBoundedHInftyCalculus_iff_rangeClosurePart
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional).mp
    (hasBoundedHInftyCalculus_diagOneTwoPMap hθ0 hθ)

/-- Positive witness: `diagOneTwoPMap.kerProjPerturb` admits a bounded $H^\infty(\Sigma_\theta)$
functional calculus for every $0 < \theta < \pi$. -/
theorem hasBoundedHInftyCalculus_kerProjPerturb_diagOneTwoPMap {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    (isSectorialOfAngle_diagOneTwoPMap.kerProjPerturb
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional).HasBoundedHInftyCalculus
      0 θ :=
  (isSectorialOfAngle_diagOneTwoPMap.hasBoundedHInftyCalculus_iff_kerProjPerturb
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional).mp
    (hasBoundedHInftyCalculus_diagOneTwoPMap hθ0 hθ)

/-- Negative witness: on any nontrivial complex normed space `X`, `negIdPMap X` fails to admit a
bounded $H^\infty(\Sigma_\theta)$ functional calculus for all $\omega, \theta$. -/
theorem not_hasBoundedHInftyCalculus_and_not_isSectorial_negIdPMap (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X] (ω θ : ℝ) :
    ¬ (negIdPMap X).IsSectorialOfAngle ω ∧ ¬ (negIdPMap X).HasBoundedHInftyCalculus ω θ :=
  ⟨not_isSectorialOfAngle_negIdPMap X ω, not_hasBoundedHInftyCalculus_negIdPMap X ω θ⟩

end Witnesses

end LinearPMap
