module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.SecantLocal
public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.FlexFiniteness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.DSlope

/-!
# Secant 1-Form Pointwise Value, Chart Covariance, and Acnode Asymptotic

This module defines the avoided finite set `secantAvoidSet C`, the real acnode representatives
`acnodePts C Q`, the pointwise secant 1-form value `secantVal C Q y L` on `LocalImmersion`s,
its chart covariance `secantVal_change`, the single-chart continuity lifting helper
`hcont_of_single_immersion`, and the exact local asymptotic `secantVal_acnode_local` at isolated
real node branches (acnodes).
-/

public section

open scoped Topology ComplexConjugate Matrix LinearAlgebra.Projectivization Manifold
open Filter Metric Set MvPolynomial

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### Avoided finite set, acnode representatives, and reality criterion -/

/-- The finite set of complex projective points avoided by the reference line `L₀ = {X₁ = 0}`:
all complex singular points and all real inflection points. -/
noncomputable def secantAvoidSet (C : NodalPlaneCurve) : Set (ℙ ℂ (Fin 3 → ℂ)) :=
  _root_.AlgebraicGeometry.projComplexSingularSet C.F ∪
    Projectivization.embedReal '' _root_.AlgebraicGeometry.realFlexSet C.F

theorem mem_secantAvoidSet {C : NodalPlaneCurve} {p : ℙ ℂ (Fin 3 → ℂ)} :
    p ∈ secantAvoidSet C ↔
      p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F ∨
        p ∈ Projectivization.embedReal '' _root_.AlgebraicGeometry.realFlexSet C.F := Iff.rfl

theorem secantAvoidSet_finite (C : NodalPlaneCurve)
    (hflex_simple : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      eval v C.F = 0 → ¬ IsSingularPoint C.F v →
        eval v (firstPolar w C.F) = 0 → hessianQuad C.F v w = 0 → cubicDirDeriv C.F v w ≠ 0)
    (hnode_uninflected : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      IsSingularPoint C.F v → hessianQuad C.F v w = 0 → cubicDirDeriv C.F v w ≠ 0) :
    (secantAvoidSet C).Finite :=
  C.hfin_sing.union ((C.finite_realFlexSet hflex_simple hnode_uninflected).image _)

theorem GenericSecantFrame.havoids_QC {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {v : Fin 3 → ℂ} (hv : v ≠ 0)
    {hv' : Q.QC.1.mulVec v ≠ 0} (hmem : Projectivization.mk ℂ (Q.QC.1.mulVec v) hv' ∈ S) :
    v 1 ≠ 0 := by
  refine Q.havoids v hv ?_
  have heq : Projectivization.mk ℂ ((Q.M.1.map (algebraMap ℝ ℂ)).mulVec v)
      (by rwa [← Q.QC_val]) = Projectivization.mk ℂ (Q.QC.1.mulVec v) hv' :=
    (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [Q.QC_val]⟩
  rwa [heq]

theorem isolatedRealNodeSet_finite (C : NodalPlaneCurve) :
    (_root_.AlgebraicGeometry.isolatedRealNodeSet C.F).Finite := by
  have himg : Projectivization.embedReal '' _root_.AlgebraicGeometry.isolatedRealNodeSet C.F ⊆
      _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
    rintro _ ⟨pR, hpR, rfl⟩
    induction pR using Projectivization.ind with | h v hv =>
    have hs := (_root_.AlgebraicGeometry.mem_isolatedRealNodeSet_mk C.hF v hv).mp hpR
    exact _root_.AlgebraicGeometry.embedReal_mem_projComplexSingularSet_of_isSingularPoint
      C.hF hv hs.1
  exact (C.hfin_sing.subset himg).of_finite_image Projectivization.embedReal_injective.injOn

private theorem exists_real_rep (pR : ℙ ℝ (Fin 3 → ℝ)) :
    ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), pR = Projectivization.mk ℝ v hv := by
  induction pR using Projectivization.ind with | h v hv => exact ⟨v, hv, rfl⟩

/-- Real representative in `Q`-coordinates for an isolated real node `pR`. -/
noncomputable def acnodeRep {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) (pR : ℙ ℝ (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  Q.M⁻¹.1.mulVec (Classical.choose (exists_real_rep pR))

@[simp]
theorem acnodeRep_ne_zero {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) (pR : ℙ ℝ (Fin 3 → ℝ)) :
    acnodeRep Q pR ≠ 0 := by
  intro h0
  have hv_ne : Classical.choose (exists_real_rep pR) ≠ 0 :=
    (Classical.choose_spec (exists_real_rep pR)).1
  have h1 := congrArg Q.M.1.mulVec h0
  simp only [acnodeRep, Matrix.mulVec_mulVec, show Q.M.1 * Q.M⁻¹.1 = 1 from Q.M.mul_inv,
    Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact hv_ne h1

theorem acnodeRep_mulVec_mk {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) (pR : ℙ ℝ (Fin 3 → ℝ))
    (hne : Q.M.1.mulVec (acnodeRep Q pR) ≠ 0) :
    Projectivization.mk ℝ (Q.M.1.mulVec (acnodeRep Q pR)) hne = pR := by
  have heq : Q.M.1.mulVec (acnodeRep Q pR) = Classical.choose (exists_real_rep pR) := by
    simp only [acnodeRep, Matrix.mulVec_mulVec, show Q.M.1 * Q.M⁻¹.1 = 1 from Q.M.mul_inv,
      Matrix.one_mulVec]
  have hmk := (Classical.choose_spec (exists_real_rep pR)).2
  conv_rhs => rw [hmk]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simp [heq]⟩

/-- Finite set of nonzero real representatives in `Q`-coordinates for `isolatedRealNodeSet`. -/
noncomputable def acnodePts (C : NodalPlaneCurve) {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) : Finset (Fin 3 → ℝ) :=
  (isolatedRealNodeSet_finite C).toFinset.image (acnodeRep Q)

theorem acnodePts_ne_zero (C : NodalPlaneCurve) {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) :
    ∀ v ∈ acnodePts C Q, v ≠ 0 := by
  intro v hv
  obtain ⟨pR, -, rfl⟩ := Finset.mem_image.mp hv
  exact acnodeRep_ne_zero Q pR

theorem mulVec_QC_ofReal {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) (v : Fin 3 → ℝ) :
    Q.QC.1.mulVec (Complex.ofRealHom ∘ v) = Complex.ofRealHom ∘ (Q.M.1.mulVec v) := by
  ext k
  rw [Q.QC_val]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem acnodePts_pairwise_not_collinear {C : NodalPlaneCurve}
    {S : Set (ℙ ℂ (Fin 3 → ℂ))} (Q : GenericSecantFrame C S)
    {pR₁ pR₂ : ℙ ℝ (Fin 3 → ℝ)} (hne : pR₁ ≠ pR₂) (c : ℂ) :
    Complex.ofRealHom ∘ acnodeRep Q pR₁ ≠
      c • (Complex.ofRealHom ∘ acnodeRep Q pR₂) := by
  intro heq
  have hmul := congrArg Q.QC.1.mulVec heq
  rw [Matrix.mulVec_smul, mulVec_QC_ofReal, mulVec_QC_ofReal] at hmul
  have hv₁ : Q.M.1.mulVec (acnodeRep Q pR₁) ≠ 0 := fun h0 ↦ acnodeRep_ne_zero Q pR₁ (by
    have h1 := congrArg Q.M⁻¹.1.mulVec h0
    simp [Matrix.mulVec_mulVec] at h1)
  have hv₂ : Q.M.1.mulVec (acnodeRep Q pR₂) ≠ 0 := fun h0 ↦ acnodeRep_ne_zero Q pR₂ (by
    have h1 := congrArg Q.M⁻¹.1.mulVec h0
    simp [Matrix.mulVec_mulVec] at h1)
  have hv₁C : Complex.ofRealHom ∘ (Q.M.1.mulVec (acnodeRep Q pR₁)) ≠ 0 := fun h0 ↦ hv₁
    (funext fun k ↦ by simpa using congr_fun h0 k)
  have hmk : Projectivization.embedReal pR₁ = Projectivization.embedReal pR₂ := by
    have h1 : Projectivization.embedReal pR₁ =
        Projectivization.mk ℂ
          (Complex.ofRealHom ∘ Q.M.1.mulVec (acnodeRep Q pR₁)) hv₁C := by
      conv_lhs => rw [← acnodeRep_mulVec_mk Q pR₁ hv₁]
      rw [Projectivization.embedReal_mk]
    have hv₂C : Complex.ofRealHom ∘ (Q.M.1.mulVec (acnodeRep Q pR₂)) ≠ 0 := fun h0 ↦ hv₂
      (funext fun k ↦ by simpa using congr_fun h0 k)
    have h2 : Projectivization.embedReal pR₂ =
        Projectivization.mk ℂ
          (Complex.ofRealHom ∘ Q.M.1.mulVec (acnodeRep Q pR₂)) hv₂C := by
      conv_lhs => rw [← acnodeRep_mulVec_mk Q pR₂ hv₂]
      rw [Projectivization.embedReal_mk]
    rw [h1, h2]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, hmul.symm⟩
  exact hne (Projectivization.embedReal_injective hmk)

theorem acnodeRep_inj {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) : Function.Injective (acnodeRep Q) := by
  intro p₁ p₂ h
  by_contra hne
  exact acnodePts_pairwise_not_collinear Q hne 1 (by simp [h])

theorem acnodeDamping_eq_zero_iff_isolated {C : NodalPlaneCurve}
    {S : Set (ℙ ℂ (Fin 3 → ℂ))} (Q : GenericSecantFrame C S)
    {y : C.Normalization} (L : C.LocalImmersion y) :
    acnodeDamping (acnodePts C Q) (secantLift Q L.γ 0) = 0 ↔
      ∃ pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
        C.resolve y = Projectivization.embedReal pR := by
  have hw0_ne : secantLift Q L.γ 0 ≠ 0 := (secantLift_props Q L).2.1
  rw [acnodeDamping_eq_zero_iff (acnodePts_ne_zero C Q) hw0_ne]
  constructor
  · rintro ⟨v, hv, c, hc⟩
    obtain ⟨pR, hpR, rfl⟩ := Finset.mem_image.mp hv
    have hpR_mem : pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F :=
      (isolatedRealNodeSet_finite C).mem_toFinset.mp hpR
    refine ⟨pR, hpR_mem, ?_⟩
    have hmul := congrArg Q.QC.1.mulVec hc
    rw [secantLift_mulVec_QC, Matrix.mulVec_smul, mulVec_QC_ofReal] at hmul
    have hv_ne : Q.M.1.mulVec (acnodeRep Q pR) ≠ 0 := fun h0 ↦ acnodeRep_ne_zero Q pR (by
      have h1 := congrArg Q.M⁻¹.1.mulVec h0
      simp [Matrix.mulVec_mulVec] at h1)
    have hmk_r : Projectivization.embedReal pR =
        Projectivization.mk ℂ (Complex.ofRealHom ∘ Q.M.1.mulVec (acnodeRep Q pR))
          (fun h0 ↦ hv_ne (funext fun k ↦ by simpa using congr_fun h0 k)) := by
      conv_lhs => rw [← acnodeRep_mulVec_mk Q pR hv_ne]
      rw [Projectivization.embedReal_mk]
    rw [← L.hγ0_eq, hmk_r]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, hmul.symm⟩
  · rintro ⟨pR, hpR, hres⟩
    have hv_ne : Q.M.1.mulVec (acnodeRep Q pR) ≠ 0 := fun h0 ↦ acnodeRep_ne_zero Q pR (by
      have h1 := congrArg Q.M⁻¹.1.mulVec h0
      simp [Matrix.mulVec_mulVec] at h1)
    have hvC_ne : Complex.ofRealHom ∘ (Q.M.1.mulVec (acnodeRep Q pR)) ≠ 0 := fun h0 ↦ hv_ne
      (funext fun k ↦ by simpa using congr_fun h0 k)
    have hmk_r : Projectivization.embedReal pR =
        Projectivization.mk ℂ
          (Complex.ofRealHom ∘ Q.M.1.mulVec (acnodeRep Q pR)) hvC_ne := by
      conv_lhs => rw [← acnodeRep_mulVec_mk Q pR hv_ne]
      rw [Projectivization.embedReal_mk]
    have hmk : Projectivization.mk ℂ (L.γ 0) L.hγ0_ne =
        Projectivization.mk ℂ
          (Complex.ofRealHom ∘ Q.M.1.mulVec (acnodeRep Q pR)) hvC_ne := by
      rw [L.hγ0_eq, hres, hmk_r]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
    refine ⟨acnodeRep Q pR,
      Finset.mem_image.mpr ⟨pR, (isolatedRealNodeSet_finite C).mem_toFinset.mpr hpR, rfl⟩,
      c, ?_⟩
    have h1 := congrArg Q.QC⁻¹.1.mulVec hc
    rw [← mulVec_QC_ofReal Q, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul, Matrix.one_mulVec] at h1
    rw [secantLift_apply]
    exact h1.symm

/-- Algebraic reality criterion: `[v] ∈ ℙ²(ℂ)` lies in `range embedReal` iff
`v × conj v = 0`. -/
theorem mem_range_embedReal_iff_wedge3_eq_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Set.range (Projectivization.embedReal (σ := Fin 3)) ↔
      wedge3 v (fun k ↦ conj (v k)) = 0 := by
  constructor
  · rintro ⟨pR, hpR⟩
    induction pR using Projectivization.ind with | h u hu =>
    rw [Projectivization.embedReal_mk] at hpR
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hpR
    have hc_ne : c ≠ 0 := fun h0 ↦ hu (funext fun k ↦ by
      have hk := congr_fun hc k; simpa [h0] using hk.symm)
    have hconj : (fun k ↦ conj (v k)) = (c / conj c) • v := by
      ext k
      have hk : c * v k = (u k : ℂ) := by simpa using congr_fun hc k
      have hck : conj c * conj (v k) = (u k : ℂ) := by
        have := congrArg conj hk; simpa using this
      have hcc : conj c ≠ 0 := (map_ne_zero _).mpr hc_ne
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hcc]
      linear_combination hck - hk
    rw [hconj, wedge3_smul_right, wedge3_self, smul_zero]
  · intro hw0
    have hnot : ¬ LinearIndependent ℂ ![v, fun k ↦ conj (v k)] := by
      rw [← wedge3_ne_zero_iff_linearIndependent]; exact not_not.mpr hw0
    have hdep : ∃ lam : ℂ, (fun k ↦ conj (v k)) = lam • v := by
      by_contra hno
      apply hnot
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      by_cases hg1 : g 1 = 0
      · rw [hg1, zero_smul, add_zero] at hg
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hv
        intro i; fin_cases i <;> assumption
      · exfalso; apply hno; refine ⟨-(g 0 / g 1), ?_⟩
        ext k
        have hk := congr_fun hg k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        field_simp [hg1]; linear_combination hk
    obtain ⟨lam, hlam⟩ := hdep
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, v k₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    let w : Fin 3 → ℂ := (v k₀)⁻¹ • v
    have hw_real : ∀ k : Fin 3, conj (w k) = w k := fun k ↦ by
      have hlam_k0 : conj (v k₀) = lam * v k₀ := by simpa using congr_fun hlam k₀
      have hlam_k : conj (v k) = lam * v k := by simpa using congr_fun hlam k
      have hc0 : conj (v k₀)⁻¹ * lam = (v k₀)⁻¹ := by
        have hck0 : conj (v k₀) ≠ 0 := (map_ne_zero _).mpr hk₀
        rw [map_inv₀]
        field_simp [hk₀, hck0]
        linear_combination hlam_k0.symm
      simp only [w, Pi.smul_apply, smul_eq_mul, map_mul, hlam_k, ← mul_assoc, hc0]
    let u : Fin 3 → ℝ := fun k ↦ (w k).re
    have hu_eq : Complex.ofRealHom ∘ u = w := by
      ext k
      simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, u]
      exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp (hw_real k)])
    have hu_ne : u ≠ 0 := fun h0 ↦ hk₀ (by
      have hwk0 : w k₀ = 1 := by simp [w, inv_mul_cancel₀ hk₀]
      have h1 := congr_fun hu_eq k₀
      rw [h0] at h1
      simp only [Function.comp_apply, Pi.zero_apply, map_zero, hwk0] at h1
      exact absurd h1 zero_ne_one)
    refine ⟨Projectivization.mk ℝ u hu_ne, ?_⟩
    rw [Projectivization.embedReal_mk]
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(v k₀)⁻¹, ?_⟩
    simpa [w] using hu_eq.symm

theorem mem_range_embedReal_secantLift_iff {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Set.range (Projectivization.embedReal (σ := Fin 3)) ↔
      wedge3 (Q.QC⁻¹.1.mulVec v) (fun k ↦ conj (Q.QC⁻¹.1.mulVec v k)) = 0 := by
  have hw_ne : Q.QC⁻¹.1.mulVec v ≠ 0 := fun h0 ↦ hv (by
    have h1 := congrArg Q.QC.1.mulVec h0
    simpa [Matrix.mulVec_mulVec] using h1)
  rw [← mem_range_embedReal_iff_wedge3_eq_zero hw_ne]
  constructor
  · rintro ⟨pR, hpR⟩
    induction pR using Projectivization.ind with | h u hu =>
    rw [Projectivization.embedReal_mk] at hpR
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hpR
    let u' : Fin 3 → ℝ := Q.M⁻¹.1.mulVec u
    have hu'_ne : u' ≠ 0 := fun h0 ↦ hu (by
      have h1 := congrArg Q.M.1.mulVec h0
      simpa [u', Matrix.mulVec_mulVec] using h1)
    refine ⟨Projectivization.mk ℝ u' hu'_ne, ?_⟩
    rw [Projectivization.embedReal_mk]
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, ?_⟩
    have h1 := congrArg Q.QC⁻¹.1.mulVec hc
    rw [Matrix.mulVec_smul] at h1
    have h2 : Q.QC⁻¹.1.mulVec (Complex.ofRealHom ∘ u) = Complex.ofRealHom ∘ u' := by
      have h3 := mulVec_QC_ofReal Q u'
      have h4 : Q.M.1.mulVec u' = u := by simp [u', Matrix.mulVec_mulVec]
      rw [h4] at h3
      have h5 := congrArg Q.QC⁻¹.1.mulVec h3.symm
      simpa [Matrix.mulVec_mulVec] using h5
    rwa [h2] at h1
  · rintro ⟨pR, hpR⟩
    induction pR using Projectivization.ind with | h u hu =>
    rw [Projectivization.embedReal_mk] at hpR
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hpR
    let u' : Fin 3 → ℝ := Q.M.1.mulVec u
    have hu'_ne : u' ≠ 0 := fun h0 ↦ hu (by
      have h1 := congrArg Q.M⁻¹.1.mulVec h0
      simpa [u', Matrix.mulVec_mulVec] using h1)
    refine ⟨Projectivization.mk ℝ u' hu'_ne, ?_⟩
    rw [Projectivization.embedReal_mk]
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, ?_⟩
    have h1 := congrArg Q.QC.1.mulVec hc
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      show Q.QC.1 * Q.QC⁻¹.1 = 1 from Q.QC.mul_inv, Matrix.one_mulVec, mulVec_QC_ofReal] at h1
    exact h1

/-- Third derivative commutes with `secantLift`. -/
theorem secantLift_deriv3_eq {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {γ : ℂ → Fin 3 → ℂ} {z₀ : ℂ}
    (hγ : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ γ z k) z₀) :
    deriv (deriv (deriv (secantLift Q γ))) z₀ =
      Q.QC⁻¹.1.mulVec (deriv (deriv (deriv γ)) z₀) := by
  have hγ_all : ∀ᶠ z in 𝓝 z₀, ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ γ u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hγ k).eventually_analyticAt
  have hdγ_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv γ z k) z₀ := fun k ↦
    ((hγ k).deriv).congr (hγ_all.mono fun z hz ↦
      (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
  have hdγ_all : ∀ᶠ z in 𝓝 z₀, ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ deriv γ u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hdγ_an k).eventually_analyticAt
  have hd2γ_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv (deriv γ) z k) z₀ := fun k ↦
    ((hdγ_an k).deriv).congr (hdγ_all.mono fun z hz ↦
      (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
  have hev2 : deriv (deriv (secantLift Q γ)) =ᶠ[𝓝 z₀] secantLift Q (deriv (deriv γ)) :=
    hγ_all.mono fun z hz ↦
      (secantLift_deriv2_eq Q hz).trans (secantLift_apply Q (deriv (deriv γ)) z).symm
  rw [hev2.deriv_eq, secantLift_deriv_eq Q hd2γ_an]

/-- `det3C` transforms by `M.det` under a `3 × 3` matrix action `M.mulVec`. -/
theorem det3C_mulVec_eq (M : Matrix (Fin 3) (Fin 3) ℂ) (a b c : Fin 3 → ℂ) :
    det3C (M.mulVec a) (M.mulVec b) (M.mulVec c) = M.det * det3C a b c := by
  simp only [det3C_eq, Matrix.det_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-! ### Pointwise local value `secantVal` and chart covariance -/

/-- Pointwise evaluation of the secant 1-form on a `LocalImmersion L` at `y`:
* non-real point: `acnodeDamping * secantRaw`,
* isolated real node (acnode): `0`,
* smooth real point or real crunode: `acnodeDamping * secantRealVal`. -/
noncomputable def secantVal (C : NodalPlaneCurve) {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) (y : C.Normalization) (L : C.LocalImmersion y) : ℂ := by
  classical
  exact
    let w := secantLift Q L.γ
    if C.resolve y ∉ Set.range (Projectivization.embedReal (σ := Fin 3)) then
      (acnodeDamping (acnodePts C Q) (w 0) : ℂ) *
        secantRaw (LinearMap.proj 1) (w 0) (deriv w 0)
    else if ∃ pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
        C.resolve y = Projectivization.embedReal pR then
      0
    else
      (acnodeDamping (acnodePts C Q) (w 0) : ℂ) *
        secantRealVal (LinearMap.proj 1) (w 0) (deriv w 0) (deriv (deriv w) 0)

theorem secantVal_of_not_real (C : NodalPlaneCurve) {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {y : C.Normalization} (L : C.LocalImmersion y)
    (hnr : C.resolve y ∉ Set.range (Projectivization.embedReal (σ := Fin 3))) :
    secantVal C Q y L =
      (acnodeDamping (acnodePts C Q) (secantLift Q L.γ 0) : ℂ) *
        secantRaw (LinearMap.proj 1) (secantLift Q L.γ 0) (deriv (secantLift Q L.γ) 0) := by
  unfold secantVal; dsimp only; split_ifs; rfl

theorem secantVal_of_isolated (C : NodalPlaneCurve) {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {y : C.Normalization} (L : C.LocalImmersion y)
    (hiso : ∃ pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
      C.resolve y = Projectivization.embedReal pR) :
    secantVal C Q y L = 0 := by
  have hreal : C.resolve y ∈ Set.range (Projectivization.embedReal (σ := Fin 3)) := by
    obtain ⟨pR, _, hres⟩ := hiso; exact ⟨pR, hres.symm⟩
  unfold secantVal; dsimp only; split_ifs; rfl

theorem secantVal_of_real_not_isolated (C : NodalPlaneCurve) {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {y : C.Normalization} (L : C.LocalImmersion y)
    (hreal : C.resolve y ∈ Set.range (Projectivization.embedReal (σ := Fin 3)))
    (hniso : ¬ ∃ pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
      C.resolve y = Projectivization.embedReal pR) :
    secantVal C Q y L =
      (acnodeDamping (acnodePts C Q) (secantLift Q L.γ 0) : ℂ) *
        secantRealVal (LinearMap.proj 1) (secantLift Q L.γ 0)
          (deriv (secantLift Q L.γ) 0) (deriv (deriv (secantLift Q L.γ)) 0) := by
  unfold secantVal; dsimp only; split_ifs; rfl

/-- Existence of a real-symmetric `LocalImmersion` at every real non-acnode point `y`. -/
theorem exists_realSymmetric_immersion {C : NodalPlaneCurve} {y : C.Normalization}
    (hreal : C.resolve y ∈ Set.range (Projectivization.embedReal (σ := Fin 3)))
    (hniso : ¬ ∃ pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
      C.resolve y = Projectivization.embedReal pR) :
    ∃ L : C.LocalImmersion y,
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, L.γ (conj z) k = conj (L.γ z k) := by
  obtain ⟨pR, hpR⟩ := hreal
  induction y using TauCeti.PunctureFilling.induction with
  | incl q =>
    rw [C.resolve_incl] at hpR
    exact C.exists_realLocalImmersion_smooth hpR.symm
  | center i =>
    rw [C.resolve_center] at hpR
    obtain ⟨L, -, hreal_br⟩ := C.exists_nodeBranchImmersion i
    have hpR_not : pR ∉ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F :=
      fun hiso ↦ hniso ⟨pR, hiso, by rw [C.resolve_center, hpR]⟩
    exact ⟨L, (hreal_br pR hpR.symm).2 hpR_not⟩

/-- Second-order jet comparison for two `LocalImmersion`s at the same point `y`. -/
theorem immersion_jet_change {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {y : C.Normalization} (L₁ L₂ : C.LocalImmersion y) :
    let h : ℂ → ℂ := L₁.φ.1.symm ≫ₕ L₂.φ.1
    let w₁ := secantLift Q L₁.γ
    let w₂ := secantLift Q L₂.γ
    ∃ (lam lam' lam'' mu : ℂ), lam ≠ 0 ∧
      w₂ 0 = lam • w₁ 0 ∧
      deriv w₂ 0 = lam' • w₁ 0 + (lam * (deriv h 0)⁻¹) • deriv w₁ 0 ∧
      deriv (deriv w₂) 0 = lam'' • w₁ 0 + mu • deriv w₁ 0 +
        (lam * ((deriv h 0)⁻¹) ^ 2) • deriv (deriv w₁) 0 := by
  intro h w₁ w₂
  obtain ⟨hh_an0, hh00, hh'_ne0, c, hc_an, hc0_ne, hrel_ev, _⟩ :=
    immersion_lift_change L₁ L₂
  have hh_an : AnalyticAt ℂ h 0 := hh_an0
  have hh0 : h 0 = 0 := hh00
  have hh'_ne : deriv h 0 ≠ 0 := hh'_ne0
  have hw₁_an := secantLift_analyticAt Q L₁.hγ_anal
  have hw₂_an := secantLift_analyticAt Q L₂.hγ_anal
  have hw_rel : ∀ᶠ z in 𝓝 (0 : ℂ), w₂ (h z) = c z • w₁ z := by
    filter_upwards [hrel_ev] with z hz
    dsimp only [h, w₁, w₂]
    rw [secantLift_apply, secantLift_apply, hz, Matrix.mulVec_smul]
  have hw_all₁ :
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w₁ u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hw₁_an k).eventually_analyticAt
  have hw_all₂ :
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w₂ u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hw₂_an k).eventually_analyticAt
  have hdw₂_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv w₂ z k) 0 := fun k ↦
    ((hw₂_an k).deriv).congr (hw_all₂.mono fun z hz ↦
      (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
  have hdw₁_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv w₁ z k) 0 := fun k ↦
    ((hw₁_an k).deriv).congr (hw_all₁.mono fun z hz ↦
      (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
  have hh_tend : Tendsto h (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [hh0] using hh_an.continuousAt.tendsto
  have hder1_ev : ∀ k : Fin 3, ∀ᶠ z in 𝓝 (0 : ℂ),
      deriv w₂ (h z) k * deriv h z = deriv c z * w₁ z k + c z * deriv w₁ z k := fun k ↦ by
    have hcomp_ev : (fun z ↦ w₂ (h z) k) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ c z * w₁ z k :=
      hw_rel.mono fun z hz ↦ by simpa using congr_fun hz k
    filter_upwards [hcomp_ev.eventuallyEq_nhds, hh_an.eventually_analyticAt,
      hc_an.eventually_analyticAt, hw_all₁, hh_tend.eventually hw_all₂]
      with z hzeq hha hca h1a h2a
    have hL : HasDerivAt (fun u ↦ w₂ (h u) k)
        (deriv (fun u ↦ w₂ u k) (h z) * deriv h z) z :=
      HasDerivAt.comp z (h2a k).differentiableAt.hasDerivAt hha.differentiableAt.hasDerivAt
    have hR : HasDerivAt (fun u ↦ c u * w₁ u k)
        (deriv c z * w₁ z k + c z * deriv (fun u ↦ w₁ u k) z) z :=
      hca.differentiableAt.hasDerivAt.fun_mul (h1a k).differentiableAt.hasDerivAt
    have heq := (hL.congr_of_eventuallyEq hzeq.symm).unique hR
    rw [← deriv_pi_apply (fun j ↦ (h2a j).differentiableAt) k,
      ← deriv_pi_apply (fun j ↦ (h1a j).differentiableAt) k] at heq
    exact heq
  have hw2_0 : w₂ 0 = c 0 • w₁ 0 := by
    have h0 := hw_rel.self_of_nhds; rwa [hh0] at h0
  let hα : ℂ := (deriv h 0)⁻¹
  have hdw2_0 : deriv w₂ 0 = (hα * deriv c 0) • w₁ 0 + (c 0 * hα) • deriv w₁ 0 := by
    ext k
    have h0 := (hder1_ev k).self_of_nhds
    rw [hh0] at h0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hα]
    field_simp [hh'_ne]
    linear_combination h0
  let lam'' : ℂ := hα ^ 2 * (deriv (deriv c) 0 - deriv (deriv h) 0 * (hα * deriv c 0))
  let mu : ℂ := hα ^ 2 * (2 * deriv c 0 - deriv (deriv h) 0 * (c 0 * hα))
  refine ⟨c 0, hα * deriv c 0, lam'', mu, hc0_ne, hw2_0, hdw2_0, ?_⟩
  ext k
  have hL2 : HasDerivAt (fun z ↦ deriv w₂ (h z) k * deriv h z)
      (deriv (deriv w₂) 0 k * (deriv h 0) ^ 2 + deriv w₂ 0 k * deriv (deriv h) 0) 0 := by
    have h1 : HasDerivAt (fun z ↦ deriv w₂ (h z) k)
        (deriv (fun u ↦ deriv w₂ u k) 0 * deriv h 0) 0 := by
      have ha : HasDerivAt (fun u ↦ deriv w₂ u k)
          (deriv (fun u ↦ deriv w₂ u k) 0) (h 0) := by
        rw [hh0]; exact (hdw₂_an k).differentiableAt.hasDerivAt
      exact HasDerivAt.comp (0 : ℂ) ha hh_an.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (deriv h) (deriv (deriv h) 0) 0 :=
      hh_an.deriv.differentiableAt.hasDerivAt
    have hp := h1.fun_mul h2
    rw [hh0, ← deriv_pi_apply (fun j ↦ (hdw₂_an j).differentiableAt) k] at hp
    convert hp using 1; ring
  have hR2 : HasDerivAt (fun z ↦ deriv c z * w₁ z k + c z * deriv w₁ z k)
      (deriv (deriv c) 0 * w₁ 0 k + 2 * deriv c 0 * deriv w₁ 0 k +
        c 0 * deriv (deriv w₁) 0 k) 0 := by
    have ha := (hc_an.deriv.differentiableAt.hasDerivAt).fun_mul
      (hw₁_an k).differentiableAt.hasDerivAt
    have hb := hc_an.differentiableAt.hasDerivAt.fun_mul
      (hdw₁_an k).differentiableAt.hasDerivAt
    have hsum := ha.add hb
    change HasDerivAt (fun z ↦ deriv c z * w₁ z k + c z * deriv w₁ z k)
      (deriv (deriv c) 0 * w₁ 0 k + deriv c 0 * deriv (fun u ↦ w₁ u k) 0 +
        (deriv c 0 * deriv w₁ 0 k + c 0 * deriv (fun u ↦ deriv w₁ u k) 0)) 0 at hsum
    rw [← deriv_pi_apply (fun j ↦ (hw₁_an j).differentiableAt) k,
      ← deriv_pi_apply (fun j ↦ (hdw₁_an j).differentiableAt) k] at hsum
    convert hsum using 1; ring
  have hder1_eq : (fun z ↦ deriv w₂ (h z) k * deriv h z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv c z * w₁ z k + c z * deriv w₁ z k := hder1_ev k
  have heq2 := (hL2.congr_of_eventuallyEq hder1_eq.symm).unique hR2
  have hdw2k : deriv w₂ 0 k = hα * deriv c 0 * w₁ 0 k + c 0 * hα * deriv w₁ 0 k := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hdw2_0 k
  have hgoal : deriv (deriv w₂) 0 k * (deriv h 0) ^ 2 =
      (deriv (deriv c) 0 - deriv (deriv h) 0 * (hα * deriv c 0)) * w₁ 0 k +
      (2 * deriv c 0 - deriv (deriv h) 0 * (c 0 * hα)) * deriv w₁ 0 k +
      c 0 * deriv (deriv w₁) 0 k := by
    rw [hdw2k] at heq2; linear_combination heq2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam'', mu]
  have hmul_inv := congrArg (fun x ↦ hα ^ 2 * x) hgoal
  have hcan : hα ^ 2 * (deriv h 0) ^ 2 = 1 := by
    simp only [hα, ← mul_pow, inv_mul_cancel₀ hh'_ne, one_pow]
  linear_combination hmul_inv - deriv (deriv w₂) 0 k * hcan

/-- Chart covariance of `secantVal`. -/
theorem secantVal_change (C : NodalPlaneCurve) {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) (y : C.Normalization) (L₁ L₂ : C.LocalImmersion y) :
    secantVal C Q y L₂ =
      (deriv (L₁.φ.1.symm ≫ₕ L₂.φ.1) 0)⁻¹ * secantVal C Q y L₁ := by
  by_cases hnr : C.resolve y ∉ Set.range (Projectivization.embedReal (σ := Fin 3))
  · rw [secantVal_of_not_real C Q L₂ hnr, secantVal_of_not_real C Q L₁ hnr]
    obtain ⟨lam, lam', _, _, hlam, hw2, hdw2, _⟩ := immersion_jet_change Q L₁ L₂
    rw [hw2, hdw2, acnodeDamping_smul _ hlam,
      secantRaw_smul_change (LinearMap.proj 1) hlam lam' (secantLift Q L₁.γ 0)
        (deriv (secantLift Q L₁.γ) 0)]
    ring
  · by_cases hiso : ∃ pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
        C.resolve y = Projectivization.embedReal pR
    · rw [secantVal_of_isolated C Q L₂ hiso, secantVal_of_isolated C Q L₁ hiso, mul_zero]
    · push Not at hnr
      obtain ⟨L₀, hconj₀⟩ := exists_realSymmetric_immersion hnr hiso
      have hw₀_conj : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3,
          secantLift Q L₀.γ (conj z) k = conj (secantLift Q L₀.γ z k) := by
        filter_upwards [hconj₀] with z hz k
        have h1 := congr_fun (secantLift_conj Q L₀.γ z) k
        rw [h1, secantLift_apply, secantLift_apply]
        congr 1; ext j; exact hz j
      obtain ⟨hw₀_an, hw₀_ne, _, hw₀_li⟩ := secantLift_props Q L₀
      let a : Fin 3 → ℝ := fun k ↦ (secantLift Q L₀.γ 0 k).re
      let b : Fin 3 → ℝ := fun k ↦ (deriv (secantLift Q L₀.γ) 0 k).re
      let cv : Fin 3 → ℝ := fun k ↦ (deriv (deriv (secantLift Q L₀.γ)) 0 k).re
      have ha_eq : secantLift Q L₀.γ 0 = Complex.ofRealHom ∘ a := funext fun k ↦ by
        have hre := (real_val_and_deriv_of_conj_symm (hw₀_an k).differentiableAt
          (hw₀_conj.mono fun z hz ↦ hz k)).1
        exact Complex.ext rfl (by simp [a, hre])
      have hb_eq : deriv (secantLift Q L₀.γ) 0 = Complex.ofRealHom ∘ b := funext fun k ↦ by
        have hre := (real_val_and_deriv_of_conj_symm (hw₀_an k).differentiableAt
          (hw₀_conj.mono fun z hz ↦ hz k)).2
        rw [← deriv_pi_apply (fun j ↦ (hw₀_an j).differentiableAt) k] at hre
        exact Complex.ext rfl (by simp [b, hre])
      have hc_eq : deriv (deriv (secantLift Q L₀.γ)) 0 = Complex.ofRealHom ∘ cv :=
        funext fun k ↦ by
          have hw_all : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j : Fin 3,
              AnalyticAt ℂ (fun u ↦ secantLift Q L₀.γ u j) z :=
            Filter.eventually_all.mpr fun j ↦ (hw₀_an j).eventually_analyticAt
          have hdw_an : AnalyticAt ℂ (fun z ↦ deriv (secantLift Q L₀.γ) z k) 0 :=
            ((hw₀_an k).deriv).congr (hw_all.mono fun z hz ↦
              (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
          have hconj_tend : Tendsto (conj : ℂ → ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
            simpa using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto
          have hdw_conj : ∀ᶠ z in 𝓝 (0 : ℂ),
              deriv (secantLift Q L₀.γ) (conj z) k =
                conj (deriv (secantLift Q L₀.γ) z k) := by
            filter_upwards [hw₀_conj.eventually_nhds, hw_all,
              hconj_tend.eventually hw_all] with z hcz hza hzca
            have h1 : deriv (fun u ↦ secantLift Q L₀.γ u k) (conj z) =
                conj (deriv (fun u ↦ secantLift Q L₀.γ u k) z) := by
              have hd := (hza k).differentiableAt.hasDerivAt
              have hd_cz := (hzca k).differentiableAt.hasDerivAt
              have hL : HasDerivAt (fun t : ℝ ↦ secantLift Q L₀.γ (conj z + (t : ℂ)) k)
                  (deriv (fun u ↦ secantLift Q L₀.γ u k) (conj z)) 0 := by
                have hd_cz' : HasDerivAt (fun u ↦ secantLift Q L₀.γ u k)
                    (deriv (fun u ↦ secantLift Q L₀.γ u k) (conj z))
                    (conj z + (0 : ℂ)) := by rw [add_zero]; exact hd_cz
                have hc := HasDerivAt.comp (0 : ℂ) hd_cz'
                  ((hasDerivAt_id (0 : ℂ)).const_add (conj z))
                simpa [Function.comp_def, mul_one] using hc.comp_ofReal
              have hR : HasDerivAt (fun t : ℝ ↦ conj (secantLift Q L₀.γ (z + (t : ℂ)) k))
                  (conj (deriv (fun u ↦ secantLift Q L₀.γ u k) z)) 0 := by
                have hd' : HasDerivAt (fun u ↦ secantLift Q L₀.γ u k)
                    (deriv (fun u ↦ secantLift Q L₀.γ u k) z) (z + (0 : ℂ)) := by
                  rw [add_zero]; exact hd
                have hc := HasDerivAt.comp (0 : ℂ) hd'
                  ((hasDerivAt_id (0 : ℂ)).const_add z)
                have hcR : HasDerivAt (fun t : ℝ ↦ secantLift Q L₀.γ (z + (t : ℂ)) k)
                    (deriv (fun u ↦ secantLift Q L₀.γ u k) z) 0 := by
                  simpa [Function.comp_def, mul_one] using hc.comp_ofReal
                exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hcR
              have heq :
                  (fun t : ℝ ↦ secantLift Q L₀.γ (conj z + (t : ℂ)) k) =ᶠ[𝓝 (0 : ℝ)]
                    fun t : ℝ ↦ conj (secantLift Q L₀.γ (z + (t : ℂ)) k) := by
                have htend : Tendsto (fun t : ℝ ↦ z + (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 z) := by
                  have hca : ContinuousAt (fun t : ℝ ↦ z + (t : ℂ)) 0 :=
                    continuousAt_const.add Complex.continuous_ofReal.continuousAt
                  simpa using hca.tendsto
                filter_upwards [htend.eventually hcz] with t ht
                have hc_add : conj (z + (t : ℂ)) = conj z + (t : ℂ) := by simp
                rw [← hc_add]; exact ht k
              exact (hL.congr_of_eventuallyEq heq.symm).unique hR
            rw [deriv_pi_apply (fun j ↦ (hzca j).differentiableAt) k,
              deriv_pi_apply (fun j ↦ (hza j).differentiableAt) k]
            exact h1
          have hre := (real_val_and_deriv_of_conj_symm hdw_an.differentiableAt hdw_conj).2
          have hdw_an_all :
              ∀ j : Fin 3, AnalyticAt ℂ (fun z ↦ deriv (secantLift Q L₀.γ) z j) 0 :=
            fun j ↦ ((hw₀_an j).deriv).congr (hw_all.mono fun z hz ↦
              (deriv_pi_apply (fun i ↦ (hz i).differentiableAt) j).symm)
          rw [← deriv_pi_apply (fun j ↦ (hdw_an_all j).differentiableAt) k] at hre
          exact Complex.ext rfl (by simp [cv, hre])
      have ha_ne : a ≠ 0 := fun h0 ↦ hw₀_ne (by rw [ha_eq, h0]; ext k; simp)
      have hli_ab : LinearIndependent ℝ ![a, b] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hgC : ∑ i : Fin 2, ((g i : ℝ) : ℂ) •
            (![secantLift Q L₀.γ 0, deriv (secantLift Q L₀.γ) 0] i) = 0 := by
          ext k
          have hk := congr_fun hg k
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ha_eq, hb_eq,
            Function.comp_apply, Complex.ofRealHom_eq_coe] at hk ⊢
          exact_mod_cast hk
        intro i
        exact Complex.ofReal_eq_zero.mp (Fintype.linearIndependent_iff.mp hw₀_li _ hgC i)
      let base : ℂ := (acnodeDamping (acnodePts C Q) (secantLift Q L₀.γ 0) : ℂ) *
        (-Complex.I * (a 1 : ℂ) *
          det3C (Complex.ofRealHom ∘ a) (Complex.ofRealHom ∘ b) (Complex.ofRealHom ∘ cv) /
          (normSq3 (wedge3 (Complex.ofRealHom ∘ a) (Complex.ofRealHom ∘ b)) : ℂ))
      have hval_from_L₀ : ∀ L : C.LocalImmersion y,
          secantVal C Q y L = (deriv (L₀.φ.1.symm ≫ₕ L.φ.1) 0)⁻¹ * base := fun L ↦ by
        rw [secantVal_of_real_not_isolated C Q L hnr hiso]
        obtain ⟨lam, lam', lam'', mu, hlam, hw, hdw, hd2w⟩ := immersion_jet_change Q L₀ L
        have hα_ne : (deriv (L₀.φ.1.symm ≫ₕ L.φ.1) 0)⁻¹ ≠ 0 := inv_ne_zero (by
          have := holChart_deriv_transition_ne_zero L₀.φ L.φ L₀.hy L.hy
          rwa [L₀.hφy] at this)
        rw [hw, hdw, hd2w, acnodeDamping_smul _ hlam, ha_eq, hb_eq, hc_eq,
          secantRealVal_of_real_jet (LinearMap.proj 1) ha_ne hli_ab hlam hα_ne]
        simp only [base, ha_eq, LinearMap.proj_apply, Function.comp_apply,
          Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
        ring
      rw [hval_from_L₀ L₂, hval_from_L₀ L₁]
      have hcomp := holChart_deriv_transition_comp L₀.φ L₁.φ L₂.φ L₀.hy L₁.hy L₂.hy
      rw [L₀.hφy, L₁.hφy] at hcomp
      rw [← hcomp, mul_inv, mul_assoc]

/-! ### Single-chart continuity lifting helper -/

/-- If `val` satisfies chart covariance `hchange`, then continuity of `val` along ONE immersion
`L₀` at `y₀` automatically yields continuity along EVERY immersion `L` at `y₀`. -/
theorem hcont_of_single_immersion {C : NodalPlaneCurve}
    (val : ∀ y : C.Normalization, C.LocalImmersion y → ℂ)
    (hchange : ∀ (y : C.Normalization) (L₁ L₂ : C.LocalImmersion y),
      val y L₂ = (deriv (L₁.φ.1.symm ≫ₕ L₂.φ.1) 0)⁻¹ * val y L₁)
    {y₀ : C.Normalization} (L₀ : C.LocalImmersion y₀) (f₀ : ℂ → ℂ)
    (hf₀_cont : ContinuousAt f₀ 0) (hf₀_0 : f₀ 0 = val y₀ L₀)
    (hf₀_ev : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ (L₀' : C.LocalImmersion (L₀.φ.1.symm u)),
      L₀'.φ = holChartTranslate L₀.φ u → L₀'.γ = (fun t ↦ L₀.γ (u + t)) →
        val (L₀.φ.1.symm u) L₀' = f₀ u)
    (L : C.LocalImmersion y₀) :
    ∃ f : ℂ → ℂ, ContinuousAt f 0 ∧ f 0 = val y₀ L ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
        L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
          val (L.φ.1.symm z) L' = f z := by
  let h : ℂ → ℂ := L.φ.1.symm ≫ₕ L₀.φ.1
  have hh_an : AnalyticAt ℂ h 0 := by
    have := holChart_transition_analyticAt L.φ L₀.φ L.hy L₀.hy
    rwa [L.hφy] at this
  have hh0 : h 0 = 0 := by
    simp [h, OpenPartialHomeomorph.coe_trans, ← L.hφy, L.φ.1.left_inv L.hy, L₀.hφy]
  have hh_tend : Tendsto h (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [hh0] using hh_an.continuousAt.tendsto
  let f : ℂ → ℂ := fun z ↦ deriv h z * f₀ (h z)
  have hf₀_h : ContinuousAt f₀ (h 0) := by rwa [hh0]
  have hf_cont : ContinuousAt f 0 :=
    hh_an.deriv.continuousAt.mul (hf₀_h.comp hh_an.continuousAt)
  have hf_0 : f 0 = val y₀ L := by
    simp only [f, hh0, hf₀_0]
    rw [hchange y₀ L₀ L]
    have hcomp := holChart_deriv_transition_comp L₀.φ L.φ L₀.φ L₀.hy L.hy L₀.hy
    have hself := holChart_deriv_transition_self L₀.φ L₀.hy
    rw [L₀.hφy] at hself
    rw [L₀.hφy, L.hφy, hself] at hcomp
    have hinv : deriv h 0 = (deriv (L₀.φ.1.symm ≫ₕ L.φ.1) 0)⁻¹ :=
      eq_inv_of_mul_eq_one_left hcomp
    rw [hinv]
  refine ⟨f, hf_cont, hf_0, ?_⟩
  have hmem_src : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ (L.φ.1.symm ≫ₕ L₀.φ.1).source := by
    have h0 : (0 : ℂ) ∈ (L.φ.1.symm ≫ₕ L₀.φ.1).source := by
      rw [← L.hφy]; simp [L.φ.1.map_source L.hy, L.φ.1.left_inv L.hy, L₀.hy]
    exact (L.φ.1.symm ≫ₕ L₀.φ.1).open_source.mem_nhds h0
  have hcast_val :
      ∀ {y₁ y₂ : C.Normalization} (heq : y₁ = y₂) (L₁ : C.LocalImmersion y₁),
        val y₂ (heq ▸ L₁) = val y₁ L₁ := by rintro y₁ _ rfl L₁; rfl
  have hcast_φ :
      ∀ {y₁ y₂ : C.Normalization} (heq : y₁ = y₂) (L₁ : C.LocalImmersion y₁),
        (heq ▸ L₁ : C.LocalImmersion y₂).φ = L₁.φ := by rintro y₁ _ rfl L₁; rfl
  filter_upwards [hmem_src, hh_tend.eventually L₀.eventually_shift,
    hh_tend.eventually hf₀_ev]
    with z hsrc ⟨L₀', hL₀'_φ, hL₀'_γ, _⟩ hval₀ L' hL'_φ hL'_γ
  have hpt : L₀.φ.1.symm (h z) = L.φ.1.symm z := by
    change L₀.φ.1.symm (L₀.φ.1 (L.φ.1.symm z)) = L.φ.1.symm z
    exact L₀.φ.1.left_inv hsrc.2
  have hL₀'_eq : val (L.φ.1.symm z) (hpt ▸ L₀') = f₀ (h z) :=
    (hcast_val hpt L₀').trans (hval₀ L₀' hL₀'_φ hL₀'_γ)
  rw [hchange (L.φ.1.symm z) (hpt ▸ L₀') L', hL₀'_eq]
  have hφ_eq :
      (hpt ▸ L₀' : C.LocalImmersion (L.φ.1.symm z)).φ = holChartTranslate L₀.φ (h z) :=
    (hcast_φ hpt L₀').trans hL₀'_φ
  have hysrc : L.φ.1.symm z ∈ L.φ.1.source := L.φ.1.map_target hsrc.1
  have hysrc₀ : L.φ.1.symm z ∈ L₀.φ.1.source := hsrc.2
  let L₀c : C.LocalImmersion (L.φ.1.symm z) := hpt ▸ L₀'
  have hcomp_self := holChart_deriv_transition_comp L₀c.φ L'.φ L₀c.φ L₀c.hy L'.hy L₀c.hy
  have hself' := holChart_deriv_transition_self L₀c.φ L₀c.hy
  rw [L₀c.hφy] at hself'
  rw [L₀c.hφy, L'.hφy, hself'] at hcomp_self
  have hinv : (deriv (L₀c.φ.1.symm ≫ₕ L'.φ.1) 0)⁻¹ =
      deriv (L'.φ.1.symm ≫ₕ L₀c.φ.1) 0 :=
    (eq_inv_of_mul_eq_one_left hcomp_self).symm
  change (deriv (L₀c.φ.1.symm ≫ₕ L'.φ.1) 0)⁻¹ * f₀ (h z) = deriv h z * f₀ (h z)
  rw [hinv, hL'_φ, show L₀c.φ = holChartTranslate L₀.φ (h z) from hφ_eq]
  have hz_eq : L.φ.1 (L.φ.1.symm z) = z := L.φ.1.right_inv hsrc.1
  have htr1 := holChart_deriv_transition_comp (holChartTranslate L.φ z) L.φ
    (holChartTranslate L₀.φ (h z)) (by simpa [holChartTranslate_val] using hysrc) hysrc
    (by simpa [holChartTranslate_val] using hysrc₀)
  have htr2 := holChart_deriv_transition_comp L.φ L₀.φ (holChartTranslate L₀.φ (h z))
    hysrc hysrc₀ (by simpa [holChartTranslate_val] using hysrc₀)
  have h0_tr : (holChartTranslate L.φ z).1 (L.φ.1.symm z) = 0 := by
    simp [holChartTranslate_val, hz_eq]
  have h1 := holChartTranslate_deriv_transition_symm L.φ z hysrc
  have h2 := holChartTranslate_deriv_transition L₀.φ (h z) hysrc₀
  rw [h0_tr] at h1
  rw [h0_tr, h1, mul_one] at htr1
  rw [hz_eq, h2, one_mul] at htr2
  rw [← htr1, hz_eq, ← htr2]

/-! ### Acnode local asymptotic (gives BOTH continuity and index `-1`) -/

/-- Exact local asymptotic of `secantVal` at an isolated real node branch `y = center i`:
there exist `c ≠ 0` and `f₀ : ℂ → ℂ` matching `secantVal` on shifted immersions near `0`
such that `f₀ 0 = 0`, `ContinuousAt f₀ 0`, and
`∀ᶠ z in 𝓝[≠] 0, ‖f₀ z - c * conj z‖ < ‖c‖ * ‖z‖`. -/
theorem secantVal_acnode_local {C : NodalPlaneCurve}
    (Q : GenericSecantFrame C (secantAvoidSet C)) (i : C.BranchIdx)
    {pR : ℙ ℝ (Fin 3 → ℝ)} (hi_real : i.1.1 = Projectivization.embedReal pR)
    (hiso : pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F) :
    ∃ (L₀ : C.LocalImmersion (TauCeti.PunctureFilling.center C.branchMap i))
      (f₀ : ℂ → ℂ) (c : ℂ),
      c ≠ 0 ∧ ContinuousAt f₀ 0 ∧ f₀ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L₀' : C.LocalImmersion (L₀.φ.1.symm z)),
        L₀'.φ = holChartTranslate L₀.φ z → L₀'.γ = (fun t ↦ L₀.γ (z + t)) →
          secantVal C Q (L₀.φ.1.symm z) L₀' = f₀ z) ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f₀ z - c * conj z‖ < ‖c‖ * ‖z‖) := by
  obtain ⟨L₀, _, hnode_real⟩ := C.exists_nodeBranchImmersion i
  have hli3_γ : LinearIndependent ℂ ![L₀.γ 0, deriv L₀.γ 0,
      Projectivization.complexCoordConj (deriv L₀.γ 0)] :=
    (hnode_real pR hi_real).1 hiso
  let v₀ : Fin 3 → ℝ := acnodeRep Q pR
  have hv₀_mem : v₀ ∈ acnodePts C Q :=
    Finset.mem_image.mpr ⟨pR, (isolatedRealNodeSet_finite C).mem_toFinset.mpr hiso, rfl⟩
  have hv₀_ne : v₀ ≠ 0 := acnodeRep_ne_zero Q pR
  have hQ_v₀_ne : Q.M.1.mulVec v₀ ≠ 0 := fun h0 ↦ hv₀_ne (by
    have h1 := congrArg Q.M⁻¹.1.mulVec h0
    simpa [Matrix.mulVec_mulVec] using h1)
  have hQ_v₀C_ne : Complex.ofRealHom ∘ Q.M.1.mulVec v₀ ≠ 0 := fun h0 ↦ hQ_v₀_ne
    (funext fun k ↦ by simpa using congr_fun h0 k)
  have hmk_r : Projectivization.embedReal pR =
      Projectivization.mk ℂ (Complex.ofRealHom ∘ Q.M.1.mulVec v₀) hQ_v₀C_ne := by
    conv_lhs => rw [← acnodeRep_mulVec_mk Q pR hQ_v₀_ne]
    rw [Projectivization.embedReal_mk]
  have hmk : Projectivization.mk ℂ (L₀.γ 0) L₀.hγ0_ne =
      Projectivization.mk ℂ (Complex.ofRealHom ∘ Q.M.1.mulVec v₀) hQ_v₀C_ne := by
    rw [L₀.hγ0_eq, C.resolve_center, hi_real, hmk_r]
  obtain ⟨u_lam, hu_lam⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
  have hu_lam_ne : u_lam ≠ 0 := fun h0 ↦ L₀.hγ0_ne (by simpa [h0] using hu_lam.symm)
  let lam : ℂ := u_lam
  have hlam_ne : lam ≠ 0 := hu_lam_ne
  have hlift0 : secantLift Q L₀.γ 0 = lam • (Complex.ofRealHom ∘ v₀) := by
    have h1 := congrArg Q.QC⁻¹.1.mulVec hu_lam
    rw [← mulVec_QC_ofReal Q v₀, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul, Matrix.one_mulVec] at h1
    rw [secantLift_apply]
    exact h1.symm
  let w : ℂ → Fin 3 → ℂ := fun z ↦ lam⁻¹ • secantLift Q L₀.γ z
  have hw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ w z k) 0 := fun k ↦
    analyticAt_const.mul (secantLift_analyticAt Q L₀.hγ_anal k)
  have hw_all : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hw_an k).eventually_analyticAt
  have hdw_eq :
      ∀ᶠ z in 𝓝 (0 : ℂ), deriv w z = lam⁻¹ • deriv (secantLift Q L₀.γ) z := by
    have hl_all : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3,
        AnalyticAt ℂ (fun u ↦ secantLift Q L₀.γ u k) z :=
      Filter.eventually_all.mpr fun k ↦
        (secantLift_analyticAt Q L₀.hγ_anal k).eventually_analyticAt
    filter_upwards [hw_all, hl_all] with z hwa hla
    ext k
    rw [deriv_pi_apply (fun j ↦ (hwa j).differentiableAt) k,
      Pi.smul_apply, smul_eq_mul,
      deriv_pi_apply (fun j ↦ (hla j).differentiableAt) k]
    exact ((hla k).differentiableAt.hasDerivAt.const_mul lam⁻¹).deriv
  have hw0 : w 0 = Complex.ofRealHom ∘ v₀ := by
    simp only [w, hlift0, inv_smul_smul₀ hlam_ne]
  let a : Fin 3 → ℂ := w 0
  let b : Fin 3 → ℂ := deriv w 0
  have ha_real : ∀ k : Fin 3, conj (a k) = a k := fun k ↦ by
    simp [a, hw0]
  have ha1_ne : a 1 ≠ 0 := by
    have ha_ne : a ≠ 0 := fun h0 ↦ hv₀_ne (funext fun k ↦ by
      have hk := congr_fun h0 k; simpa [a, hw0] using hk)
    have hQa_ne : Q.QC.1.mulVec a ≠ 0 := by
      rw [show a = Complex.ofRealHom ∘ v₀ from hw0, mulVec_QC_ofReal]; exact hQ_v₀C_ne
    have hmem : Projectivization.mk ℂ (Q.QC.1.mulVec a) hQa_ne ∈ secantAvoidSet C := by
      left
      have heq : Projectivization.mk ℂ (Q.QC.1.mulVec a) hQa_ne = i.1.1 := by
        rw [hi_real, hmk_r]
        exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by
          simp [a, hw0, mulVec_QC_ofReal]⟩
      rw [heq]; exact i.1.2
    exact Q.havoids_QC ha_ne hmem
  have hli3_w : LinearIndependent ℂ ![a, b, fun k ↦ conj (b k)] := by
    have hb_eq : b = lam⁻¹ • Q.QC⁻¹.1.mulVec (deriv L₀.γ 0) := by
      rw [show b = deriv w 0 from rfl, hdw_eq.self_of_nhds,
        secantLift_deriv_eq Q L₀.hγ_anal]
    have hcb_eq : (fun k ↦ conj (b k)) =
        conj lam⁻¹ • Q.QC⁻¹.1.mulVec
          (Projectivization.complexCoordConj (deriv L₀.γ 0)) := by
      ext k
      have h1 := congr_fun (secantLift_conj Q (deriv L₀.γ) 0) k
      simp only [secantLift_apply] at h1
      simp only [hb_eq, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [h1]; rfl
    have ha_eq : a = lam⁻¹ • Q.QC⁻¹.1.mulVec (L₀.γ 0) := by
      simp only [a, w, secantLift_apply]
    rw [Fintype.linearIndependent_iff] at hli3_γ ⊢
    intro g hg
    have hg' : ∑ j : Fin 3,
        (![g 0 * lam⁻¹, g 1 * lam⁻¹, g 2 * conj lam⁻¹] j) •
          (![L₀.γ 0, deriv L₀.γ 0,
            Projectivization.complexCoordConj (deriv L₀.γ 0)] j) = 0 := by
      have hmul := congrArg Q.QC.1.mulVec hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hmul ⊢
      rw [hcb_eq, ha_eq, hb_eq] at hmul
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        show Q.QC.1 * Q.QC⁻¹.1 = 1 from Q.QC.mul_inv, Matrix.one_mulVec,
        Matrix.mulVec_zero, smul_smul] at hmul
      exact hmul
    have hz := hli3_γ _ hg'
    intro j
    fin_cases j
    · exact (mul_eq_zero.mp (by simpa using hz 0)).resolve_right (inv_ne_zero hlam_ne)
    · exact (mul_eq_zero.mp (by simpa using hz 1)).resolve_right (inv_ne_zero hlam_ne)
    · have h2 := hz 2
      simp only [Matrix.cons_val] at h2
      exact (mul_eq_zero.mp h2).resolve_right ((map_ne_zero _).mpr (inv_ne_zero hlam_ne))
  have hli_ab : LinearIndependent ℂ ![a, b] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg3 : ∑ j : Fin 3, (![g 0, g 1, 0] j) • (![a, b, fun k ↦ conj (b k)] j) = 0 := by
      simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hg
    have h0 := Fintype.linearIndependent_iff.mp hli3_w _ hg3
    intro j; fin_cases j
    · simpa using h0 0
    · simpa using h0 1
  have hdisj : ∀ v ∈ acnodePts C Q, v ≠ v₀ →
      ∀ c : ℂ, Complex.ofRealHom ∘ v₀ ≠ c • (Complex.ofRealHom ∘ v) := by
    intro v hv hne c
    obtain ⟨pR', _, rfl⟩ := Finset.mem_image.mp hv
    have hp_ne : pR ≠ pR' := fun h ↦ hne (by simp [v₀, h])
    exact acnodePts_pairwise_not_collinear Q hp_ne c
  obtain ⟨G, hG_cont, hG0_pos, hG_ev⟩ := acnodeDamping_factor_at_node
    (acnodePts_ne_zero C Q) hv₀_mem hdisj hw_an (one_ne_zero : (1 : ℂ) ≠ 0)
    (by simp [hw0]) hli_ab
  obtain ⟨m₀, M₀, hm₀_pos, _, hbounds⟩ := normSq3_acnode_bounds ha_real hli3_w
  let r₁ : ℂ → Fin 3 → ℂ := fun z k ↦ dslope (fun u ↦ w u k) 0 z
  let r₂ : ℂ → Fin 3 → ℂ := fun z k ↦ dslope (fun u ↦ r₁ u k) 0 z
  have hr₁_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ r₁ z k) 0 := fun k ↦
    (hw_an k).dslope 0
  have hr₂_cont : ∀ k : Fin 3, ContinuousAt (fun z ↦ r₂ z k) 0 := fun k ↦
    ((hr₁_an k).dslope 0).continuousAt
  have hr₁_0 : ∀ k : Fin 3, r₁ 0 k = b k := fun k ↦ by
    simp only [r₁, dslope_same, b, deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt) k]
  have hw_taylor : ∀ z : ℂ, w z = a + z • b + (z ^ 2) • r₂ z := fun z ↦ by
    ext k
    have h1 : w z k - w 0 k = z * r₁ z k := by
      simpa [r₁, smul_eq_mul] using (sub_smul_dslope (fun u ↦ w u k) 0 z).symm
    have h2 : r₁ z k - r₁ 0 k = z * r₂ z k := by
      simpa [r₂, smul_eq_mul] using (sub_smul_dslope (fun u ↦ r₁ u k) 0 z).symm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a]
    rw [hr₁_0 k] at h2
    linear_combination h1 + z * h2
  have hdw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv w z k) 0 := fun k ↦
    ((hw_an k).deriv).congr (hw_all.mono fun z hz ↦
      (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
  let Lw : ℂ → Fin 3 → ℂ := fun z ↦
    conj z • wedge3 a (fun k ↦ conj (b k)) - z • wedge3 a b
  let Ew : ℂ → Fin 3 → ℂ := fun z ↦
    wedge3 (w z) (fun k ↦ conj (w z k)) - Lw z
  have hEw_o : ∃ Cw : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), normSq3 (Ew z) ≤ Cw * ‖z‖ ^ 4 := by
    have hEw_formula : ∀ z : ℂ, Ew z =
        (conj z ^ 2) • wedge3 a (fun k ↦ conj (r₂ z k)) +
        (z * conj z) • wedge3 b (fun k ↦ conj (b k)) +
        (z * conj z ^ 2) • wedge3 b (fun k ↦ conj (r₂ z k)) +
        (z ^ 2) • wedge3 (r₂ z) a +
        (z ^ 2 * conj z) • wedge3 (r₂ z) (fun k ↦ conj (b k)) +
        (z ^ 2 * conj z ^ 2) • wedge3 (r₂ z) (fun k ↦ conj (r₂ z k)) := fun z ↦ by
      have hcw : (fun k ↦ conj (w z k)) =
          a + conj z • (fun k ↦ conj (b k)) + (conj z ^ 2) • (fun k ↦ conj (r₂ z k)) := by
        ext k
        simp only [hw_taylor z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
          map_pow, ha_real k]
      ext k
      have h1 : w z = a + z • b + z ^ 2 • r₂ z := hw_taylor z
      dsimp only [Ew, Lw]
      rw [hcw, h1]
      simp only [wedge3_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases k <;> simp <;> ring
    have hcomp_bd :
        ∀ k : Fin 3, ∃ K : ℝ, 0 ≤ K ∧
          ∀ᶠ z in 𝓝 (0 : ℂ), ‖Ew z k‖ ≤ K * ‖z‖ ^ 2 := by
      intro k
      have hr2_bd :
          ∀ j : Fin 3, ∀ᶠ z in 𝓝 (0 : ℂ), ‖r₂ z j‖ ≤ ‖r₂ 0 j‖ + 1 :=
        fun j ↦ by
        have hlt1 : ‖r₂ 0 j‖ < ‖r₂ 0 j‖ + 1 := by linarith
        filter_upwards [(hr₂_cont j).norm.eventually (gt_mem_nhds hlt1)] with z hz
        exact hz.le
      let Br : ℝ :=
        max 1 (max (‖r₂ 0 0‖ + 1) (max (‖r₂ 0 1‖ + 1) (‖r₂ 0 2‖ + 1)))
      let Ba : ℝ := max 1 (max ‖a 0‖ (max ‖a 1‖ ‖a 2‖))
      let Bb : ℝ := max 1 (max ‖b 0‖ (max ‖b 1‖ ‖b 2‖))
      let B : ℝ := Br + Ba + Bb
      have hBr_pos : 1 ≤ Br := le_max_left _ _
      have hBa_pos : 1 ≤ Ba := le_max_left _ _
      have hBb_pos : 1 ≤ Bb := le_max_left _ _
      have hB_pos : 1 ≤ B := by dsimp only [B]; linarith
      refine ⟨6 * (2 * B ^ 2), by positivity, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one,
        hr2_bd 0, hr2_bd 1, hr2_bd 2] with z hz h0 h1 h2
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hnorm_a : ∀ j : Fin 3, ‖a j‖ ≤ B := fun j ↦ by
        have hj : ‖a j‖ ≤ Ba := by
          fin_cases j
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
          · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
        dsimp only [B]; linarith
      have hnorm_b : ∀ j : Fin 3, ‖b j‖ ≤ B := fun j ↦ by
        have hj : ‖b j‖ ≤ Bb := by
          fin_cases j
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
          · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
        dsimp only [B]; linarith
      have hnorm_r2 : ∀ j : Fin 3, ‖r₂ z j‖ ≤ B := fun j ↦ by
        have hj : ‖r₂ z j‖ ≤ Br := by
          fin_cases j
          · exact le_trans h0 (le_trans (le_max_left _ _) (le_max_right _ _))
          · exact le_trans h1
              (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
          · exact le_trans h2
              (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        dsimp only [B]; linarith
      have hwedge_bd :
          ∀ (u v : Fin 3 → ℂ), (∀ j, ‖u j‖ ≤ B) → (∀ j, ‖v j‖ ≤ B) →
          ‖wedge3 u v k‖ ≤ 2 * B ^ 2 := fun u v hu hv ↦ by
        fin_cases k
        · rw [wedge3_eq]
          calc ‖u 1 * v 2 - u 2 * v 1‖
              ≤ ‖u 1 * v 2‖ + ‖u 2 * v 1‖ := norm_sub_le _ _
            _ = ‖u 1‖ * ‖v 2‖ + ‖u 2‖ * ‖v 1‖ := by rw [norm_mul, norm_mul]
            _ ≤ B * B + B * B := by
                gcongr <;> [exact hu 1; exact hv 2; exact hu 2; exact hv 1]
            _ = 2 * B ^ 2 := by ring
        · rw [wedge3_eq]
          calc ‖u 2 * v 0 - u 0 * v 2‖
              ≤ ‖u 2 * v 0‖ + ‖u 0 * v 2‖ := norm_sub_le _ _
            _ = ‖u 2‖ * ‖v 0‖ + ‖u 0‖ * ‖v 2‖ := by rw [norm_mul, norm_mul]
            _ ≤ B * B + B * B := by
                gcongr <;> [exact hu 2; exact hv 0; exact hu 0; exact hv 2]
            _ = 2 * B ^ 2 := by ring
        · rw [wedge3_eq]
          calc ‖u 0 * v 1 - u 1 * v 0‖
              ≤ ‖u 0 * v 1‖ + ‖u 1 * v 0‖ := norm_sub_le _ _
            _ = ‖u 0‖ * ‖v 1‖ + ‖u 1‖ * ‖v 0‖ := by rw [norm_mul, norm_mul]
            _ ≤ B * B + B * B := by
                gcongr <;> [exact hu 0; exact hv 1; exact hu 1; exact hv 0]
            _ = 2 * B ^ 2 := by ring
      have hcb : ∀ j, ‖conj (b j)‖ ≤ B := fun j ↦ by simpa using hnorm_b j
      have hcr2 : ∀ j, ‖conj (r₂ z j)‖ ≤ B := fun j ↦ by simpa using hnorm_r2 j
      have hzn3 : ‖z‖ ^ 3 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hzn4 : ‖z‖ ^ 4 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
      rw [hEw_formula z]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have htri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℂ,
          ‖x₁ + x₂ + x₃ + x₄ + x₅ + x₆‖ ≤
            ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ + ‖x₆‖ :=
        fun x₁ x₂ x₃ x₄ x₅ x₆ ↦ by
        linarith [norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆,
          norm_add_le (x₁ + x₂ + x₃ + x₄) x₅, norm_add_le (x₁ + x₂ + x₃) x₄,
          norm_add_le (x₁ + x₂) x₃, norm_add_le x₁ x₂]
      refine (htri _ _ _ _ _ _).trans ?_
      have ht1 : ‖conj z ^ 2 * wedge3 a (fun j ↦ conj (r₂ z j)) k‖ ≤
          (2 * B ^ 2) * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_conj, mul_comm]
        exact mul_le_mul_of_nonneg_right (hwedge_bd a _ hnorm_a hcr2) (sq_nonneg _)
      have ht2 : ‖z * conj z * wedge3 b (fun j ↦ conj (b j)) k‖ ≤
          (2 * B ^ 2) * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_conj, ← sq, mul_comm]
        exact mul_le_mul_of_nonneg_right (hwedge_bd b _ hnorm_b hcb) (sq_nonneg _)
      have ht3 : ‖z * conj z ^ 2 * wedge3 b (fun j ↦ conj (r₂ z j)) k‖ ≤
          (2 * B ^ 2) * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]
        have h1' : ‖z‖ * ‖z‖ ^ 2 = ‖z‖ ^ 3 := by ring
        rw [h1', mul_comm]
        calc ‖wedge3 b (fun j ↦ conj (r₂ z j)) k‖ * ‖z‖ ^ 3
            ≤ (2 * B ^ 2) * ‖z‖ ^ 3 :=
              mul_le_mul_of_nonneg_right (hwedge_bd b _ hnorm_b hcr2) (by positivity)
          _ ≤ (2 * B ^ 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hzn3 (by positivity)
      have ht4 : ‖z ^ 2 * wedge3 (r₂ z) a k‖ ≤ (2 * B ^ 2) * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (hwedge_bd (r₂ z) a hnorm_r2 hnorm_a) (sq_nonneg _)
      have ht5 : ‖z ^ 2 * conj z * wedge3 (r₂ z) (fun j ↦ conj (b j)) k‖ ≤
          (2 * B ^ 2) * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]
        have h1' : ‖z‖ ^ 2 * ‖z‖ = ‖z‖ ^ 3 := by ring
        rw [h1', mul_comm]
        calc ‖wedge3 (r₂ z) (fun j ↦ conj (b j)) k‖ * ‖z‖ ^ 3
            ≤ (2 * B ^ 2) * ‖z‖ ^ 3 :=
              mul_le_mul_of_nonneg_right (hwedge_bd (r₂ z) _ hnorm_r2 hcb) (by positivity)
          _ ≤ (2 * B ^ 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hzn3 (by positivity)
      have ht6 : ‖z ^ 2 * conj z ^ 2 * wedge3 (r₂ z) (fun j ↦ conj (r₂ z j)) k‖ ≤
          (2 * B ^ 2) * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj]
        have h1' : ‖z‖ ^ 2 * ‖z‖ ^ 2 = ‖z‖ ^ 4 := by ring
        rw [h1', mul_comm]
        calc ‖wedge3 (r₂ z) (fun j ↦ conj (r₂ z j)) k‖ * ‖z‖ ^ 4
            ≤ (2 * B ^ 2) * ‖z‖ ^ 4 :=
              mul_le_mul_of_nonneg_right (hwedge_bd (r₂ z) _ hnorm_r2 hcr2) (by positivity)
          _ ≤ (2 * B ^ 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hzn4 (by positivity)
      linarith
    obtain ⟨K₀, hK₀, hev₀⟩ := hcomp_bd 0
    obtain ⟨K₁, hK₁, hev₁⟩ := hcomp_bd 1
    obtain ⟨K₂, hK₂, hev₂⟩ := hcomp_bd 2
    refine ⟨K₀ ^ 2 + K₁ ^ 2 + K₂ ^ 2, ?_⟩
    filter_upwards [hev₀, hev₁, hev₂] with z h0 h1 h2
    simp only [normSq3_eq_sum, Fin.sum_univ_three]
    have hs0 : ‖Ew z 0‖ ^ 2 ≤ K₀ ^ 2 * ‖z‖ ^ 4 := by
      nlinarith [norm_nonneg (Ew z 0), sq_nonneg ‖z‖]
    have hs1 : ‖Ew z 1‖ ^ 2 ≤ K₁ ^ 2 * ‖z‖ ^ 4 := by
      nlinarith [norm_nonneg (Ew z 1), sq_nonneg ‖z‖]
    have hs2 : ‖Ew z 2‖ ^ 2 ≤ K₂ ^ 2 * ‖z‖ ^ 4 := by
      nlinarith [norm_nonneg (Ew z 2), sq_nonneg ‖z‖]
    linarith
  obtain ⟨Cw, hCw_ev⟩ := hEw_o
  have hden_bounds : ∀ᶠ z in 𝓝 (0 : ℂ),
      (m₀ / 2) * ‖z‖ ^ 2 ≤ normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) ∧
      normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) ≤ (2 * M₀) * ‖z‖ ^ 2 := by
    have hquad' : ∀ u v : Fin 3 → ℂ,
        (3 / 4 : ℝ) * normSq3 u - 3 * normSq3 v ≤ normSq3 (u + v) ∧
        normSq3 (u + v) ≤ (3 / 2 : ℝ) * normSq3 u + 3 * normSq3 v := fun u v ↦ by
      have hc : ∀ k : Fin 3,
          (3 / 4 : ℝ) * ‖u k‖ ^ 2 - 3 * ‖v k‖ ^ 2 ≤ ‖u k + v k‖ ^ 2 ∧
          ‖u k + v k‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖u k‖ ^ 2 + 3 * ‖v k‖ ^ 2 := fun k ↦ by
        have h1 : ‖u k‖ ≤ ‖u k + v k‖ + ‖v k‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le (u k + v k) (v k)
        have h2 : ‖u k + v k‖ ≤ ‖u k‖ + ‖v k‖ := norm_add_le _ _
        constructor
        · nlinarith [sq_nonneg (‖u k + v k‖ - 3 * ‖v k‖), norm_nonneg (u k),
            norm_nonneg (v k), norm_nonneg (u k + v k)]
        · nlinarith [sq_nonneg (‖u k‖ - 2 * ‖v k‖), norm_nonneg (u k), norm_nonneg (v k),
            norm_nonneg (u k + v k)]
      simp only [normSq3_eq_sum, Pi.add_apply, Fin.sum_univ_three]
      constructor <;> linarith [(hc 0).1, (hc 1).1, (hc 2).1, (hc 0).2, (hc 1).2, (hc 2).2]
    let δ : ℝ := Real.sqrt (m₀ / (12 * (max Cw 0 + 1)))
    have hδ_pos : 0 < δ :=
      Real.sqrt_pos.mpr (div_pos hm₀_pos (by linarith [le_max_right Cw 0]))
    filter_upwards [hCw_ev, Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with z hCw hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz2 : ‖z‖ ^ 2 < m₀ / (12 * (max Cw 0 + 1)) := by
      have hsq : ‖z‖ ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z]) hz
      rwa [Real.sq_sqrt (div_pos hm₀_pos (by linarith [le_max_right Cw 0])).le] at hsq
    have h3Cw : 3 * normSq3 (Ew z) ≤ (m₀ / 4) * ‖z‖ ^ 2 := by
      have hCmax : Cw ≤ max Cw 0 + 1 := by linarith [le_max_left Cw 0]
      have hpos : 0 < max Cw 0 + 1 := by linarith [le_max_right Cw 0]
      have hlt : 3 * (max Cw 0 + 1) * ‖z‖ ^ 2 ≤ m₀ / 4 := by
        have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * (max Cw 0 + 1))).mp hz2
        linarith
      calc 3 * normSq3 (Ew z)
          ≤ 3 * (Cw * ‖z‖ ^ 4) := by linarith
        _ ≤ 3 * ((max Cw 0 + 1) * ‖z‖ ^ 4) := by gcongr
        _ = (3 * (max Cw 0 + 1) * ‖z‖ ^ 2) * ‖z‖ ^ 2 := by ring
        _ ≤ (m₀ / 4) * ‖z‖ ^ 2 := by gcongr
    have heq_w : wedge3 (w z) (fun k ↦ conj (w z k)) = Lw z + Ew z := by
      simp [Ew]
    rw [heq_w]
    have hq := hquad' (Lw z) (Ew z)
    have hb := hbounds z
    have hmM : m₀ ≤ M₀ := by
      have := hbounds 1; simp only [norm_one, one_pow, mul_one] at this; linarith
    constructor <;> linarith
  let N : ℂ → ℂ := fun z ↦
    conj (w z 1) * (1 / (2 * Complex.I)) * det3C (w z) (fun k ↦ conj (w z k)) (deriv w z)
  let C₁ : ℂ := conj (a 1) * (1 / (2 * Complex.I)) * det3C a (fun k ↦ conj (b k)) b
  have hC₁_ne : C₁ ≠ 0 := by
    have hdet_ne : det3C a (fun k ↦ conj (b k)) b ≠ 0 := by
      have h1 : det3C a b (fun k ↦ conj (b k)) ≠ 0 :=
        det3C_ne_zero_of_linearIndependent hli3_w
      have hswap : det3C a (fun k ↦ conj (b k)) b = -det3C a b (fun k ↦ conj (b k)) := by
        simp only [det3C_eq]; ring
      rw [hswap]; exact neg_ne_zero.mpr h1
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr ha1_ne)
      (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))) hdet_ne
  have hN_fd : HasFDerivAt N (C₁ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 0 := by
    have hfd_w : ∀ k : Fin 3, HasFDerivAt (fun z ↦ w z k)
        (b k • ContinuousLinearMap.id ℝ ℂ) 0 := fun k ↦ by
      have hd : HasDerivAt (fun z ↦ w z k) (b k) 0 := by
        simpa [b, deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt) k] using
          (hw_an k).differentiableAt.hasDerivAt
      convert hd.hasFDerivAt.restrictScalars ℝ using 1
      ext z; simp [mul_comm]
    have hfd_cw : ∀ k : Fin 3, HasFDerivAt (fun z ↦ conj (w z k))
        (conj (b k) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 0 := fun k ↦ by
      have hcomp := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp 0 (hfd_w k)
      have hlin :
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (b k • ContinuousLinearMap.id ℝ ℂ) =
          conj (b k) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
        ext z; simp
      rw [hlin] at hcomp
      exact hcomp
    have hfd_dw : ∀ k : Fin 3, HasFDerivAt (fun z ↦ deriv w z k)
        (deriv (deriv w) 0 k • ContinuousLinearMap.id ℝ ℂ) 0 := fun k ↦ by
      have hd : HasDerivAt (fun z ↦ deriv w z k) (deriv (deriv w) 0 k) 0 := by
        simpa [deriv_pi_apply (fun j ↦ (hdw_an j).differentiableAt) k] using
          (hdw_an k).differentiableAt.hasDerivAt
      convert hd.hasFDerivAt.restrictScalars ℝ using 1
      ext z; simp [mul_comm]
    have hdet_fd : HasFDerivAt (fun z ↦ det3C (w z) (fun k ↦ conj (w z k)) (deriv w z))
        (det3C a (fun k ↦ conj (b k)) b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 0 := by
      have hterm := fun (i j l : Fin 3) ↦
        (hfd_w i).mul (((hfd_cw j).mul (hfd_dw l)).sub ((hfd_cw l).mul (hfd_dw j)))
      have hfd := ((hterm 0 1 2).sub (hterm 1 0 2)).add (hterm 2 0 1)
      have heq : (fun z ↦ det3C (w z) (fun k ↦ conj (w z k)) (deriv w z)) =
          (fun z ↦ w z 0) * ((fun z ↦ conj (w z 1)) * (fun z ↦ deriv w z 2) -
            (fun z ↦ conj (w z 2)) * (fun z ↦ deriv w z 1)) -
          (fun z ↦ w z 1) * ((fun z ↦ conj (w z 0)) * (fun z ↦ deriv w z 2) -
            (fun z ↦ conj (w z 2)) * (fun z ↦ deriv w z 0)) +
          (fun z ↦ w z 2) * ((fun z ↦ conj (w z 0)) * (fun z ↦ deriv w z 1) -
            (fun z ↦ conj (w z 1)) * (fun z ↦ deriv w z 0)) := by
        ext z; simp [det3C_eq]
      rw [heq]
      convert hfd using 1
      ext z
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Pi.mul_apply, Pi.sub_apply, det3C_eq, a, b, ha_real 0, ha_real 1, ha_real 2]
      ring
    have hdet0 : det3C (w 0) (fun k ↦ conj (w 0 k)) (deriv w 0) = 0 := by
      have h1 : (fun k ↦ conj (w 0 k)) = w 0 := funext ha_real
      rw [h1]; simp only [det3C_eq]; ring
    have hP_cont : ContinuousAt (fun z ↦ conj (w z 1) * (1 / (2 * Complex.I))) 0 :=
      (Complex.continuous_conj.continuousAt.comp (hw_an 1).continuousAt).mul continuousAt_const
    have hmul := hasFDerivAt_mul_of_zero hP_cont hdet0 hdet_fd
    convert hmul using 1
    ext z; simp [C₁, a, mul_assoc]
  let R : ℂ → ℝ := fun z ↦
    if z = 0 then 0 else
      G z / (normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) / (4 * ‖z‖ ^ 2))
  let f₀ : ℂ → ℂ := fun z ↦ (R z : ℂ) * N z
  let r_min : ℝ := (G 0 / 2) / (M₀ / 2)
  let r_max : ℝ := (2 * G 0) / (m₀ / 8)
  have hmM : m₀ ≤ M₀ := by
    have := hbounds 1; simp only [norm_one, one_pow, mul_one] at this; linarith
  have hr_min_pos : 0 < r_min :=
    div_pos (half_pos hG0_pos) (half_pos (lt_of_lt_of_le hm₀_pos hmM))
  have hr_max_pos : 0 < r_max := div_pos (by linarith) (by linarith)
  have hR_bounds : ∀ᶠ z in 𝓝[≠] (0 : ℂ), r_min ≤ R z ∧ R z ≤ r_max := by
    have hG_bd : ∀ᶠ z in 𝓝 (0 : ℂ), G 0 / 2 ≤ G z ∧ G z ≤ 2 * G 0 := by
      filter_upwards [hG_cont.eventually (lt_mem_nhds (show G 0 / 2 < G 0 by linarith)),
        hG_cont.eventually (gt_mem_nhds (show G 0 < 2 * G 0 by linarith))] with z h1 h2
      exact ⟨h1.le, h2.le⟩
    filter_upwards [nhdsWithin_le_nhds hG_bd, nhdsWithin_le_nhds hden_bounds,
      self_mem_nhdsWithin] with z ⟨hG1, hG2⟩ ⟨hd1, hd2⟩ hz_ne
    have hz2_pos : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz_ne) 2
    have hden_lo :
        m₀ / 8 ≤ normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) / (4 * ‖z‖ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hden_hi :
        normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) / (4 * ‖z‖ ^ 2) ≤ M₀ / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hR_eq :
        R z = G z / (normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) / (4 * ‖z‖ ^ 2)) :=
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hz_ne
    rw [hR_eq]
    have hden_pos : 0 < normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) / (4 * ‖z‖ ^ 2) :=
      lt_of_lt_of_le (by linarith) hden_lo
    exact ⟨div_le_div₀ (by linarith) hG1 hden_pos hden_hi,
      div_le_div₀ (by linarith) hG2 (by linarith) hden_lo⟩
  let c : ℂ := (r_max : ℂ) * C₁
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_max_pos.ne') hC₁_ne
  have hlt : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f₀ z - c * conj z‖ < ‖c‖ * ‖z‖ := by
    have hN0 : N 0 = 0 := by
      have h1 : (fun k ↦ conj (w 0 k)) = w 0 := funext ha_real
      dsimp only [N]
      rw [h1]
      simp only [det3C_eq]; ring
    have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hN_fd)
    rw [Asymptotics.isLittleO_iff] at ho
    have hε_pos : 0 < (r_min / (2 * r_max)) * ‖C₁‖ :=
      mul_pos (div_pos hr_min_pos (by linarith)) (norm_pos_iff.mpr hC₁_ne)
    filter_upwards [hR_bounds, nhdsWithin_le_nhds (ho hε_pos), self_mem_nhdsWithin]
      with z ⟨hR1, hR2⟩ hNz hz_ne
    simp only [zero_add, hN0, sub_zero, smul_apply, smul_eq_mul] at hNz
    have hsub : f₀ z - c * conj z =
        ((R z - r_max : ℝ) : ℂ) * (C₁ * conj z) + (R z : ℂ) * (N z - C₁ * conj z) := by
      simp only [f₀, c, Complex.ofReal_sub]; ring
    rw [hsub]
    have hnorm_c : ‖c‖ = r_max * ‖C₁‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_max_pos.le]
    have hR_nonneg : 0 ≤ R z := le_trans hr_min_pos.le hR1
    have h1 : ‖((R z - r_max : ℝ) : ℂ) * (C₁ * conj z)‖ =
        (r_max - R z) * ‖C₁‖ * ‖z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hR2), Complex.norm_conj]; ring
    have h2 : ‖(R z : ℂ) * (N z - C₁ * conj z)‖ ≤
        r_max * ((r_min / (2 * r_max)) * ‖C₁‖ * ‖z‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_nonneg]
      calc R z * ‖N z - C₁ * conj z‖
          ≤ r_max * ‖N z - C₁ * conj z‖ := mul_le_mul_of_nonneg_right hR2 (norm_nonneg _)
        _ ≤ r_max * ((r_min / (2 * r_max)) * ‖C₁‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left hNz hr_max_pos.le
    have h3 : r_max * ((r_min / (2 * r_max)) * ‖C₁‖ * ‖z‖) =
        (r_min / 2) * ‖C₁‖ * ‖z‖ := by
      field_simp [hr_max_pos.ne']
    have hpos_Cz : 0 < ‖C₁‖ * ‖z‖ :=
      mul_pos (norm_pos_iff.mpr hC₁_ne) (norm_pos_iff.mpr hz_ne)
    calc ‖((R z - r_max : ℝ) : ℂ) * (C₁ * conj z) + (R z : ℂ) * (N z - C₁ * conj z)‖
        ≤ ‖((R z - r_max : ℝ) : ℂ) * (C₁ * conj z)‖ +
            ‖(R z : ℂ) * (N z - C₁ * conj z)‖ := norm_add_le _ _
      _ ≤ (r_max - R z) * ‖C₁‖ * ‖z‖ + (r_min / 2) * ‖C₁‖ * ‖z‖ := by linarith
      _ ≤ (r_max - r_min) * ‖C₁‖ * ‖z‖ + (r_min / 2) * ‖C₁‖ * ‖z‖ := by
          nlinarith
      _ < r_max * ‖C₁‖ * ‖z‖ := by nlinarith
      _ = ‖c‖ * ‖z‖ := by rw [hnorm_c]
  have hf₀_0 : f₀ 0 = 0 := by simp [f₀, R]
  have hf₀_cont : ContinuousAt f₀ 0 := by
    rw [Metric.continuousAt_iff, hf₀_0]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ :=
      Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hlt)
    let δ : ℝ := min δ₁ (ε / (2 * ‖c‖))
    have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    rw [dist_zero_right] at hz ⊢
    by_cases hz0 : z = 0
    · simpa [hz0, hf₀_0] using hε
    · have hz1 : z ∈ ball (0 : ℂ) δ₁ := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hz (min_le_left _ _)
      have hbd := hball₁ hz1 hz0
      have htri : ‖f₀ z‖ ≤ ‖f₀ z - c * conj z‖ + ‖c * conj z‖ := by
        simpa [sub_add_cancel] using norm_add_le (f₀ z - c * conj z) (c * conj z)
      have hcc : ‖c * conj z‖ = ‖c‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]
      have hzε : ‖z‖ < ε / (2 * ‖c‖) := lt_of_lt_of_le hz (min_le_right _ _)
      have h2c : 2 * ‖c‖ * ‖z‖ < ε :=
        (lt_div_iff₀' (by positivity : 0 < 2 * ‖c‖)).mp hzε
      linarith
  refine ⟨L₀, f₀, c, hc_ne, hf₀_cont, hf₀_0, ?_, hlt⟩
  filter_upwards [L₀.hγ_ev, hw_all, hG_ev, hden_bounds, hdw_eq] with z
    ⟨_, hγz_ne, hres_z⟩ hwa hGz ⟨hd1, _⟩ hdwz L₀' hL₀'_φ hL₀'_γ
  by_cases hz0 : z = 0
  · subst hz0
    have hpt0 : L₀.φ.1.symm 0 = TauCeti.PunctureFilling.center C.branchMap i := by
      rw [← L₀.hφy, L₀.φ.1.left_inv L₀.hy]
    rw [hf₀_0]
    have hres0 : C.resolve (L₀.φ.1.symm 0) = Projectivization.embedReal pR := by
      rw [hpt0, C.resolve_center, hi_real]
    exact secantVal_of_isolated C Q L₀' ⟨pR, hiso, hres0⟩
  · have hz2_pos : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz0) 2
    have hwedge_ne : wedge3 (w z) (fun k ↦ conj (w z k)) ≠ 0 := by
      intro h0
      have : normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) = 0 := normSq3_eq_zero.mpr h0
      nlinarith
    have hnr : C.resolve (L₀.φ.1.symm z) ∉
        Set.range (Projectivization.embedReal (σ := Fin 3)) := by
      rw [hres_z, mem_range_embedReal_secantLift_iff Q hγz_ne]
      intro h0
      apply hwedge_ne
      have hw_eq : w z = lam⁻¹ • Q.QC⁻¹.1.mulVec (L₀.γ z) := by
        simp only [w, secantLift_apply]
      have hcw_eq : (fun k ↦ conj (w z k)) =
          conj lam⁻¹ • (fun k ↦ conj (Q.QC⁻¹.1.mulVec (L₀.γ z) k)) := by
        ext k; simp [hw_eq, map_mul]
      rw [hcw_eq, hw_eq, wedge3_smul_left, wedge3_smul_right, h0, smul_zero, smul_zero]
    rw [secantVal_of_not_real C Q L₀' hnr]
    have hlift_L₀' : secantLift Q L₀'.γ 0 = secantLift Q L₀.γ z := by
      simp [secantLift_apply, hL₀'_γ]
    have hdlift_L₀' : deriv (secantLift Q L₀'.γ) 0 = deriv (secantLift Q L₀.γ) z := by
      have hfn : secantLift Q L₀'.γ = fun t ↦ secantLift Q L₀.γ (z + t) := by
        ext t k; simp [secantLift_apply, hL₀'_γ]
      rw [hfn]
      have hza : ∀ k : Fin 3,
          AnalyticAt ℂ (fun u ↦ secantLift Q L₀.γ u k) z := fun k ↦ by
        have heq : (fun u ↦ secantLift Q L₀.γ u k) = fun u ↦ lam * w u k := by
          ext u; simp [w, mul_inv_cancel_left₀ hlam_ne]
        rw [heq]; exact analyticAt_const.mul (hwa k)
      ext k
      have hcomp : ∀ j : Fin 3, HasDerivAt (fun t ↦ secantLift Q L₀.γ (z + t) j)
          (deriv (fun u ↦ secantLift Q L₀.γ u j) z) 0 := fun j ↦ by
        have hd : HasDerivAt (fun u ↦ secantLift Q L₀.γ u j)
            (deriv (fun u ↦ secantLift Q L₀.γ u j) z) (z + (0 : ℂ)) := by
          rw [add_zero]; exact (hza j).differentiableAt.hasDerivAt
        simpa [Function.comp_def, mul_one] using
          HasDerivAt.comp (0 : ℂ) hd ((hasDerivAt_id (0 : ℂ)).const_add z)
      rw [deriv_pi_apply (fun j ↦ (hcomp j).differentiableAt) k, (hcomp k).deriv,
        deriv_pi_apply (fun j ↦ (hza j).differentiableAt) k]
    rw [hlift_L₀', hdlift_L₀']
    have hlam_inv : lam⁻¹ ≠ 0 := inv_ne_zero hlam_ne
    have hdamp : acnodeDamping (acnodePts C Q) (secantLift Q L₀.γ z) =
        acnodeDamping (acnodePts C Q) (w z) :=
      (acnodeDamping_smul _ hlam_inv _).symm
    have hraw :
        secantRaw (LinearMap.proj 1) (secantLift Q L₀.γ z) (deriv (secantLift Q L₀.γ) z) =
          secantRaw (LinearMap.proj 1) (w z) (deriv w z) := by
      have hsc := secantRaw_smul_change (LinearMap.proj 1) (c := lam⁻¹) (α := 1) hlam_inv 0
        (secantLift Q L₀.γ z) (deriv (secantLift Q L₀.γ) z)
      simp only [zero_smul, zero_add, mul_one, one_mul] at hsc
      rw [← hdwz] at hsc
      exact hsc.symm
    rw [hdamp, hraw, hGz]
    have hR_eq :
        R z = G z / (normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) / (4 * ‖z‖ ^ 2)) :=
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hz0
    simp only [f₀, hR_eq, secantRaw_eq, secantRatio_eq, LinearMap.proj_apply, N]
    have hden_pos : 0 < normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) := by nlinarith
    have hden_ne : (normSq3 (wedge3 (w z) (fun k ↦ conj (w z k))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hz2c : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz2_pos.ne'
    push_cast
    field_simp [hden_ne, hz2c]

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
