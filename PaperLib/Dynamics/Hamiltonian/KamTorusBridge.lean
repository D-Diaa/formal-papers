module

public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import PaperLib.Dynamics.Hamiltonian.Diophantine

import PaperLib.Dynamics.Hamiltonian.AnalyticStrip
import PaperLib.Dynamics.Hamiltonian.StripFourierSolver
import PaperLib.Dynamics.Hamiltonian.ComplexHamiltonianDeriv
import PaperLib.Dynamics.Hamiltonian.KamTorusIdentities
import PaperLib.Dynamics.Hamiltonian.LagrangianKamNewton
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Real-Analytic KAM Persistence Bridge

Connects the complex-strip direct Lagrangian-graph KAM Newton convergence theorem
`Dynamics.kam_newton_converge` to the real-analytic `EuclideanSpace ℝ ι` statement of
`Dynamics.kam_analytic_invariant_torus`.

## Main declarations

- `Dynamics.kam_analytic_invariant_torus_aux`: pure-proof under standard Lean axioms of
  real-analytic KAM persistence for
  nearly integrable Kolmogorov non-degenerate action-angle Hamiltonians with Diophantine frequency.
-/

open scoped Matrix Matrix.Norms.Operator InnerProductSpace Topology
open ContinuousLinearMap

namespace Dynamics

section BridgeHelpers

variable {ι : Type*} [Fintype ι]

private lemma norm_ofLp_le (x : EuclideanSpace ℝ ι) : ‖x.ofLp‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ PiLp.norm_apply_le x i

private lemma norm_toLp_le (y : ι → ℝ) :
    ‖WithLp.toLp 2 y‖ ≤ Real.sqrt (Fintype.card ι) * ‖y‖ := by
  have hsq : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i : ι, ‖y i‖ ^ 2 ≤ ∑ _i : ι, ‖y‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
      _ = (Fintype.card ι : ℝ) * ‖y‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_sq_le_sq hsq (by positivity)

omit [Fintype ι] in
private lemma ofRealVec_fderiv_real_eq [Finite ι] {g : (ι → ℂ) → (ι → ℂ)} {x : ι → ℝ}
    (hg : DifferentiableAt ℂ g (ofRealVec x)) (hreal : IsRealVecOnReal g) :
    let gR : (ι → ℝ) → (ι → ℝ) := fun y i ↦ (g (ofRealVec y) i).re
    DifferentiableAt ℝ gR x ∧
      ∀ v : ι → ℝ,
        ofRealVec (fderiv ℝ gR x v) = fderiv ℂ g (ofRealVec x) (ofRealVec v) := by
  cases nonempty_fintype ι
  intro gR
  have hcomp : gR = (reVecCLM ι) ∘ g ∘ (ofRealVecCLM ι) := rfl
  have hgR_diff : DifferentiableAt ℝ gR x := by
    rw [hcomp]
    exact (reVecCLM ι).differentiableAt.comp x
      ((hg.restrictScalars ℝ).comp x (ofRealVecCLM ι).differentiableAt)
  have heq : (ofRealVecCLM ι) ∘ gR = g ∘ (ofRealVecCLM ι) := by
    ext y i
    exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (hreal i y).symm)
  have hd1 : HasFDerivAt ((ofRealVecCLM ι) ∘ gR)
      ((ofRealVecCLM ι).comp (fderiv ℝ gR x)) x :=
    (ofRealVecCLM ι).hasFDerivAt.comp x hgR_diff.hasFDerivAt
  have hd2 : HasFDerivAt (g ∘ (ofRealVecCLM ι))
      (((fderiv ℂ g (ofRealVec x)).restrictScalars ℝ).comp (ofRealVecCLM ι)) x :=
    (hg.hasFDerivAt.restrictScalars ℝ).comp x (ofRealVecCLM ι).hasFDerivAt
  rw [heq] at hd1
  have huniq := hd1.unique hd2
  refine ⟨hgR_diff, fun v ↦ ?_⟩
  exact congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℂ) ↦ L v) huniq

private lemma fderiv_real_euc_bound {g : (ι → ℂ) → (ι → ℂ)}
    (hg_diff : ∀ x : ι → ℝ, DifferentiableAt ℂ g (ofRealVec x))
    (hreal : IsRealVecOnReal g) {B : ℝ} (hB : 0 ≤ B)
    (hDg : ∀ x : ι → ℝ, ‖fderiv ℂ g (ofRealVec x)‖ ≤ B) :
    let u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun φ ↦ WithLp.toLp 2 (fun i ↦ (g (ofRealVec φ.ofLp) i).re)
    Differentiable ℝ u ∧
      (∀ φ : EuclideanSpace ℝ ι,
        ‖fderiv ℝ u φ‖ ≤ Real.sqrt (Fintype.card ι) * B) ∧
      (∀ φ a : EuclideanSpace ℝ ι,
        ofRealVec (fderiv ℝ u φ a).ofLp =
          fderiv ℂ g (ofRealVec φ.ofLp) (ofRealVec a.ofLp)) := by
  intro u
  let gR : (ι → ℝ) → (ι → ℝ) := fun y i ↦ (g (ofRealVec y) i).re
  let e := EuclideanSpace.equiv ι ℝ
  have hu_eq : u = e.symm.toContinuousLinearMap ∘ gR ∘ e.toContinuousLinearMap := rfl
  have hfd : ∀ φ : EuclideanSpace ℝ ι,
      HasFDerivAt u (e.symm.toContinuousLinearMap.comp
        ((fderiv ℝ gR φ.ofLp).comp e.toContinuousLinearMap)) φ := fun φ ↦ by
    have hgR := (ofRealVec_fderiv_real_eq (hg_diff φ.ofLp) hreal).1
    rw [hu_eq]
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp φ
      (hgR.hasFDerivAt.comp φ e.toContinuousLinearMap.hasFDerivAt)
  refine ⟨fun φ ↦ (hfd φ).differentiableAt, fun φ ↦ ?_, fun φ a ↦ ?_⟩
  · rw [(hfd φ).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
    change ‖WithLp.toLp 2 (fderiv ℝ gR φ.ofLp a.ofLp)‖ ≤ _
    have h1 : ‖fderiv ℝ gR φ.ofLp a.ofLp‖ ≤ B * ‖a‖ := by
      rw [← norm_ofRealVec, (ofRealVec_fderiv_real_eq (hg_diff φ.ofLp) hreal).2 a.ofLp]
      calc
        ‖fderiv ℂ g (ofRealVec φ.ofLp) (ofRealVec a.ofLp)‖
            ≤ ‖fderiv ℂ g (ofRealVec φ.ofLp)‖ * ‖ofRealVec a.ofLp‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ B * ‖a‖ := by
              rw [norm_ofRealVec]
              exact mul_le_mul (hDg φ.ofLp) (norm_ofLp_le a) (norm_nonneg _) hB
    calc
      ‖WithLp.toLp 2 (fderiv ℝ gR φ.ofLp a.ofLp)‖
          ≤ Real.sqrt (Fintype.card ι) * ‖fderiv ℝ gR φ.ofLp a.ofLp‖ := norm_toLp_le _
      _ ≤ Real.sqrt (Fintype.card ι) * (B * ‖a‖) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (Fintype.card ι) * B * ‖a‖ := by ring
  · rw [(hfd φ).fderiv]
    change ofRealVec (fderiv ℝ gR φ.ofLp a.ofLp) = _
    exact (ofRealVec_fderiv_real_eq (hg_diff φ.ofLp) hreal).2 a.ofLp

private lemma hamiltonianVectorField_of_complexification [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ}
    {HR : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hH : DifferentiableAt ℂ H (ofRealVec q.1.ofLp, ofRealVec q.2.ofLp))
    (hagree : ∀ᶠ p : (ι → ℝ) × (ι → ℝ) in 𝓝 (q.1.ofLp, q.2.ofLp),
      H (ofRealVec p.1, ofRealVec p.2) = (HR (WithLp.toLp 2 p.1, WithLp.toLp 2 p.2) : ℂ)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField HR q =
      (WithLp.toLp 2 (fun i ↦ (gradAction H (ofRealVec q.1.ofLp, ofRealVec q.2.ofLp) i).re),
       -WithLp.toLp 2 (fun i ↦ (gradTheta H (ofRealVec q.1.ofLp, ofRealVec q.2.ofLp) i).re)) := by
  let e := EuclideanSpace.equiv ι ℝ
  let eProd : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ]
      ((ι → ℝ) × (ι → ℝ)) :=
    e.toContinuousLinearMap.prodMap e.toContinuousLinearMap
  let ιProd : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ((ι → ℂ) × (ι → ℂ)) :=
    (ofRealVecCLM ι).prodMap (ofRealVecCLM ι)
  let pC : (ι → ℂ) × (ι → ℂ) := (ofRealVec q.1.ofLp, ofRealVec q.2.ofLp)
  have hHR_eq : HR =ᶠ[𝓝 q] Complex.reCLM ∘ H ∘ ιProd ∘ eProd := by
    have hcont : ContinuousAt eProd q := eProd.continuous.continuousAt
    refine (hcont.eventually hagree).mono fun x hx ↦ ?_
    change HR x = (H (ofRealVec (eProd x).1, ofRealVec (eProd x).2)).re
    rw [hx, Complex.ofReal_re]
    rfl
  have hd_comp : HasFDerivAt (Complex.reCLM ∘ H ∘ ιProd ∘ eProd)
      (Complex.reCLM.comp (((fderiv ℂ H pC).restrictScalars ℝ).comp (ιProd.comp eProd))) q :=
    Complex.reCLM.hasFDerivAt.comp q
      ((hH.hasFDerivAt.restrictScalars ℝ).comp q (ιProd.comp eProd).hasFDerivAt)
  have hd_HR : HasFDerivAt HR
      (Complex.reCLM.comp (((fderiv ℂ H pC).restrictScalars ℝ).comp (ιProd.comp eProd))) q :=
    hd_comp.congr_of_eventuallyEq hHR_eq
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (gradTheta H pC i).re)
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (gradAction H pC i).re)
  have hclm :
      Complex.reCLM.comp (((fderiv ℂ H pC).restrictScalars ℝ).comp (ιProd.comp eProd)) =
      (innerSL ℝ a).coprod (innerSL ℝ b) := by
    refine ContinuousLinearMap.ext fun ⟨v, w⟩ ↦ ?_
    change (fderiv ℂ H pC (ofRealVec v.ofLp, ofRealVec w.ofLp)).re =
      ⟪a, v⟫_ℝ + ⟪b, w⟫_ℝ
    rw [fderiv_eq_dot_gradTheta_add_gradAction, Complex.add_re, Complex.re_sum, Complex.re_sum,
      PiLp.inner_apply, PiLp.inner_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · change (gradTheta H pC i * (v.ofLp i : ℂ)).re = v.ofLp i * (gradTheta H pC i).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
    · change (gradAction H pC i * (w.ofLp i : ℂ)).re = w.ofLp i * (gradAction H pC i).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  rw [hclm] at hd_HR
  exact TauCeti.stdSymplecticForm_hamiltonianVectorField hd_HR

private lemma grad_and_hessII_add_const_mul [DecidableEq ι]
    {U : Set ((ι → ℂ) × (ι → ℂ))} (hU : IsOpen U)
    {H₀ F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hH₀ : AnalyticOnNhd ℂ H₀ U) (hF : AnalyticOnNhd ℂ F U)
    (c : ℂ) {p : (ι → ℂ) × (ι → ℂ)} (hp : p ∈ U) :
    let H := fun q ↦ H₀ q + c * F q
    gradTheta H p = gradTheta H₀ p + c • gradTheta F p ∧
    gradAction H p = gradAction H₀ p + c • gradAction F p ∧
    hessII H p = hessII H₀ p + c • hessII F p := by
  intro H
  have hfd_pt : ∀ q ∈ U, fderiv ℂ H q = fderiv ℂ H₀ q + c • fderiv ℂ F q := by
    intro q hq
    have hd0 := (hH₀ q hq).differentiableAt.hasFDerivAt
    have hdF := (hF q hq).differentiableAt.hasFDerivAt.const_mul c
    exact (hd0.add hdF).fderiv
  have hgt : ∀ q ∈ U, gradTheta H q = gradTheta H₀ q + c • gradTheta F q := fun q hq ↦ by
    ext i; simp only [gradTheta_apply, hfd_pt q hq, add_apply, smul_apply, Pi.add_apply,
      Pi.smul_apply]
  have hga : ∀ q ∈ U, gradAction H q = gradAction H₀ q + c • gradAction F q := by
    intro q hq
    ext i; simp only [gradAction_apply, hfd_pt q hq, add_apply, smul_apply, Pi.add_apply,
      Pi.smul_apply]
  have hga_eq : gradAction H =ᶠ[𝓝 p] fun q ↦ gradAction H₀ q + c • gradAction F q :=
    Filter.eventually_of_mem (hU.mem_nhds hp) hga
  have hd_ga0 : DifferentiableAt ℂ (gradAction H₀) p :=
    (analyticOnNhd_gradAction hU hH₀ p hp).differentiableAt
  have hd_gaF : DifferentiableAt ℂ (gradAction F) p :=
    (analyticOnNhd_gradAction hU hF p hp).differentiableAt
  have hfd_ga : fderiv ℂ (gradAction H) p =
      fderiv ℂ (gradAction H₀) p + c • fderiv ℂ (gradAction F) p := by
    rw [hga_eq.fderiv_eq]
    exact (hd_ga0.hasFDerivAt.add (hd_gaF.hasFDerivAt.const_smul c)).fderiv
  refine ⟨hgt p hp, hga p hp, ?_⟩
  ext i j
  change fderiv ℂ (gradAction H) p (0, Pi.single j 1) i =
    fderiv ℂ (gradAction H₀) p (0, Pi.single j 1) i +
      c * fderiv ℂ (gradAction F) p (0, Pi.single j 1) i
  rw [hfd_ga]; rfl

private lemma isUnit_of_injective_mulVec [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hinj : Function.Injective (fun v : ι → ℂ ↦ M *ᵥ v)) : IsUnit M := by
  have hlin_inj : Function.Injective (Matrix.toLin' M) := hinj
  have hlin_bij : Function.Bijective (Matrix.toLin' M) :=
    ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
  let e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
    LinearEquiv.ofBijective (Matrix.toLin' M) hlin_bij
  let N : Matrix ι ι ℂ := Matrix.toLin'.symm e.symm.toLinearMap
  have hMN : M * N = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'.apply_symm_apply]
    exact LinearMap.ext fun v ↦ e.apply_symm_apply v
  have hNM : N * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'.apply_symm_apply]
    exact LinearMap.ext fun v ↦ e.symm_apply_apply v
  exact isUnit_iff_exists.mpr ⟨N, hMN, hNM⟩

private lemma kam_analytic_nonempty [Nonempty ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        AnalyticOnNhd ℝ u Set.univ ∧ AnalyticOnNhd ℝ v Set.univ ∧
        IsQuasiperiodicInvariantTorus (perturbedHamiltonian h f ε) D I₀
          (gradient h I₀) δ u v := by
  classical
  let d : ℕ := Fintype.card ι
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hd1 : 1 ≤ d := Fintype.card_pos (α := ι)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  let y₀ : ι → ℝ := I₀.ofLp
  let ωVec : EuclideanSpace ℝ ι := gradient h I₀
  let ω : ι → ℝ := ωVec.ofLp
  -- Step 1: Open ball inside D and complexification of h and f
  obtain ⟨rD_euc, hrD_euc_pos, hballD_euc⟩ := Metric.isOpen_iff.mp hD I₀ hI₀
  let rD : ℝ := rD_euc / Real.sqrt (d : ℝ)
  have hrD_pos : 0 < rD := div_pos hrD_euc_pos hsqrt_pos
  have hball_toLp_mem_D :
      ∀ y : ι → ℝ, y ∈ Metric.ball y₀ rD → WithLp.toLp 2 y ∈ D := by
    intro y hy
    apply hballD_euc
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hsub : WithLp.toLp 2 y - I₀ = WithLp.toLp 2 (y - y₀) := by ext i; rfl
    rw [hsub]
    calc
      ‖WithLp.toLp 2 (y - y₀)‖ ≤ Real.sqrt (d : ℝ) * ‖y - y₀‖ := norm_toLp_le _
      _ < Real.sqrt (d : ℝ) * rD := mul_lt_mul_of_pos_left hy hsqrt_pos
      _ = rD_euc := mul_div_cancel₀ _ hsqrt_pos.ne'
  let e := EuclideanSpace.equiv ι ℝ
  let h_pi : (ι → ℝ) → ℝ := fun y ↦ h (WithLp.toLp 2 y)
  have hh_pi_an : AnalyticAt ℝ h_pi y₀ :=
    (hh I₀ hI₀).comp_of_eq (e.symm.toContinuousLinearMap.analyticAt y₀) rfl
  obtain ⟨r_h, M_h, hC, hr_h_pos, hM_h_nn, hhC_an, hhC_bd, hhC_real⟩ :=
    exists_complexification_at hh_pi_an
  let f_pi : (ι → ℝ) × (ι → ℝ) → ℝ :=
    fun p ↦ f (WithLp.toLp 2 p.1, WithLp.toLp 2 p.2)
  have hf_pi_per : ∀ θ y : ι → ℝ, y ∈ Metric.ball y₀ rD → ∀ k : ι → ℤ,
      f_pi (θ + fun i ↦ 2 * Real.pi * (k i : ℝ), y) = f_pi (θ, y) := by
    intro θ y hy k
    have hshift : WithLp.toLp 2 (θ + fun i ↦ 2 * Real.pi * (k i : ℝ)) =
        WithLp.toLp 2 θ + twoPiLatticeVec k := by ext i; rfl
    change f (WithLp.toLp 2 (θ + fun i ↦ 2 * Real.pi * (k i : ℝ)), WithLp.toLp 2 y) = _
    rw [hshift]
    exact hf_per (WithLp.toLp 2 θ) (WithLp.toLp 2 y) (hball_toLp_mem_D y hy) k
  have hf_pi_an : ∀ θ : ι → ℝ, AnalyticAt ℝ f_pi (θ, y₀) := fun θ ↦ by
    let eProd := e.symm.toContinuousLinearMap.prodMap e.symm.toContinuousLinearMap
    exact (hf_an (WithLp.toLp 2 θ, I₀) ⟨Set.mem_univ _, hI₀⟩).comp_of_eq
      (eProd.analyticAt (θ, y₀)) rfl
  obtain ⟨s_F, r_F, M_F, F, hs_F_pos, hr_F_pos, _, hM_F_nn, hF_an, hF_bd, hF_per, hF_real⟩ :=
    exists_periodic_strip_complexification hrD_pos hf_pi_per hf_pi_an
  -- Step 2: Common strip-ball domain and properties of H₀(θ, y) = hC(y)
  let H₀ : (ι → ℂ) × (ι → ℂ) → ℂ := fun p ↦ hC p.2
  let s₀ : ℝ := s_F
  let r₀ : ℝ := min r_h r_F
  have hs₀_pos : 0 < s₀ := hs_F_pos
  have hr₀_pos : 0 < r₀ := lt_min hr_h_pos hr_F_pos
  let U₀ : Set ((ι → ℂ) × (ι → ℂ)) :=
    complexStrip ι s₀ ×ˢ Metric.ball (ofRealVec y₀) r₀
  have hU₀_open : IsOpen U₀ := (isOpen_complexStrip s₀).prod Metric.isOpen_ball
  have hH₀_an_full : AnalyticOnNhd ℂ H₀ (Set.univ ×ˢ Metric.ball (ofRealVec y₀) r_h) :=
    fun p hp ↦ (hhC_an p.2 hp.2).comp_of_eq
      ((ContinuousLinearMap.snd ℂ (ι → ℂ) (ι → ℂ)).analyticAt p) rfl
  have hH₀_an : AnalyticOnNhd ℂ H₀ U₀ := hH₀_an_full.mono
    (Set.prod_mono (Set.subset_univ _) (Metric.ball_subset_ball (min_le_left _ _)))
  have hF_an0 : AnalyticOnNhd ℂ F U₀ := hF_an.mono
    (Set.prod_mono Set.Subset.rfl (Metric.ball_subset_ball (min_le_right _ _)))
  have hH₀_fd : ∀ θ : ι → ℂ, ∀ y ∈ Metric.ball (ofRealVec y₀) r_h,
      fderiv ℂ H₀ (θ, y) =
        (fderiv ℂ hC y).comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (ι → ℂ)) := by
    intro θ y hy
    have hd := (hhC_an y hy).differentiableAt.hasFDerivAt.comp (θ, y)
      (ContinuousLinearMap.snd ℂ (ι → ℂ) (ι → ℂ)).hasFDerivAt
    exact hd.fderiv
  have hH₀_gt : ∀ θ : ι → ℂ, ∀ y ∈ Metric.ball (ofRealVec y₀) r_h,
      gradTheta H₀ (θ, y) = 0 := by
    intro θ y hy
    ext i
    rw [gradTheta_apply, hH₀_fd θ y hy]
    change fderiv ℂ hC y 0 = 0
    exact map_zero _
  have hH₀_ga_indep : ∀ θ : ι → ℂ, ∀ y ∈ Metric.ball (ofRealVec y₀) r_h,
      gradAction H₀ (θ, y) = gradAction H₀ (0, y) := by
    intro θ y hy
    ext i
    rw [gradAction_apply, gradAction_apply, hH₀_fd θ y hy, hH₀_fd 0 y hy]
  have hH₀_hessII_indep : ∀ θ : ι → ℂ, ∀ y ∈ Metric.ball (ofRealVec y₀) r_h,
      hessII H₀ (θ, y) = hessII H₀ (0, y) := by
    intro θ y hy
    have hopen : IsOpen ((Set.univ : Set (ι → ℂ)) ×ˢ Metric.ball (ofRealVec y₀) r_h) :=
      isOpen_univ.prod Metric.isOpen_ball
    let g_snd : (ι → ℂ) → (ι → ℂ) := fun w ↦ gradAction H₀ (0, w)
    have hg_snd_diff : DifferentiableAt ℂ g_snd y :=
      (analyticOnNhd_gradAction hopen hH₀_an_full (0, y)
        ⟨Set.mem_univ _, hy⟩).differentiableAt.comp y
        ((differentiableAt_const (0 : ι → ℂ)).prodMk differentiableAt_id)
    have hfd_eq : ∀ θ' : ι → ℂ,
        fderiv ℂ (gradAction H₀) (θ', y) =
          (fderiv ℂ g_snd y).comp
            (ContinuousLinearMap.snd ℂ (ι → ℂ) (ι → ℂ)) := fun θ' ↦ by
      have hev : gradAction H₀ =ᶠ[𝓝 (θ', y)] g_snd ∘ Prod.snd :=
        Filter.eventually_of_mem (hopen.mem_nhds ⟨Set.mem_univ _, hy⟩)
          fun q hq ↦ hH₀_ga_indep q.1 q.2 hq.2
      rw [hev.fderiv_eq]
      exact (hg_snd_diff.hasFDerivAt.comp (θ', y)
        (ContinuousLinearMap.snd ℂ (ι → ℂ) (ι → ℂ)).hasFDerivAt).fderiv
    ext i j
    change fderiv ℂ (gradAction H₀) (θ, y) (0, Pi.single j 1) i =
      fderiv ℂ (gradAction H₀) (0, y) (0, Pi.single j 1) i
    rw [hfd_eq θ, hfd_eq 0]
  -- Step 3: Relate gradAction H₀ and M₀ = hessII H₀ (0, ofRealVec y₀) to ∇h and D(∇h)
  have hga_h_real : ∀ y ∈ Metric.ball y₀ (min r_h rD),
      gradAction H₀ (0, ofRealVec y) = ofRealVec (gradient h (WithLp.toLp 2 y)).ofLp := by
    intro y hy
    have hy_h : y ∈ Metric.ball y₀ r_h := Metric.ball_subset_ball (min_le_left _ _) hy
    have hy_D : WithLp.toLp 2 y ∈ D :=
      hball_toLp_mem_D y (Metric.ball_subset_ball (min_le_right _ _) hy)
    have hh_diff : DifferentiableAt ℝ h (WithLp.toLp 2 y) := (hh _ hy_D).differentiableAt
    have hyC_h : ofRealVec y ∈ Metric.ball (ofRealVec y₀) r_h := by
      simpa [Metric.mem_ball, dist_eq_norm, ← ofRealVec_sub] using hy_h
    have hhC_diff : DifferentiableAt ℂ hC (ofRealVec y) :=
      (hhC_an (ofRealVec y) hyC_h).differentiableAt
    have hev : Complex.ofRealCLM ∘ h_pi =ᶠ[𝓝 y] hC ∘ ofRealVecCLM ι :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_h) fun z hz ↦ (hhC_real z hz).symm
    have hd1 : HasFDerivAt (Complex.ofRealCLM ∘ h_pi)
        (Complex.ofRealCLM.comp (fderiv ℝ h_pi y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y
        (hh_diff.comp y e.symm.toContinuousLinearMap.differentiableAt).hasFDerivAt
    have hd2 : HasFDerivAt (hC ∘ ofRealVecCLM ι)
        (((fderiv ℂ hC (ofRealVec y)).restrictScalars ℝ).comp (ofRealVecCLM ι)) y :=
      (hhC_diff.hasFDerivAt.restrictScalars ℝ).comp y (ofRealVecCLM ι).hasFDerivAt
    have huniq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    ext i
    have hsingle :=
      congrArg (fun L : (ι → ℝ) →L[ℝ] ℂ ↦ L (Pi.single i (1 : ℝ))) huniq
    have hsingleC : ofRealVec (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℂ) := by
      ext j; by_cases hji : j = i <;> simp [hji]
    have hga_i :
        gradAction H₀ (0, ofRealVec y) i = fderiv ℂ hC (ofRealVec y) (Pi.single i 1) := by
      rw [gradAction_apply, hH₀_fd 0 (ofRealVec y) hyC_h]
      rfl
    have hpi_i : fderiv ℝ h_pi y (Pi.single i (1 : ℝ)) =
        (gradient h (WithLp.toLp 2 y)).ofLp i := by
      have hd_hpi : HasFDerivAt h_pi ((fderiv ℝ h (WithLp.toLp 2 y)).comp
          e.symm.toContinuousLinearMap) y :=
        hh_diff.hasFDerivAt.comp y e.symm.toContinuousLinearMap.hasFDerivAt
      rw [hd_hpi.fderiv, ContinuousLinearMap.comp_apply]
      change fderiv ℝ h (WithLp.toLp 2 y) (WithLp.toLp 2 (Pi.single i (1 : ℝ))) = _
      rw [← inner_gradient_left, PiLp.inner_apply]
      simp [Pi.single_apply]
    rw [hga_i, ← hsingleC]
    change (((fderiv ℂ hC (ofRealVec y)).restrictScalars ℝ).comp (ofRealVecCLM ι))
      (Pi.single i (1 : ℝ)) = _
    rw [← hsingle]
    change (fderiv ℝ h_pi y (Pi.single i (1 : ℝ)) : ℂ) = _
    rw [hpi_i]
    rfl
  have hga_y₀ : ∀ θ : ι → ℂ, gradAction H₀ (θ, ofRealVec y₀) = ofRealVec ω := by
    intro θ
    rw [hH₀_ga_indep θ (ofRealVec y₀) (Metric.mem_ball_self hr_h_pos)]
    exact hga_h_real y₀ (Metric.mem_ball_self (lt_min hr_h_pos hrD_pos))
  let M₀ : Matrix ι ι ℂ := hessII H₀ (0, ofRealVec y₀)
  have hM₀_mulVec : ∀ v : ι → ℝ,
      M₀ *ᵥ ofRealVec v =
        ofRealVec ((fderiv ℝ (gradient h) I₀ (WithLp.toLp 2 v)).ofLp) := by
    let g_euc : (ι → ℝ) → (ι → ℝ) := fun y ↦ (gradient h (WithLp.toLp 2 y)).ofLp
    have hcomp : g_euc =
        e.toContinuousLinearMap ∘ (gradient h) ∘ e.symm.toContinuousLinearMap := rfl
    have hgeuc_fd : HasFDerivAt g_euc (e.toContinuousLinearMap.comp
        ((fderiv ℝ (gradient h) I₀).comp e.symm.toContinuousLinearMap)) y₀ := by
      rw [hcomp]
      exact e.toContinuousLinearMap.hasFDerivAt.comp y₀
        (hnd.2.1.hasFDerivAt.comp y₀ e.symm.toContinuousLinearMap.hasFDerivAt)
    have hopen_h : IsOpen ((Set.univ : Set (ι → ℂ)) ×ˢ Metric.ball (ofRealVec y₀) r_h) :=
      isOpen_univ.prod Metric.isOpen_ball
    have hga_diff0 : DifferentiableAt ℂ (gradAction H₀) (0, ofRealVec y₀) :=
      (analyticOnNhd_gradAction hopen_h hH₀_an_full _
        ⟨Set.mem_univ _, Metric.mem_ball_self hr_h_pos⟩).differentiableAt
    let emb : (ι → ℝ) →L[ℝ] ((ι → ℂ) × (ι → ℂ)) :=
      (0 : (ι → ℝ) →L[ℝ] (ι → ℂ)).prod (ofRealVecCLM ι)
    have hev : (ofRealVecCLM ι) ∘ g_euc =ᶠ[𝓝 y₀] (gradAction H₀) ∘ emb := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (lt_min hr_h_pos hrD_pos))) fun y hy ↦ ?_
      exact (hga_h_real y hy).symm
    have hd1 : HasFDerivAt ((ofRealVecCLM ι) ∘ g_euc)
        ((ofRealVecCLM ι).comp (e.toContinuousLinearMap.comp
          ((fderiv ℝ (gradient h) I₀).comp e.symm.toContinuousLinearMap))) y₀ :=
      (ofRealVecCLM ι).hasFDerivAt.comp y₀ hgeuc_fd
    have hd2 : HasFDerivAt ((gradAction H₀) ∘ emb)
        (((fderiv ℂ (gradAction H₀) (0, ofRealVec y₀)).restrictScalars ℝ).comp emb) y₀ :=
      (hga_diff0.hasFDerivAt.restrictScalars ℝ).comp y₀ emb.hasFDerivAt
    have huniq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    intro v
    have hv := congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℂ) ↦ L v) huniq
    have hM : M₀ *ᵥ ofRealVec v =
        fderiv ℂ (gradAction H₀) (0, ofRealVec y₀) (0, ofRealVec v) := by
      rw [fderiv_gradAction_apply, Matrix.mulVec_zero, zero_add]
    rw [hM]
    exact hv.symm
  have hM₀_unit : IsUnit M₀ := by
    refine isUnit_of_injective_mulVec fun w₁ w₂ hEq ↦ ?_
    let w : ι → ℂ := w₁ - w₂
    have hw0 : M₀ *ᵥ w = 0 := by
      change M₀ *ᵥ w₁ = M₀ *ᵥ w₂ at hEq
      change M₀ *ᵥ (w₁ - w₂) = 0
      rw [Matrix.mulVec_sub, hEq, sub_self]
    let wR : ι → ℝ := fun i ↦ (w i).re
    let wI : ι → ℝ := fun i ↦ (w i).im
    have hw_decomp : w = ofRealVec wR + Complex.I • ofRealVec wI := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply, wR, wI]
      exact (Complex.re_add_im (w i)).symm.trans (by ring)
    have hsplit : M₀ *ᵥ ofRealVec wR + Complex.I • (M₀ *ᵥ ofRealVec wI) = 0 := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← hw_decomp]; exact hw0
    have hreal_part :
        ∀ i : ι, (M₀ *ᵥ ofRealVec wR) i = 0 ∧ (M₀ *ᵥ ofRealVec wI) i = 0 := by
      intro i
      have hre_im :
          ((M₀ *ᵥ ofRealVec wR) i).im = 0 ∧ ((M₀ *ᵥ ofRealVec wI) i).im = 0 := by
        rw [hM₀_mulVec wR, hM₀_mulVec wI]
        exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩
      have h0i := congrArg (fun z : ι → ℂ ↦ z i) hsplit
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0i
      have hre0 := congrArg Complex.re h0i
      have him0 := congrArg Complex.im h0i
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, Complex.zero_re, Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im,
        hre_im.1, hre_im.2, neg_zero, add_zero] at hre0 him0
      exact ⟨Complex.ext hre0 hre_im.1, Complex.ext him0 hre_im.2⟩
    have hwR0 : wR = 0 := by
      have h0 : ofRealVec ((fderiv ℝ (gradient h) I₀ (WithLp.toLp 2 wR)).ofLp) = 0 := by
        rw [← hM₀_mulVec wR]; ext i; exact (hreal_part i).1
      have h1 :
          fderiv ℝ (gradient h) I₀ (WithLp.toLp 2 wR) = fderiv ℝ (gradient h) I₀ 0 := by
        rw [map_zero]
        ext i
        exact Complex.ofReal_eq_zero.mp (congrArg (fun z : ι → ℂ ↦ z i) h0)
      have h2 := hnd.2.2.1 h1
      ext i
      exact congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) h2
    have hwI0 : wI = 0 := by
      have h0 : ofRealVec ((fderiv ℝ (gradient h) I₀ (WithLp.toLp 2 wI)).ofLp) = 0 := by
        rw [← hM₀_mulVec wI]; ext i; exact (hreal_part i).2
      have h1 :
          fderiv ℝ (gradient h) I₀ (WithLp.toLp 2 wI) = fderiv ℝ (gradient h) I₀ 0 := by
        rw [map_zero]
        ext i
        exact Complex.ofReal_eq_zero.mp (congrArg (fun z : ι → ℂ ↦ z i) h0)
      have h2 := hnd.2.2.1 h1
      ext i
      exact congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) h2
    have hw_eq0 : w = 0 := by rw [hw_decomp, hwR0, hwI0]; simp
    exact sub_eq_zero.mp hw_eq0
  -- Step 4: Shrunken strip-ball parameters, uniform Cauchy/Taylor bounds, and threshold ε₀
  let s₁ : ℝ := min 1 (s₀ / 2)
  let r₁ : ℝ := r₀ / 2
  have hs₁_pos : 0 < s₁ := lt_min zero_lt_one (half_pos hs₀_pos)
  have hs₁_le : s₁ ≤ 1 := min_le_left _ _
  have hs₁_lt : s₁ < s₀ := (min_le_right _ _).trans_lt (half_lt_self hs₀_pos)
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  have hr₁_lt : r₁ < r₀ := half_lt_self hr₀_pos
  let ρc : ℝ := min (s₀ - s₁) (r₀ - r₁)
  have hρc_pos : 0 < ρc := lt_min (sub_pos.mpr hs₁_lt) (sub_pos.mpr hr₁_lt)
  let M_tot : ℝ := M_h + M_F
  have hM_tot_nn : 0 ≤ M_tot := add_nonneg hM_h_nn hM_F_nn
  let L_H : ℝ := max 1 (max (3 * M_tot / ρc) (max (9 * M_tot / ρc ^ 2) (27 * M_tot / ρc ^ 3)))
  have hL_H1 : 1 ≤ L_H := le_max_left _ _
  let L_F : ℝ := max 1 (max (3 * M_F / ρc) (9 * M_F / ρc ^ 2))
  have hL_F1 : 1 ≤ L_F := le_max_left _ _
  have hL_F_pos : 0 < L_F := by linarith
  let κ : ℝ := max 1 ‖Ring.inverse M₀‖
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκ_inv : ‖Ring.inverse M₀‖ ≤ κ := le_max_right _ _
  have hκ_pos : 0 < κ := by linarith
  let ρStar : ℝ := min (min (s₁ / 4) (r₁ / 2))
    (min (1 / 2) (min (1 / (28 * (d : ℝ) * L_H * κ))
      (min (δ / (2 * Real.sqrt (d : ℝ))) (rD_euc / (2 * Real.sqrt (d : ℝ))))))
  have hρStar_pos : 0 < ρStar := by
    have h1 : 0 < 1 / (28 * (d : ℝ) * L_H * κ) := by positivity
    have h2 : 0 < δ / (2 * Real.sqrt (d : ℝ)) := by positivity
    have h3 : 0 < rD_euc / (2 * Real.sqrt (d : ℝ)) := by positivity
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by norm_num) (lt_min h1 (lt_min h2 h3)))
  have hρStar_s : ρStar ≤ s₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hρStar_r : ρStar ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρStar_half : ρStar ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρStar_avg : 7 * (d : ℝ) * L_H * ρStar ≤ 1 / (4 * κ) := by
    have hle : ρStar ≤ 1 / (28 * (d : ℝ) * L_H * κ) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hpos_den : 0 < 28 * (d : ℝ) * L_H * κ := by positivity
    have h1 : 7 * (d : ℝ) * L_H * ρStar ≤
        7 * (d : ℝ) * L_H * (1 / (28 * (d : ℝ) * L_H * κ)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    refine h1.trans_eq ?_
    have hne1 : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hne2 : L_H ≠ 0 := by linarith
    have hne3 : κ ≠ 0 := hκ_pos.ne'
    field_simp
    ring
  have hsqrt_ρ_lt_δ : Real.sqrt (d : ℝ) * ρStar < δ := by
    have hle : ρStar ≤ δ / (2 * Real.sqrt (d : ℝ)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have h1 : Real.sqrt (d : ℝ) * ρStar ≤
        Real.sqrt (d : ℝ) * (δ / (2 * Real.sqrt (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hle hsqrt_pos.le
    have h2 : Real.sqrt (d : ℝ) * (δ / (2 * Real.sqrt (d : ℝ))) = δ / 2 := by
      field_simp [hsqrt_pos.ne']
    linarith
  have hsqrt_ρ_lt_rD : Real.sqrt (d : ℝ) * ρStar < rD_euc := by
    have hle : ρStar ≤ rD_euc / (2 * Real.sqrt (d : ℝ)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    have h1 : Real.sqrt (d : ℝ) * ρStar ≤
        Real.sqrt (d : ℝ) * (rD_euc / (2 * Real.sqrt (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hle hsqrt_pos.le
    have h2 : Real.sqrt (d : ℝ) * (rD_euc / (2 * Real.sqrt (d : ℝ))) = rD_euc / 2 := by
      field_simp [hsqrt_pos.ne']
    linarith
  have hF_cauchy := hamiltonian_cauchy_and_taylor_bounds hs₁_lt hr₁_lt hM_F_nn hF_an0
    (fun p hp ↦ hF_bd p ⟨hp.1, Metric.ball_subset_ball (min_le_right _ _) hp.2⟩)
  let e₀ : ℝ := kamThreshold γ τ d s₁ L_H κ ρStar
  have he₀_pos : 0 < e₀ := kamThreshold_pos hd1 hs₁_pos hL_H1 hκ1 hρStar_pos
  let ε₀ : ℝ := min 1 (min (1 / (4 * κ * L_F)) (e₀ / L_F))
  have hε₀_pos : 0 < ε₀ :=
    lt_min zero_lt_one (lt_min (by positivity) (div_pos he₀_pos hL_F_pos))
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_le1 : |ε| ≤ 1 := (hε.trans_le (min_le_left _ _)).le
  have hε_hess : |ε| * L_F ≤ 1 / (4 * κ) := by
    have hle : |ε| ≤ 1 / (4 * κ * L_F) :=
      (hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have h1 : |ε| * L_F ≤ 1 / (4 * κ * L_F) * L_F :=
      mul_le_mul_of_nonneg_right hle hL_F_pos.le
    refine h1.trans_eq ?_
    have hne : L_F ≠ 0 := hL_F_pos.ne'
    have hneκ : κ ≠ 0 := hκ_pos.ne'
    field_simp
  have hε_init : |ε| * L_F ≤ e₀ := by
    have hle : |ε| ≤ e₀ / L_F :=
      (hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    exact (mul_le_mul_of_nonneg_right hle hL_F_pos.le).trans_eq (div_mul_cancel₀ _ hL_F_pos.ne')
  -- Step 5: Construct KamEnv for H_ε = H₀ + ε F and apply kam_newton_converge
  let H_ε : (ι → ℂ) × (ι → ℂ) → ℂ := fun p ↦ H₀ p + (ε : ℂ) * F p
  have hH_ε_an0 : AnalyticOnNhd ℂ H_ε U₀ :=
    fun p hp ↦ (hH₀_an p hp).add (analyticAt_const.mul (hF_an0 p hp))
  have hH_ε_bd0 : ∀ p ∈ U₀, ‖H_ε p‖ ≤ M_tot := fun p hp ↦ by
    have h1 : ‖H₀ p‖ ≤ M_h := hhC_bd p.2 (Metric.ball_subset_ball (min_le_left _ _) hp.2)
    have h2 : ‖F p‖ ≤ M_F :=
      hF_bd p ⟨hp.1, Metric.ball_subset_ball (min_le_right _ _) hp.2⟩
    calc
      ‖H₀ p + (ε : ℂ) * F p‖ ≤ ‖H₀ p‖ + ‖(ε : ℂ) * F p‖ := norm_add_le _ _
      _ = ‖H₀ p‖ + |ε| * ‖F p‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ M_h + 1 * M_F := add_le_add h1 (mul_le_mul hε_le1 h2 (norm_nonneg _) zero_le_one)
      _ = M_tot := by simp [M_tot]
  have hU₁_sub : complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁ ⊆ U₀ :=
    Set.prod_mono (complexStrip_mono hs₁_lt.le) (Metric.ball_subset_ball hr₁_lt.le)
  have hH_ε_cauchy :=
    hamiltonian_cauchy_and_taylor_bounds hs₁_lt hr₁_lt hM_tot_nn hH_ε_an0 hH_ε_bd0
  have hB1 : 3 * M_tot / ρc ≤ L_H := (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : 9 * M_tot / ρc ^ 2 ≤ L_H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB3 : 27 * M_tot / ρc ^ 3 ≤ L_H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hH_ε_agree : ∀ θ : ι → ℝ, ∀ y ∈ Metric.ball y₀ r₁,
      H_ε (ofRealVec θ, ofRealVec y) =
        (perturbedHamiltonian h f ε (WithLp.toLp 2 θ, WithLp.toLp 2 y) : ℂ) := by
    intro θ y hy
    have hy_h : y ∈ Metric.ball y₀ r_h :=
      Metric.ball_subset_ball (hr₁_lt.le.trans (min_le_left _ _)) hy
    have hy_F : y ∈ Metric.ball y₀ r_F :=
      Metric.ball_subset_ball (hr₁_lt.le.trans (min_le_right _ _)) hy
    change hC (ofRealVec y) + (ε : ℂ) * F (ofRealVec θ, ofRealVec y) = _
    rw [hhC_real y hy_h, hF_real θ y hy_F, perturbedHamiltonian_apply]
    push_cast
    rfl
  let P_ε : KamEnv ι :=
    { ω := ω, γ := γ, τ := τ, hω := hdioph, y₀ := y₀
      s₁ := s₁, r₁ := r₁
      hs₁_pos := hs₁_pos, hs₁_le := hs₁_le, hr₁_pos := hr₁_pos
      H := H_ε, boundH := M_tot, hboundH := hM_tot_nn
      hH_an := hH_ε_an0.mono hU₁_sub
      hH_per := fun θ hθ y hy k ↦ by
        have hy_F : y ∈ Metric.ball (ofRealVec y₀) r_F :=
          Metric.ball_subset_ball (hr₁_lt.le.trans (min_le_right _ _)) hy
        have hθ_F : θ ∈ complexStrip ι s_F := complexStrip_mono hs₁_lt.le hθ
        change hC y + (ε : ℂ) * F (θ + twoPiLatticeComplex k, y) = hC y + (ε : ℂ) * F (θ, y)
        rw [hF_per θ hθ_F y hy_F k]
      hH_real := fun θ y hy ↦ by rw [hH_ε_agree θ y hy]; exact Complex.ofReal_im _
      hH_bd := fun p hp ↦ hH_ε_bd0 p (hU₁_sub hp)
      derivBound := L_H, hderivBound := hL_H1
      hgrad_bd := fun p hp ↦
        ⟨(hH_ε_cauchy.2.1 p hp).1.trans hB1, (hH_ε_cauchy.2.1 p hp).2.trans hB1⟩
      hhess_bd := fun p hp ↦
        ⟨(hH_ε_cauchy.2.2.1 p hp).1.trans hB2, (hH_ε_cauchy.2.2.1 p hp).2.1.trans hB2,
         (hH_ε_cauchy.2.2.1 p hp).2.2.1.trans hB2, (hH_ε_cauchy.2.2.1 p hp).2.2.2.trans hB2⟩
      hhessII_lip := fun p hp q hq ↦
        (hH_ε_cauchy.2.2.2.1 p hp q hq).trans (mul_le_mul_of_nonneg_right hB3 (norm_nonneg _))
      htay_act := fun p hp q hq ↦
        (hH_ε_cauchy.2.2.2.2.1 p hp q hq).trans (mul_le_mul_of_nonneg_right hB3 (sq_nonneg _))
      htay_ang := fun p hp q hq ↦
        (hH_ε_cauchy.2.2.2.2.2 p hp q hq).trans (mul_le_mul_of_nonneg_right hB3 (sq_nonneg _))
      M₀ := M₀, hM₀_unit := hM₀_unit, κ := κ, hκ_ge := hκ1, hκ_inv := hκ_inv
      hhessII_close := fun θ hθ ↦ by
        have hp1 :
            (θ, ofRealVec y₀) ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁ :=
          ⟨hθ, Metric.mem_ball_self hr₁_pos⟩
        have hlin := (grad_and_hessII_add_const_mul hU₀_open hH₀_an hF_an0 (ε : ℂ)
          (hU₁_sub hp1)).2.2
        have h0 : hessII H₀ (θ, ofRealVec y₀) = M₀ :=
          hH₀_hessII_indep θ (ofRealVec y₀) (Metric.mem_ball_self hr_h_pos)
        change ‖hessII H_ε (θ, ofRealVec y₀) - M₀‖ ≤ 1 / (4 * κ)
        rw [hlin, h0, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hF2 : ‖hessII F (θ, ofRealVec y₀)‖ ≤ L_F :=
          (hF_cauchy.2.2.1 _ hp1).2.2.2.trans ((le_max_right _ _).trans (le_max_right _ _))
        exact (mul_le_mul_of_nonneg_left hF2 (abs_nonneg _)).trans hε_hess
      ρStar := ρStar, hρStar_pos := hρStar_pos, hρStar_s := hρStar_s,
      hρStar_r := hρStar_r, hρStar_half := hρStar_half, hρStar_avg := hρStar_avg }
  have hinit₁ : ∀ z ∈ complexStrip ι (P_ε.s₁ / 2),
      ‖ofRealVec P_ε.ω - gradAction P_ε.H (z, ofRealVec P_ε.y₀)‖ ≤
        kamThreshold P_ε.γ P_ε.τ (Fintype.card ι) P_ε.s₁
          P_ε.derivBound P_ε.κ P_ε.ρStar := by
    intro z hz
    have hz1 : z ∈ complexStrip ι s₁ := complexStrip_mono (by linarith) hz
    have hp1 :
        (z, ofRealVec y₀) ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁ :=
      ⟨hz1, Metric.mem_ball_self hr₁_pos⟩
    have hlin := (grad_and_hessII_add_const_mul hU₀_open hH₀_an hF_an0 (ε : ℂ)
      (hU₁_sub hp1)).2.1
    change ‖ofRealVec ω - gradAction H_ε (z, ofRealVec y₀)‖ ≤ e₀
    rw [hlin, hga_y₀ z, sub_add_cancel_left, norm_neg, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    have hF1 : ‖gradAction F (z, ofRealVec y₀)‖ ≤ L_F :=
      (hF_cauchy.2.1 _ hp1).2.trans ((le_max_left _ _).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left hF1 (abs_nonneg _)).trans hε_init
  have hinit₂ : ∀ z ∈ complexStrip ι (P_ε.s₁ / 2),
      ‖gradTheta P_ε.H (z, ofRealVec P_ε.y₀)‖ ≤
        kamThreshold P_ε.γ P_ε.τ (Fintype.card ι) P_ε.s₁
          P_ε.derivBound P_ε.κ P_ε.ρStar := by
    intro z hz
    have hz1 : z ∈ complexStrip ι s₁ := complexStrip_mono (by linarith) hz
    have hp1 :
        (z, ofRealVec y₀) ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁ :=
      ⟨hz1, Metric.mem_ball_self hr₁_pos⟩
    have hlin := (grad_and_hessII_add_const_mul hU₀_open hH₀_an hF_an0 (ε : ℂ)
      (hU₁_sub hp1)).1
    change ‖gradTheta H_ε (z, ofRealVec y₀)‖ ≤ e₀
    rw [hlin, hH₀_gt z (ofRealVec y₀) (Metric.mem_ball_self hr_h_pos), zero_add, norm_smul,
      Complex.norm_real, Real.norm_eq_abs]
    have hF1 : ‖gradTheta F (z, ofRealVec y₀)‖ ≤ L_F :=
      (hF_cauchy.2.1 _ hp1).1.trans ((le_max_left _ _).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left hF1 (abs_nonneg _)).trans hε_init
  obtain ⟨uC, vC, huC_an, hvC_an, huC_per, hvC_per, huC_real, hvC_real,
    huvC_bd, huvC_pde, hΩ_zero⟩ := kam_newton_converge P_ε hinit₁ hinit₂
  -- Step 6: Restrict (uC, vC) to real EuclideanSpace ℝ ι and verify all torus axioms
  let u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun φ ↦ WithLp.toLp 2 (fun i ↦ (uC (ofRealVec φ.ofLp) i).re)
  let v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun φ ↦ WithLp.toLp 2 (fun i ↦ (vC (ofRealVec φ.ofLp) i).re)
  have hs4_pos : 0 < s₁ / 4 := by linarith
  have hreal_an : ∀ g : (ι → ℂ) → (ι → ℂ),
      AnalyticOnNhd ℂ g (complexStrip ι (s₁ / 4)) →
      IsTwoPiPeriodicOnC g (complexStrip ι (s₁ / 4)) →
      (∀ z ∈ complexStrip ι (s₁ / 4), ‖g z‖ ≤ ρStar) →
      AnalyticOnNhd ℝ
        (fun φ : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fun i ↦ (g (ofRealVec φ.ofLp) i).re))
        Set.univ := by
    intro g hg_an hg_per hg_bd φ _
    have hg_pi :
        AnalyticAt ℝ (fun x : ι → ℝ ↦ fun i ↦ (g (ofRealVec x) i).re) φ.ofLp := by
      refine AnalyticAt.pi fun i ↦ ?_
      have hcoord := analyticOnNhd_real_of_differentiableOn_complexStrip hs4_pos
        (g := fun z ↦ g z i) (M := ρStar)
        (fun z hz ↦ ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : ι ↦ ℂ) i).differentiableAt.comp
          z (hg_an z hz).differentiableAt).differentiableWithinAt)
        (fun z hz k ↦ congrArg (fun w : ι → ℂ ↦ w i) (hg_per z hz k))
        (fun z hz ↦ (norm_le_pi_norm (g z) i).trans (hg_bd z hz))
      exact hcoord φ.ofLp (Set.mem_univ _)
    exact (e.symm.toContinuousLinearMap.analyticAt _).comp_of_eq
      (hg_pi.comp_of_eq (e.toContinuousLinearMap.analyticAt φ) rfl) rfl
  have hu_an : AnalyticOnNhd ℝ u Set.univ :=
    hreal_an uC huC_an huC_per (fun z hz ↦ (huvC_bd z hz).1)
  have hv_an : AnalyticOnNhd ℝ v Set.univ :=
    hreal_an vC hvC_an hvC_per (fun z hz ↦ (huvC_bd z hz).2.1)
  have huC_diff_real : ∀ x : ι → ℝ, DifferentiableAt ℂ uC (ofRealVec x) :=
    fun x ↦ (huC_an (ofRealVec x) (ofRealVec_mem_complexStrip hs4_pos x)).differentiableAt
  have hvC_diff_real : ∀ x : ι → ℝ, DifferentiableAt ℂ vC (ofRealVec x) :=
    fun x ↦ (hvC_an (ofRealVec x) (ofRealVec_mem_complexStrip hs4_pos x)).differentiableAt
  have hu_fd := fderiv_real_euc_bound huC_diff_real huC_real hρStar_pos.le
    (fun x ↦ by
      rw [← norm_jac]
      exact (huvC_bd (ofRealVec x) (ofRealVec_mem_complexStrip hs4_pos x)).2.2.1)
  have hv_fd := fderiv_real_euc_bound hvC_diff_real hvC_real hρStar_pos.le
    (fun x ↦ by
      rw [← norm_jac]
      exact (huvC_bd (ofRealVec x) (ofRealVec_mem_complexStrip hs4_pos x)).2.2.2)
  have hu_norm :
      ∀ φ : EuclideanSpace ℝ ι, ‖u φ‖ ≤ Real.sqrt (d : ℝ) * ρStar := fun φ ↦ by
    refine (norm_toLp_le _).trans (mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le)
    refine (pi_norm_le_iff_of_nonneg hρStar_pos.le).mpr fun i ↦ ?_
    exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ i).trans
      (huvC_bd (ofRealVec φ.ofLp) (ofRealVec_mem_complexStrip hs4_pos φ.ofLp)).1)
  have hv_norm :
      ∀ φ : EuclideanSpace ℝ ι, ‖v φ‖ ≤ Real.sqrt (d : ℝ) * ρStar := fun φ ↦ by
    refine (norm_toLp_le _).trans (mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le)
    refine (pi_norm_le_iff_of_nonneg hρStar_pos.le).mpr fun i ↦ ?_
    exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ i).trans
      (huvC_bd (ofRealVec φ.ofLp) (ofRealVec_mem_complexStrip hs4_pos φ.ofLp)).2.1)
  have hofReal_u :
      ∀ φ : EuclideanSpace ℝ ι, ofRealVec (u φ).ofLp = uC (ofRealVec φ.ofLp) := by
    intro φ; ext i
    exact Complex.ext (Complex.ofReal_re _)
      ((Complex.ofReal_im _).trans (huC_real i φ.ofLp).symm)
  have hofReal_v :
      ∀ φ : EuclideanSpace ℝ ι, ofRealVec (v φ).ofLp = vC (ofRealVec φ.ofLp) := by
    intro φ; ext i
    exact Complex.ext (Complex.ofReal_re _)
      ((Complex.ofReal_im _).trans (hvC_real i φ.ofLp).symm)
  have hper_shift : ∀ (φ : EuclideanSpace ℝ ι) (k : ι → ℤ),
      ofRealVec (φ + twoPiLatticeVec k).ofLp = ofRealVec φ.ofLp + twoPiLatticeComplex k := by
    intro φ k; ext i; simp [twoPiLatticeVec_ofLp, twoPiLatticeComplex_apply]
  have htorus_fd : ∀ φ : EuclideanSpace ℝ ι,
      HasFDerivAt (torusEmbedding I₀ u v)
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) + fderiv ℝ u φ)).prod
          (fderiv ℝ v φ)) φ := fun φ ↦ by
    have h1 : HasFDerivAt (fun ψ ↦ ψ + u ψ)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) + fderiv ℝ u φ) φ :=
      (hasFDerivAt_id φ).add (hu_fd.1 φ).hasFDerivAt
    have h2 : HasFDerivAt (fun ψ ↦ I₀ + v ψ) (fderiv ℝ v φ) φ :=
      ((hv_fd.1 φ).hasFDerivAt).const_add I₀
    exact h1.prodMk h2
  refine ⟨u, v, hu_an, hv_an, ?_⟩
  rw [isQuasiperiodicInvariantTorus_iff]
  refine ⟨?_, ?_, hu_fd.1, hv_fd.1, ?_, ?_, ?_, ?_⟩
  · -- IsTwoPiPeriodic u
    intro φ k
    change WithLp.toLp 2 (fun i ↦ (uC (ofRealVec (φ + twoPiLatticeVec k).ofLp) i).re) = u φ
    rw [hper_shift, huC_per _ (ofRealVec_mem_complexStrip hs4_pos φ.ofLp) k]
  · -- IsTwoPiPeriodic v
    intro φ k
    change WithLp.toLp 2 (fun i ↦ (vC (ofRealVec (φ + twoPiLatticeVec k).ofLp) i).re) = v φ
    rw [hper_shift, hvC_per _ (ofRealVec_mem_complexStrip hs4_pos φ.ofLp) k]
  · -- ∀ φ, I₀ + v φ ∈ D
    intro φ
    apply hballD_euc
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hv_norm φ).trans_lt hsqrt_ρ_lt_rD
  · -- C¹ bounds < δ
    intro φ
    exact ⟨(hu_norm φ).trans_lt hsqrt_ρ_lt_δ, (hv_norm φ).trans_lt hsqrt_ρ_lt_δ,
      (hu_fd.2.1 φ).trans_lt hsqrt_ρ_lt_δ, (hv_fd.2.1 φ).trans_lt hsqrt_ρ_lt_δ⟩
  · -- Symplectic isotropy
    intro φ a b
    rw [(htorus_fd φ).fderiv, TauCeti.stdSymplecticForm_apply]
    let z := ofRealVec φ.ofLp
    let A := 1 + jac uC z
    let B := jac vC z
    let aC := ofRealVec a.ofLp
    let bC := ofRealVec b.ofLp
    have hA_apply : ∀ w : EuclideanSpace ℝ ι,
        ofRealVec (w + fderiv ℝ u φ w).ofLp = A *ᵥ ofRealVec w.ofLp := fun w ↦ by
      rw [WithLp.ofLp_add, ofRealVec_add, hu_fd.2.2 φ w, ← jac_mulVec]
      simp only [A, Matrix.add_mulVec, Matrix.one_mulVec, z]
    have hB_apply : ∀ w : EuclideanSpace ℝ ι,
        ofRealVec (fderiv ℝ v φ w).ofLp = B *ᵥ ofRealVec w.ofLp := fun w ↦ by
      rw [hv_fd.2.2 φ w, ← jac_mulVec]
    have hC0 : ((⟪a + fderiv ℝ u φ a, fderiv ℝ v φ b⟫_ℝ -
        ⟪fderiv ℝ v φ a, b + fderiv ℝ u φ b⟫_ℝ : ℝ) : ℂ) = 0 := by
      have hdot : ((⟪a + fderiv ℝ u φ a, fderiv ℝ v φ b⟫_ℝ -
          ⟪fderiv ℝ v φ a, b + fderiv ℝ u φ b⟫_ℝ : ℝ) : ℂ) =
          dotProduct (A *ᵥ aC) (B *ᵥ bC) - dotProduct (B *ᵥ aC) (A *ᵥ bC) := by
        simp only [Complex.ofReal_sub, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Complex.ofReal_sum, Complex.ofReal_mul, dotProduct]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
        · rw [← hA_apply a, ← hB_apply b, ofRealVec_apply, ofRealVec_apply, mul_comm]
        · rw [← hB_apply a, ← hA_apply b, ofRealVec_apply, ofRealVec_apply, mul_comm]
      rw [hdot, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose, ← Matrix.vecMul_transpose,
        Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
        ← dotProduct_sub, ← Matrix.sub_mulVec,
        hΩ_zero z (ofRealVec_mem_complexStrip hs4_pos φ.ofLp), Matrix.zero_mulVec,
        dotProduct_zero]
    exact Complex.ofReal_eq_zero.mp hC0
  · -- Hamiltonian orbit equation
    intro φ t
    let ψ := φ + t • ωVec
    have hline : HasDerivAt (fun s : ℝ ↦ φ + s • ωVec) ωVec t := by
      have h1 := ((hasDerivAt_id t).smul_const ωVec).const_add φ
      rw [one_smul] at h1
      exact h1
    have horbit := (htorus_fd ψ).comp_hasDerivAt t hline
    have hmem_z : ofRealVec ψ.ofLp ∈ complexStrip ι (s₁ / 4) :=
      ofRealVec_mem_complexStrip hs4_pos ψ.ofLp
    have hv_ball : (I₀ + v ψ).ofLp ∈ Metric.ball y₀ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm, WithLp.ofLp_add, add_sub_cancel_left]
      have h1 : ‖(v ψ).ofLp‖ ≤ ρStar := by
        rw [← norm_ofRealVec, hofReal_v ψ]
        exact (huvC_bd _ hmem_z).2.1
      exact h1.trans_lt (hρStar_r.trans_lt (half_lt_self hr₁_pos))
    have hq_mem : (ofRealVec (ψ + u ψ).ofLp, ofRealVec (I₀ + v ψ).ofLp) ∈
        complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁ := by
      refine ⟨ofRealVec_mem_complexStrip hs₁_pos _, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, ← ofRealVec_sub, norm_ofRealVec, ← dist_eq_norm]
      exact hv_ball
    have hopen_r1 : IsOpen ((Set.univ : Set (ι → ℝ)) ×ˢ Metric.ball y₀ r₁) :=
      isOpen_univ.prod Metric.isOpen_ball
    have hvf := hamiltonianVectorField_of_complexification (H := H_ε)
      (HR := perturbedHamiltonian h f ε) (q := torusEmbedding I₀ u v ψ)
      ((hH_ε_an0 _ (hU₁_sub hq_mem)).differentiableAt)
      (Filter.eventually_of_mem (hopen_r1.mem_nhds ⟨Set.mem_univ _, hv_ball⟩)
        fun p hp ↦ hH_ε_agree p.1 p.2 hp.2)
    have hK_eq : (ofRealVec (ψ + u ψ).ofLp, ofRealVec (I₀ + v ψ).ofLp) =
        (ofRealVec ψ.ofLp + uC (ofRealVec ψ.ofLp), ofRealVec y₀ + vC (ofRealVec ψ.ofLp)) :=
      Prod.ext (by dsimp only; rw [WithLp.ofLp_add, ofRealVec_add, hofReal_u ψ])
        (by dsimp only; rw [WithLp.ofLp_add, ofRealVec_add, hofReal_v ψ])
    have hpde := huvC_pde (ofRealVec ψ.ofLp) hmem_z
    have hrhs : ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) + fderiv ℝ u ψ).prod
        (fderiv ℝ v ψ)) ωVec =
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
          (perturbedHamiltonian h f ε) (torusEmbedding I₀ u v ψ) := by
      rw [hvf]
      apply Prod.ext <;> ext i
      · change ωVec.ofLp i + (fderiv ℝ u ψ ωVec).ofLp i =
          (gradAction H_ε (ofRealVec (ψ + u ψ).ofLp, ofRealVec (I₀ + v ψ).ofLp) i).re
        rw [hK_eq, ← hpde.1]
        have hdu := congrArg (fun w : ι → ℂ ↦ (w i).re) (hu_fd.2.2 ψ ωVec)
        change ((fderiv ℝ u ψ) ωVec).ofLp i =
          ((fderiv ℂ uC (ofRealVec ψ.ofLp)) (ofRealVec P_ε.ω) i).re at hdu
        rw [hdu, Pi.add_apply, Complex.add_re, add_comm]
        rfl
      · change (fderiv ℝ v ψ ωVec).ofLp i =
          -(gradTheta H_ε (ofRealVec (ψ + u ψ).ofLp, ofRealVec (I₀ + v ψ).ofLp) i).re
        rw [hK_eq]
        have h2 := congrArg (fun w : ι → ℂ ↦ (w i).re) hpde.2
        have hdv := congrArg (fun w : ι → ℂ ↦ (w i).re) (hv_fd.2.2 ψ ωVec)
        change ((fderiv ℝ v ψ) ωVec).ofLp i =
          ((fderiv ℂ vC (ofRealVec ψ.ofLp)) (ofRealVec P_ε.ω) i).re at hdv
        rw [hdv, h2, Pi.neg_apply, Complex.neg_re]
    rw [hrhs] at horbit
    exact horbit

end BridgeHelpers

public section

/-- Pure-proof under standard Lean axioms backend for `Dynamics.kam_analytic_invariant_torus`:
real-analytic KAM
persistence for nearly integrable Kolmogorov non-degenerate action-angle Hamiltonians with
Diophantine frequency vector. -/
theorem kam_analytic_invariant_torus_aux
    {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        AnalyticOnNhd ℝ u Set.univ ∧ AnalyticOnNhd ℝ v Set.univ ∧
        IsQuasiperiodicInvariantTorus (perturbedHamiltonian h f ε) D I₀
          (gradient h I₀) δ u v := by
  by_cases hEmpty : IsEmpty ι
  · have hsub : ∀ x y : EuclideanSpace ℝ ι, x = y := fun x y ↦ by
      ext i; exact (hEmpty.false i).elim
    refine ⟨1, zero_lt_one, fun ε _ ↦ ⟨fun _ ↦ 0, fun _ ↦ 0, analyticOnNhd_const,
      analyticOnNhd_const, ?_⟩⟩
    rw [isQuasiperiodicInvariantTorus_iff]
    refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, differentiable_const 0, differentiable_const 0,
      fun _ ↦ by simpa only [add_zero] using hI₀,
      fun φ ↦ ⟨by simpa using hδ, by simpa using hδ,
        by rw [fderiv_const_apply (0 : EuclideanSpace ℝ ι), norm_zero]; exact hδ,
        by rw [fderiv_const_apply (0 : EuclideanSpace ℝ ι), norm_zero]; exact hδ⟩,
      fun φ a b ↦ by
        rw [TauCeti.stdSymplecticForm_apply,
          hsub (fderiv ℝ (torusEmbedding I₀ (fun _ ↦ 0) (fun _ ↦ 0)) φ a).1 0,
          hsub (fderiv ℝ (torusEmbedding I₀ (fun _ ↦ 0) (fun _ ↦ 0)) φ a).2 0,
          inner_zero_left, inner_zero_left, sub_self],
      fun φ t ↦ ?_⟩
    have hconst : (fun s : ℝ ↦
        torusEmbedding I₀ (fun _ ↦ 0) (fun _ ↦ 0) (φ + s • gradient h I₀)) =
        fun _ : ℝ ↦ ((0 : EuclideanSpace ℝ ι), (0 : EuclideanSpace ℝ ι)) := by
      funext s
      exact Prod.ext (hsub _ 0) (hsub _ 0)
    have hvf0 : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
        (perturbedHamiltonian h f ε)
        (torusEmbedding I₀ (fun _ ↦ 0) (fun _ ↦ 0) (φ + t • gradient h I₀)) = (0, 0) :=
      Prod.ext (hsub _ 0) (hsub _ 0)
    rw [hconst, hvf0]
    exact hasDerivAt_const t (0, 0)
  · exact @kam_analytic_nonempty ι _ (not_isEmpty_iff.mp hEmpty)
      D hD h hh I₀ hI₀ hnd γ τ hdioph f hf_per hf_an δ hδ

end

end Dynamics
