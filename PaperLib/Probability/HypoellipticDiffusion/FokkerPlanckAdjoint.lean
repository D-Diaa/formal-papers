module

public import PaperLib.Probability.HypoellipticDiffusion.TransitionFisher
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lebesgue Integration by Parts and Formal Fokker–Planck Adjoint Duality

This module establishes Lebesgue integration by parts on `ι → ℝ` for coordinate partials and
divergence-free vector fields, defines the formal `L²(volume)` adjoint
`BoundaryLangevinDiffusion.adjointAt` of the Langevin generator, proves its joint continuity and
uniform polynomial-weighted decay on `B.evolvedRho f₀`, and establishes exact generator-adjoint
duality `∫ (L_s F) ρ_s = ∫ F (L_s^* ρ_s)` for every admissible observable `F` and `s > 0`.

## Main declarations

- `ProbabilityTheory.dotProduct_self_nonneg`,
  `ProbabilityTheory.HasPolynomialGrowth.exists_le_mul_one_add_dotProduct_pow`,
  `ProbabilityTheory.integrable_of_weighted_bound`: polynomial-decay `L¹(volume)` utilities.
- `ProbabilityTheory.integral_coordPartial_eq_zero`, `ProbabilityTheory.coordPartial_mul`,
  `ProbabilityTheory.coordPartial_eval_mul`, `ProbabilityTheory.integral_coordPartial_mul_eq_neg`,
  `ProbabilityTheory.integral_vecFieldAct_mul_eq_neg`: Lebesgue integration by parts on `ι → ℝ`.
- `ProbabilityTheory.BoundaryLangevinDiffusion.adjointAt`: formal Fokker–Planck adjoint `L_s^*`.
- `ProbabilityTheory.BoundaryLangevinDiffusion.continuousOn_adjointAt_evolvedRho`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.exists_uniform_weighted_abs_adjointAt_evolvedRho_le`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.integrable_poly_mul_iteratedFDeriv_evolvedRho`,
  `ProbabilityTheory.BoundaryLangevinDiffusion.integral_generatorAt_mul_evolvedRho_eq`:
  regularity, polynomial decay, and generator-adjoint duality for `L_s^* ρ_s`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace ProbabilityTheory

/-! ### Section 1: Polynomial Growth Bounds and Lebesgue Integration by Parts -/

section LebesgueIntegrationByParts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Nonnegativity of `dotProduct y y` on `ι → ℝ`. -/
lemma dotProduct_self_nonneg (y : ι → ℝ) : 0 ≤ dotProduct y y :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)

omit [DecidableEq ι] in
/-- Norm control `‖y‖ ≤ 1 + y · y` on `ι → ℝ`. -/
lemma norm_le_one_add_dotProduct (y : ι → ℝ) : ‖y‖ ≤ 1 + dotProduct y y := by
  have hy_nn : 0 ≤ dotProduct y y := dotProduct_self_nonneg y
  rw [pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  rw [Real.norm_eq_abs]
  have hsq : (y i) ^ 2 ≤ dotProduct y y := sq_le_dotProduct_self y i
  have habs : |y i| ≤ 1 + (y i) ^ 2 := by
    have : 0 ≤ (|y i| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (y i)]
  linarith

omit [DecidableEq ι] in
/-- Polynomial growth relative to `(1 + y · y) ^ m` on `ι → ℝ`. -/
lemma HasPolynomialGrowth.exists_le_mul_one_add_dotProduct_pow {E' : Type*}
    [SeminormedAddCommGroup E'] {G : (ι → ℝ) → E'} (hG : HasPolynomialGrowth G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ y : ι → ℝ, ‖G y‖ ≤ C * (1 + dotProduct y y) ^ m := by
  obtain ⟨C₀, m, hC₀, hbd⟩ := (hasPolynomialGrowth_iff G).mp hG
  refine ⟨2 * C₀, by positivity, m, fun y ↦ ?_⟩
  have hy_nn : 0 ≤ dotProduct y y := dotProduct_self_nonneg y
  have h1 : ‖y‖ ^ m ≤ (1 + dotProduct y y) ^ m :=
    pow_le_pow_left₀ (norm_nonneg y) (norm_le_one_add_dotProduct y) m
  have h2 : (1 : ℝ) ≤ (1 + dotProduct y y) ^ m := one_le_pow₀ (by linarith)
  calc ‖G y‖ ≤ C₀ * (1 + ‖y‖ ^ m) := hbd y
    _ ≤ C₀ * (2 * (1 + dotProduct y y) ^ m) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀
    _ = (2 * C₀) * (1 + dotProduct y y) ^ m := by ring

omit [DecidableEq ι] in
/-- Weighted polynomial decay at exponent `Fintype.card ι` implies `L¹(volume)` integrability. -/
lemma integrable_of_weighted_bound {g : (ι → ℝ) → ℝ}
    (hg_asm : AEStronglyMeasurable g volume) {M : ℝ}
    (hbd : ∀ y : ι → ℝ, (1 + dotProduct y y) ^ Fintype.card ι * ‖g y‖ ≤ M) :
    Integrable g volume := by
  refine ((integrable_inv_one_add_dotProduct_pow (ι := ι)).const_mul M).mono' hg_asm
    (ae_of_all _ fun y ↦ ?_)
  have hpos : 0 < (1 + dotProduct y y) ^ Fintype.card ι := by
    have := dotProduct_self_nonneg y; positivity
  rw [inv_pow]
  calc ‖g y‖ = ((1 + dotProduct y y) ^ Fintype.card ι * ‖g y‖) *
        ((1 + dotProduct y y) ^ Fintype.card ι)⁻¹ := by
          rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ M * ((1 + dotProduct y y) ^ Fintype.card ι)⁻¹ :=
          mul_le_mul_of_nonneg_right (hbd y) (inv_nonneg.mpr hpos.le)

omit [Fintype ι] in
private lemma coordPartial_piCongrLeft_vol {ι' : Type*} [DecidableEq ι']
    (e : ι' ≃ ι) (i' : ι') (F : (ι → ℝ) → ℝ) (y : ι' → ℝ) :
    coordPartial i' (fun z : ι' → ℝ ↦ F (e.piCongrLeft (fun _ ↦ ℝ) z)) y =
      coordPartial (e i') F (e.piCongrLeft (fun _ ↦ ℝ) y) := by
  simp only [coordPartial_eq_deriv_update]
  have h1 : e.piCongrLeft (fun _ ↦ ℝ) y (e i') = y i' := by simp
  rw [h1]; congr 1; ext t; congr 1; ext j
  obtain ⟨k, rfl⟩ := e.surjective j
  by_cases hk : k = i'
  · subst hk; simp
  · simp [hk, e.injective.ne hk]

private lemma integral_coordPartial_eq_zero_fin {m : ℕ} (i : Fin m) {F : (Fin m → ℝ) → ℝ}
    (hF_diff : ∀ x : Fin m → ℝ, Differentiable ℝ (fun t : ℝ ↦ F (Function.update x i t)))
    (hF_int : Integrable F volume) (hcp_int : Integrable (coordPartial i F) volume) :
    ∫ x, coordPartial i F x = 0 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hmp : MeasurePreserving e
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have he_upd : ∀ (t : ℝ) (z : Fin n → ℝ) (s : ℝ),
        Function.update (e (t, z)) i s = e (s, z) := fun t z s ↦ by
      ext j; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.succAbove_ne]
    have he_i : ∀ (t : ℝ) (z : Fin n → ℝ), e (t, z) i = t := fun t z ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [← hmp.integral_comp']
    have hp1 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ coordPartial i F (e p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hcp_int
    have hp0 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F (e p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
    rw [integral_prod_symm _ hp1]
    have hae : ∀ᵐ z : Fin n → ℝ, ∫ t : ℝ, coordPartial i F (e (t, z)) = 0 := by
      filter_upwards [hp1.prod_left_ae, hp0.prod_left_ae] with z hz1 hz0
      have hcp : ∀ t : ℝ, coordPartial i F (e (t, z)) = deriv (fun s ↦ F (e (s, z))) t :=
        fun t ↦ by
          simp only [coordPartial_eq_deriv_update, he_i]; congr 1; ext s; rw [he_upd]
      have hdiff : Differentiable ℝ (fun s ↦ F (e (s, z))) := by
        rw [show (fun s ↦ F (e (s, z))) = fun s ↦ F (Function.update (e (0, z)) i s) from
          funext fun _ ↦ by rw [he_upd]]
        exact hF_diff (e (0, z))
      simp_rw [hcp] at hz1 ⊢
      exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
        (fun t ↦ (hdiff t).hasDerivAt) hz1 hz0
    rw [integral_congr_ae hae, integral_zero]

/-- Divergence theorem along a single coordinate axis: if `F` is differentiable along coordinate `i`
and both `F` and `coordPartial i F` belong to `L¹(volume)`, then `∫ coordPartial i F = 0`. -/
theorem integral_coordPartial_eq_zero (i : ι) {F : (ι → ℝ) → ℝ}
    (hF_diff : ∀ x : ι → ℝ, Differentiable ℝ (fun t : ℝ ↦ F (Function.update x i t)))
    (hF_int : Integrable F volume) (hcp_int : Integrable (coordPartial i F) volume) :
    ∫ x, coordPartial i F x = 0 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let em := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  have hmp : MeasurePreserving em (volume : Measure (Fin (Fintype.card ι) → ℝ))
      (volume : Measure (ι → ℝ)) := volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e
  let i' : Fin (Fintype.card ι) := e.symm i
  have hei' : e i' = i := e.apply_symm_apply i
  rw [← hmp.integral_comp']
  have hem_coe : ∀ y, em y = e.piCongrLeft (fun _ ↦ ℝ) y := fun _ ↦ rfl
  have hcp_eq : (fun y ↦ coordPartial i F (em y)) = coordPartial i' (fun y ↦ F (em y)) :=
    funext fun y ↦ by
      simp only [hem_coe, ← hei']; exact (coordPartial_piCongrLeft_vol e i' F y).symm
  have hf1 : Integrable (coordPartial i' (fun y ↦ F (em y))) volume := by
    rw [← hcp_eq]; exact (hmp.integrable_comp_emb em.measurableEmbedding).mpr hcp_int
  have hf0 : Integrable (fun y ↦ F (em y)) volume :=
    (hmp.integrable_comp_emb em.measurableEmbedding).mpr hF_int
  have hdiff' : ∀ y : Fin (Fintype.card ι) → ℝ,
      Differentiable ℝ (fun t : ℝ ↦ F (em (Function.update y i' t))) := fun y ↦ by
    have hfun : (fun t : ℝ ↦ F (em (Function.update y i' t))) =
        fun t : ℝ ↦ F (Function.update (em y) i t) := funext fun t ↦ congrArg F <|
      funext fun j ↦ by
        obtain ⟨k, rfl⟩ := e.surjective j
        by_cases hk : k = i'
        · subst hk; simp [hem_coe, ← hei']
        · simp [hem_coe, hk, ← hei', e.injective.ne hk]
    rw [hfun]; exact hF_diff (em y)
  rw [hcp_eq]
  exact integral_coordPartial_eq_zero_fin i' hdiff' hf0 hf1

omit [Fintype ι] in
/-- Product rule for `coordPartial i`. -/
lemma coordPartial_mul [Finite ι] (i : ι) {F G : (ι → ℝ) → ℝ} {y : ι → ℝ}
    (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) :
    coordPartial i (fun z ↦ F z * G z) y = coordPartial i F y * G y + F y * coordPartial i G y := by
  cases nonempty_fintype ι
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  have hupd : DifferentiableAt ℝ (Function.update y i) (y i) :=
    differentiable_update_coord y i (y i)
  have hF1 : DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update y i t)) (y i) :=
    DifferentiableAt.comp (y i) (by rwa [Function.update_eq_self]) hupd
  have hG1 : DifferentiableAt ℝ (fun t : ℝ ↦ G (Function.update y i t)) (y i) :=
    DifferentiableAt.comp (y i) (by rwa [Function.update_eq_self]) hupd
  simpa only [Function.update_eq_self] using deriv_fun_mul hF1 hG1

omit [Fintype ι] in
/-- Product rule for `coordPartial i (fun z ↦ z i * ρ z)`. -/
lemma coordPartial_eval_mul [Finite ι] (i : ι) {ρ : (ι → ℝ) → ℝ} {y : ι → ℝ}
    (hρ : DifferentiableAt ℝ ρ y) :
    coordPartial i (fun z ↦ z i * ρ z) y = ρ y + y i * coordPartial i ρ y := by
  have hev : DifferentiableAt ℝ (fun z : ι → ℝ ↦ z i) y := (differentiable_apply i) y
  rw [coordPartial_mul i hev hρ]
  have h1 : coordPartial i (fun z : ι → ℝ ↦ z i) y = 1 := by
    rw [coordPartial_eq_deriv_update]
    have hupd : (fun t : ℝ ↦ Function.update y i t i) = fun t ↦ t := funext fun t ↦ by simp
    rw [hupd, deriv_id'']
  rw [h1, one_mul]

/-- Integration by parts along coordinate `i` with respect to Lebesgue measure `volume`. -/
theorem integral_coordPartial_mul_eq_neg (i : ι) {F G : (ι → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hFG : Integrable (fun y ↦ F y * G y) volume)
    (hdFG : Integrable (fun y ↦ coordPartial i F y * G y) volume)
    (hFdG : Integrable (fun y ↦ F y * coordPartial i G y) volume) :
    ∫ y, coordPartial i F y * G y = -∫ y, F y * coordPartial i G y := by
  have hprod : coordPartial i (fun y ↦ F y * G y) =
      fun y ↦ coordPartial i F y * G y + F y * coordPartial i G y :=
    funext fun y ↦ coordPartial_mul i (hF y) (hG y)
  have hzero : ∫ y, coordPartial i (fun z ↦ F z * G z) y = 0 :=
    integral_coordPartial_eq_zero i
      (fun y ↦ (hF.mul hG).comp (differentiable_update_coord y i))
      hFG (hprod ▸ hdFG.add hFdG)
  rw [hprod, integral_add hdFG hFdG] at hzero
  linarith

/-- Integration by parts for a divergence-free `C¹` vector field `V` on `ι → ℝ`. -/
theorem integral_vecFieldAct_mul_eq_neg {V : (ι → ℝ) → (ι → ℝ)}
    (hV : Differentiable ℝ V)
    (hdiv : ∀ y : ι → ℝ, ∑ i : ι, coordPartial i (fun z ↦ V z i) y = 0)
    {F G : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hVFG : ∀ i : ι, Integrable (fun y ↦ V y i * F y * G y) volume)
    (hdVFG : ∀ i : ι, Integrable (fun y ↦ coordPartial i (fun z ↦ V z i) y * F y * G y) volume)
    (hVdFG : ∀ i : ι, Integrable (fun y ↦ V y i * coordPartial i F y * G y) volume)
    (hVFdG : ∀ i : ι, Integrable (fun y ↦ V y i * F y * coordPartial i G y) volume) :
    ∫ y, vecFieldAct V F y * G y = -∫ y, F y * vecFieldAct V G y := by
  have hzero (i : ι) : ∫ y, (coordPartial i (fun z ↦ V z i) y * F y * G y +
      V y i * coordPartial i F y * G y + V y i * F y * coordPartial i G y) = 0 := by
    have hVi : Differentiable ℝ (fun z ↦ V z i) := fun z ↦ differentiableAt_pi.mp (hV z) i
    have hcp : coordPartial i (fun z ↦ V z i * F z * G z) = fun y ↦
        coordPartial i (fun z ↦ V z i) y * F y * G y +
          V y i * coordPartial i F y * G y + V y i * F y * coordPartial i G y := funext fun y ↦ by
      have hVF : DifferentiableAt ℝ (fun z ↦ V z i * F z) y := (hVi y).mul (hF y)
      rw [coordPartial_mul i hVF (hG y), coordPartial_mul i (hVi y) (hF y)]
      ring
    rw [← hcp]
    exact integral_coordPartial_eq_zero i
      (fun y ↦ ((hVi.mul hF).mul hG).comp (differentiable_update_coord y i))
      (hVFG i) (hcp ▸ ((hdVFG i).add (hVdFG i)).add (hVFdG i))
  have hsum_zero : ∑ i : ι, ((∫ y, coordPartial i (fun z ↦ V z i) y * F y * G y) +
      (∫ y, V y i * coordPartial i F y * G y) + (∫ y, V y i * F y * coordPartial i G y)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h12 : Integrable (fun y ↦ coordPartial i (fun z ↦ V z i) y * F y * G y +
        V y i * coordPartial i F y * G y) volume := (hdVFG i).add (hVdFG i)
    rw [← integral_add (hdVFG i) (hVdFG i), ← integral_add h12 (hVFdG i)]
    exact hzero i
  have h1 : ∑ i : ι, ∫ y, coordPartial i (fun z ↦ V z i) y * F y * G y = 0 := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hdVFG i]
    have heq : (fun y ↦ ∑ i : ι, coordPartial i (fun z ↦ V z i) y * F y * G y) = fun _ ↦ 0 :=
      funext fun y ↦ by
        have hfact : ∑ i : ι, coordPartial i (fun z ↦ V z i) y * F y * G y =
            (∑ i : ι, coordPartial i (fun z ↦ V z i) y) * (F y * G y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfact, hdiv y, zero_mul]
    rw [heq, integral_zero]
  have h2 : ∑ i : ι, ∫ y, V y i * coordPartial i F y * G y = ∫ y, vecFieldAct V F y * G y := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hVdFG i]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [vecFieldAct_eq_sum_coordPartial (hF y), Finset.sum_mul]
  have h3 : ∑ i : ι, ∫ y, V y i * F y * coordPartial i G y = ∫ y, F y * vecFieldAct V G y := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hVFdG i]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [vecFieldAct_eq_sum_coordPartial (hG y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3, zero_add] at hsum_zero
  linarith

end LebesgueIntegrationByParts

/-! ### Section 2: Formal Fokker–Planck Adjoint, Continuity, Decay, and Duality -/

section FormalAdjointAndDuality

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Formal `L²(volume)` adjoint `L_s^*` of `BoundaryLangevinDiffusion.generatorAt s`. -/
noncomputable def BoundaryLangevinDiffusion.adjointAt (B : BoundaryLangevinDiffusion ι κ)
    (s : ℝ) (ρ : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  B.scale * (-vecFieldAct (B.driftAt s) ρ y +
    (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y +
    (B.γTilde / 2) *
      (((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) y +
          coordPartial B.iMinus (fun z ↦ z B.iMinus * ρ z) y) +
        ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) y +
          coordPartial B.iPlus (fun z ↦ z B.iPlus * ρ z) y)))

/-- Pointwise evaluation of `BoundaryLangevinDiffusion.adjointAt`. -/
@[simp, grind =] lemma BoundaryLangevinDiffusion.adjointAt_apply
    (B : BoundaryLangevinDiffusion ι κ) (s : ℝ) (ρ : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    B.adjointAt s ρ y = B.scale * (-vecFieldAct (B.driftAt s) ρ y +
      (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y +
      (B.γTilde / 2) *
        (((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) y +
            coordPartial B.iMinus (fun z ↦ z B.iMinus * ρ z) y) +
          ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) y +
            coordPartial B.iPlus (fun z ↦ z B.iPlus * ρ z) y))) := rfl

/-- Function-level definitional equation for `BoundaryLangevinDiffusion.adjointAt`. -/
lemma BoundaryLangevinDiffusion.adjointAt_def (B : BoundaryLangevinDiffusion ι κ) (s : ℝ) :
    B.adjointAt s = fun ρ y ↦ B.scale * (-vecFieldAct (B.driftAt s) ρ y +
      (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y +
      (B.γTilde / 2) *
        (((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) y +
            coordPartial B.iMinus (fun z ↦ z B.iMinus * ρ z) y) +
          ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) y +
            coordPartial B.iPlus (fun z ↦ z B.iPlus * ρ z) y))) := rfl

omit [Fintype κ] in
/-- Divergence-freeness of the time-dependent drift `B.driftAt s`. -/
lemma BoundaryLangevinDiffusion.sum_coordPartial_driftAt_eq_zero
    (B : BoundaryLangevinDiffusion ι κ) (s : ℝ) (y : ι → ℝ) :
    ∑ i : ι, coordPartial i (fun z ↦ B.driftAt s z i) y = 0 := by
  have hterm (i : ι) : coordPartial i (fun z ↦ B.driftAt s z i) y =
      coordPartial i (fun z ↦ B.A₀ z i) y := by
    have hfun : (fun z ↦ B.driftAt s z i) =
        fun z ↦ B.A₀ z i + B.τExt s * (Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i) :=
      funext fun z ↦ by
        rw [BoundaryLangevinDiffusion.driftAt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdA : DifferentiableAt ℝ (fun z ↦ B.A₀ z i) y :=
      differentiableAt_pi.mp ((B.contDiff_A₀.differentiable (by simp)) y) i
    rw [hfun, coordPartial_apply, coordPartial_apply,
      (hdA.add_const _).lineDeriv_eq_fderiv, hdA.lineDeriv_eq_fderiv, fderiv_add_const]
  simp_rw [hterm]
  exact B.sum_coordPartial_A₀_eq_zero y

omit [Fintype κ] in
/-- Polynomial growth of coordinate `i` of `B.A₀`. -/
lemma BoundaryLangevinDiffusion.hasPolynomialGrowth_coord_A₀
    (B : BoundaryLangevinDiffusion ι κ) (i : ι) :
    HasPolynomialGrowth (fun y : ι → ℝ ↦ B.A₀ y i) :=
  HasPolynomialGrowth.of_le ((hasPolynomialGrowth_norm_iff B.A₀).mpr B.polyGrowth_A₀) fun y ↦
    norm_le_pi_norm (B.A₀ y) i

omit [Fintype κ] in
/-- Polynomial growth of coordinate `i` of `B.X k`. -/
lemma BoundaryLangevinDiffusion.hasPolynomialGrowth_coord_X
    (B : BoundaryLangevinDiffusion ι κ) (k : κ) (i : ι) :
    HasPolynomialGrowth (fun y : ι → ℝ ↦ B.X k y i) :=
  HasPolynomialGrowth.of_le ((hasPolynomialGrowth_norm_iff (B.X k)).mpr (B.polyGrowth_X k)) fun y ↦
    norm_le_pi_norm (B.X k y) i

omit [Fintype κ] in
/-- Polynomial growth of `coordPartial i (fun z ↦ B.X k z j)`. -/
lemma BoundaryLangevinDiffusion.hasPolynomialGrowth_coordPartial_X
    (B : BoundaryLangevinDiffusion ι κ) (k : κ) (i j : ι) :
    HasPolynomialGrowth (fun y : ι → ℝ ↦ coordPartial i (fun z ↦ B.X k z j) y) := by
  refine HasPolynomialGrowth.of_le
    ((hasPolynomialGrowth_norm_iff (fderiv ℝ (B.X k))).mpr (B.polyGrowth_fderiv_X k)) fun y ↦ ?_
  have hd : DifferentiableAt ℝ (B.X k) y := ((B.contDiff_X k).differentiable (by simp)) y
  have hcp : coordPartial i (fun z ↦ B.X k z j) y =
      (fderiv ℝ (B.X k) y (Pi.single i (1 : ℝ))) j := by
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt.comp y hd.hasFDerivAt
    rw [coordPartial_apply]
    change lineDeriv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) ∘ B.X k) y
      (Pi.single i 1) = _
    rw [hproj.differentiableAt.lineDeriv_eq_fderiv, hproj.fderiv]; rfl
  rw [hcp]
  have h1 : |(fderiv ℝ (B.X k) y (Pi.single i (1 : ℝ))) j| ≤
      ‖fderiv ℝ (B.X k) y (Pi.single i (1 : ℝ))‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (fderiv ℝ (B.X k) y (Pi.single i (1 : ℝ))) j
  have h2 : ‖fderiv ℝ (B.X k) y (Pi.single i (1 : ℝ))‖ ≤
      ‖fderiv ℝ (B.X k) y‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro m; by_cases hm : m = i <;> simp [hm]
  nlinarith [norm_nonneg (fderiv ℝ (B.X k) y)]

/-- Joint continuity of `(s, y) ↦ B.adjointAt s (B.evolvedRho f₀ s) y` on `(0, ∞) × (ι → ℝ)`. -/
theorem BoundaryLangevinDiffusion.continuousOn_adjointAt_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀) :
    ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  let U : Set (ℝ × (ι → ℝ)) := Set.Ioi 0 ×ˢ Set.univ
  have hrho : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦ B.evolvedRho f₀ q.1 q.2) U :=
    B.continuousOn_evolvedRho hA₀ hX hf₀
  have hcp1 (i : ι) : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ coordPartial i (B.evolvedRho f₀ q.1) q.2) U :=
    B.continuousOn_coordPartial_evolvedRho hA₀ hX hf₀ i
  have hcp2 (i j : ι) : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ coordPartial j (coordPartial i (B.evolvedRho f₀ q.1)) q.2) U :=
    B.continuousOn_coordPartial_coordPartial_evolvedRho hA₀ hX hf₀ i j
  have hdrift : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ vecFieldAct (B.driftAt q.1) (B.evolvedRho f₀ q.1) q.2) U := by
    have hsum : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦
        ∑ i : ι, B.driftAt q.1 q.2 i * coordPartial i (B.evolvedRho f₀ q.1) q.2) U := by
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.mul ?_ (hcp1 i)
      have hcA : Continuous (fun q : ℝ × (ι → ℝ) ↦ B.A₀ q.2 i) :=
        (continuous_apply i).comp (B.contDiff_A₀.continuous.comp continuous_snd)
      have hcτ : Continuous (fun q : ℝ × (ι → ℝ) ↦
          B.τExt q.1 * (Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i)) :=
        (B.contDiff_τExt.continuous.comp continuous_fst).mul continuous_const
      refine (hcA.add hcτ).continuousOn.congr fun q _ ↦ ?_
      rw [BoundaryLangevinDiffusion.driftAt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    refine hsum.congr fun q hq ↦ ?_
    exact vecFieldAct_eq_sum_coordPartial
      (((B.contDiff_evolvedRho hA₀ hX hf₀ hq.1.le).differentiable (by simp)) q.2)
  have hbulk (k : κ) : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦
        vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ q.1)) q.2) U := by
    have hsum : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦
        ∑ i : ι, B.X k q.2 i * ∑ j : ι,
          (coordPartial i (fun z ↦ B.X k z j) q.2 * coordPartial j (B.evolvedRho f₀ q.1) q.2 +
            B.X k q.2 j * coordPartial i (coordPartial j (B.evolvedRho f₀ q.1)) q.2)) U := by
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hcXi : Continuous (fun q : ℝ × (ι → ℝ) ↦ B.X k q.2 i) :=
        (continuous_apply i).comp ((B.contDiff_X k).continuous.comp continuous_snd)
      refine hcXi.continuousOn.mul (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
      have hcdX : Continuous (fun q : ℝ × (ι → ℝ) ↦ coordPartial i (fun z ↦ B.X k z j) q.2) := by
        have hXj : ContDiff ℝ ∞ (fun z ↦ B.X k z j) :=
          (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).comp (B.contDiff_X k)
        exact (contDiff_coordPartial i hXj).continuous.comp continuous_snd
      have hcXj : Continuous (fun q : ℝ × (ι → ℝ) ↦ B.X k q.2 j) :=
        (continuous_apply j).comp ((B.contDiff_X k).continuous.comp continuous_snd)
      exact (hcdX.continuousOn.mul (hcp1 j)).add (hcXj.continuousOn.mul (hcp2 j i))
    refine hsum.congr fun q hq ↦ ?_
    exact vecFieldAct_vecFieldAct_eq_sum_coordPartial
      ((B.contDiff_X k).of_le (by simp))
      ((B.contDiff_evolvedRho hA₀ hX hf₀ hq.1.le).of_le (by simp)) q.2
  have hbath (i : ι) : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ coordPartial i (fun z ↦ z i * B.evolvedRho f₀ q.1 z) q.2) U := by
    have hexp : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦
        B.evolvedRho f₀ q.1 q.2 + q.2 i * coordPartial i (B.evolvedRho f₀ q.1) q.2) U :=
      hrho.add (((continuous_apply i).comp continuous_snd).continuousOn.mul (hcp1 i))
    refine hexp.congr fun q hq ↦ ?_
    exact coordPartial_eval_mul i
      (((B.contDiff_evolvedRho hA₀ hX hf₀ hq.1.le).differentiable (by simp)) q.2)
  refine continuousOn_const.mul ((hdrift.neg.add
    (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦ hbulk k))).add
    (continuousOn_const.mul
      (((continuousOn_const.mul (hcp2 B.iMinus B.iMinus)).add (hbath B.iMinus)).add
        ((continuousOn_const.mul (hcp2 B.iPlus B.iPlus)).add (hbath B.iPlus)))))

/-- Uniform-in-time (`s ∈ [ε, T]`) polynomial-weighted bound on
`|B.adjointAt s (B.evolvedRho f₀ s) y|`. -/
theorem BoundaryLangevinDiffusion.exists_uniform_weighted_abs_adjointAt_evolvedRho_le
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
      (1 + dotProduct y y) ^ p * |B.adjointAt s (B.evolvedRho f₀ s) y| ≤ M := by
  have hbase_le (n q : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
      (1 + dotProduct y y) ^ q * ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖ ≤ M :=
    B.exists_uniform_weighted_norm_iteratedFDeriv_evolvedRho_le hA₀ hX hf₀ hε hεT n q
  obtain ⟨Kτ, hKτ⟩ : ∃ Kτ : ℝ, ∀ s ∈ Set.Icc ε T, |B.τExt s| ≤ Kτ := by
    obtain ⟨Kτ, hKτ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (B.contDiff_τExt.continuous.continuousOn (s := Set.Icc ε T))
    exact ⟨max Kτ 0, fun s hs ↦ (hKτ s hs).trans (le_max_left _ _)⟩
  have hKτ_nn : 0 ≤ Kτ := (abs_nonneg _).trans (hKτ ε ⟨le_rfl, hεT⟩)
  have hpoly_term (G : (ι → ℝ) → ℝ) (hG : HasPolynomialGrowth G) (n : ℕ) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
        (1 + dotProduct y y) ^ p * (|G y| * ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖) ≤ M := by
    obtain ⟨C, hC_nn, m, hC⟩ := hG.exists_le_mul_one_add_dotProduct_pow
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := hbase_le n (p + m)
    refine ⟨C * M₀, mul_nonneg hC_nn hM₀_nn, fun s hs y ↦ ?_⟩
    have hG_le : |G y| ≤ C * (1 + dotProduct y y) ^ m := by
      simpa only [Real.norm_eq_abs] using hC y
    have hy_nn : 0 ≤ (1 + dotProduct y y) ^ p := by
      have := dotProduct_self_nonneg y; positivity
    have h1 : (1 + dotProduct y y) ^ p * (|G y| * ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖) ≤
        C * ((1 + dotProduct y y) ^ (p + m) * ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖) := by
      rw [pow_add]
      calc (1 + dotProduct y y) ^ p * (|G y| * ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖)
          ≤ (1 + dotProduct y y) ^ p *
              (C * (1 + dotProduct y y) ^ m * ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hG_le (norm_nonneg _)) hy_nn
        _ = C * ((1 + dotProduct y y) ^ p * (1 + dotProduct y y) ^ m *
              ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left (hM₀ s hs y) hC_nn)
  have hdrift_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
      (1 + dotProduct y y) ^ p * |vecFieldAct (B.driftAt s) (B.evolvedRho f₀ s) y| ≤ M := by
    have hterm (i : ι) : ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
        (1 + dotProduct y y) ^ p *
          |B.driftAt s y i * coordPartial i (B.evolvedRho f₀ s) y| ≤ Mi := by
      obtain ⟨M₁, hM₁_nn, hM₁⟩ := hpoly_term (fun y ↦ B.A₀ y i) (B.hasPolynomialGrowth_coord_A₀ i) 1
      obtain ⟨M₂, hM₂_nn, hM₂⟩ := hbase_le 1 p
      refine ⟨M₁ + Kτ * M₂, by positivity, fun s hs y ↦ ?_⟩
      have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
      have hd := ((B.contDiff_evolvedRho hA₀ hX hf₀ hs_pos.le).differentiable (by simp)) y
      have hcp : |coordPartial i (B.evolvedRho f₀ s) y| ≤
          ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖ := by
        simpa only [Real.norm_eq_abs] using norm_coordPartial_le_iteratedFDeriv_one hd i
      have hdi : |B.driftAt s y i| ≤ |B.A₀ y i| + Kτ := by
        rw [BoundaryLangevinDiffusion.driftAt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hps : |Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i| ≤ 1 := by
          by_cases hi : i = B.iPlus <;> simp [hi]
        have h1 : |B.A₀ y i + B.τExt s * Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i| ≤
            |B.A₀ y i| + |B.τExt s| * |Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i| := by
          rw [← abs_mul]; exact abs_add_le _ _
        have h2 : |B.τExt s| * |Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i| ≤ Kτ :=
          (mul_le_mul (hKτ s hs) hps (abs_nonneg _) hKτ_nn).trans (by rw [mul_one])
        linarith
      have hy_nn : 0 ≤ (1 + dotProduct y y) ^ p := by
        have := dotProduct_self_nonneg y; positivity
      rw [abs_mul]
      calc (1 + dotProduct y y) ^ p * (|B.driftAt s y i| * |coordPartial i (B.evolvedRho f₀ s) y|)
          ≤ (1 + dotProduct y y) ^ p *
              ((|B.A₀ y i| + Kτ) * ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hdi hcp (abs_nonneg _) (by positivity)) hy_nn
        _ = (1 + dotProduct y y) ^ p * (|B.A₀ y i| * ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖) +
              Kτ * ((1 + dotProduct y y) ^ p * ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖) := by
            ring
        _ ≤ M₁ + Kτ * M₂ := add_le_add (hM₁ s hs y) (mul_le_mul_of_nonneg_left (hM₂ s hs y) hKτ_nn)
    choose Mi hMi_nn hMi using hterm
    refine ⟨∑ i : ι, Mi i, Finset.sum_nonneg fun i _ ↦ hMi_nn i, fun s hs y ↦ ?_⟩
    have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
    have hd := ((B.contDiff_evolvedRho hA₀ hX hf₀ hs_pos.le).differentiable (by simp)) y
    have hy_nn : 0 ≤ (1 + dotProduct y y) ^ p := by
      have := dotProduct_self_nonneg y; positivity
    rw [vecFieldAct_eq_sum_coordPartial hd]
    calc (1 + dotProduct y y) ^ p *
          |∑ i : ι, B.driftAt s y i * coordPartial i (B.evolvedRho f₀ s) y|
        ≤ (1 + dotProduct y y) ^ p *
            ∑ i : ι, |B.driftAt s y i * coordPartial i (B.evolvedRho f₀ s) y| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hy_nn
      _ = ∑ i : ι, (1 + dotProduct y y) ^ p *
            |B.driftAt s y i * coordPartial i (B.evolvedRho f₀ s) y| := Finset.mul_sum _ _ _
      _ ≤ ∑ i : ι, Mi i := Finset.sum_le_sum fun i _ ↦ hMi i s hs y
  have hbulk_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
      (1 + dotProduct y y) ^ p *
        |∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y| ≤ M := by
    have hk_bd (k : κ) : ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
        (1 + dotProduct y y) ^ p *
          |vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y| ≤ Mk := by
      have hij (i j : ι) : ∃ Mij : ℝ, 0 ≤ Mij ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
          (1 + dotProduct y y) ^ p *
            |B.X k y i * (coordPartial i (fun z ↦ B.X k z j) y *
              coordPartial j (B.evolvedRho f₀ s) y +
              B.X k y j * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y)| ≤ Mij := by
        obtain ⟨M₁, hM₁_nn, hM₁⟩ := hpoly_term
          (fun y ↦ B.X k y i * coordPartial i (fun z ↦ B.X k z j) y)
          ((B.hasPolynomialGrowth_coord_X k i).mul (B.hasPolynomialGrowth_coordPartial_X k i j)) 1
        obtain ⟨M₂, hM₂_nn, hM₂⟩ := hpoly_term
          (fun y ↦ B.X k y i * B.X k y j)
          ((B.hasPolynomialGrowth_coord_X k i).mul (B.hasPolynomialGrowth_coord_X k j)) 2
        refine ⟨M₁ + M₂, add_nonneg hM₁_nn hM₂_nn, fun s hs y ↦ ?_⟩
        have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
        have hc2 : ContDiff ℝ 2 (B.evolvedRho f₀ s) :=
          (B.contDiff_evolvedRho hA₀ hX hf₀ hs_pos.le).of_le (by simp)
        have hcp1 : |coordPartial j (B.evolvedRho f₀ s) y| ≤
            ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_coordPartial_le_iteratedFDeriv_one (hc2.differentiable (by simp) y) j
        have hcp2 : |coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y| ≤
            ‖iteratedFDeriv ℝ 2 (B.evolvedRho f₀ s) y‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_coordPartial_coordPartial_le_iteratedFDeriv_two hc2 j i y
        have hy_nn : 0 ≤ (1 + dotProduct y y) ^ p := by
          have := dotProduct_self_nonneg y; positivity
        have htri : |B.X k y i * (coordPartial i (fun z ↦ B.X k z j) y *
              coordPartial j (B.evolvedRho f₀ s) y +
              B.X k y j * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y)| ≤
            |B.X k y i * coordPartial i (fun z ↦ B.X k z j) y| *
              ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖ +
            |B.X k y i * B.X k y j| * ‖iteratedFDeriv ℝ 2 (B.evolvedRho f₀ s) y‖ := by
          have hrew : B.X k y i * (coordPartial i (fun z ↦ B.X k z j) y *
              coordPartial j (B.evolvedRho f₀ s) y +
              B.X k y j * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y) =
            (B.X k y i * coordPartial i (fun z ↦ B.X k z j) y) *
              coordPartial j (B.evolvedRho f₀ s) y +
            (B.X k y i * B.X k y j) * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y := by
            ring
          rw [hrew]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcp1 (abs_nonneg _)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcp2 (abs_nonneg _)
        calc (1 + dotProduct y y) ^ p *
              |B.X k y i * (coordPartial i (fun z ↦ B.X k z j) y *
                coordPartial j (B.evolvedRho f₀ s) y +
                B.X k y j * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y)|
            ≤ (1 + dotProduct y y) ^ p *
                (|B.X k y i * coordPartial i (fun z ↦ B.X k z j) y| *
                  ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖ +
                |B.X k y i * B.X k y j| * ‖iteratedFDeriv ℝ 2 (B.evolvedRho f₀ s) y‖) :=
              mul_le_mul_of_nonneg_left htri hy_nn
          _ = (1 + dotProduct y y) ^ p *
                (|B.X k y i * coordPartial i (fun z ↦ B.X k z j) y| *
                  ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖) +
              (1 + dotProduct y y) ^ p *
                (|B.X k y i * B.X k y j| * ‖iteratedFDeriv ℝ 2 (B.evolvedRho f₀ s) y‖) := by ring
          _ ≤ M₁ + M₂ := add_le_add (hM₁ s hs y) (hM₂ s hs y)
      choose Mij hMij_nn hMij using hij
      refine ⟨∑ i : ι, ∑ j : ι, Mij i j,
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMij_nn i j, fun s hs y ↦ ?_⟩
      have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
      have hc2 : ContDiff ℝ 2 (B.evolvedRho f₀ s) :=
        (B.contDiff_evolvedRho hA₀ hX hf₀ hs_pos.le).of_le (by simp)
      have hy_nn : 0 ≤ (1 + dotProduct y y) ^ p := by
        have := dotProduct_self_nonneg y; positivity
      rw [vecFieldAct_vecFieldAct_eq_sum_coordPartial ((B.contDiff_X k).of_le (by simp)) hc2 y]
      have hdist : ∑ i : ι, B.X k y i * ∑ j : ι,
            (coordPartial i (fun z ↦ B.X k z j) y * coordPartial j (B.evolvedRho f₀ s) y +
              B.X k y j * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y) =
          ∑ i : ι, ∑ j : ι, B.X k y i *
            (coordPartial i (fun z ↦ B.X k z j) y * coordPartial j (B.evolvedRho f₀ s) y +
              B.X k y j * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [hdist]
      calc (1 + dotProduct y y) ^ p * |∑ i : ι, ∑ j : ι, B.X k y i *
              (coordPartial i (fun z ↦ B.X k z j) y * coordPartial j (B.evolvedRho f₀ s) y +
                B.X k y j * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y)|
          ≤ (1 + dotProduct y y) ^ p * ∑ i : ι, ∑ j : ι, |B.X k y i *
              (coordPartial i (fun z ↦ B.X k z j) y * coordPartial j (B.evolvedRho f₀ s) y +
                B.X k y j * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y)| := by
            refine mul_le_mul_of_nonneg_left ?_ hy_nn
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ i : ι, ∑ j : ι, (1 + dotProduct y y) ^ p * |B.X k y i *
              (coordPartial i (fun z ↦ B.X k z j) y * coordPartial j (B.evolvedRho f₀ s) y +
                B.X k y j * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y)| := by
            simp_rw [Finset.mul_sum]
        _ ≤ ∑ i : ι, ∑ j : ι, Mij i j :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hMij i j s hs y
    choose Mk hMk_nn hMk using hk_bd
    refine ⟨∑ k : κ, Mk k, Finset.sum_nonneg fun k _ ↦ hMk_nn k, fun s hs y ↦ ?_⟩
    have hy_nn : 0 ≤ (1 + dotProduct y y) ^ p := by
      have := dotProduct_self_nonneg y; positivity
    calc (1 + dotProduct y y) ^ p *
          |∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y|
        ≤ (1 + dotProduct y y) ^ p *
            ∑ k : κ, |vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hy_nn
      _ = ∑ k : κ, (1 + dotProduct y y) ^ p *
            |vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y| :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k : κ, Mk k := Finset.sum_le_sum fun k _ ↦ hMk k s hs y
  have hbath_bd (i : ι) (Temp : ℝ≥0) : ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
      (1 + dotProduct y y) ^ p *
        |(Temp : ℝ) * coordPartial i (coordPartial i (B.evolvedRho f₀ s)) y +
          coordPartial i (fun z ↦ z i * B.evolvedRho f₀ s z) y| ≤ Mb := by
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := hbase_le 2 p
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := hbase_le 0 p
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := hpoly_term (fun y : ι → ℝ ↦ y i)
      (isAdmissibleObservable_eval i).hasPolynomialGrowth 1
    refine ⟨(Temp : ℝ) * M₂ + M₀ + M₁, by positivity, fun s hs y ↦ ?_⟩
    have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
    have hc2 : ContDiff ℝ 2 (B.evolvedRho f₀ s) :=
      (B.contDiff_evolvedRho hA₀ hX hf₀ hs_pos.le).of_le (by simp)
    have hd := hc2.differentiable (by simp) y
    have h0 : |B.evolvedRho f₀ s y| ≤ ‖iteratedFDeriv ℝ 0 (B.evolvedRho f₀ s) y‖ := by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h1 : |coordPartial i (B.evolvedRho f₀ s) y| ≤
        ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖ := by
      simpa only [Real.norm_eq_abs] using norm_coordPartial_le_iteratedFDeriv_one hd i
    have h2 : |coordPartial i (coordPartial i (B.evolvedRho f₀ s)) y| ≤
        ‖iteratedFDeriv ℝ 2 (B.evolvedRho f₀ s) y‖ := by
      simpa only [Real.norm_eq_abs] using
        norm_coordPartial_coordPartial_le_iteratedFDeriv_two hc2 i i y
    have hy_nn : 0 ≤ (1 + dotProduct y y) ^ p := by
      have := dotProduct_self_nonneg y; positivity
    rw [coordPartial_eval_mul i hd]
    have htri : |(Temp : ℝ) * coordPartial i (coordPartial i (B.evolvedRho f₀ s)) y +
          (B.evolvedRho f₀ s y + y i * coordPartial i (B.evolvedRho f₀ s) y)| ≤
        (Temp : ℝ) * ‖iteratedFDeriv ℝ 2 (B.evolvedRho f₀ s) y‖ +
          ‖iteratedFDeriv ℝ 0 (B.evolvedRho f₀ s) y‖ +
          |y i| * ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖ := by
      have hT_nn : (0 : ℝ) ≤ Temp := Temp.coe_nonneg
      calc |(Temp : ℝ) * coordPartial i (coordPartial i (B.evolvedRho f₀ s)) y +
              (B.evolvedRho f₀ s y + y i * coordPartial i (B.evolvedRho f₀ s) y)|
          ≤ |(Temp : ℝ) * coordPartial i (coordPartial i (B.evolvedRho f₀ s)) y| +
              |B.evolvedRho f₀ s y + y i * coordPartial i (B.evolvedRho f₀ s) y| := abs_add_le _ _
        _ ≤ (Temp : ℝ) * |coordPartial i (coordPartial i (B.evolvedRho f₀ s)) y| +
              (|B.evolvedRho f₀ s y| + |y i| * |coordPartial i (B.evolvedRho f₀ s) y|) := by
            rw [abs_mul, abs_of_nonneg hT_nn]
            gcongr; rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ (Temp : ℝ) * ‖iteratedFDeriv ℝ 2 (B.evolvedRho f₀ s) y‖ +
              ‖iteratedFDeriv ℝ 0 (B.evolvedRho f₀ s) y‖ +
              |y i| * ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖ := by
            have := mul_le_mul_of_nonneg_left h2 hT_nn
            have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (y i))
            linarith
    calc (1 + dotProduct y y) ^ p *
          |(Temp : ℝ) * coordPartial i (coordPartial i (B.evolvedRho f₀ s)) y +
            (B.evolvedRho f₀ s y + y i * coordPartial i (B.evolvedRho f₀ s) y)|
        ≤ (1 + dotProduct y y) ^ p *
            ((Temp : ℝ) * ‖iteratedFDeriv ℝ 2 (B.evolvedRho f₀ s) y‖ +
              ‖iteratedFDeriv ℝ 0 (B.evolvedRho f₀ s) y‖ +
              |y i| * ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖) :=
          mul_le_mul_of_nonneg_left htri hy_nn
      _ = (Temp : ℝ) * ((1 + dotProduct y y) ^ p * ‖iteratedFDeriv ℝ 2 (B.evolvedRho f₀ s) y‖) +
            (1 + dotProduct y y) ^ p * ‖iteratedFDeriv ℝ 0 (B.evolvedRho f₀ s) y‖ +
            (1 + dotProduct y y) ^ p * (|y i| * ‖iteratedFDeriv ℝ 1 (B.evolvedRho f₀ s) y‖) := by
          ring
      _ ≤ (Temp : ℝ) * M₂ + M₀ + M₁ := by
          have := mul_le_mul_of_nonneg_left (hM₂ s hs y) Temp.coe_nonneg
          linarith [hM₀ s hs y, hM₁ s hs y]
  obtain ⟨Md, hMd_nn, hMd⟩ := hdrift_bd
  obtain ⟨Mb, hMb_nn, hMb⟩ := hbulk_bd
  obtain ⟨Mm, hMm_nn, hMm⟩ := hbath_bd B.iMinus B.TMinus
  obtain ⟨Mp, hMp_nn, hMp⟩ := hbath_bd B.iPlus B.TPlus
  refine ⟨B.scale * (Md + (B.γ / 2) * Mb + (B.γTilde / 2) * (Mm + Mp)),
    by have := B.scale_pos; have := B.γ_nonneg; have := B.γTilde_pos; positivity,
    fun s hs y ↦ ?_⟩
  have hsc : 0 < B.scale := B.scale_pos
  have hγ : 0 ≤ B.γ / 2 := by linarith [B.γ_nonneg]
  have hγt : 0 ≤ B.γTilde / 2 := by linarith [B.γTilde_pos]
  have hy_nn : 0 ≤ (1 + dotProduct y y) ^ p := by
    have := dotProduct_self_nonneg y; positivity
  rw [BoundaryLangevinDiffusion.adjointAt_apply, abs_mul, abs_of_pos hsc]
  have htri : |-vecFieldAct (B.driftAt s) (B.evolvedRho f₀ s) y +
        (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y +
        (B.γTilde / 2) *
          (((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus (B.evolvedRho f₀ s)) y +
              coordPartial B.iMinus (fun z ↦ z B.iMinus * B.evolvedRho f₀ s z) y) +
            ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (B.evolvedRho f₀ s)) y +
              coordPartial B.iPlus (fun z ↦ z B.iPlus * B.evolvedRho f₀ s z) y))| ≤
      |vecFieldAct (B.driftAt s) (B.evolvedRho f₀ s) y| +
        (B.γ / 2) * |∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y| +
        (B.γTilde / 2) *
          (|(B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus (B.evolvedRho f₀ s)) y +
              coordPartial B.iMinus (fun z ↦ z B.iMinus * B.evolvedRho f₀ s z) y| +
            |(B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (B.evolvedRho f₀ s)) y +
              coordPartial B.iPlus (fun z ↦ z B.iPlus * B.evolvedRho f₀ s z) y|) := by
    calc _ ≤ |-vecFieldAct (B.driftAt s) (B.evolvedRho f₀ s) y +
              (B.γ / 2) * ∑ k : κ,
                vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y| +
            |(B.γTilde / 2) *
              (((B.TMinus : ℝ) * coordPartial B.iMinus
                  (coordPartial B.iMinus (B.evolvedRho f₀ s)) y +
                coordPartial B.iMinus (fun z ↦ z B.iMinus * B.evolvedRho f₀ s z) y) +
              ((B.TPlus : ℝ) * coordPartial B.iPlus
                  (coordPartial B.iPlus (B.evolvedRho f₀ s)) y +
                coordPartial B.iPlus (fun z ↦ z B.iPlus * B.evolvedRho f₀ s z) y))| :=
        abs_add_le _ _
      _ ≤ (|vecFieldAct (B.driftAt s) (B.evolvedRho f₀ s) y| +
            (B.γ / 2) * |∑ k : κ,
              vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y|) +
            (B.γTilde / 2) *
              (|(B.TMinus : ℝ) * coordPartial B.iMinus
                  (coordPartial B.iMinus (B.evolvedRho f₀ s)) y +
                coordPartial B.iMinus (fun z ↦ z B.iMinus * B.evolvedRho f₀ s z) y| +
              |(B.TPlus : ℝ) * coordPartial B.iPlus
                  (coordPartial B.iPlus (B.evolvedRho f₀ s)) y +
                coordPartial B.iPlus (fun z ↦ z B.iPlus * B.evolvedRho f₀ s z) y|) := by
          refine add_le_add ?_ ?_
          · calc _ ≤ |-vecFieldAct (B.driftAt s) (B.evolvedRho f₀ s) y| +
                  |(B.γ / 2) * ∑ k : κ,
                    vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y| :=
                  abs_add_le _ _
              _ = _ := by rw [abs_neg, abs_mul, abs_of_nonneg hγ]
          · rw [abs_mul, abs_of_nonneg hγt]
            exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hγt
  calc (1 + dotProduct y y) ^ p * (B.scale * |_|)
      ≤ (1 + dotProduct y y) ^ p * (B.scale *
          (|vecFieldAct (B.driftAt s) (B.evolvedRho f₀ s) y| +
            (B.γ / 2) * |∑ k : κ,
              vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y| +
            (B.γTilde / 2) *
              (|(B.TMinus : ℝ) * coordPartial B.iMinus
                  (coordPartial B.iMinus (B.evolvedRho f₀ s)) y +
                coordPartial B.iMinus (fun z ↦ z B.iMinus * B.evolvedRho f₀ s z) y| +
              |(B.TPlus : ℝ) * coordPartial B.iPlus
                  (coordPartial B.iPlus (B.evolvedRho f₀ s)) y +
                coordPartial B.iPlus (fun z ↦ z B.iPlus * B.evolvedRho f₀ s z) y|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hsc.le) hy_nn
    _ = B.scale * ((1 + dotProduct y y) ^ p * |vecFieldAct (B.driftAt s) (B.evolvedRho f₀ s) y| +
          (B.γ / 2) * ((1 + dotProduct y y) ^ p * |∑ k : κ,
            vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y|) +
          (B.γTilde / 2) * ((1 + dotProduct y y) ^ p *
            |(B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus (B.evolvedRho f₀ s)) y +
              coordPartial B.iMinus (fun z ↦ z B.iMinus * B.evolvedRho f₀ s z) y| +
            (1 + dotProduct y y) ^ p *
            |(B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (B.evolvedRho f₀ s)) y +
              coordPartial B.iPlus (fun z ↦ z B.iPlus * B.evolvedRho f₀ s z) y|)) := by ring
    _ ≤ B.scale * (Md + (B.γ / 2) * Mb + (B.γTilde / 2) * (Mm + Mp)) := by
        refine mul_le_mul_of_nonneg_left ?_ hsc.le
        have h1 := hMd s hs y
        have h2 := mul_le_mul_of_nonneg_left (hMb s hs y) hγ
        have h3 := mul_le_mul_of_nonneg_left (add_le_add (hMm s hs y) (hMp s hs y)) hγt
        linarith

/-- Rapid-decay `L¹(volume)` integrability of `G * H` when `G` has polynomial growth and
`|H y| ≤ ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖` (`s > 0`). -/
theorem BoundaryLangevinDiffusion.integrable_poly_mul_iteratedFDeriv_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) {G H : (ι → ℝ) → ℝ}
    (hG_poly : HasPolynomialGrowth G) (hH_cont : Continuous (fun y ↦ G y * H y))
    (n : ℕ) (hH_le : ∀ y : ι → ℝ, |H y| ≤ ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖) :
    Integrable (fun y ↦ G y * H y) volume := by
  obtain ⟨C, hC_nn, m, hC⟩ := hG_poly.exists_le_mul_one_add_dotProduct_pow
  obtain ⟨M, _, hM⟩ :=
    B.exists_uniform_weighted_norm_iteratedFDeriv_evolvedRho_le hA₀ hX hf₀ hs le_rfl n
      (Fintype.card ι + m)
  refine integrable_of_weighted_bound hH_cont.aestronglyMeasurable (M := C * M) fun y ↦ ?_
  have hy_nn : 0 ≤ (1 + dotProduct y y) ^ Fintype.card ι := by
    have := dotProduct_self_nonneg y; positivity
  rw [Real.norm_eq_abs, abs_mul]
  have hG_le : |G y| ≤ C * (1 + dotProduct y y) ^ m := by
    simpa only [Real.norm_eq_abs] using hC y
  have hCM_nn : 0 ≤ C * (1 + dotProduct y y) ^ m := by
    have := dotProduct_self_nonneg y; positivity
  calc (1 + dotProduct y y) ^ Fintype.card ι * (|G y| * |H y|)
      ≤ (1 + dotProduct y y) ^ Fintype.card ι *
          (C * (1 + dotProduct y y) ^ m * ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hG_le (hH_le y) (abs_nonneg _) hCM_nn) hy_nn
    _ = C * ((1 + dotProduct y y) ^ (Fintype.card ι + m) *
          ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖) := by rw [pow_add]; ring
    _ ≤ C * M := mul_le_mul_of_nonneg_left (hM s ⟨le_rfl, le_rfl⟩ y) hC_nn

/-- Generator-adjoint duality `∫ (L_s F) ρ_s = ∫ F (L_s^* ρ_s)` on `volume` for every admissible
observable `F` and `s > 0`. -/
theorem BoundaryLangevinDiffusion.integral_generatorAt_mul_evolvedRho_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) {s : ℝ} (hs : 0 < s) :
    ∫ y, B.generatorAt s F y * B.evolvedRho f₀ s y =
      ∫ y, F y * B.adjointAt s (B.evolvedRho f₀ s) y := by
  let ρ : (ι → ℝ) → ℝ := B.evolvedRho f₀ s
  have hρ_smooth : ContDiff ℝ ∞ ρ := B.contDiff_evolvedRho hA₀ hX hf₀ hs.le
  have hρ_c2 : ContDiff ℝ 2 ρ := hρ_smooth.of_le (by simp)
  have hρ_diff : Differentiable ℝ ρ := hρ_smooth.differentiable (by simp)
  have hF_diff : Differentiable ℝ F := hF.contDiff.differentiable (by simp)
  have hInt0 {G : (ι → ℝ) → ℝ} (hGc : Continuous G) (hGp : HasPolynomialGrowth G) :
      Integrable (fun y ↦ G y * ρ y) volume :=
    B.integrable_poly_mul_iteratedFDeriv_evolvedRho hA₀ hX hf₀ hs hGp
      (hGc.mul hρ_smooth.continuous) 0 fun y ↦ by
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  have hInt1 (i : ι) {G : (ι → ℝ) → ℝ} (hGc : Continuous G) (hGp : HasPolynomialGrowth G) :
      Integrable (fun y ↦ G y * coordPartial i ρ y) volume :=
    B.integrable_poly_mul_iteratedFDeriv_evolvedRho hA₀ hX hf₀ hs hGp
      (hGc.mul (contDiff_coordPartial i hρ_smooth).continuous) 1 fun y ↦ by
        simpa only [Real.norm_eq_abs] using norm_coordPartial_le_iteratedFDeriv_one (hρ_diff y) i
  have hInt2 (i j : ι) {G : (ι → ℝ) → ℝ} (hGc : Continuous G) (hGp : HasPolynomialGrowth G) :
      Integrable (fun y ↦ G y * coordPartial j (coordPartial i ρ) y) volume :=
    B.integrable_poly_mul_iteratedFDeriv_evolvedRho hA₀ hX hf₀ hs hGp
      (hGc.mul (contDiff_coordPartial j (contDiff_coordPartial i hρ_smooth)).continuous) 2
      fun y ↦ by
        simpa only [Real.norm_eq_abs] using
          norm_coordPartial_coordPartial_le_iteratedFDeriv_two hρ_c2 i j y
  have hdrift_poly (i : ι) : HasPolynomialGrowth (fun y ↦ B.driftAt s y i) := by
    have hrew : (fun y ↦ B.driftAt s y i) =
        fun y ↦ B.A₀ y i + B.τExt s * (Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i) :=
      funext fun y ↦ by
        rw [BoundaryLangevinDiffusion.driftAt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew]
    exact (B.hasPolynomialGrowth_coord_A₀ i).add (hasPolynomialGrowth_const _)
  have hdrift_dual : ∫ y, vecFieldAct (B.driftAt s) F y * ρ y =
      -∫ y, F y * vecFieldAct (B.driftAt s) ρ y := by
    have hV_diff : Differentiable ℝ (B.driftAt s) := (B.contDiff_driftAt s).differentiable (by simp)
    have hVi_cont (i : ι) : Continuous (fun y ↦ B.driftAt s y i) :=
      (continuous_apply i).comp (B.contDiff_driftAt s).continuous
    have hdVi_cont (i : ι) : Continuous (fun y ↦ coordPartial i (fun z ↦ B.driftAt s z i) y) := by
      have hci : ContDiff ℝ ∞ (fun z ↦ B.driftAt s z i) :=
        (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp (B.contDiff_driftAt s)
      exact (contDiff_coordPartial i hci).continuous
    have hdVi_poly (i : ι) :
        HasPolynomialGrowth (fun y ↦ coordPartial i (fun z ↦ B.driftAt s z i) y) := by
      let L := hA₀.mk' B.A₀
      have hconst : (fun y ↦ coordPartial i (fun z ↦ B.driftAt s z i) y) =
          fun _ ↦ L (Pi.single i (1 : ℝ)) i := funext fun y ↦ by
        have hfun : (fun z ↦ B.driftAt s z i) =
            fun z ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
              L.toContinuousLinearMap) z +
              B.τExt s * (Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i) :=
          funext fun z ↦ by
            rw [BoundaryLangevinDiffusion.driftAt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rfl
        let M_clm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
          L.toContinuousLinearMap
        rw [hfun, coordPartial_apply,
          (M_clm.differentiableAt.add_const _).lineDeriv_eq_fderiv, fderiv_add_const,
          ContinuousLinearMap.fderiv]
        rfl
      rw [hconst]; exact hasPolynomialGrowth_const _
    refine integral_vecFieldAct_mul_eq_neg hV_diff (B.sum_coordPartial_driftAt_eq_zero s)
      hF_diff hρ_diff (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    · exact hInt0 ((hVi_cont i).mul hF.contDiff.continuous)
        ((hdrift_poly i).mul hF.hasPolynomialGrowth)
    · exact hInt0 ((hdVi_cont i).mul hF.contDiff.continuous)
        ((hdVi_poly i).mul hF.hasPolynomialGrowth)
    · obtain ⟨hc1, hp1, _, _⟩ := hF.coordPartial_contDiff_and_poly i
      exact hInt0 ((hVi_cont i).mul hc1.continuous) ((hdrift_poly i).mul hp1)
    · exact hInt1 i ((hVi_cont i).mul hF.contDiff.continuous)
        ((hdrift_poly i).mul hF.hasPolynomialGrowth)
  have hXF_poly_all (k : κ) : HasPolynomialGrowth (vecFieldAct (B.X k) F) ∧
      ∀ i : ι, HasPolynomialGrowth (coordPartial i (vecFieldAct (B.X k) F)) := by
    have hXF_poly : HasPolynomialGrowth (vecFieldAct (B.X k) F) := by
      have hrew : vecFieldAct (B.X k) F = fun y ↦ ∑ i : ι, B.X k y i * coordPartial i F y :=
        funext fun y ↦ vecFieldAct_eq_sum_coordPartial (hF_diff y)
      rw [hrew]
      exact HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦
        (B.hasPolynomialGrowth_coord_X k i).mul (hF.coordPartial_contDiff_and_poly i).2.1
    refine ⟨hXF_poly, fun i ↦ ?_⟩
    have hrew : coordPartial i (vecFieldAct (B.X k) F) = fun y ↦
        ∑ j : ι, (coordPartial i (fun z ↦ B.X k z j) y * coordPartial j F y +
          B.X k y j * coordPartial i (coordPartial j F) y) := funext fun y ↦ by
      have h1 : vecFieldAct (B.X k) F = fun z ↦ ∑ j : ι, B.X k z j * coordPartial j F z :=
        funext fun z ↦ vecFieldAct_eq_sum_coordPartial (hF_diff z)
      have hXj (j : ι) : ContDiff ℝ ∞ (fun z ↦ B.X k z j) :=
        (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).comp (B.contDiff_X k)
      have hdiff_j (j : ι) : DifferentiableAt ℝ (fun z ↦ B.X k z j * coordPartial j F z) y :=
        ((hXj j).differentiable (by simp) y).mul
          ((contDiff_coordPartial j hF.contDiff).differentiable (by simp) y)
      have hdiff_s : DifferentiableAt ℝ (fun z ↦ ∑ j : ι, B.X k z j * coordPartial j F z) y :=
        DifferentiableAt.fun_sum fun j _ ↦ hdiff_j j
      rw [h1, coordPartial_apply, hdiff_s.lineDeriv_eq_fderiv,
        fderiv_fun_sum fun j _ ↦ hdiff_j j]
      simp only [sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← (hdiff_j j).lineDeriv_eq_fderiv, ← coordPartial_apply]
      exact coordPartial_mul i ((hXj j).differentiable (by simp) y)
        ((contDiff_coordPartial j hF.contDiff).differentiable (by simp) y)
    rw [hrew]
    refine HasPolynomialGrowth.finsetSum Finset.univ fun j _ ↦ ?_
    have hcp_j := hF.coordPartial_contDiff_and_poly j
    have hcp2 : HasPolynomialGrowth (coordPartial i (coordPartial j F)) := by
      have hF2 := (isAdmissibleObservable_iff F).mp hF |>.2.2.2
      refine HasPolynomialGrowth.of_le hF2 fun y ↦ ?_
      have h2 : coordPartial i (coordPartial j F) y =
          fderiv ℝ (fderiv ℝ F) y (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
        have hc : coordPartial j F = fun z ↦ fderiv ℝ F z (Pi.single j (1 : ℝ)) :=
          funext fun z ↦ (hF_diff z).lineDeriv_eq_fderiv
        rw [hc, coordPartial_apply]
        have hd2 : DifferentiableAt ℝ (fderiv ℝ F) y :=
          ((hF.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) y
        have hclm := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp y
          hd2.hasFDerivAt
        change lineDeriv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))) ∘ fderiv ℝ F) y
          (Pi.single i 1) = _
        rw [hclm.differentiableAt.lineDeriv_eq_fderiv, hclm.fderiv]; rfl
      rw [h2]
      have h1 : |fderiv ℝ (fderiv ℝ F) y (Pi.single i 1) (Pi.single j 1)| ≤
          ‖fderiv ℝ (fderiv ℝ F) y (Pi.single i 1)‖ * ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ := by
        simpa [Real.norm_eq_abs] using
          ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ F) y (Pi.single i 1))
            (Pi.single j (1 : ℝ))
      have h3 : ‖fderiv ℝ (fderiv ℝ F) y (Pi.single i 1)‖ ≤
          ‖fderiv ℝ (fderiv ℝ F) y‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hps (m : ι) : ‖(Pi.single m (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro a; by_cases ha : a = m <;> simp [ha]
      nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ F) y), hps i, hps j,
        norm_nonneg (fderiv ℝ (fderiv ℝ F) y (Pi.single i 1)),
        norm_nonneg (Pi.single j (1 : ℝ) : ι → ℝ)]
    exact ((B.hasPolynomialGrowth_coordPartial_X k i j).mul hcp_j.2.1).add
      ((B.hasPolynomialGrowth_coord_X k j).mul hcp2)
  have hbulk_dual (k : κ) : ∫ y, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) y * ρ y =
      ∫ y, F y * vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y := by
    have hXk_diff : Differentiable ℝ (B.X k) := (B.contDiff_X k).differentiable (by simp)
    have hXki_cont (i : ι) : Continuous (fun y ↦ B.X k y i) :=
      (continuous_apply i).comp (B.contDiff_X k).continuous
    have hdXki_cont (i : ι) : Continuous (fun y ↦ coordPartial i (fun z ↦ B.X k z i) y) := by
      have hXi : ContDiff ℝ ∞ (fun z ↦ B.X k z i) :=
        (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp (B.contDiff_X k)
      exact (contDiff_coordPartial i hXi).continuous
    have hXF_cont : ContDiff ℝ ∞ (vecFieldAct (B.X k) F) :=
      contDiff_vecFieldAct (B.contDiff_X k) hF.contDiff
    have hstep1 : ∫ y, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) y * ρ y =
        -∫ y, vecFieldAct (B.X k) F y * vecFieldAct (B.X k) ρ y := by
      refine integral_vecFieldAct_mul_eq_neg hXk_diff (B.sum_coordPartial_X_eq_zero k)
        (hXF_cont.differentiable (by simp)) hρ_diff (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
        (fun i ↦ ?_)
      · exact hInt0 ((hXki_cont i).mul hXF_cont.continuous)
          ((B.hasPolynomialGrowth_coord_X k i).mul (hXF_poly_all k).1)
      · exact hInt0 ((hdXki_cont i).mul hXF_cont.continuous)
          ((B.hasPolynomialGrowth_coordPartial_X k i i).mul (hXF_poly_all k).1)
      · exact hInt0 ((hXki_cont i).mul (contDiff_coordPartial i hXF_cont).continuous)
          ((B.hasPolynomialGrowth_coord_X k i).mul ((hXF_poly_all k).2 i))
      · exact hInt1 i ((hXki_cont i).mul hXF_cont.continuous)
          ((B.hasPolynomialGrowth_coord_X k i).mul (hXF_poly_all k).1)
    have hstep2 : ∫ y, vecFieldAct (B.X k) F y * vecFieldAct (B.X k) ρ y =
        -∫ y, F y * vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y := by
      have hXρ_cont : ContDiff ℝ ∞ (vecFieldAct (B.X k) ρ) :=
        contDiff_vecFieldAct (B.contDiff_X k) hρ_smooth
      have hInt_Xρ {G : (ι → ℝ) → ℝ} (hGc : Continuous G) (hGp : HasPolynomialGrowth G) :
          Integrable (fun y ↦ G y * vecFieldAct (B.X k) ρ y) volume := by
        have hrew : (fun y ↦ G y * vecFieldAct (B.X k) ρ y) =
            fun y ↦ ∑ j : ι, (G y * B.X k y j) * coordPartial j ρ y := funext fun y ↦ by
          rw [vecFieldAct_eq_sum_coordPartial (hρ_diff y), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrew]
        exact integrable_finsetSum Finset.univ fun j _ ↦
          hInt1 j (hGc.mul (hXki_cont j)) (hGp.mul (B.hasPolynomialGrowth_coord_X k j))
      have hInt_dXρ (i : ι) {G : (ι → ℝ) → ℝ} (hGc : Continuous G) (hGp : HasPolynomialGrowth G) :
          Integrable (fun y ↦ G y * coordPartial i (vecFieldAct (B.X k) ρ) y) volume := by
        have hrew : (fun y ↦ G y * coordPartial i (vecFieldAct (B.X k) ρ) y) = fun y ↦
            ∑ j : ι, ((G y * coordPartial i (fun z ↦ B.X k z j) y) * coordPartial j ρ y +
              (G y * B.X k y j) * coordPartial i (coordPartial j ρ) y) := funext fun y ↦ by
          have h1 : vecFieldAct (B.X k) ρ = fun z ↦ ∑ j : ι, B.X k z j * coordPartial j ρ z :=
            funext fun z ↦ vecFieldAct_eq_sum_coordPartial (hρ_diff z)
          have hXj (j : ι) : ContDiff ℝ ∞ (fun z ↦ B.X k z j) :=
            (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).comp (B.contDiff_X k)
          have hdiff_j (j : ι) : DifferentiableAt ℝ (fun z ↦ B.X k z j * coordPartial j ρ z) y :=
            ((hXj j).differentiable (by simp) y).mul
              ((contDiff_coordPartial j hρ_smooth).differentiable (by simp) y)
          have hdiff_s : DifferentiableAt ℝ (fun z ↦ ∑ j : ι, B.X k z j * coordPartial j ρ z) y :=
            DifferentiableAt.fun_sum fun j _ ↦ hdiff_j j
          have h2 : coordPartial i (vecFieldAct (B.X k) ρ) y = ∑ j : ι,
              (coordPartial i (fun z ↦ B.X k z j) y * coordPartial j ρ y +
                B.X k y j * coordPartial i (coordPartial j ρ) y) := by
            rw [h1, coordPartial_apply, hdiff_s.lineDeriv_eq_fderiv,
              fderiv_fun_sum fun j _ ↦ hdiff_j j]
            simp only [sum_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← (hdiff_j j).lineDeriv_eq_fderiv, ← coordPartial_apply]
            exact coordPartial_mul i ((hXj j).differentiable (by simp) y)
              ((contDiff_coordPartial j hρ_smooth).differentiable (by simp) y)
          rw [h2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrew]
        refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.add ?_ ?_
        · have hXj : ContDiff ℝ ∞ (fun z ↦ B.X k z j) :=
            (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).comp (B.contDiff_X k)
          exact hInt1 j (hGc.mul (contDiff_coordPartial i hXj).continuous)
            (hGp.mul (B.hasPolynomialGrowth_coordPartial_X k i j))
        · exact hInt2 j i (hGc.mul (hXki_cont j)) (hGp.mul (B.hasPolynomialGrowth_coord_X k j))
      refine integral_vecFieldAct_mul_eq_neg hXk_diff (B.sum_coordPartial_X_eq_zero k)
        hF_diff (hXρ_cont.differentiable (by simp)) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
        (fun i ↦ ?_)
      · exact hInt_Xρ ((hXki_cont i).mul hF.contDiff.continuous)
          ((B.hasPolynomialGrowth_coord_X k i).mul hF.hasPolynomialGrowth)
      · exact hInt_Xρ ((hdXki_cont i).mul hF.contDiff.continuous)
          ((B.hasPolynomialGrowth_coordPartial_X k i i).mul hF.hasPolynomialGrowth)
      · obtain ⟨hc1, hp1, _, _⟩ := hF.coordPartial_contDiff_and_poly i
        exact hInt_Xρ ((hXki_cont i).mul hc1.continuous)
          ((B.hasPolynomialGrowth_coord_X k i).mul hp1)
      · exact hInt_dXρ i ((hXki_cont i).mul hF.contDiff.continuous)
          ((B.hasPolynomialGrowth_coord_X k i).mul hF.hasPolynomialGrowth)
    rw [hstep1, hstep2, neg_neg]
  have hou_dual (i : ι) (Temp : ℝ≥0) :
      ∫ y, coordOrnsteinUhlenbeck i Temp F y * ρ y =
        ∫ y, F y * ((Temp : ℝ) * coordPartial i (coordPartial i ρ) y +
          coordPartial i (fun z ↦ z i * ρ z) y) := by
    obtain ⟨hc1, hp1, hc2, hp2⟩ := hF.coordPartial_contDiff_and_poly i
    have hF1_diff : Differentiable ℝ (coordPartial i F) := hc1.differentiable (by simp)
    have hρ1_diff : Differentiable ℝ (coordPartial i ρ) :=
      (contDiff_coordPartial i hρ_smooth).differentiable (by simp)
    have hpart1 : ∫ y, coordPartial i (coordPartial i F) y * ρ y =
        ∫ y, F y * coordPartial i (coordPartial i ρ) y := by
      have ha : ∫ y, coordPartial i (coordPartial i F) y * ρ y =
          -∫ y, coordPartial i F y * coordPartial i ρ y :=
        integral_coordPartial_mul_eq_neg i hF1_diff hρ_diff
          (hInt0 hc1.continuous hp1) (hInt0 hc2.continuous hp2) (hInt1 i hc1.continuous hp1)
      have hb : ∫ y, coordPartial i F y * coordPartial i ρ y =
          -∫ y, F y * coordPartial i (coordPartial i ρ) y :=
        integral_coordPartial_mul_eq_neg i hF_diff hρ1_diff
          (hInt1 i hF.contDiff.continuous hF.hasPolynomialGrowth)
          (hInt1 i hc1.continuous hp1)
          (hInt2 i i hF.contDiff.continuous hF.hasPolynomialGrowth)
      rw [ha, hb, neg_neg]
    have hpart2 : ∫ y, (y i * coordPartial i F y) * ρ y =
        -∫ y, F y * coordPartial i (fun z ↦ z i * ρ z) y := by
      have heq1 : (fun y ↦ (y i * coordPartial i F y) * ρ y) =
          fun y ↦ coordPartial i F y * (y i * ρ y) := funext fun y ↦ by ring
      rw [heq1]
      refine integral_coordPartial_mul_eq_neg i hF_diff ((differentiable_apply i).mul hρ_diff)
        ?_ ?_ ?_
      · have hrew : (fun y ↦ F y * (y i * ρ y)) = fun y ↦ (F y * y i) * ρ y :=
          funext fun y ↦ by ring
        rw [hrew]
        exact hInt0 (hF.contDiff.continuous.mul (continuous_apply i))
          (hF.hasPolynomialGrowth.mul (isAdmissibleObservable_eval i).hasPolynomialGrowth)
      · have hrew : (fun y ↦ coordPartial i F y * (y i * ρ y)) =
            fun y ↦ (coordPartial i F y * y i) * ρ y := funext fun y ↦ by ring
        rw [hrew]
        exact hInt0 (hc1.continuous.mul (continuous_apply i))
          (hp1.mul (isAdmissibleObservable_eval i).hasPolynomialGrowth)
      · have hrew : (fun y ↦ F y * coordPartial i (fun z ↦ z i * ρ z) y) =
            fun y ↦ F y * ρ y + (F y * y i) * coordPartial i ρ y := funext fun y ↦ by
          rw [coordPartial_eval_mul i (hρ_diff y)]; ring
        rw [hrew]
        exact (hInt0 hF.contDiff.continuous hF.hasPolynomialGrowth).add
          (hInt1 i (hF.contDiff.continuous.mul (continuous_apply i))
            (hF.hasPolynomialGrowth.mul (isAdmissibleObservable_eval i).hasPolynomialGrowth))
    have hlhs1 : Integrable (fun y ↦ (Temp : ℝ) * coordPartial i (coordPartial i F) y * ρ y)
        volume :=
      hInt0 (continuous_const.mul hc2.continuous) (hp2.const_mul (Temp : ℝ))
    have hlhs2 : Integrable (fun y ↦ (y i * coordPartial i F y) * ρ y) volume :=
      hInt0 ((continuous_apply i).mul hc1.continuous)
        ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul hp1)
    have hrhs1 : Integrable (fun y ↦ F y * ((Temp : ℝ) * coordPartial i (coordPartial i ρ) y))
        volume := by
      have hrew : (fun y ↦ F y * ((Temp : ℝ) * coordPartial i (coordPartial i ρ) y)) =
          fun y ↦ ((Temp : ℝ) * F y) * coordPartial i (coordPartial i ρ) y :=
        funext fun y ↦ by ring
      rw [hrew]
      exact hInt2 i i (continuous_const.mul hF.contDiff.continuous)
        (hF.hasPolynomialGrowth.const_mul (Temp : ℝ))
    have hrhs2 : Integrable (fun y ↦ F y * coordPartial i (fun z ↦ z i * ρ z) y) volume := by
      have hrew : (fun y ↦ F y * coordPartial i (fun z ↦ z i * ρ z) y) =
          fun y ↦ F y * ρ y + (F y * y i) * coordPartial i ρ y := funext fun y ↦ by
        rw [coordPartial_eval_mul i (hρ_diff y)]; ring
      rw [hrew]
      exact (hInt0 hF.contDiff.continuous hF.hasPolynomialGrowth).add
        (hInt1 i (hF.contDiff.continuous.mul (continuous_apply i))
          (hF.hasPolynomialGrowth.mul (isAdmissibleObservable_eval i).hasPolynomialGrowth))
    have hsplitL : (fun y ↦ coordOrnsteinUhlenbeck i Temp F y * ρ y) =
        fun y ↦ (Temp : ℝ) * coordPartial i (coordPartial i F) y * ρ y -
          (y i * coordPartial i F y) * ρ y := funext fun y ↦ by
      rw [coordOrnsteinUhlenbeck_apply]; ring
    have hsplitR : (fun y ↦ F y * ((Temp : ℝ) * coordPartial i (coordPartial i ρ) y +
          coordPartial i (fun z ↦ z i * ρ z) y)) =
        fun y ↦ F y * ((Temp : ℝ) * coordPartial i (coordPartial i ρ) y) +
          F y * coordPartial i (fun z ↦ z i * ρ z) y := funext fun y ↦ by ring
    rw [hsplitL, hsplitR, integral_sub hlhs1 hlhs2, integral_add hrhs1 hrhs2]
    have hmL : ∫ y, (Temp : ℝ) * coordPartial i (coordPartial i F) y * ρ y =
        (Temp : ℝ) * ∫ y, coordPartial i (coordPartial i F) y * ρ y := by
      simp_rw [mul_assoc, integral_const_mul]
    have hmR : ∫ y, F y * ((Temp : ℝ) * coordPartial i (coordPartial i ρ) y) =
        (Temp : ℝ) * ∫ y, F y * coordPartial i (coordPartial i ρ) y := by
      have hrew : (fun y ↦ F y * ((Temp : ℝ) * coordPartial i (coordPartial i ρ) y)) =
          fun y ↦ (Temp : ℝ) * (F y * coordPartial i (coordPartial i ρ) y) :=
        funext fun y ↦ by ring
      rw [hrew, integral_const_mul]
    rw [hmL, hmR, hpart1, hpart2]; ring
  have hInt_driftL : Integrable (fun y ↦ vecFieldAct (B.driftAt s) F y * ρ y) volume := by
    have hrew : (fun y ↦ vecFieldAct (B.driftAt s) F y * ρ y) =
        fun y ↦ ∑ i : ι, (B.driftAt s y i * coordPartial i F y) * ρ y := funext fun y ↦ by
      rw [vecFieldAct_eq_sum_coordPartial (hF_diff y), Finset.sum_mul]
    rw [hrew]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    obtain ⟨hc1, hp1, _, _⟩ := hF.coordPartial_contDiff_and_poly i
    exact hInt0 (((continuous_apply i).comp (B.contDiff_driftAt s).continuous).mul hc1.continuous)
      ((hdrift_poly i).mul hp1)
  have hInt_bulkL (k : κ) :
      Integrable (fun y ↦ vecFieldAct (B.X k) (vecFieldAct (B.X k) F) y * ρ y) volume := by
    have hXF_cont : ContDiff ℝ ∞ (vecFieldAct (B.X k) F) :=
      contDiff_vecFieldAct (B.contDiff_X k) hF.contDiff
    have hrew : (fun y ↦ vecFieldAct (B.X k) (vecFieldAct (B.X k) F) y * ρ y) =
        fun y ↦ ∑ i : ι, (B.X k y i * coordPartial i (vecFieldAct (B.X k) F) y) * ρ y :=
      funext fun y ↦ by
        rw [vecFieldAct_eq_sum_coordPartial (hXF_cont.differentiable (by simp) y), Finset.sum_mul]
    rw [hrew]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact hInt0 (((continuous_apply i).comp (B.contDiff_X k).continuous).mul
      (contDiff_coordPartial i hXF_cont).continuous)
      ((B.hasPolynomialGrowth_coord_X k i).mul ((hXF_poly_all k).2 i))
  have hInt_ouL (i : ι) (Temp : ℝ≥0) :
      Integrable (fun y ↦ coordOrnsteinUhlenbeck i Temp F y * ρ y) volume := by
    obtain ⟨hc1, hp1, hc2, hp2⟩ := hF.coordPartial_contDiff_and_poly i
    exact hInt0
      ((continuous_const.mul hc2.continuous).sub ((continuous_apply i).mul hc1.continuous))
      ((hp2.const_mul (Temp : ℝ)).sub
        ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul hp1))
  have hInt_driftR : Integrable (fun y ↦ F y * vecFieldAct (B.driftAt s) ρ y) volume := by
    have hrew : (fun y ↦ F y * vecFieldAct (B.driftAt s) ρ y) =
        fun y ↦ ∑ i : ι, (F y * B.driftAt s y i) * coordPartial i ρ y := funext fun y ↦ by
      rw [vecFieldAct_eq_sum_coordPartial (hρ_diff y), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact hInt1 i (hF.contDiff.continuous.mul ((continuous_apply i).comp
      (B.contDiff_driftAt s).continuous)) (hF.hasPolynomialGrowth.mul (hdrift_poly i))
  have hInt_bulkR (k : κ) :
      Integrable (fun y ↦ F y * vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y) volume := by
    have hrew : (fun y ↦ F y * vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y) = fun y ↦
        ∑ i : ι, ∑ j : ι, ((F y * B.X k y i * coordPartial i (fun z ↦ B.X k z j) y) *
          coordPartial j ρ y + (F y * B.X k y i * B.X k y j) *
            coordPartial i (coordPartial j ρ) y) := funext fun y ↦ by
      rw [vecFieldAct_vecFieldAct_eq_sum_coordPartial ((B.contDiff_X k).of_le (by simp)) hρ_c2 y]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hXi_c : Continuous (fun y ↦ B.X k y i) :=
      (continuous_apply i).comp (B.contDiff_X k).continuous
    have hXj_c : Continuous (fun y ↦ B.X k y j) :=
      (continuous_apply j).comp (B.contDiff_X k).continuous
    have hdX_c : Continuous (fun y ↦ coordPartial i (fun z ↦ B.X k z j) y) := by
      have hXj : ContDiff ℝ ∞ (fun z ↦ B.X k z j) :=
        (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).comp (B.contDiff_X k)
      exact (contDiff_coordPartial i hXj).continuous
    exact (hInt1 j ((hF.contDiff.continuous.mul hXi_c).mul hdX_c)
      ((hF.hasPolynomialGrowth.mul (B.hasPolynomialGrowth_coord_X k i)).mul
        (B.hasPolynomialGrowth_coordPartial_X k i j))).add
      (hInt2 j i ((hF.contDiff.continuous.mul hXi_c).mul hXj_c)
        ((hF.hasPolynomialGrowth.mul (B.hasPolynomialGrowth_coord_X k i)).mul
          (B.hasPolynomialGrowth_coord_X k j)))
  have hInt_ouR (i : ι) (Temp : ℝ≥0) :
      Integrable (fun y ↦ F y * ((Temp : ℝ) * coordPartial i (coordPartial i ρ) y +
        coordPartial i (fun z ↦ z i * ρ z) y)) volume := by
    have hrew : (fun y ↦ F y * ((Temp : ℝ) * coordPartial i (coordPartial i ρ) y +
          coordPartial i (fun z ↦ z i * ρ z) y)) =
        fun y ↦ ((Temp : ℝ) * F y) * coordPartial i (coordPartial i ρ) y +
          (F y * ρ y + (F y * y i) * coordPartial i ρ y) := funext fun y ↦ by
      rw [coordPartial_eval_mul i (hρ_diff y)]; ring
    rw [hrew]
    exact (hInt2 i i (continuous_const.mul hF.contDiff.continuous)
      (hF.hasPolynomialGrowth.const_mul (Temp : ℝ))).add
      ((hInt0 hF.contDiff.continuous hF.hasPolynomialGrowth).add
        (hInt1 i (hF.contDiff.continuous.mul (continuous_apply i))
          (hF.hasPolynomialGrowth.mul (isAdmissibleObservable_eval i).hasPolynomialGrowth)))
  have hL : (fun y ↦ B.generatorAt s F y * ρ y) = fun y ↦
      B.scale * (vecFieldAct (B.driftAt s) F y * ρ y +
        (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) y * ρ y +
        (B.γTilde / 2) * (coordOrnsteinUhlenbeck B.iMinus B.TMinus F y * ρ y +
          coordOrnsteinUhlenbeck B.iPlus B.TPlus F y * ρ y)) := funext fun y ↦ by
    rw [BoundaryLangevinDiffusion.generatorAt_apply,
      BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, ← Finset.sum_mul]
    ring
  have hR : (fun y ↦ F y * B.adjointAt s ρ y) = fun y ↦
      B.scale * (-(F y * vecFieldAct (B.driftAt s) ρ y) +
        (B.γ / 2) * ∑ k : κ, F y * vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y +
        (B.γTilde / 2) *
          (F y * ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) y +
              coordPartial B.iMinus (fun z ↦ z B.iMinus * ρ z) y) +
            F y * ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) y +
              coordPartial B.iPlus (fun z ↦ z B.iPlus * ρ z) y))) := funext fun y ↦ by
    rw [BoundaryLangevinDiffusion.adjointAt_apply, ← Finset.mul_sum]
    ring
  change ∫ y, B.generatorAt s F y * ρ y = ∫ y, F y * B.adjointAt s ρ y
  rw [hL, hR, integral_const_mul, integral_const_mul]
  congr 1
  have hIbL : Integrable (fun y ↦ B.γ / 2 *
      ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) y * ρ y) volume :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hInt_bulkL k).const_mul (B.γ / 2)
  have hIoL : Integrable (fun y ↦ B.γTilde / 2 *
      (coordOrnsteinUhlenbeck B.iMinus (B.TMinus : ℝ) F y * ρ y +
        coordOrnsteinUhlenbeck B.iPlus (B.TPlus : ℝ) F y * ρ y)) volume :=
    ((hInt_ouL B.iMinus B.TMinus).add (hInt_ouL B.iPlus B.TPlus)).const_mul (B.γTilde / 2)
  have hIdbL : Integrable (fun y ↦ vecFieldAct (B.driftAt s) F y * ρ y +
      B.γ / 2 * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) y * ρ y) volume :=
    hInt_driftL.add hIbL
  have hIbR : Integrable (fun y ↦ B.γ / 2 *
      ∑ k : κ, F y * vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y) volume :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hInt_bulkR k).const_mul (B.γ / 2)
  have hIoR : Integrable (fun y ↦ B.γTilde / 2 *
      (F y * ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) y +
          coordPartial B.iMinus (fun z ↦ z B.iMinus * ρ z) y) +
        F y * ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) y +
          coordPartial B.iPlus (fun z ↦ z B.iPlus * ρ z) y))) volume :=
    ((hInt_ouR B.iMinus B.TMinus).add (hInt_ouR B.iPlus B.TPlus)).const_mul (B.γTilde / 2)
  have hIdnR : Integrable (fun y ↦ -(F y * vecFieldAct (B.driftAt s) ρ y)) volume :=
    hInt_driftR.neg
  have hIdbR : Integrable (fun y ↦ -(F y * vecFieldAct (B.driftAt s) ρ y) +
      B.γ / 2 * ∑ k : κ, F y * vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y) volume :=
    hIdnR.add hIbR
  rw [integral_add hIdbL hIoL, integral_add hInt_driftL hIbL,
    integral_add hIdbR hIoR, integral_add hIdnR hIbR,
    integral_neg, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun k _ ↦ hInt_bulkL k,
    integral_finsetSum Finset.univ fun k _ ↦ hInt_bulkR k,
    integral_add (hInt_ouL B.iMinus B.TMinus) (hInt_ouL B.iPlus B.TPlus),
    integral_add (hInt_ouR B.iMinus B.TMinus) (hInt_ouR B.iPlus B.TPlus),
    hdrift_dual, hou_dual B.iMinus B.TMinus, hou_dual B.iPlus B.TPlus]
  have hsum_eq : ∑ k : κ, ∫ y, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) y * ρ y =
      ∑ k : κ, ∫ y, F y * vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y :=
    Finset.sum_congr rfl fun k _ ↦ hbulk_dual k
  rw [hsum_eq]

end FormalAdjointAndDuality

end ProbabilityTheory
