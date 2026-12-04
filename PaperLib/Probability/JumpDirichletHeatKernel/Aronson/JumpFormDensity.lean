module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.JumpSemigroup
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.TentMollifier

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Density of Compactly Supported Lipschitz Functions in $L^2(\mathbb{R}^d) \cap \mathcal{F}$

Under standard Lean axioms, algebraic closure and approximation lemmas for the nonlocal Euclidean
jump Dirichlet form
`nonlocalEuclideanDirichletForm` on $\mathbb{R}^d$:

* Closure of `nonlocalEuclideanDirichletDomain` under addition, negation, and subtraction, together
  with polarization and the Minkowski inequality for $\sqrt{\mathcal{E}_{\mathbb{R}^d}(u, u)}$.
* Convergence $\mathcal{E}_{\mathbb{R}^d}(\mathrm{mollify}\,\varepsilon_n\,w - w) \to 0$ for
  $w \in L^2 \cap L^1 \cap \mathcal{F}(\mathbb{R}^d)$.
* Spatial cutoff convergence $\chi_n u \to u$ in both $L^2(\mathbb{R}^d)$ and
  $\mathcal{E}_{\mathbb{R}^d}$ for $u \in L^2 \cap \mathcal{F}(\mathbb{R}^d)$.
* Combined density `exists_lipschitzWith_hasCompactSupport_L2_and_dirichletForm_lt` of compactly
  supported Lipschitz functions in $L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section JumpFormDensity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma mem_aronsonDirichletDom_add (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {D : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    (fun x ↦ u x + v x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  refine ⟨hu.1.add hv.1, ?_⟩
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((u q.1 + v q.1) - (u q.2 + v q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    ((((hu.1.add hv.1).comp measurable_fst).sub
      ((hu.1.add hv.1).comp measurable_snd)).pow_const 2).mul
      (measurable_uncurry_stableLikeJumpKernel hψ hκ)
  refine ((hu.2.add hv.2).const_mul 2).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  have hJ := stableLikeJumpKernel_nonneg hψ hκ q.1 q.2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
  have hsq : ((u q.1 + v q.1) - (u q.2 + v q.2)) ^ 2 ≤
      2 * ((u q.1 - u q.2) ^ 2 + (v q.1 - v q.2) ^ 2) := by
    nlinarith [sq_nonneg ((u q.1 - u q.2) - (v q.1 - v q.2))]
  have hmul : ((u q.1 + v q.1) - (u q.2 + v q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
      2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
        (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    (mul_le_mul_of_nonneg_right hsq hJ).trans_eq (by ring)
  simpa only [Pi.add_apply] using hmul

lemma mem_aronsonDirichletDom_neg {D : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    (fun x ↦ -u x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  refine ⟨hu.1.neg, hu.2.congr (ae_of_all _ fun q ↦ ?_)⟩
  dsimp only; ring

lemma mem_aronsonDirichletDom_sub (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {D : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    (fun x ↦ u x - v x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  simpa [sub_eq_add_neg] using
    mem_aronsonDirichletDom_add hψ hκ hu
      (mem_aronsonDirichletDom_neg hv)

lemma nonlocalEuclideanDirichletForm_polarize (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {D : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    (1 / 4 : ℝ) *
        (nonlocalEuclideanDirichletForm β α ψ κ D (fun x ↦ u x + v x) (fun x ↦ u x + v x) -
          nonlocalEuclideanDirichletForm β α ψ κ D
            (fun x ↦ u x - v x) (fun x ↦ u x - v x)) =
      nonlocalEuclideanDirichletForm β α ψ κ D u v := by
  have hadd := mem_aronsonDirichletDom_add hψ hκ hu hv
  have hsub := mem_aronsonDirichletDom_sub hψ hκ hu hv
  rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hadd,
    nonlocalEuclideanDirichletForm_self_eq_integral_prod hsub,
    nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu hv,
    ← integral_sub hadd.2 hsub.2, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; ring)

lemma sqrt_nonlocalEuclideanDirichletForm_add_le (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {D : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D
        (fun x ↦ u x + v x) (fun x ↦ u x + v x)) ≤
      Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D u u) +
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D v v) := by
  have hadd := mem_aronsonDirichletDom_add hψ hκ hu hv
  have hcross := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hu hv
  have hexp : nonlocalEuclideanDirichletForm β α ψ κ D
        (fun x ↦ u x + v x) (fun x ↦ u x + v x) =
      nonlocalEuclideanDirichletForm β α ψ κ D u u +
        2 * nonlocalEuclideanDirichletForm β α ψ κ D u v +
        nonlocalEuclideanDirichletForm β α ψ κ D v v := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hadd,
      nonlocalEuclideanDirichletForm_self_eq_integral_prod hu,
      nonlocalEuclideanDirichletForm_self_eq_integral_prod hv,
      nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu hv]
    have h1 : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
          2 * ((u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2))
        (D ×ˢ D) (volume.prod volume) := hu.2.add (hcross.const_mul 2)
    have hpt : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((u q.1 + v q.1) - (u q.2 + v q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) =
        fun q ↦ ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
          2 * ((u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)) +
          (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 := by ext q; ring
    rw [hpt, integral_add h1 hv.2, integral_add hu.2 (hcross.const_mul 2), integral_const_mul]
  have hcs := sq_nonlocalEuclideanDirichletForm_le hψ hκ hu hv
  have hu0 := nonlocalEuclideanDirichletForm_self_nonneg hψ hκ D u
  have hv0 := nonlocalEuclideanDirichletForm_self_nonneg hψ hκ D v
  have huv_le : nonlocalEuclideanDirichletForm β α ψ κ D u v ≤
      Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D u u) *
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D v v) := by
    have hprod_sq : (Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D u u) *
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D v v)) ^ 2 =
        nonlocalEuclideanDirichletForm β α ψ κ D u u *
          nonlocalEuclideanDirichletForm β α ψ κ D v v := by
      rw [mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hv0]
    nlinarith [mul_nonneg
      (Real.sqrt_nonneg (nonlocalEuclideanDirichletForm β α ψ κ D u u))
      (Real.sqrt_nonneg (nonlocalEuclideanDirichletForm β α ψ κ D v v))]
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hexp]
  have hsq_rhs : (Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D u u) +
      Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D v v)) ^ 2 =
      nonlocalEuclideanDirichletForm β α ψ κ D u u +
        2 * (Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D u u) *
          Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D v v)) +
        nonlocalEuclideanDirichletForm β α ψ κ D v v := by
    rw [add_sq, Real.sq_sqrt hu0, Real.sq_sqrt hv0]; ring
  rw [hsq_rhs]; linarith

/-- Mollification convergence in the nonlocal Euclidean jump Dirichlet form: for any
$w \in L^2(\mathbb{R}^d) \cap L^1(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$,
$\mathcal{E}_{\mathbb{R}^d}(\mathrm{mollify}\,\varepsilon_n\,w - w) \to 0$ as
$\varepsilon_n = (n + 1)^{-1} \to 0$. -/
theorem tendsto_dirichletForm_mollify_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_L2 : MemLp w 2 volume)
    (hw_L1 : Integrable w volume)
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    Tendsto (fun n : ℕ ↦
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ mollify (1 / ((n : ℝ) + 1)) w x - w x)
        (fun x ↦ mollify (1 / ((n : ℝ) + 1)) w x - w x))
      atTop (nhds 0) := by
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hψ := hadm.hasTemperingProfile
  have hL₃_pos : 0 < L₃ := hκ.L₃_pos
  have hE_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (w q.1 - w q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using hw_dom.2
  have hj_m : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖z‖) :=
    (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
  have hJ_lb : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (w q.1 - w q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)
      (volume.prod volume) := by
    have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (w q.1 - w q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
      (((hw_dom.1.comp measurable_fst).sub (hw_dom.1.comp measurable_snd)).pow_const 2).mul
        (hj_m.comp (measurable_fst.sub measurable_snd))
    refine (hE_int.const_mul L₃).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hj_nn := stableLikeRadialProfile_nonneg d α hψ ‖q.1 - q.2‖
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hj_nn)]
    have hlb := (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).1
    have h1 := mul_le_mul_of_nonneg_left hlb hL₃_pos.le
    rw [mul_inv_cancel_left₀ hL₃_pos.ne'] at h1
    calc (w q.1 - w q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
        ≤ (w q.1 - w q.2) ^ 2 * (L₃ * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = L₃ * ((w q.1 - w q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by ring
  have hshift_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (w (q.2 + q.1) - w q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1‖)
      (volume.prod volume) := by
    have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (w (q.2 + q.1) - w q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1‖) :=
      (((hw_dom.1.comp (measurable_snd.add measurable_fst)).sub
        (hw_dom.1.comp measurable_snd)).pow_const 2).mul (hj_m.comp measurable_fst)
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    have hprod_r := (integrable_prod_iff' hJ_lb.aestronglyMeasurable).mp hJ_lb
    refine ⟨?_, ?_⟩
    · filter_upwards [hprod_r.1] with y hy
      have h1 : Integrable (fun h ↦ (w (y + h) - w y) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖h‖) volume := by
        have := hy.comp_add_left y
        refine this.congr (ae_of_all _ fun h ↦ ?_)
        dsimp only [Function.comp_apply]; rw [add_sub_cancel_left]
      exact h1
    · refine hprod_r.2.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have h1 : (fun h ↦ ‖(w (y + h) - w y) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖h‖‖) =
          fun h ↦ (fun x ↦ ‖(w x - w y) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖x - y‖‖) (y + h) := by
        ext h; dsimp only; rw [add_sub_cancel_left]
      rw [h1]
      exact (integral_add_left_eq_self (μ := volume)
        (fun x ↦ ‖(w x - w y) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖x - y‖‖) y).symm
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (4 * L₃) * (stableLikeRadialProfile β d α ψ ‖h‖ * ∫ x, (w (x + h) - w x) ^ 2)
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun h ↦ ∫ x, (w (x + h) - w x) ^ 2 *
        stableLikeRadialProfile β d α ψ ‖h‖) volume := hshift_int.integral_prod_left
    refine (h1.const_mul (4 * L₃)).congr (ae_of_all _ fun h ↦ ?_)
    dsimp only [bound]
    rw [integral_mul_const]; ring
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  let Δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun h x ↦ w (x + h) - w x
  have hΔ_mem : ∀ h, MemLp (Δ h) 2 volume := fun h ↦
    (hw_L2.comp_measurePreserving (measurePreserving_add_right volume h)).sub hw_L2
  let v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ mollify (ε n) w x - w x
  have hv_meas : ∀ n, Measurable (v n) := fun n ↦
    (lipschitzWith_mollify_of_integrable (hε_pos n) hw_L1).continuous.measurable.sub hw_dom.1
  have hv_mem : ∀ n, MemLp (v n) 2 volume := fun n ↦
    (memLp_two_mollify_and_integral_sq_le (hε_pos n) hw_L2).1.sub hw_L2
  have hmoll_diff : ∀ n h x,
      mollify (ε n) (Δ h) x - Δ h x = v n (x + h) - v n x := by
    intro n h x
    let C : ℝ := (tentNormConst d * (ε n) ^ d)⁻¹
    have hC_nn : 0 ≤ C :=
      inv_nonneg.mpr (mul_nonneg (tentNormConst_pos d).le (pow_nonneg (hε_pos n).le d))
    have htent_le : ∀ z, ‖tentMollifier d (ε n) z‖ ≤ C := fun z ↦ by
      rw [Real.norm_of_nonneg (tentMollifier_nonneg d (hε_pos n) z), tentMollifier_apply]
      have h1 : unitTentProfile d ((ε n)⁻¹ • z) ≤ 1 := by
        rw [unitTentProfile_apply]
        exact max_le (by linarith [norm_nonneg ((ε n)⁻¹ • z)]) zero_le_one
      exact (mul_le_mul_of_nonneg_left h1 hC_nn).trans_eq (mul_one C)
    have h_int1 : Integrable (fun y ↦ tentMollifier d (ε n) (x - y) * w (y + h)) volume := by
      have hmeas : AEStronglyMeasurable
          (fun y ↦ tentMollifier d (ε n) (x - y) * w (y + h)) volume :=
        (((lipschitzWith_tentMollifier d (hε_pos n)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          (hw_L1.comp_add_right h).aestronglyMeasurable
      refine ((hw_L1.comp_add_right h).norm.const_mul C).mono' hmeas (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (htent_le (x - y)) (norm_nonneg _)
    have h_int2 : Integrable (fun y ↦ tentMollifier d (ε n) (x - y) * w y) volume := by
      have hmeas : AEStronglyMeasurable
          (fun y ↦ tentMollifier d (ε n) (x - y) * w y) volume :=
        (((lipschitzWith_tentMollifier d (hε_pos n)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          hw_L1.aestronglyMeasurable
      refine (hw_L1.norm.const_mul C).mono' hmeas (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (htent_le (x - y)) (norm_nonneg _)
    have hm_eq : mollify (ε n) (Δ h) x = mollify (ε n) w (x + h) - mollify (ε n) w x := by
      rw [mollify_eq_integral_sub (Δ h) x, mollify_eq_integral_sub w (x + h),
        mollify_eq_integral_sub w x]
      have hsub : (fun y ↦ tentMollifier d (ε n) (x - y) * Δ h y) =
          fun y ↦ tentMollifier d (ε n) (x - y) * w (y + h) -
            tentMollifier d (ε n) (x - y) * w y := by
        ext y; dsimp only [Δ]; ring
      rw [hsub, integral_sub h_int1 h_int2]
      congr 1
      have hshift : (fun y ↦ tentMollifier d (ε n) (x - y) * w (y + h)) =
          fun y ↦ (fun z ↦ tentMollifier d (ε n) ((x + h) - z) * w z) (y + h) := by
        ext y; dsimp only; congr 2; abel
      rw [hshift]
      exact integral_add_right_eq_self (μ := volume)
        (fun z ↦ tentMollifier d (ε n) ((x + h) - z) * w z) h
    rw [hm_eq]; dsimp only [Δ, v]; ring
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n h ↦
    L₃ * (stableLikeRadialProfile β d α ψ ‖h‖ * ∫ x, (v n (x + h) - v n x) ^ 2)
  have hF_eq : ∀ n h, F n h =
      L₃ * (stableLikeRadialProfile β d α ψ ‖h‖ *
        ∫ x, (mollify (ε n) (Δ h) x - Δ h x) ^ 2) := by
    intro n h
    dsimp only [F]
    congr 2
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hmoll_diff n h x])
  have hF_le_bound : ∀ n h, ‖F n h‖ ≤ bound h := by
    intro n h
    rw [hF_eq n h]
    have hj_nn := stableLikeRadialProfile_nonneg d α hψ ‖h‖
    have hint_nn : 0 ≤ ∫ x, (mollify (ε n) (Δ h) x - Δ h x) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hL₃_pos.le (mul_nonneg hj_nn hint_nn))]
    dsimp only [bound]
    have hm_mem := memLp_two_mollify_and_integral_sq_le (hε_pos n) (hΔ_mem h)
    have h1_int : Integrable (fun x ↦ (mollify (ε n) (Δ h) x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hm_mem.1.aestronglyMeasurable).mp hm_mem.1
    have h2_int : Integrable (fun x ↦ (Δ h x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (hΔ_mem h).aestronglyMeasurable).mp (hΔ_mem h)
    have hdiff_int : Integrable (fun x ↦ (mollify (ε n) (Δ h) x - Δ h x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (hm_mem.1.sub (hΔ_mem h)).aestronglyMeasurable).mp
        (hm_mem.1.sub (hΔ_mem h))
    have hsq_le : ∫ x, (mollify (ε n) (Δ h) x - Δ h x) ^ 2 ≤ 4 * ∫ x, (Δ h x) ^ 2 := by
      have h12_int : Integrable
          (fun x ↦ (mollify (ε n) (Δ h) x) ^ 2 + (Δ h x) ^ 2) volume := h1_int.add h2_int
      have hpt : ∀ x, (mollify (ε n) (Δ h) x - Δ h x) ^ 2 ≤
          2 * ((mollify (ε n) (Δ h) x) ^ 2 + (Δ h x) ^ 2) := fun x ↦ by
        nlinarith [sq_nonneg (mollify (ε n) (Δ h) x + Δ h x)]
      have hstep := integral_mono hdiff_int (h12_int.const_mul 2) hpt
      rw [integral_const_mul, integral_add h1_int h2_int] at hstep
      linarith [hm_mem.2]
    have hmul := mul_le_mul_of_nonneg_left hsq_le hj_nn
    have hmul2 := mul_le_mul_of_nonneg_left hmul hL₃_pos.le
    refine hmul2.trans_eq ?_; ring
  have hF_tendsto_pt : ∀ h, Tendsto (fun n ↦ F n h) atTop (nhds 0) := by
    intro h
    have hε_lim : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hε_pos)
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [ε, one_div] using h1
    have hlim := (tendsto_integral_sq_mollify_sub (hΔ_mem h)).comp hε_lim
    have hlim2 := (hlim.const_mul (stableLikeRadialProfile β d α ψ ‖h‖)).const_mul L₃
    simpa only [hF_eq, Function.comp_apply, mul_zero] using hlim2
  have hF_sm : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n
    have hfn_m : Measurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v n (q.2 + q.1) - v n q.2) ^ 2) :=
      (((hv_meas n).comp (measurable_snd.add measurable_fst)).sub
        ((hv_meas n).comp measurable_snd)).pow_const 2
    exact (hj_m.aestronglyMeasurable.mul
      hfn_m.aestronglyMeasurable.integral_prod_right').const_mul L₃
  have hF_lim : Tendsto (fun n ↦ ∫ h, F n h) atTop (nhds 0) := by
    have hlim := tendsto_integral_of_dominated_convergence bound hF_sm hbound_int
      (fun n ↦ ae_of_all _ (hF_le_bound n)) (ae_of_all _ hF_tendsto_pt)
    simpa using hlim
  have hform_le : ∀ n, nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v n) (v n) ≤
      ∫ h, F n h := by
    intro n
    have hF_int : Integrable (F n) volume :=
      hbound_int.mono' (hF_sm n) (ae_of_all _ (hF_le_bound n))
    have hshift_vn : Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v n (q.2 + q.1) - v n q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1‖)
        (volume.prod volume) := by
      have hmeas : Measurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (v n (q.2 + q.1) - v n q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1‖) :=
        ((((hv_meas n).comp (measurable_snd.add measurable_fst)).sub
          ((hv_meas n).comp measurable_snd)).pow_const 2).mul (hj_m.comp measurable_fst)
      rw [integrable_prod_iff hmeas.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun h ↦ ?_, ?_⟩
      · have hdiff : MemLp (fun x ↦ v n (x + h) - v n x) 2 volume :=
          ((hv_mem n).comp_measurePreserving (measurePreserving_add_right volume h)).sub
            (hv_mem n)
        exact ((memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).mp hdiff).mul_const
          (stableLikeRadialProfile β d α ψ ‖h‖)
      · refine (hF_int.const_mul L₃⁻¹).congr (ae_of_all _ fun h ↦ ?_)
        dsimp only [F]
        have hj_nn := stableLikeRadialProfile_nonneg d α hψ ‖h‖
        have hrew : (fun x ↦ ‖(v n (x + h) - v n x) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖h‖‖) =
            fun x ↦ (v n (x + h) - v n x) ^ 2 * stableLikeRadialProfile β d α ψ ‖h‖ := by
          ext x; exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hj_nn)
        rw [hrew, integral_mul_const]
        field_simp [hL₃_pos.ne']
    have hJ_vn : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v n q.1 - v n q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)
        (volume.prod volume) := by
      have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v n q.1 - v n q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
        (((hv_meas n).comp measurable_fst).sub ((hv_meas n).comp measurable_snd)
          |>.pow_const 2).mul (hj_m.comp (measurable_fst.sub measurable_snd))
      rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
      have hprod_r := (integrable_prod_iff' hshift_vn.aestronglyMeasurable).mp hshift_vn
      refine ⟨?_, ?_⟩
      · filter_upwards [hprod_r.1] with y hy
        have h1 := hy.comp_sub_right y
        refine h1.congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [Function.comp_apply]; rw [add_sub_cancel]
      · refine hprod_r.2.congr (ae_of_all _ fun y ↦ ?_)
        dsimp only
        have h1 : (fun x ↦ ‖(v n x - v n y) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖x - y‖‖) =
            fun x ↦ (fun h ↦ ‖(v n (y + h) - v n y) ^ 2 *
              stableLikeRadialProfile β d α ψ ‖h‖‖) (x - y) := by
          ext x; dsimp only; rw [add_sub_cancel]
        rw [h1]
        exact (integral_sub_right_eq_self (μ := volume)
          (fun h ↦ ‖(v n (y + h) - v n y) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖h‖‖) y).symm
    have hvn_dom : v n ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
      refine ⟨hv_meas n, ?_⟩
      rw [univ_prod_univ, integrableOn_univ]
      have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v n q.1 - v n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
        ((((hv_meas n).comp measurable_fst).sub ((hv_meas n).comp measurable_snd)).pow_const 2).mul
          (measurable_uncurry_stableLikeJumpKernel hψ hκ_has)
      refine (hJ_vn.const_mul L₃).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ_nn)]
      calc (v n q.1 - v n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ≤ (v n q.1 - v n q.2) ^ 2 *
              (L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
            mul_le_mul_of_nonneg_left (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).2 (sq_nonneg _)
        _ = L₃ * ((v n q.1 - v n q.2) ^ 2 *
              stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) := by ring
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hvn_dom, univ_prod_univ,
      setIntegral_univ]
    have hvn_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v n q.1 - v n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using hvn_dom.2
    have hle1 : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (v n q.1 - v n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) ≤
        L₃ * ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (v n q.1 - v n q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
            ∂(volume.prod volume) := by
      rw [← integral_const_mul]
      refine integral_mono hvn_int (hJ_vn.const_mul L₃) fun q ↦ ?_
      calc (v n q.1 - v n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ≤ (v n q.1 - v n q.2) ^ 2 *
              (L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
            mul_le_mul_of_nonneg_left (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).2 (sq_nonneg _)
        _ = L₃ * ((v n q.1 - v n q.2) ^ 2 *
              stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) := by ring
    have heq_int : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (v n q.1 - v n q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
          ∂(volume.prod volume) =
        ∫ h, stableLikeRadialProfile β d α ψ ‖h‖ * ∫ x, (v n (x + h) - v n x) ^ 2 := by
      have hsymm := integral_prod_symm
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v n q.1 - v n q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) hJ_vn
      rw [hsymm]
      have hshift_eq : (∫ y, ∫ x, (v n x - v n y) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖x - y‖) =
          ∫ y, ∫ h, (v n (y + h) - v n y) ^ 2 * stableLikeRadialProfile β d α ψ ‖h‖ := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have h1 : (fun x ↦ (v n x - v n y) ^ 2 * stableLikeRadialProfile β d α ψ ‖x - y‖) =
            fun x ↦ (fun h ↦ (v n (y + h) - v n y) ^ 2 *
              stableLikeRadialProfile β d α ψ ‖h‖) (x - y) := by
          ext x; dsimp only; rw [add_sub_cancel]
        dsimp only
        rw [h1]
        exact integral_sub_right_eq_self (μ := volume)
          (fun h ↦ (v n (y + h) - v n y) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖h‖) y
      rw [hshift_eq, ← integral_prod_symm _ hshift_vn, integral_prod _ hshift_vn]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
      dsimp only
      rw [integral_mul_const, mul_comm]
    refine hle1.trans_eq ?_
    rw [heq_int, ← integral_const_mul]
  exact squeeze_zero
    (fun n ↦ nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ (v n))
    hform_le hF_lim

private lemma rpow_alpha_le_stableLikeScale (β : ℝ≥0∞) {α R : ℝ}
    (hα_lt : α < 2) (hR : 1 ≤ R) :
    R ^ α ≤ stableLikeScale β α R := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  by_cases hβ : β = 0
  · subst hβ
    rw [stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hR_pos]
  · rcases eq_or_lt_of_le hR with rfl | hR1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨zero_lt_one, le_rfl⟩]
    · rw [stableLikeScale_of_one_lt β α hR1,
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le hR hα_lt.le

/-- Spatial cutoff convergence in $L^2(\mathbb{R}^d)$ and the nonlocal Euclidean jump Dirichlet
form: multiplying $u \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$ by
$\chi_n = \mathrm{ballCutoff}(0, 4(n+1))$ yields compactly supported functions in
$L^2 \cap L^1 \cap \mathcal{F}(\mathbb{R}^d)$ converging to $u$ in both $L^2$ and
$\mathcal{E}_{\mathbb{R}^d}$. -/
theorem tendsto_dirichletForm_ballCutoff_mul_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_L2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    let χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n ↦ ballCutoff 0 (4 * ((n : ℝ) + 1))
    (∀ n, MemLp (fun x ↦ χ n x * u x) 2 volume ∧
        Integrable (fun x ↦ χ n x * u x) volume ∧
        (fun x ↦ χ n x * u x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
        ∀ x, 2 * ((n : ℝ) + 1) ≤ ‖x‖ → χ n x * u x = 0) ∧
      Tendsto (fun n : ℕ ↦ ∫ x, (χ n x * u x - u x) ^ 2) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ χ n x * u x - u x) (fun x ↦ χ n x * u x - u x)) atTop (nhds 0) := by
  intro χ
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hψ := hadm.hasTemperingProfile
  have hL₃_pos : 0 < L₃ := hκ.L₃_pos
  obtain ⟨C₀, hC₀_pos, hmin_bound⟩ := exists_integral_min_sq_mul_radialProfile_le hadm
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_ge1 : ∀ n, 1 ≤ R n := fun n ↦ by
    dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_pos : ∀ n, 0 < R n := fun n ↦ lt_of_lt_of_le zero_lt_one (hR_ge1 n)
  have hχ_lip : ∀ n, LipschitzWith (Real.toNNReal (4 / (4 * R n))) (χ n) :=
    fun n ↦ lipschitzWith_ballCutoff 0 (by positivity)
  have hχ_meas : ∀ n, Measurable (χ n) := fun n ↦ (hχ_lip n).continuous.measurable
  have hχ_nn : ∀ n x, 0 ≤ χ n x := fun n x ↦ ballCutoff_nonneg 0 (4 * R n) x
  have hχ_le1 : ∀ n x, χ n x ≤ 1 := fun n x ↦ ballCutoff_le_one 0 (4 * R n) x
  have hχ_one : ∀ n x, ‖x‖ ≤ R n → χ n x = 1 := fun n x hx ↦
    ballCutoff_eq_one_of_le 0 (by positivity)
      (by simpa only [sub_zero] using (by linarith : ‖x‖ ≤ (4 * R n) / 4))
  have hχ_zero : ∀ n x, 2 * R n ≤ ‖x‖ → χ n x = 0 := fun n x hx ↦
    ballCutoff_eq_zero_of_ge 0 (by positivity)
      (by simpa only [sub_zero] using (by linarith : (4 * R n) / 2 ≤ ‖x‖))
  have hu_sq_int : Integrable (fun x ↦ (u x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_L2.aestronglyMeasurable).mp hu_L2
  have hE_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using hu_dom.2
  have hj_m : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖z‖) :=
    (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
  let η : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ 1 - χ n x
  let w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ η n x * u x
  have hη_meas : ∀ n, Measurable (η n) := fun n ↦ measurable_const.sub (hχ_meas n)
  have hη_nn : ∀ n x, 0 ≤ η n x := fun n x ↦ sub_nonneg.mpr (hχ_le1 n x)
  have hη_le1 : ∀ n x, η n x ≤ 1 := fun n x ↦ sub_le_self 1 (hχ_nn n x)
  have hη_diff_sq : ∀ n x y, (η n x - η n y) ^ 2 ≤ min ((‖x - y‖ / R n) ^ 2) 1 := by
    intro n x y
    have h1 : |η n x - η n y| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hη_nn n x, hη_le1 n x, hη_nn n y, hη_le1 n y]
    have h2 : |η n x - η n y| ≤ ‖x - y‖ / R n := by
      have hlip := (hχ_lip n).dist_le_mul x y
      simp only [dist_eq_norm, Real.norm_eq_abs,
        Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 4 / (4 * R n))] at hlip
      have heq : |η n x - η n y| = |χ n x - χ n y| := by
        dsimp only [η]; rw [show 1 - χ n x - (1 - χ n y) = -(χ n x - χ n y) by ring, abs_neg]
      rw [heq]
      refine hlip.trans_eq ?_
      have hRne : R n ≠ 0 := (hR_pos n).ne'
      field_simp [hRne]
    rw [le_min_iff]
    constructor
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    · rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (one_pow 2)
  have hterm2_int : ∀ n, Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (2 * L₃) * (min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2))
      (volume.prod volume) := by
    intro n
    have hmin_n := (hmin_bound (R n) (hR_pos n)).1
    have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2) :=
      (((((continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)).div_const _
        |>.pow_const 2).min measurable_const).mul
        (hj_m.comp (measurable_fst.sub measurable_snd))).mul
        ((hu_dom.1.comp measurable_snd).pow_const 2))
    refine Integrable.const_mul ?_ (2 * L₃)
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · exact (hmin_n.comp_sub_right y).mul_const ((u y) ^ 2)
    · refine (hu_sq_int.const_mul (∫ z : EuclideanSpace ℝ (Fin d), min ((‖z‖ / R n) ^ 2) 1 *
          stableLikeRadialProfile β d α ψ ‖z‖)).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hrew : (fun x ↦ ‖min ((‖x - y‖ / R n) ^ 2) 1 *
          stableLikeRadialProfile β d α ψ ‖x - y‖ * (u y) ^ 2‖) =
          fun x ↦ (fun z ↦ min ((‖z‖ / R n) ^ 2) 1 *
            stableLikeRadialProfile β d α ψ ‖z‖) (x - y) * (u y) ^ 2 := by
        ext x
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
          (le_min (sq_nonneg _) zero_le_one) (stableLikeRadialProfile_nonneg d α hψ _))
          (sq_nonneg _))]
      rw [hrew, integral_mul_const]
      congr 1
      exact (integral_sub_right_eq_self (μ := volume)
        (fun z ↦ min ((‖z‖ / R n) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖) y).symm
  have hterm1_int : ∀ n, Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (η n q.1) ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2))
      (volume.prod volume) := by
    intro n
    have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (η n q.1) ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)) :=
      (measurable_const.mul (((hη_meas n).comp measurable_fst).pow_const 2)).mul
        ((((hu_dom.1.comp measurable_fst).sub (hu_dom.1.comp measurable_snd)).pow_const 2).mul
          (measurable_uncurry_stableLikeJumpKernel hψ hκ_has))
    refine (hE_int.const_mul 2).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) hJ_nn))]
    have hη_sq : (η n q.1) ^ 2 ≤ 1 := by
      nlinarith [hη_nn n q.1, hη_le1 n q.1]
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη_sq (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg (sq_nonneg (u q.1 - u q.2)) hJ_nn)
    simpa [mul_assoc] using hstep
  have hpt_bound : ∀ n (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      (w n q.1 - w n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
        2 * (η n q.1) ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) +
          (2 * L₃) * (min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2) := by
    intro n q
    have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
    have hsplit : (w n q.1 - w n q.2) ^ 2 ≤
        2 * (η n q.1) ^ 2 * (u q.1 - u q.2) ^ 2 +
          2 * (η n q.1 - η n q.2) ^ 2 * (u q.2) ^ 2 := by
      dsimp only [w]
      have hid : η n q.1 * u q.1 - η n q.2 * u q.2 =
          η n q.1 * (u q.1 - u q.2) + (η n q.1 - η n q.2) * u q.2 := by ring
      rw [hid]
      nlinarith [sq_nonneg (η n q.1 * (u q.1 - u q.2) - (η n q.1 - η n q.2) * u q.2)]
    have h2 : 2 * (η n q.1 - η n q.2) ^ 2 * (u q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
        (2 * L₃) * (min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2) := by
      have hJ_ub := (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).2
      have hd_le := hη_diff_sq n q.1 q.2
      calc 2 * (η n q.1 - η n q.2) ^ 2 * (u q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2
          ≤ 2 * min ((‖q.1 - q.2‖ / R n) ^ 2) 1 * (u q.2) ^ 2 *
              (L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) := by
            have ha := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd_le (by norm_num : (0 : ℝ) ≤ 2))
              (sq_nonneg (u q.2))
            exact mul_le_mul ha hJ_ub hJ_nn
              (mul_nonneg (mul_nonneg (by norm_num) (le_min (sq_nonneg _) zero_le_one))
                (sq_nonneg _))
        _ = (2 * L₃) * (min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
              stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2) := by ring
    calc (w n q.1 - w n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ≤ (2 * (η n q.1) ^ 2 * (u q.1 - u q.2) ^ 2 +
            2 * (η n q.1 - η n q.2) ^ 2 * (u q.2) ^ 2) *
            stableLikeJumpKernel β α ψ κ q.1 q.2 :=
          mul_le_mul_of_nonneg_right hsplit hJ_nn
      _ = 2 * (η n q.1) ^ 2 *
            ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) +
            2 * (η n q.1 - η n q.2) ^ 2 * (u q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 := by ring
      _ ≤ 2 * (η n q.1) ^ 2 *
            ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) +
            (2 * L₃) * (min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
              stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2) :=
          add_le_add_right h2 _
  have hw_dom : ∀ n, w n ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
    intro n
    refine ⟨(hη_meas n).mul hu_dom.1, ?_⟩
    rw [univ_prod_univ, integrableOn_univ]
    have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (w n q.1 - w n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
      (((((hη_meas n).mul hu_dom.1).comp measurable_fst).sub
        (((hη_meas n).mul hu_dom.1).comp measurable_snd)).pow_const 2).mul
        (measurable_uncurry_stableLikeJumpKernel hψ hκ_has)
    refine ((hterm1_int n).add (hterm2_int n)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ_nn)]
    simpa only [Pi.add_apply] using hpt_bound n q
  refine ⟨fun n ↦ ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hsm : AEStronglyMeasurable (fun x ↦ χ n x * u x) volume :=
      (hχ_meas n).aestronglyMeasurable.mul hu_L2.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hsm).mpr ?_
    refine hu_sq_int.mono' (hsm.pow 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have h1 : (χ n x) ^ 2 ≤ 1 := by nlinarith [hχ_nn n x, hχ_le1 n x]
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (one_mul _)
  · have hsm : AEStronglyMeasurable (fun x ↦ χ n x * u x) volume :=
      (hχ_meas n).aestronglyMeasurable.mul hu_L2.aestronglyMeasurable
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * R n)
    have hB_int : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    refine (hB_int.add hu_sq_int).mono' hsm (ae_of_all _ fun x ↦ ?_)
    by_cases hx : ‖x‖ ≤ 2 * R n
    · have hmem : x ∈ B := by rw [Metric.mem_closedBall, dist_zero_right]; exact hx
      rw [Pi.add_apply, indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hχ_nn n x)]
      have h1 : χ n x * |u x| ≤ |u x| :=
        (mul_le_mul_of_nonneg_right (hχ_le1 n x) (abs_nonneg _)).trans_eq (one_mul _)
      have h2 : |u x| ≤ 1 + (u x) ^ 2 := by
        nlinarith [sq_nonneg (|u x| - 1), sq_abs (u x)]
      exact h1.trans h2
    · push Not at hx
      rw [hχ_zero n x hx.le, zero_mul, norm_zero, Pi.add_apply]
      exact add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x) (sq_nonneg _)
  · have heq : (fun x ↦ χ n x * u x) = fun x ↦ u x - w n x := by
      ext x; dsimp only [w, η]; ring
    rw [heq]
    exact mem_aronsonDirichletDom_sub hψ hκ_has hu_dom (hw_dom n)
  · intro x hx
    rw [hχ_zero n x hx, zero_mul]
  · have hsm : ∀ n, AEStronglyMeasurable (fun x ↦ (χ n x * u x - u x) ^ 2) volume := fun n ↦
      (((hχ_meas n).aestronglyMeasurable.mul hu_L2.aestronglyMeasurable).sub
        hu_L2.aestronglyMeasurable).pow 2
    have hdom : ∀ n, ∀ᵐ x, ‖(χ n x * u x - u x) ^ 2‖ ≤ (u x) ^ 2 := fun n ↦
      ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have heq : (χ n x * u x - u x) ^ 2 = (η n x) ^ 2 * (u x) ^ 2 := by
          dsimp only [η]; ring
        rw [heq]
        have h1 : (η n x) ^ 2 ≤ 1 := by nlinarith [hη_nn n x, hη_le1 n x]
        exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (one_mul _)
    have hpt : ∀ᵐ x, Tendsto (fun n ↦ (χ n x * u x - u x) ^ 2) atTop (nhds 0) :=
      ae_of_all _ fun x ↦
        tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun n hn ↦ by
          have hx : ‖x‖ ≤ R n := by
            dsimp only [R]
            have h1 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith [Nat.le_ceil ‖x‖]
          rw [hχ_one n x hx]; ring
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ (u x) ^ 2) hsm
      hu_sq_int hdom hpt
  · have hterm1_lim : Tendsto
        (fun n ↦ ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          2 * (η n q.1) ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
            ∂(volume.prod volume))
        atTop (nhds 0) := by
      have hpt : ∀ᵐ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
            ∂(volume.prod volume),
          Tendsto (fun n ↦ 2 * (η n q.1) ^ 2 *
            ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)) atTop (nhds 0) :=
        ae_of_all _ fun q ↦
          tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖q.1‖) fun n hn ↦ by
            have hx : ‖q.1‖ ≤ R n := by
              dsimp only [R]
              have h1 : (Nat.ceil ‖q.1‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              linarith [Nat.le_ceil ‖q.1‖]
            dsimp only [η]; rw [hχ_one n q.1 hx]; ring
      have hdom : ∀ n, ∀ᵐ q ∂(volume.prod volume),
          ‖2 * (η n q.1) ^ 2 *
              ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)‖ ≤
            2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
        fun n ↦ ae_of_all _ fun q ↦ by
          have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) hJ_nn))]
          have h1 : (η n q.1) ^ 2 ≤ 1 := by nlinarith [hη_nn n q.1, hη_le1 n q.1]
          have hstep := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
            (mul_nonneg (sq_nonneg (u q.1 - u q.2)) hJ_nn)
          simpa only [mul_assoc, one_mul] using hstep
      have hlim := tendsto_integral_of_dominated_convergence
        (fun q ↦ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2))
        (fun n ↦ (hterm1_int n).aestronglyMeasurable) (hE_int.const_mul 2) hdom hpt
      simpa only [integral_zero] using hlim
    have hterm2_lim : Tendsto
        (fun n ↦ ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (2 * L₃) * (min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2)
            ∂(volume.prod volume)) atTop (nhds 0) := by
      have hub : ∀ n, ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (2 * L₃) * (min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2)
            ∂(volume.prod volume) ≤
          (2 * L₃ * (∫ y, (u y) ^ 2) * C₀) * ((R n) ^ α)⁻¹ := by
        intro n
        have hbase : Integrable
            (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
                stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2)
            (volume.prod volume) := by
          have h := (hterm2_int n).const_mul (2 * L₃)⁻¹
          refine h.congr (ae_of_all _ fun q ↦ ?_)
          dsimp only; field_simp [hL₃_pos.ne']
        rw [integral_const_mul]
        have hsymm := integral_prod_symm
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
              stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2) hbase
        rw [hsymm]
        have heq : (∫ y, ∫ x, min ((‖x - y‖ / R n) ^ 2) 1 *
            stableLikeRadialProfile β d α ψ ‖x - y‖ * (u y) ^ 2) =
            (∫ y, (u y) ^ 2) * (∫ z : EuclideanSpace ℝ (Fin d), min ((‖z‖ / R n) ^ 2) 1 *
              stableLikeRadialProfile β d α ψ ‖z‖) := by
          have h1 : (fun y ↦ ∫ x, min ((‖x - y‖ / R n) ^ 2) 1 *
              stableLikeRadialProfile β d α ψ ‖x - y‖ * (u y) ^ 2) =
              fun y ↦ (u y) ^ 2 * (∫ z : EuclideanSpace ℝ (Fin d), min ((‖z‖ / R n) ^ 2) 1 *
                stableLikeRadialProfile β d α ψ ‖z‖) := by
            ext y
            rw [integral_mul_const, mul_comm]
            congr 1
            exact (integral_sub_right_eq_self (μ := volume)
              (fun z : EuclideanSpace ℝ (Fin d) ↦ min ((‖z‖ / R n) ^ 2) 1 *
                stableLikeRadialProfile β d α ψ ‖z‖) y)
          rw [h1, integral_mul_const]
        rw [heq]
        have hmin_le := (hmin_bound (R n) (hR_pos n)).2
        have hscale_le : C₀ / stableLikeScale β α (R n) ≤ C₀ * ((R n) ^ α)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (Real.rpow_pos_of_pos (hR_pos n) α)
              (rpow_alpha_le_stableLikeScale β hadm.alpha_lt_two (hR_ge1 n)))
            hC₀_pos.le
        have hcoeff_nn : 0 ≤ 2 * L₃ * ∫ y, (u y) ^ 2 :=
          mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
        calc (2 * L₃) * ((∫ y, (u y) ^ 2) *
              ∫ z : EuclideanSpace ℝ (Fin d), min ((‖z‖ / R n) ^ 2) 1 *
                stableLikeRadialProfile β d α ψ ‖z‖)
            = (2 * L₃ * ∫ y, (u y) ^ 2) *
                ∫ z : EuclideanSpace ℝ (Fin d), min ((‖z‖ / R n) ^ 2) 1 *
                  stableLikeRadialProfile β d α ψ ‖z‖ := by ring
          _ ≤ (2 * L₃ * ∫ y, (u y) ^ 2) * (C₀ * ((R n) ^ α)⁻¹) :=
              mul_le_mul_of_nonneg_left (hmin_le.trans hscale_le) hcoeff_nn
          _ = (2 * L₃ * (∫ y, (u y) ^ 2) * C₀) * ((R n) ^ α)⁻¹ := by ring
      have hrhs_lim : Tendsto
          (fun n : ℕ ↦ (2 * L₃ * (∫ y, (u y) ^ 2) * C₀) * ((R n) ^ α)⁻¹)
          atTop (nhds 0) := by
        have hR_lim : Tendsto R atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have hrpow_lim : Tendsto (fun n : ℕ ↦ (R n) ^ α) atTop atTop :=
          (tendsto_rpow_atTop hadm.alpha_pos).comp hR_lim
        have hinv_lim : Tendsto (fun n : ℕ ↦ ((R n) ^ α)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp hrpow_lim
        simpa only [mul_zero] using hinv_lim.const_mul (2 * L₃ * (∫ y, (u y) ^ 2) * C₀)
      refine squeeze_zero (fun n ↦ integral_nonneg fun q ↦ ?_) hub hrhs_lim
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
        (le_min (sq_nonneg _) zero_le_one) (stableLikeRadialProfile_nonneg d α hψ _))
        (sq_nonneg _))
    have hform_le : ∀ n, nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ χ n x * u x - u x) (fun x ↦ χ n x * u x - u x) ≤
        (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          2 * (η n q.1) ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
            ∂(volume.prod volume)) +
        (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (2 * L₃) * (min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2)
            ∂(volume.prod volume)) := by
      intro n
      have hneg : (fun x ↦ χ n x * u x - u x) = fun x ↦ -w n x := by
        ext x; dsimp only [w, η]; ring
      rw [hneg, nonlocalEuclideanDirichletForm_self_eq_integral_prod
        (mem_aronsonDirichletDom_neg (hw_dom n)), univ_prod_univ, setIntegral_univ]
      have hneg_int : Integrable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (-w n q.1 - -w n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
          (volume.prod volume) := by
        simpa only [univ_prod_univ, integrableOn_univ] using
          (mem_aronsonDirichletDom_neg (hw_dom n)).2
      have hsum_int : Integrable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            2 * (η n q.1) ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) +
              (2 * L₃) * (min ((‖q.1 - q.2‖ / R n) ^ 2) 1 *
                stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ * (u q.2) ^ 2))
          (volume.prod volume) := (hterm1_int n).add (hterm2_int n)
      have hmono := integral_mono hneg_int hsum_int fun q ↦ by
        have hsq_eq : (-w n q.1 - -w n q.2) ^ 2 = (w n q.1 - w n q.2) ^ 2 := by ring
        rw [hsq_eq]
        exact hpt_bound n q
      exact hmono.trans_eq (integral_add (hterm1_int n) (hterm2_int n))
    exact squeeze_zero
      (fun n ↦ nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ _)
      hform_le (by simpa using hterm1_lim.add hterm2_lim)

/-- Density of compactly supported Lipschitz functions in
$L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$ with respect to the combined norm
$\|v - u\|_{L^2}^2 + \mathcal{E}_{\mathbb{R}^d}(v - u, v - u)$. -/
theorem exists_lipschitzWith_hasCompactSupport_L2_and_dirichletForm_lt
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_L2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℝ≥0) (v : EuclideanSpace ℝ (Fin d) → ℝ),
      HasCompactSupport v ∧ LipschitzWith K v ∧
        ∫ x, (v x - u x) ^ 2 < δ ∧
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ v x - u x) (fun x ↦ v x - u x) < δ := by
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hψ := hadm.hasTemperingProfile
  have hcut := tendsto_dirichletForm_ballCutoff_mul_sub hadm hu_L2 hu_dom
  rcases hcut with ⟨hcut_prop, hcut_L2, hcut_E⟩
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hcut_L2) (δ / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hcut_E) (δ / 4) (by positivity)
  let N := max N₁ N₂
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ballCutoff 0 (4 * ((N : ℝ) + 1)) x * u x
  obtain ⟨hw_L2, hw_L1, hw_dom, hw_zero⟩ := hcut_prop N
  have hw_L2_err : ∫ x, (w x - u x) ^ 2 < δ / 4 := by
    have h1 := hN₁ N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    exact h1
  have hw_E_err : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ w x - u x) (fun x ↦ w x - u x) < δ / 4 := by
    have h1 := hN₂ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ _)] at h1
    exact h1
  have hm_L2_lim : Tendsto (fun m : ℕ ↦ ∫ x, (mollify (1 / ((m : ℝ) + 1)) w x - w x) ^ 2)
      atTop (nhds 0) := by
    have hε_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1))
        atTop (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun m ↦ mem_Ioi.mpr (by positivity))
      have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [one_div] using h1
    exact (tendsto_integral_sq_mollify_sub hw_L2).comp hε_lim
  have hm_E_lim := tendsto_dirichletForm_mollify_sub hadm hw_L2 hw_L1 hw_dom
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hm_L2_lim) (δ / 4) (by positivity)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hm_E_lim) (δ / 4) (by positivity)
  let M := max M₁ M₂
  let ε : ℝ := 1 / ((M : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  let v : EuclideanSpace ℝ (Fin d) → ℝ := mollify ε w
  have hv_supp : HasCompactSupport v :=
    hasCompactSupport_mollify_of_support_subset (R := 2 * ((N : ℝ) + 1)) hε_pos
      (fun x hx ↦ hw_zero x hx.le)
  have hv_lip := lipschitzWith_mollify_of_integrable hε_pos hw_L1
  have hv_L2 : MemLp v 2 volume := (memLp_two_mollify_and_integral_sq_le hε_pos hw_L2).1
  have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hv_supp hv_lip
  have hvw_L2_err : ∫ x, (v x - w x) ^ 2 < δ / 4 := by
    have h1 := hM₁ M (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    exact h1
  have hvw_E_err : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ v x - w x) (fun x ↦ v x - w x) < δ / 4 := by
    have h1 := hM₂ M (le_max_right _ _)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ _)] at h1
    exact h1
  refine ⟨_, v, hv_supp, hv_lip, ?_, ?_⟩
  · have h1_int : Integrable (fun x ↦ (v x - w x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (hv_L2.sub hw_L2).aestronglyMeasurable).mp (hv_L2.sub hw_L2)
    have h2_int : Integrable (fun x ↦ (w x - u x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (hw_L2.sub hu_L2).aestronglyMeasurable).mp (hw_L2.sub hu_L2)
    have h3_int : Integrable (fun x ↦ (v x - u x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (hv_L2.sub hu_L2).aestronglyMeasurable).mp (hv_L2.sub hu_L2)
    have h12_int : Integrable (fun x ↦ (v x - w x) ^ 2 + (w x - u x) ^ 2) volume :=
      h1_int.add h2_int
    have hstep := integral_mono h3_int (h12_int.const_mul 2) fun x ↦ by
      nlinarith [sq_nonneg ((v x - w x) - (w x - u x))]
    rw [integral_const_mul, integral_add h1_int h2_int] at hstep
    linarith
  · have hvw_dom := mem_aronsonDirichletDom_sub hψ hκ_has hv_dom hw_dom
    have hwu_dom := mem_aronsonDirichletDom_sub hψ hκ_has hw_dom hu_dom
    have htri := sqrt_nonlocalEuclideanDirichletForm_add_le hψ hκ_has hvw_dom hwu_dom
    have heq_fn : (fun x ↦ (v x - w x) + (w x - u x)) = fun x ↦ v x - u x := by ext x; ring
    rw [heq_fn] at htri
    have hnn := nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ
      (fun x ↦ v x - u x)
    have h1nn := nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ
      (fun x ↦ v x - w x)
    have h2nn := nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ
      (fun x ↦ w x - u x)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
    rw [Real.sq_sqrt hnn] at hsq
    have h2 : (Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ v x - w x) (fun x ↦ v x - w x)) +
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ w x - u x) (fun x ↦ w x - u x))) ^ 2 ≤
        2 * (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ v x - w x) (fun x ↦ v x - w x) +
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ w x - u x) (fun x ↦ w x - u x)) := by
      have h3 := sq_nonneg (Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ v x - w x) (fun x ↦ v x - w x)) -
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ w x - u x) (fun x ↦ w x - u x)))
      nlinarith [Real.sq_sqrt h1nn, Real.sq_sqrt h2nn]
    linarith

end JumpFormDensity

end ProbabilityTheory
