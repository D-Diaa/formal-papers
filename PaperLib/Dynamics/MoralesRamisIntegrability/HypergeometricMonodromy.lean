module

public import PaperLib.Dynamics.MoralesRamisIntegrability.LinearOdeMonodromy
public import PaperLib.Dynamics.MoralesRamisIntegrability.Sl2Kimura
public import PaperLib.Dynamics.MoralesRamisIntegrability.KimuraTable
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Hypergeometric Monodromy of Yoshida's Normal Variational Equation

This module computes the exact monodromy traces and determinants of Yoshida's hypergeometric
first-order matrix ODE on $\mathbb{C} \setminus \{0, 1\}$, normalizes the generating monodromy
matrices into $\mathrm{SL}_2(\mathbb{C})$ on the finite-index lifting subgroup
`Dynamics.liftingSubgroup`, and reduces virtual abelianness of the lifted hypergeometric monodromy
to membership in `Dynamics.InMoralesRamisTable` via `Dynamics.kimura_of_sl2_virtuallyAbelian`.

## Main declarations

- `Dynamics.yoshidaMatrix`: the $2 \times 2$ Fuchsian connection matrix of Yoshida's hypergeometric
  equation on $\mathbb{C} \setminus \{0, 1\}$.
- `Dynamics.baseLoop0`, `Dynamics.baseLoop1`: standard generating loops at $z_* = 1/2$ encircling
  $0$ and $1$.
- `Dynamics.yoshidaMonodromy0`, `Dynamics.yoshidaMonodromy1`, `Dynamics.yoshidaMonodromyHom`:
  the fundamental-group monodromy representation into $\mathrm{GL}_2(\mathbb{C})$.
- `Dynamics.liftingHom`, `Dynamics.liftingSubgroup`: the finite-index kernel subgroup of $F_2$
  on which both the $\mathrm{SL}_2(\mathbb{C})$ scalar multipliers and the Darboux curve sheet
  lifts trivialize.
- `Dynamics.inMoralesRamisTable_of_yoshidaMonodromy_virtuallyAbelian`: virtual abelianness of the
  image of `Dynamics.liftingSubgroup` under `Dynamics.yoshidaMonodromyHom` forces
  `Dynamics.InMoralesRamisTable k lam` for all $k \notin \{0, 2, -2\}$.
-/

@[expose] public section

namespace Dynamics

open scoped Topology
open Set Filter Complex

section YoshidaSystemDefs

/-- The $2 \times 2$ first-order Fuchsian connection matrix of Yoshida's hypergeometric equation
$z(1 - z) y'' + ((1 - 1/k) - (3/2 - 1/k) z) y' + (\lambda / (2k)) y = 0$ on
$\mathbb{C} \setminus \{0, 1\}$. -/
noncomputable def yoshidaMatrix (k : ℤ) (lam z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1;
    -lam / (2 * (k : ℂ) * z * (1 - z)),
    -((1 - 1 / (k : ℂ)) - (3 / 2 - 1 / (k : ℂ)) * z) / (z * (1 - z))]

@[simp]
lemma yoshidaMatrix_00 (k : ℤ) (lam z : ℂ) : yoshidaMatrix k lam z 0 0 = 0 := rfl

@[simp]
lemma yoshidaMatrix_01 (k : ℤ) (lam z : ℂ) : yoshidaMatrix k lam z 0 1 = 1 := rfl

@[simp]
lemma yoshidaMatrix_10 (k : ℤ) (lam z : ℂ) :
    yoshidaMatrix k lam z 1 0 = -lam / (2 * (k : ℂ) * z * (1 - z)) := rfl

@[simp]
lemma yoshidaMatrix_11 (k : ℤ) (lam z : ℂ) :
    yoshidaMatrix k lam z 1 1 =
      -((1 - 1 / (k : ℂ)) - (3 / 2 - 1 / (k : ℂ)) * z) / (z * (1 - z)) := rfl

/-- Standard basepoint loop around $0$ based at $z_* = 1/2$:
$\gamma_0(t) = \frac{1}{2} e^{2\pi i t}$. -/
noncomputable def baseLoop0 (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))

/-- Time derivative of `baseLoop0`. -/
noncomputable def baseLoop0Deriv (t : ℝ) : ℂ :=
  2 * Real.pi * I * baseLoop0 t

/-- Standard basepoint loop around $1$ based at $z_* = 1/2$:
$\gamma_1(t) = 1 - \frac{1}{2} e^{2\pi i t}$. -/
noncomputable def baseLoop1 (t : ℝ) : ℂ :=
  1 - (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))

/-- Time derivative of `baseLoop1`. -/
noncomputable def baseLoop1Deriv (t : ℝ) : ℂ :=
  2 * Real.pi * I * (baseLoop1 t - 1)

@[simp]
lemma baseLoop0_zero : baseLoop0 0 = 1 / 2 := by
  simp [baseLoop0]

@[simp]
lemma baseLoop0_one : baseLoop0 1 = 1 / 2 := by
  simp [baseLoop0, Complex.exp_two_pi_mul_I]

@[simp]
lemma baseLoop1_zero : baseLoop1 0 = 1 / 2 := by
  simp [baseLoop1]; norm_num

@[simp]
lemma baseLoop1_one : baseLoop1 1 = 1 / 2 := by
  simp [baseLoop1, Complex.exp_two_pi_mul_I]; norm_num

/-- Monodromy matrix of Yoshida's hypergeometric system around `baseLoop0`. -/
noncomputable def yoshidaMonodromy0 (k : ℤ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pathMonodromy (yoshidaMatrix k lam) baseLoop0 baseLoop0Deriv 0 1

/-- Monodromy matrix of Yoshida's hypergeometric system around `baseLoop1`. -/
noncomputable def yoshidaMonodromy1 (k : ℤ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pathMonodromy (yoshidaMatrix k lam) baseLoop1 baseLoop1Deriv 0 1

/-- Finite-abelian quotient homomorphism on $F_2$ tracking winding numbers modulo
$(2|k|, 4)$. -/
def liftingHom (k : ℤ) :
    FreeGroup (Fin 2) →* Multiplicative (ZMod (2 * k.natAbs)) × Multiplicative (ZMod 4) :=
  FreeGroup.lift fun i ↦
    if i = 0 then (Multiplicative.ofAdd (1 : ZMod (2 * k.natAbs)), 1)
    else (1, Multiplicative.ofAdd (1 : ZMod 4))

@[simp]
lemma liftingHom_of_zero (k : ℤ) :
    liftingHom k (FreeGroup.of 0) = (Multiplicative.ofAdd (1 : ZMod (2 * k.natAbs)), 1) := by
  simp [liftingHom]

@[simp]
lemma liftingHom_of_one (k : ℤ) :
    liftingHom k (FreeGroup.of 1) = (1, Multiplicative.ofAdd (1 : ZMod 4)) := by
  simp [liftingHom]

/-- Finite-index normal subgroup of $F_2$ whose words have $0$-winding divisible by $2|k|$ and
$1$-winding divisible by $4$. -/
def liftingSubgroup (k : ℤ) : Subgroup (FreeGroup (Fin 2)) :=
  (liftingHom k).ker

private lemma finite_zmod_prod (m : ℕ) [NeZero m] :
    Finite (Multiplicative (ZMod m) × Multiplicative (ZMod 4)) :=
  inferInstance

lemma finite_quotient_liftingSubgroup {k : ℤ} (hk : k ≠ 0) :
    Finite (FreeGroup (Fin 2) ⧸ liftingSubgroup k) := by
  have hne : 2 * k.natAbs ≠ 0 := by omega
  have hfinProd := @finite_zmod_prod (2 * k.natAbs) ⟨hne⟩
  exact @Finite.of_injective _ _ hfinProd (QuotientGroup.kerLift (liftingHom k))
    (QuotientGroup.kerLift_injective (liftingHom k))

end YoshidaSystemDefs

section AnalyticityAndLoops

private def punctPlane : Set ℂ := {z : ℂ | z ≠ 0 ∧ z ≠ 1}

private lemma isOpen_punctPlane : IsOpen punctPlane :=
  isOpen_ne.inter (isOpen_ne (x := (1 : ℂ)))

private lemma analyticOnNhd_yoshidaMatrix {k : ℤ} (hk : k ≠ 0) (lam : ℂ) :
    ∀ i j : Fin 2, AnalyticOnNhd ℂ (fun z ↦ yoshidaMatrix k lam z i j) punctPlane := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  intro i j z hz
  have hz0 : z ≠ 0 := hz.1
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.symm
  fin_cases i <;> fin_cases j
  · exact analyticAt_const
  · exact analyticAt_const
  · have hden : 2 * (k : ℂ) * z * (1 - z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hkc) hz0) hz1
    exact analyticAt_const.div
      ((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)) hden
  · exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).neg.div
      (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)) (mul_ne_zero hz0 hz1)

private lemma norm_two_complex : ‖(2 : ℂ)‖ = 2 := by norm_num

private lemma norm_two_pi_I : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_two_complex,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

private lemma hasDerivAt_cexp_real {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u ↦ Complex.exp (g u)) (g' * Complex.exp (g t)) t := by
  have h1 := ((Complex.hasDerivAt_exp (g t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hg
  have heq :
      (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (g t))).restrictScalars ℝ g' =
        g' * Complex.exp (g t) := smul_eq_mul g' _
  rwa [heq] at h1

private lemma hasDerivAt_exp_twoPiI (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (2 * Real.pi * I * (u : ℂ)))
      (2 * Real.pi * I * Complex.exp (2 * Real.pi * I * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (2 * Real.pi * I) * (u : ℂ)) (2 * Real.pi * I) t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul (2 * Real.pi * I)
  exact hasDerivAt_cexp_real h1

private lemma norm_exp_twoPiI (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * I * (t : ℂ))‖ = 1 := by
  have harg : 2 * Real.pi * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma continuous_exp_twoPiI :
    Continuous (fun t : ℝ ↦ Complex.exp (2 * Real.pi * I * (t : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma exp_twoPiI_ne_zero (t : ℝ) :
    Complex.exp (2 * Real.pi * I * (t : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma hasDerivAt_circle (a c : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a + c * Complex.exp (2 * Real.pi * I * (u : ℂ)))
      (2 * Real.pi * I * (c * Complex.exp (2 * Real.pi * I * (t : ℂ)))) t := by
  have h := ((hasDerivAt_exp_twoPiI t).const_mul c).const_add a
  convert h using 1
  ring

private lemma baseLoop0_mem_punctPlane (t : ℝ) : baseLoop0 t ∈ punctPlane := by
  have hnorm : ‖baseLoop0 t‖ = 1 / 2 := by
    simp [baseLoop0, norm_exp_twoPiI]
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [h0, norm_zero] at hnorm; norm_num at hnorm
  · rw [h1, norm_one] at hnorm; norm_num at hnorm

private lemma baseLoop1_mem_punctPlane (t : ℝ) : baseLoop1 t ∈ punctPlane := by
  have hnorm : ‖baseLoop1 t - 1‖ = 1 / 2 := by
    have hsub : baseLoop1 t - 1 = -(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ)) := by
      simp [baseLoop1]
    rw [hsub, norm_mul, norm_exp_twoPiI, mul_one, norm_neg]
    norm_num
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [h0, zero_sub, norm_neg, norm_one] at hnorm; norm_num at hnorm
  · rw [h1, sub_self, norm_zero] at hnorm; norm_num at hnorm

private lemma hasDerivAt_baseLoop0 (t : ℝ) :
    HasDerivAt baseLoop0 (baseLoop0Deriv t) t := by
  have h := hasDerivAt_circle 0 (1 / 2 : ℂ) t
  have hfun : (fun u : ℝ ↦ (0 : ℂ) + (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (u : ℂ))) =
      baseLoop0 := by
    ext u; simp [baseLoop0]
  have hd : 2 * Real.pi * I * ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))) =
      baseLoop0Deriv t := by
    simp [baseLoop0, baseLoop0Deriv]
  rwa [hfun, hd] at h

private lemma hasDerivAt_baseLoop1 (t : ℝ) :
    HasDerivAt baseLoop1 (baseLoop1Deriv t) t := by
  have h := hasDerivAt_circle 1 (-(1 / 2 : ℂ)) t
  have hfun : (fun u : ℝ ↦ (1 : ℂ) + (-(1 / 2 : ℂ)) * Complex.exp (2 * Real.pi * I * (u : ℂ))) =
      baseLoop1 := by
    ext u; simp [baseLoop1, sub_eq_add_neg]
  have hd : 2 * Real.pi * I * (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))) =
      baseLoop1Deriv t := by
    simp [baseLoop1, baseLoop1Deriv]
  rwa [hfun, hd] at h

lemma isUnit_yoshidaMonodromy0 {k : ℤ} (hk : k ≠ 0) (lam : ℂ) :
    IsUnit (yoshidaMonodromy0 k lam) := by
  refine isUnit_fundMat zero_le_one fun i j ↦ ?_
  have hγc : ContinuousOn baseLoop0 (Icc 0 1) :=
    (continuous_const.mul continuous_exp_twoPiI).continuousOn
  have hγ'c : ContinuousOn baseLoop0Deriv (Icc 0 1) :=
    (continuous_const.mul (continuous_const.mul continuous_exp_twoPiI)).continuousOn
  exact hγ'c.mul ((analyticOnNhd_yoshidaMatrix hk lam i j).continuousOn.comp hγc
    fun t _ ↦ baseLoop0_mem_punctPlane t)

lemma isUnit_yoshidaMonodromy1 {k : ℤ} (hk : k ≠ 0) (lam : ℂ) :
    IsUnit (yoshidaMonodromy1 k lam) := by
  refine isUnit_fundMat zero_le_one fun i j ↦ ?_
  have hγc : ContinuousOn baseLoop1 (Icc 0 1) :=
    (continuous_const.sub (continuous_const.mul continuous_exp_twoPiI)).continuousOn
  have hγ'c : ContinuousOn baseLoop1Deriv (Icc 0 1) :=
    (continuous_const.mul
      ((continuous_const.sub (continuous_const.mul continuous_exp_twoPiI)).sub
        continuous_const)).continuousOn
  exact hγ'c.mul ((analyticOnNhd_yoshidaMatrix hk lam i j).continuousOn.comp hγc
    fun t _ ↦ baseLoop1_mem_punctPlane t)

/-- Fundamental-group monodromy homomorphism of Yoshida's hypergeometric system into
$\mathrm{GL}_2(\mathbb{C})$. -/
noncomputable def yoshidaMonodromyHom {k : ℤ} (hk : k ≠ 0) (lam : ℂ) :
    FreeGroup (Fin 2) →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  FreeGroup.lift fun i ↦
    if i = 0 then (isUnit_yoshidaMonodromy0 hk lam).unit
    else (isUnit_yoshidaMonodromy1 hk lam).unit

@[simp]
lemma yoshidaMonodromyHom_of_zero {k : ℤ} (hk : k ≠ 0) (lam : ℂ) :
    ((yoshidaMonodromyHom hk lam (FreeGroup.of 0) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = yoshidaMonodromy0 k lam := by
  simp [yoshidaMonodromyHom]

@[simp]
lemma yoshidaMonodromyHom_of_one {k : ℤ} (hk : k ≠ 0) (lam : ℂ) :
    ((yoshidaMonodromyHom hk lam (FreeGroup.of 1) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = yoshidaMonodromy1 k lam := by
  simp [yoshidaMonodromyHom]

end AnalyticityAndLoops

section FuchsianPerturbation

private lemma trace_det_conj {A C : Matrix (Fin 2) (Fin 2) ℂ} (hC : IsUnit C) :
    (C * A * C⁻¹).trace = A.trace ∧ (C * A * C⁻¹).det = A.det := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hinv_l : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hCdet
  have hinv_r : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hCdet
  constructor
  · rw [Matrix.trace_mul_comm (C * A) C⁻¹, ← Matrix.mul_assoc, hinv_l, Matrix.one_mul]
  · calc
      (C * A * C⁻¹).det = C.det * A.det * C⁻¹.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (C.det * C⁻¹.det) * A.det := by ring
      _ = (C * C⁻¹).det * A.det := by rw [Matrix.det_mul]
      _ = A.det := by rw [hinv_r, Matrix.det_one, one_mul]

private lemma trace_det_eq_of_conj_perturbation {A B : Matrix (Fin 2) (Fin 2) ℂ}
    {M : ℝ} (hM0 : 0 ≤ M) (hBM : ∀ i j, ‖B i j‖ ≤ M)
    (hpert : ∀ ε > 0, ∃ (A' : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit C ∧
      (∀ i j, ContinuousOn (fun t ↦ A' t i j) (Icc 0 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, ‖A' t i j‖ ≤ M) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, ‖A' t i j - B i j‖ ≤ ε) ∧
      fundMat A' 0 1 = C * A * C⁻¹) :
    A.trace = (fundMat (fun _ ↦ B) 0 1).trace ∧
    A.det = (fundMat (fun _ ↦ B) 0 1).det := by
  let F₀ := fundMat (fun _ ↦ B) 0 1
  have hclose : ∀ δ > 0, ‖A.trace - F₀.trace‖ < δ ∧ ‖A.det - F₀.det‖ < δ := by
    intro δ hδ
    let S : ℝ := ‖F₀ 0 0‖ + ‖F₀ 1 1‖ + ‖F₀ 0 1‖ + ‖F₀ 1 0‖ + 4
    have hS : 0 < S := by dsimp [S]; positivity
    let η : ℝ := min (δ / (2 * S)) 1
    have hη_pos : 0 < η := lt_min (by positivity) one_pos
    have hη_le1 : η ≤ 1 := min_le_right _ _
    have hη_S : η * S ≤ δ / 2 := by
      have h1 : η ≤ δ / (2 * S) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hS.le
      have h3 : δ / (2 * S) * S = δ / 2 := by field_simp [hS.ne']
      linarith
    have hcont := gronwallBound_continuous_ε 0 (2 * M) (1 - 0)
    have h0 := gronwallBound_ε0_δ0 (2 * M) (1 - 0)
    have htend : Tendsto (fun x ↦ gronwallBound 0 (2 * M) x (1 - 0)) (𝓝 0) (𝓝 0) := by
      have h1 := hcont.tendsto 0
      rwa [h0] at h1
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.tendsto_nhds_nhds.mp htend η hη_pos
    let ε : ℝ := ρ / (4 * Real.exp (2 * M * (1 - 0)) + 1)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨A', C, hC, hA'_cont, hA'_M, hA'_ε, hconj⟩ := hpert ε hε_pos
    have hdist := fundMat_dist_le (A₂ := fun _ ↦ B) zero_le_one hM0 hε_pos.le hA'_cont
      (fun _ _ ↦ continuousOn_const) hA'_M (fun _ _ i j ↦ hBM i j) hA'_ε
    have hx_lt : dist (2 * ε * Real.exp (2 * M * (1 - 0))) 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      dsimp [ε]
      have hden : 0 < 4 * Real.exp (2 * M * (1 - 0)) + 1 := by positivity
      have hnum : 2 * Real.exp (2 * M * (1 - 0)) < 4 * Real.exp (2 * M * (1 - 0)) + 1 := by
        linarith [Real.exp_pos (2 * M * (1 - 0))]
      calc
        2 * (ρ / (4 * Real.exp (2 * M * (1 - 0)) + 1)) * Real.exp (2 * M * (1 - 0))
            = ρ * (2 * Real.exp (2 * M * (1 - 0)) / (4 * Real.exp (2 * M * (1 - 0)) + 1)) := by
              ring
        _ < ρ * 1 := by gcongr; exact (div_lt_one hden).mpr hnum
        _ = ρ := mul_one ρ
    have hgb_lt : gronwallBound 0 (2 * M) (2 * ε * Real.exp (2 * M * (1 - 0))) (1 - 0) < η := by
      have h1 := hρ hx_lt
      rw [Real.dist_eq, sub_zero] at h1
      exact (le_abs_self _).trans_lt h1
    let X := fundMat A' 0 1
    have hX_lt : ∀ i j, ‖X i j - F₀ i j‖ < η := fun i j ↦ (hdist i j).trans_lt hgb_lt
    have htd := trace_det_conj (A := A) hC
    rw [← hconj] at htd
    constructor
    · rw [← htd.1]
      have hsub : X.trace - F₀.trace = (X 0 0 - F₀ 0 0) + (X 1 1 - F₀ 1 1) := by
        simp [Matrix.trace, Fin.sum_univ_two]; ring
      rw [hsub]
      calc
        ‖(X 0 0 - F₀ 0 0) + (X 1 1 - F₀ 1 1)‖
            ≤ ‖X 0 0 - F₀ 0 0‖ + ‖X 1 1 - F₀ 1 1‖ := norm_add_le _ _
        _ < η + η := add_lt_add (hX_lt 0 0) (hX_lt 1 1)
        _ ≤ η * S := by
              have hS2 : 2 ≤ S := by
                dsimp [S]
                linarith [norm_nonneg (F₀ 0 0), norm_nonneg (F₀ 1 1),
                  norm_nonneg (F₀ 0 1), norm_nonneg (F₀ 1 0)]
              nlinarith
        _ ≤ δ / 2 := hη_S
        _ < δ := half_lt_self hδ
    · rw [← htd.2]
      have hprod_le : ∀ (a b c d : ℂ), ‖a - c‖ < η → ‖b - d‖ < η →
          ‖a * b - c * d‖ ≤ η * (‖c‖ + ‖d‖ + 1) := by
        intro a b c d hac hbd
        have hdecomp : a * b - c * d = (a - c) * (b - d) + (a - c) * d + c * (b - d) := by ring
        rw [hdecomp]
        calc
          ‖(a - c) * (b - d) + (a - c) * d + c * (b - d)‖
              ≤ ‖(a - c) * (b - d) + (a - c) * d‖ + ‖c * (b - d)‖ := norm_add_le _ _
          _ ≤ ‖(a - c) * (b - d)‖ + ‖(a - c) * d‖ + ‖c * (b - d)‖ := by
                gcongr; exact norm_add_le _ _
          _ = ‖a - c‖ * ‖b - d‖ + ‖a - c‖ * ‖d‖ + ‖c‖ * ‖b - d‖ := by
                simp only [norm_mul]
          _ ≤ η * η + η * ‖d‖ + ‖c‖ * η := by
                have h1 : ‖a - c‖ * ‖b - d‖ ≤ η * η :=
                  mul_le_mul hac.le hbd.le (norm_nonneg _) hη_pos.le
                have h2 : ‖a - c‖ * ‖d‖ ≤ η * ‖d‖ :=
                  mul_le_mul_of_nonneg_right hac.le (norm_nonneg _)
                have h3 : ‖c‖ * ‖b - d‖ ≤ ‖c‖ * η :=
                  mul_le_mul_of_nonneg_left hbd.le (norm_nonneg _)
                linarith
          _ ≤ η * (‖c‖ + ‖d‖ + 1) := by nlinarith
      have hdet_sub : X.det - F₀.det =
          (X 0 0 * X 1 1 - F₀ 0 0 * F₀ 1 1) - (X 0 1 * X 1 0 - F₀ 0 1 * F₀ 1 0) := by
        simp [Matrix.det_fin_two]; ring
      rw [hdet_sub]
      calc
        ‖(X 0 0 * X 1 1 - F₀ 0 0 * F₀ 1 1) - (X 0 1 * X 1 0 - F₀ 0 1 * F₀ 1 0)‖
            ≤ ‖X 0 0 * X 1 1 - F₀ 0 0 * F₀ 1 1‖ + ‖X 0 1 * X 1 0 - F₀ 0 1 * F₀ 1 0‖ :=
              norm_sub_le _ _
        _ ≤ η * (‖F₀ 0 0‖ + ‖F₀ 1 1‖ + 1) + η * (‖F₀ 0 1‖ + ‖F₀ 1 0‖ + 1) :=
              add_le_add (hprod_le _ _ _ _ (hX_lt 0 0) (hX_lt 1 1))
                (hprod_le _ _ _ _ (hX_lt 0 1) (hX_lt 1 0))
        _ ≤ η * S := by dsimp [S]; nlinarith
        _ ≤ δ / 2 := hη_S
        _ < δ := half_lt_self hδ
  have htr0 : ‖A.trace - F₀.trace‖ = 0 := by
    by_contra hne
    exact lt_irrefl _ (hclose _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))).1
  have hdet0 : ‖A.det - F₀.det‖ = 0 := by
    by_contra hne
    exact lt_irrefl _ (hclose _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))).2
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp htr0), sub_eq_zero.mp (norm_eq_zero.mp hdet0)⟩

private noncomputable def circleGaugeMat (k : ℤ) (lam a c : ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let w : ℂ := c * Complex.exp (2 * Real.pi * I * (t : ℂ))
  (2 * Real.pi * I) • !![0, 1;
    w ^ 2 * yoshidaMatrix k lam (a + w) 1 0,
    1 + w * yoshidaMatrix k lam (a + w) 1 1]

private lemma circleGauge_conj_and_cont {k : ℤ} (hk : k ≠ 0) (lam a c : ℂ) (hc : c ≠ 0)
    (hmem : ∀ t : ℝ, a + c * Complex.exp (2 * Real.pi * I * (t : ℂ)) ∈ punctPlane)
    {A_base C₁ : Matrix (Fin 2) (Fin 2) ℂ} (hC₁ : IsUnit C₁)
    (hconj : pathMonodromy (yoshidaMatrix k lam)
      (fun t ↦ a + c * Complex.exp (2 * Real.pi * I * (t : ℂ)))
      (fun t ↦ 2 * Real.pi * I * (c * Complex.exp (2 * Real.pi * I * (t : ℂ)))) 0 1 =
      C₁ * A_base * C₁⁻¹) :
    ∃ C : Matrix (Fin 2) (Fin 2) ℂ, IsUnit C ∧
      (∀ i j, ContinuousOn (fun t ↦ circleGaugeMat k lam a c t i j) (Icc 0 1)) ∧
      fundMat (circleGaugeMat k lam a c) 0 1 = C * A_base * C⁻¹ := by
  let w : ℝ → ℂ := fun t ↦ c * Complex.exp (2 * Real.pi * I * (t : ℂ))
  let z : ℝ → ℂ := fun t ↦ a + w t
  let G0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, c]
  have hG0_det : IsUnit G0.det := by simp [G0, Matrix.det_fin_two, hc]
  have hG0_unit : IsUnit G0 := (Matrix.isUnit_iff_isUnit_det G0).mpr hG0_det
  have hG0_inv : G0⁻¹ = !![1, 0; 0, c⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [G0, hc]
  have hF_cont : ∀ i j, ContinuousOn (fun t ↦ yoshidaMatrix k lam (z t) i j) (Icc 0 1) :=
    fun i j ↦ (analyticOnNhd_yoshidaMatrix hk lam i j).continuousOn.comp
      (continuous_const.add (continuous_const.mul continuous_exp_twoPiI)).continuousOn
      fun t _ ↦ hmem t
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ !![1, 0; 0, w t]
  let G' : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ !![0, 0; 0, 2 * Real.pi * I * w t]
  let Ginv : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ !![1, 0; 0, (w t)⁻¹]
  have hw_ne : ∀ t : ℝ, w t ≠ 0 := fun t ↦ mul_ne_zero hc (exp_twoPiI_ne_zero t)
  have hw_d : ∀ t : ℝ, HasDerivAt w (2 * Real.pi * I * w t) t := fun t ↦ by
    have h := (hasDerivAt_exp_twoPiI t).const_mul c
    convert h using 1; dsimp [w]; ring
  have hA_cont : ∀ i j, ContinuousOn
      (fun t ↦ ((2 * Real.pi * I * w t) • yoshidaMatrix k lam (z t)) i j) (Icc 0 1) := fun i j ↦
    (continuous_const.mul (continuous_const.mul continuous_exp_twoPiI)).continuousOn.mul
      (hF_cont i j)
  have hG_d : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun u ↦ G u i j) (G' t i j) (Icc 0 1) t := by
    intro t _ i j
    fin_cases i <;> fin_cases j
    · exact hasDerivWithinAt_const t _ _
    · exact hasDerivWithinAt_const t _ _
    · exact hasDerivWithinAt_const t _ _
    · exact (hw_d t).hasDerivWithinAt
  have hG'_cont : ∀ i j, ContinuousOn (fun t ↦ G' t i j) (Icc 0 1) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact (continuous_const.mul (continuous_const.mul continuous_exp_twoPiI)).continuousOn
  have hGinv_cont : ∀ i j, ContinuousOn (fun t ↦ Ginv t i j) (Icc 0 1) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact (continuous_const.mul continuous_exp_twoPiI).continuousOn.inv₀ fun t _ ↦ hw_ne t
  have hgauge := fundMat_gauge zero_le_one hA_cont hG_d hG'_cont hGinv_cont
    (fun t _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [G, Ginv, hw_ne t])
    (fun t _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [G, Ginv, hw_ne t])
  have hG1 : G 1 = G0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, G0, w, Complex.exp_two_pi_mul_I]
  have hGinv0 : Ginv 0 = G0⁻¹ := by
    rw [hG0_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [Ginv, w]
  have hB_eq : (fun t ↦ G' t * Ginv t +
      G t * ((2 * Real.pi * I * w t) • yoshidaMatrix k lam (z t)) * Ginv t) =
      circleGaugeMat k lam a c := by
    ext t i j
    have hwt : w t ≠ 0 := hw_ne t
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp only [G, G', Ginv, circleGaugeMat, yoshidaMatrix_00, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul]
      ring
    · simp only [G, G', Ginv, circleGaugeMat, yoshidaMatrix_01, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul]
      field_simp [hwt]; ring
    · simp only [G, G', Ginv, circleGaugeMat, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, smul_eq_mul]
      dsimp only [w, z]; ring
    · simp only [G, G', Ginv, circleGaugeMat, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, smul_eq_mul]
      dsimp only [w, z]
      have hwt' : c * Complex.exp (2 * Real.pi * I * (t : ℂ)) ≠ 0 := hwt
      field_simp [hwt']; ring
  rw [hB_eq, hG1, hGinv0] at hgauge
  have hC₁_det : IsUnit C₁.det := (Matrix.isUnit_iff_isUnit_det C₁).mp hC₁
  have hinv : (G0 * C₁)⁻¹ = C₁⁻¹ * G0⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc
      (G0 * C₁) * (C₁⁻¹ * G0⁻¹) = G0 * (C₁ * C₁⁻¹) * G0⁻¹ := by simp only [Matrix.mul_assoc]
      _ = G0 * G0⁻¹ := by rw [Matrix.mul_nonsing_inv C₁ hC₁_det, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv G0 hG0_det
  refine ⟨G0 * C₁, hG0_unit.mul hC₁, ?_, ?_⟩
  · have hwc : ContinuousOn w (Icc 0 1) :=
      (continuous_const.mul continuous_exp_twoPiI).continuousOn
    intro i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · have h0 : (fun t ↦ circleGaugeMat k lam a c t 0 0) = fun _ ↦ 0 := by
        ext t; simp [circleGaugeMat]
      rw [h0]; exact continuousOn_const
    · have h1 : (fun t ↦ circleGaugeMat k lam a c t 0 1) = fun _ ↦ 2 * Real.pi * I := by
        ext t; simp [circleGaugeMat]
      rw [h1]; exact continuousOn_const
    · exact continuousOn_const.mul ((hwc.pow 2).mul (hF_cont 1 0))
    · exact continuousOn_const.mul (continuousOn_const.add (hwc.mul (hF_cont 1 1)))
  · rw [hgauge]
    have hp : fundMat (fun t ↦ (2 * Real.pi * I * w t) • yoshidaMatrix k lam (z t)) 0 1 =
        C₁ * A_base * C₁⁻¹ := hconj
    rw [hp, hinv]
    simp only [Matrix.mul_assoc]

private lemma entry_norm_le_of_diff {A' : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {B : Matrix (Fin 2) (Fin 2) ℂ} {M₀ K : ℝ}
    (hB : ∀ i j, ‖B i j‖ ≤ M₀)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, ‖A' t i j - B i j‖ ≤ K) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, ‖A' t i j‖ ≤ M₀ + K := fun t ht i j ↦ by
  calc
    ‖A' t i j‖ = ‖B i j + (A' t i j - B i j)‖ := by congr 1; ring
    _ ≤ ‖B i j‖ + ‖A' t i j - B i j‖ := norm_add_le _ _
    _ ≤ M₀ + K := add_le_add (hB i j) (hdiff t ht i j)

private lemma min_mul_K_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    min (1 / 4) (ε / (K + 1)) * K ≤ ε := by
  have h1 : min (1 / 4) (ε / (K + 1)) ≤ ε / (K + 1) := min_le_right _ _
  have h2 := mul_le_mul_of_nonneg_right h1 hK
  have hK1 : 0 < K + 1 := by linarith
  have h3 : ε / (K + 1) * K ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ hK1]; nlinarith
  exact h2.trans h3

private lemma norm_twoPiI_smul_fin2_le (a b c d : ℂ) {M₀ : ℝ}
    (ha : 2 * Real.pi * ‖a‖ ≤ M₀) (hb : 2 * Real.pi * ‖b‖ ≤ M₀)
    (hc : 2 * Real.pi * ‖c‖ ≤ M₀) (hd : 2 * Real.pi * ‖d‖ ≤ M₀) :
    ∀ i j, ‖((2 * Real.pi * I) • !![a, b; c, d]) i j‖ ≤ M₀ := by
  intro i j
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simpa [norm_mul, norm_two_pi_I]

private lemma norm_circleGaugeMat_sub_twoPiI_le {k : ℤ} {lam a c c₁₀ c₁₁ : ℂ} {t B : ℝ}
    (hB : 0 ≤ B)
    (h10 : ‖circleGaugeMat k lam a c t 1 0 - (2 * Real.pi * I) * c₁₀‖ ≤ B)
    (h11 : ‖circleGaugeMat k lam a c t 1 1 - (2 * Real.pi * I) * c₁₁‖ ≤ B) :
    ∀ i j, ‖circleGaugeMat k lam a c t i j -
      ((2 * Real.pi * I) • !![0, 1; c₁₀, c₁₁]) i j‖ ≤ B := by
  intro i j
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp only [circleGaugeMat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, smul_eq_mul, mul_zero, sub_self, norm_zero]; exact hB
  · simp only [circleGaugeMat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, sub_self, norm_zero]
    exact hB
  · simpa using h10
  · simpa using h11

end FuchsianPerturbation

section SingularityZeroAndOne

private lemma trace_det_yoshidaMonodromy0 {k : ℤ} (hk : k ≠ 0) (lam : ℂ) :
    (yoshidaMonodromy0 k lam).trace = 1 + Complex.exp (2 * Real.pi * I / (k : ℂ)) ∧
    (yoshidaMonodromy0 k lam).det = Complex.exp (2 * Real.pi * I / (k : ℂ)) := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let R₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 1 / (k : ℂ)]
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ := (2 * Real.pi * I) • R₀
  have hB₀_td := fundMat_const_trace_det R₀ (2 * Real.pi * I)
    (l₁ := 0) (l₂ := 1 / (k : ℂ))
    (by simp [R₀, Matrix.trace, Fin.sum_univ_two])
    (by simp [R₀, Matrix.det_fin_two])
  have hk1 : 2 * Real.pi * I * (1 / (k : ℂ)) = 2 * Real.pi * I / (k : ℂ) := by ring
  have hB₀_tr : (fundMat (fun _ ↦ B₀) 0 1).trace =
      1 + Complex.exp (2 * Real.pi * I / (k : ℂ)) := by
    change (fundMat (fun _ ↦ (2 * Real.pi * I) • R₀) 0 1).trace = _
    rw [hB₀_td.1, mul_zero, Complex.exp_zero, hk1]
  have hB₀_det : (fundMat (fun _ ↦ B₀) 0 1).det = Complex.exp (2 * Real.pi * I / (k : ℂ)) := by
    change (fundMat (fun _ ↦ (2 * Real.pi * I) • R₀) 0 1).det = _
    rw [hB₀_td.2, zero_add, hk1]
  rw [← hB₀_tr, ← hB₀_det]
  let M₀ : ℝ := 2 * Real.pi * (1 + 1 / ‖(k : ℂ)‖)
  let K : ℝ := 2 * Real.pi * (‖lam‖ / ‖(k : ℂ)‖ + 1)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hM0 : 0 ≤ M₀ + K := by dsimp [M₀, K]; positivity
  have hBM₀ : ∀ i j, ‖B₀ i j‖ ≤ M₀ := norm_twoPiI_smul_fin2_le 0 1 0 (1 / (k : ℂ))
    (by simp only [norm_zero, mul_zero]; dsimp [M₀]; positivity)
    (by simp only [norm_one, mul_one]; dsimp [M₀]
        nlinarith [Real.pi_pos, div_nonneg zero_le_one (norm_nonneg (k : ℂ))])
    (by simp only [norm_zero, mul_zero]; dsimp [M₀]; positivity)
    (by simp only [norm_div, norm_one]; dsimp [M₀]; nlinarith [Real.pi_pos])
  refine trace_det_eq_of_conj_perturbation hM0 (fun i j ↦ (hBM₀ i j).trans (by linarith))
    fun ε hε ↦ ?_
  let r : ℝ := min (1 / 4) (ε / (K + 1))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le : r ≤ 1 / 4 := min_le_left _ _
  let H : ℝ × ℝ → ℂ := fun p ↦
    (((1 - p.1) * (1 / 2) + p.1 * r : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (p.2 : ℂ))
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hrad : Continuous fun p : ℝ × ℝ ↦ (((1 - p.1) * (1 / 2) + p.1 * r : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_fst).mul continuous_const).add
          (continuous_fst.mul continuous_const))
    exact (hrad.mul (continuous_exp_twoPiI.comp continuous_snd)).continuousOn
  have hH_mem : MapsTo H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) punctPlane := by
    intro p hp
    let ρ : ℝ := (1 - p.1) * (1 / 2) + p.1 * r
    have hρ_pos : 0 < ρ := by dsimp [ρ]; nlinarith [hp.1.1, hp.1.2]
    have hρ_lt1 : ρ < 1 := by dsimp [ρ]; nlinarith [hp.1.1, hp.1.2, hr_le]
    have hnorm : ‖H p‖ = ρ := by
      change ‖(ρ : ℂ) * Complex.exp (2 * Real.pi * I * (p.2 : ℂ))‖ = ρ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, norm_exp_twoPiI, mul_one]
    exact ⟨fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith,
      fun h1 ↦ by rw [h1, norm_one] at hnorm; linarith⟩
  obtain ⟨C₁, hC₁_unit, hconj₁⟩ := pathMonodromy_conj_of_free_homotopy isOpen_punctPlane
    (analyticOnNhd_yoshidaMatrix hk lam) hH_cont hH_mem
    (fun t _ ↦ by simp [H, baseLoop0])
    (fun t _ ↦ by simp [H])
    (fun s _ ↦ by simp [H, Complex.exp_two_pi_mul_I])
    (fun t _ ↦ (hasDerivAt_baseLoop0 t).hasDerivWithinAt)
    (continuous_const.mul (continuous_const.mul continuous_exp_twoPiI)).continuousOn
    (fun t _ ↦ (hasDerivAt_circle 0 (r : ℂ) t).hasDerivWithinAt)
    (continuous_const.mul (continuous_const.mul continuous_exp_twoPiI)).continuousOn
  have hmem_r : ∀ t : ℝ, (0 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ)) ∈
      punctPlane := fun t ↦ by
    have hnorm : ‖(0 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))‖ = r := by
      simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_exp_twoPiI]
    exact ⟨fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith,
      fun h1 ↦ by rw [h1, norm_one] at hnorm; linarith⟩
  obtain ⟨C, hC_unit, hA'_cont, hA'_conj⟩ := circleGauge_conj_and_cont hk lam 0 (r : ℂ)
    (Complex.ofReal_ne_zero.mpr hr_pos.ne') hmem_r hC₁_unit hconj₁
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      ‖circleGaugeMat k lam 0 (r : ℂ) t i j - B₀ i j‖ ≤ r * K := by
    intro t _
    let z : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))
    have hz_mem : z ∈ punctPlane := by simpa [z] using hmem_r t
    have hz0 : z ≠ 0 := hz_mem.1
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz_mem.2.symm
    have hnorm_z : ‖z‖ = r := by
      simp [z, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_exp_twoPiI]
    have hnorm_1mz : (3 / 4 : ℝ) ≤ ‖1 - z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, hnorm_z] at h; linarith
    refine norm_circleGaugeMat_sub_twoPiI_le (by positivity) ?_ ?_
    · have halg : circleGaugeMat k lam 0 (r : ℂ) t 1 0 - (2 * Real.pi * I) * 0 =
          (2 * Real.pi * I) * (-lam * z / (2 * (k : ℂ) * (1 - z))) := by
        simp only [circleGaugeMat, yoshidaMatrix_10, zero_add, mul_zero, sub_zero]
        change (2 * Real.pi * I) * (z ^ 2 * (-lam / (2 * (k : ℂ) * z * (1 - z)))) = _
        field_simp [hkc, hz0, hz1]
      rw [halg, norm_mul, norm_two_pi_I, norm_div, norm_mul, norm_neg, hnorm_z, norm_mul, norm_mul,
        norm_two_complex]
      have hk_pos : 0 < ‖(k : ℂ)‖ := norm_pos_iff.mpr hkc
      calc
        2 * Real.pi * (‖lam‖ * r / (2 * ‖(k : ℂ)‖ * ‖1 - z‖))
            ≤ 2 * Real.pi * (‖lam‖ * r / (2 * ‖(k : ℂ)‖ * (3 / 4))) := by gcongr
        _ = r * (2 * Real.pi * ((2 / 3) * (‖lam‖ / ‖(k : ℂ)‖))) := by ring
        _ ≤ r * K := by
              dsimp [K]; gcongr; nlinarith [div_nonneg (norm_nonneg lam) (norm_nonneg (k : ℂ))]
    · have halg : circleGaugeMat k lam 0 (r : ℂ) t 1 1 - (2 * Real.pi * I) * (1 / (k : ℂ)) =
          (2 * Real.pi * I) * (z / (2 * (1 - z))) := by
        simp only [circleGaugeMat, yoshidaMatrix_11, zero_add]
        change (2 * Real.pi * I) *
          (1 + z * (-((1 - 1 / (k : ℂ)) - (3 / 2 - 1 / (k : ℂ)) * z) / (z * (1 - z)))) -
          (2 * Real.pi * I) * (1 / (k : ℂ)) = _
        field_simp [hkc, hz0, hz1]; ring
      rw [halg, norm_mul, norm_two_pi_I, norm_div, hnorm_z, norm_mul,
        norm_two_complex]
      calc
        2 * Real.pi * (r / (2 * ‖1 - z‖)) ≤ 2 * Real.pi * (r / (2 * (3 / 4))) := by gcongr
        _ = r * (2 * Real.pi * (2 / 3)) := by ring
        _ ≤ r * K := by
              dsimp [K]; gcongr; linarith [div_nonneg (norm_nonneg lam) (norm_nonneg (k : ℂ))]
  exact ⟨circleGaugeMat k lam 0 (r : ℂ), C, hC_unit, hA'_cont,
    entry_norm_le_of_diff hBM₀ (fun t ht i j ↦ (hdiff t ht i j).trans (by nlinarith [hr_le, hK0])),
    fun t ht i j ↦ (hdiff t ht i j).trans (min_mul_K_le hK0 hε), hA'_conj⟩

private lemma trace_det_yoshidaMonodromy1 {k : ℤ} (hk : k ≠ 0) (lam : ℂ) :
    (yoshidaMonodromy1 k lam).trace = 0 ∧ (yoshidaMonodromy1 k lam).det = -1 := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let R₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 1 / 2]
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ := (2 * Real.pi * I) • R₁
  have hB₁_td := fundMat_const_trace_det R₁ (2 * Real.pi * I)
    (l₁ := 0) (l₂ := 1 / 2)
    (by simp [R₁, Matrix.trace, Fin.sum_univ_two])
    (by simp [R₁, Matrix.det_fin_two])
  have hpi : 2 * Real.pi * I * (1 / 2 : ℂ) = Real.pi * I := by ring
  have hB₁_tr : (fundMat (fun _ ↦ B₁) 0 1).trace = 0 := by
    change (fundMat (fun _ ↦ (2 * Real.pi * I) • R₁) 0 1).trace = 0
    rw [hB₁_td.1, mul_zero, Complex.exp_zero, hpi, Complex.exp_pi_mul_I]; ring
  have hB₁_det : (fundMat (fun _ ↦ B₁) 0 1).det = -1 := by
    change (fundMat (fun _ ↦ (2 * Real.pi * I) • R₁) 0 1).det = -1
    rw [hB₁_td.2, zero_add, hpi, Complex.exp_pi_mul_I]
  rw [← hB₁_tr, ← hB₁_det]
  let M₀ : ℝ := 2 * Real.pi
  let K : ℝ := 2 * Real.pi * (‖lam‖ / ‖(k : ℂ)‖ + 2 * (1 + 1 / ‖(k : ℂ)‖))
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hM0 : 0 ≤ M₀ + K := by dsimp [M₀, K]; positivity
  have hBM₀ : ∀ i j, ‖B₁ i j‖ ≤ M₀ := norm_twoPiI_smul_fin2_le 0 1 0 (1 / 2 : ℂ)
    (by simp only [norm_zero, mul_zero]; dsimp [M₀]; positivity)
    (by simp only [norm_one, mul_one]; exact le_rfl)
    (by simp only [norm_zero, mul_zero]; dsimp [M₀]; positivity)
    (by simp only [norm_div, norm_one, norm_two_complex]; dsimp [M₀]; linarith [Real.pi_pos])
  refine trace_det_eq_of_conj_perturbation hM0 (fun i j ↦ (hBM₀ i j).trans (by linarith))
    fun ε hε ↦ ?_
  let r : ℝ := min (1 / 4) (ε / (K + 1))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le : r ≤ 1 / 4 := min_le_left _ _
  let H : ℝ × ℝ → ℂ := fun p ↦
    1 - (((1 - p.1) * (1 / 2) + p.1 * r : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (p.2 : ℂ))
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hrad : Continuous fun p : ℝ × ℝ ↦ (((1 - p.1) * (1 / 2) + p.1 * r : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_fst).mul continuous_const).add
          (continuous_fst.mul continuous_const))
    exact (continuous_const.sub (hrad.mul (continuous_exp_twoPiI.comp continuous_snd))).continuousOn
  have hH_mem : MapsTo H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) punctPlane := by
    intro p hp
    let ρ : ℝ := (1 - p.1) * (1 / 2) + p.1 * r
    have hρ_pos : 0 < ρ := by dsimp [ρ]; nlinarith [hp.1.1, hp.1.2]
    have hρ_lt1 : ρ < 1 := by dsimp [ρ]; nlinarith [hp.1.1, hp.1.2, hr_le]
    have hnorm : ‖H p - 1‖ = ρ := by
      have hsub : H p - 1 = -(ρ : ℂ) * Complex.exp (2 * Real.pi * I * (p.2 : ℂ)) := by
        dsimp [H, ρ]; ring
      rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        norm_exp_twoPiI, mul_one]
    exact ⟨fun h0 ↦ by rw [h0, zero_sub, norm_neg, norm_one] at hnorm; linarith,
      fun h1 ↦ by rw [h1, sub_self, norm_zero] at hnorm; linarith⟩
  obtain ⟨C₁, hC₁_unit, hconj₁⟩ := pathMonodromy_conj_of_free_homotopy isOpen_punctPlane
    (analyticOnNhd_yoshidaMatrix hk lam) hH_cont hH_mem
    (fun t _ ↦ by simp [H, baseLoop1])
    (fun t _ ↦ by simp [H, sub_eq_add_neg])
    (fun s _ ↦ by simp [H, Complex.exp_two_pi_mul_I])
    (fun t _ ↦ (hasDerivAt_baseLoop1 t).hasDerivWithinAt)
    (continuous_const.mul
      ((continuous_const.sub (continuous_const.mul continuous_exp_twoPiI)).sub
        continuous_const)).continuousOn
    (fun t _ ↦ (hasDerivAt_circle 1 (-(r : ℂ)) t).hasDerivWithinAt)
    (continuous_const.mul (continuous_const.mul continuous_exp_twoPiI)).continuousOn
  have hmem_r : ∀ t : ℝ, (1 : ℂ) + (-(r : ℂ)) * Complex.exp (2 * Real.pi * I * (t : ℂ)) ∈
      punctPlane := fun t ↦ by
    have hnorm : ‖((1 : ℂ) + (-(r : ℂ)) * Complex.exp (2 * Real.pi * I * (t : ℂ))) - 1‖ = r := by
      simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_exp_twoPiI]
    exact ⟨fun h0 ↦ by rw [h0, zero_sub, norm_neg, norm_one] at hnorm; linarith,
      fun h1 ↦ by rw [h1, sub_self, norm_zero] at hnorm; linarith⟩
  obtain ⟨C, hC_unit, hA'_cont, hA'_conj⟩ := circleGauge_conj_and_cont hk lam 1 (-(r : ℂ))
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr_pos.ne')) hmem_r hC₁_unit hconj₁
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      ‖circleGaugeMat k lam 1 (-(r : ℂ)) t i j - B₁ i j‖ ≤ r * K := by
    intro t _
    let w : ℂ := (-(r : ℂ)) * Complex.exp (2 * Real.pi * I * (t : ℂ))
    have hz0 : 1 + w ≠ 0 := (hmem_r t).1
    have hw0 : w ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr_pos.ne')) (exp_twoPiI_ne_zero t)
    have hnorm_w : ‖w‖ = r := by
      simp [w, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_exp_twoPiI]
    have hnorm_z : (3 / 4 : ℝ) ≤ ‖1 + w‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-w)
      rw [norm_one, norm_neg, hnorm_w, sub_neg_eq_add] at h; linarith
    refine norm_circleGaugeMat_sub_twoPiI_le (by positivity) ?_ ?_
    · have halg : circleGaugeMat k lam 1 (-(r : ℂ)) t 1 0 - (2 * Real.pi * I) * 0 =
          (2 * Real.pi * I) * (lam * w / (2 * (k : ℂ) * (1 + w))) := by
        simp only [circleGaugeMat, yoshidaMatrix_10, mul_zero, sub_zero]
        change (2 * Real.pi * I) * (w ^ 2 * (-lam / (2 * (k : ℂ) * (1 + w) * (1 - (1 + w))))) = _
        have h1m : 1 - (1 + w) = -w := by ring
        rw [h1m]; field_simp [hkc, hz0, hw0]
      rw [halg, norm_mul, norm_two_pi_I, norm_div, norm_mul, hnorm_w, norm_mul, norm_mul,
        norm_two_complex]
      have hk_pos : 0 < ‖(k : ℂ)‖ := norm_pos_iff.mpr hkc
      calc
        2 * Real.pi * (‖lam‖ * r / (2 * ‖(k : ℂ)‖ * ‖1 + w‖))
            ≤ 2 * Real.pi * (‖lam‖ * r / (2 * ‖(k : ℂ)‖ * (3 / 4))) := by gcongr
        _ = r * (2 * Real.pi * ((2 / 3) * (‖lam‖ / ‖(k : ℂ)‖))) := by ring
        _ ≤ r * K := by
              dsimp [K]; gcongr
              nlinarith [div_nonneg (norm_nonneg lam) (norm_nonneg (k : ℂ)),
                div_nonneg zero_le_one (norm_nonneg (k : ℂ))]
    · have halg : circleGaugeMat k lam 1 (-(r : ℂ)) t 1 1 - (2 * Real.pi * I) * (1 / 2 : ℂ) =
          (2 * Real.pi * I) * (-(1 - 1 / (k : ℂ)) * w / (1 + w)) := by
        simp only [circleGaugeMat, yoshidaMatrix_11]
        change (2 * Real.pi * I) * (1 + w * (-((1 - 1 / (k : ℂ)) -
          (3 / 2 - 1 / (k : ℂ)) * (1 + w)) / ((1 + w) * (1 - (1 + w))))) -
          (2 * Real.pi * I) * (1 / 2) = _
        have h1m : 1 - (1 + w) = -w := by ring
        rw [h1m]; field_simp [hkc, hz0, hw0]; ring
      rw [halg, norm_mul, norm_two_pi_I, norm_div, norm_mul, norm_neg, hnorm_w]
      have h1k : ‖(1 : ℂ) - 1 / (k : ℂ)‖ ≤ 1 + 1 / ‖(k : ℂ)‖ :=
        (norm_sub_le _ _).trans (by simp)
      calc
        2 * Real.pi * (‖(1 : ℂ) - 1 / (k : ℂ)‖ * r / ‖1 + w‖)
            ≤ 2 * Real.pi * ((1 + 1 / ‖(k : ℂ)‖) * r / (3 / 4)) := by gcongr
        _ = r * (2 * Real.pi * ((4 / 3) * (1 + 1 / ‖(k : ℂ)‖))) := by ring
        _ ≤ r * K := by
              dsimp [K]; gcongr
              nlinarith [div_nonneg (norm_nonneg lam) (norm_nonneg (k : ℂ)),
                div_nonneg zero_le_one (norm_nonneg (k : ℂ))]
  exact ⟨circleGaugeMat k lam 1 (-(r : ℂ)), C, hC_unit, hA'_cont,
    entry_norm_le_of_diff hBM₀ (fun t ht i j ↦ (hdiff t ht i j).trans (by nlinarith [hr_le, hK0])),
    fun t ht i j ↦ (hdiff t ht i j).trans (min_mul_K_le hK0 hε), hA'_conj⟩

end SingularityZeroAndOne

section SingularityInfinity

private lemma exists_yoshidaExponent {k : ℤ} (hk : k ≠ 0) (lam : ℂ) :
    ∃ nu : ℂ, SatisfiesYoshidaExponentEq k lam nu := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let D : ℂ := moralesRamisDiscriminant k lam
  by_cases hD : D = 0
  · exact ⟨0, by change (2 * (k : ℂ) * 0) ^ 2 = D; rw [hD]; ring⟩
  · let w : ℂ := Complex.exp (Complex.log D / 2)
    have hw2 : w ^ 2 = D := by
      dsimp [w]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hD]
    refine ⟨w / (2 * (k : ℂ)), ?_⟩
    rw [satisfiesYoshidaExponentEq_iff]
    have hcancel : 2 * (k : ℂ) * (w / (2 * (k : ℂ))) = w := by field_simp [hkc]
    rw [hcancel, hw2]

private noncomputable def midLoop (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) + (2 * I) * Complex.exp (2 * Real.pi * I * (t : ℂ))

private noncomputable def midLoopDeriv (t : ℝ) : ℂ :=
  2 * Real.pi * I * ((2 * I) * Complex.exp (2 * Real.pi * I * (t : ℂ)))

private lemma hasDerivAt_midLoop (t : ℝ) :
    HasDerivAt midLoop (midLoopDeriv t) t := by
  have h := hasDerivAt_circle (1 / 2 : ℂ) (2 * I) t
  have hfun : (fun u : ℝ ↦ (1 / 2 : ℂ) + (2 * I) * Complex.exp (2 * Real.pi * I * (u : ℂ))) =
      midLoop := rfl
  have hd : 2 * Real.pi * I * ((2 * I) * Complex.exp (2 * Real.pi * I * (t : ℂ))) =
      midLoopDeriv t := rfl
  rwa [hfun, hd] at h

private lemma midLoop_conj_concat {k : ℤ} (hk : k ≠ 0) (lam : ℂ) :
    ∃ C : Matrix (Fin 2) (Fin 2) ℂ, IsUnit C ∧
      pathMonodromy (yoshidaMatrix k lam) midLoop midLoopDeriv 0 1 =
        C * (yoshidaMonodromy1 k lam * yoshidaMonodromy0 k lam) * C⁻¹ := by
  let γcat : ℝ → ℂ := fun t ↦ if t ≤ 1 / 2 then baseLoop0 (2 * t) else baseLoop1 (2 * t - 1)
  let H : ℝ × ℝ → ℂ := fun p ↦ (1 - (p.1 : ℂ)) * γcat p.2 + (p.1 : ℂ) * midLoop p.2
  have hγcat_cont : Continuous γcat := by
    have h0 : Continuous (fun t : ℝ ↦ baseLoop0 (2 * t)) :=
      continuous_const.mul (continuous_exp_twoPiI.comp (continuous_const.mul continuous_id))
    have h1 : Continuous (fun t : ℝ ↦ baseLoop1 (2 * t - 1)) :=
      continuous_const.sub
        (continuous_const.mul (continuous_exp_twoPiI.comp
          ((continuous_const.mul continuous_id).sub continuous_const)))
    refine Continuous.if_le h0 h1 continuous_id continuous_const fun t ht ↦ ?_
    have h2t : 2 * t = 1 := by linarith
    have h2t1 : 2 * t - 1 = 0 := by linarith
    rw [h2t1, h2t, baseLoop0_one, baseLoop1_zero]
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hmid : Continuous midLoop :=
      continuous_const.add (continuous_const.mul continuous_exp_twoPiI)
    exact (((continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).mul
      (hγcat_cont.comp continuous_snd)).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul (hmid.comp continuous_snd))).continuousOn
  have hH_mem : MapsTo H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) punctPlane := by
    intro ⟨s, t⟩ ⟨hs, ht⟩
    let θ : ℝ := 2 * Real.pi * t
    have hexp1 : Complex.exp (2 * Real.pi * I * (t : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
      have harg : 2 * Real.pi * I * (t : ℂ) = (θ : ℂ) * I := by dsimp [θ]; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hmid_re : (midLoop t).re = 1 / 2 - 2 * Real.sin θ := by
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, midLoop, hexp1]; ring
    have hmid_im : (midLoop t).im = 2 * Real.cos θ := by
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, midLoop, hexp1]
    have hγcat_eq :
        (γcat t).re = (if t ≤ 1 / 2 then (1 / 2) * Real.cos (2 * θ)
          else 1 - (1 / 2) * Real.cos (2 * θ)) ∧
        (γcat t).im = (if t ≤ 1 / 2 then (1 / 2) * Real.sin (2 * θ)
          else -(1 / 2) * Real.sin (2 * θ)) := by
      by_cases ht12 : t ≤ 1 / 2
      · have hexp2 : Complex.exp (2 * Real.pi * I * ((2 * t : ℝ) : ℂ)) =
            (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * I := by
          have harg : 2 * Real.pi * I * ((2 * t : ℝ) : ℂ) = ((2 * θ : ℝ) : ℂ) * I := by
            dsimp [θ]; push_cast; ring
          rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [γcat, ht12, ↓reduceIte]
        rw [baseLoop0, hexp2]
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      · have hexp2 : Complex.exp (2 * Real.pi * I * ((2 * t - 1 : ℝ) : ℂ)) =
            (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * I := by
          have harg : 2 * Real.pi * I * ((2 * t - 1 : ℝ) : ℂ) =
              ((2 * θ : ℝ) : ℂ) * I - 2 * Real.pi * I := by
            dsimp [θ]; push_cast; ring
          rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [γcat, ht12, ↓reduceIte]
        rw [baseLoop1, hexp2]
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have hH_re : (H (s, t)).re = (1 - s) * (γcat t).re + s * (midLoop t).re := by simp [H]
    have hH_im : (H (s, t)).im = (1 - s) * (γcat t).im + s * (midLoop t).im := by simp [H]
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq θ]
    have hθ_range : 0 ≤ θ ∧ θ ≤ 2 * Real.pi := by
      dsimp [θ]; constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
    have hsin_sign : (t ≤ 1 / 2 → 0 ≤ Real.sin θ) ∧ (¬ t ≤ 1 / 2 → Real.sin θ ≤ 0) := by
      constructor
      · intro hle
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [θ]; nlinarith [ht.1, Real.pi_pos])
          (by dsimp [θ]; nlinarith [hle, Real.pi_pos])
      · intro hgt
        have h1 : Real.pi ≤ θ := by dsimp [θ]; nlinarith [not_le.mp hgt, Real.pi_pos]
        have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi)
          (by linarith) (by linarith [hθ_range.2])
        rw [Real.sin_sub_pi] at h2; linarith
    by_cases hs0 : s = 0
    · subst hs0
      by_cases hle : t ≤ 1 / 2
      · have hEq : H (0, t) = baseLoop0 (2 * t) := by
          simp only [H, γcat, hle, ↓reduceIte]; simp
        rw [hEq]; exact baseLoop0_mem_punctPlane (2 * t)
      · have hEq : H (0, t) = baseLoop1 (2 * t - 1) := by
          simp only [H, γcat, hle, ↓reduceIte]; simp
        rw [hEq]; exact baseLoop1_mem_punctPlane (2 * t - 1)
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      by_cases hcos_pos : 0 < Real.cos θ
      · have hγ_im : 0 ≤ (γcat t).im := by
          rw [hγcat_eq.2, hsin2]; split_ifs with hle
          · nlinarith [hsin_sign.1 hle, hcos_pos]
          · nlinarith [hsin_sign.2 hle, hcos_pos]
        have him_pos : 0 < (H (s, t)).im := by rw [hH_im, hmid_im]; nlinarith [hs.2]
        exact ⟨fun h0 ↦ by rw [h0, Complex.zero_im] at him_pos; linarith,
          fun h1 ↦ by rw [h1, Complex.one_im] at him_pos; linarith⟩
      · by_cases hcos_neg : Real.cos θ < 0
        · have hγ_im : (γcat t).im ≤ 0 := by
            rw [hγcat_eq.2, hsin2]; split_ifs with hle
            · nlinarith [hsin_sign.1 hle, hcos_neg]
            · nlinarith [hsin_sign.2 hle, hcos_neg]
          have him_neg : (H (s, t)).im < 0 := by rw [hH_im, hmid_im]; nlinarith [hs.2]
          exact ⟨fun h0 ↦ by rw [h0, Complex.zero_im] at him_neg; linarith,
            fun h1 ↦ by rw [h1, Complex.one_im] at him_neg; linarith⟩
        · have hcos0 : Real.cos θ = 0 := le_antisymm (not_lt.mp hcos_pos) (not_lt.mp hcos_neg)
          have hsin_sq : Real.sin θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, hcos0]
          by_cases hle : t ≤ 1 / 2
          · have hsin1 : Real.sin θ = 1 := by nlinarith [hsin_sign.1 hle]
            have hre_neg : (H (s, t)).re < 0 := by
              rw [hH_re, hγcat_eq.1, hcos2, hmid_re, hsin1]
              simp only [hle, ↓reduceIte]; nlinarith [hs.1, hs.2]
            exact ⟨fun h0 ↦ by rw [h0, Complex.zero_re] at hre_neg; linarith,
              fun h1 ↦ by rw [h1, Complex.one_re] at hre_neg; linarith⟩
          · have hsin_neg1 : Real.sin θ = -1 := by nlinarith [hsin_sign.2 hle]
            have hre_gt1 : 1 < (H (s, t)).re := by
              rw [hH_re, hγcat_eq.1, hcos2, hmid_re, hsin_neg1]
              simp only [hle, ↓reduceIte]; nlinarith [hs.1, hs.2]
            exact ⟨fun h0 ↦ by rw [h0, Complex.zero_re] at hre_gt1; linarith,
              fun h1 ↦ by rw [h1, Complex.one_re] at hre_gt1; linarith⟩
  exact pathMonodromy_conj_of_free_homotopy_concat isOpen_punctPlane
    (analyticOnNhd_yoshidaMatrix hk lam) hH_cont hH_mem
    (fun t ht ↦ by simp only [H, γcat, ht.2, ↓reduceIte]; simp)
    (fun t ht ↦ by
      by_cases h12 : t = 1 / 2
      · subst h12
        have hle : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
        simp only [H, γcat, hle, ↓reduceIte]
        norm_num [baseLoop0_one, baseLoop1_zero]
      · have hgt : ¬ t ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm h12))
        simp only [H, γcat, hgt, ↓reduceIte]; simp)
    (fun t _ ↦ by simp [H])
    (fun s _ ↦ by
      have h0le : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have h1gt : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [H, γcat, h0le, h1gt, ↓reduceIte]
      norm_num [midLoop, baseLoop0_zero, baseLoop1_one, Complex.exp_two_pi_mul_I])
    (fun t _ ↦ (hasDerivAt_baseLoop0 t).hasDerivWithinAt)
    (continuous_const.mul (continuous_const.mul continuous_exp_twoPiI)).continuousOn
    (fun t _ ↦ (hasDerivAt_baseLoop1 t).hasDerivWithinAt)
    (continuous_const.mul
      ((continuous_const.sub (continuous_const.mul continuous_exp_twoPiI)).sub
        continuous_const)).continuousOn
    (fun t _ ↦ (hasDerivAt_midLoop t).hasDerivWithinAt)
    (continuous_const.mul (continuous_const.mul continuous_exp_twoPiI)).continuousOn

private lemma trace_det_yoshidaMonodromy1_mul_0 {k : ℤ} (hk : k ≠ 0) {lam nu : ℂ}
    (hnu : SatisfiesYoshidaExponentEq k lam nu) :
    let a : ℂ := ((1 / 2 - 1 / (k : ℂ)) + nu) / 2
    let b : ℂ := ((1 / 2 - 1 / (k : ℂ)) - nu) / 2
    (yoshidaMonodromy1 k lam * yoshidaMonodromy0 k lam).trace =
      Complex.exp (-2 * Real.pi * I * a) + Complex.exp (-2 * Real.pi * I * b) ∧
    (yoshidaMonodromy1 k lam * yoshidaMonodromy0 k lam).det =
      Complex.exp (-2 * Real.pi * I * (a + b)) := by
  intro a b
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hab_sum : a + b = 1 / 2 - 1 / (k : ℂ) := by dsimp [a, b]; ring
  have hab_prod : a * b = -lam / (2 * (k : ℂ)) := by
    have hdisc : (2 * (k : ℂ) * nu) ^ 2 = ((k : ℂ) + 2) ^ 2 + 8 * (k : ℂ) * (lam - 1) := hnu
    have h4 : (2 * (k : ℂ)) ^ 2 * (a * b) = (2 * (k : ℂ)) ^ 2 * (-lam / (2 * (k : ℂ))) := by
      dsimp [a, b]
      have h1 : (2 * (k : ℂ)) ^ 2 * ((((1 / 2 - 1 / (k : ℂ)) + nu) / 2) *
          (((1 / 2 - 1 / (k : ℂ)) - nu) / 2)) =
          (((k : ℂ) - 2) ^ 2 - (2 * (k : ℂ) * nu) ^ 2) / 4 := by field_simp [hkc]; ring
      rw [h1, hdisc]; field_simp [hkc]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero hkc)) h4
  let Rinf : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -(a * b), -(a + b)]
  let Binf : Matrix (Fin 2) (Fin 2) ℂ := (2 * Real.pi * I) • Rinf
  have hBinf_td := fundMat_const_trace_det Rinf (2 * Real.pi * I)
    (l₁ := -a) (l₂ := -b)
    (by simp [Rinf, Matrix.trace, Fin.sum_univ_two]; ring)
    (by simp [Rinf, Matrix.det_fin_two])
  have hFinf_tr : (fundMat (fun _ ↦ Binf) 0 1).trace =
      Complex.exp (-2 * Real.pi * I * a) + Complex.exp (-2 * Real.pi * I * b) := by
    have h1 : 2 * Real.pi * I * -a = -2 * Real.pi * I * a := by ring
    have h2 : 2 * Real.pi * I * -b = -2 * Real.pi * I * b := by ring
    simpa [Binf, h1, h2] using hBinf_td.1
  have hFinf_det : (fundMat (fun _ ↦ Binf) 0 1).det =
      Complex.exp (-2 * Real.pi * I * (a + b)) := by
    have hexp : 2 * Real.pi * I * (-a + -b) = -2 * Real.pi * I * (a + b) := by ring
    simpa [Binf, hexp] using hBinf_td.2
  obtain ⟨Cmid, hCmid_unit, hmid_conj⟩ := midLoop_conj_concat hk lam
  have hmid_td := trace_det_conj (A := yoshidaMonodromy1 k lam * yoshidaMonodromy0 k lam) hCmid_unit
  rw [← hmid_conj] at hmid_td
  rw [← hmid_td.1, ← hmid_td.2, ← hFinf_tr, ← hFinf_det]
  let M₀ : ℝ := 2 * Real.pi * (1 + ‖a * b‖ + ‖a + b‖)
  let K : ℝ := 2 * Real.pi * (‖lam‖ / ‖(k : ℂ)‖ + 1)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hM0 : 0 ≤ M₀ + K := by dsimp [M₀, K]; positivity
  have hBM₀ : ∀ i j, ‖Binf i j‖ ≤ M₀ := norm_twoPiI_smul_fin2_le 0 1 (-(a * b)) (-(a + b))
    (by simp only [norm_zero, mul_zero]; dsimp [M₀]; positivity)
    (by simp only [norm_one, mul_one]; dsimp [M₀]
        nlinarith [Real.pi_pos, norm_nonneg (a * b), norm_nonneg (a + b)])
    (by simp only [norm_neg]; dsimp [M₀]; nlinarith [Real.pi_pos, norm_nonneg (a + b)])
    (by simp only [norm_neg]; dsimp [M₀]; nlinarith [Real.pi_pos, norm_nonneg (a * b)])
  refine trace_det_eq_of_conj_perturbation hM0 (fun i j ↦ (hBM₀ i j).trans (by linarith))
    fun ε hε ↦ ?_
  let R : ℝ := max 2 ((K + 1) / ε)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hK_R : K / R ≤ ε := by
    have h2 : K + 1 ≤ R * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
    rw [div_le_iff₀ hR_pos]; linarith
  let H : ℝ × ℝ → ℂ := fun p ↦
    ((1 - p.1 : ℝ) : ℂ) * (1 / 2 : ℂ) +
      (((1 - p.1) * 2 + p.1 * R : ℝ) : ℂ) * I * Complex.exp (2 * Real.pi * I * (p.2 : ℂ))
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ ((1 - p.1 : ℝ) : ℂ) * (1 / 2 : ℂ) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const
    have h2 : Continuous fun p : ℝ × ℝ ↦ (((1 - p.1) * 2 + p.1 * R : ℝ) : ℂ) * I :=
      (Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_fst).mul continuous_const).add
          (continuous_fst.mul continuous_const))).mul continuous_const
    exact (h1.add (h2.mul (continuous_exp_twoPiI.comp continuous_snd))).continuousOn
  have hH_mem : MapsTo H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) punctPlane := by
    intro ⟨s, t⟩ ⟨hs, _⟩
    let ρ : ℝ := (1 - s) * 2 + s * R
    have hρ2 : 2 ≤ ρ := by dsimp [ρ]; nlinarith [hs.1, hs.2, hR2]
    let center : ℂ := ((1 - s : ℝ) : ℂ) * (1 / 2 : ℂ)
    have hnorm_diff : ‖H (s, t) - center‖ = ρ := by
      have hsub : H (s, t) - center = (ρ : ℂ) * I * Complex.exp (2 * Real.pi * I * (t : ℂ)) := by
        simp [H, center, ρ]
      rw [hsub, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), norm_exp_twoPiI, mul_one]
    have hcenter_0 : ‖center‖ ≤ 1 / 2 := by
      have h1 : ‖center‖ = (1 - s) * (1 / 2) := by
        simp only [center, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hs.2), norm_div, norm_one,
          norm_two_complex]
      rw [h1]; nlinarith [hs.1]
    have hcenter_1 : ‖center - 1‖ ≤ 1 := by
      have hsub : center - 1 = (-(((1 + s) / 2 : ℝ) : ℂ)) := by dsimp [center]; push_cast; ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    exact ⟨fun h0 ↦ by rw [h0, zero_sub, norm_neg] at hnorm_diff; linarith,
      fun h1 ↦ by rw [h1, norm_sub_rev] at hnorm_diff; linarith⟩
  obtain ⟨C₂, hC₂_unit, hconj₂⟩ := pathMonodromy_conj_of_free_homotopy isOpen_punctPlane
    (analyticOnNhd_yoshidaMatrix hk lam) hH_cont hH_mem
    (fun t _ ↦ by simp [H, midLoop])
    (fun t _ ↦ by simp [H])
    (fun s _ ↦ by simp [H, Complex.exp_two_pi_mul_I])
    (fun t _ ↦ (hasDerivAt_midLoop t).hasDerivWithinAt)
    (continuous_const.mul (continuous_const.mul continuous_exp_twoPiI)).continuousOn
    (fun t _ ↦ (hasDerivAt_circle 0 ((R : ℂ) * I) t).hasDerivWithinAt)
    (continuous_const.mul (continuous_const.mul continuous_exp_twoPiI)).continuousOn
  have hmem_R : ∀ t : ℝ, (0 : ℂ) + ((R : ℂ) * I) * Complex.exp (2 * Real.pi * I * (t : ℂ)) ∈
      punctPlane := fun t ↦ by
    have hnorm : ‖(0 : ℂ) + ((R : ℂ) * I) * Complex.exp (2 * Real.pi * I * (t : ℂ))‖ = R := by
      simp [Complex.norm_real, Real.norm_of_nonneg hR_pos.le, norm_exp_twoPiI]
    exact ⟨fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith,
      fun h1 ↦ by rw [h1, norm_one] at hnorm; linarith⟩
  obtain ⟨C, hC_unit, hA'_cont, hA'_conj⟩ := circleGauge_conj_and_cont hk lam 0 ((R : ℂ) * I)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne') Complex.I_ne_zero) hmem_R hC₂_unit hconj₂
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      ‖circleGaugeMat k lam 0 ((R : ℂ) * I) t i j - Binf i j‖ ≤ K / R := by
    intro t _
    let z : ℂ := ((R : ℂ) * I) * Complex.exp (2 * Real.pi * I * (t : ℂ))
    have hz_mem : z ∈ punctPlane := by simpa [z] using hmem_R t
    have hz0 : z ≠ 0 := hz_mem.1
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz_mem.2.symm
    have hnorm_z : ‖z‖ = R := by
      simp [z, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, norm_exp_twoPiI]
    have hnorm_1mz : R / 2 ≤ ‖1 - z‖ := by
      have h := norm_sub_norm_le z (1 : ℂ)
      rw [norm_one, hnorm_z, norm_sub_rev] at h; linarith
    refine norm_circleGaugeMat_sub_twoPiI_le (by positivity) ?_ ?_
    · have halg : circleGaugeMat k lam 0 ((R : ℂ) * I) t 1 0 - (2 * Real.pi * I) * -(a * b) =
          (2 * Real.pi * I) * (-lam / (2 * (k : ℂ) * (1 - z))) := by
        simp only [circleGaugeMat, yoshidaMatrix_10, hab_prod, zero_add]
        change (2 * Real.pi * I) * (z ^ 2 * (-lam / (2 * (k : ℂ) * z * (1 - z)))) -
          (2 * Real.pi * I) * -(-lam / (2 * (k : ℂ))) = _
        field_simp [hkc, hz0, hz1]; ring
      rw [halg, norm_mul, norm_two_pi_I, norm_div, norm_neg, norm_mul, norm_mul,
        norm_two_complex]
      have hk_pos : 0 < ‖(k : ℂ)‖ := norm_pos_iff.mpr hkc
      calc
        2 * Real.pi * (‖lam‖ / (2 * ‖(k : ℂ)‖ * ‖1 - z‖))
            ≤ 2 * Real.pi * (‖lam‖ / (2 * ‖(k : ℂ)‖ * (R / 2))) := by gcongr
        _ = (2 * Real.pi * (‖lam‖ / ‖(k : ℂ)‖)) / R := by ring
        _ ≤ K / R := by dsimp [K]; gcongr; linarith
    · have halg : circleGaugeMat k lam 0 ((R : ℂ) * I) t 1 1 - (2 * Real.pi * I) * -(a + b) =
          (2 * Real.pi * I) * (1 / (2 * (1 - z))) := by
        simp only [circleGaugeMat, yoshidaMatrix_11, hab_sum, zero_add]
        change (2 * Real.pi * I) *
          (1 + z * (-((1 - 1 / (k : ℂ)) - (3 / 2 - 1 / (k : ℂ)) * z) / (z * (1 - z)))) -
          (2 * Real.pi * I) * -(1 / 2 - 1 / (k : ℂ)) = _
        field_simp [hkc, hz0, hz1]; ring
      rw [halg, norm_mul, norm_two_pi_I, norm_div, norm_one, norm_mul,
        norm_two_complex]
      calc
        2 * Real.pi * (1 / (2 * ‖1 - z‖)) ≤ 2 * Real.pi * (1 / (2 * (R / 2))) := by gcongr
        _ = (2 * Real.pi * 1) / R := by ring
        _ ≤ K / R := by
              dsimp [K]; gcongr; linarith [div_nonneg (norm_nonneg lam) (norm_nonneg (k : ℂ))]
  exact ⟨circleGaugeMat k lam 0 ((R : ℂ) * I), C, hC_unit, hA'_cont,
    entry_norm_le_of_diff hBM₀
      (fun t ht i j ↦ (hdiff t ht i j).trans (div_le_self hK0 (by linarith))),
    fun t ht i j ↦ (hdiff t ht i j).trans hK_R, hA'_conj⟩

end SingularityInfinity

section Sl2NormalizationAndKimura

private noncomputable def zmodUnitHom (n : ℕ) (u : ℂˣ) (hu : u ^ n = 1) :
    Multiplicative (ZMod n) →* ℂˣ :=
  let f : ℤ →+ Additive ℂˣ :=
    { toFun := fun m ↦ Additive.ofMul (u ^ m)
      map_zero' := by change Additive.ofMul (u ^ (0 : ℤ)) = Additive.ofMul 1; rw [zpow_zero]
      map_add' := fun x y ↦ by simp [zpow_add] }
  have hf : f n = 0 := by
    change Additive.ofMul (u ^ (n : ℤ)) = Additive.ofMul 1
    rw [zpow_natCast, hu]
  let g : ZMod n →+ Additive ℂˣ := ZMod.lift n ⟨f, hf⟩
  { toFun := fun x ↦ Additive.toMul (g (Multiplicative.toAdd x))
    map_one' := by
      change Additive.toMul (g (Multiplicative.toAdd 1)) = 1
      rw [toAdd_one, map_zero]; rfl
    map_mul' := fun x y ↦ by simp [g, map_add] }

private lemma zmodUnitHom_ofAdd_one (n : ℕ) (u : ℂˣ) (hu : u ^ n = 1) :
    zmodUnitHom n u hu (Multiplicative.ofAdd (1 : ZMod n)) = u := by
  dsimp [zmodUnitHom]
  have h1 : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := by simp
  rw [h1]
  change Additive.toMul (ZMod.lift n _ ((1 : ℤ) : ZMod n)) = u
  rw [ZMod.lift_coe]
  simp

private lemma exp_neg_pi_I_div_pow (k : ℤ) (hk : k ≠ 0) :
    (Complex.exp (-(Real.pi * I) / (k : ℂ))) ^ (2 * k.natAbs) = 1 := by
  have hkn : (k.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
  rw [← Complex.exp_nat_mul]
  rcases Int.natAbs_eq k with hpos | hneg
  · have hk_eq : (k : ℂ) = (k.natAbs : ℂ) := by rw [← Int.cast_natCast, ← hpos]
    have harg : ((2 * k.natAbs : ℕ) : ℂ) * (-(Real.pi * I) / (k : ℂ)) = -(2 * Real.pi * I) := by
      push_cast; rw [hk_eq]; field_simp [hkn]
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  · have hk_eq : (k : ℂ) = -(k.natAbs : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg, ← hneg]
    have harg : ((2 * k.natAbs : ℕ) : ℂ) * (-(Real.pi * I) / (k : ℂ)) = 2 * Real.pi * I := by
      push_cast; rw [hk_eq]; field_simp [hkn]
    rw [harg, Complex.exp_two_pi_mul_I]

/-- **Kimura Reduction from Lifted Hypergeometric Monodromy**: for $k \in \mathbb{Z} \setminus
\{0, 2, -2\}$, if the image of `Dynamics.liftingSubgroup k` under `Dynamics.yoshidaMonodromyHom`
is virtually abelian in $\mathrm{GL}_2(\mathbb{C})$, then $\lambda$ belongs to
`Dynamics.InMoralesRamisTable k`. -/
theorem inMoralesRamisTable_of_yoshidaMonodromy_virtuallyAbelian
    {k : ℤ} (hk : k ≠ 0) (hk2 : k ≠ 2) (hkn2 : k ≠ -2) {lam : ℂ}
    (hva : ∃ A : Subgroup (Subgroup.map (yoshidaMonodromyHom hk lam) (liftingSubgroup k)),
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
      Finite ((Subgroup.map (yoshidaMonodromyHom hk lam) (liftingSubgroup k)) ⧸ A)) :
    InMoralesRamisTable k lam := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  obtain ⟨nu, hnu⟩ := exists_yoshidaExponent hk lam
  have htd0 := trace_det_yoshidaMonodromy0 hk lam
  have htd1 := trace_det_yoshidaMonodromy1 hk lam
  have htd01 := trace_det_yoshidaMonodromy1_mul_0 hk hnu
  let s₀ : ℂ := Complex.exp (-(Real.pi * I) / (k : ℂ))
  let s₁ : ℂ := I
  let M₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨s₀ • yoshidaMonodromy0 k lam, by
      rw [Matrix.det_smul, Fintype.card_fin, htd0.2]
      dsimp [s₀]
      rw [sq, ← Complex.exp_add, ← Complex.exp_add]
      have harg : -(Real.pi * I) / (k : ℂ) + -(Real.pi * I) / (k : ℂ) +
          2 * Real.pi * I / (k : ℂ) = 0 := by field_simp [hkc]; ring
      rw [harg, Complex.exp_zero]⟩
  let M₁ : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨s₁ • yoshidaMonodromy1 k lam, by
      rw [Matrix.det_smul, Fintype.card_fin, htd1.2]; simp [s₁]⟩
  have htr₀ : M₀.1.trace = 2 * Complex.cos (Real.pi / (k : ℂ)) := by
    change (s₀ • yoshidaMonodromy0 k lam).trace = _
    rw [Matrix.trace_smul, smul_eq_mul, htd0.1, Complex.cos]
    dsimp [s₀]
    rw [mul_add, mul_one, ← Complex.exp_add]
    have h1 : -(Real.pi * I) / (k : ℂ) = -((Real.pi : ℂ) / (k : ℂ)) * I := by ring
    have h2 : -(Real.pi * I) / (k : ℂ) + 2 * Real.pi * I / (k : ℂ) =
        (Real.pi : ℂ) / (k : ℂ) * I := by field_simp [hkc]; ring
    rw [h2, h1]; ring
  have htr₁ : M₁.1.trace = 0 := by
    change (s₁ • yoshidaMonodromy1 k lam).trace = 0
    rw [Matrix.trace_smul, smul_eq_mul, htd1.1, mul_zero]
  have htr₀₁ : (M₀.1 * M₁.1).trace = 2 * Complex.cos (Real.pi * nu) := by
    rw [Matrix.trace_mul_comm M₀.1 M₁.1]
    change ((s₁ • yoshidaMonodromy1 k lam) * (s₀ • yoshidaMonodromy0 k lam)).trace = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, htd01.1]
    let a : ℂ := ((1 / 2 - 1 / (k : ℂ)) + nu) / 2
    let b : ℂ := ((1 / 2 - 1 / (k : ℂ)) - nu) / 2
    have hI_exp : (I : ℂ) = Complex.exp ((Real.pi / 2 : ℂ) * I) := by
      rw [Complex.exp_mul_I]
      have harg : (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [harg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp
    have hs10 : s₁ * s₀ = Complex.exp (Real.pi * I * (a + b)) := by
      dsimp [s₁, s₀, a, b]
      conv_lhs => arg 1; rw [hI_exp]
      rw [← Complex.exp_add]; congr 1; field_simp [hkc]; ring
    rw [hs10, mul_add, ← Complex.exp_add, ← Complex.exp_add, Complex.cos]
    have he1 : Real.pi * I * (a + b) + -2 * Real.pi * I * a = -((Real.pi : ℂ) * nu) * I := by
      dsimp [a, b]; ring
    have he2 : Real.pi * I * (a + b) + -2 * Real.pi * I * b = (Real.pi : ℂ) * nu * I := by
      dsimp [a, b]; ring
    rw [he1, he2]; ring
  let ρM : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    FreeGroup.lift fun i ↦ if i = 0 then M₀ else M₁
  let u₀ : ℂˣ := Units.mk0 s₀ (Complex.exp_ne_zero _)
  let u₁ : ℂˣ := Units.mk0 s₁ Complex.I_ne_zero
  have hu₀_pow : u₀ ^ (2 * k.natAbs) = 1 := by
    apply Units.ext; simpa [u₀, s₀] using exp_neg_pi_I_div_pow k hk
  have hu₁_pow : u₁ ^ 4 = 1 := by
    apply Units.ext; change (I : ℂ) ^ 4 = 1
    have h : (I : ℂ) ^ 4 = ((I : ℂ) ^ 2) ^ 2 := by ring
    rw [h, Complex.I_sq]; norm_num
  let scQuot : Multiplicative (ZMod (2 * k.natAbs)) × Multiplicative (ZMod 4) →* ℂˣ :=
    { toFun := fun p ↦ zmodUnitHom (2 * k.natAbs) u₀ hu₀_pow p.1 * zmodUnitHom 4 u₁ hu₁_pow p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; exact mul_mul_mul_comm _ _ _ _ }
  let scHom : FreeGroup (Fin 2) →* ℂˣ := scQuot.comp (liftingHom k)
  let toScalarGL : ℂˣ →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    { toFun := fun u ↦
        ⟨(u : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
         ((u⁻¹ : ℂˣ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
         by simp [smul_smul], by simp [smul_smul]⟩
      map_one' := by apply Units.ext; simp
      map_mul' := fun u v ↦ by apply Units.ext; simp [smul_smul, mul_comm] }
  let prodGL : FreeGroup (Fin 2) →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    { toFun := fun w ↦ toScalarGL (scHom w) * yoshidaMonodromyHom hk lam w
      map_one' := by simp
      map_mul' := fun w₁ w₂ ↦ by
        apply Units.ext
        simp only [map_mul, Units.val_mul, toScalarGL, MonoidHom.coe_mk, OneHom.coe_mk]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul] }
  have hhom_eq : Matrix.SpecialLinearGroup.toGL.comp ρM = prodGL := by
    apply FreeGroup.ext_hom
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · apply Units.ext
      have hsc0 : (scHom (FreeGroup.of 0) : ℂ) = s₀ := by
        simp [scHom, scQuot, zmodUnitHom_ofAdd_one, u₀]
      have hL : ((Matrix.SpecialLinearGroup.toGL (ρM (FreeGroup.of 0)) :
          Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = M₀.1 := by
        simp [ρM]
      have hR : ((prodGL (FreeGroup.of 0) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = s₀ • yoshidaMonodromy0 k lam := by
        simp [prodGL, toScalarGL, hsc0]
      exact hL.trans hR.symm
    · apply Units.ext
      have hsc1 : (scHom (FreeGroup.of 1) : ℂ) = s₁ := by
        simp [scHom, scQuot, zmodUnitHom_ofAdd_one, u₁]
      have hL : ((Matrix.SpecialLinearGroup.toGL (ρM (FreeGroup.of 1)) :
          Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = M₁.1 := by
        simp [ρM]
      have hR : ((prodGL (FreeGroup.of 1) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = s₁ • yoshidaMonodromy1 k lam := by
        simp [prodGL, toScalarGL, hsc1]
      exact hL.trans hR.symm
  have hagree : ∀ w ∈ liftingSubgroup k,
      Matrix.SpecialLinearGroup.toGL (ρM w) = yoshidaMonodromyHom hk lam w := by
    intro w hw
    have h1 := DFunLike.congr_fun hhom_eq w
    have hsc : scHom w = 1 := by simp [scHom, show liftingHom k w = 1 from hw]
    simpa [prodGL, hsc] using h1
  let G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) := Subgroup.closure ({M₀, M₁} : Set _)
  have hrange_eq : ρM.range = G := by
    apply le_antisymm
    · rintro g ⟨w, rfl⟩
      induction w using FreeGroup.induction_on with
      | one => simp [G]
      | of i =>
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;> exact Subgroup.subset_closure (by simp [ρM])
      | inv_of i =>
        rw [map_inv]
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;>
          exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [ρM]))
      | mul x y hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact ⟨FreeGroup.of 0, by simp [ρM]⟩
      · exact ⟨FreeGroup.of 1, by simp [ρM]⟩
  let HM : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) := Subgroup.map ρM (liftingSubgroup k)
  let HA : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
    Subgroup.map (yoshidaMonodromyHom hk lam) (liftingSubgroup k)
  have hHM_le_G : HM ≤ G := by
    rw [← hrange_eq]; rintro g ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  have hHM_to_HA : ∀ g ∈ HM, Matrix.SpecialLinearGroup.toGL g ∈ HA := by
    rintro g ⟨w, hw, rfl⟩; exact ⟨w, hw, (hagree w hw).symm⟩
  let φ : HM →* HA :=
    { toFun := fun g ↦ ⟨Matrix.SpecialLinearGroup.toGL g.1, hHM_to_HA g.1 g.2⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun x y ↦ by apply Subtype.ext; simp }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective (congrArg Subtype.val hxy))
  obtain ⟨AA, hAA_ab, hAA_fin⟩ := hva
  let AM : Subgroup HM := AA.comap φ
  have hAM_ab : ∀ x ∈ AM, ∀ y ∈ AM, x * y = y * x := fun x hx y hy ↦
    hφ_inj (by rw [map_mul, map_mul]; exact hAA_ab _ hx _ hy)
  have hAM_fin : Finite (HM ⧸ AM) := by
    let ψ : HM ⧸ AM → HA ⧸ AA := fun q ↦
      Quotient.liftOn' q (fun x ↦ QuotientGroup.mk (φ x)) fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply] at hxy
        exact QuotientGroup.eq.mpr (by simpa [AM, map_mul, map_inv] using hxy)
    have hψ_inj : Function.Injective ψ := by
      intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn' with
      | h x =>
        induction q₂ using Quotient.inductionOn' with
        | h y =>
          have hrel := QuotientGroup.eq.mp hq
          exact QuotientGroup.eq.mpr (by simpa [AM, map_mul, map_inv] using hrel)
    exact Finite.of_injective ψ hψ_inj
  have hG_HM_fin : Finite (G ⧸ HM.subgroupOf G) := by
    have hF_fin : Finite (FreeGroup (Fin 2) ⧸ liftingSubgroup k) :=
      finite_quotient_liftingSubgroup hk
    let qmap : FreeGroup (Fin 2) ⧸ liftingSubgroup k → G ⧸ HM.subgroupOf G := fun q ↦
      Quotient.liftOn' q (fun w ↦ QuotientGroup.mk ⟨ρM w, hrange_eq ▸ ⟨w, rfl⟩⟩) fun w₁ w₂ hrel ↦ by
        rw [QuotientGroup.leftRel_apply] at hrel
        apply QuotientGroup.eq.mpr
        change (ρM w₁)⁻¹ * ρM w₂ ∈ HM
        rw [← map_inv, ← map_mul]
        exact ⟨w₁⁻¹ * w₂, hrel, rfl⟩
    have hqmap_surj : Function.Surjective qmap := by
      intro q
      induction q using Quotient.inductionOn' with
      | h g =>
        have hg : g.1 ∈ ρM.range := by rw [hrange_eq]; exact g.2
        obtain ⟨w, hw⟩ := hg
        refine ⟨QuotientGroup.mk w, ?_⟩
        change QuotientGroup.mk ⟨ρM w, _⟩ = QuotientGroup.mk g
        congr 1; exact Subtype.ext hw
    exact Finite.of_surjective qmap hqmap_surj
  let AG : Subgroup G := AM.map (Subgroup.inclusion hHM_le_G)
  have hAG_ab : ∀ x ∈ AG, ∀ y ∈ AG, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact Subtype.ext (congrArg (fun z : HM ↦ z.1) (hAM_ab x hx y hy))
  have hAG_fin : Finite (G ⧸ AG) := by
    let combine : (G ⧸ HM.subgroupOf G) × (HM ⧸ AM) → G ⧸ AG := fun p ↦
      QuotientGroup.mk (p.1.out * Subgroup.inclusion hHM_le_G p.2.out)
    have hcomb_surj : Function.Surjective combine := by
      intro q
      induction q using Quotient.inductionOn' with
      | h g =>
        let q₁ : G ⧸ HM.subgroupOf G := QuotientGroup.mk g
        have h1 : q₁.out⁻¹ * g ∈ HM.subgroupOf G := QuotientGroup.eq.mp (Quotient.out_eq' q₁)
        let h : HM := ⟨(q₁.out⁻¹ * g).1, h1⟩
        let q₂ : HM ⧸ AM := QuotientGroup.mk h
        have h2 : q₂.out⁻¹ * h ∈ AM := QuotientGroup.eq.mp (Quotient.out_eq' q₂)
        refine ⟨(q₁, q₂), ?_⟩
        apply QuotientGroup.eq.mpr
        refine ⟨q₂.out⁻¹ * h, h2, ?_⟩
        apply Subtype.ext
        change (q₂.out.1)⁻¹ * ((q₁.out.1)⁻¹ * g.1) = (q₁.out.1 * q₂.out.1)⁻¹ * g.1
        rw [mul_inv_rev, mul_assoc]
    exact Finite.of_surjective combine hcomb_surj
  have hkim := kimura_of_sl2_virtuallyAbelian hk hk2 hkn2 htr₀ htr₁ htr₀₁ ⟨AG, hAG_ab, hAG_fin⟩
  exact satisfiesKimuraYoshidaTable_iff_inMoralesRamisTable.mp ⟨hk, nu, hnu, hkim⟩

end Sl2NormalizationAndKimura

end Dynamics
