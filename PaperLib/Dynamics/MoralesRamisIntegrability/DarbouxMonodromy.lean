module

public import PaperLib.Dynamics.MoralesRamisIntegrability.Defs
public import PaperLib.Dynamics.MoralesRamisIntegrability.HypergeometricMonodromy
public import PaperLib.Dynamics.MoralesRamisIntegrability.LiouvilleIntegrability

import PaperLib.Dynamics.MoralesRamisIntegrability.HamiltonianFlow
import PaperLib.Dynamics.MoralesRamisIntegrability.HamiltonianVectorField
import PaperLib.Dynamics.MoralesRamisIntegrability.LinearOdeTransport
import PaperLib.Dynamics.MoralesRamisIntegrability.SymplecticStabilizer
import PaperLib.Dynamics.MoralesRamisIntegrability.ZiglinLemma
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Darboux-Curve Monodromy and Virtual Abelianity of Yoshida's Hypergeometric Group

This module bridges complex-meromorphic Liouville integrability of a degree-$k$ homogeneous
natural Hamiltonian $H(p, q) = \frac{1}{2}\sum p_i^2 + U(q)$ along a complex Darboux straight-line
integral curve $(\psi(t) c, \varphi(t) c)$ to virtual abelianity of the lifted monodromy subgroup
`Subgroup.map (yoshidaMonodromyHom hk lam) (liftingSubgroup k)` in $\mathrm{GL}_2(\mathbb{C})$.

## Main declarations

- `Dynamics.complexGrad_smul_darboux`: scaling law $\nabla U(\zeta c) = \zeta^{k - 1} c$ along a
  Darboux ray.
- `Dynamics.complexHessian_smul_apply`: scaling law $D^2 U(\zeta c)(v) = \zeta^{k - 2} D^2 U(c)(v)$
  for a degree-$k$ complex-homogeneous analytic potential on an open scaling cone.
- `Dynamics.virtuallyAbelian_yoshidaMonodromy_of_isMeromorphicallyIntegrable`: virtual abelianity
  of the image of `Dynamics.liftingSubgroup k` under `Dynamics.yoshidaMonodromyHom hk lam` for any
  Yoshida coefficient $\lambda$ at a complex Darboux point of a complex-meromorphically Liouville
  integrable homogeneous potential.
-/

@[expose] public section

namespace Dynamics

open Complex Set Metric
open scoped Topology Matrix

section HomogeneousHessian

/-- Along the complex scaling ray through a Darboux point $c \in \Omega \setminus \{0\}$ of a
degree-$k$ complex-homogeneous analytic potential $U$ on an open scaling cone $\Omega$, the
coordinate gradient scales as $\nabla U(\zeta c) = \zeta^{k - 1} c$. -/
theorem complexGrad_smul_darboux {n : ℕ} {k : ℤ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} (hdarb : IsDarbouxPoint U Ω c)
    {ζ : ℂ} (hζ : ζ ≠ 0) :
    complexGrad U (ζ • c) = ζ ^ (k - 1) • c := by
  ext i
  simp only [complexGrad_apply, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_smul_apply_of_isComplexHomogeneousOn hcone hhom hU hζ hdarb.mem (Pi.single i 1)]
  have hi := congrFun hdarb.complexGrad_eq i
  rw [complexGrad_apply] at hi
  rw [hi]

/-- Scaling law of the complex Hessian operator $D^2 U$: for a degree-$k$ complex-homogeneous
analytic potential $U$ on an open scaling cone $\Omega$,
$D^2 U(\zeta c)(v) = \zeta^{k - 2} D^2 U(c)(v)$ for all $\zeta \ne 0$, $c \in \Omega$, and
$v \in \mathbb{C}^n$. -/
theorem complexHessian_smul_apply {n : ℕ} {k : ℤ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} (hc : c ∈ Ω)
    {ζ : ℂ} (hζ : ζ ≠ 0) (v : Fin n → ℂ) :
    complexHessian U (ζ • c) v = ζ ^ (k - 2) • complexHessian U c v := by
  ext i
  simp only [complexHessian_apply, Pi.smul_apply, smul_eq_mul]
  let g : (Fin n → ℂ) → ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)) ∘ fderiv ℂ U
  have hg_hom : IsComplexHomogeneousOn (k - 1) g Ω :=
    fun μ hμ q hq ↦
      fderiv_smul_apply_of_isComplexHomogeneousOn hcone hhom hU hμ hq (Pi.single i 1)
  have hg_an : AnalyticOnNhd ℂ g Ω := fun q hq ↦
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt (fderiv ℂ U q)).comp
      ((hU.fderiv_of_isOpen hcone.isOpen) q hq)
  have hfd_g : ∀ q ∈ Ω, fderiv ℂ g q v = fderiv ℂ (fderiv ℂ U) q v (Pi.single i 1) := by
    intro q hq
    have hfd : HasFDerivAt g
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).comp
          (fderiv ℂ (fderiv ℂ U) q)) q :=
      (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).hasFDerivAt.comp q
        (((hU.fderiv_of_isOpen hcone.isOpen) q hq).differentiableAt.hasFDerivAt)
    rw [hfd.fderiv]
    rfl
  have hscale := fderiv_smul_apply_of_isComplexHomogeneousOn hcone hg_hom hg_an hζ hc v
  rw [hfd_g (ζ • c) (hcone.smul_mem hζ hc), hfd_g c hc] at hscale
  have hk2 : k - 1 - 1 = k - 2 := by ring
  rwa [hk2] at hscale

end HomogeneousHessian

section DarbouxLiftedLoops

private noncomputable def φStar (k : ℤ) : ℂ :=
  Complex.exp (Complex.log (1 / 2 : ℂ) / (k : ℂ))

private noncomputable def ψStar (k : ℤ) : ℂ :=
  Complex.exp (Complex.log (1 / (k : ℂ)) / 2)

private noncomputable def ω0 (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * I / (k : ℂ))

private noncomputable def ω0Unit (k : ℤ) : ℂˣ :=
  Units.mk0 (ω0 k) (Complex.exp_ne_zero _)

private lemma φStar_ne_zero (k : ℤ) : φStar k ≠ 0 :=
  Complex.exp_ne_zero _

private lemma ψStar_ne_zero (k : ℤ) : ψStar k ≠ 0 :=
  Complex.exp_ne_zero _

private lemma φStar_zpow {k : ℤ} (hk : k ≠ 0) : (φStar k) ^ k = (1 / 2 : ℂ) := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  dsimp [φStar]
  rw [← Complex.exp_int_mul]
  have harg : (k : ℂ) * (Complex.log (1 / 2 : ℂ) / (k : ℂ)) = Complex.log (1 / 2 : ℂ) := by
    field_simp [hkc]
  rw [harg, Complex.exp_log (by norm_num)]

private lemma ψStar_sq {k : ℤ} (hk : k ≠ 0) : (ψStar k) ^ 2 = 1 / (k : ℂ) := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  dsimp [ψStar]
  rw [← Complex.exp_nat_mul]
  have harg :
      ((2 : ℕ) : ℂ) * (Complex.log (1 / (k : ℂ)) / 2) = Complex.log (1 / (k : ℂ)) := by
    push_cast; ring
  rw [harg, Complex.exp_log (by simp [hkc])]

private lemma ω0_zpow {k : ℤ} (hk : k ≠ 0) : (ω0 k) ^ k = 1 := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  dsimp [ω0]
  rw [← Complex.exp_int_mul]
  have harg : (k : ℂ) * (2 * Real.pi * I / (k : ℂ)) = 2 * Real.pi * I := by
    field_simp [hkc]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma ω0Unit_pow_two_natAbs {k : ℤ} (hk : k ≠ 0) :
    (ω0Unit k) ^ (2 * k.natAbs) = 1 := by
  ext
  change (ω0 k) ^ (2 * k.natAbs) = 1
  have hkn : (k.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
  dsimp [ω0]
  rw [← Complex.exp_nat_mul]
  rcases Int.natAbs_eq k with hpos | hneg
  · have hk_eq : (k : ℂ) = (k.natAbs : ℂ) := by rw [← Int.cast_natCast, ← hpos]
    have harg : ((2 * k.natAbs : ℕ) : ℂ) * (2 * Real.pi * I / (k : ℂ)) =
        ((2 : ℕ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; rw [hk_eq]; field_simp [hkn]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  · have hk_eq : (k : ℂ) = -(k.natAbs : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg, ← hneg]
    have harg : ((2 * k.natAbs : ℕ) : ℂ) * (2 * Real.pi * I / (k : ℂ)) =
        -(((2 : ℕ) : ℂ) * (2 * Real.pi * I)) := by
      push_cast; rw [hk_eq]; field_simp [hkn]
    rw [harg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]

private def IsSheet (k : ℤ) (α β : ℂˣ) : Prop :=
  (α : ℂ) ^ k = 1 ∧ (β : ℂ) ^ 2 = 1

private lemma isSheet_one (k : ℤ) : IsSheet k 1 1 := by
  simp [IsSheet]

private lemma IsSheet.mul {k : ℤ} {α₁ β₁ α₂ β₂ : ℂˣ}
    (h₁ : IsSheet k α₁ β₁) (h₂ : IsSheet k α₂ β₂) :
    IsSheet k (α₁ * α₂) (β₁ * β₂) := by
  refine ⟨?_, ?_⟩
  · push_cast [Units.val_mul]
    rw [mul_zpow, h₁.1, h₂.1, mul_one]
  · push_cast [Units.val_mul]
    rw [mul_pow, h₁.2, h₂.2, mul_one]

private lemma IsSheet.inv {k : ℤ} {α β : ℂˣ} (h : IsSheet k α β) :
    IsSheet k α⁻¹ β⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [Units.val_inv_eq_inv_val, inv_zpow, h.1, inv_one]
  · rw [Units.val_inv_eq_inv_val, inv_pow, h.2, inv_one]

private noncomputable def sheetPt {n : ℕ} (k : ℤ) (c : Fin n → ℂ) (α β : ℂˣ) :
    (Fin n → ℂ) × (Fin n → ℂ) :=
  (((β : ℂ) * ψStar k) • c, ((α : ℂ) * φStar k) • c)

private noncomputable def sSheet (k : ℤ) (α β : ℂˣ) : ℂ :=
  (k : ℂ) * ((α : ℂ) * φStar k) ^ (k - 1) * ((β : ℂ) * ψStar k)

private lemma sSheet_ne_zero {k : ℤ} (hk : k ≠ 0) (α β : ℂˣ) : sSheet k α β ≠ 0 := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hα : (α : ℂ) * φStar k ≠ 0 := mul_ne_zero α.ne_zero (φStar_ne_zero k)
  have hβ : (β : ℂ) * ψStar k ≠ 0 := mul_ne_zero β.ne_zero (ψStar_ne_zero k)
  exact mul_ne_zero (mul_ne_zero hkc (zpow_ne_zero _ hα)) hβ

private def yoshidaEmbed {n : ℕ} (v : Fin n → ℂ) (s : ℂ) (x : Fin 2 → ℂ) :
    (Fin n → ℂ) × (Fin n → ℂ) :=
  ((s * x 1) • v, (x 0) • v)

private lemma yoshidaEmbed_injective {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0)
    {s : ℂ} (hs : s ≠ 0) : Function.Injective (yoshidaEmbed v s) := by
  have hi₀ : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hi₀
  intro x y hxy
  have hfst := congrFun (congrArg Prod.fst hxy) i₀
  have hsnd := congrFun (congrArg Prod.snd hxy) i₀
  simp only [yoshidaEmbed, Pi.smul_apply, smul_eq_mul] at hfst hsnd
  have hx0 : x 0 = y 0 := mul_right_cancel₀ hi₀ hsnd
  have hx1 : x 1 = y 1 := mul_left_cancel₀ hs (mul_right_cancel₀ hi₀ hfst)
  ext j
  fin_cases j
  · exact hx0
  · exact hx1

private lemma hasDerivWithinAt_matToPhaseCLM_apply {n : ℕ}
    {M : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    {t : ℝ} {s : Set ℝ} (w : (Fin n → ℂ) × (Fin n → ℂ))
    (hM : ∀ i j, HasDerivWithinAt (fun u ↦ M u i j) (M' i j) s t) :
    HasDerivWithinAt (fun u ↦ matToPhaseCLM (M u) w) (matToPhaseCLM M' w) s t := by
  have hvec : HasDerivWithinAt (fun u ↦ M u *ᵥ phaseEquiv n w)
      (M' *ᵥ phaseEquiv n w) s t := by
    rw [hasDerivWithinAt_pi]
    intro i
    have hsum : HasDerivWithinAt
        (fun u ↦ ∑ j : Fin n ⊕ Fin n, M u i j * phaseEquiv n w j)
        (∑ j : Fin n ⊕ Fin n, M' i j * phaseEquiv n w j) s t :=
      HasDerivWithinAt.fun_sum fun j _ ↦ (hM i j).mul_const (phaseEquiv n w j)
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_) ?_
    · simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
  have hL : HasFDerivAt (phaseEquiv n).symm
      ((phaseEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ) (M t *ᵥ phaseEquiv n w) :=
    ((phaseEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
  have hcomp := hL.comp_hasDerivWithinAt t hvec
  simpa [Function.comp_def, matToPhaseCLM_apply] using hcomp

private lemma hasDerivAt_cexp_real {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u ↦ Complex.exp (g u)) (g' * Complex.exp (g t)) t := by
  have h1 := ((Complex.hasDerivAt_exp (g t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hg
  have heq :
      (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (g t))).restrictScalars ℝ g' =
        g' * Complex.exp (g t) := smul_eq_mul g' _
  rwa [heq] at h1

private lemma hasDerivAt_clog_real {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hslit : g t ∈ Complex.slitPlane) :
    HasDerivAt (fun u ↦ Complex.log (g u)) (g' * (g t)⁻¹) t := by
  have h1 := ((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hg
  have heq :
      (ContinuousLinearMap.toSpanSingleton ℂ (g t)⁻¹).restrictScalars ℝ g' =
        g' * (g t)⁻¹ := smul_eq_mul g' _
  rwa [heq] at h1

private lemma hasDerivWithinAt_zpow_real {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {t : ℝ}
    (m : ℤ) (hf : HasDerivWithinAt f f' s t) (hft : f t ≠ 0) :
    HasDerivWithinAt (fun u ↦ f u ^ m) ((m : ℂ) * f t ^ (m - 1) * f') s t := by
  have hz := (hasDerivAt_zpow m (f t) (Or.inl hft)).hasFDerivAt.restrictScalars ℝ
  have hcomp := hz.comp_hasDerivWithinAt t hf
  have heq :
      (ContinuousLinearMap.toSpanSingleton ℂ ((m : ℂ) * f t ^ (m - 1))).restrictScalars ℝ f' =
        (m : ℂ) * f t ^ (m - 1) * f' := by
    change f' * ((m : ℂ) * f t ^ (m - 1)) = _
    ring
  simpa [Function.comp_def, heq] using hcomp

private lemma continuousOn_yoshidaSystem {k : ℤ} (hk : k ≠ 0) (lam : ℂ)
    {z z' : ℝ → ℂ} (hz_cont : ContinuousOn z (Icc 0 1)) (hz'_cont : ContinuousOn z' (Icc 0 1))
    (hz_ne0 : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0)
    (hz_ne1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - z t ≠ 0) :
    ∀ i j, ContinuousOn (fun t ↦ (z' t • yoshidaMatrix k lam (z t)) i j) (Icc 0 1) := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  intro i j
  have hY_cont : ContinuousOn (fun t ↦ yoshidaMatrix k lam (z t) i j) (Icc 0 1) := by
    fin_cases i <;> fin_cases j
    · change ContinuousOn (fun t ↦ yoshidaMatrix k lam (z t) 0 0) (Icc 0 1)
      simpa using continuousOn_const
    · change ContinuousOn (fun t ↦ yoshidaMatrix k lam (z t) 0 1) (Icc 0 1)
      simpa using continuousOn_const
    · change ContinuousOn (fun t ↦ yoshidaMatrix k lam (z t) 1 0) (Icc 0 1)
      simp only [yoshidaMatrix_10]
      refine continuousOn_const.div ?_ fun t ht ↦
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hkc) (hz_ne0 t ht)) (hz_ne1 t ht)
      exact (continuousOn_const.mul hz_cont).mul (continuousOn_const.sub hz_cont)
    · change ContinuousOn (fun t ↦ yoshidaMatrix k lam (z t) 1 1) (Icc 0 1)
      simp only [yoshidaMatrix_11]
      refine (continuousOn_const.sub (continuousOn_const.mul hz_cont)).neg.div
        (hz_cont.mul (continuousOn_const.sub hz_cont))
        fun t ht ↦ mul_ne_zero (hz_ne0 t ht) (hz_ne1 t ht)
  exact hz'_cont.mul hY_cont

/-- General variational intertwining lemma along any $C^1$ lifted curve $(\varphi, \psi, z)$ on
$[0, 1]$ satisfying $\varphi^k = z$ and $\psi^2 = \frac{2}{k}(1 - z)$: produces a holomorphic
local flow with symplectic differential $M_1$ preserving every complex-meromorphic first integral
and intertwining the Yoshida embedding with `pathMonodromy (yoshidaMatrix k lam) z z' 0 1`. -/
private theorem exists_darboux_lift_flow {n : ℕ} {k : ℤ} (hk : k ≠ 0)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω)
    {c v : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hv_eig : complexHessian U c v = lam • v)
    {φ ψ z φ' ψ' z' : ℝ → ℂ}
    (hφ_ne : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≠ 0)
    (hψ_ne : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ≠ 0)
    (hφ_pow : ∀ t ∈ Icc (0 : ℝ) 1, φ t ^ k = z t)
    (hψ_sq : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ^ 2 = (2 / (k : ℂ)) * (1 - z t))
    (hφ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t)
    (hψ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t)
    (hz_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hφ'_cont : ContinuousOn φ' (Icc 0 1))
    (hz'_cont : ContinuousOn z' (Icc 0 1)) :
    ∃ (Ψ : ((Fin n → ℂ) × (Fin n → ℂ)) → ((Fin n → ℂ) × (Fin n → ℂ)))
      (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
      IsSymplecticMatrix M ∧
      Ψ (ψ 0 • c, φ 0 • c) = (ψ 1 • c, φ 1 • c) ∧
      HasStrictFDerivAt Ψ (matToPhaseCLM M) (ψ 0 • c, φ 0 • c) ∧
      (∀ᶠ w in 𝓝 (ψ 0 • c, φ 0 • c), DifferentiableAt ℂ Ψ w) ∧
      (∀ {F : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
        {R : Set ((Fin n → ℂ) × (Fin n → ℂ))},
        IsComplexMeromorphicFirstIntegral (naturalHamiltonian U) F (complexPhaseDomain Ω) R →
        ∀ᶠ w in 𝓝 (ψ 0 • c, φ 0 • c), w ∈ R → Ψ w ∈ R → F (Ψ w) = F w) ∧
      (∀ x : Fin 2 → ℂ,
        matToPhaseCLM M (yoshidaEmbed v ((k : ℂ) * φ 0 ^ (k - 1) * ψ 0) x) =
          yoshidaEmbed v ((k : ℂ) * φ 1 ^ (k - 1) * ψ 1)
            (pathMonodromy (yoshidaMatrix k lam) z z' 0 1 *ᵥ x)) := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := fun t ht ↦ (hψ_d t ht).continuousWithinAt
  have hz_cont : ContinuousOn z (Icc 0 1) := fun t ht ↦ (hz_d t ht).continuousWithinAt
  have hz_ne0 : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0 := fun t ht ↦ by
    rw [← hφ_pow t ht]; exact zpow_ne_zero k (hφ_ne t ht)
  have hz_ne1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - z t ≠ 0 := fun t ht h0 ↦ by
    have hsq := hψ_sq t ht
    rw [h0, mul_zero] at hsq
    exact hψ_ne t ht (sq_eq_zero_iff.mp hsq)
  -- Differentiate φ^k = z and ψ^2 = (2/k)(1 - z) on [0, 1]
  have hzk : ∀ t ∈ Icc (0 : ℝ) 1, (k : ℂ) * φ t ^ (k - 1) * φ' t = z' t := by
    intro t ht
    have hd1 := hasDerivWithinAt_zpow_real k (hφ_d t ht) (hφ_ne t ht)
    have hd2 : HasDerivWithinAt (fun u ↦ φ u ^ k) (z' t) (Icc 0 1) t :=
      (hz_d t ht).congr (fun u hu ↦ hφ_pow u hu) (hφ_pow t ht)
    exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv (Icc 0 1) hd1 hd2
  have hψ_eq : ∀ t ∈ Icc (0 : ℝ) 1, ψ t * ψ' t = -(φ t ^ (k - 1) * φ' t) := by
    intro t ht
    have hd1 : HasDerivWithinAt (fun u ↦ ψ u ^ 2) (2 * ψ t * ψ' t) (Icc 0 1) t := by
      have h := (hψ_d t ht).pow 2
      convert h using 1; ring
    have hd2 : HasDerivWithinAt (fun u ↦ ψ u ^ 2) (-(2 / (k : ℂ)) * z' t) (Icc 0 1) t := by
      have h := ((hz_d t ht).const_sub (1 : ℂ)).const_mul (2 / (k : ℂ))
      have h' : HasDerivWithinAt (fun u ↦ (2 / (k : ℂ)) * (1 - z u))
          (-(2 / (k : ℂ)) * z' t) (Icc 0 1) t := by convert h using 1; ring
      exact h'.congr (fun u hu ↦ hψ_sq u hu) (hψ_sq t ht)
    have h2eq : 2 * ψ t * ψ' t = -(2 / (k : ℂ)) * z' t :=
      (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv (Icc 0 1) hd1 hd2
    rw [← hzk t ht] at h2eq
    have h2 : 2 * (ψ t * ψ' t) = 2 * -(φ t ^ (k - 1) * φ' t) := by
      calc 2 * (ψ t * ψ' t) = 2 * ψ t * ψ' t := by ring
        _ = -(2 / (k : ℂ)) * ((k : ℂ) * φ t ^ (k - 1) * φ' t) := h2eq
        _ = 2 * -(φ t ^ (k - 1) * φ' t) := by field_simp [hkc]
    exact mul_left_cancel₀ two_ne_zero h2
  -- Define curve Z(t) = (ψ(t) c, φ(t) c) and time-scaling μ(t) = φ'(t) / ψ(t)
  let μ : ℝ → ℂ := fun t ↦ φ' t / ψ t
  let Z : ℝ → (Fin n → ℂ) × (Fin n → ℂ) := fun t ↦ (ψ t • c, φ t • c)
  have hμ_cont : ContinuousOn μ (Icc 0 1) := hφ'_cont.div hψ_cont hψ_ne
  have hZ_mem : ∀ t ∈ Icc (0 : ℝ) 1, Z t ∈ complexPhaseDomain Ω := fun t ht ↦ by
    rw [mem_complexPhaseDomain_iff]
    exact hcone.smul_mem (hφ_ne t ht) hdarb.mem
  have hZ_d :
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (μ t • hamVec U (Z t)) (Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun u ↦ ψ u • c) (ψ' t • c) (Icc 0 1) t :=
      (hψ_d t ht).smul_const c
    have h2 : HasDerivWithinAt (fun u ↦ φ u • c) (φ' t • c) (Icc 0 1) t :=
      (hφ_d t ht).smul_const c
    have hprod := h1.prodMk h2
    have hvec_eq : μ t • hamVec U (Z t) = (ψ' t • c, φ' t • c) := by
      have hψt : ψ t ≠ 0 := hψ_ne t ht
      have hfst : μ t • (hamVec U (Z t)).1 = ψ' t • c := by
        rw [hamVec_fst]
        change μ t • (-complexGrad U (φ t • c)) = ψ' t • c
        rw [complexGrad_smul_darboux hcone hhom hU hdarb (hφ_ne t ht), smul_neg,
          smul_smul, ← neg_smul]
        congr 1
        dsimp [μ]
        have hmul := hψ_eq t ht
        field_simp [hψt]
        linear_combination -hmul
      have hsnd : μ t • (hamVec U (Z t)).2 = φ' t • c := by
        rw [hamVec_snd]
        change μ t • (ψ t • c) = φ' t • c
        rw [smul_smul]
        congr 1
        dsimp [μ]
        field_simp [hψt]
      exact Prod.ext hfst hsnd
    rwa [← hvec_eq] at hprod
  -- Obtain Hamiltonian flow and variational matrix M along Z
  obtain ⟨r, Φ, M, hr_pos, hΦZ, _hΦ0, hΦ_hol, hΦ_d, hM0, hMd, hMsymp, hΦ_inv⟩ :=
    exists_hamFlow_along_curve hcone.isOpen hU hμ_cont hZ_mem hZ_d
  refine ⟨Φ 1, M 1, hMsymp, hΦZ 1 (right_mem_Icc.mpr zero_le_one), hΦ_d, ?_, ?_, ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with w hw
    exact hΦ_hol w hw
  · intro F R hFI
    exact hΦ_inv hFI
  -- Prove variational intertwining via Grönwall uniqueness on [0, 1]
  intro x
  let s : ℝ → ℂ := fun t ↦ (k : ℂ) * φ t ^ (k - 1) * ψ t
  let A_y : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ z' t • yoshidaMatrix k lam (z t)
  have hAy_cont : ∀ i j, ContinuousOn (fun t ↦ A_y t i j) (Icc 0 1) :=
    continuousOn_yoshidaSystem hk lam hz_cont hz'_cont hz_ne0 hz_ne1
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fundMatSol A_y 0 1
  have hY0 : Y 0 = 1 := fundMatSol_initial A_y 0 1
  have hYd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun u ↦ Y u i j) ((A_y t * Y t) i j) (Icc 0 1) t :=
    fundMatSol_hasDerivWithinAt zero_le_one hAy_cont
  -- Continuous linear ODE operator A_ham(t) = μ(t) • hamMatrix U (φ(t) • c)
  let A_ham :
      ℝ → ((Fin n → ℂ) × (Fin n → ℂ)) →L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) :=
    fun t ↦ μ t • matToPhaseCLM (hamMatrix U (φ t • c))
  have hAham_cont : ContinuousOn A_ham (Icc 0 1) := by
    have hZ_cont : ContinuousOn Z (Icc 0 1) := fun t ht ↦ (hZ_d t ht).continuousWithinAt
    have hfd_cont : ContinuousOn (fun t ↦ fderiv ℂ (hamVec U) (Z t)) (Icc 0 1) :=
      ((analyticOnNhd_hamVec hcone.isOpen hU).fderiv_of_isOpen
        (isOpen_complexPhaseDomain hcone.isOpen)).continuousOn.comp hZ_cont hZ_mem
    have hmat_cont :
        ContinuousOn (fun t ↦ matToPhaseCLM (hamMatrix U (φ t • c))) (Icc 0 1) := by
      refine hfd_cont.congr fun t ht ↦ ?_
      exact (hasStrictFDerivAt_hamVec hcone.isOpen hU (hZ_mem t ht)).hasFDerivAt.fderiv.symm
    exact hμ_cont.smul hmat_cont
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hAham_cont
  let L : ℝ := max L₀ 0
  have hL_nonneg : 0 ≤ L := le_max_right _ _
  have hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w₁ ∈ (Set.univ : Set ((Fin n → ℂ) × (Fin n → ℂ))),
      ∀ w₂ ∈ (Set.univ : Set ((Fin n → ℂ) × (Fin n → ℂ))),
        ‖A_ham t w₁ - A_ham t w₂‖ ≤ L * ‖w₁ - w₂‖ := by
    intro t ht w₁ _ w₂ _
    rw [← map_sub]
    calc ‖A_ham t (w₁ - w₂)‖
        ≤ ‖A_ham t‖ * ‖w₁ - w₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_right ((hL₀ t ht).trans (le_max_left _ _)) (norm_nonneg _)
  let u₁ : ℝ → (Fin n → ℂ) × (Fin n → ℂ) :=
    fun t ↦ matToPhaseCLM (M t) (yoshidaEmbed v (s 0) x)
  let u₂ : ℝ → (Fin n → ℂ) × (Fin n → ℂ) :=
    fun t ↦ yoshidaEmbed v (s t) (Y t *ᵥ x)
  have hu₁_d :
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u₁ (A_ham t (u₁ t)) (Icc 0 1) t := by
    intro t ht
    have h := hasDerivWithinAt_matToPhaseCLM_apply (yoshidaEmbed v (s 0) x) (hMd t ht)
    have hrhs : matToPhaseCLM (μ t • hamMatrix U (Z t).2 * M t) (yoshidaEmbed v (s 0) x) =
        A_ham t (u₁ t) := by
      rw [Matrix.smul_mul, matToPhaseCLM_smul, matToPhaseCLM_mul]
      rfl
    rwa [hrhs] at h
  have hu₂_d :
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u₂ (A_ham t (u₂ t)) (Icc 0 1) t := by
    intro t ht
    have hφt : φ t ≠ 0 := hφ_ne t ht
    have hψt : ψ t ≠ 0 := hψ_ne t ht
    have hzt0 : z t ≠ 0 := hz_ne0 t ht
    have hzt1 : 1 - z t ≠ 0 := hz_ne1 t ht
    have hs_d : HasDerivWithinAt s
        ((k : ℂ) * (((k - 1 : ℤ) : ℂ) * φ t ^ (k - 1 - 1) * φ' t) * ψ t +
          (k : ℂ) * φ t ^ (k - 1) * ψ' t) (Icc 0 1) t := by
      have h1 := (hasDerivWithinAt_zpow_real (k - 1) (hφ_d t ht) hφt).const_mul (k : ℂ)
      exact h1.mul (hψ_d t ht)
    have hy_d : ∀ j : Fin 2, HasDerivWithinAt (fun u ↦ (Y u *ᵥ x) j)
        ((A_y t *ᵥ (Y t *ᵥ x)) j) (Icc 0 1) t := by
      intro j
      have h0 := (hYd t ht j 0).mul_const (x 0)
      have h1 := (hYd t ht j 1).mul_const (x 1)
      have hadd := h0.add h1
      have hderiv_eq : (A_y t * Y t) j 0 * x 0 + (A_y t * Y t) j 1 * x 1 =
          (A_y t *ᵥ (Y t *ᵥ x)) j := by
        rw [Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hderiv_eq] at hadd
      refine hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_) ?_
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hfst_d := (hs_d.mul (hy_d 1)).smul_const v
    have hsnd_d := (hy_d 0).smul_const v
    have hprod_d := hfst_d.prodMk hsnd_d
    -- Algebraic identities connecting s', yoshidaMatrix, and hamMatrix along Z(t)
    have hzk_t := hzk t ht
    have hψ_t := hψ_eq t ht
    have hφ_pow_t := hφ_pow t ht
    have hψ_sq_t := hψ_sq t ht
    have hs_mul_z' : s t * z' t / (z t * (1 - z t)) =
        2 * (k : ℂ) * φ t ^ (k - 2) * φ' t / ψ t := by
      have h1z : 1 - z t = (k : ℂ) / 2 * ψ t ^ 2 := by
        rw [hψ_sq_t]; field_simp [hkc]
      have hsz : s t * z' t = (k : ℂ) ^ 2 * φ t ^ (k - 2) * z t * ψ t * φ' t := by
        dsimp [s]
        rw [← hzk_t, ← hφ_pow_t]
        have h2k : φ t ^ (k - 1) * φ t ^ (k - 1) = φ t ^ (k - 2) * φ t ^ k := by
          rw [← zpow_add₀ hφt, ← zpow_add₀ hφt]; congr 1; ring
        calc (k : ℂ) * φ t ^ (k - 1) * ψ t * ((k : ℂ) * φ t ^ (k - 1) * φ' t)
            = (k : ℂ) ^ 2 * (φ t ^ (k - 1) * φ t ^ (k - 1)) * ψ t * φ' t := by ring
          _ = (k : ℂ) ^ 2 * (φ t ^ (k - 2) * φ t ^ k) * ψ t * φ' t := by rw [h2k]
          _ = (k : ℂ) ^ 2 * φ t ^ (k - 2) * φ t ^ k * ψ t * φ' t := by ring
      rw [hsz, h1z]
      field_simp [hkc, hzt0, hψt]
    have hA11_cancel :
        ((k : ℂ) * (((k - 1 : ℤ) : ℂ) * φ t ^ (k - 1 - 1) * φ' t) * ψ t +
          (k : ℂ) * φ t ^ (k - 1) * ψ' t) +
        s t * (z' t * yoshidaMatrix k lam (z t) 1 1) = 0 := by
      rw [yoshidaMatrix_11]
      have hterm2 : s t * (z' t * (-((1 - 1 / (k : ℂ)) - (3 / 2 - 1 / (k : ℂ)) * z t) /
          (z t * (1 - z t)))) =
          -(2 * (k : ℂ) * φ t ^ (k - 2) * φ' t / ψ t) *
            ((1 - 1 / (k : ℂ)) - (3 / 2 - 1 / (k : ℂ)) * z t) := by
        have hrew : s t * (z' t * (-((1 - 1 / (k : ℂ)) - (3 / 2 - 1 / (k : ℂ)) * z t) /
            (z t * (1 - z t)))) =
            -(s t * z' t / (z t * (1 - z t))) *
              ((1 - 1 / (k : ℂ)) - (3 / 2 - 1 / (k : ℂ)) * z t) := by ring
        rw [hrew, hs_mul_z']
      rw [hterm2]
      have hk2 : k - 1 - 1 = k - 2 := by ring
      rw [hk2]
      have hψ'_val : ψ' t = -(φ t ^ (k - 1) * φ' t) / ψ t := by
        field_simp [hψt]; rw [mul_comm]; exact hψ_t
      have h2k : φ t ^ (k - 1) * φ t ^ (k - 1) = φ t ^ (k - 2) * z t := by
        rw [← hφ_pow_t, ← zpow_add₀ hφt, ← zpow_add₀ hφt]; congr 1; ring
      rw [hψ'_val]
      have hnum : (k : ℂ) * (((k - 1 : ℤ) : ℂ) * φ t ^ (k - 2) * φ' t) * ψ t +
          (k : ℂ) * φ t ^ (k - 1) * (-(φ t ^ (k - 1) * φ' t) / ψ t) =
          (k : ℂ) * φ t ^ (k - 2) * φ' t / ψ t *
            (((k : ℂ) - 1) * ψ t ^ 2 - z t) := by
        have hsplit : (k : ℂ) * φ t ^ (k - 1) * (-(φ t ^ (k - 1) * φ' t) / ψ t) =
            -((k : ℂ) * (φ t ^ (k - 1) * φ t ^ (k - 1)) * φ' t / ψ t) := by ring
        rw [hsplit, h2k]
        push_cast
        field_simp [hψt]
        ring
      rw [hnum, hψ_sq_t]
      field_simp [hkc, hψt]
      ring
    have hA10_eq : s t * (z' t * yoshidaMatrix k lam (z t) 1 0) =
        -(μ t * φ t ^ (k - 2) * lam) := by
      rw [yoshidaMatrix_10]
      have hrew : s t * (z' t * (-lam / (2 * (k : ℂ) * z t * (1 - z t)))) =
          (s t * z' t / (z t * (1 - z t))) * (-lam / (2 * (k : ℂ))) := by
        field_simp [hkc, hzt0, hzt1]
      rw [hrew, hs_mul_z']
      dsimp [μ]
      field_simp [hkc, hψt]
    have hy0_eq : (A_y t *ᵥ (Y t *ᵥ x)) 0 = μ t * (s t * (Y t *ᵥ x) 1) := by
      simp only [A_y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, yoshidaMatrix_00, yoshidaMatrix_01, mul_zero, zero_mul, zero_add, mul_one]
      dsimp [μ, s]
      rw [← hzk_t]
      field_simp [hψt]
    have hy1_eq :
        ((k : ℂ) * (((k - 1 : ℤ) : ℂ) * φ t ^ (k - 1 - 1) * φ' t) * ψ t +
          (k : ℂ) * φ t ^ (k - 1) * ψ' t) * (Y t *ᵥ x) 1 +
          s t * (A_y t *ᵥ (Y t *ᵥ x)) 1 =
        -(μ t * (φ t ^ (k - 2) * lam * (Y t *ᵥ x) 0)) := by
      have hAy1 : (A_y t *ᵥ (Y t *ᵥ x)) 1 =
          z' t * yoshidaMatrix k lam (z t) 1 0 * (Y t *ᵥ x) 0 +
            z' t * yoshidaMatrix k lam (z t) 1 1 * (Y t *ᵥ x) 1 := by
        simp [A_y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hAy1]
      calc ((k : ℂ) * (((k - 1 : ℤ) : ℂ) * φ t ^ (k - 1 - 1) * φ' t) * ψ t +
              (k : ℂ) * φ t ^ (k - 1) * ψ' t) * (Y t *ᵥ x) 1 +
            s t * (z' t * yoshidaMatrix k lam (z t) 1 0 * (Y t *ᵥ x) 0 +
              z' t * yoshidaMatrix k lam (z t) 1 1 * (Y t *ᵥ x) 1)
          = (((k : ℂ) * (((k - 1 : ℤ) : ℂ) * φ t ^ (k - 1 - 1) * φ' t) * ψ t +
              (k : ℂ) * φ t ^ (k - 1) * ψ' t) +
              s t * (z' t * yoshidaMatrix k lam (z t) 1 1)) * (Y t *ᵥ x) 1 +
            (s t * (z' t * yoshidaMatrix k lam (z t) 1 0)) * (Y t *ᵥ x) 0 := by ring
        _ = 0 * (Y t *ᵥ x) 1 + (-(μ t * φ t ^ (k - 2) * lam)) * (Y t *ᵥ x) 0 := by
              rw [hA11_cancel, hA10_eq]
        _ = -(μ t * (φ t ^ (k - 2) * lam * (Y t *ᵥ x) 0)) := by ring
    have hrhs_eq :
        ((((k : ℂ) * (((k - 1 : ℤ) : ℂ) * φ t ^ (k - 1 - 1) * φ' t) * ψ t +
            (k : ℂ) * φ t ^ (k - 1) * ψ' t) * (Y t *ᵥ x) 1 +
            s t * (A_y t *ᵥ (Y t *ᵥ x)) 1) • v,
          (A_y t *ᵥ (Y t *ᵥ x)) 0 • v) = A_ham t (u₂ t) := by
      rw [hy1_eq, hy0_eq]
      dsimp [A_ham, u₂, yoshidaEmbed]
      rw [smul_apply, matToPhaseCLM_hamMatrix_apply, map_smul,
        complexHessian_smul_apply hcone hhom hU hdarb.mem hφt v, hv_eig]
      apply Prod.ext
      · simp only [Prod.smul_fst, smul_smul, ← neg_smul]
        congr 1; ring
      · simp only [Prod.smul_snd, smul_smul]
    rwa [hrhs_eq] at hprod_d
  have hdist := gronwall_ode_dist (f := fun t w ↦ A_ham t w) (S := fun _ ↦ Set.univ)
    hL_nonneg hlip (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hu₁_d hu₂_d 1
    (right_mem_Icc.mpr zero_le_one)
  have hu0 : u₁ 0 = u₂ 0 := by
    change matToPhaseCLM (M 0) (yoshidaEmbed v (s 0) x) = yoshidaEmbed v (s 0) (Y 0 *ᵥ x)
    rw [hM0, hY0, matToPhaseCLM_one, Matrix.one_mulVec]
  rw [hu0, sub_self, norm_zero, zero_mul] at hdist
  have h1eq : u₁ 1 = u₂ 1 := sub_eq_zero.mp (norm_le_zero_iff.mp hdist)
  exact h1eq

/-- Time-reversal helper for `exists_darboux_lift_flow`: reversing a lifted curve over $[0, 1]$
yields a local Hamiltonian flow from the endpoint back to the startpoint whose intertwined
Yoshida monodromy matrix is the inverse of the forward matrix. -/
private theorem exists_darboux_lift_reverse {n : ℕ} {k : ℤ} (hk : k ≠ 0)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω)
    {c v : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hv_eig : complexHessian U c v = lam • v)
    {φ ψ z φ' ψ' z' : ℝ → ℂ}
    (hφ_ne : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≠ 0)
    (hψ_ne : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ≠ 0)
    (hφ_pow : ∀ t ∈ Icc (0 : ℝ) 1, φ t ^ k = z t)
    (hψ_sq : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ^ 2 = (2 / (k : ℂ)) * (1 - z t))
    (hφ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t)
    (hψ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t)
    (hz_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hφ'_cont : ContinuousOn φ' (Icc 0 1))
    (hz'_cont : ContinuousOn z' (Icc 0 1))
    {Yfwd : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hYfwd : (Yfwd : Matrix (Fin 2) (Fin 2) ℂ) =
      pathMonodromy (yoshidaMatrix k lam) z z' 0 1) :
    ∃ (Ψ : ((Fin n → ℂ) × (Fin n → ℂ)) → ((Fin n → ℂ) × (Fin n → ℂ)))
      (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
      IsSymplecticMatrix M ∧
      Ψ (ψ 1 • c, φ 1 • c) = (ψ 0 • c, φ 0 • c) ∧
      HasStrictFDerivAt Ψ (matToPhaseCLM M) (ψ 1 • c, φ 1 • c) ∧
      (∀ᶠ w in 𝓝 (ψ 1 • c, φ 1 • c), DifferentiableAt ℂ Ψ w) ∧
      (∀ {F : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
        {R : Set ((Fin n → ℂ) × (Fin n → ℂ))},
        IsComplexMeromorphicFirstIntegral (naturalHamiltonian U) F (complexPhaseDomain Ω) R →
        ∀ᶠ w in 𝓝 (ψ 1 • c, φ 1 • c), w ∈ R → Ψ w ∈ R → F (Ψ w) = F w) ∧
      (∀ x : Fin 2 → ℂ,
        matToPhaseCLM M (yoshidaEmbed v ((k : ℂ) * φ 1 ^ (k - 1) * ψ 1) x) =
          yoshidaEmbed v ((k : ℂ) * φ 0 ^ (k - 1) * ψ 0)
            ((Yfwd⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) *ᵥ x)) := by
  have hmap : MapsTo (fun u : ℝ ↦ 1 - u) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrev_cont : ContinuousOn (fun u : ℝ ↦ 1 - u) (Icc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hrev_d : ∀ t : ℝ, HasDerivWithinAt (fun u : ℝ ↦ 1 - u) (-1) (Icc 0 1) t := fun t ↦
    ((hasDerivAt_id t).const_sub (1 : ℝ)).hasDerivWithinAt
  have hcomp_d : ∀ {g g' : ℝ → ℂ},
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun u ↦ g (1 - u)) (-g' (1 - t)) (Icc 0 1) t := by
    intro g g' hg t ht
    have h := (hg (1 - t) (hmap ht)).scomp t (hrev_d t) hmap
    simpa [Function.comp_def] using h
  obtain ⟨Ψ, M, hMs, hΨ_end, hΨ_d, hΨ_hol, hΨ_inv, hinter⟩ :=
    exists_darboux_lift_flow hk hcone hhom hU hdarb hv_eig
      (φ := fun t ↦ φ (1 - t)) (ψ := fun t ↦ ψ (1 - t)) (z := fun t ↦ z (1 - t))
      (φ' := fun t ↦ -φ' (1 - t)) (ψ' := fun t ↦ -ψ' (1 - t)) (z' := fun t ↦ -z' (1 - t))
      (fun t ht ↦ hφ_ne (1 - t) (hmap ht))
      (fun t ht ↦ hψ_ne (1 - t) (hmap ht))
      (fun t ht ↦ hφ_pow (1 - t) (hmap ht))
      (fun t ht ↦ hψ_sq (1 - t) (hmap ht))
      (hcomp_d hφ_d) (hcomp_d hψ_d) (hcomp_d hz_d)
      (hφ'_cont.comp hrev_cont hmap).neg
      (hz'_cont.comp hrev_cont hmap).neg
  -- Relate the reversed pathMonodromy to Yfwd⁻¹ via fundMat_reverse_mul
  have hz_cont : ContinuousOn z (Icc 0 1) := fun t ht ↦ (hz_d t ht).continuousWithinAt
  have hz_ne0 : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0 := fun t ht ↦ by
    rw [← hφ_pow t ht]; exact zpow_ne_zero k (hφ_ne t ht)
  have hz_ne1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - z t ≠ 0 := fun t ht h0 ↦ by
    have hsq := hψ_sq t ht
    rw [h0, mul_zero] at hsq
    exact hψ_ne t ht (sq_eq_zero_iff.mp hsq)
  have hAfwd_cont : ∀ i j,
      ContinuousOn (fun t ↦ (z' t • yoshidaMatrix k lam (z t)) i j) (Icc 0 1) :=
    continuousOn_yoshidaSystem hk lam hz_cont hz'_cont hz_ne0 hz_ne1
  have hmul1 :
      pathMonodromy (yoshidaMatrix k lam) (fun t ↦ z (1 - t)) (fun t ↦ -z' (1 - t)) 0 1 *
        pathMonodromy (yoshidaMatrix k lam) z z' 0 1 = 1 := by
    have hrev := fundMat_reverse_mul (A := fun t ↦ z' t • yoshidaMatrix k lam (z t))
      zero_le_one hAfwd_cont
    have heq : (fun t : ℝ ↦ (-z' (1 - t)) • yoshidaMatrix k lam (z (1 - t))) =
        (fun t : ℝ ↦ -(z' (0 + 1 - t) • yoshidaMatrix k lam (z (0 + 1 - t)))) := by
      ext t i j; simp
    change fundMat (fun t ↦ (-z' (1 - t)) • yoshidaMatrix k lam (z (1 - t))) 0 1 *
      fundMat (fun t ↦ z' t • yoshidaMatrix k lam (z t)) 0 1 = 1
    rw [heq]
    exact hrev
  have hYrev_eq :
      pathMonodromy (yoshidaMatrix k lam) (fun t ↦ z (1 - t)) (fun t ↦ -z' (1 - t)) 0 1 =
        (Yfwd⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    have hmul_inv : (Yfwd : Matrix (Fin 2) (Fin 2) ℂ) *
        (Yfwd⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc pathMonodromy (yoshidaMatrix k lam) (fun t ↦ z (1 - t)) (fun t ↦ -z' (1 - t)) 0 1
        = pathMonodromy (yoshidaMatrix k lam) (fun t ↦ z (1 - t)) (fun t ↦ -z' (1 - t)) 0 1 *
            ((Yfwd : Matrix (Fin 2) (Fin 2) ℂ) *
              (Yfwd⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ)) := by
              rw [hmul_inv, Matrix.mul_one]
      _ = (pathMonodromy (yoshidaMatrix k lam) (fun t ↦ z (1 - t)) (fun t ↦ -z' (1 - t)) 0 1 *
            pathMonodromy (yoshidaMatrix k lam) z z' 0 1) *
            (Yfwd⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
              rw [← Matrix.mul_assoc, hYfwd]
      _ = (Yfwd⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) := by rw [hmul1, Matrix.one_mul]
  have hsub0 : (1 : ℝ) - 0 = 1 := sub_zero 1
  have hsub1 : (1 : ℝ) - 1 = 0 := sub_self 1
  rw [hsub0] at hΨ_end hΨ_d hΨ_hol hinter
  rw [hsub1] at hΨ_end hinter
  refine ⟨Ψ, M, hMs, hΨ_end, hΨ_d, hΨ_hol, ?_, fun x ↦ ?_⟩
  · intro F R hFI
    have hi := hΨ_inv hFI
    rwa [hsub0] at hi
  · rw [← hYrev_eq]
    exact hinter x

private lemma hasDerivAt_exp_twoPiI_local (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (2 * Real.pi * I * (u : ℂ)))
      (2 * Real.pi * I * Complex.exp (2 * Real.pi * I * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (2 * Real.pi * I) * (u : ℂ)) (2 * Real.pi * I) t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul (2 * Real.pi * I)
  exact hasDerivAt_cexp_real h1

private lemma hasDerivAt_baseLoop0_local (t : ℝ) :
    HasDerivAt baseLoop0 (baseLoop0Deriv t) t := by
  have h := (hasDerivAt_exp_twoPiI_local t).const_mul (1 / 2 : ℂ)
  have hfun : (fun u : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (u : ℂ))) =
      baseLoop0 := rfl
  have hd : (1 / 2 : ℂ) * (2 * Real.pi * I * Complex.exp (2 * Real.pi * I * (t : ℂ))) =
      baseLoop0Deriv t := by
    change (1 / 2 : ℂ) * (2 * Real.pi * I * Complex.exp (2 * Real.pi * I * (t : ℂ))) =
      2 * Real.pi * I * ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ)))
    ring
  rwa [hfun, hd] at h

private lemma hasDerivAt_baseLoop1_local (t : ℝ) :
    HasDerivAt baseLoop1 (baseLoop1Deriv t) t := by
  have h := ((hasDerivAt_exp_twoPiI_local t).const_mul (1 / 2 : ℂ)).const_sub (1 : ℂ)
  have hfun :
      (fun u : ℝ ↦ (1 : ℂ) - (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (u : ℂ))) =
        baseLoop1 := rfl
  have hd : -((1 / 2 : ℂ) * (2 * Real.pi * I * Complex.exp (2 * Real.pi * I * (t : ℂ)))) =
      baseLoop1Deriv t := by
    change -((1 / 2 : ℂ) * (2 * Real.pi * I * Complex.exp (2 * Real.pi * I * (t : ℂ)))) =
      2 * Real.pi * I * ((1 - (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))) - 1)
    ring
  rwa [hfun, hd] at h

private lemma two_sub_exp_mem_slitPlane (t : ℝ) :
    2 - Complex.exp (2 * Real.pi * I * (t : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have harg : 2 * Real.pi * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by
    push_cast; ring
  have hre : (Complex.exp (2 * Real.pi * I * (t : ℂ))).re = Real.cos (2 * Real.pi * t) := by
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos (2 * Real.pi * t) ≤ 1 := Real.cos_le_one _
  simp only [Complex.sub_re, Complex.re_ofNat, hre]
  linarith

private lemma two_mul_one_sub_baseLoop0_eq (t : ℝ) :
    2 * (1 - baseLoop0 t) = 2 - Complex.exp (2 * Real.pi * I * (t : ℂ)) := by
  change 2 * (1 - (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))) = _
  ring

private lemma two_mul_baseLoop1_eq (t : ℝ) :
    2 * baseLoop1 t = 2 - Complex.exp (2 * Real.pi * I * (t : ℂ)) := by
  change 2 * (1 - (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))) = _
  ring

/-- Lifted Darboux curve data over `baseLoop0` starting from sheet `(α, β)` and ending at
`(ω0Unit k * α, β)`. -/
private lemma loop0_curve_data {k : ℤ} (hk : k ≠ 0) {α β : ℂˣ} (hsh : IsSheet k α β) :
    let φ : ℝ → ℂ :=
      fun t ↦ (α : ℂ) * φStar k * Complex.exp (2 * Real.pi * I * (t : ℂ) / (k : ℂ))
    let ψ : ℝ → ℂ := fun t ↦ (β : ℂ) * ψStar k *
      Complex.exp (Complex.log (2 * (1 - baseLoop0 t)) / 2)
    let φ' : ℝ → ℂ := fun t ↦ (2 * Real.pi * I / (k : ℂ)) * φ t
    let ψ' : ℝ → ℂ := fun t ↦ (-baseLoop0Deriv t * (2 * (1 - baseLoop0 t))⁻¹) * ψ t
    φ 0 = (α : ℂ) * φStar k ∧ φ 1 = ((ω0Unit k * α : ℂˣ) : ℂ) * φStar k ∧
    ψ 0 = (β : ℂ) * ψStar k ∧ ψ 1 = (β : ℂ) * ψStar k ∧
    (∀ t ∈ Icc (0 : ℝ) 1, φ t ≠ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ψ t ≠ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, φ t ^ k = baseLoop0 t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ψ t ^ 2 = (2 / (k : ℂ)) * (1 - baseLoop0 t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt baseLoop0 (baseLoop0Deriv t) (Icc 0 1) t) ∧
    ContinuousOn φ' (Icc 0 1) ∧
    ContinuousOn baseLoop0Deriv (Icc 0 1) := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  intro φ ψ φ' ψ'
  have hslit : ∀ t : ℝ, 2 * (1 - baseLoop0 t) ∈ Complex.slitPlane := fun t ↦ by
    rw [two_mul_one_sub_baseLoop0_eq]; exact two_sub_exp_mem_slitPlane t
  have hne : ∀ t : ℝ, 2 * (1 - baseLoop0 t) ≠ 0 := fun t ↦
    Complex.slitPlane_ne_zero (hslit t)
  have h2half : (2 : ℂ) * (1 - 1 / 2) = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [φ]
  · simp only [φ, ω0Unit, ω0, Units.val_mul, Units.val_mk0, Complex.ofReal_one, mul_one]
    ring
  · dsimp [ψ]
    rw [baseLoop0_zero, h2half, Complex.log_one, zero_div, Complex.exp_zero, mul_one]
  · dsimp [ψ]
    rw [baseLoop0_one, h2half, Complex.log_one, zero_div, Complex.exp_zero, mul_one]
  · intro t _
    exact mul_ne_zero (mul_ne_zero α.ne_zero (φStar_ne_zero k)) (Complex.exp_ne_zero _)
  · intro t _
    exact mul_ne_zero (mul_ne_zero β.ne_zero (ψStar_ne_zero k)) (Complex.exp_ne_zero _)
  · intro t _
    dsimp [φ]
    rw [mul_zpow, mul_zpow, hsh.1, φStar_zpow hk, one_mul, ← Complex.exp_int_mul]
    have harg : (k : ℂ) * (2 * Real.pi * I * (t : ℂ) / (k : ℂ)) =
        2 * Real.pi * I * (t : ℂ) := by field_simp [hkc]
    rw [harg]
    rfl
  · intro t _
    dsimp [ψ]
    rw [mul_pow, mul_pow, hsh.2, ψStar_sq hk, one_mul, ← Complex.exp_nat_mul]
    have harg : ((2 : ℕ) : ℂ) * (Complex.log (2 * (1 - baseLoop0 t)) / 2) =
        Complex.log (2 * (1 - baseLoop0 t)) := by push_cast; ring
    rw [harg, Complex.exp_log (hne t)]
    ring
  · intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * I * (u : ℂ) / (k : ℂ))
        (2 * Real.pi * I / (k : ℂ)) t := by
      have h := (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul
        (2 * Real.pi * I / (k : ℂ))
      have hfun : (fun u : ℝ ↦ (2 * Real.pi * I / (k : ℂ)) * (u : ℂ)) =
          (fun u : ℝ ↦ 2 * Real.pi * I * (u : ℂ) / (k : ℂ)) := by ext u; ring
      simpa [hfun] using h
    have hexp := (hasDerivAt_cexp_real hlin).const_mul ((α : ℂ) * φStar k)
    have hrew : (α : ℂ) * φStar k *
        (2 * Real.pi * I / (k : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ) / (k : ℂ))) =
        φ' t := by dsimp [φ', φ]; ring
    rw [hrew] at hexp
    exact hexp.hasDerivWithinAt
  · intro t _
    have hg : HasDerivAt (fun u : ℝ ↦ 2 * (1 - baseLoop0 u)) (-2 * baseLoop0Deriv t) t := by
      have h := ((hasDerivAt_baseLoop0_local t).const_sub (1 : ℂ)).const_mul (2 : ℂ)
      convert h using 1; ring
    have hlog := (hasDerivAt_clog_real hg (hslit t)).div_const (2 : ℂ)
    have hexp := (hasDerivAt_cexp_real hlog).const_mul ((β : ℂ) * ψStar k)
    have hrew : (β : ℂ) * ψStar k *
        (-2 * baseLoop0Deriv t * (2 * (1 - baseLoop0 t))⁻¹ / 2 *
          Complex.exp (Complex.log (2 * (1 - baseLoop0 t)) / 2)) = ψ' t := by
      dsimp [ψ', ψ]; ring
    rw [hrew] at hexp
    exact hexp.hasDerivWithinAt
  · intro t _
    exact (hasDerivAt_baseLoop0_local t).hasDerivWithinAt
  · exact (continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).div_const _)))).continuousOn
  · exact (continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))).continuousOn

/-- Lifted Darboux curve data over `baseLoop1` starting from sheet `(α, β)` and ending at
`(α, -β)`. -/
private lemma loop1_curve_data {k : ℤ} (hk : k ≠ 0) {α β : ℂˣ} (hsh : IsSheet k α β) :
    let φ : ℝ → ℂ := fun t ↦ (α : ℂ) * φStar k *
      Complex.exp (Complex.log (2 * baseLoop1 t) / (k : ℂ))
    let ψ : ℝ → ℂ := fun t ↦ (β : ℂ) * ψStar k * Complex.exp (Real.pi * I * (t : ℂ))
    let φ' : ℝ → ℂ :=
      fun t ↦ (2 * baseLoop1Deriv t * (2 * baseLoop1 t)⁻¹ / (k : ℂ)) * φ t
    let ψ' : ℝ → ℂ := fun t ↦ (Real.pi * I) * ψ t
    φ 0 = (α : ℂ) * φStar k ∧ φ 1 = (α : ℂ) * φStar k ∧
    ψ 0 = (β : ℂ) * ψStar k ∧ ψ 1 = ((-1 * β : ℂˣ) : ℂ) * ψStar k ∧
    (∀ t ∈ Icc (0 : ℝ) 1, φ t ≠ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ψ t ≠ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, φ t ^ k = baseLoop1 t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ψ t ^ 2 = (2 / (k : ℂ)) * (1 - baseLoop1 t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt baseLoop1 (baseLoop1Deriv t) (Icc 0 1) t) ∧
    ContinuousOn φ' (Icc 0 1) ∧
    ContinuousOn baseLoop1Deriv (Icc 0 1) := by
  have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  intro φ ψ φ' ψ'
  have hslit : ∀ t : ℝ, 2 * baseLoop1 t ∈ Complex.slitPlane := fun t ↦ by
    rw [two_mul_baseLoop1_eq]; exact two_sub_exp_mem_slitPlane t
  have hne : ∀ t : ℝ, 2 * baseLoop1 t ≠ 0 := fun t ↦
    Complex.slitPlane_ne_zero (hslit t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hg : HasDerivAt (fun u : ℝ ↦ 2 * baseLoop1 u) (2 * baseLoop1Deriv t) t :=
      (hasDerivAt_baseLoop1_local t).const_mul (2 : ℂ)
    have hlog := (hasDerivAt_clog_real hg (hslit t)).div_const (k : ℂ)
    have hexp := (hasDerivAt_cexp_real hlog).const_mul ((α : ℂ) * φStar k)
    have hrew : (α : ℂ) * φStar k *
        (2 * baseLoop1Deriv t * (2 * baseLoop1 t)⁻¹ / (k : ℂ) *
          Complex.exp (Complex.log (2 * baseLoop1 t) / (k : ℂ))) = φ' t := by
      dsimp [φ', φ]; ring
    rwa [hrew] at hexp
  have hb1_cont : Continuous baseLoop1 :=
    continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
  have hb1'_cont : Continuous baseLoop1Deriv :=
    continuous_const.mul (hb1_cont.sub continuous_const)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [φ, baseLoop1_zero]
  · simp [φ, baseLoop1_one]
  · simp [ψ]
  · simp only [ψ, Units.val_mul, Units.val_neg, Units.val_one, Complex.ofReal_one, mul_one,
      Complex.exp_pi_mul_I]
    ring
  · intro t _
    exact mul_ne_zero (mul_ne_zero α.ne_zero (φStar_ne_zero k)) (Complex.exp_ne_zero _)
  · intro t _
    exact mul_ne_zero (mul_ne_zero β.ne_zero (ψStar_ne_zero k)) (Complex.exp_ne_zero _)
  · intro t _
    dsimp [φ]
    rw [mul_zpow, mul_zpow, hsh.1, φStar_zpow hk, one_mul, ← Complex.exp_int_mul]
    have harg : (k : ℂ) * (Complex.log (2 * baseLoop1 t) / (k : ℂ)) =
        Complex.log (2 * baseLoop1 t) := by field_simp [hkc]
    rw [harg, Complex.exp_log (hne t)]
    ring
  · intro t _
    dsimp [ψ]
    rw [mul_pow, mul_pow, hsh.2, ψStar_sq hk, one_mul, ← Complex.exp_nat_mul]
    have harg : ((2 : ℕ) : ℂ) * (Real.pi * I * (t : ℂ)) = 2 * Real.pi * I * (t : ℂ) := by
      push_cast; ring
    rw [harg]
    change 1 / (k : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ)) =
      2 / (k : ℂ) * (1 - (1 - (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))))
    ring
  · intro t _
    exact (hφ_deriv t).hasDerivWithinAt
  · intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ Real.pi * I * (u : ℂ)) (Real.pi * I) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul (Real.pi * I)
    have hexp := (hasDerivAt_cexp_real hlin).const_mul ((β : ℂ) * ψStar k)
    have hrew : (β : ℂ) * ψStar k * (Real.pi * I * Complex.exp (Real.pi * I * (t : ℂ))) =
        ψ' t := by dsimp [ψ', ψ]; ring
    rw [hrew] at hexp
    exact hexp.hasDerivWithinAt
  · intro t _
    exact (hasDerivAt_baseLoop1_local t).hasDerivWithinAt
  · have hφ_cont : Continuous φ :=
      continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
    exact ((((continuous_const.mul hb1'_cont).mul
      ((continuous_const.mul hb1_cont).inv₀ hne)).div_const _).mul hφ_cont).continuousOn
  · exact hb1'_cont.continuousOn

end DarbouxLiftedLoops

section WordCompositionAndProjection

private noncomputable def zmodUnitHomDarboux (m : ℕ) (u : ℂˣ) (hu : u ^ m = 1) :
    Multiplicative (ZMod m) →* ℂˣ :=
  let f : ℤ →+ Additive ℂˣ :=
    { toFun := fun j ↦ Additive.ofMul (u ^ j)
      map_zero' := by change Additive.ofMul (u ^ (0 : ℤ)) = Additive.ofMul 1; rw [zpow_zero]
      map_add' := fun x y ↦ by simp [zpow_add] }
  have hf : f m = 0 := by
    change Additive.ofMul (u ^ (m : ℤ)) = Additive.ofMul 1
    rw [zpow_natCast, hu]
  let g : ZMod m →+ Additive ℂˣ := ZMod.lift m ⟨f, hf⟩
  { toFun := fun x ↦ Additive.toMul (g (Multiplicative.toAdd x))
    map_one' := by
      change Additive.toMul (g (Multiplicative.toAdd 1)) = 1
      rw [toAdd_one, map_zero]; rfl
    map_mul' := fun x y ↦ by simp [g, map_add] }

private lemma zmodUnitHomDarboux_ofAdd_one (m : ℕ) (u : ℂˣ) (hu : u ^ m = 1) :
    zmodUnitHomDarboux m u hu (Multiplicative.ofAdd (1 : ZMod m)) = u := by
  dsimp [zmodUnitHomDarboux]
  have h1 : (1 : ZMod m) = ((1 : ℤ) : ZMod m) := by simp
  rw [h1]
  change Additive.toMul (ZMod.lift m _ ((1 : ℤ) : ZMod m)) = u
  rw [ZMod.lift_coe]
  simp

private noncomputable def sheetHom (k : ℤ) : FreeGroup (Fin 2) →* ℂˣ × ℂˣ :=
  FreeGroup.lift fun i ↦ if i = 0 then (ω0Unit k, 1) else (1, -1)

private lemma sheetHom_of_zero (k : ℤ) :
    sheetHom k (FreeGroup.of 0) = (ω0Unit k, 1) := by
  simp [sheetHom]

private lemma sheetHom_of_one (k : ℤ) :
    sheetHom k (FreeGroup.of 1) = (1, -1) := by
  simp [sheetHom]

private lemma sheetHom_isSheet {k : ℤ} (hk : k ≠ 0) (w : FreeGroup (Fin 2)) :
    IsSheet k (sheetHom k w).1 (sheetHom k w).2 := by
  induction w using FreeGroup.induction_on with
  | one =>
    rw [map_one]
    exact isSheet_one k
  | of i =>
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [sheetHom_of_zero]
      exact ⟨ω0_zpow hk, by simp⟩
    · rw [sheetHom_of_one]
      exact ⟨by simp, by simp⟩
  | inv_of _ ih =>
    rw [map_inv]
    exact ih.inv
  | mul _ _ ih₁ ih₂ =>
    rw [map_mul]
    exact ih₁.mul ih₂

private lemma sheetHom_eq_one_of_mem_liftingSubgroup {k : ℤ} (hk : k ≠ 0)
    {w : FreeGroup (Fin 2)} (hw : w ∈ liftingSubgroup k) :
    sheetHom k w = (1, 1) := by
  have hneg1 : (-1 : ℂˣ) ^ 4 = 1 := by ext; norm_num
  let f₀ := zmodUnitHomDarboux (2 * k.natAbs) (ω0Unit k) (ω0Unit_pow_two_natAbs hk)
  let f₁ := zmodUnitHomDarboux 4 (-1 : ℂˣ) hneg1
  let factor :
      Multiplicative (ZMod (2 * k.natAbs)) × Multiplicative (ZMod 4) →* ℂˣ × ℂˣ :=
    f₀.prodMap f₁
  have hfac : factor.comp (liftingHom k) = sheetHom k := by
    apply FreeGroup.ext_hom
    intro i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · change factor (liftingHom k (FreeGroup.of 0)) = sheetHom k (FreeGroup.of 0)
      rw [liftingHom_of_zero, sheetHom_of_zero]
      ext <;> simp [factor, f₀, f₁, zmodUnitHomDarboux_ofAdd_one]
    · change factor (liftingHom k (FreeGroup.of 1)) = sheetHom k (FreeGroup.of 1)
      rw [liftingHom_of_one, sheetHom_of_one]
      ext <;> simp [factor, f₀, f₁, zmodUnitHomDarboux_ofAdd_one]
  have hker : liftingHom k w = 1 := hw
  calc sheetHom k w = factor (liftingHom k w) := by rw [← hfac]; rfl
    _ = factor 1 := by rw [hker]
    _ = (1, 1) := map_one factor

/-- Word-by-word lifted Hamiltonian flow along the Darboux integral curve for any element
`w : FreeGroup (Fin 2)` starting from any valid sheet `(α, β)`. -/
private theorem exists_darboux_word_flow {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω)
    {F : Fin n → ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
    {R W : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (hL : IsMeromorphicLiouvilleFamily (naturalHamiltonian U) (complexPhaseDomain Ω) F R W)
    {c v : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hv_eig : complexHessian U c v = lam • v)
    (w : FreeGroup (Fin 2)) :
    ∀ (α β : ℂˣ), IsSheet k α β →
      ∃ (Ψ : ((Fin n → ℂ) × (Fin n → ℂ)) → ((Fin n → ℂ) × (Fin n → ℂ)))
        (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
        IsSymplecticMatrix M ∧
        Ψ (sheetPt k c α β) = sheetPt k c ((sheetHom k w).1 * α) ((sheetHom k w).2 * β) ∧
        HasStrictFDerivAt Ψ (matToPhaseCLM M) (sheetPt k c α β) ∧
        (∀ᶠ z in 𝓝 (sheetPt k c α β), DifferentiableAt ℂ Ψ z) ∧
        (∀ i : Fin n,
          ∀ᶠ z in 𝓝 (sheetPt k c α β), z ∈ R → Ψ z ∈ R → F i (Ψ z) = F i z) ∧
        (∀ x : Fin 2 → ℂ,
          matToPhaseCLM M (yoshidaEmbed v (sSheet k α β) x) =
            yoshidaEmbed v (sSheet k ((sheetHom k w).1 * α) ((sheetHom k w).2 * β))
              ((yoshidaMonodromyHom hk lam w : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)) := by
  induction w using FreeGroup.induction_on with
  | one =>
    intro α β _
    refine ⟨id, 1, isSymplecticMatrix_one n, by simp [sheetPt], ?_,
      Filter.Eventually.of_forall fun _ ↦ differentiableAt_id,
      fun _ ↦ Filter.Eventually.of_forall fun _ _ _ ↦ rfl, fun x ↦ ?_⟩
    · have hid : matToPhaseCLM (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
          ContinuousLinearMap.id ℂ ((Fin n → ℂ) × (Fin n → ℂ)) := by
        apply ContinuousLinearMap.ext; intro u; exact matToPhaseCLM_one u
      rw [hid]; exact hasStrictFDerivAt_id _
    · simp
  | of a =>
    intro α β hsh
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
    · obtain ⟨hφ0, hφ1, hψ0, hψ1, hφne, hψne, hφpow, hψsq,
          hφd, hψd, hzd, hφ'c, hz'c⟩ := loop0_curve_data hk hsh
      dsimp only at hφ0 hφ1 hψ0 hψ1
      obtain ⟨Ψ, M, hMs, hΨend, hΨd, hΨhol, hΨinv, hinter⟩ :=
        exists_darboux_lift_flow hk hcone hhom hU hdarb hv_eig
          hφne hψne hφpow hψsq hφd hψd hzd hφ'c hz'c
      rw [hφ0, hψ0] at hΨend hΨd hΨhol hinter
      rw [hφ1, hψ1] at hΨend hinter
      refine ⟨Ψ, M, hMs, ?_, hΨd, hΨhol, fun i ↦ ?_, fun x ↦ ?_⟩
      · simpa [sheetPt, sheetHom_of_zero] using hΨend
      · have hi := hΨinv (hL.firstIntegral i)
        rwa [hφ0, hψ0] at hi
      · rw [yoshidaMonodromyHom_of_zero]
        have hM0 : yoshidaMonodromy0 k lam =
            pathMonodromy (yoshidaMatrix k lam) baseLoop0 baseLoop0Deriv 0 1 := rfl
        rw [hM0]
        simpa [sSheet, sheetHom_of_zero] using hinter x
    · obtain ⟨hφ0, hφ1, hψ0, hψ1, hφne, hψne, hφpow, hψsq,
          hφd, hψd, hzd, hφ'c, hz'c⟩ := loop1_curve_data hk hsh
      dsimp only at hφ0 hφ1 hψ0 hψ1
      obtain ⟨Ψ, M, hMs, hΨend, hΨd, hΨhol, hΨinv, hinter⟩ :=
        exists_darboux_lift_flow hk hcone hhom hU hdarb hv_eig
          hφne hψne hφpow hψsq hφd hψd hzd hφ'c hz'c
      rw [hφ0, hψ0] at hΨend hΨd hΨhol hinter
      rw [hφ1, hψ1] at hΨend hinter
      refine ⟨Ψ, M, hMs, ?_, hΨd, hΨhol, fun i ↦ ?_, fun x ↦ ?_⟩
      · simpa [sheetPt, sheetHom_of_one] using hΨend
      · have hi := hΨinv (hL.firstIntegral i)
        rwa [hφ0, hψ0] at hi
      · rw [yoshidaMonodromyHom_of_one]
        have hM1 : yoshidaMonodromy1 k lam =
            pathMonodromy (yoshidaMatrix k lam) baseLoop1 baseLoop1Deriv 0 1 := rfl
        rw [hM1]
        simpa [sSheet, sheetHom_of_one] using hinter x
  | inv_of a _ =>
    intro α β hsh
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
    · have hsh' : IsSheet k ((ω0Unit k)⁻¹ * α) β :=
        ⟨by
          rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_zpow, inv_zpow,
            show ((ω0Unit k : ℂˣ) : ℂ) = ω0 k from rfl, ω0_zpow hk, hsh.1,
            inv_one, one_mul],
          hsh.2⟩
      obtain ⟨hφ0, hφ1, hψ0, hψ1, hφne, hψne, hφpow, hψsq,
          hφd, hψd, hzd, hφ'c, hz'c⟩ := loop0_curve_data hk hsh'
      dsimp only at hφ0 hφ1 hψ0 hψ1
      have hα1 : ((ω0Unit k * ((ω0Unit k)⁻¹ * α) : ℂˣ) : ℂ) = (α : ℂ) := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      rw [hα1] at hφ1
      obtain ⟨Ψ, M, hMs, hΨend, hΨd, hΨhol, hΨinv, hinter⟩ :=
        exists_darboux_lift_reverse hk hcone hhom hU hdarb hv_eig
          hφne hψne hφpow hψsq hφd hψd hzd hφ'c hz'c
          (Yfwd := yoshidaMonodromyHom hk lam (FreeGroup.of 0))
          (yoshidaMonodromyHom_of_zero hk lam)
      rw [hφ1, hψ1] at hΨend hΨd hΨhol hinter
      rw [hφ0, hψ0] at hΨend hinter
      refine ⟨Ψ, M, hMs, ?_, hΨd, hΨhol, fun i ↦ ?_, fun x ↦ ?_⟩
      · simpa [sheetPt, map_inv, sheetHom_of_zero] using hΨend
      · have hi := hΨinv (hL.firstIntegral i)
        rwa [hφ1, hψ1] at hi
      · simpa [sSheet, map_inv, sheetHom_of_zero] using hinter x
    · have hsh' : IsSheet k α (-1 * β) :=
        ⟨hsh.1, by rw [Units.val_mul, mul_pow, hsh.2]; simp⟩
      obtain ⟨hφ0, hφ1, hψ0, hψ1, hφne, hψne, hφpow, hψsq,
          hφd, hψd, hzd, hφ'c, hz'c⟩ := loop1_curve_data hk hsh'
      dsimp only at hφ0 hφ1 hψ0 hψ1
      have hβ1 : ((-1 * (-1 * β) : ℂˣ) : ℂ) = (β : ℂ) := by simp
      rw [hβ1] at hψ1
      obtain ⟨Ψ, M, hMs, hΨend, hΨd, hΨhol, hΨinv, hinter⟩ :=
        exists_darboux_lift_reverse hk hcone hhom hU hdarb hv_eig
          hφne hψne hφpow hψsq hφd hψd hzd hφ'c hz'c
          (Yfwd := yoshidaMonodromyHom hk lam (FreeGroup.of 1))
          (yoshidaMonodromyHom_of_one hk lam)
      rw [hφ1, hψ1] at hΨend hΨd hΨhol hinter
      rw [hφ0, hψ0] at hΨend hinter
      refine ⟨Ψ, M, hMs, ?_, hΨd, hΨhol, fun i ↦ ?_, fun x ↦ ?_⟩
      · simpa [sheetPt, map_inv, sheetHom_of_one] using hΨend
      · have hi := hΨinv (hL.firstIntegral i)
        rwa [hφ1, hψ1] at hi
      · simpa [sSheet, map_inv, sheetHom_of_one] using hinter x
  | mul w₁ w₂ ih₁ ih₂ =>
    intro α β hsh
    obtain ⟨Ψ₂, M₂, hM₂, hΨ₂_end, hΨ₂_d, hΨ₂_hol, hΨ₂_inv, hinter₂⟩ :=
      ih₂ α β hsh
    let α₂ : ℂˣ := (sheetHom k w₂).1 * α
    let β₂ : ℂˣ := (sheetHom k w₂).2 * β
    have hsh₂ : IsSheet k α₂ β₂ := (sheetHom_isSheet hk w₂).mul hsh
    obtain ⟨Ψ₁, M₁, hM₁, hΨ₁_end, hΨ₁_d, hΨ₁_hol, hΨ₁_inv, hinter₁⟩ :=
      ih₁ α₂ β₂ hsh₂
    have hα₁ : (sheetHom k (w₁ * w₂)).1 * α = (sheetHom k w₁).1 * α₂ := by
      simp [α₂, map_mul, mul_assoc]
    have hβ₁ : (sheetHom k (w₁ * w₂)).2 * β = (sheetHom k w₁).2 * β₂ := by
      simp [β₂, map_mul, mul_assoc]
    refine ⟨Ψ₁ ∘ Ψ₂, M₁ * M₂, hM₁.mul hM₂,
      ?_, ?_, ?_, fun i ↦ ?_, fun x ↦ ?_⟩
    · change Ψ₁ (Ψ₂ (sheetPt k c α β)) = _
      rw [hΨ₂_end, hΨ₁_end, hα₁, hβ₁]
    · have hΨ₁_d' :
          HasStrictFDerivAt Ψ₁ (matToPhaseCLM M₁) (Ψ₂ (sheetPt k c α β)) := by
        rwa [hΨ₂_end]
      have hc := hΨ₁_d'.comp (sheetPt k c α β) hΨ₂_d
      have hclm : (matToPhaseCLM M₁).comp (matToPhaseCLM M₂) = matToPhaseCLM (M₁ * M₂) := by
        apply ContinuousLinearMap.ext; intro u; exact (matToPhaseCLM_mul M₁ M₂ u).symm
      rwa [hclm] at hc
    · have hΨ₁_hol' :
          ∀ᶠ z in 𝓝 (Ψ₂ (sheetPt k c α β)), DifferentiableAt ℂ Ψ₁ z := by
        rwa [hΨ₂_end]
      filter_upwards [hΨ₂_hol, hΨ₂_d.continuousAt.eventually hΨ₁_hol'] with z h2 h1
      exact h1.comp z h2
    · have hpt_mem :
          ∀ (γ δ : ℂˣ), sheetPt k c γ δ ∈ complexPhaseDomain Ω := fun γ δ ↦ by
        rw [mem_complexPhaseDomain_iff]
        exact hcone.smul_mem (mul_ne_zero γ.ne_zero (φStar_ne_zero k)) hdarb.mem
      have hz₀ : sheetPt k c α β ∈ complexPhaseDomain Ω := hpt_mem α β
      have hz₁ : Ψ₂ (sheetPt k c α β) ∈ complexPhaseDomain Ω := by
        rw [hΨ₂_end]; exact hpt_mem α₂ β₂
      have hz₂ : Ψ₁ (Ψ₂ (sheetPt k c α β)) ∈ complexPhaseDomain Ω := by
        rw [hΨ₂_end, hΨ₁_end]
        exact hpt_mem ((sheetHom k w₁).1 * α₂) ((sheetHom k w₁).2 * β₂)
      have hΨ₁_d' :
          HasStrictFDerivAt Ψ₁ (matToPhaseCLM hM₁.toGL.val) (Ψ₂ (sheetPt k c α β)) := by
        rw [hΨ₂_end, IsSymplecticMatrix.toGL_val]; exact hΨ₁_d
      have hΨ₂_d' :
          HasStrictFDerivAt Ψ₂ (matToPhaseCLM hM₂.toGL.val) (sheetPt k c α β) := by
        rw [IsSymplecticMatrix.toGL_val]; exact hΨ₂_d
      have hΨ₁_hol' :
          ∀ᶠ z in 𝓝 (Ψ₂ (sheetPt k c α β)), DifferentiableAt ℂ Ψ₁ z := by
        rwa [hΨ₂_end]
      have hΨ₁_inv' :
          ∀ᶠ z in 𝓝 (Ψ₂ (sheetPt k c α β)),
            z ∈ R → Ψ₁ z ∈ R → F i (Ψ₁ z) = F i z := by
        rw [hΨ₂_end]; exact hΨ₁_inv i
      exact meromorphicFirstIntegral_comp_invariance (Ψ₁ := Ψ₂) (Ψ₂ := Ψ₁)
        (isOpen_complexPhaseDomain hcone.isOpen) (hL.meromorphicOn i)
        hz₀ hz₁ hz₂ hΨ₂_d' hΨ₁_d' hΨ₂_hol hΨ₁_hol' (hΨ₂_inv i) hΨ₁_inv'
    · rw [matToPhaseCLM_mul, hinter₂ x, hinter₁, hα₁, hβ₁]
      congr 1
      rw [map_mul]
      change ((yoshidaMonodromyHom hk lam w₁ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        ((yoshidaMonodromyHom hk lam w₂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)) =
        (((yoshidaMonodromyHom hk lam w₁ : Matrix (Fin 2) (Fin 2) ℂ) *
          (yoshidaMonodromyHom hk lam w₂ : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ x)
      rw [Matrix.mulVec_mulVec]

private def preservesEmbedSubgroup {n : ℕ} (v : Fin n → ℂ) (s₀ : ℂ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) ℂ) where
  carrier := {g | ∃ Y : Matrix.GeneralLinearGroup (Fin 2) ℂ,
    ∀ x : Fin 2 → ℂ,
      matToPhaseCLM (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (yoshidaEmbed v s₀ x) =
        yoshidaEmbed v s₀ ((Y : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)}
  one_mem' := ⟨1, fun x ↦ by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨Y₁, hY₁⟩ ⟨Y₂, hY₂⟩
    refine ⟨Y₁ * Y₂, fun x ↦ ?_⟩
    change matToPhaseCLM ((g₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
      (g₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) (yoshidaEmbed v s₀ x) = _
    rw [matToPhaseCLM_mul, hY₂, hY₁]
    change yoshidaEmbed v s₀ ((Y₁ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
      ((Y₂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)) =
      yoshidaEmbed v s₀ (((Y₁ : Matrix (Fin 2) (Fin 2) ℂ) *
        (Y₂ : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ x)
    rw [Matrix.mulVec_mulVec]
  inv_mem' := by
    rintro g ⟨Y, hY⟩
    refine ⟨Y⁻¹, fun x ↦ ?_⟩
    have h := congrArg
      (matToPhaseCLM ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) ℂ) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))
      (hY ((Y⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) *ᵥ x))
    rw [← matToPhaseCLM_mul] at h
    have hgg : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) ℂ) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hYY : (Y : Matrix (Fin 2) (Fin 2) ℂ) *
        (Y⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hgg, matToPhaseCLM_one, Matrix.mulVec_mulVec, hYY, Matrix.one_mulVec] at h
    exact h.symm

private lemma gl2_unique_of_yoshidaEmbed {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0)
    {s₀ : ℂ} (hs₀ : s₀ ≠ 0)
    {g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) ℂ}
    {Y₁ Y₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (h₁ : ∀ x : Fin 2 → ℂ,
      matToPhaseCLM (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (yoshidaEmbed v s₀ x) =
        yoshidaEmbed v s₀ ((Y₁ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x))
    (h₂ : ∀ x : Fin 2 → ℂ,
      matToPhaseCLM (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (yoshidaEmbed v s₀ x) =
        yoshidaEmbed v s₀ ((Y₂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)) :
    Y₁ = Y₂ := by
  apply Units.ext
  ext i j
  have hx :=
    yoshidaEmbed_injective hv hs₀ ((h₁ (Pi.single j 1)).symm.trans (h₂ (Pi.single j 1)))
  have hi := congrFun hx i
  simpa [Matrix.mulVec_single_one] using hi

private noncomputable def restrictEmbedHom {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0)
    {s₀ : ℂ} (hs₀ : s₀ ≠ 0) :
    preservesEmbedSubgroup v s₀ →* Matrix.GeneralLinearGroup (Fin 2) ℂ where
  toFun g := g.2.choose
  map_one' := gl2_unique_of_yoshidaEmbed hv hs₀ (1 : preservesEmbedSubgroup v s₀).2.choose_spec
    fun x ↦ by simp
  map_mul' g₁ g₂ := by
    refine gl2_unique_of_yoshidaEmbed hv hs₀ (g₁ * g₂).2.choose_spec fun x ↦ ?_
    change matToPhaseCLM ((g₁.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
      (g₂.1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) (yoshidaEmbed v s₀ x) = _
    rw [matToPhaseCLM_mul, g₂.2.choose_spec x, g₁.2.choose_spec]
    change yoshidaEmbed v s₀ ((g₁.2.choose : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
      ((g₂.2.choose : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)) =
      yoshidaEmbed v s₀ (((g₁.2.choose : Matrix (Fin 2) (Fin 2) ℂ) *
        (g₂.2.choose : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ x)
    rw [Matrix.mulVec_mulVec]

/-- **Virtual Abelianity of Lifted Yoshida Monodromy under Meromorphic Integrability**:
if $U$ is degree-$k$ complex-homogeneous ($k \ne 0$), complex-analytic, and complex-meromorphically
Liouville integrable on an open scaling cone $\Omega \subseteq \mathbb{C}^n$, then for every
complex Darboux point $c$ of $U$ on $\Omega$ and every Yoshida coefficient $\lambda$ of $U$ at $c$,
the image of `Dynamics.liftingSubgroup k` under `Dynamics.yoshidaMonodromyHom hk lam` is virtually
abelian in $\mathrm{GL}_2(\mathbb{C})$. -/
theorem virtuallyAbelian_yoshidaMonodromy_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam) :
    ∃ A : Subgroup (Subgroup.map (yoshidaMonodromyHom hk lam) (liftingSubgroup k)),
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
      Finite ((Subgroup.map (yoshidaMonodromyHom hk lam) (liftingSubgroup k)) ⧸ A) := by
  obtain ⟨F, R, W, hL⟩ := hint
  rw [isYoshidaCoefficient_iff] at hyosh
  obtain ⟨v, hv_mem, hv_ne⟩ := hyosh.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  let z₀ := sheetPt k c 1 1
  let s₀ := sSheet k 1 1
  have hs₀ : s₀ ≠ 0 := sSheet_ne_zero hk 1 1
  have hz₀_mem : z₀ ∈ complexPhaseDomain Ω := by
    rw [mem_complexPhaseDomain_iff]
    exact hcone.smul_mem (mul_ne_zero one_ne_zero (φStar_ne_zero k)) hdarb.mem
  -- For every w in liftingSubgroup k, produce a local monodromy diffeomorphism fixing z₀
  have hlift : ∀ w : liftingSubgroup k,
      ∃ (Ψ : ((Fin n → ℂ) × (Fin n → ℂ)) → ((Fin n → ℂ) × (Fin n → ℂ)))
        (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
        IsSymplecticMatrix M ∧
        Ψ z₀ = z₀ ∧
        HasStrictFDerivAt Ψ (matToPhaseCLM M) z₀ ∧
        (∀ i : Fin n, ∀ᶠ z in 𝓝 z₀, z ∈ R → Ψ z ∈ R → F i (Ψ z) = F i z) ∧
        (∀ x : Fin 2 → ℂ,
          matToPhaseCLM M (yoshidaEmbed v s₀ x) =
            yoshidaEmbed v s₀
              ((yoshidaMonodromyHom hk lam w.1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)) := by
    intro w
    obtain ⟨Ψ, M, hMs, hΨend, hΨd, _hΨhol, hΨinv, hinter⟩ :=
      exists_darboux_word_flow hk hcone hhom hU hL hdarb hv_mem w.1 1 1 (isSheet_one k)
    have hsh1 := sheetHom_eq_one_of_mem_liftingSubgroup hk w.2
    have hsh1_fst : (sheetHom k w.1).1 = 1 := congrArg Prod.fst hsh1
    have hsh1_snd : (sheetHom k w.1).2 = 1 := congrArg Prod.snd hsh1
    rw [hsh1_fst, hsh1_snd] at hΨend hinter
    simp only [one_mul] at hΨend hinter
    exact ⟨Ψ, M, hMs, hΨend, hΨd, hΨinv, hinter⟩
  choose Ψ M hM hΨ0 hΨd hΨinv hinter using hlift
  -- Apply Ziglin's lemma to the full 2n-dimensional symplectic monodromy subgroup GM
  obtain ⟨A, hA_comm, hA_fin⟩ :=
    virtuallyAbelian_of_meromorphicLiouville_monodromy hL hz₀_mem hM hΨ0 hΨd hΨinv
  let GM : Subgroup (Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) ℂ) :=
    Subgroup.closure (Set.range fun w : liftingSubgroup k ↦ (hM w).toGL)
  let Htarget : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
    Subgroup.map (yoshidaMonodromyHom hk lam) (liftingSubgroup k)
  -- GM preserves the 2-dimensional Yoshida subspace and projects onto Htarget
  have hGM_le : GM ≤ preservesEmbedSubgroup v s₀ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨w, rfl⟩
    refine ⟨yoshidaMonodromyHom hk lam w.1, fun x ↦ ?_⟩
    rw [IsSymplecticMatrix.toGL_val]
    exact hinter w x
  let φ_raw : GM →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    (restrictEmbedHom hv_ne hs₀).comp (Subgroup.inclusion hGM_le)
  have hφ_gen : ∀ w : liftingSubgroup k,
      φ_raw ⟨(hM w).toGL, Subgroup.subset_closure ⟨w, rfl⟩⟩ =
        yoshidaMonodromyHom hk lam w.1 := by
    intro w
    refine gl2_unique_of_yoshidaEmbed hv_ne hs₀
      (hGM_le (Subgroup.subset_closure ⟨w, rfl⟩)).choose_spec fun x ↦ ?_
    rw [IsSymplecticMatrix.toGL_val]
    exact hinter w x
  have hle_comap :
      GM ≤ (Subgroup.comap (restrictEmbedHom hv_ne hs₀) Htarget).map
        (preservesEmbedSubgroup v s₀).subtype := by
    rw [Subgroup.closure_le]
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨(hM w).toGL, hGM_le (Subgroup.subset_closure ⟨w, rfl⟩)⟩, ?_, rfl⟩
    have hval : restrictEmbedHom hv_ne hs₀
        ⟨(hM w).toGL, hGM_le (Subgroup.subset_closure ⟨w, rfl⟩)⟩ =
        yoshidaMonodromyHom hk lam w.1 := hφ_gen w
    change restrictEmbedHom hv_ne hs₀ _ ∈ Htarget
    rw [hval]
    exact ⟨w.1, w.2, rfl⟩
  have hφ_mem : ∀ g : GM, φ_raw g ∈ Htarget := by
    intro g
    obtain ⟨g', hg', hval⟩ := hle_comap g.2
    have hsub_eq : (⟨g.1, hGM_le g.2⟩ : preservesEmbedSubgroup v s₀) = g' :=
      Subtype.ext hval.symm
    change restrictEmbedHom hv_ne hs₀ ⟨g.1, hGM_le g.2⟩ ∈ Htarget
    rw [hsub_eq]
    exact hg'
  let φ : GM →* Htarget := φ_raw.codRestrict Htarget hφ_mem
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨Y, w, hw, rfl⟩
    refine ⟨⟨(hM ⟨w, hw⟩).toGL, Subgroup.subset_closure ⟨⟨w, hw⟩, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact hφ_gen ⟨w, hw⟩
  -- Transfer virtual abelianity from GM to Htarget along surjective φ
  refine ⟨Subgroup.map φ A, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, hA_comm a ha b hb]
  · let q : GM ⧸ A → Htarget ⧸ Subgroup.map φ A := fun x ↦
      Quotient.liftOn' x (fun g ↦ (φ g : Htarget ⧸ Subgroup.map φ A))
        fun g₁ g₂ hrel ↦ by
          have hmem : g₁⁻¹ * g₂ ∈ A := (QuotientGroup.leftRel_apply).mp hrel
          apply QuotientGroup.eq.mpr
          rw [← map_inv, ← map_mul]
          exact ⟨g₁⁻¹ * g₂, hmem, rfl⟩
    have hq_surj : Function.Surjective q := by
      intro c
      refine Quotient.inductionOn' c fun y ↦ ?_
      obtain ⟨g, rfl⟩ := hφ_surj y
      exact ⟨(g : GM ⧸ A), rfl⟩
    exact Finite.of_surjective q hq_surj

end WordCompositionAndProjection

end Dynamics
