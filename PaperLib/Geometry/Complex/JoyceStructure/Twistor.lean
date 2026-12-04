/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.JoyceStructure.NuPencil

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Twistor Spaces, $\mathbb{C}^*$-Equivariance, and the Non-Linear Twistor ODE

Linear and split-bundle twistor distributions $\mathcal{D}_{[s:t]}$, twisted relative two-forms
$\Omega_{\mathrm{tw}}(s, t)$, $\mathbb{C}^*$-equivariance and Lie derivative scaling identities,
the non-linear twistor differential equation for twistor lines, and the flat translation-flow
solution.

## Main definitions

* `PaperLib.JoyceStructure.LinearComplexHypercomplex.twistorEndo` and
  `PaperLib.JoyceStructure.LinearComplexHypercomplex.twistorTwoForm`: the degree-2 twistor
  endomorphism `s^2 (J - i K) - 2 i s t I + t^2 (J + i K)` and twisted relative two-form
  `s^2 Ω_- - 2 i s t Ω_I + t^2 Ω_+`.
* `PaperLib.JoyceStructure.splitTangentPushforward` and
  `PaperLib.JoyceStructure.splitTangentEquiv`: the tangent differential `(m_t)_*(w, u) = (t • w, u)`
  of the $\mathbb{C}^*$-action on `E × E` and its linear equivalence for `t ≠ 0`.

## Main results

* `PaperLib.JoyceStructure.LinearComplexHypercomplex.twistorEndo_smul`,
  `twistorTwoForm_smul`, `IsComplexHyperhermitian.twistorTwoForm_isAlt`, and
  `IsComplexHyperhermitian.ker_twistorTwoForm`: degree-2 homogeneity, alternating property, and
  kernel equivalence under `IsComplexHyperhermitian`.
* `PaperLib.JoyceStructure.range_splitDistribution_eq_ker_twistorEndo`,
  `range_splitDistribution_eq_ker_twistorTwoForm`, and
  `range_splitHorizontal_add_inv_smul_splitVertical_eq`: identification of the twistor distribution
  `range (s • splitVertical E + t • splitHorizontal A)` with the kernels of `twistorEndo` and
  `twistorTwoForm` for all `(s, t) ≠ (0, 0)` and with the `-i`-eigenspace of `twistorPencilDown`
  on the affine chart `s = 1`, `t = ε ≠ 0`.
* `PaperLib.JoyceStructure.map_range_splitDistribution_pushforward`,
  `pullback_splitHypercomplex_structI`, `pullback_splitHypercomplex_J_sub_I_K`,
  `pullback_splitHypercomplex_J_add_I_K`, `pullback_splitMetric`,
  `pullback_splitHypercomplex_twistorEndo`, `pullback_splitHypercomplex_twistorTwoForm`, and their
  `HasDerivAt` infinitesimal Lie derivative identities at `t = 1`.
* `PaperLib.JoyceStructure.euler_invariance_pde`, `twistor_ode_of_splitOp`,
  `nonlinear_twistor_ode`, `nonlinear_twistor_ode_on`, `flat_twistor_ode`, and
  `translationFlow_solves_flat_twistor_ode`: derivation of the non-linear twistor ODE (expressed
  directly via `PaperLib.JoyceStructure.partialThetaDeriv` and
  `PaperLib.JoyceStructure.plebanskiField`) from diagonal $\mathbb{C}^*$-invariance and
  $h_\varepsilon$-annihilation, plus the flat ($W = 0$) translation-flow solution.

## References

* N. J. Hitchin, A. Karlhede, U. Lindström, M. Roček, *Hyperkähler metrics and supersymmetry*,
  Comm. Math. Phys. 108 (1987), no. 4, 535–589, doi:10.1007/bf01214418.
* A. L. Besse, *Einstein Manifolds*, Springer-Verlag, Berlin, 1987, ISBN 3-540-15279-2.
* M. Dunajski, *Solitons, Instantons, and Twistors*, Oxford Univ. Press, 2009,
  ISBN 9780198570622.
* T. Bridgeland, I. A. B. Strachan, *Complex hyperkähler structures defined by Donaldson–Thomas
  invariants*, Lett. Math. Phys. 111 (2021), no. 2, doi:10.1007/s11005-021-01388-z.
* T. Bridgeland, *Geometry from Donaldson-Thomas invariants*, Proc. Sympos. Pure Math. 103.2,
  Amer. Math. Soc., 2021, 1–66, doi:10.1090/pspum/103.2/01851.
-/

public section

namespace PaperLib.JoyceStructure

open scoped Topology

/-! ### Twistor distribution and twisted relative two-form -/

namespace LinearComplexHypercomplex

section TwistorDistribution

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The degree-2 twistor endomorphism `s^2 (J - i K) - 2 i s t I + t^2 (J + i K)` on `V`. -/
def twistorEndo (H : LinearComplexHypercomplex V) (s t : ℂ) : Module.End ℂ V :=
  s ^ 2 • (H.structJ - Complex.I • H.structK) - (2 * Complex.I * s * t) • H.structI +
    t ^ 2 • (H.structJ + Complex.I • H.structK)

@[simp, grind =] theorem twistorEndo_apply (H : LinearComplexHypercomplex V) (s t : ℂ) (x : V) :
    H.twistorEndo s t x =
      s ^ 2 • (H.structJ x - Complex.I • H.structK x) -
        (2 * Complex.I * s * t) • H.structI x +
        t ^ 2 • (H.structJ x + Complex.I • H.structK x) := by rfl

theorem pullback_twistorEndo_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (H : LinearComplexHypercomplex W) (s t : ℂ) (x : V) :
    (H.pullback e).twistorEndo s t x = e.symm (H.twistorEndo s t (e x)) := by
  simp only [twistorEndo_apply, pullback_structI_apply, pullback_structJ_apply,
    pullback_structK_apply, map_add, map_sub, map_smul]

@[simp] theorem twistorEndo_one_zero (H : LinearComplexHypercomplex V) :
    H.twistorEndo 1 0 = H.structJ - Complex.I • H.structK := by
  ext x; simp

@[simp] theorem twistorEndo_zero_one (H : LinearComplexHypercomplex V) :
    H.twistorEndo 0 1 = H.structJ + Complex.I • H.structK := by
  ext x; simp

@[simp] theorem twistorEndo_zero_zero (H : LinearComplexHypercomplex V) :
    H.twistorEndo 0 0 = 0 := by
  ext x; simp

/-- `twistorEndo` is homogeneous of degree `2` in `(s, t)`. -/
theorem twistorEndo_smul (H : LinearComplexHypercomplex V) (c s t : ℂ) :
    H.twistorEndo (c * s) (c * t) = c ^ 2 • H.twistorEndo s t := by
  ext x
  simp only [twistorEndo_apply, LinearMap.smul_apply]
  rw [mul_pow, mul_pow, show 2 * Complex.I * (c * s) * (c * t) =
    c ^ 2 * (2 * Complex.I * s * t) by ring]
  module

/-- Algebraic factorization relating `twistorEndo H 1 ε` to `twistorPencilDown H ε⁻¹ + i • 1`
when `ε ≠ 0`. -/
theorem twistorEndo_one_eq_mul_twistorPencilDown (H : LinearComplexHypercomplex V)
    {ε : ℂ} (hε : ε ≠ 0) :
    H.twistorEndo 1 ε =
      (-Complex.I • (ε • (1 : Module.End ℂ V) + ε ^ 2 • H.structJ)) *
        (H.twistorPencilDown ε⁻¹ + Complex.I • 1) := by
  ext x
  simp only [twistorEndo_apply, one_pow, one_smul, mul_one, mul_apply_eq_comp,
    LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, twistorPencilDown_apply,
    map_add, map_sub, map_smul, structJ_apply_structI, structJ_apply_structJ,
    structJ_apply_structK, smul_add, smul_sub, smul_neg, smul_smul]
  have hc1 : ε⁻¹ * Complex.I * (-Complex.I * ε) = 1 := by
    calc
      ε⁻¹ * Complex.I * (-Complex.I * ε) = -(Complex.I * Complex.I) * (ε * ε⁻¹) := by ring
      _ = 1 := by rw [Complex.I_mul_I, mul_inv_cancel₀ hε]; ring
  have hc2 : ε⁻¹ * Complex.I * (-Complex.I * ε ^ 2) = ε := by
    calc
      ε⁻¹ * Complex.I * (-Complex.I * ε ^ 2) = -(Complex.I * Complex.I) * (ε * (ε * ε⁻¹)) := by
        ring
      _ = ε := by rw [Complex.I_mul_I, mul_inv_cancel₀ hε]; ring
  have hc3 : ε⁻¹ * Complex.I * Complex.I * (-Complex.I * ε) = Complex.I := by
    calc
      ε⁻¹ * Complex.I * Complex.I * (-Complex.I * ε)
          = -(Complex.I * Complex.I) * (ε * ε⁻¹) * Complex.I := by ring
      _ = Complex.I := by rw [Complex.I_mul_I, mul_inv_cancel₀ hε]; ring
  have hc4 : ε⁻¹ * Complex.I * Complex.I * (-Complex.I * ε ^ 2) = ε * Complex.I := by
    calc
      ε⁻¹ * Complex.I * Complex.I * (-Complex.I * ε ^ 2)
          = -(Complex.I * Complex.I) * (ε * (ε * ε⁻¹)) * Complex.I := by ring
      _ = ε * Complex.I := by rw [Complex.I_mul_I, mul_inv_cancel₀ hε]; ring
  have hc5 : Complex.I * (-Complex.I * ε) = ε := by
    calc
      Complex.I * (-Complex.I * ε) = -(Complex.I * Complex.I) * ε := by ring
      _ = ε := by rw [Complex.I_mul_I]; ring
  have hc6 : Complex.I * (-Complex.I * ε ^ 2) = ε ^ 2 := by
    calc
      Complex.I * (-Complex.I * ε ^ 2) = -(Complex.I * Complex.I) * ε ^ 2 := by ring
      _ = ε ^ 2 := by rw [Complex.I_mul_I]; ring
  rw [hc1, hc2, hc3, hc4, hc5, hc6]
  module

/-- Kernel of `H.twistorEndo 1 0` is the `+i`-eigenspace of `H.structI`. -/
theorem ker_twistorEndo_one_zero (H : LinearComplexHypercomplex V) :
    LinearMap.ker (H.twistorEndo 1 0) = Module.End.eigenspace H.structI Complex.I := by
  rw [twistorEndo_one_zero, H.ker_J_sub_I_smul_K]

/-- Kernel of `H.twistorEndo 0 1` is the `-i`-eigenspace of `H.structI`. -/
theorem ker_twistorEndo_zero_one (H : LinearComplexHypercomplex V) :
    LinearMap.ker (H.twistorEndo 0 1) = Module.End.eigenspace H.structI (-Complex.I) := by
  rw [twistorEndo_zero_one, H.ker_J_add_I_smul_K]

private lemma twistorEndo_one_eigenspace_add (H : LinearComplexHypercomplex V) (ε : ℂ)
    {xp xm : V} (hxp : xp ∈ Module.End.eigenspace H.structI Complex.I)
    (hxm : xm ∈ Module.End.eigenspace H.structI (-Complex.I)) :
    H.twistorEndo 1 ε (xp + xm) =
      (2 : ℂ) • (ε • xp + H.structJ xm) + (2 * ε) • (ε • H.structJ xp - xm) := by
  have hIxp : H.structI xp = Complex.I • xp := Module.End.mem_eigenspace_iff.mp hxp
  have hIxm : H.structI xm = (-Complex.I) • xm := Module.End.mem_eigenspace_iff.mp hxm
  have hKxp : H.structK xp = (-Complex.I) • H.structJ xp := by
    rw [← neg_neg (H.structK xp), ← H.structJ_apply_structI, hIxp, map_smul, neg_smul]
  have hKxm : H.structK xm = Complex.I • H.structJ xm := by
    rw [← neg_neg (H.structK xm), ← H.structJ_apply_structI, hIxm, map_smul, neg_smul, neg_neg]
  simp only [twistorEndo_apply, one_pow, one_smul, mul_one, map_add, hIxp, hIxm, hKxp, hKxm,
    smul_smul, mul_neg, Complex.I_mul_I]
  rw [show 2 * Complex.I * ε * Complex.I = -(2 * ε) by
    calc
      2 * Complex.I * ε * Complex.I = 2 * ε * (Complex.I * Complex.I) := by ring
      _ = -(2 * ε) := by rw [Complex.I_mul_I]; ring]
  module

/-- Over the affine chart `s = 1`, `t = ε ≠ 0`, `ker (H.twistorEndo 1 ε)` equals the
`-i`-eigenspace of `H.twistorPencilDown ε⁻¹`. -/
theorem ker_twistorEndo_one_eq_eigenspace_twistorPencilDown (H : LinearComplexHypercomplex V)
    {ε : ℂ} (hε : ε ≠ 0) :
    LinearMap.ker (H.twistorEndo 1 ε) =
      Module.End.eigenspace (H.twistorPencilDown ε⁻¹) (-Complex.I) := by
  rw [H.eigenspace_twistorPencilDown_neg_I]
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro hx
    obtain ⟨xp, hxp, xm, hxm, hsum⟩ :=
      Submodule.mem_sup.mp (H.isCompl_eigenspace_I_neg_I.sup_eq_top ▸ Submodule.mem_top : x ∈ _)
    rw [← hsum, twistorEndo_one_eigenspace_add H ε hxp hxm] at hx
    have hVplus : (2 : ℂ) • (ε • xp + H.structJ xm) ∈
        Module.End.eigenspace H.structI Complex.I :=
      Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hxp)
        ((H.structJ_mem_eigenspace_I_iff xm).mpr hxm))
    have hVminus : (2 * ε) • (ε • H.structJ xp - xm) ∈
        Module.End.eigenspace H.structI (-Complex.I) :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ ((H.structJ_mem_eigenspace_neg_I_iff xp).mpr hxp)) hxm)
    have h_zero : (2 : ℂ) • (ε • xp + H.structJ xm) = 0 := by
      have h_inter : (2 : ℂ) • (ε • xp + H.structJ xm) ∈
          Module.End.eigenspace H.structI Complex.I ⊓
            Module.End.eigenspace H.structI (-Complex.I) := by
        refine ⟨hVplus, ?_⟩
        rw [show (2 : ℂ) • (ε • xp + H.structJ xm) = -((2 * ε) • (ε • H.structJ xp - xm)) by
          rw [eq_neg_iff_add_eq_zero]; exact hx]
        exact Submodule.neg_mem _ hVminus
      rw [H.isCompl_eigenspace_I_neg_I.disjoint.eq_bot, Submodule.mem_bot] at h_inter
      exact h_inter
    have hxp_eq : xp = (-ε⁻¹) • H.structJ xm := by
      have h1 : ε • xp + H.structJ xm = 0 := (smul_eq_zero.mp h_zero).resolve_left two_ne_zero
      have h2 : ε • xp = -H.structJ xm := eq_neg_of_add_eq_zero_left h1
      calc
        xp = ε⁻¹ • (ε • xp) := by rw [smul_smul, inv_mul_cancel₀ hε, one_smul]
        _ = (-ε⁻¹) • H.structJ xm := by rw [h2, smul_neg, neg_smul]
    refine ⟨xm, hxm, ?_⟩
    simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply]
    rw [← hsum, hxp_eq, neg_smul, sub_eq_add_neg, add_comm]
  · rintro ⟨xm, hxm, rfl⟩
    rw [show (1 - ε⁻¹ • H.structJ) xm = (-ε⁻¹) • H.structJ xm + xm by
      simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply]; module]
    have hxp : (-ε⁻¹) • H.structJ xm ∈ Module.End.eigenspace H.structI Complex.I :=
      Submodule.smul_mem _ _ ((H.structJ_mem_eigenspace_I_iff xm).mpr hxm)
    rw [twistorEndo_one_eigenspace_add H ε hxp hxm]
    have hA : ε • ((-ε⁻¹) • H.structJ xm) + H.structJ xm = 0 := by
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hε, neg_one_smul, neg_add_cancel]
    have hB : ε • H.structJ ((-ε⁻¹) • H.structJ xm) - xm = 0 := by
      rw [map_smul, structJ_apply_structJ, smul_neg, neg_smul, neg_neg, smul_smul,
        mul_inv_cancel₀ hε, one_smul, sub_self]
    rw [hA, hB, smul_zero, smul_zero, add_zero]

/-- The twisted relative two-form `s^2 Ω_- - 2 i s t Ω_I + t^2 Ω_+` associated to `(H, g)`. -/
def twistorTwoForm (H : LinearComplexHypercomplex V) (g : LinearMap.BilinForm ℂ V)
    (s t : ℂ) : LinearMap.BilinForm ℂ V :=
  s ^ 2 • H.formMinus g - (2 * Complex.I * s * t) • H.formI g + t ^ 2 • H.formPlus g

@[simp, grind =] theorem twistorTwoForm_apply (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) (s t : ℂ) (w₁ w₂ : V) :
    H.twistorTwoForm g s t w₁ w₂ =
      s ^ 2 * H.formMinus g w₁ w₂ - (2 * Complex.I * s * t) * H.formI g w₁ w₂ +
        t ^ 2 * H.formPlus g w₁ w₂ := by rfl

@[simp] theorem twistorTwoForm_one_zero (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) :
    H.twistorTwoForm g 1 0 = H.formMinus g := by
  ext w₁ w₂; simp

@[simp] theorem twistorTwoForm_zero_one (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) :
    H.twistorTwoForm g 0 1 = H.formPlus g := by
  ext w₁ w₂; simp

@[simp] theorem twistorTwoForm_zero_zero (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) :
    H.twistorTwoForm g 0 0 = 0 := by
  ext w₁ w₂; simp

/-- `twistorTwoForm` is homogeneous of degree `2` in `(s, t)`, matching
`\mathscr{O}_{\mathbb{P}^1}(2)`. -/
theorem twistorTwoForm_smul (H : LinearComplexHypercomplex V) (g : LinearMap.BilinForm ℂ V)
    (c s t : ℂ) :
    H.twistorTwoForm g (c * s) (c * t) = c ^ 2 • H.twistorTwoForm g s t := by
  ext w₁ w₂
  simp only [LinearMap.smul_apply, smul_eq_mul, twistorTwoForm_apply]
  ring

/-- `twistorTwoForm H g s t` equals the left composition `g.compLeft (H.twistorEndo s t)`. -/
theorem twistorTwoForm_eq_compLeft_twistorEndo (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) (s t : ℂ) :
    H.twistorTwoForm g s t = g.compLeft (H.twistorEndo s t) := by
  ext w₁ w₂
  simp only [twistorTwoForm_apply, formMinus_apply, formI_apply, formPlus_apply,
    LinearMap.BilinForm.compLeft_apply, twistorEndo_apply, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Pointwise evaluation `twistorTwoForm H g s t w₁ w₂ = g (twistorEndo H s t w₁) w₂`. -/
theorem twistorTwoForm_apply_eq (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) (s t : ℂ) (w₁ w₂ : V) :
    H.twistorTwoForm g s t w₁ w₂ = g (H.twistorEndo s t w₁) w₂ := by
  rw [twistorTwoForm_eq_compLeft_twistorEndo, LinearMap.BilinForm.compLeft_apply]

end TwistorDistribution

end LinearComplexHypercomplex

namespace IsComplexHyperhermitian

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {H : LinearComplexHypercomplex V} {g : LinearMap.BilinForm ℂ V}
  (hH : IsComplexHyperhermitian H g)
include hH

/-- Under `IsComplexHyperhermitian H g`, `twistorTwoForm H g s t` is alternating (`IsAlt`). -/
theorem twistorTwoForm_isAlt (s t : ℂ) : (H.twistorTwoForm g s t).IsAlt := fun w ↦ by
  simp only [LinearComplexHypercomplex.twistorTwoForm_apply, hH.formMinus_isAlt w,
    hH.formI_isAlt w, hH.formPlus_isAlt w, mul_zero, sub_zero, add_zero]

/-- Under `IsComplexHyperhermitian H g`, the kernel of `twistorTwoForm H g s t` equals the
kernel of `twistorEndo H s t`. -/
theorem ker_twistorTwoForm (s t : ℂ) :
    LinearMap.ker (H.twistorTwoForm g s t) = LinearMap.ker (H.twistorEndo s t) := by
  ext w₁
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hw
    exact hH.nondegenerate.1 _ fun w₂ ↦ by
      rw [← H.twistorTwoForm_apply_eq g s t w₁ w₂]
      exact LinearMap.congr_fun hw w₂
  · intro hw
    ext w₂
    rw [H.twistorTwoForm_apply_eq, hw, map_zero, LinearMap.zero_apply]

/-- Pointwise kernel characterization of `twistorTwoForm H g s t` under
`IsComplexHyperhermitian H g`. -/
theorem forall_twistorTwoForm_eq_zero_iff (s t : ℂ) (w₁ : V) :
    (∀ w₂ : V, H.twistorTwoForm g s t w₁ w₂ = 0) ↔ H.twistorEndo s t w₁ = 0 := by
  have h := SetLike.ext_iff.mp (hH.ker_twistorTwoForm s t) w₁
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.ext_iff] at h
  exact h

end IsComplexHyperhermitian

section SplitTwistorDistribution

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Action of `(splitHypercomplex A).twistorEndo s t` on vertical vectors `splitVertical E u`. -/
theorem twistorEndo_splitHypercomplex_splitVertical (A : E →ₗ[ℂ] E) (s t : ℂ) (u : E) :
    (splitHypercomplex A).twistorEndo s t (splitVertical E u) =
      (2 * t) • (s • splitVertical E u + t • splitHorizontal A u) := by
  have hIu := splitHypercomplex_structI_splitVertical A u
  have hJu := splitHypercomplex_structJ_splitVertical A u
  have hKu : (splitHypercomplex A).structK (splitVertical E u) =
      (-Complex.I) • splitHorizontal A u := by
    rw [← neg_neg ((splitHypercomplex A).structK _),
      ← LinearComplexHypercomplex.structJ_apply_structI, hIu, map_smul, hJu, neg_smul]
  simp only [LinearComplexHypercomplex.twistorEndo_apply, hIu, hJu, hKu, smul_smul, mul_neg]
  rw [show 2 * Complex.I * s * t * Complex.I = -(2 * s * t) by
    calc
      2 * Complex.I * s * t * Complex.I = 2 * s * t * (Complex.I * Complex.I) := by ring
      _ = -(2 * s * t) := by rw [Complex.I_mul_I]; ring]
  rw [Complex.I_mul_I]
  module

/-- Action of `(splitHypercomplex A).twistorEndo s t` on horizontal vectors
`splitHorizontal A w`. -/
theorem twistorEndo_splitHypercomplex_splitHorizontal (A : E →ₗ[ℂ] E) (s t : ℂ) (w : E) :
    (splitHypercomplex A).twistorEndo s t (splitHorizontal A w) =
      (-2 * s) • (s • splitVertical E w + t • splitHorizontal A w) := by
  have hIw := splitHypercomplex_structI_splitHorizontal A w
  have hJw := splitHypercomplex_structJ_splitHorizontal A w
  have hKw : (splitHypercomplex A).structK (splitHorizontal A w) =
      (-Complex.I) • splitVertical E w := by
    rw [← neg_neg ((splitHypercomplex A).structK _),
      ← LinearComplexHypercomplex.structJ_apply_structI, hIw, map_smul, hJw, smul_neg,
      neg_neg, neg_smul]
  simp only [LinearComplexHypercomplex.twistorEndo_apply, hIw, hJw, hKw, smul_smul, mul_neg]
  rw [show 2 * Complex.I * s * t * Complex.I = -(2 * s * t) by
    calc
      2 * Complex.I * s * t * Complex.I = 2 * s * t * (Complex.I * Complex.I) := by ring
      _ = -(2 * s * t) := by rw [Complex.I_mul_I]; ring]
  rw [Complex.I_mul_I]
  module

/-- The twistor distribution `range (s • v + t • h)` is always contained in the kernel of
`(splitHypercomplex A).twistorEndo s t`. -/
theorem range_splitDistribution_le_ker_twistorEndo (A : E →ₗ[ℂ] E) (s t : ℂ) :
    LinearMap.range (s • splitVertical E + t • splitHorizontal A) ≤
      LinearMap.ker ((splitHypercomplex A).twistorEndo s t) := by
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_add, map_smul, map_smul, twistorEndo_splitHypercomplex_splitVertical,
    twistorEndo_splitHypercomplex_splitHorizontal]
  module

/-- **Twistor distribution kernel theorem**: for any `(s, t) ≠ (0, 0)` and any
`A : E →ₗ[ℂ] E`, `range (s • splitVertical E + t • splitHorizontal A)` equals
`ker ((splitHypercomplex A).twistorEndo s t)`. -/
theorem range_splitDistribution_eq_ker_twistorEndo (A : E →ₗ[ℂ] E)
    {s t : ℂ} (hst : (s, t) ≠ (0, 0)) :
    LinearMap.range (s • splitVertical E + t • splitHorizontal A) =
      LinearMap.ker ((splitHypercomplex A).twistorEndo s t) := by
  refine le_antisymm (range_splitDistribution_le_ker_twistorEndo A s t) ?_
  intro x hx
  rw [LinearMap.mem_ker] at hx
  let u : E := x.2 - A x.1
  let w : E := x.1
  have hx_decomp : x = splitVertical E u + splitHorizontal A w := by
    rw [add_comm]
    exact prod_eq_splitHorizontal_add_splitVertical A x
  have h_eval : (splitHypercomplex A).twistorEndo s t x =
      splitVertical E ((2 * s) • (t • u - s • w)) +
        splitHorizontal A ((2 * t) • (t • u - s • w)) := by
    conv_lhs => rw [hx_decomp]
    rw [map_add, twistorEndo_splitHypercomplex_splitVertical,
      twistorEndo_splitHypercomplex_splitHorizontal]
    simp only [map_smul, map_sub, smul_add, smul_sub, smul_smul]
    module
  rw [hx] at h_eval
  have hv_mem : splitVertical E ((2 * s) • (t • u - s • w)) ∈
      LinearMap.range (splitVertical E) ⊓ LinearMap.range (splitHorizontal A) := by
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [show splitVertical E ((2 * s) • (t • u - s • w)) =
        splitHorizontal A (-((2 * t) • (t • u - s • w))) by
      rw [map_neg, eq_neg_iff_add_eq_zero]; exact h_eval.symm]
    exact ⟨_, rfl⟩
  have hh_mem : splitHorizontal A ((2 * t) • (t • u - s • w)) ∈
      LinearMap.range (splitVertical E) ⊓ LinearMap.range (splitHorizontal A) := by
    refine ⟨?_, ⟨_, rfl⟩⟩
    rw [show splitHorizontal A ((2 * t) • (t • u - s • w)) =
        splitVertical E (-((2 * s) • (t • u - s • w))) by
      rw [map_neg, eq_neg_iff_add_eq_zero, add_comm]; exact h_eval.symm]
    exact ⟨_, rfl⟩
  rw [(isCompl_range_splitVertical_splitHorizontal A).disjoint.eq_bot,
    Submodule.mem_bot] at hv_mem hh_mem
  have hv_zero : (2 * s) • (t • u - s • w) = 0 := by
    simpa [splitVertical_apply] using congrArg Prod.snd hv_mem
  have hh_zero : (2 * t) • (t • u - s • w) = 0 := by
    simpa [splitHorizontal_apply] using congrArg Prod.fst hh_mem
  have hst' : s ≠ 0 ∨ t ≠ 0 := by
    by_contra h
    push Not at h
    exact hst (Prod.ext h.1 h.2)
  have hrel : t • u = s • w := by
    rcases hst' with hs | ht
    · exact sub_eq_zero.mp ((smul_eq_zero.mp hv_zero).resolve_left (mul_ne_zero two_ne_zero hs))
    · exact sub_eq_zero.mp ((smul_eq_zero.mp hh_zero).resolve_left (mul_ne_zero two_ne_zero ht))
  rw [LinearMap.mem_range]
  rcases hst' with hs | ht
  · refine ⟨s⁻¹ • u, ?_⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
      smul_smul, mul_inv_cancel₀ hs, one_smul, smul_comm t s⁻¹, ← map_smul, hrel, map_smul,
      smul_smul, inv_mul_cancel₀ hs, one_smul, ← hx_decomp]
  · refine ⟨t⁻¹ • w, ?_⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
      smul_comm s t⁻¹, ← map_smul, ← hrel, map_smul, smul_smul, inv_mul_cancel₀ ht, one_smul,
      smul_smul, mul_inv_cancel₀ ht, one_smul, ← hx_decomp]

/-- Under `IsComplexHyperhermitian (splitHypercomplex A) g` and `(s, t) ≠ (0, 0)`,
`range (s • splitVertical E + t • splitHorizontal A)` equals the kernel of
`twistorTwoForm (splitHypercomplex A) g s t`. -/
theorem range_splitDistribution_eq_ker_twistorTwoForm (A : E →ₗ[ℂ] E)
    {g : LinearMap.BilinForm ℂ (E × E)} (hH : IsComplexHyperhermitian (splitHypercomplex A) g)
    {s t : ℂ} (hst : (s, t) ≠ (0, 0)) :
    LinearMap.range (s • splitVertical E + t • splitHorizontal A) =
      LinearMap.ker ((splitHypercomplex A).twistorTwoForm g s t) := by
  rw [hH.ker_twistorTwoForm, range_splitDistribution_eq_ker_twistorEndo A hst]

/-- Pointwise two-form kernel characterization of the twistor distribution. -/
theorem mem_range_splitDistribution_iff_forall_twistorTwoForm (A : E →ₗ[ℂ] E)
    {g : LinearMap.BilinForm ℂ (E × E)} (hH : IsComplexHyperhermitian (splitHypercomplex A) g)
    {s t : ℂ} (hst : (s, t) ≠ (0, 0)) (w₁ : E × E) :
    w₁ ∈ LinearMap.range (s • splitVertical E + t • splitHorizontal A) ↔
      ∀ w₂ : E × E, (splitHypercomplex A).twistorTwoForm g s t w₁ w₂ = 0 := by
  rw [range_splitDistribution_eq_ker_twistorEndo A hst, LinearMap.mem_ker,
    ← hH.forall_twistorTwoForm_eq_zero_iff s t w₁]

/-- For an `ω`-symmetric endomorphism `A`, `range (s • splitVertical E + t • splitHorizontal A)`
equals the kernel of `(splitHypercomplex A).twistorTwoForm (splitMetric ω A) s t`. -/
theorem range_splitDistribution_eq_ker_twistorTwoForm_splitMetric
    {ω : LinearMap.BilinForm ℂ E} (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate)
    {A : E →ₗ[ℂ] E} (hSymm : ∀ w₁ w₂ : E, ω (A w₁) w₂ = ω (A w₂) w₁)
    {s t : ℂ} (hst : (s, t) ≠ (0, 0)) :
    LinearMap.range (s • splitVertical E + t • splitHorizontal A) =
      LinearMap.ker ((splitHypercomplex A).twistorTwoForm (splitMetric ω A) s t) :=
  range_splitDistribution_eq_ker_twistorTwoForm A
    (splitHypercomplex_isComplexHyperhermitian hAlt hNondeg hSymm) hst

/-- On the affine chart `s = 1`, `t = ε ≠ 0`, `range (v + ε h)` equals `range (h + ε⁻¹ v)`. -/
theorem range_splitVertical_add_smul_splitHorizontal_eq (A : E →ₗ[ℂ] E)
    {ε : ℂ} (hε : ε ≠ 0) :
    LinearMap.range (splitVertical E + ε • splitHorizontal A) =
      LinearMap.range (splitHorizontal A + ε⁻¹ • splitVertical E) := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨ε • w, ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul, smul_add, smul_smul]
    rw [mul_inv_cancel₀ hε, one_smul, add_comm]
  · rintro ⟨w, rfl⟩
    refine ⟨ε⁻¹ • w, ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul, smul_add, smul_smul]
    rw [inv_mul_cancel₀ hε, one_smul, add_comm]

/-- On the affine chart `s = 1`, `t = ε ≠ 0`, `range (h + ε⁻¹ v)` equals both
`ker ((splitHypercomplex A).twistorEndo 1 ε)` and the `-i`-eigenspace of
`(splitHypercomplex A).twistorPencilDown ε⁻¹`. -/
theorem range_splitHorizontal_add_inv_smul_splitVertical_eq (A : E →ₗ[ℂ] E)
    {ε : ℂ} (hε : ε ≠ 0) :
    LinearMap.range (splitHorizontal A + ε⁻¹ • splitVertical E) =
      LinearMap.ker ((splitHypercomplex A).twistorEndo 1 ε) ∧
      LinearMap.ker ((splitHypercomplex A).twistorEndo 1 ε) =
        Module.End.eigenspace ((splitHypercomplex A).twistorPencilDown ε⁻¹) (-Complex.I) := by
  refine ⟨?_, (splitHypercomplex A).ker_twistorEndo_one_eq_eigenspace_twistorPencilDown hε⟩
  rw [← range_splitVertical_add_smul_splitHorizontal_eq A hε,
    ← one_smul ℂ (splitVertical E)]
  exact range_splitDistribution_eq_ker_twistorEndo A (by simp)

end SplitTwistorDistribution

/-! ### $\mathbb{C}^*$-homogeneity scaling and twistor equivariance -/

section CStarEquivariance

section Algebraic

/-- Tangent differential `(m_t)_*(w, u) = (t • w, u)` of the $\mathbb{C}^*$-action
`m_t(z, θ) = (t • z, θ)` on `E × E`. -/
def splitTangentPushforward (E : Type*) [AddCommGroup E] [Module ℂ E] (t : ℂ) :
    E × E →ₗ[ℂ] E × E :=
  (t • LinearMap.fst ℂ E E).prod (LinearMap.snd ℂ E E)

@[simp, grind =] theorem splitTangentPushforward_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    (t : ℂ) (x : E × E) :
    splitTangentPushforward E t x = (t • x.1, x.2) := by rfl

@[simp] theorem splitTangentPushforward_one {E : Type*} [AddCommGroup E] [Module ℂ E] :
    splitTangentPushforward E 1 = LinearMap.id := by
  ext x <;> simp

theorem splitTangentPushforward_mul {E : Type*} [AddCommGroup E] [Module ℂ E] (t₁ t₂ : ℂ) :
    splitTangentPushforward E (t₁ * t₂) =
      (splitTangentPushforward E t₁).comp (splitTangentPushforward E t₂) := by
  ext x <;> simp [mul_smul]

/-- `splitTangentPushforward E t` promoted to a linear equivalence `(E × E) ≃ₗ[ℂ] (E × E)`
when `t ≠ 0`. -/
noncomputable def splitTangentEquiv (E : Type*) [AddCommGroup E] [Module ℂ E] {t : ℂ}
    (ht : t ≠ 0) :
    (E × E) ≃ₗ[ℂ] (E × E) where
  toFun := splitTangentPushforward E t
  map_add' := (splitTangentPushforward E t).map_add'
  map_smul' := (splitTangentPushforward E t).map_smul'
  invFun := splitTangentPushforward E t⁻¹
  left_inv x := by ext <;> simp [smul_smul, inv_mul_cancel₀ ht]
  right_inv x := by ext <;> simp [smul_smul, mul_inv_cancel₀ ht]

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

@[simp, grind =] theorem splitTangentEquiv_apply {t : ℂ} (ht : t ≠ 0) (x : E × E) :
    splitTangentEquiv E ht x = (t • x.1, x.2) := by rfl

@[simp, grind =] theorem splitTangentEquiv_symm_apply {t : ℂ} (ht : t ≠ 0) (x : E × E) :
    (splitTangentEquiv E ht).symm x = (t⁻¹ • x.1, x.2) := by rfl

@[simp] theorem splitTangentEquiv_toLinearMap {t : ℂ} (ht : t ≠ 0) :
    (splitTangentEquiv E ht).toLinearMap = splitTangentPushforward E t := by rfl

/-- `(m_t)_* ∘ v = v`, equivalently `(m_t)_* (v u) = t⁻¹ • v (t • u)` for `t ≠ 0`. -/
theorem splitTangentPushforward_comp_splitVertical (t : ℂ) :
    (splitTangentPushforward E t).comp (splitVertical E) = splitVertical E := by
  ext u <;> simp

/-- Equivariant base-pushforward form `(m_t)_* (v u) = t⁻¹ • v (t • u)` for `t ≠ 0`. -/
theorem splitTangentPushforward_splitVertical_eq {t : ℂ} (ht : t ≠ 0) (u : E) :
    splitTangentPushforward E t (splitVertical E u) = t⁻¹ • splitVertical E (t • u) := by
  ext <;> simp [smul_smul, inv_mul_cancel₀ ht]

/-- Under `A(t z, θ) = t⁻¹ • A(z, θ)`, `(m_t)_* ∘ h_A = t • h_{t⁻¹ A}`. -/
theorem splitTangentPushforward_comp_splitHorizontal (A : E →ₗ[ℂ] E) {t : ℂ} (ht : t ≠ 0) :
    (splitTangentPushforward E t).comp (splitHorizontal A) = t • splitHorizontal (t⁻¹ • A) := by
  ext w <;> simp [smul_smul, mul_inv_cancel₀ ht]

/-- Equivariant base-pushforward form `(m_t)_* (h_A w) = h_{t⁻¹ A} (t • w)` for `t ≠ 0`. -/
theorem splitTangentPushforward_splitHorizontal_eq (A : E →ₗ[ℂ] E) {t : ℂ} (ht : t ≠ 0)
    (w : E) :
    splitTangentPushforward E t (splitHorizontal A w) = splitHorizontal (t⁻¹ • A) (t • w) := by
  ext <;> simp [smul_smul, mul_inv_cancel₀ ht]

/-- Composition of `(m_t)_*` with `s • v + t' • h_A` scales `[s : t'] ↦ [s : t t']`. -/
theorem splitTangentPushforward_comp_splitDistribution (A : E →ₗ[ℂ] E)
    {t : ℂ} (ht : t ≠ 0) (s t' : ℂ) :
    (splitTangentPushforward E t).comp (s • splitVertical E + t' • splitHorizontal A) =
      s • splitVertical E + (t * t') • splitHorizontal (t⁻¹ • A) := by
  rw [LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_smul,
    splitTangentPushforward_comp_splitVertical, splitTangentPushforward_comp_splitHorizontal A ht,
    smul_smul, mul_comm t' t]

/-- **Twistor distribution $\mathbb{C}^*$-equivariance**: `(m_t)_*` maps
`range (s • v + t' • h_A)` onto `range (s • v + (t * t') • h_{t⁻¹ A})`, matching
`[s : t'] ↦ [s : t t'] = [t⁻¹ s : t']` on $\mathbb{P}^1$. -/
theorem map_range_splitDistribution_pushforward (A : E →ₗ[ℂ] E)
    {t : ℂ} (ht : t ≠ 0) (s t' : ℂ) :
    Submodule.map (splitTangentPushforward E t)
        (LinearMap.range (s • splitVertical E + t' • splitHorizontal A)) =
      LinearMap.range (s • splitVertical E + (t * t') • splitHorizontal (t⁻¹ • A)) ∧
      LinearMap.range (s • splitVertical E + (t * t') • splitHorizontal (t⁻¹ • A)) =
        LinearMap.range ((t⁻¹ * s) • splitVertical E + t' • splitHorizontal (t⁻¹ • A)) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.range_comp, splitTangentPushforward_comp_splitDistribution A ht s t']
  · ext x
    rw [LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨t • w, ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul, smul_add, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
    · rintro ⟨w, rfl⟩
      refine ⟨t⁻¹ • w, ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul, smul_add, smul_smul]
      rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]

private lemma splitTangentEquiv_splitVertical {t : ℂ} (ht : t ≠ 0) (u : E) :
    splitTangentEquiv E ht (splitVertical E u) = splitVertical E u := by
  ext <;> simp

private lemma splitTangentEquiv_symm_splitVertical {t : ℂ} (ht : t ≠ 0) (u : E) :
    (splitTangentEquiv E ht).symm (splitVertical E u) = splitVertical E u := by
  ext <;> simp

private lemma splitTangentEquiv_splitHorizontal (A : E →ₗ[ℂ] E) {t : ℂ} (ht : t ≠ 0) (w : E) :
    splitTangentEquiv E ht (splitHorizontal A w) = splitHorizontal (t⁻¹ • A) (t • w) :=
  splitTangentPushforward_splitHorizontal_eq A ht w

private lemma splitTangentEquiv_symm_splitHorizontal (A : E →ₗ[ℂ] E) {t : ℂ} (ht : t ≠ 0)
    (w : E) :
    (splitTangentEquiv E ht).symm (splitHorizontal (t⁻¹ • A) w) = t⁻¹ • splitHorizontal A w := by
  ext <;> simp

/-- Pullback of `splitHypercomplex (t⁻¹ • A)` under `(m_t)_*` leaves `I` invariant:
`m_t^* I = I`. -/
theorem pullback_splitHypercomplex_structI (A : E →ₗ[ℂ] E) {t : ℂ} (ht : t ≠ 0) :
    ((splitHypercomplex (t⁻¹ • A)).pullback (splitTangentEquiv E ht)).structI =
      (splitHypercomplex A).structI := by
  refine LinearMap.ext fun x ↦ ?_
  rw [prod_eq_splitHorizontal_add_splitVertical A x, map_add, map_add]
  congr 1
  · simp only [LinearComplexHypercomplex.pullback_structI_apply,
      splitTangentEquiv_splitHorizontal A ht, splitHypercomplex_structI_splitHorizontal, map_smul,
      splitTangentEquiv_symm_splitHorizontal A ht, smul_smul]
    rw [mul_comm t (-Complex.I), mul_assoc, mul_inv_cancel₀ ht, mul_one]
  · simp only [LinearComplexHypercomplex.pullback_structI_apply,
      splitTangentEquiv_splitVertical ht, splitHypercomplex_structI_splitVertical, map_smul,
      splitTangentEquiv_symm_splitVertical ht]

/-- Pullback of `J - i K` under `(m_t)_*` scales with weight `1`:
`m_t^* (J - i K) = t • (J - i K)`. -/
theorem pullback_splitHypercomplex_J_sub_I_K (A : E →ₗ[ℂ] E) {t : ℂ} (ht : t ≠ 0) :
    let H' := (splitHypercomplex (t⁻¹ • A)).pullback (splitTangentEquiv E ht)
    H'.structJ - Complex.I • H'.structK =
      t • ((splitHypercomplex A).structJ - Complex.I • (splitHypercomplex A).structK) := by
  refine LinearMap.ext fun x ↦ ?_
  have hVert : ∀ B : E →ₗ[ℂ] E, ∀ u : E,
      ((splitHypercomplex B).structJ - Complex.I • (splitHypercomplex B).structK)
        (splitVertical E u) = 0 := by
    intro B u
    have hK : (splitHypercomplex B).structK (splitVertical E u) =
        (-Complex.I) • splitHorizontal B u := by
      rw [← neg_neg ((splitHypercomplex B).structK _),
        ← LinearComplexHypercomplex.structJ_apply_structI,
        splitHypercomplex_structI_splitVertical, map_smul,
        splitHypercomplex_structJ_splitVertical, neg_smul]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply,
      splitHypercomplex_structJ_splitVertical, hK, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul, sub_self]
  have hHoriz : ∀ B : E →ₗ[ℂ] E, ∀ w : E,
      ((splitHypercomplex B).structJ - Complex.I • (splitHypercomplex B).structK)
        (splitHorizontal B w) = (-2 : ℂ) • splitVertical E w := by
    intro B w
    have hK : (splitHypercomplex B).structK (splitHorizontal B w) =
        (-Complex.I) • splitVertical E w := by
      rw [← neg_neg ((splitHypercomplex B).structK _),
        ← LinearComplexHypercomplex.structJ_apply_structI,
        splitHypercomplex_structI_splitHorizontal, map_smul,
        splitHypercomplex_structJ_splitHorizontal, smul_neg, neg_neg, neg_smul]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply,
      splitHypercomplex_structJ_splitHorizontal, hK, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul]
    module
  rw [prod_eq_splitHorizontal_add_splitVertical A x, map_add, map_add]
  congr 1
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply,
      LinearComplexHypercomplex.pullback_structJ_apply,
      LinearComplexHypercomplex.pullback_structK_apply,
      splitTangentEquiv_splitHorizontal A ht]
    rw [← map_smul ((splitTangentEquiv E ht).symm), ← map_sub ((splitTangentEquiv E ht).symm)]
    have hL := hHoriz (t⁻¹ • A) (t • x.1)
    have hR := hHoriz A x.1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply] at hL hR
    rw [hL, hR, map_smul, splitTangentEquiv_symm_splitVertical ht, map_smul, smul_comm (-2 : ℂ) t]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply,
      LinearComplexHypercomplex.pullback_structJ_apply,
      LinearComplexHypercomplex.pullback_structK_apply,
      splitTangentEquiv_splitVertical ht]
    rw [← map_smul ((splitTangentEquiv E ht).symm), ← map_sub ((splitTangentEquiv E ht).symm)]
    have hL := hVert (t⁻¹ • A) (x.2 - A x.1)
    have hR := hVert A (x.2 - A x.1)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply] at hL hR
    rw [hL, hR, map_zero, smul_zero]

/-- Pullback of `J + i K` under `(m_t)_*` scales with weight `-1`:
`m_t^* (J + i K) = t⁻¹ • (J + i K)`. -/
theorem pullback_splitHypercomplex_J_add_I_K (A : E →ₗ[ℂ] E) {t : ℂ} (ht : t ≠ 0) :
    let H' := (splitHypercomplex (t⁻¹ • A)).pullback (splitTangentEquiv E ht)
    H'.structJ + Complex.I • H'.structK =
      t⁻¹ • ((splitHypercomplex A).structJ + Complex.I • (splitHypercomplex A).structK) := by
  refine LinearMap.ext fun x ↦ ?_
  have hVert : ∀ B : E →ₗ[ℂ] E, ∀ u : E,
      ((splitHypercomplex B).structJ + Complex.I • (splitHypercomplex B).structK)
        (splitVertical E u) = (2 : ℂ) • splitHorizontal B u := by
    intro B u
    have hK : (splitHypercomplex B).structK (splitVertical E u) =
        (-Complex.I) • splitHorizontal B u := by
      rw [← neg_neg ((splitHypercomplex B).structK _),
        ← LinearComplexHypercomplex.structJ_apply_structI,
        splitHypercomplex_structI_splitVertical, map_smul,
        splitHypercomplex_structJ_splitVertical, neg_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      splitHypercomplex_structJ_splitVertical, hK, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul]
    module
  have hHoriz : ∀ B : E →ₗ[ℂ] E, ∀ w : E,
      ((splitHypercomplex B).structJ + Complex.I • (splitHypercomplex B).structK)
        (splitHorizontal B w) = 0 := by
    intro B w
    have hK : (splitHypercomplex B).structK (splitHorizontal B w) =
        (-Complex.I) • splitVertical E w := by
      rw [← neg_neg ((splitHypercomplex B).structK _),
        ← LinearComplexHypercomplex.structJ_apply_structI,
        splitHypercomplex_structI_splitHorizontal, map_smul,
        splitHypercomplex_structJ_splitHorizontal, smul_neg, neg_neg, neg_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      splitHypercomplex_structJ_splitHorizontal, hK, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul, neg_add_cancel]
  rw [prod_eq_splitHorizontal_add_splitVertical A x, map_add, map_add]
  congr 1
  · simp only [LinearMap.add_apply, LinearMap.smul_apply,
      LinearComplexHypercomplex.pullback_structJ_apply,
      LinearComplexHypercomplex.pullback_structK_apply,
      splitTangentEquiv_splitHorizontal A ht]
    rw [← map_smul ((splitTangentEquiv E ht).symm), ← map_add ((splitTangentEquiv E ht).symm)]
    have hL := hHoriz (t⁻¹ • A) (t • x.1)
    have hR := hHoriz A x.1
    simp only [LinearMap.add_apply, LinearMap.smul_apply] at hL hR
    rw [hL, hR, map_zero, smul_zero]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply,
      LinearComplexHypercomplex.pullback_structJ_apply,
      LinearComplexHypercomplex.pullback_structK_apply,
      splitTangentEquiv_splitVertical ht]
    rw [← map_smul ((splitTangentEquiv E ht).symm), ← map_add ((splitTangentEquiv E ht).symm)]
    have hL := hVert (t⁻¹ • A) (x.2 - A x.1)
    have hR := hVert A (x.2 - A x.1)
    simp only [LinearMap.add_apply, LinearMap.smul_apply] at hL hR
    rw [hL, hR, map_smul, splitTangentEquiv_symm_splitHorizontal A ht, smul_comm (2 : ℂ) t⁻¹]

private lemma omegaI_splitTangentPushforward (ω : LinearMap.BilinForm ℂ E) (t : ℂ)
    (x y : E × E) :
    omegaI ω (splitTangentPushforward E t x) (splitTangentPushforward E t y) =
      t * omegaI ω x y := by
  simp only [omegaI_apply, splitTangentPushforward_apply, ω.smul_left]
  ring

/-- Pullback of `splitMetric ω (t⁻¹ • A)` under `(m_t)_*` scales with weight `1`:
`m_t^* g = t • g`. -/
theorem pullback_splitMetric (ω : LinearMap.BilinForm ℂ E) (A : E →ₗ[ℂ] E)
    {t : ℂ} (ht : t ≠ 0) :
    (splitMetric ω (t⁻¹ • A)).comp (splitTangentPushforward E t) (splitTangentPushforward E t) =
      t • splitMetric ω A := by
  refine LinearMap.BilinForm.ext fun x y ↦ ?_
  rw [LinearMap.BilinForm.comp_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    splitMetric_apply, splitMetric_apply]
  have hI : (splitHypercomplex (t⁻¹ • A)).structI (splitTangentPushforward E t x) =
      splitTangentPushforward E t ((splitHypercomplex A).structI x) := by
    have h := LinearMap.congr_fun (pullback_splitHypercomplex_structI A ht) x
    rw [LinearComplexHypercomplex.pullback_structI_apply] at h
    have h' := congrArg (splitTangentEquiv E ht) h
    rw [LinearEquiv.apply_symm_apply] at h'
    exact h'
  rw [hI, ← map_neg (splitTangentPushforward E t), omegaI_splitTangentPushforward]

/-- Twistor equivariance of `twistorEndo`:
`((splitHypercomplex (t⁻¹ • A)).pullback (splitTangentEquiv E ht)).twistorEndo s (t * t')`
equals `t • (splitHypercomplex A).twistorEndo s t'`. -/
theorem pullback_splitHypercomplex_twistorEndo (A : E →ₗ[ℂ] E) {t : ℂ} (ht : t ≠ 0) (s t' : ℂ) :
    ((splitHypercomplex (t⁻¹ • A)).pullback (splitTangentEquiv E ht)).twistorEndo s (t * t') =
      t • (splitHypercomplex A).twistorEndo s t' := by
  rw [LinearComplexHypercomplex.twistorEndo, LinearComplexHypercomplex.twistorEndo,
    pullback_splitHypercomplex_structI A ht, pullback_splitHypercomplex_J_sub_I_K A ht,
    pullback_splitHypercomplex_J_add_I_K A ht]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_add, smul_sub,
    smul_smul]
  have h1 : (t * t') ^ 2 * t⁻¹ = t * t' ^ 2 := by
    calc
      (t * t') ^ 2 * t⁻¹ = (t * t⁻¹) * (t * t' ^ 2) := by ring
      _ = t * t' ^ 2 := by rw [mul_inv_cancel₀ ht, one_mul]
  have h2 : s ^ 2 * (t * Complex.I) = t * (s ^ 2 * Complex.I) := by ring
  have h3 : (t * t') ^ 2 * (t⁻¹ * Complex.I) = t * (t' ^ 2 * Complex.I) := by
    calc
      (t * t') ^ 2 * (t⁻¹ * Complex.I) = (t * t⁻¹) * (t * (t' ^ 2 * Complex.I)) := by ring
      _ = t * (t' ^ 2 * Complex.I) := by rw [mul_inv_cancel₀ ht, one_mul]
  rw [h1, h2, h3, show 2 * Complex.I * s * (t * t') = t * (2 * Complex.I * s * t') by ring,
    mul_comm (s ^ 2) t]

/-- Pointwise $\mathbb{C}^*$-equivariance of `twistorTwoForm`:
evaluating at `(d_t x, d_t y)` with parameter `(s, t * t')` scales by `t ^ 2`. -/
theorem pullback_splitHypercomplex_twistorTwoForm (ω : LinearMap.BilinForm ℂ E) (A : E →ₗ[ℂ] E)
    {t : ℂ} (ht : t ≠ 0) (s t' : ℂ) :
    ((splitHypercomplex (t⁻¹ • A)).twistorTwoForm (splitMetric ω (t⁻¹ • A)) s (t * t')).comp
        (splitTangentPushforward E t) (splitTangentPushforward E t) =
      t ^ 2 • (splitHypercomplex A).twistorTwoForm (splitMetric ω A) s t' := by
  refine LinearMap.BilinForm.ext fun x y ↦ ?_
  rw [LinearMap.BilinForm.comp_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearComplexHypercomplex.twistorTwoForm_apply_eq,
    LinearComplexHypercomplex.twistorTwoForm_apply_eq]
  have hEndo :
      (splitHypercomplex (t⁻¹ • A)).twistorEndo s (t * t') (splitTangentPushforward E t x) =
        splitTangentPushforward E t (t • (splitHypercomplex A).twistorEndo s t' x) := by
    have h := LinearMap.congr_fun (pullback_splitHypercomplex_twistorEndo A ht s t') x
    rw [LinearComplexHypercomplex.pullback_twistorEndo_apply] at h
    have h' := congrArg (splitTangentEquiv E ht) h
    rw [LinearEquiv.apply_symm_apply] at h'
    exact h'
  rw [hEndo, map_smul (splitTangentPushforward E t), map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hg := LinearMap.BilinForm.congr_fun (pullback_splitMetric ω A ht)
    ((splitHypercomplex A).twistorEndo s t' x) y
  rw [LinearMap.BilinForm.comp_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    at hg
  rw [hg]
  ring

end Algebraic

section LieDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Infinitesimal Lie derivative identity `\mathcal{L}_E(I) = 0`: differentiating `m_t^* I`
with respect to `t` at `t = 1` gives `0`. -/
theorem hasDerivAt_pullback_splitHypercomplex_I (A : E →ₗ[ℂ] E) (x : E × E) :
    HasDerivAt (fun t : ℂ ↦
      splitTangentPushforward E t⁻¹
        ((splitHypercomplex (t⁻¹ • A)).structI (splitTangentPushforward E t x))) 0 1 := by
  refine (hasDerivAt_const (1 : ℂ) ((splitHypercomplex A).structI x)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds one_ne_zero] with t ht
  have h := LinearMap.congr_fun (pullback_splitHypercomplex_structI A ht) x
  simpa only [LinearComplexHypercomplex.pullback_structI_apply, splitTangentEquiv_apply,
    splitTangentEquiv_symm_apply, splitTangentPushforward_apply] using h

/-- Infinitesimal Lie derivative identity `\mathcal{L}_E(J - i K) = +(J - i K)` at `t = 1`. -/
theorem hasDerivAt_pullback_J_sub_I_K (A : E →ₗ[ℂ] E) (x : E × E) :
    HasDerivAt (fun t : ℂ ↦
      splitTangentPushforward E t⁻¹
        (((splitHypercomplex (t⁻¹ • A)).structJ -
          Complex.I • (splitHypercomplex (t⁻¹ • A)).structK) (splitTangentPushforward E t x)))
      (((splitHypercomplex A).structJ - Complex.I • (splitHypercomplex A).structK) x) 1 := by
  have hbase : HasDerivAt (fun t : ℂ ↦
      t • ((splitHypercomplex A).structJ - Complex.I • (splitHypercomplex A).structK) x)
      ((1 : ℂ) • ((splitHypercomplex A).structJ - Complex.I • (splitHypercomplex A).structK) x)
      1 :=
    (hasDerivAt_id (1 : ℂ)).smul_const _
  rw [one_smul] at hbase
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds one_ne_zero] with t ht
  have h := LinearMap.congr_fun (pullback_splitHypercomplex_J_sub_I_K A ht) x
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply,
    LinearComplexHypercomplex.pullback_structJ_apply,
    LinearComplexHypercomplex.pullback_structK_apply, splitTangentEquiv_apply,
    splitTangentEquiv_symm_apply, splitTangentPushforward_apply, map_sub, map_smul] using h

/-- Infinitesimal Lie derivative identity `\mathcal{L}_E(J + i K) = -(J + i K)` at `t = 1`. -/
theorem hasDerivAt_pullback_J_add_I_K (A : E →ₗ[ℂ] E) (x : E × E) :
    HasDerivAt (fun t : ℂ ↦
      splitTangentPushforward E t⁻¹
        (((splitHypercomplex (t⁻¹ • A)).structJ +
          Complex.I • (splitHypercomplex (t⁻¹ • A)).structK) (splitTangentPushforward E t x)))
      (-(((splitHypercomplex A).structJ + Complex.I • (splitHypercomplex A).structK) x)) 1 := by
  have hbase : HasDerivAt (fun t : ℂ ↦
      t⁻¹ • ((splitHypercomplex A).structJ + Complex.I • (splitHypercomplex A).structK) x)
      ((-((1 : ℂ) ^ 2)⁻¹) •
        ((splitHypercomplex A).structJ + Complex.I • (splitHypercomplex A).structK) x) 1 :=
    (hasDerivAt_inv one_ne_zero).smul_const _
  rw [one_pow, inv_one, neg_smul, one_smul] at hbase
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds one_ne_zero] with t ht
  have h := LinearMap.congr_fun (pullback_splitHypercomplex_J_add_I_K A ht) x
  simpa only [LinearMap.add_apply, LinearMap.smul_apply,
    LinearComplexHypercomplex.pullback_structJ_apply,
    LinearComplexHypercomplex.pullback_structK_apply, splitTangentEquiv_apply,
    splitTangentEquiv_symm_apply, splitTangentPushforward_apply, map_add, map_smul] using h

/-- Infinitesimal Lie derivative identity `\mathcal{L}_E(g) = g` at `t = 1`. -/
theorem hasDerivAt_pullback_splitMetric (ω : LinearMap.BilinForm ℂ E) (A : E →ₗ[ℂ] E)
    (x y : E × E) :
    HasDerivAt (fun t : ℂ ↦
      splitMetric ω (t⁻¹ • A) (splitTangentPushforward E t x) (splitTangentPushforward E t y))
      (splitMetric ω A x y) 1 := by
  have hbase : HasDerivAt (fun t : ℂ ↦ t * splitMetric ω A x y) (splitMetric ω A x y) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).mul_const (splitMetric ω A x y)
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds one_ne_zero] with t ht
  simpa [LinearMap.BilinForm.comp_apply, LinearMap.smul_apply, smul_eq_mul] using
    LinearMap.BilinForm.congr_fun (pullback_splitMetric ω A ht) x y

end LieDerivatives

end CStarEquivariance

/-! ### Non-linear twistor ODE and flat translation-flow solutions -/

section TwistorODE

private lemma sum_smul_single {n : ℕ} (v : Fin n → ℂ) :
    ∑ i : Fin n, v i • (Pi.single i (1 : ℂ) : Fin n → ℂ) = v := by
  ext j
  simp [Pi.single_apply]

/-- The translation-flow family `y(ε, z, θ) = y₀(θ - ε⁻¹ • z)` is diagonally
$\mathbb{C}^*$-invariant. -/
theorem translationFlow_cstar_invariant {n : ℕ} {Z : Type*} (y₀ : (Fin n → ℂ) → Z)
    {t ε : ℂ} (ht : t ≠ 0) (z θ : Fin n → ℂ) :
    y₀ (θ - (t * ε)⁻¹ • (t • z)) = y₀ (θ - ε⁻¹ • z) := by
  congr 2
  rw [smul_smul, mul_inv, mul_comm t⁻¹ ε⁻¹, mul_assoc, inv_mul_cancel₀ ht, mul_one]

section NormedTarget

variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- **Euler $\mathbb{C}^*$-invariance PDE**: differentiating the diagonal $\mathbb{C}^*$-invariance
`y(t * ε, t • z, θ) = y(ε, z, θ)` at `t = 1` yields
`ε • ∂_ε y + ∑ i, z_i • ∂_{z_i} y = 0`. -/
theorem euler_invariance_pde {y : ℂ → (Fin n → ℂ) × (Fin n → ℂ) → Z}
    {ε : ℂ} {z θ : Fin n → ℂ}
    (hDiff : DifferentiableAt ℂ (Function.uncurry y) (ε, (z, θ)))
    (hInv : ∀ᶠ t : ℂ in 𝓝 (1 : ℂ), y (t * ε) (t • z, θ) = y ε (z, θ)) :
    ε • deriv (fun ε' ↦ y ε' (z, θ)) ε +
      ∑ i : Fin n, z i • fderiv ℂ (fun x' ↦ y ε x') (z, θ) (Pi.single i 1, 0) = 0 := by
  let F : ℂ × ((Fin n → ℂ) × (Fin n → ℂ)) → Z := Function.uncurry y
  let φ : ℂ → ℂ × ((Fin n → ℂ) × (Fin n → ℂ)) := fun t ↦ (t * ε, (t • z, θ))
  have hφ1 : HasDerivAt (fun t : ℂ ↦ t * ε) ε 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).mul_const ε
  have hφ2 : HasDerivAt (fun t : ℂ ↦ t • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
  have hφ : HasDerivAt φ (ε, (z, 0)) 1 :=
    hφ1.prodMk (hφ2.prodMk (hasDerivAt_const 1 θ))
  have hF : HasFDerivAt F (fderiv ℂ F (ε, (z, θ))) (φ 1) := by
    simpa [φ] using hDiff.hasFDerivAt
  have hComp : HasDerivAt (F ∘ φ) (fderiv ℂ F (ε, (z, θ)) (ε, (z, 0))) 1 :=
    hF.comp_hasDerivAt 1 hφ
  have hConst : HasDerivAt (F ∘ φ) 0 1 :=
    (hasDerivAt_const (1 : ℂ) (y ε (z, θ))).congr_of_eventuallyEq hInv
  have hTotal : fderiv ℂ F (ε, (z, θ)) (ε, (z, 0)) = 0 := hComp.unique hConst
  have hEps : HasDerivAt (fun ε' : ℂ ↦ (ε', (z, θ))) (1, (0, 0)) ε :=
    (hasDerivAt_id ε).prodMk (hasDerivAt_const ε (z, θ))
  have hDerivEps :
      HasDerivAt (fun ε' ↦ y ε' (z, θ)) (fderiv ℂ F (ε, (z, θ)) (1, (0, 0))) ε := by
    change HasDerivAt (F ∘ fun ε' : ℂ ↦ (ε', (z, θ))) _ ε
    exact hDiff.hasFDerivAt.comp_hasDerivAt ε hEps
  have hEqEps : fderiv ℂ F (ε, (z, θ)) (1, (0, 0)) = deriv (fun ε' ↦ y ε' (z, θ)) ε :=
    hDerivEps.deriv.symm
  have hIncl : HasFDerivAt (fun x' : (Fin n → ℂ) × (Fin n → ℂ) ↦ (ε, x'))
      ((0 : ((Fin n → ℂ) × (Fin n → ℂ)) →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ _))
      (z, θ) :=
    (hasFDerivAt_const ε (z, θ)).prodMk (hasFDerivAt_id (z, θ))
  have hCompX : HasFDerivAt (fun x' ↦ y ε x')
      ((fderiv ℂ F (ε, (z, θ))).comp
        ((0 : ((Fin n → ℂ) × (Fin n → ℂ)) →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ _)))
      (z, θ) :=
    hDiff.hasFDerivAt.comp (z, θ) hIncl
  have hEqX : ∀ v : (Fin n → ℂ) × (Fin n → ℂ),
      fderiv ℂ (fun x' ↦ y ε x') (z, θ) v = fderiv ℂ F (ε, (z, θ)) (0, v) := fun v ↦ by
    rw [hCompX.fderiv]
    rfl
  have hDecomp : (ε, (z, (0 : Fin n → ℂ))) =
      ε • ((1 : ℂ), ((0 : Fin n → ℂ), (0 : Fin n → ℂ))) +
        ∑ i : Fin n, z i • ((0 : ℂ), (Pi.single i (1 : ℂ), (0 : Fin n → ℂ))) := by
    ext i
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Prod.fst_sum, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hDecomp, map_add, map_smul, map_sum, hEqEps] at hTotal
  simpa only [map_smul, hEqX] using hTotal

/-- Abstract split-connection twistor ODE: for any connection matrix `A : E →ₗ[ℂ] E`,
diagonal $\mathbb{C}^*$-invariance and `h_ε`-annihilation imply the twistor ODE. -/
theorem twistor_ode_of_splitOp {y : ℂ → (Fin n → ℂ) × (Fin n → ℂ) → Z}
    {A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)} {ε : ℂ} (hε : ε ≠ 0) {z θ : Fin n → ℂ}
    (hDiff : DifferentiableAt ℂ (Function.uncurry y) (ε, (z, θ)))
    (hInv : ∀ᶠ t : ℂ in 𝓝 (1 : ℂ), y (t * ε) (t • z, θ) = y ε (z, θ))
    (hAnn : ∀ i : Fin n,
      fderiv ℂ (fun x' ↦ y ε x') (z, θ)
        (Pi.single i 1, ε⁻¹ • Pi.single i 1 + A (Pi.single i 1)) = 0) :
    deriv (fun ε' ↦ y ε' (z, θ)) ε =
      (ε ^ 2)⁻¹ • ∑ i : Fin n, z i •
        fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single i 1) +
        ε⁻¹ • ∑ i : Fin n, ∑ q : Fin n, (z i * A (Pi.single i 1) q) •
          fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single q 1) := by
  have hEuler := euler_invariance_pde hDiff hInv
  have hZ : ∀ i : Fin n,
      fderiv ℂ (fun x' ↦ y ε x') (z, θ) (Pi.single i 1, 0) =
        -(ε⁻¹ • fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single i 1) +
          ∑ q : Fin n, A (Pi.single i 1) q •
            fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single q 1)) := by
    intro i
    have hvec : (Pi.single i (1 : ℂ), ε⁻¹ • Pi.single i (1 : ℂ) + A (Pi.single i 1)) =
        (Pi.single i 1, (0 : Fin n → ℂ)) + ε⁻¹ • ((0 : Fin n → ℂ), Pi.single i 1) +
          ∑ q : Fin n, A (Pi.single i 1) q • ((0 : Fin n → ℂ), Pi.single q 1) := by
      ext j
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Pi.single_apply]
    have hi := hAnn i
    rw [hvec, map_add, map_add, map_smul, map_sum] at hi
    simp only [map_smul] at hi
    exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hi)
  have hEpsDeriv : ε • deriv (fun ε' ↦ y ε' (z, θ)) ε =
      ε⁻¹ • ∑ i : Fin n, z i • fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single i 1) +
        ∑ i : Fin n, ∑ q : Fin n, (z i * A (Pi.single i 1) q) •
          fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single q 1) := by
    have h1 := eq_neg_of_add_eq_zero_left hEuler
    rw [h1]
    simp only [hZ, smul_neg, Finset.sum_neg_distrib, neg_neg, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul, mul_comm (z _), ← smul_comm ε⁻¹]
  have hmul := congrArg (fun v : Z ↦ ε⁻¹ • v) hEpsDeriv
  simp only [smul_smul, inv_mul_cancel₀ hε, one_smul, smul_add] at hmul
  rw [hmul, show ε⁻¹ * ε⁻¹ = (ε ^ 2)⁻¹ by ring]

/-- **Non-linear Twistor ODE**: given diagonal $\mathbb{C}^*$-invariance and `h_ε`-annihilation
with Plebański connection `plebanskiField η W (z, θ)`, `y(ε, z, θ)` satisfies
`∂_ε y = ε⁻² ∑_i z_i ∂_{θ_i} y + ε⁻¹ ∑_{i,p,q} η_{pq} z_i (∂_{θ_p} ∂_{θ_i} W) ∂_{θ_q} y`. -/
theorem nonlinear_twistor_ode {y : ℂ → (Fin n → ℂ) × (Fin n → ℂ) → Z}
    {η : Matrix (Fin n) (Fin n) ℂ} {W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    {ε : ℂ} (hε : ε ≠ 0) {z θ : Fin n → ℂ}
    (hDiff : DifferentiableAt ℂ (Function.uncurry y) (ε, (z, θ)))
    (hInv : ∀ t : ℂ, t ≠ 0 → y (t * ε) (t • z, θ) = y ε (z, θ))
    (hAnn : ∀ i : Fin n,
      fderiv ℂ (fun x' ↦ y ε x') (z, θ)
        (Pi.single i 1, ε⁻¹ • Pi.single i 1 + plebanskiField η W (z, θ) (Pi.single i 1)) = 0) :
    deriv (fun ε' ↦ y ε' (z, θ)) ε =
      (ε ^ 2)⁻¹ • ∑ i : Fin n, z i •
        fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single i 1) +
        ε⁻¹ • ∑ i : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (η p q * z i * partialThetaDeriv (partialThetaDeriv W i) p (z, θ)) •
            fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single q 1) := by
  have hInv' : ∀ᶠ t : ℂ in 𝓝 (1 : ℂ), y (t * ε) (t • z, θ) = y ε (z, θ) :=
    (eventually_ne_nhds one_ne_zero).mono hInv
  rw [twistor_ode_of_splitOp hε hDiff hInv' hAnn]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [plebanskiField_apply_single, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show z i * (η p q * partialThetaDeriv (partialThetaDeriv W i) p (z, θ)) =
    η p q * z i * partialThetaDeriv (partialThetaDeriv W i) p (z, θ) by ring]

/-- Open-neighborhood version of `nonlinear_twistor_ode` for `y` differentiable on `S ×ˢ U`
with `S ⊆ ℂ` and `U ⊆ E × E` open. -/
theorem nonlinear_twistor_ode_on {y : ℂ → (Fin n → ℂ) × (Fin n → ℂ) → Z}
    {η : Matrix (Fin n) (Fin n) ℂ} {W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    {S : Set ℂ} {U : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsOpen S) (hU : IsOpen U)
    (hDiff : DifferentiableOn ℂ (Function.uncurry y) (S ×ˢ U))
    {ε : ℂ} (hεS : ε ∈ S) (hε : ε ≠ 0) {z θ : Fin n → ℂ} (hxU : (z, θ) ∈ U)
    (hInv : ∀ t : ℂ, t ≠ 0 → t * ε ∈ S → (t • z, θ) ∈ U → y (t * ε) (t • z, θ) = y ε (z, θ))
    (hAnn : ∀ i : Fin n,
      fderiv ℂ (fun x' ↦ y ε x') (z, θ)
        (Pi.single i 1, ε⁻¹ • Pi.single i 1 + plebanskiField η W (z, θ) (Pi.single i 1)) = 0) :
    deriv (fun ε' ↦ y ε' (z, θ)) ε =
      (ε ^ 2)⁻¹ • ∑ i : Fin n, z i •
        fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single i 1) +
        ε⁻¹ • ∑ i : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (η p q * z i * partialThetaDeriv (partialThetaDeriv W i) p (z, θ)) •
            fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single q 1) := by
  have hDiffAt : DifferentiableAt ℂ (Function.uncurry y) (ε, (z, θ)) :=
    hDiff.differentiableAt ((hS.prod hU).mem_nhds ⟨hεS, hxU⟩)
  have hCont : Continuous (fun t : ℂ ↦ (t * ε, (t • z, θ))) :=
    (continuous_id.mul continuous_const).prodMk
      ((continuous_id.smul continuous_const).prodMk continuous_const)
  have hEvSU : ∀ᶠ t : ℂ in 𝓝 (1 : ℂ), t * ε ∈ S ∧ (t • z, θ) ∈ U := by
    have hmem : (1 * ε, ((1 : ℂ) • z, θ)) ∈ S ×ˢ U := by simpa using ⟨hεS, hxU⟩
    exact hCont.continuousAt.eventually ((hS.prod hU).mem_nhds hmem)
  have hInvEv : ∀ᶠ t : ℂ in 𝓝 (1 : ℂ), y (t * ε) (t • z, θ) = y ε (z, θ) := by
    filter_upwards [eventually_ne_nhds one_ne_zero, hEvSU] with t ht ⟨htS, htU⟩
    exact hInv t ht htS htU
  rw [twistor_ode_of_splitOp hε hDiffAt hInvEv hAnn]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [plebanskiField_apply_single, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show z i * (η p q * partialThetaDeriv (partialThetaDeriv W i) p (z, θ)) =
    η p q * z i * partialThetaDeriv (partialThetaDeriv W i) p (z, θ) by ring]

/-- In the flat case (`W = 0`), the non-linear twistor ODE simplifies to the pure translation
flow equation `∂_ε y = ε⁻² ∑_i z_i ∂_{θ_i} y`. -/
theorem flat_twistor_ode {y : ℂ → (Fin n → ℂ) × (Fin n → ℂ) → Z}
    {ε : ℂ} (hε : ε ≠ 0) {z θ : Fin n → ℂ}
    (hDiff : DifferentiableAt ℂ (Function.uncurry y) (ε, (z, θ)))
    (hInv : ∀ t : ℂ, t ≠ 0 → y (t * ε) (t • z, θ) = y ε (z, θ))
    (hAnn : ∀ i : Fin n,
      fderiv ℂ (fun x' ↦ y ε x') (z, θ) (Pi.single i 1, ε⁻¹ • Pi.single i 1) = 0) :
    deriv (fun ε' ↦ y ε' (z, θ)) ε =
      (ε ^ 2)⁻¹ • ∑ i : Fin n, z i •
        fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single i 1) := by
  have h := nonlinear_twistor_ode (η := (0 : Matrix (Fin n) (Fin n) ℂ)) (W := fun _ ↦ (0 : ℂ))
    hε hDiff hInv fun i ↦ by
      have hzero : plebanskiField (0 : Matrix (Fin n) (Fin n) ℂ) (fun _ ↦ (0 : ℂ))
          (z, θ) (Pi.single i 1) = 0 := by
        ext q; simp
      simpa [hzero] using hAnn i
  simpa using h

/-- The translation-flow family `y(ε, z, θ) = y₀(θ - ε⁻¹ • z)` is annihilated by
`(w, ε⁻¹ • w)` for all `w : Fin n → ℂ`. -/
theorem translationFlow_annihilated {y₀ : (Fin n → ℂ) → Z}
    {ε : ℂ} {z θ : Fin n → ℂ}
    (hy₀ : DifferentiableAt ℂ y₀ (θ - ε⁻¹ • z)) (w : Fin n → ℂ) :
    fderiv ℂ (fun x' : (Fin n → ℂ) × (Fin n → ℂ) ↦ y₀ (x'.2 - ε⁻¹ • x'.1)) (z, θ)
      (w, ε⁻¹ • w) = 0 := by
  let L : (Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ) -
      ε⁻¹ • ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)
  have hL : HasFDerivAt (fun x' : (Fin n → ℂ) × (Fin n → ℂ) ↦ x'.2 - ε⁻¹ • x'.1) L (z, θ) :=
    L.hasFDerivAt
  have hComp : HasFDerivAt (fun x' ↦ y₀ (x'.2 - ε⁻¹ • x'.1))
      ((fderiv ℂ y₀ (θ - ε⁻¹ • z)).comp L) (z, θ) :=
    hy₀.hasFDerivAt.comp (z, θ) hL
  rw [hComp.fderiv]
  have hLw : L (w, ε⁻¹ • w) = 0 := by
    simp [L, sub_self]
  simp [hLw]

/-- Explicit solution theorem: for any `y₀` differentiable at `θ - ε⁻¹ • z` (`ε ≠ 0`),
`y(ε, z, θ) = y₀(θ - ε⁻¹ • z)` solves the flat twistor ODE `∂_ε y = ε⁻² ∑_i z_i ∂_{θ_i} y`. -/
theorem translationFlow_solves_flat_twistor_ode {y₀ : (Fin n → ℂ) → Z}
    {ε : ℂ} (hε : ε ≠ 0) {z θ : Fin n → ℂ}
    (hy₀ : DifferentiableAt ℂ y₀ (θ - ε⁻¹ • z)) :
    deriv (fun ε' ↦ y₀ (θ - ε'⁻¹ • z)) ε =
      (ε ^ 2)⁻¹ • ∑ i : Fin n, z i •
        fderiv ℂ (fun x' : (Fin n → ℂ) × (Fin n → ℂ) ↦ y₀ (x'.2 - ε⁻¹ • x'.1)) (z, θ)
          (0, Pi.single i 1) := by
  have hψ : HasDerivAt (fun ε' : ℂ ↦ θ - ε'⁻¹ • z) ((ε ^ 2)⁻¹ • z) ε := by
    have h0 : HasDerivAt (fun ε' : ℂ ↦ θ - ε'⁻¹ • z) (-((-(ε ^ 2)⁻¹) • z)) ε :=
      ((hasDerivAt_inv hε).smul_const z).const_sub θ
    exact h0.congr_deriv (by rw [neg_smul, neg_neg])
  have hLHS : HasDerivAt (fun ε' ↦ y₀ (θ - ε'⁻¹ • z))
      (fderiv ℂ y₀ (θ - ε⁻¹ • z) ((ε ^ 2)⁻¹ • z)) ε :=
    hy₀.hasFDerivAt.comp_hasDerivAt ε hψ
  rw [hLHS.deriv]
  let L : (Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ) -
      ε⁻¹ • ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)
  have hComp : HasFDerivAt (fun x' : (Fin n → ℂ) × (Fin n → ℂ) ↦ y₀ (x'.2 - ε⁻¹ • x'.1))
      ((fderiv ℂ y₀ (θ - ε⁻¹ • z)).comp L) (z, θ) :=
    hy₀.hasFDerivAt.comp (z, θ) L.hasFDerivAt
  have hPart : ∀ i : Fin n,
      fderiv ℂ (fun x' : (Fin n → ℂ) × (Fin n → ℂ) ↦ y₀ (x'.2 - ε⁻¹ • x'.1)) (z, θ)
        (0, Pi.single i 1) = fderiv ℂ y₀ (θ - ε⁻¹ • z) (Pi.single i 1) := fun i ↦ by
    rw [hComp.fderiv]
    simp [L]
  simp only [hPart, ← map_smul, ← map_sum, sum_smul_single]

end NormedTarget

end TwistorODE

/-! ### Explicit `[Nontrivial]` witnesses and counterexamples -/

section TwistorWitnesses

-- On the flat model `(Fin 2 → ℂ) × (Fin 2 → ℂ)`, `ker (twistorEndo 1 0)` equals the vertical
-- distribution `range (splitVertical _)`.
example :
    LinearMap.ker (flatComplexHypercomplex.twistorEndo 1 0) =
      LinearMap.range (splitVertical (Fin 2 → ℂ)) := by
  rw [LinearComplexHypercomplex.ker_twistorEndo_one_zero]
  exact splitHypercomplex_eigenspace_I 0

-- On the flat model `(Fin 2 → ℂ) × (Fin 2 → ℂ)`, `ker (twistorEndo 0 1)` equals the
-- horizontal distribution `range (splitHorizontal 0)`.
example :
    LinearMap.ker (flatComplexHypercomplex.twistorEndo 0 1) =
      LinearMap.range (splitHorizontal (0 : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ)) := by
  rw [LinearComplexHypercomplex.ker_twistorEndo_zero_one]
  exact splitHypercomplex_eigenspace_neg_I 0

-- On the flat model at `[1 : 1]`, the kernels of `twistorEndo 1 1` and
-- `twistorTwoForm flatComplexMetric 1 1` both equal `range (splitVertical + splitHorizontal 0)`.
example :
    LinearMap.range (splitVertical (Fin 2 → ℂ) +
        splitHorizontal (0 : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ)) =
      LinearMap.ker (flatComplexHypercomplex.twistorEndo 1 1) ∧
      LinearMap.ker (flatComplexHypercomplex.twistorEndo 1 1) =
        LinearMap.ker (flatComplexHypercomplex.twistorTwoForm flatComplexMetric 1 1) := by
  refine ⟨?_, (flatComplexHyperhermitian.ker_twistorTwoForm 1 1).symm⟩
  have h := range_splitDistribution_eq_ker_twistorEndo
    (0 : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ) (s := 1) (t := 1) (by simp)
  rw [one_smul, one_smul] at h
  exact h

-- Nontrivial membership and non-membership witness for
-- `ker (flatComplexHypercomplex.twistorEndo 1 1)`: `((1, 0), (1, 0))` lies in the kernel while
-- `((1, 0), (0, 0))` does not.
example :
    let e₀ : Fin 2 → ℂ := Pi.single 0 1
    (e₀, e₀) ∈ LinearMap.ker (flatComplexHypercomplex.twistorEndo 1 1) ∧
      (e₀, (0 : Fin 2 → ℂ)) ∉ LinearMap.ker (flatComplexHypercomplex.twistorEndo 1 1) := by
  intro e₀
  have hker :
      LinearMap.range (splitVertical (Fin 2 → ℂ) +
          splitHorizontal (0 : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ)) =
        LinearMap.ker (flatComplexHypercomplex.twistorEndo 1 1) := by
    have h := range_splitDistribution_eq_ker_twistorEndo
      (0 : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ) (s := 1) (t := 1) (by simp)
    rw [one_smul, one_smul] at h
    exact h
  rw [← hker, LinearMap.mem_range, LinearMap.mem_range]
  refine ⟨⟨e₀, by ext i <;> simp⟩, ?_⟩
  rintro ⟨w, hw⟩
  have h1 := congrArg (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ p.1 0) hw
  have h2 := congrArg (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ p.2 0) hw
  simp only [LinearMap.add_apply, splitVertical_apply, splitHorizontal_apply,
    LinearMap.zero_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply,
    zero_add, add_zero, e₀, Pi.single_eq_same] at h1 h2
  rw [h1] at h2
  norm_num at h2

-- Explicit nontrivial solution `y(ε, z, θ) = θ 0 - ε⁻¹ * z 0` on `(Fin 2 → ℂ) × (Fin 2 → ℂ)`:
-- satisfies diagonal $\mathbb{C}^*$-invariance, $h_\varepsilon$-annihilation, and the flat twistor
-- ODE `∂_ε y = ε⁻² ∑_i z_i ∂_{θ_i} y = ε⁻² z 0`.
example {ε : ℂ} (hε : ε ≠ 0) (z θ : Fin 2 → ℂ) :
    let y : ℂ → (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ := fun ε' x ↦ x.2 0 - ε'⁻¹ * x.1 0
    (∀ t : ℂ, t ≠ 0 → y (t * ε) (t • z, θ) = y ε (z, θ)) ∧
      (∀ i : Fin 2, fderiv ℂ (fun x' ↦ y ε x') (z, θ) (Pi.single i 1, ε⁻¹ • Pi.single i 1) = 0) ∧
      deriv (fun ε' ↦ y ε' (z, θ)) ε =
        (ε ^ 2)⁻¹ * ∑ i : Fin 2, z i * fderiv ℂ (fun x' ↦ y ε x') (z, θ) (0, Pi.single i 1) ∧
      deriv (fun ε' ↦ y ε' (z, θ)) ε = (ε ^ 2)⁻¹ * z 0 := by
  intro y
  let y₀ : (Fin 2 → ℂ) → ℂ := fun v ↦ v 0
  have hy₀ : DifferentiableAt ℂ y₀ (θ - ε⁻¹ • z) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).differentiableAt
  have hy_eq : ∀ ε' (x : (Fin 2 → ℂ) × (Fin 2 → ℂ)), y ε' x = y₀ (x.2 - ε'⁻¹ • x.1) := by
    intro ε' x
    simp [y, y₀]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    simpa only [hy_eq] using translationFlow_cstar_invariant y₀ ht z θ
  · intro i
    simpa only [← hy_eq] using translationFlow_annihilated hy₀ (Pi.single i 1)
  · simpa only [hy_eq, smul_eq_mul] using translationFlow_solves_flat_twistor_ode hε hy₀
  · have hderiv : HasDerivAt (fun ε' : ℂ ↦ θ 0 - ε'⁻¹ * z 0) ((ε ^ 2)⁻¹ * z 0) ε := by
      have h0 : HasDerivAt (fun ε' : ℂ ↦ θ 0 - ε'⁻¹ * z 0) (-((-(ε ^ 2)⁻¹) * z 0)) ε :=
        ((hasDerivAt_inv hε).mul_const (z 0)).const_sub (θ 0)
      exact h0.congr_deriv (by rw [neg_mul, neg_neg])
    exact hderiv.deriv

-- Counterexample failing the twistor ODE: `y(ε, z, θ) = θ 0` is diagonally
-- $\mathbb{C}^*$-invariant, yet fails `∂_ε y = ε⁻² ∑_i z_i ∂_{θ_i} y` at `ε = 1`,
-- `z = Pi.single 0 1`, `θ = 0` (`0 ≠ 1`).
example :
    let y : ℂ → (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ := fun _ x ↦ x.2 0
    let z : Fin 2 → ℂ := Pi.single 0 1
    let θ : Fin 2 → ℂ := 0
    (∀ t : ℂ, ∀ ε : ℂ, y (t * ε) (t • z, θ) = y ε (z, θ)) ∧
      deriv (fun ε' ↦ y ε' (z, θ)) 1 ≠
        ((1 : ℂ) ^ 2)⁻¹ *
          ∑ i : Fin 2, z i * fderiv ℂ (fun x' ↦ y 1 x') (z, θ) (0, Pi.single i 1) := by
  intro y z θ
  refine ⟨fun _ _ ↦ rfl, ?_⟩
  have hLHS : deriv (fun ε' ↦ y ε' (z, θ)) 1 = 0 := deriv_const (1 : ℂ) (θ 0)
  let L : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
  have hFderiv : fderiv ℂ (fun x' ↦ y 1 x') (z, θ) = L := L.hasFDerivAt.fderiv
  have hRHS : ((1 : ℂ) ^ 2)⁻¹ *
      ∑ i : Fin 2, z i * fderiv ℂ (fun x' ↦ y 1 x') (z, θ) (0, Pi.single i 1) = 1 := by
    rw [hFderiv]
    simp [L, z, Fin.sum_univ_two]
  rw [hLHS, hRHS]
  exact zero_ne_one

end TwistorWitnesses

end PaperLib.JoyceStructure

end
