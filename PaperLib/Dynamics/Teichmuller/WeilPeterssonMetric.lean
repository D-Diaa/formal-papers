/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import PaperLib.Analysis.Complex.Fuchsian.AutomorphicForm
public import PaperLib.NumberTheory.SelbergZeta.Defs

import PaperLib.NumberTheory.SelbergZeta.CompactSurfacePillar

/-!
# Takhtajan--Zograf Weighted Weil--Petersson Metrics, Selberg Products, and Orbifold Indices

This module develops cusp-invariant Eisenstein--Maass weight series, Takhtajan--Zograf weighted
Hermitian inner products on Beltrami differentials, convergent shifted Zograf holomorphic Euler
products and modulus-inverse Selberg Euler products, and orbifold elliptic local index
coefficients using Mathlib's second Bernoulli polynomial under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace PaperLib.Dynamics.Teichmuller`.

## Main definitions

* `PaperLib.Dynamics.Teichmuller.IsCuspStabilizer`: parabolic cusp-stabilizer imaginary-part
  invariance condition `((ς⁻¹ * p * ς) • w).im = w.im` for `p ∈ P ⊓ Γ`.
* `PaperLib.Dynamics.Teichmuller.eisensteinMaassSeries`: Eisenstein--Maass cusp series
  $E_{\Gamma, P, \varsigma}(z, s)$ canonically lifted over right cosets $(P \cap \Gamma) \backslash
  \Gamma$.
* `PaperLib.Dynamics.Teichmuller.takhtajanZografPointwise`: pointwise Takhtajan--Zograf weighted
  Hermitian density $\mu_1(z)\, \overline{\mu_2(z)}\, W(z)$ on $\mathbb{H}$.
* `PaperLib.Dynamics.Teichmuller.takhtajanZografInner`: Takhtajan--Zograf weighted Hermitian
  pairing over $D \subseteq \mathbb{H}$ with respect to hyperbolic area `volume : Measure ℍ`.
* `PaperLib.Dynamics.Teichmuller.zografHolomorphicFactor`: convergent higher-shift Zograf
  holomorphic Euler product $\prod_{\{P\}} \prod_{k=1}^\infty (1 - N(P)^{-s - k})$ for
  $\mathrm{Re}(s) > 0$.
* `PaperLib.Dynamics.Teichmuller.selbergEulerProductModInv`: canonical modulus-inverse Selberg
  Euler product $\prod_{\{P\}} \prod_{k=0}^\infty |1 - N(P)^{-s - k}|^{-1}$ at `s : ℂ`.
* `PaperLib.Dynamics.Teichmuller.orbifoldEllipticIndexCoeff`: orbifold elliptic local index
  coefficient $c_{\mathrm{ell}}(k, m)$ for integer weight `k : ℤ` and positive order `m : ℕ+`,
  expressed via `Polynomial.bernoulli 2`.

## Main results

* `PaperLib.Dynamics.Teichmuller.isCuspStabilizer_bot`,
  `PaperLib.Dynamics.Teichmuller.isCuspStabilizer_of_le_conj_upperRightHom`,
  `PaperLib.Dynamics.Teichmuller.IsCuspStabilizer.im_eq_of_rightRel`,
  `PaperLib.Dynamics.Teichmuller.eisensteinMaassSeries_bot`,
  `PaperLib.Dynamics.Teichmuller.eisensteinMaassSeries_smul`,
  `PaperLib.Dynamics.Teichmuller.isAutomorphicForm_eisensteinMaassSeries`,
  `PaperLib.Dynamics.Teichmuller.eisensteinMaassSeries_im_eq_zero_of_real`,
  `PaperLib.Dynamics.Teichmuller.eisensteinMaassSeries_re_nonneg_of_real`: cusp stabilizer
  criteria, trivial-group reduction, $\Gamma$-invariance, and real-parameter positivity of the
  Eisenstein--Maass series.
* `PaperLib.Dynamics.Teichmuller.takhtajanZografPointwise_one_harmonicBeltrami`,
  `PaperLib.Dynamics.Teichmuller.takhtajanZografInner_one_harmonicBeltrami`: recovery of the
  classical Weil--Petersson pairing at unit weight on harmonic Beltrami differentials.
* `PaperLib.Dynamics.Teichmuller.takhtajanZografPointwise_smul`,
  `PaperLib.Dynamics.Teichmuller.takhtajanZografInner_smul_domain`: $\Gamma$-invariance for
  weight-$(0, 0)$ automorphic weights and $(-1, 1)$ Beltrami differentials.
* `PaperLib.Dynamics.Teichmuller.star_takhtajanZografPointwise`,
  `PaperLib.Dynamics.Teichmuller.takhtajanZografInner_conj_symm`,
  `PaperLib.Dynamics.Teichmuller.takhtajanZografPointwise_self_eq`,
  `PaperLib.Dynamics.Teichmuller.takhtajanZografPointwise_self_re_nonneg`,
  `PaperLib.Dynamics.Teichmuller.takhtajanZografInner_self_re_nonneg`,
  `PaperLib.Dynamics.Teichmuller.takhtajanZografInner_add_left`,
  `PaperLib.Dynamics.Teichmuller.takhtajanZografInner_smul_left`,
  `PaperLib.Dynamics.Teichmuller.takhtajanZografInner_sum_weight`: Hermitian conjugate symmetry,
  non-negativity, left $\mathbb{C}$-linearity, and finite weight-sum additivity.
* `PaperLib.Dynamics.Teichmuller.zografHolomorphicFactor_eq_selbergEulerProduct_add_one`,
  `PaperLib.Dynamics.Teichmuller.zografHolomorphicFactor_eq_selbergZeta_add_one`,
  `PaperLib.Dynamics.Teichmuller.zografHolomorphicFactor_ne_zero`,
  `PaperLib.Dynamics.Teichmuller.zografHolomorphicFactor_bot`,
  `PaperLib.Dynamics.Teichmuller.selbergEulerProductModInv_bot`,
  `PaperLib.Dynamics.Teichmuller.selbergEulerProductModInv_eq_norm_inv`,
  `PaperLib.Dynamics.Teichmuller.selbergEulerProductModInv_pos`,
  `PaperLib.Dynamics.Teichmuller.selbergEulerProductModInv_add_one_eq`: exact bridges to
  `selbergEulerProduct`, `selbergZeta`, convergence and nonvanishing on `Re(s) > 0` (resp.
  `Re(s) > 1`), and trivial-group normalizations.
* `PaperLib.Dynamics.Teichmuller.orbifoldEllipticIndexCoeff_one`,
  `PaperLib.Dynamics.Teichmuller.orbifoldEllipticIndexCoeff_add_mul`,
  `PaperLib.Dynamics.Teichmuller.orbifoldEllipticIndexCoeff_two_sub`: weight-$1$ simplification,
  $m$-periodicity, and Serre-duality symmetry $k \leftrightarrow 2 - k$.

## References

* P. G. Zograf and L. A. Takhtadzhyan, "A local index theorem for families of
  $\bar\partial$-operators on Riemann surfaces," *Russian Math. Surveys* **42** (1987), no. 6,
  169--190, `doi:10.1070/rm1987v042n06abeh001501`.
* L. A. Takhtajan and P. G. Zograf, "A local index theorem for families of $\bar\partial$-operators
  on punctured Riemann surfaces and a new Kähler metric on their moduli spaces,"
  *Comm. Math. Phys.* **137** (1991), no. 2, 399--426, `doi:10.1007/bf02431886`.
* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Springer, Tokyo, 1992,
  `doi:10.1007/978-4-431-68174-8`.
* L. A. Takhtajan and L.-P. Teo, *Weil--Petersson Metric on the Universal Teichmüller Space*,
  Mem. Amer. Math. Soc. **183** (2006), no. 861, `doi:10.1090/memo/0861`.

## Tags

Weil--Petersson metric, Takhtajan--Zograf metric, Eisenstein--Maass series, Beltrami differential,
Selberg zeta function, Zograf factorization, Bernoulli polynomial, orbifold index
-/

noncomputable section

open Filter MeasureTheory Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise UpperHalfPlane

namespace PaperLib.Dynamics.Teichmuller

open Fuchsian (IsAutomorphicForm isAutomorphicForm_iff IsBeltramiDiff isBeltramiDiff_iff
  automorphicFactor2 harmonicBeltrami harmonicBeltrami_def harmonicBeltrami_duality
  weilPeterssonPointwise weilPeterssonPairing weilPeterssonPairing_def)
open Matrix.ProjectiveSpecialLinearGroup (smulDeriv_ne_zero upperRightHom)
open PaperLib.NumberTheory.SelbergZeta (selbergZeta_eq_selbergEulerProduct
  summable_primitiveGeodesic_norm_rpow_neg)
open TauCeti.Fuchsian (IsCocompactTorsionFree PrimitiveGeodesic multipliable_selbergEulerProduct
  multipliable_selbergEulerProduct_inner selbergEulerProduct selbergEulerProduct_bot
  selbergEulerProduct_def selbergEulerProduct_ne_zero selbergZeta)

/-! ### 1. Eisenstein--Maass Series and Takhtajan--Zograf Inner Products -/

section TakhtajanZografInner

/-- Parabolic cusp-stabilizer imaginary-part invariance condition: every `p ∈ P ⊓ Γ` conjugated
by `ς⁻¹` preserves the imaginary part on `ℍ`. -/
@[expose] public def IsCuspStabilizer (Γ P : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ)) : Prop :=
  ∀ p : PSL(2, ℝ), p ∈ P → p ∈ Γ → ∀ w : ℍ, ((ς⁻¹ * p * ς) • w).im = w.im

/-- Definitional unfolding of `PaperLib.Dynamics.Teichmuller.IsCuspStabilizer`. -/
public theorem isCuspStabilizer_def (Γ P : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ)) :
    IsCuspStabilizer Γ P ς =
      (∀ p : PSL(2, ℝ), p ∈ P → p ∈ Γ → ∀ w : ℍ, ((ς⁻¹ * p * ς) • w).im = w.im) :=
  rfl

/-- The trivial stabilizer `⊥` satisfies `IsCuspStabilizer Γ ⊥ ς` for any `Γ` and `ς`. -/
@[simp]
public theorem isCuspStabilizer_bot (Γ : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ)) :
    IsCuspStabilizer Γ ⊥ ς := by
  intro p hp _ w
  rw [Subgroup.mem_bot.mp hp, mul_one, inv_mul_cancel, one_smul]

private theorem im_upperRightHom_smul (t : ℝ) (w : ℍ) :
    (upperRightHom t • w).im = w.im := by
  rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply, UpperHalfPlane.pslMk_smul,
    MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
    Matrix.SpecialLinearGroup.det_mapGL]
  simp only [UpperHalfPlane.denom, Units.val_one, abs_one, one_mul,
    Matrix.SpecialLinearGroup.transvection, Matrix.transvection]
  change w.im / Complex.normSq
    ((((1 + Matrix.single (0 : Fin 2) (1 : Fin 2) t : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) *
      (w : ℂ) +
      (((1 + Matrix.single (0 : Fin 2) (1 : Fin 2) t : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ)) =
    w.im
  simp

/-- Any subgroup `P` whose intersection with `Γ` is contained in the `ς`-conjugate of the standard
parabolic translation subgroup `range upperRightHom.toMonoidHom` satisfies
`IsCuspStabilizer Γ P ς`. -/
public theorem isCuspStabilizer_of_le_conj_upperRightHom {Γ P : Subgroup PSL(2, ℝ)}
    {ς : PSL(2, ℝ)}
    (hP : P ⊓ Γ ≤
      (MonoidHom.range (AddChar.toMonoidHom (upperRightHom (R := ℝ)))).map
        (MulAut.conj ς).toMonoidHom) :
    IsCuspStabilizer Γ P ς := by
  intro p hpP hpΓ w
  obtain ⟨q, ⟨t, rfl⟩, hq⟩ := hP ⟨hpP, hpΓ⟩
  have hconj : ς⁻¹ * p * ς = upperRightHom (Multiplicative.toAdd t) := by
    rw [← hq]
    simp [MulAut.conj_apply, mul_assoc]
  rw [hconj]
  exact im_upperRightHom_smul (Multiplicative.toAdd t) w

/-- **Quotient well-definedness**: elements in the same right coset of `P ∩ Γ` in `Γ` yield the
same imaginary part `((ς⁻¹ * γ) • z).im` whenever `IsCuspStabilizer Γ P ς`. -/
public theorem IsCuspStabilizer.im_eq_of_rightRel {Γ P : Subgroup PSL(2, ℝ)} {ς : PSL(2, ℝ)}
    (hP : IsCuspStabilizer Γ P ς) (z : ℍ) {a b : Γ}
    (hab : (QuotientGroup.rightRel (P.subgroupOf Γ)) a b) :
    ((ς⁻¹ * (a : PSL(2, ℝ))) • z).im = ((ς⁻¹ * (b : PSL(2, ℝ))) • z).im := by
  have hab' : b * a⁻¹ ∈ P.subgroupOf Γ := QuotientGroup.rightRel_apply.mp hab
  have hpP : ((b : PSL(2, ℝ)) * (a : PSL(2, ℝ))⁻¹) ∈ P := by
    simpa [Subgroup.mem_subgroupOf] using hab'
  have hpΓ : ((b : PSL(2, ℝ)) * (a : PSL(2, ℝ))⁻¹) ∈ Γ :=
    Γ.mul_mem b.2 (Γ.inv_mem a.2)
  have hact : (ς⁻¹ * (b : PSL(2, ℝ))) • z =
      (ς⁻¹ * ((b : PSL(2, ℝ)) * (a : PSL(2, ℝ))⁻¹) * ς) •
        ((ς⁻¹ * (a : PSL(2, ℝ))) • z) := by
    rw [← mul_smul]
    congr 1
    group
  rw [hact, hP _ hpP hpΓ]

/-- **Eisenstein--Maass series**
$E_{\Gamma, P, \varsigma}(z, s) = \sum_{\gamma \in (P \cap \Gamma) \backslash \Gamma}
\mathrm{Im}(\varsigma^{-1} \gamma \cdot z)^s$, canonically defined on the right-coset quotient
`(P ∩ Γ) \ Γ` via `Quotient.lift` under `IsCuspStabilizer Γ P ς`. -/
@[expose] public def eisensteinMaassSeries (Γ P : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ))
    (hP : IsCuspStabilizer Γ P ς) (s : ℂ) (z : ℍ) : ℂ :=
  ∑' q : Quotient (QuotientGroup.rightRel (P.subgroupOf Γ)),
    Quotient.lift (fun γ : Γ ↦ ((((ς⁻¹ * (γ : PSL(2, ℝ))) • z).im : ℝ) : ℂ) ^ s)
      (fun _ _ h ↦ by rw [hP.im_eq_of_rightRel z h]) q

/-- Function-level unfolding of `PaperLib.Dynamics.Teichmuller.eisensteinMaassSeries`. -/
public theorem eisensteinMaassSeries_def (Γ P : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ))
    (hP : IsCuspStabilizer Γ P ς) (s : ℂ) :
    eisensteinMaassSeries Γ P ς hP s = fun z ↦
      ∑' q : Quotient (QuotientGroup.rightRel (P.subgroupOf Γ)),
        Quotient.lift (fun γ : Γ ↦ ((((ς⁻¹ * (γ : PSL(2, ℝ))) • z).im : ℝ) : ℂ) ^ s)
          (fun _ _ h ↦ by rw [hP.im_eq_of_rightRel z h]) q :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.Teichmuller.eisensteinMaassSeries`. -/
public theorem eisensteinMaassSeries_apply (Γ P : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ))
    (hP : IsCuspStabilizer Γ P ς) (s : ℂ) (z : ℍ) :
    eisensteinMaassSeries Γ P ς hP s z =
      ∑' q : Quotient (QuotientGroup.rightRel (P.subgroupOf Γ)),
        Quotient.lift (fun γ : Γ ↦ ((((ς⁻¹ * (γ : PSL(2, ℝ))) • z).im : ℝ) : ℂ) ^ s)
          (fun _ _ h ↦ by rw [hP.im_eq_of_rightRel z h]) q :=
  rfl

/-- For the trivial group $\Gamma = \bot$, the Eisenstein--Maass series at $\varsigma = 1$ reduces
to the single term $(\mathrm{Im}\,z)^s$. -/
@[simp]
public theorem eisensteinMaassSeries_bot (s : ℂ) (z : ℍ) :
    eisensteinMaassSeries (⊥ : Subgroup PSL(2, ℝ)) (⊥ : Subgroup PSL(2, ℝ)) 1
        (isCuspStabilizer_bot ⊥ 1) s z =
      ((z.im : ℝ) : ℂ) ^ s := by
  have hsub : Subsingleton
      (Quotient (QuotientGroup.rightRel ((⊥ : Subgroup PSL(2, ℝ)).subgroupOf ⊥))) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦
      congrArg _ (Subsingleton.elim a b)⟩
  let q₀ : Quotient (QuotientGroup.rightRel ((⊥ : Subgroup PSL(2, ℝ)).subgroupOf ⊥)) :=
    Quotient.mk (QuotientGroup.rightRel ((⊥ : Subgroup PSL(2, ℝ)).subgroupOf ⊥)) 1
  rw [eisensteinMaassSeries_apply, tsum_eq_single q₀ fun q hq ↦ absurd (hsub.elim q q₀) hq]
  simp [q₀]

private def rightCosetMulEquiv (Γ P : Subgroup PSL(2, ℝ)) (γ : Γ) :
    Quotient (QuotientGroup.rightRel (P.subgroupOf Γ)) ≃
      Quotient (QuotientGroup.rightRel (P.subgroupOf Γ)) where
  toFun := Quotient.map (· * γ) fun a b hab ↦ by
    have hab' : b * a⁻¹ ∈ P.subgroupOf Γ := QuotientGroup.rightRel_apply.mp hab
    exact QuotientGroup.rightRel_apply.mpr (by simpa [mul_assoc] using hab')
  invFun := Quotient.map (· * γ⁻¹) fun a b hab ↦ by
    have hab' : b * a⁻¹ ∈ P.subgroupOf Γ := QuotientGroup.rightRel_apply.mp hab
    exact QuotientGroup.rightRel_apply.mpr (by simpa [mul_assoc] using hab')
  left_inv q := Quotient.inductionOn q fun a ↦ by simp
  right_inv q := Quotient.inductionOn q fun a ↦ by simp

/-- **$\Gamma$-invariance of `eisensteinMaassSeries`**: for every `γ ∈ Γ`,
$E_{\Gamma, P, \varsigma}(\gamma \cdot z, s) = E_{\Gamma, P, \varsigma}(z, s)$. -/
public theorem eisensteinMaassSeries_smul {Γ P : Subgroup PSL(2, ℝ)} {ς : PSL(2, ℝ)}
    (hP : IsCuspStabilizer Γ P ς) (s : ℂ) {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) (z : ℍ) :
    eisensteinMaassSeries Γ P ς hP s (γ • z) = eisensteinMaassSeries Γ P ς hP s z := by
  let γ' : Γ := ⟨γ, hγ⟩
  let e := rightCosetMulEquiv Γ P γ'
  rw [eisensteinMaassSeries_apply, eisensteinMaassSeries_apply, ← Equiv.tsum_eq e.symm]
  refine tsum_congr fun q ↦ Quotient.inductionOn q fun a ↦ ?_
  change ((((ς⁻¹ * ((a * γ'⁻¹ : Γ) : PSL(2, ℝ))) • (γ • z)).im : ℝ) : ℂ) ^ s =
    ((((ς⁻¹ * (a : PSL(2, ℝ))) • z).im : ℝ) : ℂ) ^ s
  rw [← mul_smul]
  have hmul : ς⁻¹ * ((a * γ'⁻¹ : Γ) : PSL(2, ℝ)) * γ = ς⁻¹ * (a : PSL(2, ℝ)) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, γ']
    group
  rw [hmul]

/-- `eisensteinMaassSeries` is a weight-$(0, 0)$ automorphic form for $\Gamma$. -/
public theorem isAutomorphicForm_eisensteinMaassSeries (Γ P : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ))
    (hP : IsCuspStabilizer Γ P ς) (s : ℂ) :
    IsAutomorphicForm Γ 0 0 (eisensteinMaassSeries Γ P ς hP s) := by
  rw [isAutomorphicForm_iff]
  intro γ hγ z
  simp only [zpow_zero, mul_one]
  exact eisensteinMaassSeries_smul hP s hγ z

private def eisensteinMaassRealTerm (Γ P : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ))
    (hP : IsCuspStabilizer Γ P ς) (σ : ℝ) (z : ℍ) :
    Quotient (QuotientGroup.rightRel (P.subgroupOf Γ)) → ℝ :=
  Quotient.lift (fun γ : Γ ↦ ((ς⁻¹ * (γ : PSL(2, ℝ))) • z).im ^ σ)
    (fun _ _ h ↦ by rw [hP.im_eq_of_rightRel z h])

private theorem eisensteinMaassSeries_ofReal_eq (Γ P : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ))
    (hP : IsCuspStabilizer Γ P ς) (σ : ℝ) (z : ℍ) :
    eisensteinMaassSeries Γ P ς hP (σ : ℂ) z =
      ((∑' q, eisensteinMaassRealTerm Γ P ς hP σ z q : ℝ) : ℂ) := by
  rw [eisensteinMaassSeries_apply, Complex.ofReal_tsum]
  refine tsum_congr fun q ↦ Quotient.inductionOn q fun a ↦ ?_
  change ((((ς⁻¹ * (a : PSL(2, ℝ))) • z).im : ℝ) : ℂ) ^ (σ : ℂ) =
    ((((ς⁻¹ * (a : PSL(2, ℝ))) • z).im ^ σ : ℝ) : ℂ)
  rw [Complex.ofReal_cpow (le_of_lt ((ς⁻¹ * (a : PSL(2, ℝ))) • z).im_pos)]

/-- At any real parameter `σ : ℝ`, `eisensteinMaassSeries Γ P ς hP σ z` has zero imaginary part. -/
public theorem eisensteinMaassSeries_im_eq_zero_of_real (Γ P : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ))
    (hP : IsCuspStabilizer Γ P ς) (σ : ℝ) (z : ℍ) :
    (eisensteinMaassSeries Γ P ς hP (σ : ℂ) z).im = 0 := by
  rw [eisensteinMaassSeries_ofReal_eq, Complex.ofReal_im]

/-- At any real parameter `σ : ℝ`, `eisensteinMaassSeries Γ P ς hP σ z` has non-negative real
part. -/
public theorem eisensteinMaassSeries_re_nonneg_of_real (Γ P : Subgroup PSL(2, ℝ)) (ς : PSL(2, ℝ))
    (hP : IsCuspStabilizer Γ P ς) (σ : ℝ) (z : ℍ) :
    0 ≤ (eisensteinMaassSeries Γ P ς hP (σ : ℂ) z).re := by
  rw [eisensteinMaassSeries_ofReal_eq, Complex.ofReal_re]
  refine tsum_nonneg fun q ↦ Quotient.inductionOn q fun a ↦ ?_
  exact Real.rpow_nonneg (le_of_lt ((ς⁻¹ * (a : PSL(2, ℝ))) • z).im_pos) σ

/-- **Pointwise Takhtajan--Zograf weighted Hermitian density**
$\mu_1(z)\, \overline{\mu_2(z)}\, W(z)$ of Beltrami differentials $\mu_1, \mu_2$ with respect to
a weight function $W : \mathbb{H} \to \mathbb{C}$. -/
@[expose] public def takhtajanZografPointwise (W : ℍ → ℂ) (μ₁ μ₂ : ℍ → ℂ) (z : ℍ) : ℂ :=
  μ₁ z * star (μ₂ z) * W z

/-- Function-level unfolding of `PaperLib.Dynamics.Teichmuller.takhtajanZografPointwise`. -/
public theorem takhtajanZografPointwise_def (W : ℍ → ℂ) (μ₁ μ₂ : ℍ → ℂ) :
    takhtajanZografPointwise W μ₁ μ₂ = fun z ↦ μ₁ z * star (μ₂ z) * W z :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.Teichmuller.takhtajanZografPointwise`. -/
public theorem takhtajanZografPointwise_apply (W : ℍ → ℂ) (μ₁ μ₂ : ℍ → ℂ) (z : ℍ) :
    takhtajanZografPointwise W μ₁ μ₂ z = μ₁ z * star (μ₂ z) * W z :=
  rfl

/-- **Pointwise Weil--Petersson reduction at unit weight**: for $W = 1$, pairing harmonic
Beltrami differentials $\mu_{\mathrm{harm}}(\psi)$ and $\mu_{\mathrm{harm}}(\varphi)$ recovers
`Fuchsian.weilPeterssonPointwise φ ψ z`. -/
public theorem takhtajanZografPointwise_one_harmonicBeltrami (φ ψ : ℍ → ℂ) (z : ℍ) :
    takhtajanZografPointwise 1 (harmonicBeltrami ψ) (harmonicBeltrami φ) z =
      weilPeterssonPointwise φ ψ z := by
  have hstar : star (harmonicBeltrami φ z) = φ z * ((z.im : ℂ) ^ 2) := by
    rw [harmonicBeltrami_def, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj, mul_comm]
  rw [takhtajanZografPointwise_apply, Pi.one_apply, mul_one, hstar, ← mul_assoc,
    mul_comm (harmonicBeltrami ψ z), harmonicBeltrami_duality]

/-- **Pointwise $\Gamma$-invariance** of `takhtajanZografPointwise` for any weight-$(0, 0)$
automorphic weight $W$ and $(-1, 1)$ Beltrami differentials $\mu_1, \mu_2$. -/
public theorem takhtajanZografPointwise_smul {Γ : Subgroup PSL(2, ℝ)} {W μ₁ μ₂ : ℍ → ℂ}
    (hW : IsAutomorphicForm Γ 0 0 W) (hμ₁ : IsBeltramiDiff Γ μ₁) (hμ₂ : IsBeltramiDiff Γ μ₂)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) (z : ℍ) :
    takhtajanZografPointwise W μ₁ μ₂ (γ • z) = takhtajanZografPointwise W μ₁ μ₂ z := by
  set J : ℂ := automorphicFactor2 γ z
  have hJ : J ≠ 0 := smulDeriv_ne_zero γ z
  have hJs : star J ≠ 0 := star_ne_zero.mpr hJ
  have hWz : W (γ • z) = W z := by
    simpa only [zpow_zero, mul_one] using isAutomorphicForm_iff.mp hW γ hγ z
  have h1 : μ₁ (γ • z) * (star J / J) = μ₁ z :=
    isBeltramiDiff_iff.mp hμ₁ γ hγ z
  have h2 : μ₂ (γ • z) * (star J / J) = μ₂ z :=
    isBeltramiDiff_iff.mp hμ₂ γ hγ z
  have h2s : star (μ₂ (γ • z)) * (J / star J) = star (μ₂ z) := by
    have hconj := congrArg star h2
    simpa only [star_mul, star_div₀, star_star, mul_comm] using hconj
  have hratio : (star J / J) * (J / star J) = 1 := by
    field_simp [hJ, hJs]
  calc takhtajanZografPointwise W μ₁ μ₂ (γ • z)
      = μ₁ (γ • z) * star (μ₂ (γ • z)) * W (γ • z) := takhtajanZografPointwise_apply _ _ _ _
    _ = μ₁ (γ • z) * star (μ₂ (γ • z)) * ((star J / J) * (J / star J)) * W z := by
        rw [hratio, mul_one, hWz]
    _ = (μ₁ (γ • z) * (star J / J)) * (star (μ₂ (γ • z)) * (J / star J)) * W z := by ring
    _ = μ₁ z * star (μ₂ z) * W z := by rw [h1, h2s]
    _ = takhtajanZografPointwise W μ₁ μ₂ z := rfl

/-- Conjugate symmetry of `takhtajanZografPointwise` when the weight $W$ is real-valued. -/
public theorem star_takhtajanZografPointwise {W : ℍ → ℂ} (hW : ∀ z : ℍ, (W z).im = 0)
    (μ₁ μ₂ : ℍ → ℂ) (z : ℍ) :
    star (takhtajanZografPointwise W μ₁ μ₂ z) = takhtajanZografPointwise W μ₂ μ₁ z := by
  have hWz : star (W z) = W z := Complex.conj_eq_iff_im.mpr (hW z)
  rw [takhtajanZografPointwise_apply, takhtajanZografPointwise_apply, star_mul, star_mul,
    star_star, hWz]
  ring

/-- Real self-pairing formula `takhtajanZografPointwise W μ μ z = ((‖μ z‖ ^ 2 * (W z).re : ℝ) : ℂ)`
when $W$ is real-valued. -/
public theorem takhtajanZografPointwise_self_eq {W : ℍ → ℂ} (hW : ∀ z : ℍ, (W z).im = 0)
    (μ : ℍ → ℂ) (z : ℍ) :
    takhtajanZografPointwise W μ μ z = ((‖μ z‖ ^ 2 * (W z).re : ℝ) : ℂ) := by
  have hWz : W z = ((W z).re : ℂ) := Complex.ext rfl (hW z)
  rw [takhtajanZografPointwise_apply, hWz, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Pointwise non-negativity of `takhtajanZografPointwise W μ μ z` for a non-negative real weight
$W$. -/
public theorem takhtajanZografPointwise_self_re_nonneg {W : ℍ → ℂ}
    (hW : ∀ z : ℍ, 0 ≤ (W z).re ∧ (W z).im = 0) (μ : ℍ → ℂ) (z : ℍ) :
    0 ≤ (takhtajanZografPointwise W μ μ z).re := by
  rw [takhtajanZografPointwise_self_eq (fun w ↦ (hW w).2), Complex.ofReal_re]
  exact mul_nonneg (sq_nonneg _) (hW z).1

/-- Pointwise left additivity of `takhtajanZografPointwise`. -/
public theorem takhtajanZografPointwise_add_left (W μ₁ μ₂ μ₃ : ℍ → ℂ) (z : ℍ) :
    takhtajanZografPointwise W (μ₁ + μ₂) μ₃ z =
      takhtajanZografPointwise W μ₁ μ₃ z + takhtajanZografPointwise W μ₂ μ₃ z := by
  simp only [takhtajanZografPointwise_apply, Pi.add_apply]
  ring

/-- Pointwise left scalar homogeneity of `takhtajanZografPointwise`. -/
public theorem takhtajanZografPointwise_smul_left (W : ℍ → ℂ) (c : ℂ) (μ₁ μ₂ : ℍ → ℂ) (z : ℍ) :
    takhtajanZografPointwise W (c • μ₁) μ₂ z = c * takhtajanZografPointwise W μ₁ μ₂ z := by
  simp only [takhtajanZografPointwise_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Pointwise additivity of `takhtajanZografPointwise` over finite sums of weights. -/
public theorem takhtajanZografPointwise_sum_weight {ι : Type*} (s : Finset ι) (W : ι → ℍ → ℂ)
    (μ₁ μ₂ : ℍ → ℂ) (z : ℍ) :
    takhtajanZografPointwise (∑ i ∈ s, W i) μ₁ μ₂ z =
      ∑ i ∈ s, takhtajanZografPointwise (W i) μ₁ μ₂ z := by
  simp only [takhtajanZografPointwise_apply, Finset.sum_apply, Finset.mul_sum]

/-- **Takhtajan--Zograf weighted Hermitian inner product**
$\langle \mu_1, \mu_2 \rangle_W = \int_D \mu_1(z)\, \overline{\mu_2(z)}\, W(z)\,
d\mathrm{vol}_{\mathbb{H}}(z)$ on Beltrami differentials over $D \subseteq \mathbb{H}$. -/
@[expose] public def takhtajanZografInner (D : Set ℍ) (W : ℍ → ℂ) (μ₁ μ₂ : ℍ → ℂ) : ℂ :=
  ∫ z in D, takhtajanZografPointwise W μ₁ μ₂ z ∂(volume : Measure ℍ)

/-- Function-level unfolding of `PaperLib.Dynamics.Teichmuller.takhtajanZografInner`. -/
public theorem takhtajanZografInner_def (D : Set ℍ) (W : ℍ → ℂ) :
    takhtajanZografInner D W = fun μ₁ μ₂ ↦
      ∫ z in D, takhtajanZografPointwise W μ₁ μ₂ z ∂(volume : Measure ℍ) :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.Teichmuller.takhtajanZografInner`. -/
public theorem takhtajanZografInner_apply (D : Set ℍ) (W : ℍ → ℂ) (μ₁ μ₂ : ℍ → ℂ) :
    takhtajanZografInner D W μ₁ μ₂ =
      ∫ z in D, takhtajanZografPointwise W μ₁ μ₂ z ∂(volume : Measure ℍ) :=
  rfl

/-- **Unit-weight reduction to the Weil--Petersson pairing**: for $W = 1$,
$\langle \mu_{\mathrm{harm}}(\psi), \mu_{\mathrm{harm}}(\varphi) \rangle_1 =
\langle \varphi, \psi \rangle_{\mathrm{WP}}$. -/
public theorem takhtajanZografInner_one_harmonicBeltrami (D : Set ℍ) (φ ψ : ℍ → ℂ) :
    takhtajanZografInner D 1 (harmonicBeltrami ψ) (harmonicBeltrami φ) =
      weilPeterssonPairing D φ ψ := by
  rw [takhtajanZografInner_apply, weilPeterssonPairing_def]
  simp_rw [takhtajanZografPointwise_one_harmonicBeltrami]

/-- **Fundamental-domain invariance of `takhtajanZografInner`** under $\gamma \in \Gamma$ for any
weight-$(0, 0)$ automorphic weight $W$ (covering both cuspidal Eisenstein--Maass weights and
elliptic Green weights) and $(-1, 1)$ Beltrami differentials $\mu_1, \mu_2$. -/
public theorem takhtajanZografInner_smul_domain {Γ : Subgroup PSL(2, ℝ)} {W μ₁ μ₂ : ℍ → ℂ}
    (hW : IsAutomorphicForm Γ 0 0 W) (hμ₁ : IsBeltramiDiff Γ μ₁) (hμ₂ : IsBeltramiDiff Γ μ₂)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) (D : Set ℍ) :
    takhtajanZografInner (γ • D) W μ₁ μ₂ = takhtajanZografInner D W μ₁ μ₂ := by
  have hemb : MeasurableEmbedding (fun z : ℍ ↦ γ • z) :=
    (Homeomorph.smul γ).measurableEmbedding
  have hmp : MeasurePreserving (fun z : ℍ ↦ γ • z) (volume : Measure ℍ)
      (volume : Measure ℍ) :=
    measurePreserving_smul γ (volume : Measure ℍ)
  rw [takhtajanZografInner_apply, ← Set.image_smul, hmp.setIntegral_image_emb hemb]
  simp_rw [takhtajanZografPointwise_smul hW hμ₁ hμ₂ hγ, takhtajanZografInner_apply]

/-- Hermitian conjugate symmetry of `takhtajanZografInner` for any real-valued weight $W$. -/
public theorem takhtajanZografInner_conj_symm {W : ℍ → ℂ} (hW : ∀ z : ℍ, (W z).im = 0)
    (D : Set ℍ) (μ₁ μ₂ : ℍ → ℂ) :
    star (takhtajanZografInner D W μ₁ μ₂) = takhtajanZografInner D W μ₂ μ₁ := by
  rw [takhtajanZografInner_apply, takhtajanZografInner_apply, Complex.star_def, ← integral_conj]
  simp_rw [← Complex.star_def, star_takhtajanZografPointwise hW]

/-- Non-negativity $0 \le \mathrm{Re}\,\langle \mu, \mu \rangle_W$ for any non-negative real
weight $W$. -/
public theorem takhtajanZografInner_self_re_nonneg {W : ℍ → ℂ}
    (hW : ∀ z : ℍ, 0 ≤ (W z).re ∧ (W z).im = 0) (D : Set ℍ) (μ : ℍ → ℂ) :
    0 ≤ (takhtajanZografInner D W μ μ).re := by
  have hcongr : (fun z : ℍ ↦ takhtajanZografPointwise W μ μ z) =
      fun z : ℍ ↦ (RCLike.ofReal (‖μ z‖ ^ 2 * (W z).re) : ℂ) :=
    funext (takhtajanZografPointwise_self_eq (fun z ↦ (hW z).2) μ)
  rw [takhtajanZografInner_apply, hcongr, integral_ofReal, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re]
  exact integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hW z).1

/-- Left additivity of `takhtajanZografInner` in the first Beltrami differential. -/
public theorem takhtajanZografInner_add_left {D : Set ℍ} {W μ₁ μ₂ μ₃ : ℍ → ℂ}
    (h₁ : IntegrableOn (takhtajanZografPointwise W μ₁ μ₃) D)
    (h₂ : IntegrableOn (takhtajanZografPointwise W μ₂ μ₃) D) :
    takhtajanZografInner D W (μ₁ + μ₂) μ₃ =
      takhtajanZografInner D W μ₁ μ₃ + takhtajanZografInner D W μ₂ μ₃ := by
  rw [takhtajanZografInner_apply, takhtajanZografInner_apply, takhtajanZografInner_apply]
  simp_rw [takhtajanZografPointwise_add_left]
  exact integral_add h₁ h₂

/-- Left scalar linearity of `takhtajanZografInner` in the first Beltrami differential. -/
public theorem takhtajanZografInner_smul_left (D : Set ℍ) (W : ℍ → ℂ) (c : ℂ) (μ₁ μ₂ : ℍ → ℂ) :
    takhtajanZografInner D W (c • μ₁) μ₂ = c * takhtajanZografInner D W μ₁ μ₂ := by
  rw [takhtajanZografInner_apply, takhtajanZografInner_apply, ← integral_const_mul]
  simp_rw [takhtajanZografPointwise_smul_left]

/-- Additivity of `takhtajanZografInner` over finite sums of weights $W = \sum_{i \in s} W_i$,
modeling the decomposition of the cuspidal Takhtajan--Zograf metric across cusps. -/
public theorem takhtajanZografInner_sum_weight {ι : Type*} (s : Finset ι) {D : Set ℍ}
    {W : ι → ℍ → ℂ} {μ₁ μ₂ : ℍ → ℂ}
    (hW : ∀ i ∈ s, IntegrableOn (takhtajanZografPointwise (W i) μ₁ μ₂) D) :
    takhtajanZografInner D (∑ i ∈ s, W i) μ₁ μ₂ =
      ∑ i ∈ s, takhtajanZografInner D (W i) μ₁ μ₂ := by
  simp_rw [takhtajanZografInner_apply, takhtajanZografPointwise_sum_weight]
  exact MeasureTheory.integral_finsetSum s hW

end TakhtajanZografInner

/-! ### 2. Shifted Zograf Holomorphic Factor, Selberg Products, and Orbifold Indices -/

section ZografAndOrbifold

/-- **Higher-shift Zograf holomorphic factorization Euler product**
$\mathcal{F}_{\mathrm{Zog}}(\Gamma, s) = \prod_{\{P\}} \prod_{k=1}^\infty
(1 - N(P)^{-s - k})$ over primitive closed geodesics of $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$,
converging absolutely on the half-plane $\mathrm{Re}(s) > 0$. -/
@[expose] public def zografHolomorphicFactor (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) : ℂ :=
  ∏' P : PrimitiveGeodesic Γ,
    ∏' k : ℕ, (1 - (P.norm : ℂ) ^ (-s - ((k + 1 : ℕ) : ℂ)))

/-- Function-level unfolding of `PaperLib.Dynamics.Teichmuller.zografHolomorphicFactor`. -/
public theorem zografHolomorphicFactor_def :
    zografHolomorphicFactor = fun (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) ↦
      ∏' P : PrimitiveGeodesic Γ,
        ∏' k : ℕ, (1 - (P.norm : ℂ) ^ (-s - ((k + 1 : ℕ) : ℂ))) :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.Teichmuller.zografHolomorphicFactor`. -/
public theorem zografHolomorphicFactor_apply (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    zografHolomorphicFactor Γ s =
      ∏' P : PrimitiveGeodesic Γ,
        ∏' k : ℕ, (1 - (P.norm : ℂ) ^ (-s - ((k + 1 : ℕ) : ℂ))) :=
  rfl

/-- **Exact bridge to the shifted Selberg zeta Euler product**:
$\mathcal{F}_{\mathrm{Zog}}(\Gamma, s) = Z_{\Gamma,\mathrm{prod}}(s + 1)$. -/
public theorem zografHolomorphicFactor_eq_selbergEulerProduct_add_one (Γ : Subgroup PSL(2, ℝ))
    (s : ℂ) :
    zografHolomorphicFactor Γ s = selbergEulerProduct Γ (s + 1) := by
  rw [zografHolomorphicFactor_apply, selbergEulerProduct_def]
  refine tprod_congr fun P ↦ tprod_congr fun k ↦ ?_
  have hexp : -s - ((k + 1 : ℕ) : ℂ) = -(s + 1) - (k : ℂ) := by
    push_cast
    ring
  rw [hexp]

/-- For a cocompact torsion-free Fuchsian group `Γ` and `Re(s) > 0`, `zografHolomorphicFactor Γ s`
equals the entire analytic continuation `selbergZeta Γ (s + 1)`. -/
public theorem zografHolomorphicFactor_eq_selbergZeta_add_one (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : 0 < s.re) :
    zografHolomorphicFactor Γ s = selbergZeta Γ (s + 1) := by
  have hs1 : 1 < (s + 1).re := by
    simpa using add_lt_add_right hs 1
  rw [zografHolomorphicFactor_eq_selbergEulerProduct_add_one,
    selbergZeta_eq_selbergEulerProduct Γ hs1]

/-- For a cocompact torsion-free Fuchsian group `Γ` and `Re(s) > 0`, `zografHolomorphicFactor Γ s`
is nonzero. -/
public theorem zografHolomorphicFactor_ne_zero (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : 0 < s.re) :
    zografHolomorphicFactor Γ s ≠ 0 := by
  have hs1 : 1 < (s + 1).re := by
    simpa using add_lt_add_right hs 1
  rw [zografHolomorphicFactor_eq_selbergEulerProduct_add_one]
  exact selbergEulerProduct_ne_zero
    (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg Γ hσ) hs1

/-- For the trivial group $\Gamma = \bot$, `zografHolomorphicFactor ⊥ s = 1`. -/
@[simp]
public theorem zografHolomorphicFactor_bot (s : ℂ) :
    zografHolomorphicFactor (⊥ : Subgroup PSL(2, ℝ)) s = 1 := by
  rw [zografHolomorphicFactor_eq_selbergEulerProduct_add_one, selbergEulerProduct_bot]

/-- **Canonical modulus-inverse Selberg Euler product**
$\prod_{\{P\}} \prod_{k=0}^\infty |1 - N(P)^{-s - k}|^{-1}$ over primitive closed geodesics of
$\Gamma \le \mathrm{PSL}_2(\mathbb{R})$. -/
@[expose] public def selbergEulerProductModInv (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) : ℝ :=
  ∏' P : PrimitiveGeodesic Γ,
    ∏' k : ℕ, ‖1 - (P.norm : ℂ) ^ (-s - (k : ℂ))‖⁻¹

/-- Function-level unfolding of `PaperLib.Dynamics.Teichmuller.selbergEulerProductModInv`. -/
public theorem selbergEulerProductModInv_def :
    selbergEulerProductModInv = fun (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) ↦
      ∏' P : PrimitiveGeodesic Γ,
        ∏' k : ℕ, ‖1 - (P.norm : ℂ) ^ (-s - (k : ℂ))‖⁻¹ :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.Teichmuller.selbergEulerProductModInv`. -/
public theorem selbergEulerProductModInv_apply (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    selbergEulerProductModInv Γ s =
      ∏' P : PrimitiveGeodesic Γ,
        ∏' k : ℕ, ‖1 - (P.norm : ℂ) ^ (-s - (k : ℂ))‖⁻¹ :=
  rfl

/-- For the trivial group $\Gamma = \bot$, `selbergEulerProductModInv ⊥ s = 1`. -/
@[simp]
public theorem selbergEulerProductModInv_bot (s : ℂ) :
    selbergEulerProductModInv (⊥ : Subgroup PSL(2, ℝ)) s = 1 := by
  rw [selbergEulerProductModInv_apply]
  exact tprod_empty

private theorem tprod_eq_zero_of_eq_zero {α : Type*} {f : α → ℂ} (hf : Multipliable f)
    (a : α) (ha : f a = 0) : ∏' b, f b = 0 := by
  have h1 := hf.hasProd
  have h2 : Tendsto (fun s : Finset α ↦ ∏ b ∈ s, f b) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop {a}] with s hs
    exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self a)) ha).symm
  exact tendsto_nhds_unique h1 h2

private theorem tprod_norm_inv_eq {α : Type*} {f : α → ℂ} (hf : Multipliable f)
    (hne : ∏' a, f a ≠ 0) :
    ∏' a, ‖f a‖⁻¹ = ‖∏' a, f a‖⁻¹ := by
  have hp := hf.hasProd
  have hnorm : Tendsto (fun s : Finset α ↦ ∏ a ∈ s, ‖f a‖⁻¹) atTop (𝓝 ‖∏' a, f a‖⁻¹) := by
    have hlim : Tendsto (fun s : Finset α ↦ ‖∏ a ∈ s, f a‖⁻¹) atTop (𝓝 ‖∏' a, f a‖⁻¹) :=
      (hp.norm).inv₀ (norm_ne_zero_iff.mpr hne)
    refine hlim.congr fun s ↦ ?_
    rw [norm_prod, Finset.prod_inv_distrib]
  exact HasProd.tprod_eq hnorm

/-- On the half-plane $\mathrm{Re}(s) > 1$ for a cocompact torsion-free Fuchsian group `Γ`,
`selbergEulerProductModInv Γ s = ‖selbergEulerProduct Γ s‖⁻¹`. -/
public theorem selbergEulerProductModInv_eq_norm_inv (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : 1 < s.re) :
    selbergEulerProductModInv Γ s = ‖selbergEulerProduct Γ s‖⁻¹ := by
  have hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ) :=
    fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg Γ hσ
  have hm_outer := multipliable_selbergEulerProduct hsum hs
  have houter_ne :
      (∏' P : PrimitiveGeodesic Γ, ∏' k : ℕ, (1 - (P.norm : ℂ) ^ (-s - (k : ℂ)))) ≠ 0 := by
    rw [← selbergEulerProduct_def]
    exact selbergEulerProduct_ne_zero hsum hs
  have hinner_eq : ∀ P : PrimitiveGeodesic Γ,
      (∏' k : ℕ, ‖1 - (P.norm : ℂ) ^ (-s - (k : ℂ))‖⁻¹) =
        ‖∏' k : ℕ, (1 - (P.norm : ℂ) ^ (-s - (k : ℂ)))‖⁻¹ := by
    intro P
    have hm_in := multipliable_selbergEulerProduct_inner (Γ := Γ) P s
    have h_in_ne : (∏' k : ℕ, (1 - (P.norm : ℂ) ^ (-s - (k : ℂ)))) ≠ 0 := by
      intro h0
      exact houter_ne (tprod_eq_zero_of_eq_zero hm_outer P h0)
    exact tprod_norm_inv_eq hm_in h_in_ne
  rw [selbergEulerProductModInv_apply, selbergEulerProduct_def]
  simp_rw [hinner_eq]
  exact tprod_norm_inv_eq hm_outer houter_ne

/-- Strict positivity of `selbergEulerProductModInv Γ s` for cocompact torsion-free `Γ` and
$\mathrm{Re}(s) > 1$. -/
public theorem selbergEulerProductModInv_pos (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : 1 < s.re) :
    0 < selbergEulerProductModInv Γ s := by
  rw [selbergEulerProductModInv_eq_norm_inv Γ hs]
  exact inv_pos.mpr (norm_pos_iff.mpr (selbergEulerProduct_ne_zero
    (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg Γ hσ) hs))

/-- Bridge between the shifted modulus-inverse Selberg Euler product and the Zograf holomorphic
factor for $\mathrm{Re}(s) > 0$. -/
public theorem selbergEulerProductModInv_add_one_eq (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : 0 < s.re) :
    selbergEulerProductModInv Γ (s + 1) = ‖zografHolomorphicFactor Γ s‖⁻¹ := by
  have hs1 : 1 < (s + 1).re := by
    simpa using add_lt_add_right hs 1
  rw [selbergEulerProductModInv_eq_norm_inv Γ hs1,
    zografHolomorphicFactor_eq_selbergEulerProduct_add_one]

/-- **Orbifold elliptic local index coefficient**
$c_{\mathrm{ell}}(k, m) = m \left( B_2(\{(k - 1)/m\}) - \frac{1}{6 m^2} \right)$ arising from
Kawasaki's orbifold Riemann--Roch theorem at an elliptic fixed point of positive order `m : ℕ+`
and integer weight `k : ℤ`, using Mathlib's `Polynomial.bernoulli 2`. -/
@[expose] public def orbifoldEllipticIndexCoeff (k : ℤ) (m : ℕ+) : ℚ :=
  (m : ℚ) * ((Polynomial.bernoulli 2).eval (Int.fract (((k : ℚ) - 1) / (m : ℚ))) -
    1 / (6 * (m : ℚ) ^ 2))

/-- Function-level unfolding of `PaperLib.Dynamics.Teichmuller.orbifoldEllipticIndexCoeff`. -/
public theorem orbifoldEllipticIndexCoeff_def :
    orbifoldEllipticIndexCoeff = fun (k : ℤ) (m : ℕ+) ↦
      (m : ℚ) * ((Polynomial.bernoulli 2).eval (Int.fract (((k : ℚ) - 1) / (m : ℚ))) -
        1 / (6 * (m : ℚ) ^ 2)) :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.Teichmuller.orbifoldEllipticIndexCoeff`. -/
public theorem orbifoldEllipticIndexCoeff_apply (k : ℤ) (m : ℕ+) :
    orbifoldEllipticIndexCoeff k m =
      (m : ℚ) * ((Polynomial.bernoulli 2).eval (Int.fract (((k : ℚ) - 1) / (m : ℚ))) -
        1 / (6 * (m : ℚ) ^ 2)) :=
  rfl

private theorem bernoulli_two_eval_zero : (Polynomial.bernoulli 2).eval 0 = 1 / 6 := by
  simp only [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  norm_num [Nat.choose]

/-- **Exact $k = 1$ simplification** of the orbifold elliptic local index coefficient: for
`m : ℕ+`, $c_{\mathrm{ell}}(1, m) = m (1 - 1 / m^2) / 6$. -/
public theorem orbifoldEllipticIndexCoeff_one (m : ℕ+) :
    orbifoldEllipticIndexCoeff 1 m = (m : ℚ) * (1 - 1 / (m : ℚ) ^ 2) / 6 := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  rw [orbifoldEllipticIndexCoeff_apply]
  simp only [Int.cast_one, sub_self, zero_div, Int.fract_zero, bernoulli_two_eval_zero]
  field_simp [hm_ne]

/-- Periodicity of `orbifoldEllipticIndexCoeff` under shifting the weight by integer multiples of
the elliptic order `m`. -/
public theorem orbifoldEllipticIndexCoeff_add_mul (k n : ℤ) (m : ℕ+) :
    orbifoldEllipticIndexCoeff (k + n * (m : ℤ)) m = orbifoldEllipticIndexCoeff k m := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  rw [orbifoldEllipticIndexCoeff_apply, orbifoldEllipticIndexCoeff_apply]
  have harg : (((k + n * (m : ℤ) : ℤ) : ℚ) - 1) / (m : ℚ) =
      (((k : ℚ) - 1) / (m : ℚ)) + (n : ℚ) := by
    push_cast
    field_simp [hm_ne]
    ring
  rw [harg, Int.fract_add_intCast]

/-- Serre-duality weight reflection symmetry $c_{\mathrm{ell}}(2 - k, m) = c_{\mathrm{ell}}(k, m)$
for every weight `k : ℤ` and positive elliptic order `m : ℕ+`. -/
public theorem orbifoldEllipticIndexCoeff_two_sub (k : ℤ) (m : ℕ+) :
    orbifoldEllipticIndexCoeff (2 - k) m = orbifoldEllipticIndexCoeff k m := by
  rw [orbifoldEllipticIndexCoeff_apply, orbifoldEllipticIndexCoeff_apply]
  have harg : (((2 - k : ℤ) : ℚ) - 1) / (m : ℚ) = -(((k : ℚ) - 1) / (m : ℚ)) := by
    push_cast
    ring
  rw [harg]
  set x : ℚ := ((k : ℚ) - 1) / (m : ℚ)
  by_cases hx : Int.fract x = 0
  · obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.mp hx
    have hneg : Int.fract (-x) = 0 := by
      rw [← hn, ← Int.cast_neg, Int.fract_intCast]
    rw [hneg, hx]
  · rw [Int.fract_neg hx, Polynomial.bernoulli_eval_one_sub]
    norm_num

end ZografAndOrbifold

end PaperLib.Dynamics.Teichmuller

end
