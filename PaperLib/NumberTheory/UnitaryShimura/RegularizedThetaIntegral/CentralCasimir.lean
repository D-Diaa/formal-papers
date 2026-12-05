module

public import PaperLib.NumberTheory.UnitaryShimura.EisensteinCalculus

import Mathlib.Algebra.Algebra.Hom
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Archimedean Casimir Operators, Multi-Root Annihilators, and Howe Infinitesimal Characters

This module develops the archimedean central differential operator calculus for the Kudla–Rallis
regularization of divergent theta integrals on unitary dual pairs $(\mathrm{U}(V), \mathrm{U}(n,n))$
(Kudla–Rallis 1994 §§1–2; Ichino 2004 §2; Howe 1989):

1. **Weight-$\ell$ hyperbolic Casimir operators on $\mathbb{H}$**: `weightCasimirOp` commutes with
   the weight-$\ell$ $\mathrm{SL}_2(\mathbb{R})$ slash action and acts on `eisensteinSummand ℓ s γ`
   with quadratic eigenvalue `casimirPolynomial ℓ s = s^2 - ((ℓ - 1)/2)^2`.
2. **Shifted and multi-root Casimir annihilators**: `shiftedCasimirOp` and `iteratedCasimirOp`
   annihilate `eisensteinSummand ℓ α γ` and its partner `eisensteinSummand ℓ (-α) γ` while
   multiplying away-from-root summands by factored nonzero scalars.
3. **Hyperoctahedral Capelli symbols and Howe infinitesimal character matching**: the commutative
   $\mathbb{C}$-algebras `SymmetricCapelliSymbol n` and `UnitaryCenterSymbol k`, principal-series
   evaluation `principalSeriesEvalAlgHom`, `capelliMultiplier`, and Howe's $\mathbb{C}$-algebra
   homomorphism `howeInfCharAlgHom` matching $\mathbf{1}_{\mathrm{U}(V)}$ with `weilPoint m n`.
4. **Concrete evaluations at $\tau = i$ and partner-annihilation sharpness**: explicit evaluations
   at weights $\ell = 0, 2$ for $1 \in \mathrm{SL}_2(\mathbb{Z})$ at `UpperHalfPlane.I` and
   Kudla–Rallis forced partner annihilation on distinct smooth summands on $\mathbb{H}$.

## Main declarations

- `UnitaryShimura.CentralCasimir.casimirPolynomial`,
  `UnitaryShimura.CentralCasimir.weightCasimirOp`,
  `UnitaryShimura.CentralCasimir.weightCasimirOp_SL2R_slash`,
  `UnitaryShimura.CentralCasimir.weightCasimirOp_eisensteinSummand`.
- `UnitaryShimura.CentralCasimir.shiftedCasimirOp`,
  `UnitaryShimura.CentralCasimir.iteratedCasimirPoly`,
  `UnitaryShimura.CentralCasimir.iteratedCasimirOp`,
  `UnitaryShimura.CentralCasimir.iteratedCasimirOp_eisensteinSummand`,
  `UnitaryShimura.CentralCasimir.iteratedCasimirOp_eisensteinSummand_eq_zero_of_mem`,
  `UnitaryShimura.CentralCasimir.inv_iteratedCasimirPoly_mul_iteratedCasimirOp`.
- `UnitaryShimura.CentralCasimir.SymmetricCapelliSymbol`,
  `UnitaryShimura.CentralCasimir.principalSeriesEvalAlgHom`,
  `UnitaryShimura.CentralCasimir.capelliMultiplier`,
  `UnitaryShimura.CentralCasimir.UnitaryCenterSymbol`,
  `UnitaryShimura.CentralCasimir.restrictToSiegelAlgHom`,
  `UnitaryShimura.CentralCasimir.howeInfCharAlgHom`,
  `UnitaryShimura.CentralCasimir.howeInfCharAlgHom_apply_unitaryWeylVec`,
  `UnitaryShimura.CentralCasimir.capelliMultiplier_weilPoint_eq`.
- `UnitaryShimura.CentralCasimir.weightCasimirOp_witness_weight_zero`,
  `UnitaryShimura.CentralCasimir.weightCasimirOp_witness_weight_two`,
  `UnitaryShimura.CentralCasimir.kudlaRallis_partner_annihilation_sharpness`.
-/

@[expose] public section
noncomputable section

open Complex Filter Matrix Matrix.SpecialLinearGroup ModularForm
open scoped ContDiff MatrixGroups ModularForm Real Topology UpperHalfPlane

namespace UnitaryShimura.CentralCasimir

/-! ### 1. Weight-`ℓ` Hyperbolic Casimir Operators and Eisenstein Eigenfunctions -/

/-- The centered weight-`ℓ` Casimir polynomial `P_ℓ(s) = s^2 - ((ℓ - 1) / 2)^2`
(`\label{def:us-weight-casimir-op}`). -/
def casimirPolynomial (ℓ : ℤ) (s : ℂ) : ℂ := s ^ 2 - (((ℓ : ℂ) - 1) / 2) ^ 2

/-- The second-order weight-`ℓ` hyperbolic Casimir operator
`Ω_ℓ F (τ) = R_{τ, ℓ - 2} (L_τ F) (τ)` on `ℍ → ℂ` (`\label{def:us-weight-casimir-op}`). -/
def weightCasimirOp (ℓ : ℤ) (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  maassRaising ((ℓ - 2 : ℤ) : ℂ) (maassLowering F) τ

theorem casimirPolynomial_def (ℓ : ℤ) (s : ℂ) :
    casimirPolynomial ℓ s = s ^ 2 - (((ℓ : ℂ) - 1) / 2) ^ 2 := rfl

theorem weightCasimirOp_def (ℓ : ℤ) (F : ℍ → ℂ) (τ : ℍ) :
    weightCasimirOp ℓ F τ = maassRaising ((ℓ - 2 : ℤ) : ℂ) (maassLowering F) τ := rfl

/-- Functional-equation reflection symmetry `P_ℓ(-s) = P_ℓ(s)` (`\label{prop:us-casimir-poly}`). -/
@[simp] theorem casimirPolynomial_neg (ℓ : ℤ) (s : ℂ) :
    casimirPolynomial ℓ (-s) = casimirPolynomial ℓ s := by
  rw [casimirPolynomial_def, casimirPolynomial_def]
  ring

@[simp] theorem casimirPolynomial_one_weight (s : ℂ) : casimirPolynomial 1 s = s ^ 2 := by
  rw [casimirPolynomial_def]
  norm_num

@[simp] theorem casimirPolynomial_self_weil (ℓ : ℤ) :
    casimirPolynomial ℓ (((ℓ : ℂ) - 1) / 2) = 0 := by
  rw [casimirPolynomial_def]
  ring

/-- Maass lowering-then-raising linear-factor decomposition of `casimirPolynomial`
(`\label{prop:us-casimir-poly}`). -/
theorem casimirPolynomial_eq_maass_factors (ℓ : ℤ) (s : ℂ) :
    casimirPolynomial ℓ s =
      (s + (1 - (ℓ : ℂ)) / 2) * (s + (1 + ((ℓ - 2 : ℤ) : ℂ)) / 2) := by
  rw [casimirPolynomial_def]
  push_cast
  ring

/-- Difference factorization `P_ℓ(s) - P_ℓ(α) = (s - α)(s - (-α))`
(`\label{prop:us-casimir-poly}`). -/
theorem casimirPolynomial_sub_eq_mul_linear (ℓ : ℤ) (s α : ℂ) :
    casimirPolynomial ℓ s - casimirPolynomial ℓ α = (s - α) * (s - (-α)) := by
  rw [casimirPolynomial_def, casimirPolynomial_def]
  ring

/-- Exact fiber characterization `P_ℓ(s) = P_ℓ(α) ↔ s = α ∨ s = -α`
(`\label{prop:us-casimir-poly}`). -/
theorem casimirPolynomial_eq_iff (ℓ : ℤ) (s α : ℂ) :
    casimirPolynomial ℓ s = casimirPolynomial ℓ α ↔ s = α ∨ s = -α := by
  rw [← sub_eq_zero, casimirPolynomial_sub_eq_mul_linear, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Explicit distinct-point witness showing that `casimirPolynomial ℓ` identifies partner exponents
(`\label{prop:us-casimir-poly}`). -/
theorem exists_ne_casimirPolynomial_eq (ℓ : ℤ) :
    ∃ s₁ s₂ : ℂ, s₁ ≠ s₂ ∧ casimirPolynomial ℓ s₁ = casimirPolynomial ℓ s₂ :=
  ⟨1, -1, by norm_num, (casimirPolynomial_neg ℓ 1).symm⟩

/-- For every weight `ℓ : ℤ`, `casimirPolynomial ℓ` is not injective on `ℂ`
(`\label{prop:us-casimir-poly}`). -/
theorem not_injective_casimirPolynomial (ℓ : ℤ) :
    ¬ Function.Injective (casimirPolynomial ℓ) := fun hinj ↦ by
  obtain ⟨s₁, s₂, hne, heq⟩ := exists_ne_casimirPolynomial_eq ℓ
  exact hne (hinj heq)

@[simp] theorem weightCasimirOp_zero (ℓ : ℤ) (τ : ℍ) : weightCasimirOp ℓ 0 τ = 0 := by
  rw [weightCasimirOp_def, show maassLowering 0 = 0 from funext maassLowering_zero,
    maassRaising_zero]

@[simp] theorem weightCasimirOp_const (ℓ : ℤ) (c : ℂ) (τ : ℍ) :
    weightCasimirOp ℓ (fun _ ↦ c) τ = 0 := by
  rw [weightCasimirOp_def, show maassLowering (fun _ ↦ c) = 0 from funext (maassLowering_const c),
    maassRaising_zero]

/-- Cauchy–Riemann vanishing of `weightCasimirOp ℓ` on holomorphic functions on `ℍ`
(`\label{prop:us-weight-casimir-slash}`). -/
theorem weightCasimirOp_eq_zero_of_holomorphic (ℓ : ℤ) {F : ℍ → ℂ}
    (hF : IsHolomorphicOnUpperHalfPlane F) (τ : ℍ) : weightCasimirOp ℓ F τ = 0 := by
  rw [weightCasimirOp_def,
    show maassLowering F = 0 from funext (maassLowering_eq_zero_of_holomorphic hF),
    maassRaising_zero]

/-- Duality `Ω_ℓ F = -Δ_ℓ F` on real `C²` functions (`\label{prop:us-weight-casimir-slash}`). -/
theorem weightCasimirOp_eq_neg_weightLaplacian (ℓ : ℤ) {F : ℍ → ℂ}
    (hF : IsC2OnUpperHalfPlane F) (τ : ℍ) :
    weightCasimirOp ℓ F τ = -weightLaplacian ℓ F τ := by
  rw [weightCasimirOp_def, weightLaplacian_eq_neg_maassRaising_maassLowering ℓ hF τ, neg_neg]
  push_cast
  rfl

/-- Additivity of `weightCasimirOp ℓ` on real `C²` functions
(`\label{prop:us-weight-casimir-slash}`). -/
theorem weightCasimirOp_add (ℓ : ℤ) {F G : ℍ → ℂ}
    (hF : IsC2OnUpperHalfPlane F) (hG : IsC2OnUpperHalfPlane G) (τ : ℍ) :
    weightCasimirOp ℓ (F + G) τ = weightCasimirOp ℓ F τ + weightCasimirOp ℓ G τ := by
  rw [weightCasimirOp_def, weightCasimirOp_def, weightCasimirOp_def,
    show maassLowering (F + G) = maassLowering F + maassLowering G from
      funext (maassLowering_add hF.isC1 hG.isC1),
    maassRaising_add _ hF.isC1_maassLowering hG.isC1_maassLowering τ]

/-- `ℂ`-scalar homogeneity of `weightCasimirOp ℓ` on real `C²` functions
(`\label{prop:us-weight-casimir-slash}`). -/
theorem weightCasimirOp_smul (ℓ : ℤ) (c : ℂ) {F : ℍ → ℂ}
    (hF : IsC2OnUpperHalfPlane F) (τ : ℍ) :
    weightCasimirOp ℓ (c • F) τ = c * weightCasimirOp ℓ F τ := by
  rw [weightCasimirOp_def, weightCasimirOp_def,
    show maassLowering (c • F) = c • maassLowering F from funext (maassLowering_smul c hF.isC1),
    maassRaising_smul _ c hF.isC1_maassLowering τ]

theorem isSmoothOnUpperHalfPlane_weightCasimirOp (ℓ : ℤ) {F : ℍ → ℂ}
    (hF : IsSmoothOnUpperHalfPlane F) : IsSmoothOnUpperHalfPlane (weightCasimirOp ℓ F) :=
  hF.maassLowering.maassRaising ((ℓ - 2 : ℤ) : ℂ)

private lemma sl2r_det_val_eq_one (γ : SL(2, ℝ)) : ((γ : GL (Fin 2) ℝ)).det.val = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  simp

private lemma sl2r_det_pos (γ : SL(2, ℝ)) : 0 < ((γ : GL (Fin 2) ℝ)).det.val := by
  rw [sl2r_det_val_eq_one]
  exact zero_lt_one

/-- `SL(2, ℝ)` weight-`ℓ` slash equivariance of `weightCasimirOp ℓ` on real `C²` functions
(`\label{prop:us-weight-casimir-slash}`). -/
theorem weightCasimirOp_SL2R_slash (ℓ : ℤ) {F : ℍ → ℂ}
    (hF : IsC2OnUpperHalfPlane F) (γ : SL(2, ℝ)) :
    weightCasimirOp ℓ (F ∣[ℓ] (γ : GL (Fin 2) ℝ)) =
      (weightCasimirOp ℓ F) ∣[ℓ] (γ : GL (Fin 2) ℝ) := by
  ext τ
  change maassRaising ((ℓ - 2 : ℤ) : ℂ) (maassLowering (F ∣[ℓ] (γ : GL (Fin 2) ℝ))) τ =
    ((weightCasimirOp ℓ F) ∣[ℓ] (γ : GL (Fin 2) ℝ)) τ
  rw [maassLowering_SL2R_slash ℓ hF.isC1 γ,
    congrFun (maassRaising_SL2R_slash (ℓ - 2) hF.isC1_maassLowering γ) τ, sub_add_cancel]
  rfl

private lemma isSmoothOnUpperHalfPlane_im_cpow (α : ℂ) :
    IsSmoothOnUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ) ^ α) := by
  rw [isSmoothOnUpperHalfPlane_iff]
  have him : ContDiffOn ℝ ∞ (fun w : ℂ ↦ (w.im : ℂ)) {w : ℂ | 0 < w.im} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn Complex.imCLM.contDiff.contDiffOn
  have hlog : ContDiffOn ℝ ∞ (fun w : ℂ ↦ Complex.log (w.im : ℂ)) {w : ℂ | 0 < w.im} :=
    fun w hw ↦ ((Complex.contDiffAt_log (Or.inl (by simpa using hw))).restrict_scalars
      ℝ).comp_contDiffWithinAt w (him w hw)
  have hexp : ContDiff ℝ ∞ Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ
  refine (hexp.comp_contDiffOn (hlog.mul (contDiffOn_const (c := α)))).congr fun w hw ↦ ?_
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hw)) α

private lemma eisensteinSummand_eq_im_cpow_slash (ℓ : ℤ) (s : ℂ) (γ : SL(2, ℝ)) :
    eisensteinSummand ℓ s γ =
      (fun z : ℍ ↦ (z.im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2)) ∣[ℓ] (γ : GL (Fin 2) ℝ) := by
  ext τ
  have hsmul : γ • τ = (γ : GL (Fin 2) ℝ) • τ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (sl2r_det_pos γ),
      UpperHalfPlane.specialLinearGroup_apply]
    rfl
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left (sl2r_det_pos γ),
    ContinuousAlgEquiv.refl_apply, sl2r_det_val_eq_one, abs_one, ofReal_one,
    _root_.one_zpow, mul_one, eisensteinSummand_def, hsmul]

/-- Every classical Eisenstein summand `eisensteinSummand ℓ s γ` is real `C^∞` on `ℍ`
(`\label{prop:us-weight-casimir-slash}`). -/
theorem isSmoothOnUpperHalfPlane_eisensteinSummand (ℓ : ℤ) (s : ℂ) (γ : SL(2, ℝ)) :
    IsSmoothOnUpperHalfPlane (eisensteinSummand ℓ s γ) := by
  rw [eisensteinSummand_eq_im_cpow_slash]
  exact (isSmoothOnUpperHalfPlane_im_cpow _).slash ℓ (sl2r_det_pos γ)

/-- Exact Casimir eigenfunction theorem on `ℍ`: `weightCasimirOp ℓ` multiplies every
`eisensteinSummand ℓ s γ` by `casimirPolynomial ℓ s` (`\label{thm:us-casimir-eisenstein-eigen}`). -/
theorem weightCasimirOp_eisensteinSummand (ℓ : ℤ) (s : ℂ) (γ : SL(2, ℝ)) (τ : ℍ) :
    weightCasimirOp ℓ (eisensteinSummand ℓ s γ) τ =
      casimirPolynomial ℓ s * eisensteinSummand ℓ s γ τ := by
  rw [weightCasimirOp_def, show maassLowering (eisensteinSummand ℓ s γ) =
      (s + (1 - (ℓ : ℂ)) / 2) • eisensteinSummand (ℓ - 2) s γ from
    funext (maassLowering_eisensteinSummand ℓ s γ),
    maassRaising_smul _ _ (isSmoothOnUpperHalfPlane_eisensteinSummand (ℓ - 2) s γ).isC1 τ,
    maassRaising_eisensteinSummand (ℓ - 2) s γ τ, sub_add_cancel,
    casimirPolynomial_eq_maass_factors, mul_assoc]

/-! ### 2. Shifted and Iterated Multi-Root Casimir Annihilators -/

/-- The shifted weight-`ℓ` Casimir annihilator `Ω_{ℓ, α} F (τ) = Ω_ℓ F (τ) - P_ℓ(α) F(τ)`
(`\label{def:us-shifted-iterated-casimir}`). -/
def shiftedCasimirOp (ℓ : ℤ) (α : ℂ) (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  weightCasimirOp ℓ F τ - casimirPolynomial ℓ α * F τ

/-- The iterated multi-root Casimir multiplier polynomial
`P_{ℓ, roots}(s) = ∏_{α ∈ roots} (P_ℓ(s) - P_ℓ(α))` (`\label{def:us-shifted-iterated-casimir}`). -/
def iteratedCasimirPoly (ℓ : ℤ) (roots : List ℂ) (s : ℂ) : ℂ :=
  (roots.map fun α ↦ casimirPolynomial ℓ s - casimirPolynomial ℓ α).prod

/-- The iterated multi-root Casimir differential annihilator `Ω_{ℓ, roots}`
(`\label{def:us-shifted-iterated-casimir}`). -/
def iteratedCasimirOp (ℓ : ℤ) : List ℂ → (ℍ → ℂ) → (ℍ → ℂ)
  | [], F => F
  | α :: roots, F => shiftedCasimirOp ℓ α (iteratedCasimirOp ℓ roots F)

theorem shiftedCasimirOp_def (ℓ : ℤ) (α : ℂ) (F : ℍ → ℂ) (τ : ℍ) :
    shiftedCasimirOp ℓ α F τ = weightCasimirOp ℓ F τ - casimirPolynomial ℓ α * F τ := rfl

theorem iteratedCasimirPoly_def (ℓ : ℤ) (roots : List ℂ) (s : ℂ) :
    iteratedCasimirPoly ℓ roots s =
      (roots.map fun α ↦ casimirPolynomial ℓ s - casimirPolynomial ℓ α).prod := rfl

@[simp] theorem shiftedCasimirOp_zero (ℓ : ℤ) (α : ℂ) (τ : ℍ) :
    shiftedCasimirOp ℓ α 0 τ = 0 := by simp [shiftedCasimirOp_def]

@[simp] theorem iteratedCasimirPoly_nil (ℓ : ℤ) (s : ℂ) : iteratedCasimirPoly ℓ [] s = 1 := rfl

@[simp] theorem iteratedCasimirPoly_cons (ℓ : ℤ) (α : ℂ) (roots : List ℂ) (s : ℂ) :
    iteratedCasimirPoly ℓ (α :: roots) s =
      (casimirPolynomial ℓ s - casimirPolynomial ℓ α) * iteratedCasimirPoly ℓ roots s := rfl

@[simp] theorem iteratedCasimirOp_nil (ℓ : ℤ) (F : ℍ → ℂ) : iteratedCasimirOp ℓ [] F = F := rfl

@[simp] theorem iteratedCasimirOp_cons (ℓ : ℤ) (α : ℂ) (roots : List ℂ) (F : ℍ → ℂ) :
    iteratedCasimirOp ℓ (α :: roots) F = shiftedCasimirOp ℓ α (iteratedCasimirOp ℓ roots F) := rfl

@[simp] theorem iteratedCasimirOp_zero (ℓ : ℤ) (roots : List ℂ) (τ : ℍ) :
    iteratedCasimirOp ℓ roots 0 τ = 0 := by
  induction roots generalizing τ with
  | nil => rfl
  | cons α rs ih =>
    rw [iteratedCasimirOp_cons, show iteratedCasimirOp ℓ rs 0 = 0 from funext ih,
      shiftedCasimirOp_zero]

theorem shiftedCasimirOp_smul (ℓ : ℤ) (α c : ℂ) {F : ℍ → ℂ}
    (hF : IsC2OnUpperHalfPlane F) (τ : ℍ) :
    shiftedCasimirOp ℓ α (c • F) τ = c * shiftedCasimirOp ℓ α F τ := by
  rw [shiftedCasimirOp_def, shiftedCasimirOp_def, weightCasimirOp_smul ℓ c hF τ, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem isSmoothOnUpperHalfPlane_shiftedCasimirOp (ℓ : ℤ) (α : ℂ) {F : ℍ → ℂ}
    (hF : IsSmoothOnUpperHalfPlane F) : IsSmoothOnUpperHalfPlane (shiftedCasimirOp ℓ α F) :=
  (isSmoothOnUpperHalfPlane_weightCasimirOp ℓ hF).sub (hF.smul (casimirPolynomial ℓ α))

theorem isSmoothOnUpperHalfPlane_iteratedCasimirOp (ℓ : ℤ) (roots : List ℂ) {F : ℍ → ℂ}
    (hF : IsSmoothOnUpperHalfPlane F) : IsSmoothOnUpperHalfPlane (iteratedCasimirOp ℓ roots F) := by
  induction roots with
  | nil => exact hF
  | cons α rs ih => exact isSmoothOnUpperHalfPlane_shiftedCasimirOp ℓ α ih

/-- `SL(2, ℝ)` weight-`ℓ` slash equivariance of `shiftedCasimirOp ℓ α` on real `C²` functions
(`\label{thm:us-shifted-casimir-annihilation}`). -/
theorem shiftedCasimirOp_SL2R_slash (ℓ : ℤ) (α : ℂ) {F : ℍ → ℂ}
    (hF : IsC2OnUpperHalfPlane F) (γ : SL(2, ℝ)) :
    shiftedCasimirOp ℓ α (F ∣[ℓ] (γ : GL (Fin 2) ℝ)) =
      (shiftedCasimirOp ℓ α F) ∣[ℓ] (γ : GL (Fin 2) ℝ) := by
  have heq :
      ∀ G : ℍ → ℂ, shiftedCasimirOp ℓ α G = weightCasimirOp ℓ G - casimirPolynomial ℓ α • G :=
    fun G ↦ funext fun _ ↦ rfl
  rw [heq, heq, SlashAction.sub_slash, weightCasimirOp_SL2R_slash ℓ hF γ, ModularForm.smul_slash,
    UpperHalfPlane.σ, ite_eq_left (sl2r_det_pos γ), ContinuousAlgEquiv.refl_apply]

/-- Difference-polynomial multiplier of `shiftedCasimirOp ℓ α` on `eisensteinSummand ℓ s γ`
(`\label{thm:us-shifted-casimir-annihilation}`). -/
theorem shiftedCasimirOp_eisensteinSummand (ℓ : ℤ) (α s : ℂ) (γ : SL(2, ℝ)) (τ : ℍ) :
    shiftedCasimirOp ℓ α (eisensteinSummand ℓ s γ) τ =
      (casimirPolynomial ℓ s - casimirPolynomial ℓ α) * eisensteinSummand ℓ s γ τ := by
  rw [shiftedCasimirOp_def, weightCasimirOp_eisensteinSummand]
  ring

/-- Linear-factor multiplier `(s - α)(s - (-α))` of `shiftedCasimirOp ℓ α` on
`eisensteinSummand ℓ s γ` (`\label{thm:us-shifted-casimir-annihilation}`). -/
theorem shiftedCasimirOp_eisensteinSummand_factored (ℓ : ℤ) (α s : ℂ) (γ : SL(2, ℝ)) (τ : ℍ) :
    shiftedCasimirOp ℓ α (eisensteinSummand ℓ s γ) τ =
      (s - α) * (s - (-α)) * eisensteinSummand ℓ s γ τ := by
  rw [shiftedCasimirOp_eisensteinSummand, casimirPolynomial_sub_eq_mul_linear]

/-- Exact annihilation of `eisensteinSummand ℓ α γ` by `shiftedCasimirOp ℓ α` identically on `ℍ`
(`\label{thm:us-shifted-casimir-annihilation}`). -/
@[simp] theorem shiftedCasimirOp_eisensteinSummand_self (ℓ : ℤ) (α : ℂ) (γ : SL(2, ℝ)) :
    shiftedCasimirOp ℓ α (eisensteinSummand ℓ α γ) = 0 := by
  ext τ
  rw [shiftedCasimirOp_eisensteinSummand, sub_self, zero_mul, Pi.zero_apply]

/-- Forced annihilation of `eisensteinSummand ℓ (-α) γ` by `shiftedCasimirOp ℓ α` on `ℍ`
(`\label{thm:us-shifted-casimir-annihilation}`). -/
@[simp] theorem shiftedCasimirOp_eisensteinSummand_neg (ℓ : ℤ) (α : ℂ) (γ : SL(2, ℝ)) :
    shiftedCasimirOp ℓ α (eisensteinSummand ℓ (-α) γ) = 0 := by
  ext τ
  rw [shiftedCasimirOp_eisensteinSummand, casimirPolynomial_neg, sub_self, zero_mul, Pi.zero_apply]

/-- Away from `±α`, dividing `shiftedCasimirOp ℓ α` by `P_ℓ(s) - P_ℓ(α)` recovers
`eisensteinSummand ℓ s γ τ` (`\label{thm:us-shifted-casimir-annihilation}`). -/
theorem inv_mul_shiftedCasimirOp_eisensteinSummand (ℓ : ℤ) {α s : ℂ}
    (hpos : s ≠ α) (hneg : s ≠ -α) (γ : SL(2, ℝ)) (τ : ℍ) :
    (casimirPolynomial ℓ s - casimirPolynomial ℓ α) ≠ 0 ∧
      (casimirPolynomial ℓ s - casimirPolynomial ℓ α)⁻¹ *
          shiftedCasimirOp ℓ α (eisensteinSummand ℓ s γ) τ = eisensteinSummand ℓ s γ τ := by
  have hne : casimirPolynomial ℓ s - casimirPolynomial ℓ α ≠ 0 := by
    rw [casimirPolynomial_sub_eq_mul_linear]
    exact mul_ne_zero (sub_ne_zero.mpr hpos) (sub_ne_zero.mpr hneg)
  refine ⟨hne, ?_⟩
  rw [shiftedCasimirOp_eisensteinSummand, inv_mul_cancel_left₀ hne]

/-- Composition law for `iteratedCasimirOp` under list concatenation
(`\label{thm:us-iterated-casimir-annihilation}`). -/
theorem iteratedCasimirOp_append (ℓ : ℤ) (roots₁ roots₂ : List ℂ) (F : ℍ → ℂ) :
    iteratedCasimirOp ℓ (roots₁ ++ roots₂) F =
      iteratedCasimirOp ℓ roots₁ (iteratedCasimirOp ℓ roots₂ F) := by
  induction roots₁ with
  | nil => rfl
  | cons α rs ih => rw [List.cons_append, iteratedCasimirOp_cons, iteratedCasimirOp_cons, ih]

/-- `SL(2, ℝ)` weight-`ℓ` slash equivariance of `iteratedCasimirOp ℓ roots` on smooth functions
(`\label{thm:us-iterated-casimir-annihilation}`). -/
theorem iteratedCasimirOp_SL2R_slash (ℓ : ℤ) (roots : List ℂ) {F : ℍ → ℂ}
    (hF : IsSmoothOnUpperHalfPlane F) (γ : SL(2, ℝ)) :
    iteratedCasimirOp ℓ roots (F ∣[ℓ] (γ : GL (Fin 2) ℝ)) =
      (iteratedCasimirOp ℓ roots F) ∣[ℓ] (γ : GL (Fin 2) ℝ) := by
  induction roots with
  | nil => rfl
  | cons α rs ih =>
    rw [iteratedCasimirOp_cons, ih,
      shiftedCasimirOp_SL2R_slash ℓ α (isSmoothOnUpperHalfPlane_iteratedCasimirOp ℓ rs hF).isC2 γ,
      ← iteratedCasimirOp_cons]

/-- Exact multi-root product multiplier of `iteratedCasimirOp ℓ roots` on
`eisensteinSummand ℓ s γ` (`\label{thm:us-iterated-casimir-annihilation}`). -/
theorem iteratedCasimirOp_eisensteinSummand (ℓ : ℤ) (roots : List ℂ) (s : ℂ)
    (γ : SL(2, ℝ)) (τ : ℍ) :
    iteratedCasimirOp ℓ roots (eisensteinSummand ℓ s γ) τ =
      (roots.map fun α ↦ casimirPolynomial ℓ s - casimirPolynomial ℓ α).prod *
        eisensteinSummand ℓ s γ τ := by
  induction roots generalizing τ with
  | nil => simp
  | cons α rs ih =>
    rw [iteratedCasimirOp_cons, show iteratedCasimirOp ℓ rs (eisensteinSummand ℓ s γ) =
        ((rs.map fun β ↦ casimirPolynomial ℓ s - casimirPolynomial ℓ β).prod) •
          eisensteinSummand ℓ s γ from funext ih,
      shiftedCasimirOp_smul ℓ α _ (isSmoothOnUpperHalfPlane_eisensteinSummand ℓ s γ).isC2 τ,
      shiftedCasimirOp_eisensteinSummand, List.map_cons, List.prod_cons]
    ring

/-- Simultaneous annihilation of `eisensteinSummand ℓ α γ` for every `α ∈ roots`
(`\label{thm:us-iterated-casimir-annihilation}`). -/
theorem iteratedCasimirOp_eisensteinSummand_eq_zero_of_mem (ℓ : ℤ) {roots : List ℂ} {α : ℂ}
    (hα : α ∈ roots) (γ : SL(2, ℝ)) :
    iteratedCasimirOp ℓ roots (eisensteinSummand ℓ α γ) = 0 := by
  ext τ
  have hz : (0 : ℂ) ∈ roots.map fun β ↦ casimirPolynomial ℓ α - casimirPolynomial ℓ β :=
    List.mem_map.mpr ⟨α, hα, sub_self _⟩
  rw [iteratedCasimirOp_eisensteinSummand, List.prod_eq_zero hz, zero_mul, Pi.zero_apply]

/-- Simultaneous forced partner annihilation when `-α ∈ roots`
(`\label{thm:us-iterated-casimir-annihilation}`). -/
theorem iteratedCasimirOp_eisensteinSummand_eq_zero_of_neg_mem (ℓ : ℤ) {roots : List ℂ} {α : ℂ}
    (hα : -α ∈ roots) (γ : SL(2, ℝ)) :
    iteratedCasimirOp ℓ roots (eisensteinSummand ℓ α γ) = 0 := by
  ext τ
  have hz : (0 : ℂ) ∈ roots.map fun β ↦ casimirPolynomial ℓ α - casimirPolynomial ℓ β :=
    List.mem_map.mpr ⟨-α, hα, by rw [casimirPolynomial_neg, sub_self]⟩
  rw [iteratedCasimirOp_eisensteinSummand, List.prod_eq_zero hz, zero_mul, Pi.zero_apply]

/-- Multi-root Kudla–Rallis scalar normalization away from all root pairs `±α` (`α ∈ roots`)
(`\label{thm:us-iterated-casimir-annihilation}`). -/
theorem inv_iteratedCasimirPoly_mul_iteratedCasimirOp (ℓ : ℤ) (roots : List ℂ) {s : ℂ}
    (hs : ∀ α ∈ roots, s ≠ α ∧ s ≠ -α) (γ : SL(2, ℝ)) (τ : ℍ) :
    iteratedCasimirPoly ℓ roots s ≠ 0 ∧
      (iteratedCasimirPoly ℓ roots s)⁻¹ *
          iteratedCasimirOp ℓ roots (eisensteinSummand ℓ s γ) τ = eisensteinSummand ℓ s γ τ := by
  have hne : iteratedCasimirPoly ℓ roots s ≠ 0 := fun hzero ↦ by
    rw [iteratedCasimirPoly_def, List.prod_eq_zero_iff, List.mem_map] at hzero
    obtain ⟨α, hα_in, hα_eq⟩ := hzero
    rw [sub_eq_zero, casimirPolynomial_eq_iff] at hα_eq
    rcases hα_eq with rfl | rfl
    · exact (hs s hα_in).1 rfl
    · exact (hs α hα_in).2 rfl
  refine ⟨hne, ?_⟩
  rw [iteratedCasimirOp_eisensteinSummand, ← iteratedCasimirPoly_def, inv_mul_cancel_left₀ hne]

/-! ### 3. Hyperoctahedral Capelli Symbols and Howe Infinitesimal Character Matching -/

/-- The shifted Siegel principal-series Weyl vector `λ_n(s)_j = s + (n - 1)/2 - j`
(`\label{def:us-symmetric-capelli-symbol}`). -/
def siegelWeylVec (n : ℕ) (s : ℂ) (j : Fin n) : ℂ := s + ((n : ℂ) - 1) / 2 - (j : ℂ)

/-- The unitary Harish-Chandra Weyl vector `(ρ_m)_i = (m - 1)/2 - i`
(`\label{def:us-symmetric-capelli-symbol}`). -/
def unitaryWeylVec (m : ℕ) (i : Fin m) : ℂ := ((m : ℂ) - 1) / 2 - (i : ℂ)

/-- The Kudla–Rallis Siegel–Weil evaluation point `s₀(m, n) = (m - n) / 2`
(`\label{def:us-symmetric-capelli-symbol}`). -/
def weilPoint (m n : ℕ) : ℂ := ((m : ℂ) - (n : ℂ)) / 2

/-- A hyperoctahedral Weyl-invariant (`S_n ⋉ {±1}^n`-invariant) Harish-Chandra symbol on
`Fin n → ℂ` (`\label{def:us-symmetric-capelli-symbol}`). -/
structure SymmetricCapelliSymbol (n : ℕ) where
  /-- Underlying complex-valued symbol function on `𝔞_ℂ^* = (Fin n → ℂ)`. -/
  toFun : (Fin n → ℂ) → ℂ
  /-- Invariance under coordinate permutations `σ ∈ S_n`. -/
  perm_invariant' : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℂ), toFun (v ∘ σ) = toFun v
  /-- Invariance under single-coordinate sign flips `v_j ↦ -v_j`. -/
  sign_invariant' : ∀ (j : Fin n) (v : Fin n → ℂ),
    toFun (Function.update v j (-v j)) = toFun v

namespace SymmetricCapelliSymbol

instance (n : ℕ) : FunLike (SymmetricCapelliSymbol n) (Fin n → ℂ) ℂ where
  coe := toFun
  coe_injective P Q h := by
    cases P
    cases Q
    congr

@[ext] theorem ext {n : ℕ} {P Q : SymmetricCapelliSymbol n}
    (h : ∀ v : Fin n → ℂ, P v = Q v) : P = Q := DFunLike.ext P Q h

@[simp] theorem coe_mk (n : ℕ) (f : (Fin n → ℂ) → ℂ) (hp hs) :
    ((⟨f, hp, hs⟩ : SymmetricCapelliSymbol n) : (Fin n → ℂ) → ℂ) = f := rfl

theorem perm_invariant {n : ℕ} (P : SymmetricCapelliSymbol n)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → ℂ) : P (v ∘ σ) = P v := P.perm_invariant' σ v

theorem sign_invariant {n : ℕ} (P : SymmetricCapelliSymbol n) (j : Fin n) (v : Fin n → ℂ) :
    P (Function.update v j (-v j)) = P v := P.sign_invariant' j v

private lemma neg_coords_on_invariant {n : ℕ} (P : SymmetricCapelliSymbol n)
    (S : Finset (Fin n)) (v : Fin n → ℂ) :
    P (fun i ↦ if i ∈ S then -v i else v i) = P v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    have hupd : (fun i ↦ if i ∈ insert j T then -v i else v i) =
        Function.update (fun i ↦ if i ∈ T then -v i else v i) j
          (-(if j ∈ T then -v j else v j)) := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp [hj]
      · simp [hi]
    rw [hupd, P.sign_invariant j, ih]

/-- Global negation invariance `P(-v) = P(v)`. -/
@[simp] theorem map_neg_vec {n : ℕ} (P : SymmetricCapelliSymbol n) (v : Fin n → ℂ) :
    P (-v) = P v := by simpa [Pi.neg_def] using neg_coords_on_invariant P Finset.univ v

instance (n : ℕ) : Zero (SymmetricCapelliSymbol n) := ⟨⟨0, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

instance (n : ℕ) : One (SymmetricCapelliSymbol n) := ⟨⟨1, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

instance (n : ℕ) : NatCast (SymmetricCapelliSymbol n) :=
  ⟨fun m ↦ ⟨fun _ ↦ (m : ℂ), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

instance (n : ℕ) : IntCast (SymmetricCapelliSymbol n) :=
  ⟨fun m ↦ ⟨fun _ ↦ (m : ℂ), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

instance (n : ℕ) : Add (SymmetricCapelliSymbol n) :=
  ⟨fun P Q ↦ ⟨⇑P + ⇑Q,
    fun σ v ↦ congrArg₂ (· + ·) (P.perm_invariant σ v) (Q.perm_invariant σ v),
    fun j v ↦ congrArg₂ (· + ·) (P.sign_invariant j v) (Q.sign_invariant j v)⟩⟩

instance (n : ℕ) : Neg (SymmetricCapelliSymbol n) :=
  ⟨fun P ↦ ⟨-⇑P, fun σ v ↦ congrArg Neg.neg (P.perm_invariant σ v),
    fun j v ↦ congrArg Neg.neg (P.sign_invariant j v)⟩⟩

instance (n : ℕ) : Sub (SymmetricCapelliSymbol n) :=
  ⟨fun P Q ↦ ⟨⇑P - ⇑Q,
    fun σ v ↦ congrArg₂ (· - ·) (P.perm_invariant σ v) (Q.perm_invariant σ v),
    fun j v ↦ congrArg₂ (· - ·) (P.sign_invariant j v) (Q.sign_invariant j v)⟩⟩

instance (n : ℕ) : Mul (SymmetricCapelliSymbol n) :=
  ⟨fun P Q ↦ ⟨⇑P * ⇑Q,
    fun σ v ↦ congrArg₂ (· * ·) (P.perm_invariant σ v) (Q.perm_invariant σ v),
    fun j v ↦ congrArg₂ (· * ·) (P.sign_invariant j v) (Q.sign_invariant j v)⟩⟩

instance (n : ℕ) : SMul ℕ (SymmetricCapelliSymbol n) :=
  ⟨fun k P ↦ ⟨k • ⇑P, fun σ v ↦ congrArg (k • ·) (P.perm_invariant σ v),
    fun j v ↦ congrArg (k • ·) (P.sign_invariant j v)⟩⟩

instance (n : ℕ) : SMul ℤ (SymmetricCapelliSymbol n) :=
  ⟨fun k P ↦ ⟨k • ⇑P, fun σ v ↦ congrArg (k • ·) (P.perm_invariant σ v),
    fun j v ↦ congrArg (k • ·) (P.sign_invariant j v)⟩⟩

instance (n : ℕ) : Pow (SymmetricCapelliSymbol n) ℕ :=
  ⟨fun P k ↦ ⟨(⇑P) ^ k, fun σ v ↦ congrArg (· ^ k) (P.perm_invariant σ v),
    fun j v ↦ congrArg (· ^ k) (P.sign_invariant j v)⟩⟩

instance (n : ℕ) : SMul ℂ (SymmetricCapelliSymbol n) :=
  ⟨fun c P ↦ ⟨c • ⇑P, fun σ v ↦ congrArg (c * ·) (P.perm_invariant σ v),
    fun j v ↦ congrArg (c * ·) (P.sign_invariant j v)⟩⟩

@[simp] theorem zero_apply (n : ℕ) (v : Fin n → ℂ) : (0 : SymmetricCapelliSymbol n) v = 0 := rfl

@[simp] theorem one_apply (n : ℕ) (v : Fin n → ℂ) : (1 : SymmetricCapelliSymbol n) v = 1 := rfl

@[simp] theorem add_apply {n : ℕ} (P Q : SymmetricCapelliSymbol n) (v : Fin n → ℂ) :
    (P + Q) v = P v + Q v := rfl

@[simp] theorem neg_apply {n : ℕ} (P : SymmetricCapelliSymbol n) (v : Fin n → ℂ) :
    (-P) v = -P v := rfl

@[simp] theorem sub_apply {n : ℕ} (P Q : SymmetricCapelliSymbol n) (v : Fin n → ℂ) :
    (P - Q) v = P v - Q v := rfl

@[simp] theorem mul_apply {n : ℕ} (P Q : SymmetricCapelliSymbol n) (v : Fin n → ℂ) :
    (P * Q) v = P v * Q v := rfl

@[simp] theorem pow_apply {n : ℕ} (P : SymmetricCapelliSymbol n) (k : ℕ) (v : Fin n → ℂ) :
    (P ^ k) v = P v ^ k := rfl

@[simp] theorem smul_apply {n : ℕ} (c : ℂ) (P : SymmetricCapelliSymbol n) (v : Fin n → ℂ) :
    (c • P) v = c * P v := rfl

instance (n : ℕ) : CommRing (SymmetricCapelliSymbol n) :=
  DFunLike.coe_injective.commRing _
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

instance (n : ℕ) : Module ℂ (SymmetricCapelliSymbol n) where
  one_smul P := SymmetricCapelliSymbol.ext fun v ↦ one_mul (P v)
  mul_smul a b P := SymmetricCapelliSymbol.ext fun v ↦ mul_assoc a b (P v)
  smul_zero a := SymmetricCapelliSymbol.ext fun _ ↦ mul_zero a
  smul_add a P Q := SymmetricCapelliSymbol.ext fun v ↦ mul_add a (P v) (Q v)
  add_smul a b P := SymmetricCapelliSymbol.ext fun v ↦ add_mul a b (P v)
  zero_smul P := SymmetricCapelliSymbol.ext fun v ↦ zero_mul (P v)

instance (n : ℕ) : Algebra ℂ (SymmetricCapelliSymbol n) :=
  Algebra.ofModule
    (fun c P Q ↦ SymmetricCapelliSymbol.ext fun v ↦ mul_assoc c (P v) (Q v))
    (fun c P Q ↦ SymmetricCapelliSymbol.ext fun v ↦ mul_left_comm (P v) c (Q v))

end SymmetricCapelliSymbol

/-- The Harish-Chandra principal-series evaluation `ℂ`-algebra homomorphism `P ↦ P(λ_n(s))`
(`\label{def:us-symmetric-capelli-symbol}`). -/
def principalSeriesEvalAlgHom (n : ℕ) (s : ℂ) : SymmetricCapelliSymbol n →ₐ[ℂ] ℂ where
  toFun P := P (siegelWeylVec n s)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp

@[simp] theorem principalSeriesEvalAlgHom_apply (n : ℕ) (s : ℂ) (P : SymmetricCapelliSymbol n) :
    principalSeriesEvalAlgHom n s P = P (siegelWeylVec n s) := rfl

/-- The Kudla–Rallis Capelli polynomial
`C_{n, shift}(s) = ∏_{j : Fin n} ((s + (n - 1)/2 - j)^2 - shift^2)`
(`\label{def:us-symmetric-capelli-symbol}`). -/
def capelliMultiplier (n : ℕ) (shift s : ℂ) : ℂ :=
  ∏ j : Fin n, ((s + ((n : ℂ) - 1) / 2 - (j : ℂ)) ^ 2 - shift ^ 2)

/-- The shifted Capelli determinant symbol `v ↦ ∏_{j : Fin n} (v_j^2 - shift^2)`
(`\label{def:us-symmetric-capelli-symbol}`). -/
def capelliSymbol (n : ℕ) (shift : ℂ) : SymmetricCapelliSymbol n where
  toFun v := ∏ j : Fin n, (v j ^ 2 - shift ^ 2)
  perm_invariant' σ v := Equiv.prod_comp σ fun j ↦ v j ^ 2 - shift ^ 2
  sign_invariant' j v := Finset.prod_congr rfl fun i _ ↦ by
    by_cases hi : i = j
    · subst hi
      simp
    · simp [hi]

@[simp] theorem capelliSymbol_apply (n : ℕ) (shift : ℂ) (v : Fin n → ℂ) :
    capelliSymbol n shift v = ∏ j : Fin n, (v j ^ 2 - shift ^ 2) := rfl

/-- The centered quadratic Casimir symbol `v ↦ ∑_j v_j^2 - ∑_j ((ρ_n)_j)^2`
(`\label{def:us-symmetric-capelli-symbol}`). -/
def quadraticCasimirSymbol (n : ℕ) : SymmetricCapelliSymbol n where
  toFun v := (∑ j : Fin n, v j ^ 2) - ∑ j : Fin n, (unitaryWeylVec n j) ^ 2
  perm_invariant' σ v := congrArg (· - _) (Equiv.sum_comp σ fun j ↦ v j ^ 2)
  sign_invariant' j v := congrArg (· - _) <| Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : i = j
    · subst hi
      simp
    · simp [hi]

@[simp] theorem quadraticCasimirSymbol_apply (n : ℕ) (v : Fin n → ℂ) :
    quadraticCasimirSymbol n v =
      (∑ j : Fin n, v j ^ 2) - ∑ j : Fin n, (unitaryWeylVec n j) ^ 2 := rfl

/-- Universal functional-equation symmetry `ev_{n, -s}(P) = ev_{n, s}(P)`
(`\label{thm:us-capelli-symmetry-roots}`). -/
theorem principalSeriesEvalAlgHom_neg (n : ℕ) (s : ℂ) (P : SymmetricCapelliSymbol n) :
    principalSeriesEvalAlgHom n (-s) P = principalSeriesEvalAlgHom n s P := by
  have hvec : siegelWeylVec n (-s) = (-siegelWeylVec n s) ∘ Fin.revPerm := by
    ext j
    have hrev : ((j.rev : ℕ) : ℂ) = (n : ℂ) - 1 - (j.val : ℂ) := by
      rw [Fin.val_rev, Nat.cast_sub j.isLt]
      push_cast
      ring
    simp only [siegelWeylVec, Function.comp_apply, Pi.neg_apply, Fin.revPerm_apply]
    rw [hrev]
    ring
  rw [principalSeriesEvalAlgHom_apply, principalSeriesEvalAlgHom_apply, hvec,
    P.perm_invariant Fin.revPerm, P.map_neg_vec]

/-- Principal-series evaluation of `capelliSymbol n shift` equals `capelliMultiplier n shift s`
(`\label{thm:us-capelli-symmetry-roots}`). -/
theorem principalSeriesEvalAlgHom_capelliSymbol (n : ℕ) (shift s : ℂ) :
    principalSeriesEvalAlgHom n s (capelliSymbol n shift) = capelliMultiplier n shift s := rfl

private lemma sum_unitaryWeylVec_eq_zero (n : ℕ) : ∑ j : Fin n, unitaryWeylVec n j = 0 := by
  have hrev : ∑ j : Fin n, unitaryWeylVec n j = ∑ j : Fin n, unitaryWeylVec n (Fin.revPerm j) :=
    (Equiv.sum_comp Fin.revPerm (unitaryWeylVec n)).symm
  have hsum_zero : (∑ j : Fin n, unitaryWeylVec n j) +
      (∑ j : Fin n, unitaryWeylVec n (Fin.revPerm j)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hrc : ((j.rev : ℕ) : ℂ) = (n : ℂ) - 1 - (j.val : ℂ) := by
      rw [Fin.val_rev, Nat.cast_sub j.isLt]
      push_cast
      ring
    simp only [unitaryWeylVec, Fin.revPerm_apply]
    rw [hrc]
    ring
  linear_combination (2 : ℂ)⁻¹ * hsum_zero + (2 : ℂ)⁻¹ * hrev

/-- Principal-series evaluation of `quadraticCasimirSymbol n` equals `n * s^2`
(`\label{thm:us-capelli-symmetry-roots}`). -/
theorem principalSeriesEvalAlgHom_quadraticCasimirSymbol (n : ℕ) (s : ℂ) :
    principalSeriesEvalAlgHom n s (quadraticCasimirSymbol n) = (n : ℂ) * s ^ 2 := by
  rw [principalSeriesEvalAlgHom_apply, quadraticCasimirSymbol_apply, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin n,
      (siegelWeylVec n s j) ^ 2 - (unitaryWeylVec n j) ^ 2 =
        s ^ 2 + 2 * s * unitaryWeylVec n j := fun j ↦ by
    simp only [siegelWeylVec, unitaryWeylVec]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, sum_unitaryWeylVec_eq_zero, mul_zero, add_zero]

/-- Rank-`1` specialization `capelliMultiplier 1 ((ℓ - 1)/2) s = casimirPolynomial ℓ s`
(`\label{thm:us-capelli-symmetry-roots}`). -/
theorem capelliMultiplier_one_eq_casimirPolynomial (ℓ : ℤ) (s : ℂ) :
    capelliMultiplier 1 (((ℓ : ℂ) - 1) / 2) s = casimirPolynomial ℓ s := by
  rw [capelliMultiplier, Fin.prod_univ_one, casimirPolynomial_def]
  simp

/-- Functional-equation symmetry `C_{n, shift}(-s) = C_{n, shift}(s)`
(`\label{thm:us-capelli-symmetry-roots}`). -/
@[simp] theorem capelliMultiplier_neg (n : ℕ) (shift s : ℂ) :
    capelliMultiplier n shift (-s) = capelliMultiplier n shift s := by
  rw [← principalSeriesEvalAlgHom_capelliSymbol, principalSeriesEvalAlgHom_neg,
    principalSeriesEvalAlgHom_capelliSymbol]

/-- Explicit linear-pair factorization of `capelliMultiplier`
(`\label{thm:us-capelli-symmetry-roots}`). -/
theorem capelliMultiplier_eq_prod_linear_pairs (n : ℕ) (shift s : ℂ) :
    capelliMultiplier n shift s =
      ∏ j : Fin n,
        (s + ((n : ℂ) - 1) / 2 - (j : ℂ) - shift) *
          (s + ((n : ℂ) - 1) / 2 - (j : ℂ) + shift) :=
  Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Exact root characterization of `capelliMultiplier n shift`
(`\label{thm:us-capelli-symmetry-roots}`). -/
theorem capelliMultiplier_eq_zero_iff (n : ℕ) (shift s : ℂ) :
    capelliMultiplier n shift s = 0 ↔
      ∃ j : Fin n,
        s = -(((n : ℂ) - 1) / 2 - (j : ℂ)) + shift ∨
          s = -(((n : ℂ) - 1) / 2 - (j : ℂ)) - shift := by
  rw [capelliMultiplier_eq_prod_linear_pairs, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    rcases mul_eq_zero.mp hj with h1 | h2
    · exact ⟨j, Or.inl (by linear_combination h1)⟩
    · exact ⟨j, Or.inr (by linear_combination h2)⟩
  · rintro ⟨j, h1 | h2⟩
    · refine ⟨j, Finset.mem_univ j, ?_⟩
      rw [h1]
      ring
    · refine ⟨j, Finset.mem_univ j, ?_⟩
      rw [h2]
      ring

/-- An `S_k`-invariant Harish-Chandra center symbol on `Fin k → ℂ`, modeling `𝒵(𝔤𝔩_k(ℂ))`
(`\label{def:us-howe-inf-char-hom}`). -/
structure UnitaryCenterSymbol (k : ℕ) where
  /-- Underlying complex-valued symbol function on `Fin k → ℂ`. -/
  toFun : (Fin k → ℂ) → ℂ
  /-- Invariance under coordinate permutations `σ ∈ S_k`. -/
  perm_invariant' : ∀ (σ : Equiv.Perm (Fin k)) (X : Fin k → ℂ), toFun (X ∘ σ) = toFun X

namespace UnitaryCenterSymbol

instance (k : ℕ) : FunLike (UnitaryCenterSymbol k) (Fin k → ℂ) ℂ where
  coe := toFun
  coe_injective Z W h := by
    cases Z
    cases W
    congr

@[ext] theorem ext {k : ℕ} {Z W : UnitaryCenterSymbol k}
    (h : ∀ X : Fin k → ℂ, Z X = W X) : Z = W := DFunLike.ext Z W h

@[simp] theorem coe_mk (k : ℕ) (f : (Fin k → ℂ) → ℂ) (hp) :
    ((⟨f, hp⟩ : UnitaryCenterSymbol k) : (Fin k → ℂ) → ℂ) = f := rfl

theorem perm_invariant {k : ℕ} (Z : UnitaryCenterSymbol k)
    (σ : Equiv.Perm (Fin k)) (X : Fin k → ℂ) : Z (X ∘ σ) = Z X := Z.perm_invariant' σ X

instance (k : ℕ) : Zero (UnitaryCenterSymbol k) := ⟨⟨0, fun _ _ ↦ rfl⟩⟩

instance (k : ℕ) : One (UnitaryCenterSymbol k) := ⟨⟨1, fun _ _ ↦ rfl⟩⟩

instance (k : ℕ) : NatCast (UnitaryCenterSymbol k) := ⟨fun m ↦ ⟨fun _ ↦ (m : ℂ), fun _ _ ↦ rfl⟩⟩

instance (k : ℕ) : IntCast (UnitaryCenterSymbol k) := ⟨fun m ↦ ⟨fun _ ↦ (m : ℂ), fun _ _ ↦ rfl⟩⟩

instance (k : ℕ) : Add (UnitaryCenterSymbol k) :=
  ⟨fun Z W ↦ ⟨⇑Z + ⇑W, fun σ X ↦ congrArg₂ (· + ·) (Z.perm_invariant σ X) (W.perm_invariant σ X)⟩⟩

instance (k : ℕ) : Neg (UnitaryCenterSymbol k) :=
  ⟨fun Z ↦ ⟨-⇑Z, fun σ X ↦ congrArg Neg.neg (Z.perm_invariant σ X)⟩⟩

instance (k : ℕ) : Sub (UnitaryCenterSymbol k) :=
  ⟨fun Z W ↦ ⟨⇑Z - ⇑W, fun σ X ↦ congrArg₂ (· - ·) (Z.perm_invariant σ X) (W.perm_invariant σ X)⟩⟩

instance (k : ℕ) : Mul (UnitaryCenterSymbol k) :=
  ⟨fun Z W ↦ ⟨⇑Z * ⇑W, fun σ X ↦ congrArg₂ (· * ·) (Z.perm_invariant σ X) (W.perm_invariant σ X)⟩⟩

instance (k : ℕ) : SMul ℕ (UnitaryCenterSymbol k) :=
  ⟨fun r Z ↦ ⟨r • ⇑Z, fun σ X ↦ congrArg (r • ·) (Z.perm_invariant σ X)⟩⟩

instance (k : ℕ) : SMul ℤ (UnitaryCenterSymbol k) :=
  ⟨fun r Z ↦ ⟨r • ⇑Z, fun σ X ↦ congrArg (r • ·) (Z.perm_invariant σ X)⟩⟩

instance (k : ℕ) : Pow (UnitaryCenterSymbol k) ℕ :=
  ⟨fun Z r ↦ ⟨(⇑Z) ^ r, fun σ X ↦ congrArg (· ^ r) (Z.perm_invariant σ X)⟩⟩

instance (k : ℕ) : SMul ℂ (UnitaryCenterSymbol k) :=
  ⟨fun c Z ↦ ⟨c • ⇑Z, fun σ X ↦ congrArg (c * ·) (Z.perm_invariant σ X)⟩⟩

@[simp] theorem zero_apply (k : ℕ) (X : Fin k → ℂ) : (0 : UnitaryCenterSymbol k) X = 0 := rfl

@[simp] theorem one_apply (k : ℕ) (X : Fin k → ℂ) : (1 : UnitaryCenterSymbol k) X = 1 := rfl

@[simp] theorem add_apply {k : ℕ} (Z W : UnitaryCenterSymbol k) (X : Fin k → ℂ) :
    (Z + W) X = Z X + W X := rfl

@[simp] theorem mul_apply {k : ℕ} (Z W : UnitaryCenterSymbol k) (X : Fin k → ℂ) :
    (Z * W) X = Z X * W X := rfl

@[simp] theorem smul_apply {k : ℕ} (c : ℂ) (Z : UnitaryCenterSymbol k) (X : Fin k → ℂ) :
    (c • Z) X = c * Z X := rfl

instance (k : ℕ) : CommRing (UnitaryCenterSymbol k) :=
  DFunLike.coe_injective.commRing _
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

instance (k : ℕ) : Module ℂ (UnitaryCenterSymbol k) where
  one_smul Z := UnitaryCenterSymbol.ext fun X ↦ one_mul (Z X)
  mul_smul a b Z := UnitaryCenterSymbol.ext fun X ↦ mul_assoc a b (Z X)
  smul_zero a := UnitaryCenterSymbol.ext fun _ ↦ mul_zero a
  smul_add a Z W := UnitaryCenterSymbol.ext fun X ↦ mul_add a (Z X) (W X)
  add_smul a b Z := UnitaryCenterSymbol.ext fun X ↦ add_mul a b (Z X)
  zero_smul Z := UnitaryCenterSymbol.ext fun X ↦ zero_mul (Z X)

instance (k : ℕ) : Algebra ℂ (UnitaryCenterSymbol k) :=
  Algebra.ofModule
    (fun c Z W ↦ UnitaryCenterSymbol.ext fun X ↦ mul_assoc c (Z X) (W X))
    (fun c Z W ↦ UnitaryCenterSymbol.ext fun X ↦ mul_left_comm (Z X) c (W X))

end UnitaryCenterSymbol

/-- The Siegel symmetric-pair parameter embedding `ι_n : ℂ^n → ℂ^{2n}` sending `v` to `(v, -v)`
(`\label{def:us-howe-inf-char-hom}`). -/
def siegelFullParam (n : ℕ) (v : Fin n → ℂ) (a : Fin (2 * n)) : ℂ :=
  if ha : a.val < n then v ⟨a.val, ha⟩ else -v ⟨a.val - n, by omega⟩

private def liftPermDouble {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) where
  toFun a :=
    if ha : a.val < n then ⟨(σ ⟨a.val, ha⟩).val, by omega⟩
    else ⟨n + (σ ⟨a.val - n, by omega⟩).val, by
      have hlt := (σ ⟨a.val - n, by omega⟩).isLt
      omega⟩
  invFun a :=
    if ha : a.val < n then ⟨(σ.symm ⟨a.val, ha⟩).val, by omega⟩
    else ⟨n + (σ.symm ⟨a.val - n, by omega⟩).val, by
      have hlt := (σ.symm ⟨a.val - n, by omega⟩).isLt
      omega⟩
  left_inv a := by
    apply Fin.ext
    by_cases ha : a.val < n
    · have hlt := (σ ⟨a.val, ha⟩).isLt
      simp [ha, hlt]
    · have hge : ¬ (n + (σ ⟨a.val - n, by omega⟩).val < n) := by omega
      simp only [ha, ↓reduceDIte, hge]
      have hfin : (⟨n + (σ ⟨a.val - n, by omega⟩).val - n, by omega⟩ : Fin n) =
          σ ⟨a.val - n, by omega⟩ := by
        apply Fin.ext
        dsimp only
        omega
      rw [hfin, Equiv.symm_apply_apply]
      dsimp only
      omega
  right_inv a := by
    apply Fin.ext
    by_cases ha : a.val < n
    · have hlt := (σ.symm ⟨a.val, ha⟩).isLt
      simp [ha, hlt]
    · have hge : ¬ (n + (σ.symm ⟨a.val - n, by omega⟩).val < n) := by omega
      simp only [ha, ↓reduceDIte, hge]
      have hfin : (⟨n + (σ.symm ⟨a.val - n, by omega⟩).val - n, by omega⟩ : Fin n) =
          σ.symm ⟨a.val - n, by omega⟩ := by
        apply Fin.ext
        dsimp only
        omega
      rw [hfin, Equiv.apply_symm_apply]
      dsimp only
      omega

private def swapPairPerm {n : ℕ} (j : Fin n) : Equiv.Perm (Fin (2 * n)) :=
  Equiv.swap ⟨j.val, by omega⟩ ⟨n + j.val, by omega⟩

/-- The `ℂ`-algebra restriction homomorphism `res_n : 𝒵_{2n} → 𝒮_n`
(`\label{def:us-howe-inf-char-hom}`). -/
def restrictToSiegelAlgHom (n : ℕ) :
    UnitaryCenterSymbol (2 * n) →ₐ[ℂ] SymmetricCapelliSymbol n where
  toFun Z :=
    { toFun := fun v ↦ Z (siegelFullParam n v)
      perm_invariant' := fun σ v ↦ by
        have hcomp : siegelFullParam n (v ∘ σ) = siegelFullParam n v ∘ liftPermDouble σ := by
          ext a
          by_cases ha : a.val < n
          · have hlt := (σ ⟨a.val, ha⟩).isLt
            simp [siegelFullParam, liftPermDouble, ha, hlt]
          · have hge : ¬ (n + (σ ⟨a.val - n, by omega⟩).val < n) := by omega
            simp only [siegelFullParam, liftPermDouble, Equiv.coe_fn_mk, Function.comp_apply, ha,
              ↓reduceDIte, hge]
            congr 2
            apply Fin.ext
            dsimp only
            omega
        rw [hcomp, Z.perm_invariant]
      sign_invariant' := fun j v ↦ by
        have hcomp : siegelFullParam n (Function.update v j (-v j)) =
            siegelFullParam n v ∘ swapPairPerm j := by
          ext a
          by_cases ha1 : a = ⟨j.val, by omega⟩
          · subst ha1
            have hlt : j.val < n := j.isLt
            have hge : ¬ (n + j.val < n) := by omega
            simp only [siegelFullParam, swapPairPerm, Function.comp_apply, Equiv.swap_apply_left,
              hlt, ↓reduceDIte, hge, Fin.eta, Function.update_self]
            congr 2
            apply Fin.ext
            dsimp only
            omega
          · by_cases ha2 : a = ⟨n + j.val, by omega⟩
            · subst ha2
              simp [siegelFullParam, swapPairPerm]
            · rw [Function.comp_apply, swapPairPerm, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
              by_cases ha : a.val < n
              · have hnej : (⟨a.val, ha⟩ : Fin n) ≠ j := fun h ↦ by
                  subst h
                  exact ha1 (Fin.ext rfl)
                simp [siegelFullParam, ha, hnej]
              · have hnej : (⟨a.val - n, by omega⟩ : Fin n) ≠ j := fun h ↦ by
                  apply ha2
                  apply Fin.ext
                  have hv : (⟨a.val - n, by omega⟩ : Fin n).val = j.val := congrArg Fin.val h
                  dsimp only at hv ⊢
                  omega
                simp [siegelFullParam, ha, hnej]
        rw [hcomp, Z.perm_invariant] }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    ext v
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

@[simp] theorem restrictToSiegelAlgHom_apply (n : ℕ) (Z : UnitaryCenterSymbol (2 * n))
    (v : Fin n → ℂ) : (restrictToSiegelAlgHom n Z) v = Z (siegelFullParam n v) := rfl

/-- Howe's parameter embedding `η_{m, n} : ℂ^m → ℂ^{2n}` (`m ≤ 2n`) padding `μ` by `ρ_{2n - m}`
(`\label{def:us-howe-inf-char-hom}`). -/
def howeEmbedParam (m n : ℕ) (h : m ≤ 2 * n) (μ : Fin m → ℂ) (b : Fin (2 * n)) : ℂ :=
  if hb : b.val < m then μ ⟨b.val, hb⟩ else unitaryWeylVec (2 * n - m) ⟨b.val - m, by omega⟩

private def extendPermPrefix {m k : ℕ} (h : m ≤ k) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin k) where
  toFun b := if hb : b.val < m then ⟨(σ ⟨b.val, hb⟩).val, by omega⟩ else b
  invFun b := if hb : b.val < m then ⟨(σ.symm ⟨b.val, hb⟩).val, by omega⟩ else b
  left_inv b := by
    apply Fin.ext
    by_cases hb : b.val < m
    · simp [hb, (σ ⟨b.val, hb⟩).isLt]
    · simp [hb]
  right_inv b := by
    apply Fin.ext
    by_cases hb : b.val < m
    · simp [hb, (σ.symm ⟨b.val, hb⟩).isLt]
    · simp [hb]

/-- Howe's infinitesimal character `ℂ`-algebra homomorphism `ν_{m, n} : 𝒵_{2n} → 𝒵_m` for
`m ≤ 2n` (`\label{def:us-howe-inf-char-hom}`). -/
def howeInfCharAlgHom (m n : ℕ) (h : m ≤ 2 * n) :
    UnitaryCenterSymbol (2 * n) →ₐ[ℂ] UnitaryCenterSymbol m where
  toFun Z :=
    { toFun := fun μ ↦ Z (howeEmbedParam m n h μ)
      perm_invariant' := fun σ μ ↦ by
        have hcomp : howeEmbedParam m n h (μ ∘ σ) =
            howeEmbedParam m n h μ ∘ extendPermPrefix h σ := by
          ext b
          by_cases hb : b.val < m
          · simp [howeEmbedParam, extendPermPrefix, hb, (σ ⟨b.val, hb⟩).isLt]
          · simp [howeEmbedParam, extendPermPrefix, hb]
        rw [hcomp, Z.perm_invariant] }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    ext μ
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

@[simp] theorem howeInfCharAlgHom_apply (m n : ℕ) (h : m ≤ 2 * n)
    (Z : UnitaryCenterSymbol (2 * n)) (μ : Fin m → ℂ) :
    (howeInfCharAlgHom m n h Z) μ = Z (howeEmbedParam m n h μ) := rfl

/-- The central Capelli generator `X ↦ (-1)^n ∏_{a : Fin (2n)} (X_a - shift)`
(`\label{def:us-howe-inf-char-hom}`). -/
def capelliCenterSymbol (n : ℕ) (shift : ℂ) : UnitaryCenterSymbol (2 * n) where
  toFun X := (-1 : ℂ) ^ n * ∏ a : Fin (2 * n), (X a - shift)
  perm_invariant' σ X := congrArg (_ * ·) (Equiv.prod_comp σ fun a ↦ X a - shift)

@[simp] theorem capelliCenterSymbol_apply (n : ℕ) (shift : ℂ) (X : Fin (2 * n) → ℂ) :
    capelliCenterSymbol n shift X = (-1 : ℂ) ^ n * ∏ a : Fin (2 * n), (X a - shift) := rfl

/-- The quadratic trace symbol `X ↦ ∑_{a : Fin k} X_a^2` (`\label{def:us-howe-inf-char-hom}`). -/
def traceSqCenterSymbol (k : ℕ) : UnitaryCenterSymbol k where
  toFun X := ∑ a : Fin k, X a ^ 2
  perm_invariant' σ X := Equiv.sum_comp σ fun a ↦ X a ^ 2

@[simp] theorem traceSqCenterSymbol_apply (k : ℕ) (X : Fin k → ℂ) :
    traceSqCenterSymbol k X = ∑ a : Fin k, X a ^ 2 := rfl

/-- Coordinate evaluation of `siegelWeylVec n` at `weilPoint m n`
(`\label{thm:us-howe-weil-matching}`). -/
@[simp] theorem siegelWeylVec_weilPoint (m n : ℕ) (j : Fin n) :
    siegelWeylVec n (weilPoint m n) j = ((m : ℂ) - 1) / 2 - (j : ℂ) := by
  simp only [siegelWeylVec, weilPoint]
  ring

private def howeWeylPermLe (m n : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun b :=
    if h1 : b.val < m then b
    else if h2 : b.val < m + n then ⟨2 * n + m - 1 - b.val, by omega⟩
    else ⟨b.val - n, by omega⟩
  invFun a :=
    if h1 : a.val < m then a
    else if h2 : a.val < n then ⟨a.val + n, by omega⟩
    else ⟨2 * n + m - 1 - a.val, by omega⟩
  left_inv b := by
    apply Fin.ext
    by_cases h1 : b.val < m
    · simp [h1]
    · by_cases h2 : b.val < m + n
      · have hg1 : ¬ (2 * n + m - 1 - b.val < m) := by omega
        have hg2 : ¬ (2 * n + m - 1 - b.val < n) := by omega
        simp only [h1, ↓reduceDIte, h2, hg1, hg2]
        omega
      · have hg1 : ¬ (b.val - n < m) := by omega
        have hg2 : b.val - n < n := by omega
        simp only [h1, ↓reduceDIte, h2, hg1, hg2]
        omega
  right_inv a := by
    apply Fin.ext
    by_cases h1 : a.val < m
    · simp [h1]
    · by_cases h2 : a.val < n
      · have hg1 : ¬ (a.val + n < m) := by omega
        have hg2 : ¬ (a.val + n < m + n) := by omega
        simp only [h1, ↓reduceDIte, h2, hg1, hg2]
        omega
      · have hg1 : ¬ (2 * n + m - 1 - a.val < m) := by omega
        have hg2 : 2 * n + m - 1 - a.val < m + n := by omega
        simp only [h1, ↓reduceDIte, h2, hg1, hg2]
        omega

private def howeWeylPermGe {m n : ℕ} (hnm : n ≤ m) (h : m ≤ 2 * n) :
    Equiv.Perm (Fin (2 * n)) where
  toFun b :=
    if h1 : b.val < n then b
    else if h2 : b.val < m then ⟨n + m - 1 - b.val, by omega⟩
    else ⟨2 * n + m - 1 - b.val, by omega⟩
  invFun b :=
    if h1 : b.val < n then b
    else if h2 : b.val < m then ⟨n + m - 1 - b.val, by omega⟩
    else ⟨2 * n + m - 1 - b.val, by omega⟩
  left_inv b := by
    apply Fin.ext
    by_cases h1 : b.val < n
    · simp [h1]
    · by_cases h2 : b.val < m
      · have hg1 : ¬ (n + m - 1 - b.val < n) := by omega
        have hg2 : n + m - 1 - b.val < m := by omega
        simp only [h1, ↓reduceDIte, h2, hg1, hg2]
        omega
      · have hg1 : ¬ (2 * n + m - 1 - b.val < n) := by omega
        have hg2 : ¬ (2 * n + m - 1 - b.val < m) := by omega
        simp only [h1, ↓reduceDIte, h2, hg1, hg2]
        omega
  right_inv b := by
    apply Fin.ext
    by_cases h1 : b.val < n
    · simp [h1]
    · by_cases h2 : b.val < m
      · have hg1 : ¬ (n + m - 1 - b.val < n) := by omega
        have hg2 : n + m - 1 - b.val < m := by omega
        simp only [h1, ↓reduceDIte, h2, hg1, hg2]
        omega
      · have hg1 : ¬ (2 * n + m - 1 - b.val < n) := by omega
        have hg2 : ¬ (2 * n + m - 1 - b.val < m) := by omega
        simp only [h1, ↓reduceDIte, h2, hg1, hg2]
        omega

/-- Explicit `S_{2n}` Weyl-orbit alignment at `weilPoint m n` for `m ≤ 2n`
(`\label{thm:us-howe-weil-matching}`). -/
theorem exists_perm_siegelFullParam_weilPoint (m n : ℕ) (h : m ≤ 2 * n) :
    ∃ σ : Equiv.Perm (Fin (2 * n)),
      siegelFullParam n (siegelWeylVec n (weilPoint m n)) ∘ σ =
        howeEmbedParam m n h (unitaryWeylVec m) := by
  by_cases hmn : m ≤ n
  · refine ⟨howeWeylPermLe m n, ?_⟩
    ext b
    by_cases h1 : b.val < m
    · simp [howeWeylPermLe, siegelFullParam, howeEmbedParam, unitaryWeylVec, h1,
        lt_of_lt_of_le h1 hmn]
    · by_cases h2 : b.val < m + n
      · have hg : ¬ (2 * n + m - 1 - b.val < n) := by omega
        simp only [Function.comp_apply, howeWeylPermLe, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2,
          siegelFullParam, hg, siegelWeylVec_weilPoint, howeEmbedParam, unitaryWeylVec]
        have hsub1 : ((2 * n + m - 1 - b.val - n : ℕ) : ℂ) =
            (n : ℂ) + (m : ℂ) - 1 - (b.val : ℂ) := by
          rw [show 2 * n + m - 1 - b.val - n = n + m - 1 - b.val by omega,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [hsub1, Nat.cast_sub h, Nat.cast_sub (by omega)]
        push_cast
        ring
      · have hg : b.val - n < n := by omega
        simp only [Function.comp_apply, howeWeylPermLe, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2,
          siegelFullParam, hg, siegelWeylVec_weilPoint, howeEmbedParam, unitaryWeylVec]
        rw [Nat.cast_sub (by omega), Nat.cast_sub h, Nat.cast_sub (by omega)]
        push_cast
        ring
  · have hnm : n ≤ m := by omega
    refine ⟨howeWeylPermGe hnm h, ?_⟩
    ext b
    by_cases h1 : b.val < n
    · simp [howeWeylPermGe, siegelFullParam, howeEmbedParam, unitaryWeylVec, h1,
        lt_of_lt_of_le h1 hnm]
    · by_cases h2 : b.val < m
      · have hg : ¬ (n + m - 1 - b.val < n) := by omega
        simp only [Function.comp_apply, howeWeylPermGe, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2,
          siegelFullParam, hg, siegelWeylVec_weilPoint, howeEmbedParam, unitaryWeylVec]
        have hsub1 : ((n + m - 1 - b.val - n : ℕ) : ℂ) = (m : ℂ) - 1 - (b.val : ℂ) := by
          rw [show n + m - 1 - b.val - n = m - 1 - b.val by omega,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [hsub1]
        ring
      · have hg : ¬ (2 * n + m - 1 - b.val < n) := by omega
        simp only [Function.comp_apply, howeWeylPermGe, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2,
          siegelFullParam, hg, siegelWeylVec_weilPoint, howeEmbedParam, unitaryWeylVec]
        have hsub1 : ((2 * n + m - 1 - b.val - n : ℕ) : ℂ) =
            (n : ℂ) + (m : ℂ) - 1 - (b.val : ℂ) := by
          rw [show 2 * n + m - 1 - b.val - n = n + m - 1 - b.val by omega,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [hsub1, Nat.cast_sub h, Nat.cast_sub (by omega)]
        push_cast
        ring

/-- Universal Howe infinitesimal character matching at `weilPoint m n` for `m ≤ 2n`
(`\label{thm:us-howe-weil-matching}`). -/
theorem howeInfCharAlgHom_apply_unitaryWeylVec (m n : ℕ) (h : m ≤ 2 * n)
    (Z : UnitaryCenterSymbol (2 * n)) :
    principalSeriesEvalAlgHom n (weilPoint m n) (restrictToSiegelAlgHom n Z) =
      (howeInfCharAlgHom m n h Z) (unitaryWeylVec m) := by
  obtain ⟨σ, hσ⟩ := exists_perm_siegelFullParam_weilPoint m n h
  rw [principalSeriesEvalAlgHom_apply, restrictToSiegelAlgHom_apply, howeInfCharAlgHom_apply,
    ← hσ, Z.perm_invariant]

private def fin_two_mul_equiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  (finSumFinEquiv (m := n) (n := n)).trans (finCongr (by omega))

private def fin_split_equiv {m k : ℕ} (h : m ≤ k) : Fin m ⊕ Fin (k - m) ≃ Fin k :=
  (finSumFinEquiv (m := m) (n := k - m)).trans (finCongr (by omega))

/-- Restricting `capelliCenterSymbol n shift` to the Siegel Levi yields `capelliSymbol n shift`
(`\label{thm:us-howe-weil-matching}`). -/
@[simp] theorem restrictToSiegelAlgHom_capelliCenterSymbol (n : ℕ) (shift : ℂ) :
    restrictToSiegelAlgHom n (capelliCenterSymbol n shift) = capelliSymbol n shift := by
  ext v
  rw [restrictToSiegelAlgHom_apply, capelliCenterSymbol_apply, capelliSymbol_apply,
    ← Equiv.prod_comp (fin_two_mul_equiv n) fun a ↦ siegelFullParam n v a - shift,
    Fintype.prod_sum_type]
  have hleft : (∏ j : Fin n, (siegelFullParam n v (fin_two_mul_equiv n (Sum.inl j)) - shift)) =
      ∏ j : Fin n, (v j - shift) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [fin_two_mul_equiv, siegelFullParam, j.isLt]
  have hright : (∏ j : Fin n, (siegelFullParam n v (fin_two_mul_equiv n (Sum.inr j)) - shift)) =
      ∏ j : Fin n, (-v j - shift) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : ¬ (n + j.val < n) := by omega
    simp only [fin_two_mul_equiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
      Fin.val_cast, Fin.val_natAdd, siegelFullParam, hj, ↓reduceDIte]
    congr 3
    apply Fin.ext
    dsimp only
    omega
  rw [hleft, hright, ← Finset.prod_mul_distrib]
  have hpair : (∏ j : Fin n, (v j - shift) * (-v j - shift)) =
      (-1 : ℂ) ^ n * ∏ j : Fin n, (v j ^ 2 - shift ^ 2) := by
    simp_rw [show ∀ j : Fin n, (v j - shift) * (-v j - shift) = (-1 : ℂ) * (v j ^ 2 - shift ^ 2)
      from fun _ ↦ by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpair, ← mul_assoc, ← mul_pow]
  norm_num

/-- Explicit factorization of `capelliMultiplier n shift (weilPoint m n)` for `m ≤ 2n`
(`\label{thm:us-howe-weil-matching}`). -/
theorem capelliMultiplier_weilPoint_eq (m n : ℕ) (h : m ≤ 2 * n) (shift : ℂ) :
    capelliMultiplier n shift (weilPoint m n) =
      (-1 : ℂ) ^ n * (∏ i : Fin m, (unitaryWeylVec m i - shift)) *
        (∏ r : Fin (2 * n - m), (unitaryWeylVec (2 * n - m) r - shift)) := by
  rw [← principalSeriesEvalAlgHom_capelliSymbol, ← restrictToSiegelAlgHom_capelliCenterSymbol,
    howeInfCharAlgHom_apply_unitaryWeylVec m n h, howeInfCharAlgHom_apply,
    capelliCenterSymbol_apply, ← Equiv.prod_comp (fin_split_equiv h)
      fun b ↦ howeEmbedParam m n h (unitaryWeylVec m) b - shift, Fintype.prod_sum_type]
  have h1 : (∏ i : Fin m,
      (howeEmbedParam m n h (unitaryWeylVec m) (fin_split_equiv h (Sum.inl i)) - shift)) =
      ∏ i : Fin m, (unitaryWeylVec m i - shift) :=
    Finset.prod_congr rfl fun i _ ↦ by simp [fin_split_equiv, howeEmbedParam, i.isLt]
  have h2 : (∏ r : Fin (2 * n - m),
      (howeEmbedParam m n h (unitaryWeylVec m) (fin_split_equiv h (Sum.inr r)) - shift)) =
      ∏ r : Fin (2 * n - m), (unitaryWeylVec (2 * n - m) r - shift) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hr : ¬ (m + r.val < m) := by omega
    simp only [fin_split_equiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
      Fin.val_cast, Fin.val_natAdd, howeEmbedParam, hr, ↓reduceDIte]
    congr 2
    apply Fin.ext
    dsimp only
    omega
  rw [h1, h2, mul_assoc]

/-- Boundary vanishing `C_{n, (m - 1)/2}(s₀(m, n)) = 0` for `n ≥ 1`
(`\label{thm:us-howe-weil-matching}`). -/
@[simp] theorem capelliMultiplier_weilPoint_top_eq_zero (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    capelliMultiplier n (((m : ℂ) - 1) / 2) (weilPoint m n) = 0 := by
  rw [capelliMultiplier_eq_zero_iff]
  refine ⟨⟨0, hn⟩, Or.inl ?_⟩
  simp only [weilPoint, Nat.cast_zero]
  ring

/-! ### 4. Concrete Evaluations at `i ∈ ℍ` and Partner-Annihilation Sharpness -/

/-- Evaluation of `eisensteinSummand ℓ s` at `1 : SL(2, ℤ)` and `UpperHalfPlane.I`
(`\label{prop:us-casimir-witnesses}`). -/
theorem eisensteinSummand_one_at_I (ℓ : ℤ) (s : ℂ) :
    eisensteinSummand ℓ s (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ)))
      UpperHalfPlane.I = 1 := by
  rw [map_one, eisensteinSummand_def, one_smul, UpperHalfPlane.I_im, ofReal_one, one_cpow, one_mul]
  have hden : UpperHalfPlane.denom ((1 : SL(2, ℝ)) : GL (Fin 2) ℝ) UpperHalfPlane.I = 1 := by
    change ((1 : SL(2, ℝ)) 1 0 : ℂ) * I + ((1 : SL(2, ℝ)) 1 1 : ℂ) = 1
    simp
  rw [hden, _root_.one_zpow]

/-- Concrete evaluations of `weightCasimirOp 0` at `s = 1/2` and `s = 3/2` at `UpperHalfPlane.I`
(`\label{prop:us-casimir-witnesses}`). -/
theorem weightCasimirOp_witness_weight_zero :
    weightCasimirOp 0 (eisensteinSummand 0 (1 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ)))) UpperHalfPlane.I = 0 ∧
      weightCasimirOp 0 (eisensteinSummand 0 (3 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ))))
        UpperHalfPlane.I = 2 := by
  rw [weightCasimirOp_eisensteinSummand, weightCasimirOp_eisensteinSummand,
    eisensteinSummand_one_at_I, eisensteinSummand_one_at_I, casimirPolynomial_def,
    casimirPolynomial_def]
  norm_num

/-- Concrete evaluations of `weightCasimirOp 2` at `s = 1/2` and `s = 5/2` at `UpperHalfPlane.I`
(`\label{prop:us-casimir-witnesses}`). -/
theorem weightCasimirOp_witness_weight_two :
    weightCasimirOp 2 (eisensteinSummand 2 (1 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ)))) UpperHalfPlane.I = 0 ∧
      weightCasimirOp 2 (eisensteinSummand 2 (5 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ))))
        UpperHalfPlane.I = 6 := by
  rw [weightCasimirOp_eisensteinSummand, weightCasimirOp_eisensteinSummand,
    eisensteinSummand_one_at_I, eisensteinSummand_one_at_I, casimirPolynomial_def,
    casimirPolynomial_def]
  norm_num

/-- Concrete evaluations of `shiftedCasimirOp 0 (3/2)` at `UpperHalfPlane.I`
(`\label{prop:us-casimir-witnesses}`). -/
theorem shiftedCasimirOp_witness_weight_zero :
    shiftedCasimirOp 0 (3 / 2 : ℂ) (eisensteinSummand 0 (3 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ)))) UpperHalfPlane.I = 0 ∧
      shiftedCasimirOp 0 (3 / 2 : ℂ) (eisensteinSummand 0 (5 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ))))
        UpperHalfPlane.I = 4 := by
  rw [shiftedCasimirOp_eisensteinSummand_factored, shiftedCasimirOp_eisensteinSummand_factored,
    eisensteinSummand_one_at_I, eisensteinSummand_one_at_I]
  norm_num

/-- Concrete evaluations of `shiftedCasimirOp 2 (3/2)` at `UpperHalfPlane.I`
(`\label{prop:us-casimir-witnesses}`). -/
theorem shiftedCasimirOp_witness_weight_two :
    shiftedCasimirOp 2 (3 / 2 : ℂ) (eisensteinSummand 2 (3 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ)))) UpperHalfPlane.I = 0 ∧
      shiftedCasimirOp 2 (3 / 2 : ℂ) (eisensteinSummand 2 (5 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ))))
        UpperHalfPlane.I = 4 := by
  rw [shiftedCasimirOp_eisensteinSummand_factored, shiftedCasimirOp_eisensteinSummand_factored,
    eisensteinSummand_one_at_I, eisensteinSummand_one_at_I]
  norm_num

/-- Concrete two-root evaluations of `iteratedCasimirOp 0 [1/2, 3/2]` at `UpperHalfPlane.I`
(`\label{prop:us-casimir-witnesses}`). -/
theorem iteratedCasimirOp_witness_weight_zero :
    iteratedCasimirOp 0 [(1 / 2 : ℂ), (3 / 2 : ℂ)] (eisensteinSummand 0 (3 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ)))) UpperHalfPlane.I = 0 ∧
      iteratedCasimirOp 0 [(1 / 2 : ℂ), (3 / 2 : ℂ)] (eisensteinSummand 0 (5 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ))))
        UpperHalfPlane.I = 24 := by
  rw [iteratedCasimirOp_eisensteinSummand, iteratedCasimirOp_eisensteinSummand,
    eisensteinSummand_one_at_I, eisensteinSummand_one_at_I]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, casimirPolynomial_def]
  norm_num

/-- Concrete two-root evaluations of `iteratedCasimirOp 2 [1/2, 3/2]` at `UpperHalfPlane.I`
(`\label{prop:us-casimir-witnesses}`). -/
theorem iteratedCasimirOp_witness_weight_two :
    iteratedCasimirOp 2 [(1 / 2 : ℂ), (3 / 2 : ℂ)] (eisensteinSummand 2 (3 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ)))) UpperHalfPlane.I = 0 ∧
      iteratedCasimirOp 2 [(1 / 2 : ℂ), (3 / 2 : ℂ)] (eisensteinSummand 2 (5 / 2 : ℂ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (1 : SL(2, ℤ))))
        UpperHalfPlane.I = 24 := by
  rw [iteratedCasimirOp_eisensteinSummand, iteratedCasimirOp_eisensteinSummand,
    eisensteinSummand_one_at_I, eisensteinSummand_one_at_I]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, casimirPolynomial_def]
  norm_num

/-- Concrete rank-`2` Capelli symbol `𝒞_{2, 1/2} ∈ 𝒮_2` (`\label{prop:us-casimir-witnesses}`). -/
def u22Genus2CapelliSymbol : SymmetricCapelliSymbol 2 := capelliSymbol 2 (1 / 2 : ℂ)

/-- Concrete rank-`2` quadratic Casimir symbol `𝒬_2 ∈ 𝒮_2`
(`\label{prop:us-casimir-witnesses}`). -/
def u22Genus2CasimirSymbol : SymmetricCapelliSymbol 2 := quadraticCasimirSymbol 2

/-- Concrete degree-`2` central Capelli symbol `𝒞̃_{1, 1/2} ∈ 𝒵_2`
(`\label{prop:us-casimir-witnesses}`). -/
def u11Genus1CenterSymbol : UnitaryCenterSymbol 2 := capelliCenterSymbol 1 (1 / 2 : ℂ)

/-- Concrete degree-`2` central trace-square symbol `𝒯_2 ∈ 𝒵_2`
(`\label{prop:us-casimir-witnesses}`). -/
def u11Genus1TraceCenterSymbol : UnitaryCenterSymbol 2 := traceSqCenterSymbol 2

/-- Distinctness of `capelliSymbol 2 (1/2)` and `quadraticCasimirSymbol 2`
(`\label{prop:us-casimir-witnesses}`). -/
theorem capelliSymbol_ne_quadraticCasimirSymbol :
    u22Genus2CapelliSymbol ≠ u22Genus2CasimirSymbol := fun heq ↦ by
  have hev := congrArg (principalSeriesEvalAlgHom 2 (3 / 2 : ℂ)) heq
  rw [u22Genus2CapelliSymbol, u22Genus2CasimirSymbol, principalSeriesEvalAlgHom_capelliSymbol,
    principalSeriesEvalAlgHom_quadraticCasimirSymbol, capelliMultiplier, Fin.prod_univ_two] at hev
  norm_num at hev

/-- Distinctness of `capelliCenterSymbol 1 (1/2)` and `traceSqCenterSymbol 2`
(`\label{prop:us-casimir-witnesses}`). -/
theorem capelliCenterSymbol_ne_traceSqCenterSymbol :
    u11Genus1CenterSymbol ≠ u11Genus1TraceCenterSymbol := fun heq ↦ by
  have hev := congrArg (fun Z : UnitaryCenterSymbol 2 ↦ Z 0) heq
  rw [u11Genus1CenterSymbol, u11Genus1TraceCenterSymbol, capelliCenterSymbol_apply,
    traceSqCenterSymbol_apply, Fin.prod_univ_two, Fin.sum_univ_two] at hev
  norm_num at hev

/-- Kudla–Rallis partner-annihilation sharpness (`\label{prop:us-casimir-witnesses}`). -/
theorem kudlaRallis_partner_annihilation_sharpness :
    eisensteinSummand 1 (1 : ℂ) 1 ≠ eisensteinSummand 1 (-1 : ℂ) 1 ∧
      ∀ roots : List ℂ, (1 : ℂ) ∈ roots →
        iteratedCasimirOp 1 roots (eisensteinSummand 1 (1 : ℂ) 1) = 0 ∧
          iteratedCasimirOp 1 roots (eisensteinSummand 1 (-1 : ℂ) 1) = 0 := by
  refine ⟨fun hfun ↦ ?_, fun roots hmem ↦
    ⟨iteratedCasimirOp_eisensteinSummand_eq_zero_of_mem 1 hmem 1,
      iteratedCasimirOp_eisensteinSummand_eq_zero_of_neg_mem 1 (by simpa using hmem) 1⟩⟩
  let τ₂ : ℍ := ⟨2 * I, by simp⟩
  have hval := congrFun hfun τ₂
  have hden : UpperHalfPlane.denom ((1 : SL(2, ℝ)) : GL (Fin 2) ℝ) τ₂ = 1 := by
    change ((1 : SL(2, ℝ)) 1 0 : ℂ) * (τ₂ : ℂ) + ((1 : SL(2, ℝ)) 1 1 : ℂ) = 1
    simp
  have him : (τ₂.im : ℂ) = 2 := by simp [τ₂]
  rw [eisensteinSummand_def, eisensteinSummand_def, one_smul, hden, _root_.one_zpow, mul_one,
    mul_one, him] at hval
  have hexp1 : (1 : ℂ) + (1 - ((1 : ℤ) : ℂ)) / 2 = 1 := by norm_num
  have hexp2 : (-1 : ℂ) + (1 - ((1 : ℤ) : ℂ)) / 2 = -1 := by norm_num
  rw [hexp1, hexp2, cpow_one, cpow_neg_one] at hval
  norm_num at hval

end UnitaryShimura.CentralCasimir
