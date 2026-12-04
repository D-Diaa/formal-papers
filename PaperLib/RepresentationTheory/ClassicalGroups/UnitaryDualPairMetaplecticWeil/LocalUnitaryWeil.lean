/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.UnitaryDualPair
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.KudlaUnitarySplitting
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.UnitaryWeilAction
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DoubledSpace
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DiagonalLagrangian
public import PaperLib.Analysis.HarmonicAnalysis.LocalField.RankZeroCharacter
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicNorm

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Finite-Field and $3$-adic Realizations of Unitary Rallis Projections and Doubling Seesaws

Concrete local instantiations of the doubled Siegel parabolic Schr\"odinger--Weil action, the
Rallis projection map $\varphi \mapsto (g \mapsto (\omega(g)\varphi)(0))$ into $I((m - n)/2,
\chi_V)$, and the doubling partial Fourier seesaw equivalence over the finite quadratic extension
$\mathbb{F}_9 / \mathbb{F}_3$ and the unramified $3$-adic quadratic extension
$\mathbb{Q}_3(\sqrt{-1}) / \mathbb{Q}_3$, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.UnitaryDualPairWeil.stdHermitianForm`, `skewDeltaForm`: standard Hermitian form
  $I_n$ and skew-Hermitian form $\delta I_1$.
* `PaperLib.UnitaryDualPairWeil.fin3AddChar`: nontrivial unitary additive character
  $\psi : \mathbb{F}_3 \to \mathbb{C}^\times$ sending $1 \mapsto (-1 + i\sqrt{3})/2$.
* `PaperLib.UnitaryDualPairWeil.fin9Order4Char`: nontrivial parity-$2$ (base-trivial) character
  $\mathbb{F}_9^\times \to \mathbb{C}^\times$ of order $4$ sending $1 + \delta \mapsto i$.
* `PaperLib.UnitaryDualPairWeil.padic3ExtAbs`: normalized $3$-adic absolute value
  $z \mapsto |N_{E/\mathbb{Q}_3}(z)|_3$ on $\mathbb{Q}_3(\sqrt{-1})^\times$.

## Main results

* `PaperLib.UnitaryDualPairWeil.skewDeltaForm_props`,
  `doubledSiegelParabolicRallis_levi_nontrivial`: generic Siegel parabolic Rallis projection
  nonvanishing, equivariance, $U(V)$-invariance, and nontrivial Levi scaling.
* `PaperLib.UnitaryDualPairWeil.fin3AddChar_one_ne_one`, `star_fin3AddChar`,
  `isSplittingChar_fin9Order4Char`: finite-field character properties.
* `PaperLib.UnitaryDualPairWeil.rallisProjection_equivariant_finField_u1_u1`,
  `rallisProjection_equivariant_finField_u2_u1`, `doublingSeesaw_finField_u1_u1`: full concrete
  finite-field $\mathbb{F}_9 / \mathbb{F}_3$ Rallis projection equivariance, $U(V)$-invariance,
  nonvanishing, nontrivial Levi scaling (`-1` and `i`), and doubling seesaw verifications.
* `PaperLib.UnitaryDualPairWeil.padic3ExtAbs_algebraMap`, `padic3ExtAbs_three`,
  `rallisProjection_equivariant_padic3_u1_u1`, `rallisProjection_equivariant_padic3_u2_u1`: full
  concrete $3$-adic $\mathbb{Q}_3(\sqrt{-1}) / \mathbb{Q}_3$ modulus and Rallis projection
  equivariance, $U(V)$-invariance, nonvanishing, and nontrivial Levi scaling (`-1/3` and `1/9`)
  with the canonical rank-zero additive character `LocalFieldAnalysis.padicStdAddChar 3`.

## References

* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994),
  361–401; S. S. Kudla, S. Rallis, Ann. of Math. (2) 140 (1994), 1–80.
* A. Ichino, Math. Z. 247 (2004), 241–277; W. T. Gan, Y. Qiu, S. Takeda, Invent. Math. 198
  (2014), 739–831.
-/

public section

namespace PaperLib

open PaperLib
open scoped TensorProduct

namespace UnitaryDualPairWeil

/-! ### 1. Standard Forms and Parametric Siegel Parabolic Rallis Instantiation -/

section ConcreteHelpers

private def negLinEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    M ≃ₗ[R] M where
  toFun v := -v
  invFun v := -v
  map_add' := neg_add
  map_smul' c v := by simp
  left_inv := neg_neg
  right_inv := neg_neg

private def smulLinEquiv {E : Type*} [Field E] (c : Eˣ) :
    (Fin 1 → E) ≃ₗ[E] (Fin 1 → E) where
  toFun v := (c : E) • v
  invFun v := ((c⁻¹ : Eˣ) : E) • v
  map_add' := smul_add (c : E)
  map_smul' a v := smul_comm (c : E) a v
  left_inv v := by simp [smul_smul]
  right_inv v := by simp [smul_smul]

private lemma det_smul_fin1 {E : Type*} [Field E] (c : Eˣ) :
    LinearEquiv.det (smulLinEquiv c) = c := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  rw [show (smulLinEquiv c : (Fin 1 → E) →ₗ[E] (Fin 1 → E)) = (c : E) • LinearMap.id by ext; rfl,
    LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun, pow_one]

/-- Standard Hermitian form `I_n` on `Fin n → E`. -/
def stdHermitianForm (E : Type*) [CommRing E] [StarRing E] (n : ℕ) :
    (Fin n → E) →ₗ⋆[E] (Fin n → E) →ₗ[E] E :=
  DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin n) (Fin n) E)

/-- Standard skew-Hermitian rank-`1` form `δ · I_1` on `Fin 1 → E`. -/
def skewDeltaForm {F E : Type*} [CommRing F] [CommRing E] [Algebra F E] [StarRing E]
    (Q : QuadraticStarExtension F E) :
    (Fin 1 → E) →ₗ⋆[E] (Fin 1 → E) →ₗ[E] E :=
  DoubledUnitary.matrixSesqForm (starRingEnd E) (Q.delta • (1 : Matrix (Fin 1) (Fin 1) E))

private def negUnitaryIsometry {E : Type*} [Field E] [StarRing E] (n : ℕ) :
    (stdHermitianForm E n).unitaryIsometrySubgroup :=
  ⟨negLinEquiv E (Fin n → E), fun u v ↦ by
    change stdHermitianForm E n (-u) (-v) = stdHermitianForm E n u v
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]⟩

private lemma negUnitaryIsometry_ne_one {E : Type*} [Field E] [StarRing E]
    (h2 : (2 : E) ≠ 0) {n : ℕ} (hn : 0 < n) :
    negUnitaryIsometry (E := E) n ≠ 1 := by
  intro h
  have h0 := congrArg
    (fun g : (stdHermitianForm E n).unitaryIsometrySubgroup ↦
      (g.1 (fun _ : Fin n ↦ (1 : E))) ⟨0, hn⟩) h
  have hval : (-1 : E) = 1 := by
    simpa [negUnitaryIsometry, negLinEquiv] using h0
  exact h2 (by linear_combination -hval)

/-- `skewDeltaForm Q` is skew-Hermitian and nondegenerate. -/
theorem skewDeltaForm_props {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
    (Q : QuadraticStarExtension F E) :
    (∀ x y : Fin 1 → E, star (skewDeltaForm Q x y) = (-1 : E) * skewDeltaForm Q y x) ∧
    (skewDeltaForm Q).Nondegenerate := by
  have hskew : ∀ x y : Fin 1 → E,
      star (skewDeltaForm Q x y) = (-1 : E) * skewDeltaForm Q y x := by
    intro x y
    simp only [skewDeltaForm, DoubledUnitary.matrixSesqForm_apply, dotProduct, Matrix.mulVec,
      Fin.sum_univ_one, Function.comp_apply, starRingEnd_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, star_mul', star_star, Q.star_delta]
    ring
  have hunit : IsUnit (Q.delta • (1 : Matrix (Fin 1) (Fin 1) E)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp only [Matrix.det_fin_one, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one]
    exact Q.delta_ne_zero.isUnit
  exact ⟨hskew, (DoubledUnitary.nondegenerate_matrixSesqForm_iff (σ := starRingEnd E) _).mpr hunit⟩

/-- Generic concrete instantiation of the doubled Siegel parabolic Rallis projection for any
finite-dimensional `ε`-Hermitian space `(W, hW)` and sesquilinear space `(V, hV)` at
`s₀ = (m - n)/2`, producing a nonzero Rallis image `φ ≡ 1`, exact Siegel parabolic equivariance,
`U(V)`-invariance, and explicit Levi scaling by `χ_V(det a) · |det a|_E^{m/2}`. -/
theorem doubledSiegelParabolicRallis_levi_nontrivial
    {F E V W : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
    [Invertible (2 : F)] [Invertible (2 : E)]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV : V →ₗ⋆[E] V →ₗ[E] E) {hW : W →ₗ⋆[E] W →ₗ[E] E} (hsep : hW.SeparatingRight) {ε : E}
    (hW_eps : ∀ x y : W, star (hW x y) = ε * hW y x) (hε : star ε * ε = 1)
    (ψ : AddChar F ℂ) (χV : Eˣ →* ℂˣ) (absE : Eˣ →* NNReal) (m n : ℕ)
    (a : W ≃ₗ[E] W) (gV : hV.unitaryIsometrySubgroup)
    (hscale : (χV (LinearEquiv.det a) : ℂ) *
      ((absE (LinearEquiv.det a) : ℝ) : ℂ) ^ ((m : ℂ) / 2) ≠ 1) :
    let p := DoubledUnitary.siegelLeviHom hsep hW_eps hε a
    let φ : V ⊗[E] W → ℂ := fun _ ↦ 1
    let R := doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE m n
    let ωP := doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE m
    R φ ≠ 0 ∧
    R (ωP p φ) = siegelInducedAction _ ⊤ _ p (R φ) ∧
    R (leftWeilAct hV W gV φ) = R φ ∧
    (R (ωP p φ) : DoubledUnitary.siegelParabolic hW hsep → ℂ) 1 =
      ((χV (LinearEquiv.det a) : ℂ) * ((absE (LinearEquiv.det a) : ℝ) : ℂ) ^ ((m : ℂ) / 2)) *
        (R φ : DoubledUnitary.siegelParabolic hW hsep → ℂ) 1 ∧
    (R (ωP p φ) : DoubledUnitary.siegelParabolic hW hsep → ℂ) 1 ≠
      (R φ : DoubledUnitary.siegelParabolic hW hsep → ℂ) 1 := by
  intro p φ R ωP
  have hEq : (R (ωP p φ) : DoubledUnitary.siegelParabolic hW hsep → ℂ) 1 =
      ((χV (LinearEquiv.det a) : ℂ) * ((absE (LinearEquiv.det a) : ℝ) : ℂ) ^ ((m : ℂ) / 2)) *
        (R φ : DoubledUnitary.siegelParabolic hW hsep → ℂ) 1 := by
    dsimp only [R, ωP]
    rw [doubledSiegelParabolicRallis_apply_one, doubledSiegelParabolicRallis_apply_one,
      doubledSiegelParabolicWeil_apply_zero]
    simp only [p, DoubledUnitary.siegelLeviProj_siegelLeviHom]
  refine ⟨doubledSiegelParabolicRallis_ne_zero_of_apply_zero_ne_zero tr hstar hV hsep hW_eps hε
      ψ χV absE m n (by simp [φ]),
    (doubledSiegelParabolicRallis_equivariant_and_invariant tr hstar hV hsep hW_eps hε
      ψ χV absE m n p gV φ).1,
    (doubledSiegelParabolicRallis_equivariant_and_invariant tr hstar hV hsep hW_eps hε
      ψ χV absE m n p gV φ).2, hEq, ?_⟩
  rw [hEq]
  dsimp only [R]
  rw [doubledSiegelParabolicRallis_apply_one]
  simpa [φ] using hscale

/-- Predicate recording a concrete, nonvanishing, `P_S`-equivariant, `U(V)`-invariant Rallis
projection realization with nontrivial `gV ∈ U(V)` and exact Levi scaling factor `lam ≠ 1`. -/
@[expose] def HasNontrivialRallisRealization
    {F E V W : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
    [Invertible (2 : F)] [Invertible (2 : E)]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (ψ : AddChar F ℂ) (χV : Eˣ →* ℂˣ) (absE : Eˣ →* NNReal) (m n : ℕ) (lam : ℂ) : Prop :=
  ∃ (hsep : hW.SeparatingRight) (ε : E)
    (hW_eps : ∀ x y : W, star (hW x y) = ε * hW y x) (hε : star ε * ε = 1)
    (p : DoubledUnitary.siegelParabolic hW hsep) (gV : hV.unitaryIsometrySubgroup)
    (φ : V ⊗[E] W → ℂ),
    gV ≠ 1 ∧
    doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE m n φ ≠ 0 ∧
    doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE m n
      (doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE m p φ) =
      siegelInducedAction _ ⊤ _ p
        (doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE m n φ) ∧
    doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE m n
      (leftWeilAct hV W gV φ) =
      doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE m n φ ∧
    (doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE m n
      (doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE m p φ) :
      DoubledUnitary.siegelParabolic hW hsep → ℂ) 1 =
      lam * (doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE m n φ :
        DoubledUnitary.siegelParabolic hW hsep → ℂ) 1 ∧
    (doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE m n
      (doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE m p φ) :
      DoubledUnitary.siegelParabolic hW hsep → ℂ) 1 ≠
      (doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE m n φ :
        DoubledUnitary.siegelParabolic hW hsep → ℂ) 1

private lemma hasNontrivialRallisRealization_of_levi
    {F E V W : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
    [Invertible (2 : F)] [Invertible (2 : E)]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E) (hsep : hW.SeparatingRight) {ε : E}
    (hW_eps : ∀ x y : W, star (hW x y) = ε * hW y x) (hε : star ε * ε = 1)
    (ψ : AddChar F ℂ) (χV : Eˣ →* ℂˣ) (absE : Eˣ →* NNReal) (m n : ℕ)
    (a : W ≃ₗ[E] W) (gV : hV.unitaryIsometrySubgroup) (hgV : gV ≠ 1) (lam : ℂ)
    (hlam : (χV (LinearEquiv.det a) : ℂ) *
      ((absE (LinearEquiv.det a) : ℝ) : ℂ) ^ ((m : ℂ) / 2) = lam) (hne : lam ≠ 1) :
    HasNontrivialRallisRealization tr hstar hV hW ψ χV absE m n lam := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := doubledSiegelParabolicRallis_levi_nontrivial tr hstar hV hsep
    hW_eps hε ψ χV absE m n a gV (hlam.symm ▸ hne)
  rw [hlam] at h4
  exact ⟨hsep, ε, hW_eps, hε, DoubledUnitary.siegelLeviHom hsep hW_eps hε a, gV, fun _ ↦ 1,
    hgV, h1, h2, h3, h4, h5⟩

private lemma hasNontrivialRallisRealization_std
    {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
    [Invertible (2 : F)] [Invertible (2 : E)]
    (Q : QuadraticStarExtension F E) (ψ : AddChar F ℂ) (χV : Eˣ →* ℂˣ) (absE : Eˣ →* NNReal)
    (m : ℕ) (hm : 0 < m) (c : Eˣ) (lam : ℂ)
    (hlam : (χV c : ℂ) * ((absE c : ℝ) : ℂ) ^ ((m : ℂ) / 2) = lam) (hne : lam ≠ 1) :
    HasNontrivialRallisRealization Q.tr Q.star_algebraMap (stdHermitianForm E m) (skewDeltaForm Q)
      ψ χV absE m 1 lam := by
  obtain ⟨hW_eps, hndW⟩ := skewDeltaForm_props Q
  exact hasNontrivialRallisRealization_of_levi Q.tr Q.star_algebraMap (stdHermitianForm E m)
    (skewDeltaForm Q) hndW.2 hW_eps (by simp) ψ χV absE m 1 (smulLinEquiv c)
    (negUnitaryIsometry (E := E) m) (negUnitaryIsometry_ne_one (Invertible.ne_zero 2) hm) lam
    (by rw [det_smul_fin1, hlam]) hne

end ConcreteHelpers

/-! ### 2. Finite-Field ($\mathbb{F}_9 / \mathbb{F}_3$) Character, Rallis Scaling, and Seesaw -/

section FinFieldRealizations

private noncomputable def fin3Omega : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

private noncomputable def fin3OmegaConj : ℂ := (-1 - Complex.I * Real.sqrt 3) / 2

private lemma fin3Omega_sq : fin3Omega * fin3Omega = fin3OmegaConj := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  unfold fin3Omega fin3OmegaConj
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * h3 + (3 / 4 : ℂ) * Complex.I_sq

private lemma fin3Omega_mul_conj : fin3Omega * fin3OmegaConj = 1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  unfold fin3Omega fin3OmegaConj
  linear_combination -(1 / 4 : ℂ) * Complex.I ^ 2 * h3 - (3 / 4 : ℂ) * Complex.I_sq

private lemma fin3OmegaConj_sq : fin3OmegaConj * fin3OmegaConj = fin3Omega := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  unfold fin3Omega fin3OmegaConj
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * h3 + (3 / 4 : ℂ) * Complex.I_sq

private noncomputable def fin3CharFun (a : ZMod 3) : ℂ :=
  match a.val with
  | 0 => 1
  | 1 => fin3Omega
  | _ => fin3OmegaConj

private lemma fin3CharFun_add (a b : ZMod 3) :
    fin3CharFun (a + b) = fin3CharFun a * fin3CharFun b := by
  fin_cases a <;> fin_cases b
  · change (1 : ℂ) = 1 * 1; norm_num
  · change fin3Omega = 1 * fin3Omega; ring
  · change fin3OmegaConj = 1 * fin3OmegaConj; ring
  · change fin3Omega = fin3Omega * 1; ring
  · exact fin3Omega_sq.symm
  · exact fin3Omega_mul_conj.symm
  · change fin3OmegaConj = fin3OmegaConj * 1; ring
  · exact (mul_comm fin3OmegaConj fin3Omega ▸ fin3Omega_mul_conj).symm
  · exact fin3OmegaConj_sq.symm

/-- Explicit nontrivial unitary additive character `ψ : ZMod 3 → ℂˣ` sending `1 ↦ (-1 + i√3)/2`. -/
noncomputable def fin3AddChar : AddChar (ZMod 3) ℂ where
  toFun := fin3CharFun
  map_zero_eq_one' := rfl
  map_add_eq_mul' := fin3CharFun_add

/-- `fin3AddChar 1 ≠ 1`. -/
theorem fin3AddChar_one_ne_one : fin3AddChar (1 : ZMod 3) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  have hval : fin3AddChar (1 : ZMod 3) = fin3Omega := rfl
  rw [hval] at hre
  simp [fin3Omega] at hre
  norm_num at hre

/-- `fin3AddChar` is unitary: `star (fin3AddChar t) = fin3AddChar (-t)`. -/
@[simp] theorem star_fin3AddChar (t : ZMod 3) : star (fin3AddChar t) = fin3AddChar (-t) := by
  fin_cases t
  · change star (1 : ℂ) = 1; simp
  · change star fin3Omega = fin3OmegaConj
    simp [fin3Omega, fin3OmegaConj, sub_eq_add_neg]
  · change star fin3OmegaConj = fin3Omega
    simp [fin3Omega, fin3OmegaConj, sub_eq_add_neg]

private def fin9Order4Log (a b : ZMod 3) : ZMod 4 :=
  match a.val, b.val with
  | 1, 0 => 0 | 2, 0 => 0
  | 1, 1 => 1 | 2, 2 => 1
  | 0, 1 => 2 | 0, 2 => 2
  | _, _ => 3

private lemma fin9Order4Log_mul (a b c d : ZMod 3)
    (h1 : ¬ (a = 0 ∧ b = 0)) (h2 : ¬ (c = 0 ∧ d = 0)) :
    fin9Order4Log (a * c + (-1) * (b * d)) (a * d + b * c) =
      fin9Order4Log a b + fin9Order4Log c d := by
  revert a b c d h1 h2; decide

private noncomputable def unitI : ℂˣ :=
  ⟨Complex.I, -Complex.I, by simp, by simp⟩

/-- Explicit order-`4` parity-`2` (base-trivial) splitting character on `𝔽_9ˣ` sending
`1 + δ ↦ i`. -/
noncomputable def fin9Order4Char : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ →* ℂˣ where
  toFun z := unitI ^ (fin9Order4Log z.val.re z.val.im).val
  map_one' := by
    have h0 : (fin9Order4Log 1 0).val = 0 := by decide
    change unitI ^ (fin9Order4Log 1 0).val = 1
    rw [h0, pow_zero]
  map_mul' z₁ z₂ := by
    have h1 : ¬ (z₁.val.re = 0 ∧ z₁.val.im = 0) := fun ⟨hr, hi⟩ ↦
      z₁.ne_zero (QuadraticAlgebra.ext hr hi)
    have h2 : ¬ (z₂.val.re = 0 ∧ z₂.val.im = 0) := fun ⟨hr, hi⟩ ↦
      z₂.ne_zero (QuadraticAlgebra.ext hr hi)
    have hre : (z₁.val * z₂.val).re = z₁.val.re * z₂.val.re + (-1) * (z₁.val.im * z₂.val.im) := by
      simp [QuadraticAlgebra.re_mul]
    have him : (z₁.val * z₂.val).im = z₁.val.re * z₂.val.im + z₁.val.im * z₂.val.re := by
      simp [QuadraticAlgebra.im_mul]
    have h4 : unitI ^ 4 = 1 := Units.ext (by
      simp only [Units.val_pow_eq_pow_val, unitI, Units.val_one]
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num)
    change unitI ^ (fin9Order4Log (z₁.val * z₂.val).re (z₁.val * z₂.val).im).val =
      unitI ^ (fin9Order4Log z₁.val.re z₁.val.im).val *
        unitI ^ (fin9Order4Log z₂.val.re z₂.val.im).val
    rw [hre, him, fin9Order4Log_mul _ _ _ _ h1 h2, ← pow_add, ZMod.val_add]
    have hmod := Nat.div_add_mod
      ((fin9Order4Log z₁.val.re z₁.val.im).val + (fin9Order4Log z₂.val.re z₂.val.im).val) 4
    conv_rhs => rw [← hmod, pow_add, pow_mul, h4, one_pow, one_mul]

/-- `fin9Order4Char` is a parity-`2` splitting character for `fin3QuadChar`. -/
theorem isSplittingChar_fin9Order4Char :
    IsSplittingChar fin3QuadChar 2 fin9Order4Char := fun a ↦ by
  have ha : a = 1 ∨ a = -1 := by
    have hall : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
    exact (hall (a : ZMod 3) a.ne_zero).elim (fun h ↦ Or.inl (Units.ext h))
      (fun h ↦ Or.inr (Units.ext h))
  rcases ha with rfl | rfl
  · simp
  · rw [fin3QuadChar_neg_one, neg_one_sq]
    have h0 : (fin9Order4Log (-1 : ZMod 3) 0).val = 0 := by decide
    change unitI ^ (fin9Order4Log (-1 : ZMod 3) 0).val = 1
    rw [h0, pow_zero]

/-- **Concrete finite-field `U(1) × U(1)` Rallis projection realization** over `𝔽_9 / 𝔽_3`
at `s₀ = 0`: full `doubledSiegelParabolicRallis` nonvanishing, `P_S`-equivariance,
`U(1)`-invariance, and nontrivial Levi scaling `-1 ≠ 1`. -/
theorem rallisProjection_equivariant_finField_u1_u1 :
    let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨not_isSquare_neg_one_zmod3⟩
    let E₉ := QuadraticAlgebra (ZMod 3) (-1) 0
    let Q₉ := quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)
    let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (by decide)
    let _ : Invertible (2 : E₉) :=
      invertibleOfNonzero (fun h ↦ (by decide : (2 : ZMod 3) ≠ 0) (congrArg QuadraticAlgebra.re h))
    IsSplittingChar fin3QuadChar 1 fin9SplittingChar ∧
    HasNontrivialRallisRealization Q₉.tr Q₉.star_algebraMap (stdHermitianForm E₉ 1)
      (skewDeltaForm Q₉) fin3AddChar fin9SplittingChar (1 : E₉ˣ →* NNReal) 1 1 (-1) := by
  intro _ E₉ Q₉ _ _
  refine ⟨isSplittingChar_fin9,
    hasNontrivialRallisRealization_std Q₉ fin3AddChar fin9SplittingChar 1 1 (by decide) (-1 : E₉ˣ)
      (-1) ?_ (by norm_num)⟩
  have hc : (-1 : E₉ˣ) = Units.map (algebraMap (ZMod 3) E₉).toMonoidHom (-1 : (ZMod 3)ˣ) :=
    Units.ext (by simp)
  rw [hc, isSplittingChar_fin9 (-1 : (ZMod 3)ˣ), pow_one, fin3QuadChar_neg_one]
  simp

/-- **Concrete finite-field `U(2) × U(1)` Rallis projection realization** over `𝔽_9 / 𝔽_3`
at `s₀ = 1/2`: full `doubledSiegelParabolicRallis` nonvanishing, `P_S`-equivariance,
`U(2)`-invariance, and nontrivial order-`4` Levi character scaling `i ≠ 1`. -/
theorem rallisProjection_equivariant_finField_u2_u1 :
    let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨not_isSquare_neg_one_zmod3⟩
    let E₉ := QuadraticAlgebra (ZMod 3) (-1) 0
    let Q₉ := quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)
    let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (by decide)
    let _ : Invertible (2 : E₉) :=
      invertibleOfNonzero (fun h ↦ (by decide : (2 : ZMod 3) ≠ 0) (congrArg QuadraticAlgebra.re h))
    IsSplittingChar fin3QuadChar 2 fin9Order4Char ∧
    HasNontrivialRallisRealization Q₉.tr Q₉.star_algebraMap (stdHermitianForm E₉ 2)
      (skewDeltaForm Q₉) fin3AddChar fin9Order4Char (1 : E₉ˣ →* NNReal) 2 1 Complex.I := by
  intro _ E₉ Q₉ _ _
  let z : E₉ := ⟨1, 1⟩
  have hz : z ≠ 0 := fun h ↦ (by decide : (1 : ZMod 3) ≠ 0) (congrArg QuadraticAlgebra.re h)
  let c : E₉ˣ := Units.mk0 z hz
  have hval : (fin9Order4Char c : ℂ) = Complex.I := by
    have hre : (c : E₉).re = 1 := rfl
    have him : (c : E₉).im = 1 := rfl
    have hlog : (fin9Order4Log (1 : ZMod 3) 1).val = 1 := by decide
    change ((unitI ^ (fin9Order4Log (c : E₉).re (c : E₉).im).val : ℂˣ) : ℂ) = Complex.I
    rw [hre, him, hlog, pow_one]; rfl
  have hIne : Complex.I ≠ 1 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him
  refine ⟨isSplittingChar_fin9Order4Char,
    hasNontrivialRallisRealization_std Q₉ fin3AddChar fin9Order4Char 1 2 (by decide) c
      Complex.I ?_ hIne⟩
  simp [hval]

/-- **Concrete finite-field doubling seesaw partial Fourier realization** on `𝔽_9 / 𝔽_3`:
the trace symplectic pairing `β(x, y) = Tr(x̄ · δ · y)` on `𝔽_9` satisfies both-sided
nondegeneracy against `fin3AddChar`, yielding an explicit Heisenberg-intertwining partial Fourier
equivalence `(𝔽_9 × 𝔽_9 → ℂ) ≃ₗ[ℂ] (𝔽_9 × 𝔽_9 → ℂ)`. -/
theorem doublingSeesaw_finField_u1_u1 :
    let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨not_isSquare_neg_one_zmod3⟩
    let E₉ := QuadraticAlgebra (ZMod 3) (-1) 0
    let _ : Fintype E₉ := Fintype.ofEquiv (ZMod 3 × ZMod 3)
      { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun z ↦ (z.re, z.im)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let Q₉ := quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)
    let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (by decide)
    let β : E₉ →ₗ[ZMod 3] E₉ →ₗ[ZMod 3] ZMod 3 :=
      LinearMap.mk₂ (ZMod 3) (fun x y ↦ Q₉.tr (star x * (Q₉.delta * y)))
        (fun x₁ x₂ y ↦ by simp [star_add, add_mul, map_add])
        (fun c x y ↦ by
          rw [Algebra.smul_def, star_mul', Q₉.star_algebraMap, mul_assoc, ← Algebra.smul_def,
            map_smul])
        (fun x y₁ y₂ ↦ by simp [mul_add, map_add])
        (fun c x y ↦ by
          rw [Algebra.smul_def, show star x * (Q₉.delta * (algebraMap (ZMod 3) E₉ c * y)) =
            algebraMap (ZMod 3) E₉ c * (star x * (Q₉.delta * y)) by ring, ← Algebra.smul_def,
            map_smul])
    ∃ (hL : ∀ x : E₉, x ≠ 0 → ∃ y : E₉, fin3AddChar (β x y) ≠ 1)
      (hR : ∀ y : E₉, y ≠ 0 → ∃ x : E₉, fin3AddChar (β x y) ≠ 1),
      (∀ h : HeisenbergGroup (polarizedSympForm (prodPolarizedPairing β)),
        (doublingPartialFourier β fin3AddChar rfl hL hR).toLinearMap.comp
          (schrodingerRep (polarizedSympForm β) fin3AddChar (doublingHeisenbergEquiv β h)) =
        (schrodingerRep (prodPolarizedPairing β) fin3AddChar h).comp
          (doublingPartialFourier β fin3AddChar rfl hL hR).toLinearMap) := by
  intro _ E₉ _ Q₉ _ β
  have h2eq : (2 : E₉)⁻¹ = algebraMap (ZMod 3) E₉ (2 : ZMod 3) := by
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    have hmul : (2 : E₉) * algebraMap (ZMod 3) E₉ 2 = 1 := by
      rw [show (2 : E₉) = algebraMap (ZMod 3) E₉ 2 from (map_ofNat _ 2).symm, ← map_mul, h22,
        map_one]
    exact inv_eq_of_mul_eq_one_right hmul
  have hL : ∀ x : E₉, x ≠ 0 → ∃ y : E₉, fin3AddChar (β x y) ≠ 1 := fun x hx ↦ by
    have hsx : star x ≠ 0 := fun h0 ↦ hx (by simpa using congrArg star h0)
    refine ⟨(2 : E₉)⁻¹ * (star x * Q₉.delta)⁻¹, ?_⟩
    have hval : β x ((2 : E₉)⁻¹ * (star x * Q₉.delta)⁻¹) = 1 := by
      change Q₉.tr (star x * (Q₉.delta * ((2 : E₉)⁻¹ * (star x * Q₉.delta)⁻¹))) = 1
      have hne : star x * Q₉.delta ≠ 0 := mul_ne_zero hsx Q₉.delta_ne_zero
      rw [show star x * (Q₉.delta * ((2 : E₉)⁻¹ * (star x * Q₉.delta)⁻¹)) =
          (2 : E₉)⁻¹ * ((star x * Q₉.delta) * (star x * Q₉.delta)⁻¹) by ring,
        mul_inv_cancel₀ hne, mul_one, h2eq, Q₉.tr_algebraMap]
      decide
    rw [hval]; exact fin3AddChar_one_ne_one
  have hR : ∀ y : E₉, y ≠ 0 → ∃ x : E₉, fin3AddChar (β x y) ≠ 1 := fun y hy ↦ by
    refine ⟨star ((2 : E₉)⁻¹ * (Q₉.delta * y)⁻¹), ?_⟩
    have hval : β (star ((2 : E₉)⁻¹ * (Q₉.delta * y)⁻¹)) y = 1 := by
      change Q₉.tr (star (star ((2 : E₉)⁻¹ * (Q₉.delta * y)⁻¹)) * (Q₉.delta * y)) = 1
      have hne : Q₉.delta * y ≠ 0 := mul_ne_zero Q₉.delta_ne_zero hy
      rw [star_star, mul_assoc, inv_mul_cancel₀ hne, mul_one, h2eq, Q₉.tr_algebraMap]
      decide
    rw [hval]; exact fin3AddChar_one_ne_one
  exact ⟨hL, hR, fun h ↦ doublingPartialFourier_intertwines_heisenberg β fin3AddChar rfl hL hR h⟩

end FinFieldRealizations

/-! ### 3. Local $3$-adic ($\mathbb{Q}_3(\sqrt{-1}) / \mathbb{Q}_3$) Modulus and Rallis Map -/

section Padic3Realizations

/-- Normalized $3$-adic absolute value `z ↦ |N_{E/ℚ_3}(z)|_3` on `ℚ_3(√-1)ˣ`. -/
noncomputable def padic3ExtAbs : (QuadraticAlgebra ℚ_[3] (-1) 0)ˣ →* NNReal where
  toFun z := ‖z.val.norm‖₊
  map_one' := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    simp [QuadraticAlgebra.norm_one]
  map_mul' z₁ z₂ := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    simp [map_mul]

/-- On base-field units `a ∈ ℚ_[3]ˣ`, `padic3ExtAbs a = ‖a‖₊ ^ 2`. -/
@[simp] theorem padic3ExtAbs_algebraMap (a : ℚ_[3]ˣ) :
    padic3ExtAbs (Units.map (algebraMap ℚ_[3] (QuadraticAlgebra ℚ_[3] (-1) 0) :
        ℚ_[3] →* QuadraticAlgebra ℚ_[3] (-1) 0) a) =
      ‖(a : ℚ_[3])‖₊ ^ 2 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  change ‖(algebraMap ℚ_[3] (QuadraticAlgebra ℚ_[3] (-1) 0) a).norm‖₊ = ‖(a : ℚ_[3])‖₊ ^ 2
  rw [QuadraticAlgebra.norm_algebraMap, nnNorm_pow]

/-- `padic3ExtAbs (3 : ℚ_3(√-1)ˣ) = 1 / 9`. -/
theorem padic3ExtAbs_three :
    let _ : Fact (¬ IsSquare (-1 : ℚ_[3])) := ⟨not_isSquare_neg_one_padic3⟩
    have h3 : (3 : QuadraticAlgebra ℚ_[3] (-1) 0) ≠ 0 := fun h ↦ by
      have hr : (3 : ℚ_[3]) = 0 := congrArg QuadraticAlgebra.re h
      norm_num at hr
    (padic3ExtAbs (Units.mk0 (3 : QuadraticAlgebra ℚ_[3] (-1) 0) h3) : ℝ) = 1 / 9 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro _ h3
  have h3a : Units.mk0 (3 : QuadraticAlgebra ℚ_[3] (-1) 0) h3 =
      Units.map (algebraMap ℚ_[3] (QuadraticAlgebra ℚ_[3] (-1) 0) :
        ℚ_[3] →* QuadraticAlgebra ℚ_[3] (-1) 0)
        (Units.mk0 (3 : ℚ_[3]) (by norm_num)) :=
    Units.ext (by
      simp only [Units.coe_map, Units.val_mk0]
      exact (map_ofNat (algebraMap ℚ_[3] (QuadraticAlgebra ℚ_[3] (-1) 0)) 3).symm)
  rw [h3a, padic3ExtAbs_algebraMap, NNReal.coe_pow, coe_nnNorm, Units.val_mk0,
    show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
  norm_num

/-- **Concrete $3$-adic `U(1) × U(1)` Rallis projection realization** over `ℚ_3(√-1) / ℚ_3`
at `s₀ = 0` with `LocalFieldAnalysis.padicStdAddChar 3`: full `doubledSiegelParabolicRallis`
nonvanishing, `P_S`-equivariance, `U(1)`-invariance, and exact Levi scaling `-1/3 ≠ 1`. -/
theorem rallisProjection_equivariant_padic3_u1_u1 :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fact (¬ IsSquare (-1 : ℚ_[3])) := ⟨not_isSquare_neg_one_padic3⟩
    let Ep₃ := QuadraticAlgebra ℚ_[3] (-1) 0
    let Qp₃ := quadraticStarExtensionQuadraticAlgebra ℚ_[3] (-1) (neg_ne_zero.mpr one_ne_zero)
    let _ : Invertible (2 : ℚ_[3]) := invertibleOfNonzero (by norm_num)
    let _ : Invertible (2 : Ep₃) :=
      invertibleOfNonzero (fun h ↦ by
        have hr : (2 : ℚ_[3]) = 0 := congrArg QuadraticAlgebra.re h; norm_num at hr)
    IsSplittingChar padic3QuadChar 1 padic3SplittingChar ∧
    HasNontrivialRallisRealization Qp₃.tr Qp₃.star_algebraMap (stdHermitianForm Ep₃ 1)
      (skewDeltaForm Qp₃) (LocalFieldAnalysis.padicStdAddChar 3) padic3SplittingChar padic3ExtAbs
      1 1 (-(1 / 3 : ℂ)) := by
  intro _ _ Ep₃ Qp₃ _ _
  have h3E : (3 : Ep₃) ≠ 0 := fun h ↦ by
    have hr : (3 : ℚ_[3]) = 0 := congrArg QuadraticAlgebra.re h; norm_num at hr
  let c : Ep₃ˣ := Units.mk0 3 h3E
  have hχ3 : (padic3SplittingChar c : ℂ) = -1 := by
    have hc : c = Units.map (algebraMap ℚ_[3] Ep₃).toMonoidHom
        (Units.mk0 (3 : ℚ_[3]) (by norm_num)) :=
      Units.ext (by
        simp only [c, Units.coe_map, Units.val_mk0]
        exact (map_ofNat (algebraMap ℚ_[3] Ep₃) 3).symm)
    rw [hc, isSplittingChar_padic3 (Units.mk0 (3 : ℚ_[3]) (by norm_num)), pow_one,
      padic3QuadChar_apply, Units.val_mk0,
      show (3 : ℚ_[3]).valuation = 1 from Padic.valuation_p, zpow_one]; rfl
  have habs3 : (((padic3ExtAbs c : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) = (1 / 3 : ℂ) := by
    rw [show (padic3ExtAbs c : ℝ) = (1 / 9 : ℝ) from padic3ExtAbs_three]
    rw [show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 9)]
    have hr : (1 / 9 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 3 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one,
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hr]; push_cast; rfl
  refine ⟨isSplittingChar_padic3,
    hasNontrivialRallisRealization_std Qp₃ (LocalFieldAnalysis.padicStdAddChar 3)
      padic3SplittingChar padic3ExtAbs 1 (by decide) c (-(1 / 3 : ℂ)) ?_ (by norm_num)⟩
  rw [Nat.cast_one, hχ3, habs3]; ring

/-- **Concrete $3$-adic `U(2) × U(1)` Rallis projection realization** over `ℚ_3(√-1) / ℚ_3`
at `s₀ = 1/2` with `LocalFieldAnalysis.padicStdAddChar 3`: full `doubledSiegelParabolicRallis`
nonvanishing, `P_S`-equivariance, `U(2)`-invariance, and exact Levi scaling `1/9 ≠ 1`. -/
theorem rallisProjection_equivariant_padic3_u2_u1 :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fact (¬ IsSquare (-1 : ℚ_[3])) := ⟨not_isSquare_neg_one_padic3⟩
    let Ep₃ := QuadraticAlgebra ℚ_[3] (-1) 0
    let Qp₃ := quadraticStarExtensionQuadraticAlgebra ℚ_[3] (-1) (neg_ne_zero.mpr one_ne_zero)
    let _ : Invertible (2 : ℚ_[3]) := invertibleOfNonzero (by norm_num)
    let _ : Invertible (2 : Ep₃) :=
      invertibleOfNonzero (fun h ↦ by
        have hr : (2 : ℚ_[3]) = 0 := congrArg QuadraticAlgebra.re h; norm_num at hr)
    IsSplittingChar padic3QuadChar 2 (padic3SplittingChar ^ 2) ∧
    HasNontrivialRallisRealization Qp₃.tr Qp₃.star_algebraMap (stdHermitianForm Ep₃ 2)
      (skewDeltaForm Qp₃) (LocalFieldAnalysis.padicStdAddChar 3) (padic3SplittingChar ^ 2)
      padic3ExtAbs 2 1 (1 / 9 : ℂ) := by
  intro _ _ Ep₃ Qp₃ _ _
  have h3E : (3 : Ep₃) ≠ 0 := fun h ↦ by
    have hr : (3 : ℚ_[3]) = 0 := congrArg QuadraticAlgebra.re h; norm_num at hr
  let c : Ep₃ˣ := Units.mk0 3 h3E
  have hχ₂ : IsSplittingChar padic3QuadChar 2 (padic3SplittingChar ^ 2) := fun a ↦ by
    simp only [MonoidHom.pow_apply, isSplittingChar_padic3 a, pow_one]
  have hχ3 : ((padic3SplittingChar ^ 2) c : ℂ) = 1 := by
    have hc : c = Units.map (algebraMap ℚ_[3] Ep₃).toMonoidHom
        (Units.mk0 (3 : ℚ_[3]) (by norm_num)) :=
      Units.ext (by
        simp only [c, Units.coe_map, Units.val_mk0]
        exact (map_ofNat (algebraMap ℚ_[3] Ep₃) 3).symm)
    rw [hc, hχ₂ (Units.mk0 (3 : ℚ_[3]) (by norm_num)), padic3QuadChar_apply, Units.val_mk0,
      show (3 : ℚ_[3]).valuation = 1 from Padic.valuation_p, zpow_one]; norm_num
  refine ⟨hχ₂,
    hasNontrivialRallisRealization_std Qp₃ (LocalFieldAnalysis.padicStdAddChar 3)
      (padic3SplittingChar ^ 2) padic3ExtAbs 2 (by decide) c (1 / 9 : ℂ) ?_ (by norm_num)⟩
  rw [hχ3, one_mul, Nat.cast_ofNat, div_self (two_ne_zero' ℂ), Complex.cpow_one,
    show (padic3ExtAbs c : ℝ) = (1 / 9 : ℝ) from padic3ExtAbs_three]
  push_cast; rfl

end Padic3Realizations

end UnitaryDualPairWeil

end PaperLib
