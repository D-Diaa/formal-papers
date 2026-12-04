/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AutomorphicCarriers
public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.GaloisRepresentation.CompatibleSystem
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.Padics.AlgebraicClosure

import PaperLib.LinearAlgebra.Charpoly.Exact
import PaperLib.RingTheory.Frobenius.Arithmetic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction

/-!
# Local-Global Satake Duality and Hodge–Tate Assembly for Polarized Galois Representations

Strictly below `PaperLib.NumberTheory.Automorphic.PolarizedGalois`, this module develops under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the algebraic Satake polynomial
theory, conjugate-place Euler duality over CM number fields, and public constructor helpers
assembling the local $v \nmid \ell$ unramified Frobenius compatibility and local $v \mid \ell$
Fontaine $B_{\mathrm{dR}}$-admissibility and $\mathbb{C}_\ell$-Hodge–Tate diagonalization clauses
in the exact public shape required by `PolarizedGalois` (Shin, *Ann. of Math.* **173** (2011),
Thm. 1.2; Caraiani, *Duke Math. J.* **161** (2012), Thm. 1.1):

1. **Satake polynomial algebra**: `ConjSelfDualSatake`, nonvanishing (`satakeParam_ne_zero`,
   `frobSatakeParam_ne_zero`, `unramifiedSatakeInvPoly_ne_zero`), `coeff 0 = 1`, top coefficient,
   and exact degree $n$ (`natDegree_unramifiedSatakeInvPoly_eq_of_ne_zero`,
   `natDegree_frobNormalizedSatakePoly`).
2. **Conjugate-place duality between $v$ and $v^c = \mathrm{conjPrime}\,E\,v$**:
   `absNorm_conjPrime`, `dualEulerPoly`, `frobNormalizedSatakePoly`, `prod_satakeParam_conjPrime`,
   `frobNormalizedSatakePoly_conjPrime`, and `rationalSatakePoly_conjPrime_eq_dualEulerPoly`.
3. **Public local-global constructors ($v \nmid \ell$ and $v \mid \ell$)**:
   `glToLinRep`, `localDecompSubgroup`, `localDecompToGlobal`, `localDecompQellRep`, `piRep`,
   `UnramifiedFrobeniusClause`, `SphericalAboveEllClause`,
   `mkUnramifiedFrobeniusClause_of_multiplicity`, `mkUnramifiedFrobeniusClause_of_algebraicLifts`,
   `isPeriodAdmissible_localDecompQellRep_of_multiplicity`,
   `isPeriodAdmissible_localDecompQellRep_of_conjL`, `hodgeTateBasis_of_conjL`,
   `mkAboveEllHodgeTateClause`, and `assembleLocalGlobalClauses`.

## Source correspondence (`CaraianiLocalGlobal.tex`, `\label{sec:pra-clg-overview}`)

- `\label{def:pra-clg-satake-local-decomp}`: `ConjSelfDualSatake`, `conjSelfDualSatake_iff`,
  `frobNormalizedSatakePoly`, `frobNormalizedSatakePoly_def`, `dualEulerPoly`, `dualEulerPoly_def`,
  `glToLinRep`, `glToLinRep_apply`, `localDecompSubgroup`, `localDecompSubgroup_fixes_embedding`,
  `localDecompToGlobal`, `localDecompQellRep`, `localDecompQellRep_apply`, `piRep`, `piRep_apply`,
  `rationalInvPoly`, `rationalInvPoly_def`, `UnramifiedFrobeniusClause`, `SphericalAboveEllClause`.
- `\label{thm:pra-clg-satake-poly-duality}`: `ConjSelfDualSatake.mono`, `conjSelfDualSatake_one`,
  `satakeParam_ne_zero`, `satakeParam_inv_ne_zero`, `absNorm_halfShift_ne_zero`,
  `frobSatakeParam_ne_zero`, `coeff_zero_unramifiedSatakeInvPoly`,
  `unramifiedSatakeInvPoly_ne_zero`, `coeff_eq_zero_of_gt_unramifiedSatakeInvPoly`,
  `natDegree_unramifiedSatakeInvPoly_le`, `coeff_top_unramifiedSatakeInvPoly`,
  `natDegree_unramifiedSatakeInvPoly_eq_of_ne_zero`,
  `leadingCoeff_unramifiedSatakeInvPoly_of_ne_zero`, `natDegree_unramifiedSatakeInvPoly_units`,
  `coeff_zero_frobNormalizedSatakePoly`, `natDegree_frobNormalizedSatakePoly`, `absNorm_conjPrime`,
  `map_dualEulerPoly`, `dualEulerPoly_unramifiedSatakeInvPoly`,
  `unramifiedSatakeInvPoly_comp_C_mul_X`, `unramifiedSatakeInvPoly_scale_inj`,
  `unramifiedSatakeInvPoly_conjPrime_symm`, `prod_satakeParam_conjPrime`,
  `frobNormalizedSatakePoly_conjPrime`, `rationalSatakePoly_conjPrime_eq_dualEulerPoly`.
- `\label{thm:pra-clg-local-global-assembly}`: `coeff_zero_rationalInvPoly`,
  `map_rationalInvPoly_eq_unramifiedSatakeInvPoly`, `eq_of_pow_eq_of_coeff_zero_eq_one`,
  `mkUnramifiedFrobeniusClause_of_multiplicity`, `mkUnramifiedFrobeniusClause_of_algebraicLifts`,
  `isPeriodAdmissible_pi_iff`, `isPeriodAdmissible_localDecompQellRep_of_multiplicity`,
  `isPeriodAdmissible_localDecompQellRep_of_conjL`, `hodgeTateBasis_of_conjL`,
  `mkAboveEllHodgeTateClause`, `assembleLocalGlobalClauses`.
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial
open PaperLib.AutomorphicForm
open TauCeti
open scoped BigOperators MatrixGroups NumberField Pointwise TensorProduct

namespace PaperLib.CaraianiLocalGlobal

/-! ### 1. Conjugate-Self-Dual Satake Parameters and Degree / Coefficient Normalization -/

section SatakePolynomialProperties

/-- Conjugate-self-dual Satake compatibility outside a finite set $S$ of finite places of a CM
field $E$: whenever $v \notin S$ and $v^c = \mathrm{conjPrime}\,E\,v \notin S$, the inverse Satake
polynomial at $v^c$ equals that of the inverted Satake tuple $\alpha_v^{-1}$. -/
@[expose] def ConjSelfDualSatake {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) : Prop :=
  ∀ v ∉ S, conjPrime E v ∉ S →
    unramifiedSatakeInvPoly (fun j ↦ (α (conjPrime E v) j : ℂ)) =
      unramifiedSatakeInvPoly (fun j ↦ (((α v j)⁻¹ : ℂˣ) : ℂ))

/-- Definitional characterization of `ConjSelfDualSatake`. -/
theorem conjSelfDualSatake_iff {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) :
    ConjSelfDualSatake S α ↔
      ∀ v ∉ S, conjPrime E v ∉ S →
        unramifiedSatakeInvPoly (fun j ↦ (α (conjPrime E v) j : ℂ)) =
          unramifiedSatakeInvPoly (fun j ↦ (((α v j)⁻¹ : ℂˣ) : ℂ)) :=
  Iff.rfl

/-- Enlarging the exceptional finite-place set $S_1 \subseteq S_2$ preserves `ConjSelfDualSatake`.
-/
theorem ConjSelfDualSatake.mono {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    {S₁ S₂ : Finset (HeightOneSpectrum (𝓞 E))}
    {α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ}
    (h : ConjSelfDualSatake S₁ α) (hsub : S₁ ⊆ S₂) :
    ConjSelfDualSatake S₂ α :=
  fun v hv hvc ↦ h v (fun h₁ ↦ hv (hsub h₁)) (fun h₁ ↦ hvc (hsub h₁))

/-- Trivial Satake parameters $\alpha_{v, j} = 1$ satisfy `ConjSelfDualSatake` for any $S$. -/
theorem conjSelfDualSatake_one {E : Type*} [Field E] [NumberField E] [IsCMField E] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) :
    ConjSelfDualSatake S (fun _ (_ : Fin n) ↦ (1 : ℂˣ)) := by
  intro _ _ _; simp

/-- Nonvanishing of every individual Satake parameter $(\alpha_{v, i} : \mathbb{C}) \neq 0$. -/
theorem satakeParam_ne_zero {ι : Type*} {n : ℕ} (α : ι → Fin n → ℂˣ) (v : ι) (i : Fin n) :
    (α v i : ℂ) ≠ 0 := (α v i).ne_zero

/-- Nonvanishing of every inverted Satake parameter $(\alpha_{v, i}^{-1} : \mathbb{C}) \neq 0$. -/
theorem satakeParam_inv_ne_zero {ι : Type*} {n : ℕ} (α : ι → Fin n → ℂˣ) (v : ι) (i : Fin n) :
    (((α v i)⁻¹ : ℂˣ) : ℂ) ≠ 0 := ((α v i)⁻¹).ne_zero

/-- Nonvanishing of $N(v)^{(n - 1)/2} \in \mathbb{C}^\times$ at any height-one prime $v$. -/
theorem absNorm_halfShift_ne_zero {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    ((Ideal.absNorm v.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) ≠ 0 := by
  have hN_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))
  have hcast : (Ideal.absNorm v.asIdeal : ℂ) = ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) := by norm_cast
  rw [hcast, ← Complex.ofReal_cpow hN_pos.le]
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'

/-- Nonvanishing of $N(v)^{(n - 1)/2} \alpha_{v, i} \neq 0$. -/
theorem frobSatakeParam_ne_zero {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) (v : HeightOneSpectrum (𝓞 E)) (i : Fin n) :
    ((Ideal.absNorm v.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α v i : ℂ) ≠ 0 :=
  mul_ne_zero (absNorm_halfShift_ne_zero v n) (satakeParam_ne_zero α v i)

/-- Constant-term normalization `(unramifiedSatakeInvPoly β).coeff 0 = 1`. -/
@[simp, grind =]
theorem coeff_zero_unramifiedSatakeInvPoly {n : ℕ} (β : Fin n → ℂ) :
    (unramifiedSatakeInvPoly β).coeff 0 = 1 :=
  (Polynomial.coeff_zero_eq_eval_zero _).trans (eval_zero_unramifiedSatakeInvPoly β)

/-- `unramifiedSatakeInvPoly β` is never the zero polynomial. -/
theorem unramifiedSatakeInvPoly_ne_zero {n : ℕ} (β : Fin n → ℂ) :
    unramifiedSatakeInvPoly β ≠ 0 := fun h0 ↦
  one_ne_zero <| (coeff_zero_unramifiedSatakeInvPoly β).symm.trans <|
    (congrArg (fun P : ℂ[X] ↦ P.coeff 0) h0).trans (Polynomial.coeff_zero 0)

/-- Vanishing of higher coefficients `(unramifiedSatakeInvPoly β).coeff m = 0` for $m > n$. -/
theorem coeff_eq_zero_of_gt_unramifiedSatakeInvPoly {n m : ℕ} (β : Fin n → ℂ) (hm : n < m) :
    (unramifiedSatakeInvPoly β).coeff m = 0 := by
  rw [coeff_unramifiedSatakeInvPoly]
  have hemp : Finset.powersetCard m (Finset.univ : Finset (Fin n)) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  simp [MvPolynomial.esymm, hemp]

/-- Degree upper bound `(unramifiedSatakeInvPoly β).natDegree ≤ n`. -/
theorem natDegree_unramifiedSatakeInvPoly_le {n : ℕ} (β : Fin n → ℂ) :
    (unramifiedSatakeInvPoly β).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦
    coeff_eq_zero_of_gt_unramifiedSatakeInvPoly β hm

/-- Exact top coefficient `(unramifiedSatakeInvPoly β).coeff n = (-1) ^ n * ∏ i, β i`. -/
theorem coeff_top_unramifiedSatakeInvPoly {n : ℕ} (β : Fin n → ℂ) :
    (unramifiedSatakeInvPoly β).coeff n = (-1 : ℂ) ^ n * ∏ i : Fin n, β i := by
  rw [coeff_unramifiedSatakeInvPoly, MvPolynomial.esymm, map_sum]
  have hcard : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext s; rw [Finset.mem_powersetCard, Finset.mem_singleton]
    refine ⟨fun ⟨_, hsc⟩ ↦ Finset.eq_of_subset_of_card_le (Finset.subset_univ s)
      (by rw [Finset.card_univ, Fintype.card_fin, hsc]), fun hs ↦ ?_⟩
    subst hs; exact ⟨Finset.Subset.refl _, by rw [Finset.card_univ, Fintype.card_fin]⟩
  rw [hcard, Finset.sum_singleton, map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ MvPolynomial.aeval_X β i)

/-- Exact degree `(unramifiedSatakeInvPoly β).natDegree = n` whenever all $\beta_i \neq 0$. -/
theorem natDegree_unramifiedSatakeInvPoly_eq_of_ne_zero {n : ℕ} {β : Fin n → ℂ}
    (hβ : ∀ i : Fin n, β i ≠ 0) : (unramifiedSatakeInvPoly β).natDegree = n := by
  refine le_antisymm (natDegree_unramifiedSatakeInvPoly_le β) (le_natDegree_of_ne_zero ?_)
  rw [coeff_top_unramifiedSatakeInvPoly]
  exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hβ i)

/-- Exact leading coefficient of `unramifiedSatakeInvPoly β` when all $\beta_i \neq 0$. -/
theorem leadingCoeff_unramifiedSatakeInvPoly_of_ne_zero {n : ℕ} {β : Fin n → ℂ}
    (hβ : ∀ i : Fin n, β i ≠ 0) :
    (unramifiedSatakeInvPoly β).leadingCoeff = (-1 : ℂ) ^ n * ∏ i : Fin n, β i := by
  rw [leadingCoeff, natDegree_unramifiedSatakeInvPoly_eq_of_ne_zero hβ,
    coeff_top_unramifiedSatakeInvPoly]

/-- Exact degree $n$ of `unramifiedSatakeInvPoly` for any unit-valued Satake tuple. -/
@[simp] theorem natDegree_unramifiedSatakeInvPoly_units {n : ℕ} (αw : Fin n → ℂˣ) :
    (unramifiedSatakeInvPoly (fun i : Fin n ↦ (αw i : ℂ))).natDegree = n :=
  natDegree_unramifiedSatakeInvPoly_eq_of_ne_zero fun i ↦ (αw i).ne_zero

/-- Arithmetic-Frobenius-normalized inverse Satake polynomial matching `PolarizedGalois`. -/
@[expose] def frobNormalizedSatakePoly {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) : ℂ[X] :=
  unramifiedSatakeInvPoly (fun j : Fin n ↦
    ((Ideal.absNorm v.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α v j : ℂ))

/-- Definitional expansion of `frobNormalizedSatakePoly`. -/
theorem frobNormalizedSatakePoly_def {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) :
    frobNormalizedSatakePoly v α = unramifiedSatakeInvPoly (fun j : Fin n ↦
      ((Ideal.absNorm v.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α v j : ℂ)) := rfl

/-- Constant-term normalization `(frobNormalizedSatakePoly v α).coeff 0 = 1`. -/
@[simp, grind =] theorem coeff_zero_frobNormalizedSatakePoly {E : Type*} [Field E] [NumberField E]
    {n : ℕ} (v : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) :
    (frobNormalizedSatakePoly v α).coeff 0 = 1 := coeff_zero_unramifiedSatakeInvPoly _

/-- Exact degree `(frobNormalizedSatakePoly v α).natDegree = n`. -/
@[simp, grind =] theorem natDegree_frobNormalizedSatakePoly {E : Type*} [Field E] [NumberField E]
    {n : ℕ} (v : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) :
    (frobNormalizedSatakePoly v α).natDegree = n :=
  natDegree_unramifiedSatakeInvPoly_eq_of_ne_zero (frobSatakeParam_ne_zero α v)

end SatakePolynomialProperties

/-! ### 2. Conjugate-Place Satake Polynomial Duality Between $v$ and $v^c$ -/

section ConjugatePlaceDuality

/-- Absolute norm invariance `Ideal.absNorm (conjPrime E v).asIdeal = Ideal.absNorm v.asIdeal`
under CM complex conjugation. -/
theorem absNorm_conjPrime {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (v : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm (conjPrime E v).asIdeal = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  let eO := (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
  have hcomap : (conjPrime E v).asIdeal = v.asIdeal.comap (eO : 𝓞 E →+* 𝓞 E) := by
    ext x; rw [mem_asIdeal_conjPrime_iff, Ideal.mem_comap]; rfl
  exact Nat.card_congr (Ideal.quotientEquiv (conjPrime E v).asIdeal v.asIdeal eO
    (hcomap ▸
      (Ideal.map_comap_of_surjective (eO : 𝓞 E →+* 𝓞 E) eO.surjective v.asIdeal).symm)).toEquiv

/-- Contragredient-twist Euler polynomial operator sending
$P(X) = \prod_{j=1}^n (1 - \lambda_j X)$ to
$(P_n^{-1} \cdot \mathrm{reflect}_n(P))(c X) = \prod_{j=1}^n (1 - c \lambda_j^{-1} X)$. -/
@[expose] def dualEulerPoly {F : Type*} [Field F] (n : ℕ) (c : F) (P : F[X]) : F[X] :=
  (C (P.coeff n)⁻¹ * P.reflect n).comp (C c * X)

/-- Definitional expansion of `dualEulerPoly`. -/
theorem dualEulerPoly_def {F : Type*} [Field F] (n : ℕ) (c : F) (P : F[X]) :
    dualEulerPoly n c P = (C (P.coeff n)⁻¹ * P.reflect n).comp (C c * X) :=
  rfl

/-- `dualEulerPoly` commutes with every field homomorphism $\varphi : F \to+* F'$. -/
theorem map_dualEulerPoly {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (n : ℕ) (c : F)
    (P : F[X]) :
    (dualEulerPoly n c P).map φ = dualEulerPoly n (φ c) (P.map φ) := by
  have hrefl : (P.reflect n).map φ = (P.map φ).reflect n := by ext k; simp [coeff_reflect]
  rw [dualEulerPoly_def, dualEulerPoly_def, Polynomial.map_comp, Polynomial.map_mul, map_C,
    map_inv₀, coeff_map, hrefl, Polynomial.map_mul, map_C, map_X]

private lemma coeff_n_mul_inv_charpolyRev {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    C (g.val.charpolyRev.coeff n) * (g⁻¹).val.charpolyRev = g.val.charpolyRev.reflect n := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  let gX : GL (Fin n) R[X] := Matrix.GeneralLinearGroup.map C g
  have hprod : gX.val * (1 - (X : R[X]) • (gX⁻¹).val) = gX.val - (X : R[X]) • 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Units.mul_inv]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul] at hdet
  have hdet_gX : gX.val.det = C g.val.det := (RingHom.map_det C g.val).symm
  have hrhs : (gX.val - (X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])).det =
      (-1 : R[X]) ^ n * g.val.charpoly := by
    have hneg : gX.val - (X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) =
        -(Matrix.scalar (Fin n) X - g.val.map C) := by
      ext i j; by_cases hij : i = j <;> simp [gX, hij]
    rw [hneg, Matrix.det_neg, Fintype.card_fin]; rfl
  have hinv_rev : (1 - (X : R[X]) • (gX⁻¹).val).det = (g⁻¹).val.charpolyRev := rfl
  rw [hdet_gX, hinv_rev, hrhs] at hdet
  have hrefl_char : g.val.charpolyRev.reflect n = g.val.charpoly := by
    have h1 := Matrix.charpolyRev_eq_reflect g.val
    rw [Fintype.card_fin] at h1
    exact (congrArg (Polynomial.reflect n) h1).trans reflect_reflect
  have hcard := Matrix.coeff_charpolyRev_card g.val
  rw [Fintype.card_fin] at hcard
  rw [hcard, map_mul, map_pow, map_neg, map_one, mul_assoc, hdet, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul, hrefl_char]

private lemma inv_charpolyRev_eq_reflect {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) :
    (g⁻¹).val.charpolyRev = C (g.val.charpolyRev.coeff n)⁻¹ * g.val.charpolyRev.reflect n := by
  have hc_ne : g.val.charpolyRev.coeff n ≠ 0 := by
    have hcard := Matrix.coeff_charpolyRev_card g.val
    rw [Fintype.card_fin] at hcard; rw [hcard]
    exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
      ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
  have hmul := congrArg (fun Q : F[X] ↦ C (g.val.charpolyRev.coeff n)⁻¹ * Q)
    (coeff_n_mul_inv_charpolyRev g)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at hmul

/-- `dualEulerPoly` at scale $N(w)^{n-1}$ transforms the Satake polynomial of
$j \mapsto N(w)^{(n-1)/2} \alpha_j$ into that of $j \mapsto N(w)^{(n-1)/2} \alpha_j^{-1}$. -/
theorem dualEulerPoly_unramifiedSatakeInvPoly {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (αw : Fin n → ℂˣ) :
    dualEulerPoly n ((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1))
        (unramifiedSatakeInvPoly (fun j : Fin n ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (αw j : ℂ))) =
      unramifiedSatakeInvPoly (fun j : Fin n ↦
        ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) *
          (((αw j)⁻¹ : ℂˣ) : ℂ)) := by
  have hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
  let qHalfR : ℝ := (Ideal.absNorm w.asIdeal : ℝ) ^ (((n : ℝ) - 1) / 2)
  have hqHalf_eq : ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) =
      (qHalfR : ℂ) := by
    have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by norm_cast
    exact (congrArg (fun z : ℂ ↦ z ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) hcast).trans
      (Complex.ofReal_cpow hN_pos.le (((n : ℝ) - 1) / 2)).symm
  let qHalfU : ℂˣ :=
    Units.mk0 (qHalfR : ℂ) (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne')
  let β : Fin n → ℂˣ := fun j ↦ qHalfU * αw j
  let D : GL (Fin n) ℂ := diagonalGL β
  have hDinv_rev : (D⁻¹).val.charpolyRev =
      unramifiedSatakeInvPoly (fun j : Fin n ↦ (((β j)⁻¹ : ℂˣ) : ℂ)) := by
    have h1 : D * diagonalGL (fun j ↦ (β j)⁻¹) = 1 := by
      apply Units.ext
      rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [(congrArg Units.val (mul_eq_one_iff_inv_eq.mp h1)).trans (coe_diagonalGL _),
      Matrix.charpolyRev_diagonal, unramifiedSatakeInvPoly_def]
  have hlhs_poly : unramifiedSatakeInvPoly (fun j : Fin n ↦
      ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (αw j : ℂ)) =
      D.val.charpolyRev := by
    rw [coe_diagonalGL, Matrix.charpolyRev_diagonal, unramifiedSatakeInvPoly_def]
    congr 1; funext j; rw [hqHalf_eq]; simp [β, qHalfU]
  rw [hlhs_poly, dualEulerPoly_def, ← inv_charpolyRev_eq_reflect D, hDinv_rev,
    unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp]
  have hsq : (Ideal.absNorm w.asIdeal : ℝ) ^ ((n : ℤ) - 1) * qHalfR⁻¹ = qHalfR := by
    dsimp only [qHalfR]
    rw [← Real.rpow_intCast, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
    congr 1; push_cast; ring
  have hsqC :
      ((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1)) * ((qHalfR : ℂ)⁻¹) = (qHalfR : ℂ) := by
    have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by norm_cast
    rw [hcast, ← Complex.ofReal_zpow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq]
  have hβ_inv : (((β j)⁻¹ : ℂˣ) : ℂ) = (qHalfR : ℂ)⁻¹ * (((αw j)⁻¹ : ℂˣ) : ℂ) := by
    simp [β, qHalfU, mul_comm]
  rw [hβ_inv, hqHalf_eq, ← mul_assoc, ← map_mul]
  refine congrArg (1 - ·) (congrArg (· * X) (congrArg C ?_))
  calc
    (qHalfR : ℂ)⁻¹ * (((αw j)⁻¹ : ℂˣ) : ℂ) * ((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1))
      = (((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1)) * (qHalfR : ℂ)⁻¹) *
          (((αw j)⁻¹ : ℂˣ) : ℂ) := by ring
    _ = (qHalfR : ℂ) * (((αw j)⁻¹ : ℂˣ) : ℂ) := by rw [hsqC]

/-- Variable-scaling identity `(unramifiedSatakeInvPoly γ).comp (C c * X)` for Satake tuples. -/
theorem unramifiedSatakeInvPoly_comp_C_mul_X {n : ℕ} (c : ℂ) (γ : Fin n → ℂ) :
    (unramifiedSatakeInvPoly γ).comp (C c * X) =
      unramifiedSatakeInvPoly (fun j ↦ c * γ j) := by
  rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, map_mul]; ring

/-- Nonzero scaling preserves equality of `unramifiedSatakeInvPoly`. -/
theorem unramifiedSatakeInvPoly_scale_inj {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    (α₁ α₂ : Fin n → ℂ) :
    unramifiedSatakeInvPoly (fun j ↦ q * α₁ j) =
      unramifiedSatakeInvPoly (fun j ↦ q * α₂ j) ↔
      unramifiedSatakeInvPoly α₁ = unramifiedSatakeInvPoly α₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [← unramifiedSatakeInvPoly_comp_C_mul_X q α₁,
      ← unramifiedSatakeInvPoly_comp_C_mul_X q α₂, h]⟩
  have h1 := congrArg (fun P : ℂ[X] ↦ P.comp (C q⁻¹ * X)) h
  rwa [unramifiedSatakeInvPoly_comp_C_mul_X, unramifiedSatakeInvPoly_comp_C_mul_X,
    show (fun j ↦ q⁻¹ * (q * α₁ j)) = α₁ from funext fun j ↦ inv_mul_cancel_left₀ hq (α₁ j),
    show (fun j ↦ q⁻¹ * (q * α₂ j)) = α₂ from funext fun j ↦ inv_mul_cancel_left₀ hq (α₂ j)]
    at h1

/-- Symmetric conjugate-place Satake polynomial identity at $v$ in terms of $\alpha_{v^c}^{-1}$. -/
theorem unramifiedSatakeInvPoly_conjPrime_symm {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} {S : Finset (HeightOneSpectrum (𝓞 E))}
    {α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ}
    (hcsd : ConjSelfDualSatake S α) {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S) (hvc : conjPrime E v ∉ S) :
    unramifiedSatakeInvPoly (fun j ↦ (α v j : ℂ)) =
      unramifiedSatakeInvPoly (fun j ↦ (((α (conjPrime E v) j)⁻¹ : ℂˣ) : ℂ)) := by
  simpa only [conjPrime_conjPrime] using hcsd (conjPrime E v) hvc (by rwa [conjPrime_conjPrime])

/-- **Determinant Satake Inversion Law**: under `ConjSelfDualSatake S α`, the product of Satake
parameters at $v^c$ is the inverse of the product of Satake parameters at $v$. -/
theorem prod_satakeParam_conjPrime {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 E))}
    {α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ}
    (hcsd : ConjSelfDualSatake S α) {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S) (hvc : conjPrime E v ∉ S) :
    (∏ j : Fin n, (α (conjPrime E v) j : ℂ)) = (∏ j : Fin n, (α v j : ℂ))⁻¹ := by
  have hcoeff := congrArg (fun P : ℂ[X] ↦ P.coeff n) (hcsd v hv hvc)
  rw [coeff_top_unramifiedSatakeInvPoly, coeff_top_unramifiedSatakeInvPoly] at hcoeff
  have hsign : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)
  rw [mul_left_cancel₀ hsign hcoeff, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ Units.val_inv_eq_inv_val (α v j)

/-- **Frobenius-Normalized Conjugate-Place Euler Polynomial Duality**: under
`ConjSelfDualSatake S α`, `frobNormalizedSatakePoly (conjPrime E v) α` is obtained from
`frobNormalizedSatakePoly v α` via `dualEulerPoly` at scale $N(v)^{n - 1}$. -/
theorem frobNormalizedSatakePoly_conjPrime {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} {S : Finset (HeightOneSpectrum (𝓞 E))}
    {α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ}
    (hcsd : ConjSelfDualSatake S α) {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S) (hvc : conjPrime E v ∉ S) :
    frobNormalizedSatakePoly (conjPrime E v) α =
      dualEulerPoly n ((Ideal.absNorm v.asIdeal : ℂ) ^ ((n : ℤ) - 1))
        (frobNormalizedSatakePoly v α) := by
  rw [frobNormalizedSatakePoly_def, frobNormalizedSatakePoly_def, absNorm_conjPrime,
    dualEulerPoly_unramifiedSatakeInvPoly]
  exact (unramifiedSatakeInvPoly_scale_inj (absNorm_halfShift_ne_zero v n) _ _).mpr
    (hcsd v hv hvc)

/-- **Rational $\overline{\mathbb{Q}}[X]$ Conjugate-Place Duality**: if $Q_v, Q_{v^c} \in
\overline{\mathbb{Q}}[X]$ map via $i_\infty$ to `frobNormalizedSatakePoly` at $v$ and $v^c$ under
`ConjSelfDualSatake S α`, then $Q_{v^c} = \mathrm{dualEulerPoly}_n(N(v)^{n - 1}, Q_v)$. -/
theorem rationalSatakePoly_conjPrime_eq_dualEulerPoly {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} (i_inf : AlgebraicClosure ℚ →+* ℂ)
    {S : Finset (HeightOneSpectrum (𝓞 E))}
    {α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ}
    (hcsd : ConjSelfDualSatake S α) {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S) (hvc : conjPrime E v ∉ S)
    {Qv Qvc : (AlgebraicClosure ℚ)[X]}
    (hQv : Qv.map i_inf = frobNormalizedSatakePoly v α)
    (hQvc : Qvc.map i_inf = frobNormalizedSatakePoly (conjPrime E v) α) :
    Qvc = dualEulerPoly n ((Ideal.absNorm v.asIdeal : AlgebraicClosure ℚ) ^ ((n : ℤ) - 1)) Qv :=
  Polynomial.map_injective i_inf i_inf.injective <| by
    rw [hQvc, map_dualEulerPoly, map_zpow₀, map_natCast, hQv,
      frobNormalizedSatakePoly_conjPrime hcsd hv hvc]

end ConjugatePlaceDuality

/-! ### 3. Public Constructor Helpers for Local $v \nmid \ell$ and $v \mid \ell$ Compatibility -/

section LocalGlobalAssemblyHelpers

/-- Canonical $k$-linear representation on $k^n$ (`Fin n → k`) attached to $\rho : G \to
\mathrm{GL}_n(k)$, definitionally matching `AutomorphicForm.glToRepresentation`. -/
@[expose] def glToLinRep {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) : Representation k G (Fin n → k) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) k)
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Matrix.toLin'_mul]

/-- Pointwise matrix-vector evaluation of `glToLinRep`. -/
@[simp, grind =]
theorem glToLinRep_apply {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) (v : Fin n → k) :
    glToLinRep ρ g v = (ρ g : Matrix (Fin n) (Fin n) k).mulVec v :=
  rfl

private lemma liesOver_under_intermediate {E : Type*} [Field E]
    (L : IntermediateField E (AlgebraicClosure E))
    (Q : Ideal (𝓞 (AlgebraicClosure E))) (p : Ideal (𝓞 E)) [Q.LiesOver p] :
    (Q.under (𝓞 L)).LiesOver p :=
  ⟨(Ideal.LiesOver.over (P := Q) (p := p)).trans (Ideal.under_under (B := 𝓞 L) Q).symm⟩

private lemma algebraMap_mapRingHom_incl {E : Type*} [Field E]
    {M₁ M₂ : FiniteGaloisIntermediateField E (AlgebraicClosure E)} (h : M₁ ≤ M₂) (x : 𝓞 M₁) :
    algebraMap (𝓞 M₂) (𝓞 (AlgebraicClosure E))
        (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x) =
      algebraMap (𝓞 M₁) (𝓞 (AlgebraicClosure E)) x :=
  Subtype.ext rfl

private lemma mapRingHom_incl_mem_under {E : Type*} [Field E]
    {M₁ M₂ : FiniteGaloisIntermediateField E (AlgebraicClosure E)} (h : M₁ ≤ M₂)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) (x : 𝓞 M₁) :
    NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x ∈
      Q.under (𝓞 M₂) ↔ x ∈ Q.under (𝓞 M₁) := by
  simp only [Ideal.mem_under, algebraMap_mapRingHom_incl]

private lemma mapRingHom_incl_restrictNormal_smul {E : Type*} [Field E]
    {M₁ M₂ : FiniteGaloisIntermediateField E (AlgebraicClosure E)} (h : M₁ ≤ M₂)
    (σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (x : 𝓞 M₁) :
    NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom
        (σ.restrictNormal M₁ • x) =
      σ.restrictNormal M₂ •
        NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x := by
  have hinj : Function.Injective (algebraMap (𝓞 M₂) (𝓞 (AlgebraicClosure E))) := fun _ _ hab ↦ by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (Subtype.val : 𝓞 (AlgebraicClosure E) → AlgebraicClosure E) hab
  apply hinj
  rw [algebraMap_mapRingHom_incl, NumberField.algebraMap_restrictNormal_smul,
    NumberField.algebraMap_restrictNormal_smul, algebraMap_mapRingHom_incl]

private lemma exists_smul_eq_of_liesOver_heightOneSpectrum {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (Q₁ Q₂ : Ideal (𝓞 (AlgebraicClosure E)))
    [Q₁.IsPrime] [Q₂.IsPrime] (hQ₁ : Q₁.LiesOver w.asIdeal) (hQ₂ : Q₂.LiesOver w.asIdeal) :
    ∃ σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E, σ • Q₁ = Q₂ := by
  have : w.asIdeal.IsPrime := w.isPrime
  have : Q₁.LiesOver w.asIdeal := hQ₁
  have : Q₂.LiesOver w.asIdeal := hQ₂
  let S : FiniteGaloisIntermediateField E (AlgebraicClosure E) →
      Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :=
    fun L ↦ {σ | σ.restrictNormal L • Q₁.under (𝓞 L) = Q₂.under (𝓞 L)}
  have hclosed : ∀ L, IsClosed (S L) := fun L ↦
    (isClosed_discrete {τ : L ≃ₐ[E] L | τ • Q₁.under (𝓞 L) = Q₂.under (𝓞 L)}).preimage
      (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
  have hanti : Antitone S := fun M₁ M₂ h σ hσ ↦ by
    ext x
    have hinv₁ : (σ.restrictNormal M₁)⁻¹ = σ⁻¹.restrictNormal M₁ :=
      (map_inv (AlgEquiv.restrictNormalHom M₁.toIntermediateField) σ).symm
    have hinv₂ : (σ.restrictNormal M₂)⁻¹ = σ⁻¹.restrictNormal M₂ :=
      (map_inv (AlgEquiv.restrictNormalHom M₂.toIntermediateField) σ).symm
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← mapRingHom_incl_mem_under h Q₁, hinv₁,
      mapRingHom_incl_restrictNormal_smul h σ⁻¹ x, ← hinv₂,
      ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ, mapRingHom_incl_mem_under h Q₂]
  have hne : ∀ L, (S L).Nonempty := fun L ↦ by
    have : FiniteDimensional ℚ L := Module.Finite.trans E L
    have : NumberField L := ⟨⟩
    have : (Q₁.under (𝓞 L)).LiesOver w.asIdeal :=
      liesOver_under_intermediate L.toIntermediateField Q₁ w.asIdeal
    have : (Q₂.under (𝓞 L)).LiesOver w.asIdeal :=
      liesOver_under_intermediate L.toIntermediateField Q₂ w.asIdeal
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      w.asIdeal (Q₁.under (𝓞 L)) (Q₂.under (𝓞 L)) (L ≃ₐ[E] L)
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) τ
    exact ⟨σ, by change AlgEquiv.restrictNormalHom L.toIntermediateField σ • _ = _; rw [hσ, hτ]⟩
  obtain ⟨σ, hσ_mem⟩ := CompactSpace.iInter_nonempty hclosed fun s ↦ by
    obtain ⟨σ₀, hσ₀⟩ := hne (s.sup id)
    exact ⟨σ₀, Set.mem_iInter₂.mpr fun L hL ↦ hanti (s.le_sup (f := id) hL) hσ₀⟩
  have hσ := Set.mem_iInter.mp hσ_mem
  refine ⟨σ, Ideal.ext fun x ↦ ?_⟩
  let L := FiniteGaloisIntermediateField.adjoin E {(x : AlgebraicClosure E)}
  let xL : 𝓞 L :=
    ⟨⟨(x : AlgebraicClosure E), FiniteGaloisIntermediateField.subset_adjoin E _ rfl⟩,
      (isIntegral_algebraMap_iff (A := L) (B := AlgebraicClosure E)).mp x.2⟩
  have hxL : algebraMap (𝓞 L) (𝓞 (AlgebraicClosure E)) xL = x := Subtype.ext rfl
  have hinv : (σ.restrictNormal L)⁻¹ = σ⁻¹.restrictNormal L :=
    (map_inv (AlgEquiv.restrictNormalHom L.toIntermediateField) σ).symm
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hxL,
    ← NumberField.algebraMap_restrictNormal_smul, ← hinv, ← Ideal.mem_under,
    ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ L, Ideal.mem_under]

private lemma unramified_and_charpolyRev_forall_above {E k : Type*} [Field E] [NumberField E]
    [CommRing k] {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) k) (P : k[X])
    {Q₀ : Ideal (𝓞 (AlgebraicClosure E))} (hQ₀p : Q₀.IsPrime) (hQ₀l : Q₀.LiesOver w.asIdeal)
    {σ₀ : Field.absoluteGaloisGroup E}
    (hunram₀ : Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker)
    (hfrob₀ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ₀ Q₀)
    (hchar₀ : (glToLinRep ρ σ₀).projectiveCharpolyRev = P)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
    Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
      ∀ σ : Field.absoluteGaloisGroup E,
        IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
        (glToLinRep ρ σ).projectiveCharpolyRev = P := by
  have : Q₀.IsPrime := hQ₀p
  have : Q₀.LiesOver w.asIdeal := hQ₀l
  obtain ⟨τ, hτQ⟩ := exists_smul_eq_of_liesOver_heightOneSpectrum w Q₀ Q hQ₀l inferInstance
  let τ_abs : Field.absoluteGaloisGroup E := τ
  let σ₀' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ₀
  change IsArithFrobAt (𝓞 E) σ₀' Q₀ at hfrob₀
  have hinertia : Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker := by
    intro γ hγ
    let γ_abs : Field.absoluteGaloisGroup E := γ
    have hconj : τ⁻¹ * γ * τ ∈ Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) := by
      rw [Ideal.mem_inertia] at hγ ⊢
      intro x
      have hx := hγ (τ • x); rw [← hτQ] at hx
      have hmem := Ideal.mem_pointwise_smul_iff_inv_smul_mem.mp hx
      rwa [smul_sub, inv_smul_smul, ← mul_smul, ← mul_smul] at hmem
    have hker : ρ (τ_abs⁻¹ * γ_abs * τ_abs) = 1 := hunram₀ hconj
    rw [map_mul, map_mul, map_inv] at hker
    change ρ γ_abs = 1
    simpa [mul_assoc] using congrArg (fun u ↦ ρ τ_abs * u * (ρ τ_abs)⁻¹) hker
  refine ⟨hinertia, fun σ hσ ↦ ?_⟩
  let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
  change IsArithFrobAt (𝓞 E) σ' Q at hσ
  let σ₁' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := τ * σ₀' * τ⁻¹
  let σ₁ : Field.absoluteGaloisGroup E := τ_abs * σ₀ * τ_abs⁻¹
  have hσ₁_frob : IsArithFrobAt (𝓞 E) σ₁' Q := hτQ ▸ (isArithFrobAt_conj_iff τ σ₀' Q₀).mpr hfrob₀
  have hk : ρ (σ⁻¹ * σ₁) = 1 := hinertia ((IsArithFrobAt.iff_inv_mul_mem_inertia hσ).mp hσ₁_frob)
  rw [map_mul, map_inv] at hk
  have hlin_eq : glToLinRep ρ σ = glToLinRep ρ σ₁ := by
    ext v i; simp [glToLinRep_apply, inv_mul_eq_one.mp hk]
  rw [hlin_eq, Representation.projectiveCharpolyRev_conj_group (glToLinRep ρ) σ₀ τ_abs, hchar₀]

private lemma coeff_zero_pow_eq_one {R : Type*} [CommRing R] {P : R[X]} (hP0 : P.coeff 0 = 1) :
    ∀ d : ℕ, (P ^ d).coeff 0 = 1
  | 0 => by simp
  | d + 1 => by rw [pow_succ, mul_coeff_zero, coeff_zero_pow_eq_one hP0 d, hP0, mul_one]

/-- **Constant-One Polynomial $m$-th Root Uniqueness**: over an additive-torsion-free commutative
ring $R$, if $1 \le m$, $P(0) = Q(0) = 1$, and $P^m = Q^m$, then $P = Q$. -/
theorem eq_of_pow_eq_of_coeff_zero_eq_one {R : Type*} [CommRing R] [IsAddTorsionFree R]
    {m : ℕ} (hm : 1 ≤ m) {P Q : R[X]} (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hpow : P ^ m = Q ^ m) : P = Q := by
  have hsum_c0 :
      ∀ r : ℕ, (∑ i ∈ Finset.range r, P ^ i * Q ^ (m - 1 - i)).coeff 0 = (r : R) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, coeff_add, ih, mul_coeff_zero,
        coeff_zero_pow_eq_one hP0, coeff_zero_pow_eq_one hQ0, mul_one, Nat.cast_add, Nat.cast_one]
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k'
    · exact hP0.trans hQ0.symm
    · obtain ⟨D, hD⟩ : X ^ (k' + 1) ∣ (P - Q) :=
        X_pow_dvd_iff.mpr fun d hd ↦ by rw [coeff_sub, sub_eq_zero]; exact ih d hd
      have hD0 : D.coeff 0 = P.coeff (k' + 1) - Q.coeff (k' + 1) := by
        have hc := congrArg (fun f : R[X] ↦ f.coeff (0 + (k' + 1))) hD
        rw [coeff_X_pow_mul D (k' + 1) 0, zero_add, coeff_sub] at hc; exact hc.symm
      let S : R[X] := ∑ i ∈ Finset.range m, P ^ i * Q ^ (m - 1 - i)
      have hgeom : (P - Q) * S = P ^ m - Q ^ m :=
        (mul_comm (P - Q) S).trans (geom_sum₂_mul P Q m)
      rw [hpow, sub_self, hD, mul_assoc] at hgeom
      have hc0 : (D * S).coeff 0 = 0 := by
        have hc := congrArg (fun f : R[X] ↦ f.coeff (0 + (k' + 1))) hgeom
        rwa [coeff_X_pow_mul (D * S) (k' + 1) 0, zero_add, coeff_zero] at hc
      rw [mul_coeff_zero, hD0, hsum_c0 m, mul_comm, ← nsmul_eq_mul] at hc0
      exact sub_eq_zero.mp ((nsmul_eq_zero_iff_right (by omega : m ≠ 0)).mp hc0)

/-- Public local decomposition subgroup
$D_{\tau_\ell} = \mathrm{Gal}(\overline{\mathbb{Q}}_\ell / \mathbb{Q}_\ell(\tau_\ell(E))) \le
G_{\mathbb{Q}_\ell}$ attached to $\tau_\ell : E \to+* \overline{\mathbb{Q}}_\ell$, definitionally
matching the internal decomposition subgroup of `PolarizedGalois`. -/
@[expose] def localDecompSubgroup {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ) :
    Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]) :=
  (IntermediateField.adjoin ℚ_[ℓ]
    (Set.range fun i ↦ τ_ℓ (Module.finBasis ℚ E i))).fixingSubgroup

/-- Every $g \in D_{\tau_\ell}$ fixes $\tau_\ell(x)$ for all $x \in E$. -/
theorem localDecompSubgroup_fixes_embedding {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    {g : Field.absoluteGaloisGroup ℚ_[ℓ]} (hg : g ∈ localDecompSubgroup ℓ τ_ℓ)
    (x : E) :
    AlgEquiv.toRingEquiv g (τ_ℓ x) = τ_ℓ x := by
  let gEq : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ] := g
  change gEq (τ_ℓ x) = τ_ℓ x
  let b := Module.finBasis ℚ E
  rw [← b.sum_repr x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, map_mul, map_ratCast]
  congr 1
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg (τ_ℓ (b i))
    (IntermediateField.subset_adjoin ℚ_[ℓ] _ ⟨i, rfl⟩)

/-- Public local-to-global Galois restriction homomorphism
$D_{\tau_\ell} \to* \mathrm{Gal}(\overline{E}/E)$ along an $E$-algebra extension
$\mathrm{ext}_\tau : \overline{E} \to_{\mathrm{alg}} \overline{\mathbb{Q}}_\ell$, definitionally
matching the internal restriction homomorphism of `PolarizedGalois`. -/
@[expose] def localDecompToGlobal {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ) :
    localDecompSubgroup ℓ τ_ℓ →* Field.absoluteGaloisGroup E where
  toFun g :=
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    ext_τ.restrictNormalHom
      { (g.1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := fun x ↦ localDecompSubgroup_fixes_embedding ℓ τ_ℓ g.2 x }
  map_one' := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let g1 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { ((1 : localDecompSubgroup ℓ τ_ℓ).1 :
          AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := fun x ↦ localDecompSubgroup_fixes_embedding ℓ τ_ℓ (Subgroup.one_mem _) x }
    change (ext_τ.restrictNormalHom g1 : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) = 1
    rw [show g1 = 1 from AlgEquiv.ext fun _ ↦ rfl, map_one]
  map_mul' g₁ g₂ := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let g12 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { ((g₁ * g₂).1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := fun x ↦ localDecompSubgroup_fixes_embedding ℓ τ_ℓ (g₁ * g₂).2 x }
    let g1 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { (g₁.1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := fun x ↦ localDecompSubgroup_fixes_embedding ℓ τ_ℓ g₁.2 x }
    let g2 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { (g₂.1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := fun x ↦ localDecompSubgroup_fixes_embedding ℓ τ_ℓ g₂.2 x }
    change (ext_τ.restrictNormalHom g12 : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) =
      ext_τ.restrictNormalHom g1 * ext_τ.restrictNormalHom g2
    rw [show g12 = g1 * g2 from AlgEquiv.ext fun _ ↦ rfl, map_mul]

/-- Public local $\mathbb{Q}_\ell$-linear representation on $L^n$ (`Fin n → L`) attached to a
global $L$-descent $\rho_L : \mathrm{Gal}(\overline{E}/E) \to* \mathrm{GL}_n(L)$, definitionally
matching the internal local representation of `PolarizedGalois`. -/
@[expose] def localDecompQellRep {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L) :
    Representation ℚ_[ℓ] (localDecompSubgroup ℓ τ_ℓ) (Fin n → L) where
  toFun g :=
    (Matrix.toLin' (ρ_L (localDecompToGlobal ℓ τ_ℓ ext_τ g) :
      Matrix (Fin n) (Fin n) L)).restrictScalars ℚ_[ℓ]
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Matrix.toLin'_mul]

/-- Pointwise evaluation of `localDecompQellRep`. -/
@[simp, grind =]
theorem localDecompQellRep_apply {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L)
    (g : localDecompSubgroup ℓ τ_ℓ) (v : Fin n → L) :
    localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L g v =
      (ρ_L (localDecompToGlobal ℓ τ_ℓ ext_τ g) : Matrix (Fin n) (Fin n) L).mulVec v :=
  rfl

/-- Multiplicity-$m$ direct-power representation `Fin m → V` of $\rho_0$. -/
@[expose] def piRep {G F V : Type*} [Group G] [CommRing F] [AddCommGroup V] [Module F V] (m : ℕ)
    (ρ₀ : Representation F G V) : Representation F G (Fin m → V) where
  toFun g := LinearMap.piMap (fun _ : Fin m ↦ ρ₀ g)
  map_one' := by ext f i; simp
  map_mul' _ _ := by ext f i; simp

/-- Pointwise evaluation of `piRep`. -/
@[simp, grind =]
theorem piRep_apply {G F V : Type*} [Group G] [CommRing F] [AddCommGroup V] [Module F V] (m : ℕ)
    (ρ₀ : Representation F G V) (g : G) (f : Fin m → V) (i : Fin m) :
    piRep m ρ₀ g f i = ρ₀ g (f i) :=
  rfl

/-- Fontaine period-admissibility multiplicity equivalence for `piRep m ρ₀` ($1 \le m$). -/
theorem isPeriodAdmissible_pi_iff {G F B V : Type*} [Group G] [Field F] [Field B] [Algebra F B]
    [MulSemiringAction G B] [SMulCommClass G F B] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {m : ℕ} (hm : 1 ≤ m) (ρ₀ : Representation F G V) :
    PadicHodge.IsPeriodAdmissible B (piRep m ρ₀) ↔ PadicHodge.IsPeriodAdmissible B ρ₀ := by
  let E₀ := PadicHodge.periodFixedField G F B
  let fwd : B ⊗[F] (Fin m → V) →ₗ[B] (Fin m → B ⊗[F] V) :=
    LinearMap.pi fun i : Fin m ↦
      TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B)
        (LinearMap.proj i : (Fin m → V) →ₗ[F] V)
  let bwd : (Fin m → B ⊗[F] V) →ₗ[F] B ⊗[F] (Fin m → V) :=
    ∑ i : Fin m,
      (TensorProduct.map (LinearMap.id : B →ₗ[F] B)
        (LinearMap.single F (fun _ : Fin m ↦ V) i)).comp (LinearMap.proj i)
  have hleft_map : bwd.comp (fwd.restrictScalars F) = LinearMap.id :=
    TensorProduct.ext' fun _ _ ↦ by
      simp only [bwd, fwd, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.coe_restrictScalars, LinearMap.proj_apply, LinearMap.pi_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.single_apply]
      rw [← TensorProduct.tmul_sum, Finset.univ_sum_single]
  have hleft : ∀ z : B ⊗[F] (Fin m → V), bwd (fwd z) = z := LinearMap.congr_fun hleft_map
  have hfwd_single : ∀ (i j : Fin m) (w : B ⊗[F] V),
      fwd (TensorProduct.map (LinearMap.id : B →ₗ[F] B)
        (LinearMap.single F (fun _ : Fin m ↦ V) i) w) j =
        if j = i then w else 0 := fun i j w ↦ by
    let lhsMap : B ⊗[F] V →ₗ[F] B ⊗[F] V :=
      (LinearMap.proj j).comp ((fwd.restrictScalars F).comp
        (TensorProduct.map (LinearMap.id : B →ₗ[F] B) (LinearMap.single F (fun _ ↦ V) i)))
    let rhsMap : B ⊗[F] V →ₗ[F] B ⊗[F] V := if j = i then LinearMap.id else 0
    have heq : lhsMap = rhsMap := TensorProduct.ext' fun _ _ ↦ by
      by_cases hji : j = i <;> simp [lhsMap, rhsMap, fwd, hji]
    have hw := LinearMap.congr_fun heq w
    by_cases hji : j = i <;> simpa [lhsMap, rhsMap, hji] using hw
  have hright : ∀ h : Fin m → B ⊗[F] V, fwd (bwd h) = h := fun h ↦ funext fun j ↦ by
    simp only [bwd, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
      Finset.sum_apply, hfwd_single, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdiag : ∀ (g : G) (z : B ⊗[F] (Fin m → V)) (i : Fin m),
      fwd (PadicHodge.periodDiagLin B (piRep m ρ₀) g z) i =
        PadicHodge.periodDiagLin B ρ₀ g (fwd z i) := fun g z i ↦
    LinearMap.congr_fun (TensorProduct.ext' (R := F) fun _ _ ↦ rfl :
      (LinearMap.proj i).comp ((fwd.restrictScalars F).comp
        (PadicHodge.periodDiagLin B (piRep m ρ₀) g)) =
      (PadicHodge.periodDiagLin B ρ₀ g).comp ((LinearMap.proj i).comp (fwd.restrictScalars F))) z
  let dieuEquiv : PadicHodge.fontaineDieudonne B (piRep m ρ₀) ≃ₗ[E₀]
      (Fin m → PadicHodge.fontaineDieudonne B ρ₀) :=
    { toFun d i := ⟨fwd d.1 i, fun g ↦ by rw [← hdiag g d.1 i, d.2 g]⟩
      map_add' _ _ := funext fun _ ↦ Subtype.ext (by simp)
      map_smul' c d := funext fun i ↦ Subtype.ext <| by
        change fwd ((c : B) • d.1) i = (c : B) • (fwd d.1 i); rw [fwd.map_smul, Pi.smul_apply]
      invFun h := ⟨bwd (fun i ↦ (h i).1), fun g ↦ by
        apply (LinearEquiv.ofBijective (fwd.restrictScalars F)
          ⟨Function.LeftInverse.injective hleft,
            Function.RightInverse.surjective hright⟩).injective
        ext i
        change fwd (PadicHodge.periodDiagLin B (piRep m ρ₀) g (bwd fun j ↦ (h j).1)) i =
          fwd (bwd fun j ↦ (h j).1) i
        rw [hdiag, hright]; exact (h i).2 g⟩
      left_inv d := Subtype.ext (hleft d.1)
      right_inv h := funext fun i ↦ Subtype.ext (congrFun (hright (fun j ↦ (h j).1)) i) }
  have _ : FiniteDimensional E₀ (PadicHodge.fontaineDieudonne B ρ₀) :=
    PadicHodge.finiteDimensional_fontaineDieudonne B ρ₀
  have _ : Module.Free E₀ (PadicHodge.fontaineDieudonne B ρ₀) :=
    @Module.Free.of_divisionRing E₀ (PadicHodge.fontaineDieudonne B ρ₀)
      (SubfieldClass.toDivisionRing E₀) _ _
  have _ : Module.Free F V := Module.Free.of_divisionRing F V
  have hfin_dieu : Module.finrank E₀ (PadicHodge.fontaineDieudonne B (piRep m ρ₀)) =
      m * Module.finrank E₀ (PadicHodge.fontaineDieudonne B ρ₀) := by
    rw [LinearEquiv.finrank_eq dieuEquiv, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_fin, smul_eq_mul]
  have hfin_V : Module.finrank F (Fin m → V) = m * Module.finrank F V := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [PadicHodge.isPeriodAdmissible_def, PadicHodge.isPeriodAdmissible_def, hfin_dieu, hfin_V]
  exact ⟨fun ⟨_, heq⟩ ↦ ⟨inferInstance, (Nat.mul_right_inj (by omega : m ≠ 0)).mp heq⟩,
    fun ⟨_, heq⟩ ↦ ⟨inferInstance, congrArg (m * ·) heq⟩⟩

/-- Inverse characteristic polynomial $\prod_{j = 0}^{n - 1} (1 - \beta_j X) \in K[X]$ over any
commutative ring $K$ (used over $\overline{\mathbb{Q}}$ for Frobenius Euler polynomials). -/
@[expose] def rationalInvPoly {K : Type*} [CommRing K] {n : ℕ} (β : Fin n → K) : K[X] :=
  ∏ j : Fin n, (1 - C (β j) * X)

/-- Definitional expansion of `rationalInvPoly`. -/
theorem rationalInvPoly_def {K : Type*} [CommRing K] {n : ℕ} (β : Fin n → K) :
    rationalInvPoly β = ∏ j : Fin n, (1 - C (β j) * X) :=
  rfl

/-- Constant-term normalization `(rationalInvPoly β).coeff 0 = 1`. -/
@[simp, grind =]
theorem coeff_zero_rationalInvPoly {K : Type*} [CommRing K] {n : ℕ} (β : Fin n → K) :
    (rationalInvPoly β).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, rationalInvPoly_def, Polynomial.eval_prod]; simp

/-- Mapping `rationalInvPoly β` along $\varphi : K \to+* \mathbb{C}$ recovers
`unramifiedSatakeInvPoly`. -/
theorem map_rationalInvPoly_eq_unramifiedSatakeInvPoly {K : Type*} [CommRing K] {n : ℕ}
    (φ : K →+* ℂ) (β : Fin n → K) :
    (rationalInvPoly β).map φ = unramifiedSatakeInvPoly (fun j ↦ φ (β j)) := by
  rw [rationalInvPoly_def, unramifiedSatakeInvPoly_def, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Exact public $v \nmid \ell$ unramified Frobenius compatibility clause of
`PolarizedGalois.IsPolarizedAutomorphicGaloisRep` (`@[expose]` for definitional `rfl` matching). -/
@[expose] def UnramifiedFrobeniusClause {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
    ∃ Qw : (AlgebraicClosure ℚ)[X],
      Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
        ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
        Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
        ∀ σ : Field.absoluteGaloisGroup E,
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
          (glToLinRep ρ σ).projectiveCharpolyRev = Qw.map i_ℓ

/-- Exact public $v \mid \ell$ Fontaine $B$-admissibility and $\mathbb{C}_\ell$-Hodge–Tate
diagonalization clause of `PolarizedGalois.IsPolarizedAutomorphicGaloisRep` (`@[expose]` for
definitional `rfl` matching). -/
@[expose] def SphericalAboveEllClause {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (B : Type*) [Field B] [Algebra ℚ_[ℓ] B]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) B]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ] B]
    (padicGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin n → ℤ)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  ∃ (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (_hL : FiniteDimensional ℚ_[ℓ] L)
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L),
    (∀ σ : Field.absoluteGaloisGroup E,
      Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ_L σ) = ρ σ) ∧
    ∀ (τ₀ : E →+* AlgebraicClosure ℚ),
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖(i_ℓ.comp τ₀) (x : E)‖ < 1) → w ∉ S) →
      let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀
      let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
      ∀ (ext_τ : AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ),
        PadicHodge.IsPeriodAdmissible B (localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L) ∧
        ∃ P : GL (Fin n) ℂ_[ℓ],
          ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
            (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) →
            ∀ hg : g ∈ localDecompSubgroup ℓ τ_ℓ,
              Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
                  (ρ (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)) *
                Matrix.GeneralLinearGroup.map (padicGal g).toRingHom P =
              P * diagonalGL (fun k : Fin n ↦
                Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
                  (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ]
                    (a (i_inf.comp τ₀) k + ((n : ℤ) - 1 - (k.1 : ℤ))) g))

/-- **Away-from-$\ell$ ($v \nmid \ell$) Constructor from Multiplicity-$m$ Frobenius Data**
(Shin 2011; Caraiani 2012): extracts the unique constant-one $m$-th root ($m \ge 1$) and transports
unramifiedness and the Frobenius characteristic polynomial from a single prime $Q_0 \mid w$ to all
primes $Q \mid w$ and all arithmetic Frobenii $\sigma$ in the exact public shape of
`PolarizedGalois`. -/
theorem mkUnramifiedFrobeniusClause_of_multiplicity {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {m n : ℕ} (hm : 1 ≤ m)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ))
    (hfrob_pow : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ Qw : (AlgebraicClosure ℚ)[X],
        Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
        ∃ Q₀ : Ideal (𝓞 (AlgebraicClosure E)), Q₀.IsPrime ∧ Q₀.LiesOver w.asIdeal ∧
          ∃ σ₀ : Field.absoluteGaloisGroup E,
            Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
            IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ₀ Q₀ ∧
            ((glToLinRep ρ σ₀).projectiveCharpolyRev) ^ m = (Qw.map i_ℓ) ^ m) :
    UnramifiedFrobeniusClause ℓ i_inf i_ℓ S α ρ := by
  intro w hw hℓw
  obtain ⟨Qw, hQw_inf, Q₀, hQ₀p, hQ₀l, σ₀, hunram₀, hfrob₀, hpow₀⟩ := hfrob_pow w hw hℓw
  have hQw0 : (Qw.map i_ℓ).coeff 0 = 1 := by
    have h0_inf : i_inf (Qw.coeff 0) = i_inf 1 := by
      rw [← coeff_map, hQw_inf, coeff_zero_unramifiedSatakeInvPoly, map_one]
    rw [coeff_map, i_inf.injective h0_inf, map_one]
  have hchar₀ : (glToLinRep ρ σ₀).projectiveCharpolyRev = Qw.map i_ℓ :=
    eq_of_pow_eq_of_coeff_zero_eq_one hm
      (LinearMap.coeff_projectiveCharpolyRev_zero _) hQw0 hpow₀
  exact ⟨Qw, hQw_inf, fun Q _ _ ↦
    unramified_and_charpolyRev_forall_above w ρ (Qw.map i_ℓ) hQ₀p hQ₀l hunram₀ hfrob₀ hchar₀ Q⟩

/-- **Away-from-$\ell$ Constructor Directly from Algebraic Satake Lifts $\beta_w \in
\overline{\mathbb{Q}}^n$**: builds $Q_w = \prod_j (1 - \beta_{w, j} X)$ and establishes
`UnramifiedFrobeniusClause`. -/
theorem mkUnramifiedFrobeniusClause_of_algebraicLifts {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {m n : ℕ} (hm : 1 ≤ m)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ))
    (hlifts : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ (βw : Fin n → AlgebraicClosure ℚ) (Q₀ : Ideal (𝓞 (AlgebraicClosure E))),
        Q₀.IsPrime ∧ Q₀.LiesOver w.asIdeal ∧
        (∀ j : Fin n, i_inf (βw j) =
          ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
        ∃ σ₀ : Field.absoluteGaloisGroup E,
          Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ₀ Q₀ ∧
          ((glToLinRep ρ σ₀).projectiveCharpolyRev) ^ m =
            ((rationalInvPoly βw).map i_ℓ) ^ m) :
    UnramifiedFrobeniusClause ℓ i_inf i_ℓ S α ρ := by
  refine mkUnramifiedFrobeniusClause_of_multiplicity ℓ hm i_inf i_ℓ S α ρ fun w hw hℓw ↦ ?_
  obtain ⟨βw, Q₀, hQp, hQl, hβ, σ₀, hunram₀, hfrob₀, hpow₀⟩ := hlifts w hw hℓw
  refine ⟨rationalInvPoly βw, ?_, Q₀, hQp, hQl, σ₀, hunram₀, hfrob₀, hpow₀⟩
  rw [map_rationalInvPoly_eq_unramifiedSatakeInvPoly]
  exact congrArg unramifiedSatakeInvPoly (funext hβ)

/-- **Multiplicity-$m$ Descent of Local Fontaine $B$-Admissibility above $\ell$**: if the $m$-fold
isotypic sum `piRep m (localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L)` ($m \ge 1$) is $B$-admissible, then
`localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L` is $B$-admissible. -/
theorem isPeriodAdmissible_localDecompQellRep_of_multiplicity
    {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] {m n : ℕ} (hm : 1 ≤ m)
    (B : Type*) [Field B] [Algebra ℚ_[ℓ] B]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) B]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ] B]
    (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L)
    (hadm : PadicHodge.IsPeriodAdmissible B
      (piRep m (localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L))) :
    PadicHodge.IsPeriodAdmissible B (localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L) :=
  (isPeriodAdmissible_pi_iff hm (localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L)).mp hadm

/-- **$L$-Conjugation Invariance of Local Fontaine $B$-Admissibility above $\ell$**: if $\rho_2$ is
conjugate to $\rho_1$ by $M \in \mathrm{GL}_n(L)$, `localDecompQellRep` for $\rho_2$ is
$B$-admissible whenever that for $\rho_1$ is $B$-admissible. -/
theorem isPeriodAdmissible_localDecompQellRep_of_conjL
    {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (B : Type*) [Field B] [Algebra ℚ_[ℓ] B]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) B]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ] B]
    (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n) L}
    (M : GL (Fin n) L)
    (hconj : ∀ σ : Field.absoluteGaloisGroup E, ρ₂ σ = M * ρ₁ σ * M⁻¹)
    (hadm : PadicHodge.IsPeriodAdmissible B (localDecompQellRep ℓ τ_ℓ ext_τ L ρ₁)) :
    PadicHodge.IsPeriodAdmissible B (localDecompQellRep ℓ τ_ℓ ext_τ L ρ₂) := by
  let E₀ := PadicHodge.periodFixedField (localDecompSubgroup ℓ τ_ℓ) ℚ_[ℓ] B
  let eM : (Fin n → L) ≃ₗ[ℚ_[ℓ]] (Fin n → L) :=
    { (Matrix.toLin' M.val).restrictScalars ℚ_[ℓ] with
      invFun := (Matrix.toLin' (M⁻¹ : GL (Fin n) L).val).restrictScalars ℚ_[ℓ]
      left_inv := fun v ↦ by
        change (M⁻¹ : GL (Fin n) L).val.mulVec (M.val.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change M.val.mulVec ((M⁻¹ : GL (Fin n) L).val.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }
  let isoB : B ⊗[ℚ_[ℓ]] (Fin n → L) ≃ₗ[B] B ⊗[ℚ_[ℓ]] (Fin n → L) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) eM
  have hdiag : ∀ (g : localDecompSubgroup ℓ τ_ℓ) (z : B ⊗[ℚ_[ℓ]] (Fin n → L)),
      isoB (PadicHodge.periodDiagLin B (localDecompQellRep ℓ τ_ℓ ext_τ L ρ₁) g z) =
        PadicHodge.periodDiagLin B (localDecompQellRep ℓ τ_ℓ ext_τ L ρ₂) g (isoB z) := by
    intro g z
    let lMap := (isoB.toLinearMap.restrictScalars ℚ_[ℓ]).comp
      (PadicHodge.periodDiagLin B (localDecompQellRep ℓ τ_ℓ ext_τ L ρ₁) g)
    let rMap := (PadicHodge.periodDiagLin B (localDecompQellRep ℓ τ_ℓ ext_τ L ρ₂) g).comp
      (isoB.toLinearMap.restrictScalars ℚ_[ℓ])
    have heq : lMap = rMap := TensorProduct.ext' fun b v ↦ by
      have hcomb : eM (localDecompQellRep ℓ τ_ℓ ext_τ L ρ₁ g v) =
          localDecompQellRep ℓ τ_ℓ ext_τ L ρ₂ g (eM v) := by
        change M.val.mulVec ((ρ₁ (localDecompToGlobal ℓ τ_ℓ ext_τ g)).val.mulVec v) =
          (ρ₂ (localDecompToGlobal ℓ τ_ℓ ext_τ g)).val.mulVec (M.val.mulVec v)
        rw [hconj, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        congr 1; simp [Matrix.mul_assoc]
      simpa [lMap, rMap, isoB] using congrArg (fun w ↦ (g • b) ⊗ₜ[ℚ_[ℓ]] w) hcomb
    exact LinearMap.congr_fun heq z
  let dieuIso : PadicHodge.fontaineDieudonne B (localDecompQellRep ℓ τ_ℓ ext_τ L ρ₁) ≃ₗ[E₀]
      PadicHodge.fontaineDieudonne B (localDecompQellRep ℓ τ_ℓ ext_τ L ρ₂) :=
    { toFun d := ⟨isoB d.1, fun g ↦ by rw [← hdiag g d.1, d.2 g]⟩
      map_add' d₁ d₂ := Subtype.ext (map_add isoB d₁.1 d₂.1)
      map_smul' c d := Subtype.ext (isoB.map_smul (c : B) d.1)
      invFun d := ⟨isoB.symm d.1, fun g ↦ isoB.injective (by
        rw [hdiag g (isoB.symm d.1), isoB.apply_symm_apply, d.2 g])⟩
      left_inv d := Subtype.ext (isoB.symm_apply_apply d.1)
      right_inv d := Subtype.ext (isoB.apply_symm_apply d.1) }
  rw [PadicHodge.isPeriodAdmissible_def] at hadm ⊢
  rwa [LinearEquiv.finrank_eq dieuIso] at hadm

/-- **$L$-Conjugation Transport of Explicit $\mathbb{C}_\ell$-Semilinear Hodge–Tate Bases**: if
$\rho_2(\sigma) = M \rho_1(\sigma) M^{-1}$ over $L \subseteq \overline{\mathbb{Q}}_\ell$, left
multiplication by $M \in \mathrm{GL}_n(\mathbb{C}_\ell)$ preserves the semilinear Hodge–Tate
diagonalization cocycle on $G_{L \cdot E_{w_{\tau_0}}}$. -/
theorem hodgeTateBasis_of_conjL {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (padicGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (hcoe : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ),
      padicGal g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (AlgEquiv.toRingEquiv g x))
    (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n) L}
    (M : GL (Fin n) L)
    (hconj : ∀ σ : Field.absoluteGaloisGroup E, ρ₂ σ = M * ρ₁ σ * M⁻¹)
    (w_ht : Fin n → ℤ)
    {P₁ : GL (Fin n) ℂ_[ℓ]}
    (hP₁ : ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
      (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) →
      ∀ hg : g ∈ localDecompSubgroup ℓ τ_ℓ,
        Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
            (Matrix.GeneralLinearGroup.map L.val.toRingHom
              (ρ₁ (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩))) *
          Matrix.GeneralLinearGroup.map (padicGal g).toRingHom P₁ =
        P₁ * diagonalGL (fun k : Fin n ↦
          Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (w_ht k) g))) :
    ∃ P₂ : GL (Fin n) ℂ_[ℓ],
      ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
        (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) →
        ∀ hg : g ∈ localDecompSubgroup ℓ τ_ℓ,
          Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
              (Matrix.GeneralLinearGroup.map L.val.toRingHom
                (ρ₂ (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩))) *
            Matrix.GeneralLinearGroup.map (padicGal g).toRingHom P₂ =
          P₂ * diagonalGL (fun k : Fin n ↦
            Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (w_ht k) g)) := by
  let ιC : L →+* ℂ_[ℓ] := (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp L.val.toRingHom
  let MC : GL (Fin n) ℂ_[ℓ] := Matrix.GeneralLinearGroup.map ιC M
  refine ⟨MC * P₁, fun g hgL hg ↦ ?_⟩
  have hMC_fix : Matrix.GeneralLinearGroup.map (padicGal g).toRingHom MC = MC := by
    apply Units.ext; ext i j
    change padicGal g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (M.val i j).1) =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (M.val i j).1
    rw [hcoe, hgL (M.val i j).1 (M.val i j).2]
  have hmap_comp : ∀ u : GL (Fin n) L,
      Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
        (Matrix.GeneralLinearGroup.map L.val.toRingHom u) =
      Matrix.GeneralLinearGroup.map ιC u := fun _ ↦ Units.ext rfl
  rw [hconj, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hmap_comp M, map_mul, hMC_fix]
  set R₁ := Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
    (Matrix.GeneralLinearGroup.map L.val.toRingHom
      (ρ₁ (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)))
  set gP₁ := Matrix.GeneralLinearGroup.map (padicGal g).toRingHom P₁
  have hc1 : MC * R₁ * MC⁻¹ * (MC * gP₁) = MC * (R₁ * gP₁) := by simp [mul_assoc]
  rw [hc1, hP₁ g hgL hg, mul_assoc]

/-- **Spherical-above-$\ell$ ($v \mid \ell$) Public Constructor** (Caraiani 2012, Thm. 1.1):
packages an $L$-model $\rho_L$, $m$-fold $B$-admissibility ($m \ge 1$), and labeled Hodge–Tate
bases into `SphericalAboveEllClause`. -/
theorem mkAboveEllHodgeTateClause {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {m n : ℕ} (hm : 1 ≤ m) (B : Type*) [Field B] [Algebra ℚ_[ℓ] B]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) B]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ] B]
    (padicGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin n → ℤ) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (hL : FiniteDimensional ℚ_[ℓ] L)
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L)
    {ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hdesc : ∀ σ : Field.absoluteGaloisGroup E,
      Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ_L σ) = ρ σ)
    (hadm : ∀ (τ₀ : E →+* AlgebraicClosure ℚ),
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖(i_ℓ.comp τ₀) (x : E)‖ < 1) → w ∉ S) →
      let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀; let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
      ∀ (ext_τ : AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ),
        PadicHodge.IsPeriodAdmissible B (piRep m (localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L)))
    (hbasis : ∀ (τ₀ : E →+* AlgebraicClosure ℚ),
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖(i_ℓ.comp τ₀) (x : E)‖ < 1) → w ∉ S) →
      let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀; let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
      ∀ (ext_τ : AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ),
        ∃ P : GL (Fin n) ℂ_[ℓ], ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
          (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) → ∀ hg : g ∈ localDecompSubgroup ℓ τ_ℓ,
            Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
                (ρ (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)) *
              Matrix.GeneralLinearGroup.map (padicGal g).toRingHom P =
            P * diagonalGL (fun k : Fin n ↦ Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ]
                (a (i_inf.comp τ₀) k + ((n : ℤ) - 1 - (k.1 : ℤ))) g))) :
    SphericalAboveEllClause ℓ B padicGal i_inf i_ℓ a S ρ :=
  ⟨L, hL, ρ_L, hdesc, fun τ₀ hτ₀ ext_τ ↦
    ⟨isPeriodAdmissible_localDecompQellRep_of_multiplicity ℓ hm B (i_ℓ.comp τ₀) ext_τ L ρ_L
      (hadm τ₀ hτ₀ ext_τ), hbasis τ₀ hτ₀ ext_τ⟩⟩

/-- **Combined Shin–Caraiani Local-Global Assembly**: jointly packages
`UnramifiedFrobeniusClause` ($v \nmid \ell$) and `SphericalAboveEllClause` ($v \mid \ell$) from
multiplicity-$m$ ($m \ge 1$) Shimura cohomology data in the exact public conjunction shape required
by `PolarizedGalois`. -/
theorem assembleLocalGlobalClauses {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {m n : ℕ} (hm : 1 ≤ m) (B : Type*) [Field B] [Algebra ℚ_[ℓ] B]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) B]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ] B]
    (padicGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin n → ℤ) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (hL : FiniteDimensional ℚ_[ℓ] L)
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L)
    {ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hdesc : ∀ σ : Field.absoluteGaloisGroup E,
      Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ_L σ) = ρ σ)
    (hfrob_pow : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ Qw : (AlgebraicClosure ℚ)[X],
        Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
        ∃ Q₀ : Ideal (𝓞 (AlgebraicClosure E)), Q₀.IsPrime ∧ Q₀.LiesOver w.asIdeal ∧
          ∃ σ₀ : Field.absoluteGaloisGroup E,
            Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
            IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ₀ Q₀ ∧
            ((glToLinRep ρ σ₀).projectiveCharpolyRev) ^ m = (Qw.map i_ℓ) ^ m)
    (hadm : ∀ (τ₀ : E →+* AlgebraicClosure ℚ),
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖(i_ℓ.comp τ₀) (x : E)‖ < 1) → w ∉ S) →
      let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀; let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
      ∀ (ext_τ : AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ),
        PadicHodge.IsPeriodAdmissible B (piRep m (localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L)))
    (hbasis : ∀ (τ₀ : E →+* AlgebraicClosure ℚ),
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖(i_ℓ.comp τ₀) (x : E)‖ < 1) → w ∉ S) →
      let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀; let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
      ∀ (ext_τ : AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ),
        ∃ P : GL (Fin n) ℂ_[ℓ], ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
          (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) → ∀ hg : g ∈ localDecompSubgroup ℓ τ_ℓ,
            Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
                (ρ (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)) *
              Matrix.GeneralLinearGroup.map (padicGal g).toRingHom P =
            P * diagonalGL (fun k : Fin n ↦ Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ]
                (a (i_inf.comp τ₀) k + ((n : ℤ) - 1 - (k.1 : ℤ))) g))) :
    UnramifiedFrobeniusClause ℓ i_inf i_ℓ S α ρ ∧
      SphericalAboveEllClause ℓ B padicGal i_inf i_ℓ a S ρ :=
  ⟨mkUnramifiedFrobeniusClause_of_multiplicity ℓ hm i_inf i_ℓ S α ρ hfrob_pow,
    mkAboveEllHodgeTateClause ℓ hm B padicGal i_inf i_ℓ a S L hL ρ_L hdesc hadm hbasis⟩

end LocalGlobalAssemblyHelpers

end PaperLib.CaraianiLocalGlobal
