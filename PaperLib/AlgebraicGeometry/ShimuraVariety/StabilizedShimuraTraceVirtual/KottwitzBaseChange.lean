module

public import PaperLib.RepresentationTheory.HeckeAlgebra.SatakeGL
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import PaperLib.RingTheory.HabiroRing.QAnalogue
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kottwitz Base-Change Transfer and Spherical Hecke Algebra Identities

This module develops the algebraic core of Kottwitz's split-prime base-change transfer for the
spherical Hecke algebra of $\mathrm{GL}_n$, building directly on the Satake isomorphism
`HeckeAlgebra.AffineGL.satakeAlgEquiv` over an arbitrary commutative ring `R`, together with the
twisted-conjugacy norm map $N_r(\delta) = \delta \sigma(\delta) \cdots \sigma^{r-1}(\delta)$
and finite-group twisted/ordinary orbital sum compatibility. All results are proved under standard
Lean axioms.

## Main declarations

* `newtonPowerSumLaurent`, `elemSymmLaurent`: Newton power sums and elementary symmetric functions
  in `HeckeAlgebra.symmetricLaurent R n`.
* `laurentEval`, `satakeEval`, `satakeEval_comp_perm`: Satake evaluation homomorphism at unramified
  Satake parameters $\alpha : \mathrm{Fin}\, n \to R^\times$ and its $S_n$-invariance.
* `laurentFrobHom`, `baseChangeSatakeHom`, `baseChangeHeckeHom`,
  `baseChangeSatakeHom_newtonPowerSum_one`, `kottwitzTransferHecke`, `kottwitzPhiHecke`,
  `baseChangeHeckeHom_kottwitzPhiHecke`, `satakeEval_kottwitzTransferHecke`,
  `satakeEval_kottwitzTransferHecke_complex`: split-prime base-change homomorphism $b_r$, Kottwitz
  transfer functions, and the Satake eigenvalue theorem.
* `shiftedElemSymmHecke`, `minusculeHecke`, `shiftedElemSymmHecke_eq_smul_minusculeHecke`,
  `mul_shiftedElemSymmHecke_eq_sum`, `kottwitzTransferHecke_eq_mul_shiftedElemSymm`,
  `heckeCharPoly`, `heckeCharPoly_eq_prod`: minuscule Hecke operators, lifted Hecke-algebra Newton
  identities (general and explicit $r = 1, 2, 3$), and local Hecke/Euler polynomial factorization.
* `twistedNorm`, `twistedNorm_sigmaConj`, `isConj_twistedNorm_of_isSigmaConj`,
  `twistedOrbitalSum`, `orbitalSum`, `twistedOrbitalSum_comp_twistedNorm`,
  `card_smul_sum_sigmaConjOrbit_eq_of_matching`, `card_smul_weighted_sum_eq_of_matching`:
  twisted-conjugacy norm map and finite-group twisted/ordinary orbital sum compatibility.
* Explicit instantiated sanity witnesses over $\mathbb{Q}$ for $n = 2$ and $n = 3$, together with
  a negative sharpness witness distinguishing non-Weyl-conjugate Satake parameters.

## Source correspondence

* Companion TeX blueprint (`\label{sec:kottwitz-bc-transfer}`): `\label{def:kbt-symm-laurent}`,
  `\label{prop:kbt-satake-eval}`, `\label{thm:kbt-base-change}`,
  `\label{thm:kbt-newton-hecke}`, `\label{thm:kbt-euler-factor}`,
  `\label{thm:kbt-twisted-norm}`, and `\label{prop:kbt-witnesses}`.
-/

public section

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual

open AddMonoidAlgebra (single)
open HeckeAlgebra HeckeAlgebra.AffineGL HeckeAlgebra.FiniteGL

/-! ### 1. Symmetric Laurent Newton Power Sums and Elementary Symmetric Functions -/

section SymmetricLaurentFunctions
variable (R : Type*) [CommRing R]

/-- The `r`-th Newton power sum $p_r(X_0, \dots, X_{n-1}) = \sum_i X_i^r$ in
`symmetricLaurent R n`. -/
noncomputable def newtonPowerSumLaurent (n r : ℕ) : symmetricLaurent R n :=
  ⟨mvToLaurent R n (MvPolynomial.psum (Fin n) R r),
    mem_symmetricLaurent_iff.mpr fun w ↦ by
      rw [permActLaurent_mvToLaurent, MvPolynomial.psum_isSymmetric (Fin n) R r w]⟩

/-- The `j`-th elementary symmetric function $e_j(X_0, \dots, X_{n-1})$ in
`symmetricLaurent R n`. -/
noncomputable def elemSymmLaurent (n j : ℕ) : symmetricLaurent R n :=
  ⟨mvToLaurent R n (MvPolynomial.esymm (Fin n) R j),
    mem_symmetricLaurent_iff.mpr fun w ↦ by
      rw [permActLaurent_mvToLaurent, MvPolynomial.esymm_isSymmetric (Fin n) R j w]⟩

/-- Underlying Laurent polynomial of `newtonPowerSumLaurent`. -/
@[simp, grind =] theorem coe_newtonPowerSumLaurent (n r : ℕ) :
    (newtonPowerSumLaurent R n r : AddMonoidAlgebra R (Fin n → ℤ)) =
      mvToLaurent R n (MvPolynomial.psum (Fin n) R r) := by rfl

/-- Underlying Laurent polynomial of `elemSymmLaurent`. -/
@[simp, grind =] theorem coe_elemSymmLaurent (n j : ℕ) :
    (elemSymmLaurent R n j : AddMonoidAlgebra R (Fin n → ℤ)) =
      mvToLaurent R n (MvPolynomial.esymm (Fin n) R j) := by rfl

private theorem single_piSingle_pow {n : ℕ} (i : Fin n) (r : ℕ) :
    (single (Pi.single i (1 : ℤ) : Fin n → ℤ) (1 : R)) ^ r =
      single (Pi.single i (r : ℤ) : Fin n → ℤ) (1 : R) := by
  induction r with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ r ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
    simp [Nat.cast_add]

/-- Explicit monomial expansion of `newtonPowerSumLaurent R n r` in the Laurent algebra. -/
theorem coe_newtonPowerSumLaurent_eq_sum (n r : ℕ) :
    (newtonPowerSumLaurent R n r : AddMonoidAlgebra R (Fin n → ℤ)) =
      ∑ i : Fin n, single (Pi.single i (r : ℤ) : Fin n → ℤ) (1 : R) := by
  rw [coe_newtonPowerSumLaurent, MvPolynomial.psum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_pow, mvToLaurent_X, single_piSingle_pow]

/-- The degree-`0` Newton power sum in `n` variables equals `n`. -/
@[simp] theorem newtonPowerSumLaurent_zero (n : ℕ) :
    newtonPowerSumLaurent R n 0 = (n : symmetricLaurent R n) := by
  apply Subtype.ext
  rw [coe_newtonPowerSumLaurent, MvPolynomial.psum_zero, Fintype.card_fin, map_natCast]; simp

/-- The degree-`0` elementary symmetric Laurent polynomial equals `1`. -/
@[simp] theorem elemSymmLaurent_zero (n : ℕ) : elemSymmLaurent R n 0 = 1 := by
  apply Subtype.ext; rw [coe_elemSymmLaurent, MvPolynomial.esymm_zero, map_one]; rfl

/-- The degree-`1` elementary symmetric Laurent polynomial equals `newtonPowerSumLaurent R n 1`. -/
@[simp] theorem elemSymmLaurent_one (n : ℕ) :
    elemSymmLaurent R n 1 = newtonPowerSumLaurent R n 1 := by
  apply Subtype.ext
  rw [coe_elemSymmLaurent, coe_newtonPowerSumLaurent, MvPolynomial.esymm_one, MvPolynomial.psum_one]

/-- Every elementary symmetric Laurent polynomial of degree `j > n` vanishes. -/
theorem elemSymmLaurent_eq_zero_of_gt {n j : ℕ} (hj : n < j) : elemSymmLaurent R n j = 0 := by
  apply Subtype.ext
  rw [coe_elemSymmLaurent, MvPolynomial.esymm,
    Finset.powersetCard_eq_empty.mpr (by simpa using hj), Finset.sum_empty, map_zero]; rfl

/-- Explicit monomial-product sum for `elemSymmLaurent R n j`. -/
theorem coe_elemSymmLaurent_eq_sum (n j : ℕ) :
    (elemSymmLaurent R n j : AddMonoidAlgebra R (Fin n → ℤ)) =
      ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∏ i ∈ s, single (Pi.single i (1 : ℤ) : Fin n → ℤ) (1 : R) := by
  rw [coe_elemSymmLaurent, MvPolynomial.esymm, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ mvToLaurent_X i

end SymmetricLaurentFunctions

/-! ### 2. Satake Evaluation Homomorphism and Weyl Invariance -/

section SatakeEvaluation
variable {R : Type*} [CommRing R] {n : ℕ}

private def laurentEvalMonoidHom (α : Fin n → Rˣ) : Multiplicative (Fin n → ℤ) →* R where
  toFun μ := ∏ i : Fin n, ((α i ^ (Multiplicative.toAdd μ i) : Rˣ) : R)
  map_one' := by simp
  map_mul' μ ν := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul, Finset.prod_mul_distrib]

/-- Evaluation `R`-algebra homomorphism on Laurent polynomials at unramified Satake parameters
`α : Fin n → Rˣ`, mapping $X^\mu \mapsto \prod_i \alpha_i^{\mu_i}$. -/
noncomputable def laurentEval (α : Fin n → Rˣ) : AddMonoidAlgebra R (Fin n → ℤ) →ₐ[R] R :=
  AddMonoidAlgebra.liftNCAlgHom (AlgHom.id R R) (laurentEvalMonoidHom α) (fun _ _ ↦ Commute.all _ _)

/-- Action of `laurentEval α` on a single monomial `single μ c`. -/
@[simp, grind =] theorem laurentEval_single (α : Fin n → Rˣ) (μ : Fin n → ℤ) (c : R) :
    laurentEval α (single μ c) = c * ∏ i : Fin n, ((α i ^ μ i : Rˣ) : R) := by
  simp [laurentEval, laurentEvalMonoidHom]

/-- `laurentEval α` agrees with `MvPolynomial.eval` on polynomials embedded via `mvToLaurent`. -/
@[simp] theorem laurentEval_mvToLaurent (α : Fin n → Rˣ) (p : MvPolynomial (Fin n) R) :
    laurentEval α (mvToLaurent R n p) = MvPolynomial.eval (fun i ↦ (α i : R)) p := by
  have h : (laurentEval α).toRingHom.comp (mvToLaurent R n).toRingHom =
      MvPolynomial.eval (fun i ↦ (α i : R)) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ ?_)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      mvToLaurent_X, laurentEval_single, one_mul, MvPolynomial.eval_X]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact RingHom.congr_fun h p

/-- Equivariance of `laurentEval` under the $S_n$-action:
`laurentEval α (permActLaurent R w f) = laurentEval (α ∘ w) f`. -/
@[simp] theorem laurentEval_permActLaurent (α : Fin n → Rˣ) (w : Equiv.Perm (Fin n))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    laurentEval α (permActLaurent R w f) = laurentEval (α ∘ w) f := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add μ c g _ _ ih =>
    simp only [map_add, permActLaurent_single, laurentEval_single, ih]
    congr 2
    rw [← Equiv.prod_comp w]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [permActWeight_apply]

/-- Evaluation of `newtonPowerSumLaurent R n r` at Satake parameters `α`. -/
theorem laurentEval_newtonPowerSumLaurent (α : Fin n → Rˣ) (r : ℕ) :
    laurentEval α (newtonPowerSumLaurent R n r : AddMonoidAlgebra R (Fin n → ℤ)) =
      ∑ i : Fin n, (α i : R) ^ r := by
  rw [coe_newtonPowerSumLaurent, laurentEval_mvToLaurent, MvPolynomial.psum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Evaluation of `elemSymmLaurent R n j` at Satake parameters `α`. -/
theorem laurentEval_elemSymmLaurent (α : Fin n → Rˣ) (j : ℕ) :
    laurentEval α (elemSymmLaurent R n j : AddMonoidAlgebra R (Fin n → ℤ)) =
      MvPolynomial.eval (fun i ↦ (α i : R)) (MvPolynomial.esymm (Fin n) R j) := by
  rw [coe_elemSymmLaurent, laurentEval_mvToLaurent]

/-- Explicit subset-product formula for evaluating `elemSymmLaurent R n j` at `α`. -/
theorem laurentEval_elemSymmLaurent_eq_sum (α : Fin n → Rˣ) (j : ℕ) :
    laurentEval α (elemSymmLaurent R n j : AddMonoidAlgebra R (Fin n → ℤ)) =
      ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∏ i ∈ s, (α i : R) := by
  rw [laurentEval_elemSymmLaurent, MvPolynomial.esymm, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- The unramified Satake evaluation homomorphism
$\mathcal{H}^{\mathrm{sph}}_t(\mathrm{GL}_n) \to R$ at Satake parameters
`α : Fin n → Rˣ`. -/
noncomputable def satakeEval (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (α : Fin n → Rˣ) : SphericalHecke t n hu →ₐ[R] R :=
  (laurentEval α).comp
    ((symmetricLaurent R n).val.comp (satakeAlgEquiv t n hu).toAlgHom)

/-- Definitional formula for `satakeEval`. -/
@[simp, grind =] theorem satakeEval_apply (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (α : Fin n → Rˣ) (f : SphericalHecke t n hu) :
    satakeEval t n hu α f = laurentEval α (satakeAlgEquiv t n hu f).1 := by rfl

/-- Evaluating the inverse Satake transform of `g` at `α` recovers `laurentEval α g`. -/
@[grind =] theorem satakeEval_satakeAlgEquiv_symm (t : Rˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (α : Fin n → Rˣ) (g : symmetricLaurent R n) :
    satakeEval t n hu α ((satakeAlgEquiv t n hu).symm g) = laurentEval α g.1 := by
  simp [satakeEval_apply]

/-- **Weyl invariance of Satake evaluation**: permuting Satake parameters leaves `satakeEval`
unchanged. -/
theorem satakeEval_comp_perm (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (α : Fin n → Rˣ) (w : Equiv.Perm (Fin n)) (f : SphericalHecke t n hu) :
    satakeEval t n hu (α ∘ w) f = satakeEval t n hu α f := by
  rw [satakeEval_apply, satakeEval_apply, ← laurentEval_permActLaurent,
    mem_symmetricLaurent_iff.mp (satakeAlgEquiv t n hu f).2 w]

end SatakeEvaluation

/-! ### 3. Kottwitz Split-Prime Base-Change Homomorphism and Transfer Functions -/

section BaseChangeTransfer
variable {R : Type*} [CommRing R]

private def weightScaleAddHom (n r : ℕ) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun μ i := (r : ℤ) * μ i
  map_zero' := by ext i; simp
  map_add' μ ν := by ext i; simp [mul_add]

variable (R) in
/-- Frobenius power-raising `R`-algebra endomorphism on `AddMonoidAlgebra R (Fin n → ℤ)`,
mapping $X^\mu \mapsto X^{r\mu}$. -/
noncomputable def laurentFrobHom (n r : ℕ) :
    AddMonoidAlgebra R (Fin n → ℤ) →ₐ[R] AddMonoidAlgebra R (Fin n → ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (weightScaleAddHom n r)

/-- Action of `laurentFrobHom` on a single Laurent monomial. -/
@[simp, grind =] theorem laurentFrobHom_single {n : ℕ} (r : ℕ) (μ : Fin n → ℤ) (c : R) :
    laurentFrobHom R n r (single μ c) = single (fun i ↦ (r : ℤ) * μ i) c := by
  simp [laurentFrobHom, weightScaleAddHom]

/-- `laurentFrobHom` commutes with the $S_n$-action `permActLaurent`. -/
theorem permActLaurent_laurentFrobHom {n : ℕ} (r : ℕ) (w : Equiv.Perm (Fin n))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    permActLaurent R w (laurentFrobHom R n r f) = laurentFrobHom R n r (permActLaurent R w f) := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add μ c g _ _ ih =>
    simp only [map_add, laurentFrobHom_single, permActLaurent_single, ih]
    congr 2; ext i; simp [permActWeight_apply]

/-- `laurentFrobHom` preserves the symmetric Laurent subalgebra. -/
theorem laurentFrobHom_mem_symmetric {n : ℕ} (r : ℕ) {f : AddMonoidAlgebra R (Fin n → ℤ)}
    (hf : f ∈ symmetricLaurent R n) : laurentFrobHom R n r f ∈ symmetricLaurent R n := by
  rw [mem_symmetricLaurent_iff] at hf ⊢
  intro w; rw [permActLaurent_laurentFrobHom, hf w]

/-- Evaluation of `laurentFrobHom R n r f` at `α` equals evaluation of `f` at `α^r`. -/
theorem laurentEval_laurentFrobHom {n : ℕ} (α : Fin n → Rˣ) (r : ℕ)
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    laurentEval α (laurentFrobHom R n r f) = laurentEval (fun i ↦ α i ^ r) f := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add μ c g _ _ ih =>
    simp only [map_add, laurentFrobHom_single, laurentEval_single, ih]
    congr 2; exact Finset.prod_congr rfl fun i _ ↦ by rw [zpow_mul, zpow_natCast]

variable (R) in
/-- Split-prime base-change algebra endomorphism on `symmetricLaurent R n` induced by
$X_i \mapsto X_i^r$. -/
noncomputable def baseChangeSatakeHom (n r : ℕ) :
    symmetricLaurent R n →ₐ[R] symmetricLaurent R n :=
  ((laurentFrobHom R n r).comp (symmetricLaurent R n).val).codRestrict
    (symmetricLaurent R n) (fun f ↦ laurentFrobHom_mem_symmetric r f.2)

/-- Underlying Laurent polynomial of `baseChangeSatakeHom R n r f`. -/
@[simp, grind =] theorem coe_baseChangeSatakeHom_apply {n : ℕ} (r : ℕ)
    (f : symmetricLaurent R n) :
    (baseChangeSatakeHom R n r f : AddMonoidAlgebra R (Fin n → ℤ)) =
      laurentFrobHom R n r f.1 := by rfl

/-- `baseChangeSatakeHom` for `r = 1` is the identity endomorphism. -/
@[simp] theorem baseChangeSatakeHom_one {n : ℕ} (f : symmetricLaurent R n) :
    baseChangeSatakeHom R n 1 f = f := by
  apply Subtype.ext; rw [coe_baseChangeSatakeHom_apply]
  induction f.1 using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add μ c g _ _ ih =>
    simp only [map_add, laurentFrobHom_single, ih]; congr 2; ext i; simp

/-- Composition law $b_{r_1} \circ b_{r_2} = b_{r_1 r_2}$ on symmetric Laurent polynomials. -/
theorem baseChangeSatakeHom_mul {n : ℕ} (r₁ r₂ : ℕ) (f : symmetricLaurent R n) :
    baseChangeSatakeHom R n r₁ (baseChangeSatakeHom R n r₂ f) =
      baseChangeSatakeHom R n (r₁ * r₂) f := by
  apply Subtype.ext
  rw [coe_baseChangeSatakeHom_apply, coe_baseChangeSatakeHom_apply, coe_baseChangeSatakeHom_apply]
  induction f.1 using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add μ c g _ _ ih =>
    simp only [map_add, laurentFrobHom_single, ih]; congr 2; ext i; simp [Nat.cast_mul, mul_assoc]

variable (R) in
/-- The base-change homomorphism sends the degree-`1` Newton power sum $p_1$ to $p_r$. -/
@[simp] theorem baseChangeSatakeHom_newtonPowerSum_one (n r : ℕ) :
    baseChangeSatakeHom R n r (newtonPowerSumLaurent R n 1) = newtonPowerSumLaurent R n r := by
  apply Subtype.ext
  rw [coe_baseChangeSatakeHom_apply, coe_newtonPowerSumLaurent_eq_sum,
    coe_newtonPowerSumLaurent_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [laurentFrobHom_single]; congr 1; ext k
  by_cases hki : k = i
  · subst hki; simp
  · simp [Pi.single_eq_of_ne hki]

/-- **Kottwitz's split-prime base-change homomorphism** $b_r$ between spherical Hecke algebras
$\mathcal{H}^{\mathrm{sph}}_{t_1}(\mathrm{GL}_n) \to
\mathcal{H}^{\mathrm{sph}}_{t_2}(\mathrm{GL}_n)$, sending $X_i \mapsto X_i^r$ on the Satake
side. -/
noncomputable def baseChangeHeckeHom {t₁ t₂ : Rˣ} (n : ℕ)
    (hu₁ : IsUnit (poincarePolyUniv t₁ n)) (hu₂ : IsUnit (poincarePolyUniv t₂ n)) (r : ℕ) :
    SphericalHecke t₁ n hu₁ →ₐ[R] SphericalHecke t₂ n hu₂ :=
  ((satakeAlgEquiv t₂ n hu₂).symm.toAlgHom.comp (baseChangeSatakeHom R n r)).comp
    (satakeAlgEquiv t₁ n hu₁).toAlgHom

/-- Definitional formula for `baseChangeHeckeHom` via the Satake isomorphism. -/
@[simp, grind =] theorem baseChangeHeckeHom_apply {t₁ t₂ : Rˣ} (n : ℕ)
    (hu₁ : IsUnit (poincarePolyUniv t₁ n)) (hu₂ : IsUnit (poincarePolyUniv t₂ n)) (r : ℕ)
    (f : SphericalHecke t₁ n hu₁) :
    baseChangeHeckeHom (t₁ := t₁) (t₂ := t₂) n hu₁ hu₂ r f =
      (satakeAlgEquiv t₂ n hu₂).symm (baseChangeSatakeHom R n r (satakeAlgEquiv t₁ n hu₁ f)) := by
  rfl

/-- Characterizing Satake-eigenvalue property of `baseChangeHeckeHom`:
$\widehat{b_r(f)}(\alpha) = \widehat{f}(\alpha^r)$. -/
theorem satakeEval_baseChangeHeckeHom {t₁ t₂ : Rˣ} (n : ℕ)
    (hu₁ : IsUnit (poincarePolyUniv t₁ n)) (hu₂ : IsUnit (poincarePolyUniv t₂ n)) (r : ℕ)
    (α : Fin n → Rˣ) (f : SphericalHecke t₁ n hu₁) :
    satakeEval t₂ n hu₂ α (baseChangeHeckeHom (t₁ := t₁) (t₂ := t₂) n hu₁ hu₂ r f) =
      satakeEval t₁ n hu₁ (fun i ↦ α i ^ r) f := by
  simp [baseChangeHeckeHom_apply, laurentEval_laurentFrobHom]

/-- Satake transform $q_{\mathrm{half}}^{r(n-1)} p_r(X)$ of Kottwitz's transfer function. -/
noncomputable def kottwitzTransferSatake (qHalf : R) (n r : ℕ) : symmetricLaurent R n :=
  qHalf ^ (r * (n - 1)) • newtonPowerSumLaurent R n r

/-- Definitional formula for `kottwitzTransferSatake`. -/
@[grind =] theorem kottwitzTransferSatake_def (qHalf : R) (n r : ℕ) :
    kottwitzTransferSatake qHalf n r = qHalf ^ (r * (n - 1)) • newtonPowerSumLaurent R n r := by
  rfl

/-- Kottwitz's split-prime transfer function $f_w^{(r)}$ in
$\mathcal{H}^{\mathrm{sph}}_t(\mathrm{GL}_n)$ with Satake image
$q_{\mathrm{half}}^{r(n-1)} p_r(X)$. -/
noncomputable def kottwitzTransferHecke (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (r : ℕ) : SphericalHecke t n hu :=
  (satakeAlgEquiv t n hu).symm (kottwitzTransferSatake qHalf n r)

/-- Satake image of `kottwitzTransferHecke`. -/
@[simp, grind =] theorem satakeAlgEquiv_kottwitzTransferHecke (t : Rˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (qHalf : R) (r : ℕ) :
    satakeAlgEquiv t n hu (kottwitzTransferHecke t n hu qHalf r) =
      kottwitzTransferSatake qHalf n r :=
  (satakeAlgEquiv t n hu).apply_symm_apply _

/-- Satake transform $q_{\mathrm{half}}^{r(n-1)} p_1(X)$ of Kottwitz's input function $\phi_r$. -/
noncomputable def kottwitzPhiSatake (qHalf : R) (n r : ℕ) : symmetricLaurent R n :=
  qHalf ^ (r * (n - 1)) • newtonPowerSumLaurent R n 1

/-- Definitional formula for `kottwitzPhiSatake`. -/
@[grind =] theorem kottwitzPhiSatake_def (qHalf : R) (n r : ℕ) :
    kottwitzPhiSatake qHalf n r = qHalf ^ (r * (n - 1)) • newtonPowerSumLaurent R n 1 := by rfl

/-- Kottwitz's base-change input function $\phi_r \in \mathcal{H}^{\mathrm{sph}}_t(\mathrm{GL}_n)$
with Satake image $q_{\mathrm{half}}^{r(n-1)} p_1(X)$. -/
noncomputable def kottwitzPhiHecke (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (r : ℕ) : SphericalHecke t n hu :=
  (satakeAlgEquiv t n hu).symm (kottwitzPhiSatake qHalf n r)

/-- Satake image of `kottwitzPhiHecke`. -/
@[simp, grind =] theorem satakeAlgEquiv_kottwitzPhiHecke (t : Rˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (qHalf : R) (r : ℕ) :
    satakeAlgEquiv t n hu (kottwitzPhiHecke t n hu qHalf r) = kottwitzPhiSatake qHalf n r :=
  (satakeAlgEquiv t n hu).apply_symm_apply _

/-- **Base-change transfer theorem**: $b_r(\phi_r) = f_w^{(r)}$ inside the spherical Hecke
algebra. -/
theorem baseChangeHeckeHom_kottwitzPhiHecke {t₁ t₂ : Rˣ} (n : ℕ)
    (hu₁ : IsUnit (poincarePolyUniv t₁ n)) (hu₂ : IsUnit (poincarePolyUniv t₂ n))
    (qHalf : R) (r : ℕ) :
    baseChangeHeckeHom (t₁ := t₁) (t₂ := t₂) n hu₁ hu₂ r (kottwitzPhiHecke t₁ n hu₁ qHalf r) =
      kottwitzTransferHecke t₂ n hu₂ qHalf r := by
  rw [baseChangeHeckeHom_apply, satakeAlgEquiv_kottwitzPhiHecke, kottwitzPhiSatake_def,
    map_smul, baseChangeSatakeHom_newtonPowerSum_one]; rfl

/-- **Main Satake Eigenvalue Theorem**: the Satake evaluation of $f_w^{(r)}$ at $\alpha$ equals
$q_{\mathrm{half}}^{r(n-1)} \sum_i \alpha_i^r$. -/
theorem satakeEval_kottwitzTransferHecke (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (α : Fin n → Rˣ) (r : ℕ) :
    satakeEval t n hu α (kottwitzTransferHecke t n hu qHalf r) =
      qHalf ^ (r * (n - 1)) * ∑ i : Fin n, (α i : R) ^ r := by
  rw [kottwitzTransferHecke, satakeEval_satakeAlgEquiv_symm, kottwitzTransferSatake_def,
    Subalgebra.coe_smul, map_smul, laurentEval_newtonPowerSumLaurent, smul_eq_mul]

/-- Complex power normalization converting $(\sqrt{q_w})^{r(n-1)}$ to $q_w^{r(n-1)/2}$ for
$q_w > 0$ (unconditional for all $n, r \in \mathbb{N}$). -/
theorem complex_sqrt_pow_eq_rpow {q_w : ℝ} (hq : 0 < q_w) (n r : ℕ) :
    ((Real.sqrt q_w : ℂ) ^ (r * (n - 1))) =
      ((q_w ^ (((r * (n - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]; congr 1; ring

/-- Complex power normalization with real subtraction `(r * (n - 1) : ℝ) / 2` for `1 ≤ n`. -/
theorem complex_sqrt_pow_eq_rpow_of_pos {q_w : ℝ} (hq : 0 < q_w) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ((Real.sqrt q_w : ℂ) ^ (r * (n - 1))) =
      ((q_w ^ (((r : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) := by
  rw [complex_sqrt_pow_eq_rpow hq n r]; congr 2
  rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]

/-- Complex specialization of the Main Satake Eigenvalue Theorem for $q_w > 0$ with
$q_{\mathrm{half}} = \sqrt{q_w} \in \mathbb{C}$. -/
theorem satakeEval_kottwitzTransferHecke_complex {q_w : ℝ} (hq : 0 < q_w) (t : ℂˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (α : Fin n → ℂˣ) (r : ℕ) :
    satakeEval t n hu α (kottwitzTransferHecke t n hu (Real.sqrt q_w : ℂ) r) =
      ((q_w ^ (((r * (n - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) * ∑ i : Fin n, (α i : ℂ) ^ r := by
  rw [satakeEval_kottwitzTransferHecke, complex_sqrt_pow_eq_rpow hq n r]

end BaseChangeTransfer

/-! ### 4. Minuscule Hecke Operators, Hecke-Algebra Newton Identities, and Local Euler Factor -/

section MinusculeAndNewton
variable {R : Type*} [CommRing R]

/-- Shifted elementary symmetric element $q_{\mathrm{half}}^{j(n-1)} e_j(X)$ in
`symmetricLaurent R n`. -/
noncomputable def shiftedElemSymmSatake (qHalf : R) (n j : ℕ) : symmetricLaurent R n :=
  qHalf ^ (j * (n - 1)) • elemSymmLaurent R n j

/-- Definitional formula for `shiftedElemSymmSatake`. -/
@[grind =] theorem shiftedElemSymmSatake_def (qHalf : R) (n j : ℕ) :
    shiftedElemSymmSatake qHalf n j = qHalf ^ (j * (n - 1)) • elemSymmLaurent R n j := by rfl

/-- The `j`-th shifted elementary symmetric Hecke operator $T_{w,j}^{\mathrm{sh}}$ with Satake
transform $q_{\mathrm{half}}^{j(n-1)} e_j(X)$. -/
noncomputable def shiftedElemSymmHecke (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (j : ℕ) : SphericalHecke t n hu :=
  (satakeAlgEquiv t n hu).symm (shiftedElemSymmSatake qHalf n j)

/-- Satake image of `shiftedElemSymmHecke`. -/
@[simp, grind =] theorem satakeAlgEquiv_shiftedElemSymmHecke (t : Rˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (qHalf : R) (j : ℕ) :
    satakeAlgEquiv t n hu (shiftedElemSymmHecke t n hu qHalf j) =
      shiftedElemSymmSatake qHalf n j :=
  (satakeAlgEquiv t n hu).apply_symm_apply _

/-- Minuscule Satake element $q_{\mathrm{half}}^{j(n-j)} e_j(X)$. -/
noncomputable def minusculeSatake (qHalf : R) (n j : ℕ) : symmetricLaurent R n :=
  qHalf ^ (j * (n - j)) • elemSymmLaurent R n j

/-- Definitional formula for `minusculeSatake`. -/
@[grind =] theorem minusculeSatake_def (qHalf : R) (n j : ℕ) :
    minusculeSatake qHalf n j = qHalf ^ (j * (n - j)) • elemSymmLaurent R n j := by rfl

/-- The `j`-th minuscule Hecke operator $T_{w,j}$ with Satake transform
$q_{\mathrm{half}}^{j(n-j)} e_j(X)$. -/
noncomputable def minusculeHecke (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (j : ℕ) : SphericalHecke t n hu :=
  (satakeAlgEquiv t n hu).symm (minusculeSatake qHalf n j)

/-- Satake image of `minusculeHecke`. -/
@[simp, grind =] theorem satakeAlgEquiv_minusculeHecke (t : Rˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (qHalf : R) (j : ℕ) :
    satakeAlgEquiv t n hu (minusculeHecke t n hu qHalf j) = minusculeSatake qHalf n j :=
  (satakeAlgEquiv t n hu).apply_symm_apply _

/-- For $j \le n$, $T_{w,j}^{\mathrm{sh}} = q_{\mathrm{half}}^{j(j-1)} T_{w,j}$. -/
theorem shiftedElemSymmHecke_eq_smul_minusculeHecke (t : Rˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (qHalf : R) {j : ℕ} (hj : j ≤ n) :
    shiftedElemSymmHecke t n hu qHalf j =
      qHalf ^ (j * (j - 1)) • minusculeHecke t n hu qHalf j := by
  apply (satakeAlgEquiv t n hu).injective
  rw [satakeAlgEquiv_shiftedElemSymmHecke, map_smul, satakeAlgEquiv_minusculeHecke,
    shiftedElemSymmSatake_def, minusculeSatake_def, smul_smul, ← pow_add]
  congr 2
  cases j with
  | zero => simp
  | succ k =>
    have hsub : k + (n - (k + 1)) = n - 1 := by omega
    calc (k + 1) * (n - 1) = (k + 1) * (k + (n - (k + 1))) := by rw [hsub]
      _ = (k + 1) * k + (k + 1) * (n - (k + 1)) := by ring

/-- `shiftedElemSymmHecke` at degree `0` is `1`. -/
@[simp] theorem shiftedElemSymmHecke_zero (t : Rˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (qHalf : R) :
    shiftedElemSymmHecke t n hu qHalf 0 = 1 := by
  apply (satakeAlgEquiv t n hu).injective; simp [shiftedElemSymmSatake_def]

/-- `shiftedElemSymmHecke` at degree `1` equals `kottwitzTransferHecke` at `r = 1`. -/
@[simp] theorem shiftedElemSymmHecke_one (t : Rˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (qHalf : R) :
    shiftedElemSymmHecke t n hu qHalf 1 = kottwitzTransferHecke t n hu qHalf 1 := by
  apply (satakeAlgEquiv t n hu).injective
  simp [shiftedElemSymmSatake_def, kottwitzTransferSatake_def]

/-- `shiftedElemSymmHecke` vanishes for degrees `j > n`. -/
theorem shiftedElemSymmHecke_eq_zero_of_gt (t : Rˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (qHalf : R) {j : ℕ} (hj : n < j) :
    shiftedElemSymmHecke t n hu qHalf j = 0 := by
  apply (satakeAlgEquiv t n hu).injective
  rw [satakeAlgEquiv_shiftedElemSymmHecke, shiftedElemSymmSatake_def,
    elemSymmLaurent_eq_zero_of_gt R hj, smul_zero, map_zero]

/-- Satake evaluation of `shiftedElemSymmHecke`. -/
theorem satakeEval_shiftedElemSymmHecke (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (α : Fin n → Rˣ) (j : ℕ) :
    satakeEval t n hu α (shiftedElemSymmHecke t n hu qHalf j) =
      qHalf ^ (j * (n - 1)) *
        MvPolynomial.eval (fun i ↦ (α i : R)) (MvPolynomial.esymm (Fin n) R j) := by
  rw [shiftedElemSymmHecke, satakeEval_satakeAlgEquiv_symm, shiftedElemSymmSatake_def,
    Subalgebra.coe_smul, map_smul, laurentEval_elemSymmLaurent, smul_eq_mul]

/-- Satake evaluation of `minusculeHecke`. -/
theorem satakeEval_minusculeHecke (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (α : Fin n → Rˣ) (j : ℕ) :
    satakeEval t n hu α (minusculeHecke t n hu qHalf j) =
      qHalf ^ (j * (n - j)) *
        MvPolynomial.eval (fun i ↦ (α i : R)) (MvPolynomial.esymm (Fin n) R j) := by
  rw [minusculeHecke, satakeEval_satakeAlgEquiv_symm, minusculeSatake_def,
    Subalgebra.coe_smul, map_smul, laurentEval_elemSymmLaurent, smul_eq_mul]

variable (R) in
/-- First Newton identity in `symmetricLaurent R n`. -/
theorem mul_elemSymmLaurent_eq_sum (n k : ℕ) :
    (k : R) • elemSymmLaurent R n k =
      (-1 : R) ^ (k + 1) • ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1 : R) ^ a.1 • (elemSymmLaurent R n a.1 * newtonPowerSumLaurent R n a.2) := by
  apply Subtype.ext
  rw [← Subalgebra.val_apply, ← Subalgebra.val_apply]
  have hmv := congrArg (mvToLaurent R n) (MvPolynomial.mul_esymm_eq_sum (σ := Fin n) (R := R) k)
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    ← coe_elemSymmLaurent, ← coe_newtonPowerSumLaurent] at hmv
  simpa [map_smul, map_sum, map_mul, Algebra.smul_def, map_pow, map_neg, map_one,
    map_natCast, mul_assoc] using hmv

variable (R) in
/-- Second Newton identity in `symmetricLaurent R n` for $k > 0$. -/
theorem newtonPowerSumLaurent_eq_mul_elemSymm_sub_sum (n : ℕ) {k : ℕ} (hk : 0 < k) :
    newtonPowerSumLaurent R n k =
      ((-1 : R) ^ (k + 1) * (k : R)) • elemSymmLaurent R n k -
        ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1 : R) ^ a.1 • (elemSymmLaurent R n a.1 * newtonPowerSumLaurent R n a.2) := by
  apply Subtype.ext
  rw [← Subalgebra.val_apply, ← Subalgebra.val_apply]
  have hmv := congrArg (mvToLaurent R n)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (σ := Fin n) (R := R) k hk)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    ← coe_elemSymmLaurent, ← coe_newtonPowerSumLaurent] at hmv
  simpa [map_sub, map_smul, map_sum, map_mul, Algebra.smul_def, map_mul, map_pow, map_neg,
    map_one, map_natCast, mul_assoc] using hmv

/-- **First Hecke-algebra Newton identity** relating `shiftedElemSymmHecke` and
`kottwitzTransferHecke`. -/
theorem mul_shiftedElemSymmHecke_eq_sum (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (k : ℕ) :
    (k : R) • shiftedElemSymmHecke t n hu qHalf k =
      (-1 : R) ^ (k + 1) • ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1 : R) ^ a.1 •
          (shiftedElemSymmHecke t n hu qHalf a.1 * kottwitzTransferHecke t n hu qHalf a.2) := by
  apply (satakeAlgEquiv t n hu).injective
  simp only [map_smul, map_sum, map_mul, satakeAlgEquiv_shiftedElemSymmHecke,
    satakeAlgEquiv_kottwitzTransferHecke, shiftedElemSymmSatake_def, kottwitzTransferSatake_def]
  rw [smul_comm, mul_elemSymmLaurent_eq_sum R n k, smul_comm, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hsum : a.1 + a.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
  rw [smul_mul_smul_comm, smul_smul, smul_smul, ← pow_add, ← add_mul, hsum, mul_comm]

/-- **Second Hecke-algebra Newton identity** expressing `kottwitzTransferHecke` recursively
for $k > 0$. -/
theorem kottwitzTransferHecke_eq_mul_shiftedElemSymm (t : Rˣ) (n : ℕ)
    (hu : IsUnit (poincarePolyUniv t n)) (qHalf : R) {k : ℕ} (hk : 0 < k) :
    kottwitzTransferHecke t n hu qHalf k =
      ((-1 : R) ^ (k + 1) * (k : R)) • shiftedElemSymmHecke t n hu qHalf k -
        ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1 : R) ^ a.1 •
            (shiftedElemSymmHecke t n hu qHalf a.1 * kottwitzTransferHecke t n hu qHalf a.2) := by
  apply (satakeAlgEquiv t n hu).injective
  simp only [map_sub, map_smul, map_sum, map_mul, satakeAlgEquiv_shiftedElemSymmHecke,
    satakeAlgEquiv_kottwitzTransferHecke, shiftedElemSymmSatake_def, kottwitzTransferSatake_def]
  rw [newtonPowerSumLaurent_eq_mul_elemSymm_sub_sum R n hk, smul_sub, smul_comm, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hsum : a.1 + a.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
  rw [smul_mul_smul_comm, smul_smul, smul_smul, ← pow_add, ← add_mul, hsum, mul_comm]

/-- Explicit Hecke-algebra Newton identity for $r = 1$: $f_w^{(1)} = T_{w,1}^{\mathrm{sh}}$. -/
theorem kottwitzTransferHecke_one_eq (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) :
    kottwitzTransferHecke t n hu qHalf 1 = shiftedElemSymmHecke t n hu qHalf 1 :=
  (shiftedElemSymmHecke_one t n hu qHalf).symm

/-- Explicit Hecke-algebra Newton identity for $r = 2$:
$f_w^{(2)} = (T_{w,1}^{\mathrm{sh}})^2 - 2 T_{w,2}^{\mathrm{sh}}$. -/
theorem kottwitzTransferHecke_two_eq (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) :
    kottwitzTransferHecke t n hu qHalf 2 =
      shiftedElemSymmHecke t n hu qHalf 1 ^ 2 -
        (2 : R) • shiftedElemSymmHecke t n hu qHalf 2 := by
  have h2 := kottwitzTransferHecke_eq_mul_shiftedElemSymm t n hu qHalf (k := 2) (by decide)
  have hfilt : (Finset.antidiagonal 2).filter (fun a ↦ a.1 ∈ Set.Ioo 0 2) = {(1, 1)} := by decide
  rw [hfilt, Finset.sum_singleton] at h2; dsimp only at h2
  rw [h2, kottwitzTransferHecke_one_eq]
  have hsign : (-1 : R) ^ (2 + 1) * (2 : ℕ) = -(2 : R) := by norm_num
  have hneg1 : (-1 : R) ^ 1 = -1 := by norm_num
  rw [hsign, hneg1, neg_smul, neg_smul, one_smul, sub_neg_eq_add, sq, add_comm, sub_eq_add_neg]

/-- Explicit Hecke-algebra Newton identity for $r = 3$:
$f_w^{(3)} = (T_{w,1}^{\mathrm{sh}})^3 - 3 T_{w,1}^{\mathrm{sh}} T_{w,2}^{\mathrm{sh}}
+ 3 T_{w,3}^{\mathrm{sh}}$. -/
theorem kottwitzTransferHecke_three_eq (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) :
    kottwitzTransferHecke t n hu qHalf 3 =
      shiftedElemSymmHecke t n hu qHalf 1 ^ 3 -
        (3 : R) • (shiftedElemSymmHecke t n hu qHalf 1 * shiftedElemSymmHecke t n hu qHalf 2) +
        (3 : R) • shiftedElemSymmHecke t n hu qHalf 3 := by
  have h3 := kottwitzTransferHecke_eq_mul_shiftedElemSymm t n hu qHalf (k := 3) (by decide)
  have hfilt : (Finset.antidiagonal 3).filter (fun a ↦ a.1 ∈ Set.Ioo 0 3) = {(1, 2), (2, 1)} := by
    decide
  rw [hfilt, Finset.sum_pair (by decide)] at h3; dsimp only at h3
  rw [h3, kottwitzTransferHecke_two_eq, kottwitzTransferHecke_one_eq]
  set e1 := shiftedElemSymmHecke t n hu qHalf 1
  set e2 := shiftedElemSymmHecke t n hu qHalf 2
  set e3 := shiftedElemSymmHecke t n hu qHalf 3
  have hsign : (-1 : R) ^ (3 + 1) * (3 : ℕ) = (3 : R) := by norm_num
  have hneg1 : (-1 : R) ^ 1 = -1 := by norm_num
  have hpos1 : (-1 : R) ^ 2 = 1 := by norm_num
  rw [hsign, hneg1, hpos1]; simp only [neg_smul, one_smul, mul_sub, mul_smul_comm]
  have h3e : (3 : R) • (e1 * e2) = (2 : R) • (e1 * e2) + e1 * e2 := by
    rw [show (3 : R) = (2 : R) + 1 by norm_num, add_smul, one_smul]
  rw [h3e, show e1 ^ 3 = e1 * e1 ^ 2 from pow_succ' e1 2, mul_comm e2 e1]; abel

/-- Local Hecke (Euler) polynomial
$\sum_{j=0}^{n} (-1)^j \widehat{T_{w,j}^{\mathrm{sh}}}(\alpha)\, X^j \in R[X]$. -/
noncomputable def heckeCharPoly (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (α : Fin n → Rˣ) : Polynomial R :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : R) ^ j • Polynomial.C (satakeEval t n hu α (shiftedElemSymmHecke t n hu qHalf j)) *
      Polynomial.X ^ j

/-- Definitional formula for `heckeCharPoly`. -/
theorem heckeCharPoly_def (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (α : Fin n → Rˣ) :
    heckeCharPoly t n hu qHalf α =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : R) ^ j • Polynomial.C (satakeEval t n hu α (shiftedElemSymmHecke t n hu qHalf j)) *
          Polynomial.X ^ j := by rfl

/-- Weyl invariance of the local Hecke polynomial `heckeCharPoly`. -/
theorem heckeCharPoly_comp_perm (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (α : Fin n → Rˣ) (w : Equiv.Perm (Fin n)) :
    heckeCharPoly t n hu qHalf (α ∘ w) = heckeCharPoly t n hu qHalf α := by
  simp only [heckeCharPoly_def, satakeEval_comp_perm]

private theorem coeff_prod_one_sub_C_mul_X {ι : Type*} (S : Finset ι) (f : ι → R) (k : ℕ) :
    (∏ i ∈ S, (1 - Polynomial.C (f i) * Polynomial.X)).coeff k =
      (-1 : R) ^ k * ∑ s ∈ S.powersetCard k, ∏ i ∈ s, f i := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      have hempty : (∅ : Finset ι).powersetCard (k + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [hempty, Polynomial.coeff_one]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, sub_mul, one_mul, Polynomial.coeff_sub,
      mul_assoc, Polynomial.coeff_C_mul, ih k]
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, ih k, Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image]
        · have hterm : ∑ s ∈ S.powersetCard k, ∏ i ∈ insert a s, f i =
              f a * ∑ s ∈ S.powersetCard k, ∏ i ∈ s, f i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            exact Finset.prod_insert fun hmem ↦ ha ((Finset.mem_powersetCard.mp hs).1 hmem)
          rw [hterm, pow_succ]; ring
        · intro s₁ hs₁ s₂ hs₂ hEq
          have ha₁ : a ∉ s₁ := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hs₁).1 hmem)
          have ha₂ : a ∉ s₂ := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hs₂).1 hmem)
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
            congrArg (fun u ↦ Finset.erase u a) hEq
      · rw [Finset.disjoint_left]
        intro s hs₁ hs₂; rcases Finset.mem_image.mp hs₂ with ⟨t, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hs₁).1 (Finset.mem_insert_self a t))

private theorem coeff_heckeCharPoly (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (α : Fin n → Rˣ) (k : ℕ) :
    (heckeCharPoly t n hu qHalf α).coeff k =
      (-1 : R) ^ k * ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∏ i ∈ s, (qHalf ^ (n - 1) * (α i : R)) := by
  have hsum_coeff : (heckeCharPoly t n hu qHalf α).coeff k =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : R) ^ j • Polynomial.C (satakeEval t n hu α (shiftedElemSymmHecke t n hu qHalf j)) *
          Polynomial.X ^ j).coeff k := by
    rw [heckeCharPoly_def, ← Polynomial.lcoeff_apply, map_sum]; rfl
  rw [hsum_coeff]
  have hterm (j : ℕ) :
      ((-1 : R) ^ j • Polynomial.C (satakeEval t n hu α (shiftedElemSymmHecke t n hu qHalf j)) *
        Polynomial.X ^ j).coeff k =
        if k = j then (-1 : R) ^ j * satakeEval t n hu α (shiftedElemSymmHecke t n hu qHalf j)
        else 0 := by
    rw [Polynomial.smul_eq_C_mul, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  by_cases hk : k < n + 1
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) k]
    simp only [Finset.mem_range.mpr hk, ↓reduceIte]
    rw [satakeEval_shiftedElemSymmHecke, ← laurentEval_elemSymmLaurent,
      laurentEval_elemSymmLaurent_eq_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2,
      ← pow_mul, mul_comm (n - 1) k]
  · have hlt : n < k := by omega
    have hzero : ∑ j ∈ Finset.range (n + 1),
        (if k = j then (-1 : R) ^ j * satakeEval t n hu α (shiftedElemSymmHecke t n hu qHalf j)
          else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : k ≠ j := by have := Finset.mem_range.mp hj; omega
        simp [hne]
    rw [hzero, Finset.powersetCard_eq_empty.mpr (by simpa using hlt), Finset.sum_empty, mul_zero]

/-- **Local Hecke / Euler Polynomial Factorization Theorem**:
$\sum_{j=0}^n (-1)^j \widehat{T_{w,j}^{\mathrm{sh}}}(\alpha)\, X^j
= \prod_{i=0}^{n-1} (1 - q_{\mathrm{half}}^{n-1} \alpha_i X)$. -/
theorem heckeCharPoly_eq_prod (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (qHalf : R) (α : Fin n → Rˣ) :
    heckeCharPoly t n hu qHalf α =
      ∏ i : Fin n, (1 - Polynomial.C (qHalf ^ (n - 1) * (α i : R)) * Polynomial.X) := by
  ext k; rw [coeff_heckeCharPoly, coeff_prod_one_sub_C_mul_X]

end MinusculeAndNewton

/-! ### 5. Twisted Conjugacy Norm Map and Finite-Group Orbital Sum Compatibility -/

section TwistedConjugacyNorm

private theorem mulEquiv_iterate_mul {G : Type*} [Monoid G] (σ : G ≃* G) (k : ℕ) (x y : G) :
    (σ^[k]) (x * y) = (σ^[k]) x * (σ^[k]) y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_mul]

private theorem mulEquiv_iterate_inv {G : Type*} [Group G] (σ : G ≃* G) (k : ℕ) (x : G) :
    (σ^[k]) x⁻¹ = ((σ^[k]) x)⁻¹ := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_inv]

/-- The `r`-step twisted norm map $N_r(\delta) = \delta \sigma(\delta) \cdots \sigma^{r-1}(\delta)$
associated to a group automorphism `σ : G ≃* G`. -/
def twistedNorm {G : Type*} [Monoid G] (σ : G ≃* G) : ℕ → G → G
  | 0, _ => 1
  | r + 1, δ => twistedNorm σ r δ * (σ^[r]) δ

/-- Base case of `twistedNorm` at `r = 0`. -/
@[simp, grind =] theorem twistedNorm_zero {G : Type*} [Monoid G] (σ : G ≃* G) (δ : G) :
    twistedNorm σ 0 δ = 1 := by rfl

/-- Right-recursive step of `twistedNorm`. -/
@[simp, grind =] theorem twistedNorm_succ {G : Type*} [Monoid G] (σ : G ≃* G) (r : ℕ) (δ : G) :
    twistedNorm σ (r + 1) δ = twistedNorm σ r δ * (σ^[r]) δ := by rfl

/-- `twistedNorm` at `r = 1` is the identity map. -/
theorem twistedNorm_one {G : Type*} [Monoid G] (σ : G ≃* G) (δ : G) :
    twistedNorm σ 1 δ = δ := by simp [twistedNorm_succ, twistedNorm_zero]

/-- Left-recursive step of `twistedNorm`: $N_{r+1}(\delta) = \delta \cdot \sigma(N_r(\delta))$. -/
theorem twistedNorm_succ_left {G : Type*} [Monoid G] (σ : G ≃* G) (r : ℕ) (δ : G) :
    twistedNorm σ (r + 1) δ = δ * σ (twistedNorm σ r δ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc twistedNorm σ (r + 2) δ
        = twistedNorm σ (r + 1) δ * (σ^[r + 1]) δ := rfl
      _ = (δ * σ (twistedNorm σ r δ)) * σ ((σ^[r]) δ) := by
            rw [ih, Function.iterate_succ_apply']
      _ = δ * σ (twistedNorm σ r δ * (σ^[r]) δ) := by rw [mul_assoc, ← map_mul]
      _ = δ * σ (twistedNorm σ (r + 1) δ) := rfl

/-- Telescoping $\sigma$-conjugation identity:
$N_k(g^{-1} \delta \sigma(g)) = g^{-1} N_k(\delta) \sigma^k(g)$. -/
theorem twistedNorm_sigmaConj_general {G : Type*} [Group G] (σ : G ≃* G) (k : ℕ) (g δ : G) :
    twistedNorm σ k (g⁻¹ * δ * σ g) = g⁻¹ * twistedNorm σ k δ * (σ^[k]) g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [twistedNorm_succ, ih, mulEquiv_iterate_mul, mulEquiv_iterate_mul, mulEquiv_iterate_inv,
      Function.iterate_succ_apply, twistedNorm_succ]
    group

/-- **Twisted norm covariance under $\sigma$-conjugation**: when $\sigma^r(g) = g$,
$N_r(g^{-1} \delta \sigma(g)) = g^{-1} N_r(\delta) g$. -/
theorem twistedNorm_sigmaConj {G : Type*} [Group G] (σ : G ≃* G) {r : ℕ} {g δ : G}
    (hg : (σ^[r]) g = g) :
    twistedNorm σ r (g⁻¹ * δ * σ g) = g⁻¹ * twistedNorm σ r δ * g := by
  rw [twistedNorm_sigmaConj_general, hg]

/-- If $\sigma^r(\delta) = \delta$, then $\sigma(N_r(\delta)) = \delta^{-1} N_r(\delta) \delta$. -/
theorem sigma_twistedNorm_eq_conj {G : Type*} [Group G] (σ : G ≃* G) {r : ℕ} {δ : G}
    (hδ : (σ^[r]) δ = δ) :
    σ (twistedNorm σ r δ) = δ⁻¹ * twistedNorm σ r δ * δ := by
  have h : δ * σ (twistedNorm σ r δ) = twistedNorm σ r δ * δ := by
    rw [← twistedNorm_succ_left, twistedNorm_succ, hδ]
  calc σ (twistedNorm σ r δ) = δ⁻¹ * (δ * σ (twistedNorm σ r δ)) := by group
    _ = δ⁻¹ * (twistedNorm σ r δ * δ) := by rw [h]
    _ = δ⁻¹ * twistedNorm σ r δ * δ := by group

/-- The $\sigma$-conjugacy relation on a group `G`: `δ₂ = g⁻¹ * δ₁ * σ g` for some `g : G`. -/
def IsSigmaConj {G : Type*} [Group G] (σ : G ≃* G) (δ₁ δ₂ : G) : Prop :=
  ∃ g : G, δ₂ = g⁻¹ * δ₁ * σ g

/-- Definitional characterization of `IsSigmaConj`. -/
theorem isSigmaConj_iff {G : Type*} [Group G] (σ : G ≃* G) (δ₁ δ₂ : G) :
    IsSigmaConj σ δ₁ δ₂ ↔ ∃ g : G, δ₂ = g⁻¹ * δ₁ * σ g := by rfl

/-- Reflexivity of `IsSigmaConj`. -/
theorem isSigmaConj_refl {G : Type*} [Group G] (σ : G ≃* G) (δ : G) :
    IsSigmaConj σ δ δ := ⟨1, by simp⟩

/-- Symmetry of `IsSigmaConj`. -/
theorem isSigmaConj_symm {G : Type*} [Group G] (σ : G ≃* G) {δ₁ δ₂ : G}
    (h : IsSigmaConj σ δ₁ δ₂) : IsSigmaConj σ δ₂ δ₁ := by
  rcases h with ⟨g, rfl⟩; exact ⟨g⁻¹, by simp [map_inv, mul_assoc]⟩

/-- Transitivity of `IsSigmaConj`. -/
theorem isSigmaConj_trans {G : Type*} [Group G] (σ : G ≃* G) {δ₁ δ₂ δ₃ : G}
    (h₁₂ : IsSigmaConj σ δ₁ δ₂) (h₂₃ : IsSigmaConj σ δ₂ δ₃) : IsSigmaConj σ δ₁ δ₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩; rcases h₂₃ with ⟨g₂, rfl⟩
  exact ⟨g₁ * g₂, by simp [mul_inv_rev, map_mul, mul_assoc]⟩

/-- The setoid of $\sigma$-conjugacy on `G`. -/
def sigmaConjSetoid {G : Type*} [Group G] (σ : G ≃* G) : Setoid G where
  r := IsSigmaConj σ
  iseqv := ⟨isSigmaConj_refl σ, isSigmaConj_symm σ, isSigmaConj_trans σ⟩

/-- The equivalence relation of `sigmaConjSetoid σ` is `IsSigmaConj σ`. -/
theorem sigmaConjSetoid_r {G : Type*} [Group G] (σ : G ≃* G) (δ₁ δ₂ : G) :
    (sigmaConjSetoid σ).r δ₁ δ₂ ↔ IsSigmaConj σ δ₁ δ₂ := Iff.rfl

/-- When $\sigma^r = \mathrm{id}$, $N_r$ sends $\sigma$-conjugate elements to ordinary
conjugate elements. -/
theorem isConj_twistedNorm_of_isSigmaConj {G : Type*} [Group G] (σ : G ≃* G) {r : ℕ}
    (hσ : ∀ g : G, (σ^[r]) g = g) {δ₁ δ₂ : G} (h : IsSigmaConj σ δ₁ δ₂) :
    IsConj (twistedNorm σ r δ₁) (twistedNorm σ r δ₂) := by
  rcases h with ⟨g, rfl⟩
  rw [twistedNorm_sigmaConj σ (hσ g), isConj_iff]
  exact ⟨g⁻¹, by simp [mul_assoc]⟩

/-- Finite-group twisted orbital sum $\sum_{g \in G} \varphi(g^{-1} \delta \sigma(g))$. -/
def twistedOrbitalSum {G A : Type*} [Group G] [Fintype G] [AddCommMonoid A]
    (σ : G ≃* G) (φ : G → A) (δ : G) : A :=
  ∑ g : G, φ (g⁻¹ * δ * σ g)

/-- Definitional formula for `twistedOrbitalSum`. -/
theorem twistedOrbitalSum_def {G A : Type*} [Group G] [Fintype G] [AddCommMonoid A]
    (σ : G ≃* G) (φ : G → A) (δ : G) :
    twistedOrbitalSum σ φ δ = ∑ g : G, φ (g⁻¹ * δ * σ g) := by rfl

/-- Finite-group ordinary orbital sum $\sum_{g \in G} f(g^{-1} \gamma g)$. -/
def orbitalSum {G A : Type*} [Group G] [Fintype G] [AddCommMonoid A] (f : G → A) (γ : G) : A :=
  ∑ g : G, f (g⁻¹ * γ * g)

/-- Definitional formula for `orbitalSum`. -/
theorem orbitalSum_def {G A : Type*} [Group G] [Fintype G] [AddCommMonoid A]
    (f : G → A) (γ : G) :
    orbitalSum f γ = ∑ g : G, f (g⁻¹ * γ * g) := by rfl

/-- `twistedOrbitalSum` is invariant under $\sigma$-conjugation of `δ`. -/
theorem twistedOrbitalSum_sigmaConj {G A : Type*} [Group G] [Fintype G] [AddCommMonoid A]
    (σ : G ≃* G) (φ : G → A) (h δ : G) :
    twistedOrbitalSum σ φ (h⁻¹ * δ * σ h) = twistedOrbitalSum σ φ δ := by
  rw [twistedOrbitalSum_def, twistedOrbitalSum_def, ← Equiv.sum_comp (Equiv.mulLeft h⁻¹)]
  refine Finset.sum_congr rfl fun g _ ↦ congrArg φ ?_
  change (h⁻¹ * g)⁻¹ * (h⁻¹ * δ * σ h) * σ (h⁻¹ * g) = g⁻¹ * δ * σ g
  simp only [mul_inv_rev, inv_inv, map_mul, map_inv]; group

/-- `orbitalSum` is invariant under ordinary conjugation of `γ`. -/
theorem orbitalSum_conj {G A : Type*} [Group G] [Fintype G] [AddCommMonoid A]
    (f : G → A) (h γ : G) : orbitalSum f (h⁻¹ * γ * h) = orbitalSum f γ := by
  rw [orbitalSum_def, orbitalSum_def, ← Equiv.sum_comp (Equiv.mulLeft h⁻¹)]
  refine Finset.sum_congr rfl fun g _ ↦ congrArg f ?_
  change (h⁻¹ * g)⁻¹ * (h⁻¹ * γ * h) * (h⁻¹ * g) = g⁻¹ * γ * g
  group

/-- Pullback along $N_r$ satisfies exact twisted/ordinary orbital sum matching when
$\sigma^r = \mathrm{id}$. -/
theorem twistedOrbitalSum_comp_twistedNorm {G A : Type*} [Group G] [Fintype G] [AddCommMonoid A]
    (σ : G ≃* G) {r : ℕ} (hσ : ∀ g : G, (σ^[r]) g = g) (f : G → A) (δ : G) :
    twistedOrbitalSum σ (fun x ↦ f (twistedNorm σ r x)) δ = orbitalSum f (twistedNorm σ r δ) := by
  rw [twistedOrbitalSum_def, orbitalSum_def]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [twistedNorm_sigmaConj σ (hσ g)]

/-- The finite $\sigma$-conjugacy orbit of `δ` in a finite group `G`. -/
def sigmaConjOrbit {G : Type*} [Group G] [Fintype G] [DecidableEq G] (σ : G ≃* G) (δ : G) :
    Finset G := Finset.univ.image fun g : G ↦ g⁻¹ * δ * σ g

/-- Definitional formula for `sigmaConjOrbit`. -/
theorem sigmaConjOrbit_def {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (σ : G ≃* G) (δ : G) :
    sigmaConjOrbit σ δ = Finset.univ.image fun g : G ↦ g⁻¹ * δ * σ g := by rfl

/-- Membership characterization of `sigmaConjOrbit`. -/
theorem mem_sigmaConjOrbit_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (σ : G ≃* G) (δ x : G) :
    x ∈ sigmaConjOrbit σ δ ↔ IsSigmaConj σ δ x := by
  simp [sigmaConjOrbit_def, IsSigmaConj, eq_comm]

/-- The finite $\sigma$-centralizer of `δ` in a finite group `G`. -/
def sigmaStabilizer {G : Type*} [Group G] [Fintype G] [DecidableEq G] (σ : G ≃* G) (δ : G) :
    Finset G := Finset.univ.filter fun g : G ↦ g⁻¹ * δ * σ g = δ

/-- Definitional formula for `sigmaStabilizer`. -/
theorem sigmaStabilizer_def {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (σ : G ≃* G) (δ : G) :
    sigmaStabilizer σ δ = Finset.univ.filter fun g : G ↦ g⁻¹ * δ * σ g = δ := by rfl

/-- Membership characterization of `sigmaStabilizer`. -/
@[simp] theorem mem_sigmaStabilizer_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (σ : G ≃* G) (δ g : G) :
    g ∈ sigmaStabilizer σ δ ↔ g⁻¹ * δ * σ g = δ := by
  simp [sigmaStabilizer_def]

/-- Fiber decomposition of `twistedOrbitalSum` along the $\sigma$-conjugacy orbit. -/
theorem twistedOrbitalSum_eq_card_stab_smul_sum_orbit {G A : Type*} [Group G] [Fintype G]
    [DecidableEq G] [AddCommMonoid A] (σ : G ≃* G) (φ : G → A) (δ : G) :
    twistedOrbitalSum σ φ δ = (sigmaStabilizer σ δ).card • ∑ x ∈ sigmaConjOrbit σ δ, φ x := by
  rw [twistedOrbitalSum_def, Finset.smul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun g : G ↦ g⁻¹ * δ * σ g)
      (t := sigmaConjOrbit σ δ) (fun g _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ g))]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨h, _, rfl⟩
  rw [Finset.sum_congr rfl (fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]), Finset.sum_const]
  congr 1
  refine Finset.card_bij (fun g _ ↦ g * h⁻¹) ?_ (fun _ _ _ _ hEq ↦ mul_right_cancel hEq) ?_
  · intro g hg
    have hEq : g⁻¹ * δ * σ g = h⁻¹ * δ * σ h := (Finset.mem_filter.mp hg).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    calc (g * h⁻¹)⁻¹ * δ * σ (g * h⁻¹)
        = h * (g⁻¹ * δ * σ g) * (σ h)⁻¹ := by simp [mul_inv_rev, map_mul, map_inv, mul_assoc]
      _ = h * (h⁻¹ * δ * σ h) * (σ h)⁻¹ := by rw [hEq]
      _ = δ := by group
  · intro s hs
    have hsEq : s⁻¹ * δ * σ s = δ := (Finset.mem_filter.mp hs).2
    refine ⟨s * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
    calc (s * h)⁻¹ * δ * σ (s * h)
        = h⁻¹ * (s⁻¹ * δ * σ s) * σ h := by simp [mul_inv_rev, map_mul, mul_assoc]
      _ = h⁻¹ * δ * σ h := by rw [hsEq]

/-- Orbit-stabilizer cardinality identity for $\sigma$-conjugation on a finite group `G`. -/
theorem card_sigmaStabilizer_mul_card_sigmaConjOrbit {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (σ : G ≃* G) (δ : G) :
    (sigmaStabilizer σ δ).card * (sigmaConjOrbit σ δ).card = Fintype.card G := by
  have h := twistedOrbitalSum_eq_card_stab_smul_sum_orbit (A := ℕ) σ (fun _ ↦ 1) δ
  simpa [twistedOrbitalSum_def] using h.symm

/-- **Finite-group twisted/ordinary orbital sum compatibility on orbits**. -/
theorem card_smul_sum_sigmaConjOrbit_eq_of_matching {G A : Type*} [Group G] [Fintype G]
    [DecidableEq G] [AddCommMonoid A] (σ : G ≃* G) (r : ℕ) (φ f : G → A) (δ : G)
    (hmatch : twistedOrbitalSum σ φ δ = orbitalSum f (twistedNorm σ r δ)) :
    Fintype.card G • ∑ x ∈ sigmaConjOrbit σ δ, φ x =
      (sigmaConjOrbit σ δ).card • orbitalSum f (twistedNorm σ r δ) := by
  rw [← hmatch, twistedOrbitalSum_eq_card_stab_smul_sum_orbit, ← mul_smul, mul_comm,
    card_sigmaStabilizer_mul_card_sigmaConjOrbit]

/-- **Weighted global matching identity** for any class function `χ : G → R` and matching pair
`(φ, f)` along $N_r$ with $\sigma^r = \mathrm{id}$. -/
theorem card_smul_weighted_sum_eq_of_matching {G R : Type*} [Group G] [Fintype G] [CommRing R]
    (σ : G ≃* G) {r : ℕ} (hσ : ∀ g : G, (σ^[r]) g = g) (χ φ f : G → R)
    (hχ : ∀ g x : G, χ (g⁻¹ * x * g) = χ x)
    (hmatch : ∀ δ : G, twistedOrbitalSum σ φ δ = orbitalSum f (twistedNorm σ r δ)) :
    (Fintype.card G : R) * ∑ δ : G, χ (twistedNorm σ r δ) * φ δ =
      ∑ δ : G, χ (twistedNorm σ r δ) * orbitalSum f (twistedNorm σ r δ) := by
  have h1 : ∑ δ : G, χ (twistedNorm σ r δ) * orbitalSum f (twistedNorm σ r δ) =
      ∑ δ : G, ∑ g : G, χ (twistedNorm σ r δ) * φ (g⁻¹ * δ * σ g) :=
    Finset.sum_congr rfl fun δ _ ↦ by rw [← hmatch δ, twistedOrbitalSum_def, Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  have hinner (g : G) : ∑ δ : G, χ (twistedNorm σ r δ) * φ (g⁻¹ * δ * σ g) =
      ∑ δ' : G, χ (twistedNorm σ r δ') * φ δ' := by
    let e : G ≃ G := (Equiv.mulLeft g).trans (Equiv.mulRight (σ g)⁻¹)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    have he : e δ = g * δ * (σ g)⁻¹ := rfl
    rw [he, show g⁻¹ * (g * δ * (σ g)⁻¹) * σ g = δ by group]
    have hnorm : twistedNorm σ r (g * δ * (σ g)⁻¹) = g * twistedNorm σ r δ * g⁻¹ := by
      simpa [inv_inv, map_inv] using twistedNorm_sigmaConj σ (hσ g⁻¹) (δ := δ)
    rw [hnorm]; simpa [inv_inv] using congrArg (· * φ δ) (hχ g⁻¹ (twistedNorm σ r δ))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end TwistedConjugacyNorm

/-! ### 6. Instantiated Sanity Witnesses (`n = 2` and `n = 3`) and Sharpness Witness -/

section SanityWitnesses

/-- Nonzero rational Hecke parameter $t = 4 \in \mathbb{Q}^\times$ used in sanity witnesses. -/
def ratParamFour : ℚˣ := Units.mk0 (4 : ℚ) (by norm_num)

/-- Underlying rational value of `ratParamFour`. -/
@[simp] theorem coe_ratParamFour : (ratParamFour : ℚ) = 4 := by rfl

/-- The Poincaré polynomial of $\mathrm{GL}_2$ at $t = 4$ is a unit in $\mathbb{Q}$ (value $5$). -/
theorem poincarePolyUniv_four_two_isUnit : IsUnit (poincarePolyUniv ratParamFour 2) := by
  rw [poincarePolyUniv_eq_qFactorial, coe_ratParamFour]
  have hval : QAnalogue.qFactorial (4 : ℚ) 2 = 5 := by
    simp [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_zero, QAnalogue.qInt_succ,
      QAnalogue.qInt_zero]; norm_num
  rw [hval]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The Poincaré polynomial of $\mathrm{GL}_3$ at $t = 4$ is a unit in $\mathbb{Q}$
(value $105$). -/
theorem poincarePolyUniv_four_three_isUnit : IsUnit (poincarePolyUniv ratParamFour 3) := by
  rw [poincarePolyUniv_eq_qFactorial, coe_ratParamFour]
  have hval : QAnalogue.qFactorial (4 : ℚ) 3 = 105 := by
    simp [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_zero, QAnalogue.qInt_succ,
      QAnalogue.qInt_zero]; norm_num
  rw [hval]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Unramified Satake parameters $\alpha = (3, 5)$ for $\mathrm{GL}_2$ over $\mathbb{Q}$. -/
def witnessSatakeTwo : Fin 2 → ℚˣ :=
  ![Units.mk0 (3 : ℚ) (by norm_num), Units.mk0 (5 : ℚ) (by norm_num)]

/-- Definitional formula for `witnessSatakeTwo`. -/
theorem witnessSatakeTwo_def :
    witnessSatakeTwo = ![Units.mk0 (3 : ℚ) (by norm_num), Units.mk0 (5 : ℚ) (by norm_num)] := by
  rfl

/-- First coordinate value of `witnessSatakeTwo`. -/
@[simp] theorem witnessSatakeTwo_zero : (witnessSatakeTwo 0 : ℚ) = 3 := by rfl

/-- Second coordinate value of `witnessSatakeTwo`. -/
@[simp] theorem witnessSatakeTwo_one : (witnessSatakeTwo 1 : ℚ) = 5 := by rfl

/-- Unramified Satake parameters $\alpha = (2, 3, 7)$ for $\mathrm{GL}_3$ over $\mathbb{Q}$. -/
def witnessSatakeThree : Fin 3 → ℚˣ :=
  ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (3 : ℚ) (by norm_num),
    Units.mk0 (7 : ℚ) (by norm_num)]

/-- Definitional formula for `witnessSatakeThree`. -/
theorem witnessSatakeThree_def :
    witnessSatakeThree =
      ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (3 : ℚ) (by norm_num),
        Units.mk0 (7 : ℚ) (by norm_num)] := by
  rfl

/-- First coordinate value of `witnessSatakeThree`. -/
@[simp] theorem witnessSatakeThree_zero : (witnessSatakeThree 0 : ℚ) = 2 := by rfl

/-- Second coordinate value of `witnessSatakeThree`. -/
@[simp] theorem witnessSatakeThree_one : (witnessSatakeThree 1 : ℚ) = 3 := by rfl

/-- Third coordinate value of `witnessSatakeThree`. -/
@[simp] theorem witnessSatakeThree_two : (witnessSatakeThree 2 : ℚ) = 7 := by rfl

/-- Explicit $n = 2$ Satake evaluation witness for $f_w^{(1)}$, $f_w^{(2)}$,
$T_{w,1}^{\mathrm{sh}}$, and $T_{w,2}^{\mathrm{sh}}$ at $\alpha = (3, 5)$ and
$q_{\mathrm{half}} = 2$. -/
private theorem witness_gl2_satakeEval :
    satakeEval ratParamFour 2 poincarePolyUniv_four_two_isUnit witnessSatakeTwo
        (kottwitzTransferHecke ratParamFour 2 poincarePolyUniv_four_two_isUnit 2 1) = 16 ∧
      satakeEval ratParamFour 2 poincarePolyUniv_four_two_isUnit witnessSatakeTwo
        (kottwitzTransferHecke ratParamFour 2 poincarePolyUniv_four_two_isUnit 2 2) = 136 ∧
      satakeEval ratParamFour 2 poincarePolyUniv_four_two_isUnit witnessSatakeTwo
        (shiftedElemSymmHecke ratParamFour 2 poincarePolyUniv_four_two_isUnit 2 1) = 16 ∧
      satakeEval ratParamFour 2 poincarePolyUniv_four_two_isUnit witnessSatakeTwo
        (shiftedElemSymmHecke ratParamFour 2 poincarePolyUniv_four_two_isUnit 2 2) = 60 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [satakeEval_kottwitzTransferHecke]; simp [witnessSatakeTwo, Fin.sum_univ_two]; norm_num
  · rw [satakeEval_kottwitzTransferHecke]; simp [witnessSatakeTwo, Fin.sum_univ_two]; norm_num
  · rw [satakeEval_shiftedElemSymmHecke, MvPolynomial.esymm_one]
    simp [witnessSatakeTwo, Fin.sum_univ_two]; norm_num
  · rw [satakeEval_shiftedElemSymmHecke, ← laurentEval_elemSymmLaurent,
      laurentEval_elemSymmLaurent_eq_sum]
    rw [show Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} by decide,
      Finset.sum_singleton]
    simp [witnessSatakeTwo, Fin.prod_univ_two]; norm_num

/-- Explicit $n = 2$ verification of the Hecke-algebra Newton identity at $\alpha = (3, 5)$ and
local Hecke polynomial factorization $(1 - 6 X)(1 - 10 X)$. -/
private theorem witness_gl2_newton_and_charPoly :
    satakeEval ratParamFour 2 poincarePolyUniv_four_two_isUnit witnessSatakeTwo
        (shiftedElemSymmHecke ratParamFour 2 poincarePolyUniv_four_two_isUnit 2 1 ^ 2 -
          (2 : ℚ) • shiftedElemSymmHecke ratParamFour 2 poincarePolyUniv_four_two_isUnit 2 2) =
      136 ∧
      heckeCharPoly ratParamFour 2 poincarePolyUniv_four_two_isUnit 2 witnessSatakeTwo =
        (1 - Polynomial.C (6 : ℚ) * Polynomial.X) * (1 - Polynomial.C (10 : ℚ) * Polynomial.X) := by
  refine ⟨by rw [← kottwitzTransferHecke_two_eq]; exact witness_gl2_satakeEval.2.1, ?_⟩
  rw [heckeCharPoly_eq_prod, Fin.prod_univ_two]
  simp only [witnessSatakeTwo, Nat.reduceSub, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Units.val_mk0]
  norm_num

/-- Explicit $n = 3$ Satake evaluation witness for $f_w^{(1)}, f_w^{(2)}, f_w^{(3)}$ and
$T_{w,1}^{\mathrm{sh}}, T_{w,2}^{\mathrm{sh}}, T_{w,3}^{\mathrm{sh}}$ at $\alpha = (2, 3, 7)$
and $q_{\mathrm{half}} = 2$. -/
private theorem witness_gl3_satakeEval :
    satakeEval ratParamFour 3 poincarePolyUniv_four_three_isUnit witnessSatakeThree
        (kottwitzTransferHecke ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 1) = 48 ∧
      satakeEval ratParamFour 3 poincarePolyUniv_four_three_isUnit witnessSatakeThree
        (kottwitzTransferHecke ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 2) = 992 ∧
      satakeEval ratParamFour 3 poincarePolyUniv_four_three_isUnit witnessSatakeThree
        (kottwitzTransferHecke ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 3) = 24192 ∧
      satakeEval ratParamFour 3 poincarePolyUniv_four_three_isUnit witnessSatakeThree
        (shiftedElemSymmHecke ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 1) = 48 ∧
      satakeEval ratParamFour 3 poincarePolyUniv_four_three_isUnit witnessSatakeThree
        (shiftedElemSymmHecke ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 2) = 656 ∧
      satakeEval ratParamFour 3 poincarePolyUniv_four_three_isUnit witnessSatakeThree
        (shiftedElemSymmHecke ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 3) = 2688 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [satakeEval_kottwitzTransferHecke]; simp [witnessSatakeThree, Fin.sum_univ_three]; norm_num
  · rw [satakeEval_kottwitzTransferHecke]; simp [witnessSatakeThree, Fin.sum_univ_three]; norm_num
  · rw [satakeEval_kottwitzTransferHecke]; simp [witnessSatakeThree, Fin.sum_univ_three]; norm_num
  · rw [satakeEval_shiftedElemSymmHecke, MvPolynomial.esymm_one]
    simp [witnessSatakeThree, Fin.sum_univ_three]; norm_num
  · rw [satakeEval_shiftedElemSymmHecke, ← laurentEval_elemSymmLaurent,
      laurentEval_elemSymmLaurent_eq_sum]
    rw [show Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
        {{0, 1}, {0, 2}, {1, 2}} by decide]
    have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    have h02 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    have hs1 : ({0, 1} : Finset (Fin 3)) ∉ ({{0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
    have hs2 : ({0, 2} : Finset (Fin 3)) ∉ ({{1, 2}} : Finset (Finset (Fin 3))) := by decide
    rw [Finset.sum_insert hs1, Finset.sum_insert hs2, Finset.sum_singleton,
      Finset.prod_insert h01, Finset.prod_singleton, Finset.prod_insert h02, Finset.prod_singleton,
      Finset.prod_insert h12, Finset.prod_singleton]
    simp [witnessSatakeThree]; norm_num
  · rw [satakeEval_shiftedElemSymmHecke, ← laurentEval_elemSymmLaurent,
      laurentEval_elemSymmLaurent_eq_sum]
    rw [show Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {Finset.univ} by decide,
      Finset.sum_singleton]
    simp [witnessSatakeThree, Fin.prod_univ_three]; norm_num

/-- Explicit $n = 3$ verification of the degree-`3` Hecke-algebra Newton identity at
$\alpha = (2, 3, 7)$ and local Hecke polynomial factorization $(1 - 8X)(1 - 12X)(1 - 28X)$. -/
private theorem witness_gl3_newton_and_charPoly :
    satakeEval ratParamFour 3 poincarePolyUniv_four_three_isUnit witnessSatakeThree
        (shiftedElemSymmHecke ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 1 ^ 3 -
          (3 : ℚ) •
            (shiftedElemSymmHecke ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 1 *
              shiftedElemSymmHecke ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 2) +
          (3 : ℚ) • shiftedElemSymmHecke ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 3) =
      24192 ∧
      heckeCharPoly ratParamFour 3 poincarePolyUniv_four_three_isUnit 2 witnessSatakeThree =
        (1 - Polynomial.C (8 : ℚ) * Polynomial.X) *
          (1 - Polynomial.C (12 : ℚ) * Polynomial.X) *
          (1 - Polynomial.C (28 : ℚ) * Polynomial.X) := by
  refine ⟨by rw [← kottwitzTransferHecke_three_eq]; exact witness_gl3_satakeEval.2.2.1, ?_⟩
  rw [heckeCharPoly_eq_prod, Fin.prod_univ_three]
  simp only [witnessSatakeThree, Nat.reduceSub, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Units.val_mk0]
  norm_num

/-- **Negative sharpness witness**: `satakeEval` distinguishes non-Weyl-conjugate Satake
parameters $\alpha = (2, 3)$ and $\beta = (2, 5)$ for $\mathrm{GL}_2$. -/
private theorem witness_satakeEval_distinguishes_non_weyl_conjugate :
    let α : Fin 2 → ℚˣ := ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (3 : ℚ) (by norm_num)]
    let β : Fin 2 → ℚˣ := ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (5 : ℚ) (by norm_num)]
    satakeEval ratParamFour 2 poincarePolyUniv_four_two_isUnit α ≠
      satakeEval ratParamFour 2 poincarePolyUniv_four_two_isUnit β := by
  intro α β hEq
  have h1 := AlgHom.congr_fun hEq
    (kottwitzTransferHecke ratParamFour 2 poincarePolyUniv_four_two_isUnit 2 1)
  rw [satakeEval_kottwitzTransferHecke, satakeEval_kottwitzTransferHecke] at h1
  simp only [α, β, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Units.val_mk0, pow_one] at h1
  norm_num at h1

end SanityWitnesses

end PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual
