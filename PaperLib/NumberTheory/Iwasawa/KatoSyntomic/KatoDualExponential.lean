module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Crystalline Dual Pairs, Bloch-Kato Euler Operators, and Kato's Dual-Exponential Pairing

This module formalizes the crystalline linear algebra and local syntomic cohomology underlying the
Bloch-Kato exponential and dual-exponential pairings (S. Bloch and K. Kato (1990), *The Grothendieck
Festschrift*, Vol. I, pp. 333-400, Section 4) and Kato's explicit reciprocity law for modular
motives (K. Kato (2004), *Asterisque* **295**, Sections 9.4, 12.4, and 14):

1. **Weight-$k$ paired crystalline Dieudonne modules and canonical linear duals**: paired modules
   $(D, D')$ over a commutative ring $K$ with a $K$-bilinear de Rham pairing
   $B : D \to_K D' \to_K K$, Frobenius automorphisms $\varphi$ and $\varphi'$, prime unit
   $p \in K^\times$, and weight-$k$ similitude $B(\varphi x, \varphi' y) = p^{k - 1} B(x, y)$.
2. **Bloch-Kato and Coleman Euler operators and contragredient Frobenius adjointness**: exact
   $B$-adjointness between $1 - p^{-r}\varphi$ and $1 - p^{(k - r) - 1}(\varphi')^{-1}$, and
   between $1 - p^{r - 1}\varphi^{-1}$ and $1 - p^{-(k - r)}\varphi'$.
3. **Orthogonal Hodge filtrations, Fontaine-Messing syntomic $H^1_f$, and Herr local Tate duality**:
   tangent quotient pairing $(D / \mathrm{Fil}^r D) \times \mathrm{Fil}^{k - r} D' \to K$, the
   syntomic isomorphism $(D / \mathrm{Fil}^r D) \simeq_K H^1_{\mathrm{syn}}(D, r)$, Kato's
   $\mathrm{bkDualExp}$, cohomological $\mathrm{localTatePair}$ against $\mathrm{bkExp}$,
   contragredient isometry, and the Frobenius eigenvector Euler multiplier.
4. **Rank-$2$ modular Cayley-Hamilton Hecke quadratic theory and arithmetic instances**: automatic
   invertibility of $\varphi$ from $\varphi^2 - a_p \varphi + d_p = 0$, rational inversion of
   $1 - p^{-r}\varphi$, explicit $\{\mathrm{id}, \varphi\}$ formula for $\mathrm{bkDualExp}$,
   symplectic companion matrices, rank-$1$ cyclotomic ($p = 5$) and rank-$2$ irreducible $X_0(11)$
   ($p = 3$) instances, and sharpness counterexamples.

## Main declarations

* `CrystallineDualPair`, `tateModuleDualPair`: paired crystalline Dieudonne modules and linear dual.
* `frobSub`, `frobInvSub`, `deRhamPair_frobSub_left`, `deRhamPair_frobInvSub_left`: Euler adjoints.
* `IsOrthogonalFiltration`, `inducedTangentPairing`, `SyntomicH1`, `syntomicTangentEquiv`:
  tangent quotient pairing and syntomic exponential isomorphism.
* `bkDualExp`, `DualHerrH1`, `localTatePair`, `bkExp`,
  `deRhamPair_bkDualExp_eq_localTatePair_bkExp`: Kato's explicit syntomic reciprocity law.
* `IsHeckeQuadratic`, `heckeFrobEquiv`, `heckeEulerFactor`, `heckeFrobSubEquiv`,
  `bkDualExp_eq_hecke_basis`: rational Cayley-Hamilton Hecke inversion and basis formulas.
* `modularSymplecticPair`, `cyclotomicPairQ5`, `modularX011PairQ3`, `splitMultPairQ3`: concrete
  producers and sharpness theorems (`source/.../KatoDualExponential.tex`).
-/

@[expose] public section

namespace NumberTheory.Iwasawa.KatoSyntomic.KatoDualExponential

/-! ### Section 1: Weight-`k` Paired Crystalline Dieudonne Modules and Linear Duals -/

/-- A weight-`weight` paired crystalline Dieudonne module over a commutative ring `K` on `(D, D')`
with `K`-bilinear de Rham pairing `deRhamPair`, prime unit `pUnit`, Frobenius automorphisms `phi`
and `phiDual`, and Poincare-crystalline similitude `B(φ x, φ' y) = p^(weight - 1) * B(x, y)`. -/
structure CrystallineDualPair (K : Type*) [CommRing K]
    (D D' : Type*) [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D'] where
  /-- The underlying `K`-bilinear de Rham pairing `D →ₗ[K] D' →ₗ[K] K`. -/
  deRhamPair : D →ₗ[K] D' →ₗ[K] K
  /-- The invertible prime scalar `p ∈ Kˣ`. -/
  pUnit : Kˣ
  /-- The motivic Poincare similitude weight `k ∈ ℤ`. -/
  weight : ℤ
  /-- The crystalline Frobenius automorphism on `D`. -/
  phi : D ≃ₗ[K] D
  /-- The contragredient crystalline Frobenius automorphism on `D'`. -/
  phiDual : D' ≃ₗ[K] D'
  /-- Weight-`k` Frobenius similitude compatibility of `deRhamPair`. -/
  frob_similitude : ∀ (x : D) (y : D'),
    deRhamPair (phi x) (phiDual y) = ((pUnit ^ (weight - 1) : Kˣ) : K) * deRhamPair x y

/-- Canonical `K`-bilinear evaluation pairing `D →ₗ[K] Module.Dual K D →ₗ[K] K`. -/
def evalPairing (K D : Type*) [CommRing K] [AddCommGroup D] [Module K D] :
    D →ₗ[K] Module.Dual K D →ₗ[K] K :=
  LinearMap.id.flip

section GeneralPair

variable {K D D' : Type*} [CommRing K] [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D']

/-- Dual critical Tate twist `r' = weight - r` attached to a twist `r : ℤ`. -/
def CrystallineDualPair.dualTwist (P : CrystallineDualPair K D D') (r : ℤ) : ℤ :=
  P.weight - r

/-- Swapping `(D, phi)` and `(D', phiDual)` with flipped pairing gives the symmetric dual pair. -/
def CrystallineDualPair.symm (P : CrystallineDualPair K D D') : CrystallineDualPair K D' D where
  deRhamPair := P.deRhamPair.flip
  pUnit := P.pUnit
  weight := P.weight
  phi := P.phiDual
  phiDual := P.phi
  frob_similitude y x := P.frob_similitude x y

/-- Canonical crystalline dual pair on `(D, Module.Dual K D)` for any `pUnit : Kˣ`, `weight : ℤ`,
and `phi : D ≃ₗ[K] D` (realizing `φ_{D*(1)} = p⁻¹ (φ⁻¹)^∨` at `weight = 0`). -/
def tateModuleDualPair (pUnit : Kˣ) (weight : ℤ) (phi : D ≃ₗ[K] D) :
    CrystallineDualPair K D (Module.Dual K D) where
  deRhamPair := evalPairing K D
  pUnit := pUnit
  weight := weight
  phi := phi
  phiDual := (pUnit ^ (weight - 1)) • phi.symm.dualMap
  frob_similitude x f := by
    change (((pUnit ^ (weight - 1) : Kˣ) : K) • (f (phi.symm (phi x)))) =
      ((pUnit ^ (weight - 1) : Kˣ) : K) * f x
    rw [phi.symm_apply_apply, smul_eq_mul]

/-- Dual critical twisting `r ↦ weight - r` is involutive. -/
@[scoped simp]
theorem CrystallineDualPair.dualTwist_dualTwist (P : CrystallineDualPair K D D') (r : ℤ) :
    P.dualTwist (P.dualTwist r) = r := by
  dsimp only [CrystallineDualPair.dualTwist]
  ring

/-- A twist `r` equals its dual twist `weight - r` if and only if `weight = 2 * r`. -/
theorem CrystallineDualPair.dualTwist_eq_self_iff (P : CrystallineDualPair K D D') (r : ℤ) :
    P.dualTwist r = r ↔ P.weight = 2 * r := by
  dsimp only [CrystallineDualPair.dualTwist]
  omega

/-- Double symmetry on `CrystallineDualPair` is the identity. -/
@[scoped simp]
theorem CrystallineDualPair.symm_symm (P : CrystallineDualPair K D D') : P.symm.symm = P := rfl

/-- Partial Frobenius transport moving `phi` on `D` to `p^(weight - 1) • phiDual.symm` on `D'`. -/
theorem CrystallineDualPair.deRhamPair_phi_left (P : CrystallineDualPair K D D') (x : D) (y : D') :
    P.deRhamPair (P.phi x) y =
      ((P.pUnit ^ (P.weight - 1) : Kˣ) : K) * P.deRhamPair x (P.phiDual.symm y) := by
  have h := P.frob_similitude x (P.phiDual.symm y)
  rw [P.phiDual.apply_symm_apply] at h
  exact h

/-- Partial Frobenius transport moving `phi.symm` on `D` to `p^(1 - weight) • phiDual` on `D'`. -/
theorem CrystallineDualPair.deRhamPair_phi_symm_left
    (P : CrystallineDualPair K D D') (x : D) (y : D') :
    P.deRhamPair (P.phi.symm x) y =
      ((P.pUnit ^ (1 - P.weight) : Kˣ) : K) * P.deRhamPair x (P.phiDual y) := by
  have h := P.frob_similitude (P.phi.symm x) y
  rw [P.phi.apply_symm_apply] at h
  have hpow :
      ((P.pUnit ^ (1 - P.weight) : Kˣ) : K) * ((P.pUnit ^ (P.weight - 1) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← zpow_add]
    have hexp : (1 - P.weight) + (P.weight - 1) = 0 := by ring
    rw [hexp, zpow_zero, Units.val_one]
  linear_combination ((P.pUnit ^ (1 - P.weight) : Kˣ) : K) * h.symm -
    P.deRhamPair (P.phi.symm x) y * hpow

/-- Inverse Frobenius similitude law `B(φ⁻¹ x, (φ')⁻¹ y) = p^(1 - weight) * B(x, y)`. -/
theorem CrystallineDualPair.deRhamPair_phi_symm_phiDual_symm
    (P : CrystallineDualPair K D D') (x : D) (y : D') :
    P.deRhamPair (P.phi.symm x) (P.phiDual.symm y) =
      ((P.pUnit ^ (1 - P.weight) : Kˣ) : K) * P.deRhamPair x y := by
  rw [P.deRhamPair_phi_symm_left, P.phiDual.apply_symm_apply]

/-- Explicit action of the contragredient Frobenius on `tateModuleDualPair`. -/
@[scoped simp]
theorem tateModuleDualPair_apply (pUnit : Kˣ) (weight : ℤ) (phi : D ≃ₗ[K] D)
    (f : Module.Dual K D) (x : D) :
    (tateModuleDualPair pUnit weight phi).phiDual f x =
      ((pUnit ^ (weight - 1) : Kˣ) : K) * f (phi.symm x) := by
  change (((pUnit ^ (weight - 1) : Kˣ) : K) • (f (phi.symm x))) = _
  rw [smul_eq_mul]

/-! ### Section 2: Bloch-Kato Euler Operators and Contragredient Frobenius Adjointness -/

/-- Covariant Bloch-Kato crystalline Euler operator `Φ⁺_r = id - p^(-r) • φ` on `D`. -/
def frobSub (P : CrystallineDualPair K D D') (r : ℤ) : D →ₗ[K] D :=
  LinearMap.id - ((P.pUnit ^ (-r) : Kˣ) : K) • P.phi.toLinearMap

/-- Coleman norm-regularization Euler operator `Φ⁻_r = id - p^(r - 1) • φ⁻¹` on `D`. -/
def frobInvSub (P : CrystallineDualPair K D D') (r : ℤ) : D →ₗ[K] D :=
  LinearMap.id - ((P.pUnit ^ (r - 1) : Kˣ) : K) • P.phi.symm.toLinearMap

/-- Dual covariant Euler operator `Ψ⁺_{k - r} = id - p^(-(k - r)) • φ'` on `D'`. -/
def dualFrobSub (P : CrystallineDualPair K D D') (r : ℤ) : D' →ₗ[K] D' :=
  LinearMap.id - ((P.pUnit ^ (-P.dualTwist r) : Kˣ) : K) • P.phiDual.toLinearMap

/-- Dual Coleman Euler operator `Ψ⁻_{k - r} = id - p^((k - r) - 1) • (φ')⁻¹` on `D'`. -/
def dualFrobInvSub (P : CrystallineDualPair K D D') (r : ℤ) : D' →ₗ[K] D' :=
  LinearMap.id - ((P.pUnit ^ (P.dualTwist r - 1) : Kˣ) : K) • P.phiDual.symm.toLinearMap

/-- Pointwise evaluation of `frobSub`. -/
@[scoped simp]
theorem frobSub_apply (P : CrystallineDualPair K D D') (r : ℤ) (x : D) :
    frobSub P r x = x - ((P.pUnit ^ (-r) : Kˣ) : K) • P.phi x := rfl

/-- Pointwise evaluation of `frobInvSub`. -/
@[scoped simp]
theorem frobInvSub_apply (P : CrystallineDualPair K D D') (r : ℤ) (x : D) :
    frobInvSub P r x = x - ((P.pUnit ^ (r - 1) : Kˣ) : K) • P.phi.symm x := rfl

/-- Pointwise evaluation of `dualFrobSub`. -/
@[scoped simp]
theorem dualFrobSub_apply (P : CrystallineDualPair K D D') (r : ℤ) (y : D') :
    dualFrobSub P r y = y - ((P.pUnit ^ (-P.dualTwist r) : Kˣ) : K) • P.phiDual y := rfl

/-- Pointwise evaluation of `dualFrobInvSub`. -/
@[scoped simp]
theorem dualFrobInvSub_apply (P : CrystallineDualPair K D D') (r : ℤ) (y : D') :
    dualFrobInvSub P r y = y - ((P.pUnit ^ (P.dualTwist r - 1) : Kˣ) : K) • P.phiDual.symm y := rfl

/-- The crystalline Euler operators `1 - p^(-r) φ` and `1 - p^(r - 1) φ⁻¹` commute on `D`. -/
theorem frobSub_comp_frobInvSub (P : CrystallineDualPair K D D') (r : ℤ) :
    (frobSub P r).comp (frobInvSub P r) = (frobInvSub P r).comp (frobSub P r) := by
  ext x
  simp only [LinearMap.comp_apply, frobSub_apply, frobInvSub_apply, map_sub, map_smul,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  module

/-- The dual crystalline Euler operators `Ψ⁺_{k - r}` and `Ψ⁻_{k - r}` commute on `D'`. -/
theorem dualFrobSub_comp_dualFrobInvSub (P : CrystallineDualPair K D D') (r : ℤ) :
    (dualFrobSub P r).comp (dualFrobInvSub P r) = (dualFrobInvSub P r).comp (dualFrobSub P r) :=
  frobSub_comp_frobInvSub P.symm (P.dualTwist r)

/-- Exact Frobenius adjointness I: `1 - p^(-r) φ` is `B`-adjoint to `1 - p^((k - r) - 1) (φ')⁻¹`. -/
theorem deRhamPair_frobSub_left (P : CrystallineDualPair K D D') (r : ℤ) (x : D) (y : D') :
    P.deRhamPair (frobSub P r x) y = P.deRhamPair x (dualFrobInvSub P r y) := by
  simp only [frobSub_apply, dualFrobInvSub_apply, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hexp : -r + (P.weight - 1) = P.dualTwist r - 1 := by
    dsimp only [CrystallineDualPair.dualTwist]
    ring
  rw [P.deRhamPair_phi_left, ← mul_assoc, ← Units.val_mul, ← zpow_add, hexp]

/-- Exact Frobenius adjointness II: `1 - p^(r - 1) φ⁻¹` is `B`-adjoint to `1 - p^(-(k - r)) φ'`. -/
theorem deRhamPair_frobInvSub_left (P : CrystallineDualPair K D D') (r : ℤ) (x : D) (y : D') :
    P.deRhamPair (frobInvSub P r x) y = P.deRhamPair x (dualFrobSub P r y) := by
  simp only [frobInvSub_apply, dualFrobSub_apply, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hexp : (r - 1) + (1 - P.weight) = -P.dualTwist r := by
    dsimp only [CrystallineDualPair.dualTwist]
    ring
  rw [P.deRhamPair_phi_symm_left, ← mul_assoc, ← Units.val_mul, ← zpow_add, hexp]

/-- Inverse Euler adjointness when `eSub` lifts `frobSub` and `eDual` lifts `dualFrobInvSub`. -/
theorem deRhamPair_frobSub_inv_left (P : CrystallineDualPair K D D') (r : ℤ)
    (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r)
    (eDual : D' ≃ₗ[K] D') (heDual : eDual.toLinearMap = dualFrobInvSub P r) (x : D) (y : D') :
    P.deRhamPair (eSub.symm x) y = P.deRhamPair x (eDual.symm y) := by
  have hx : frobSub P r (eSub.symm x) = x := by
    rw [← heSub]
    exact eSub.apply_symm_apply x
  have hy : dualFrobInvSub P r (eDual.symm y) = y := by
    rw [← heDual]
    exact eDual.apply_symm_apply y
  calc
    P.deRhamPair (eSub.symm x) y
        = P.deRhamPair (eSub.symm x) (dualFrobInvSub P r (eDual.symm y)) := by rw [hy]
    _ = P.deRhamPair (frobSub P r (eSub.symm x)) (eDual.symm y) :=
          (deRhamPair_frobSub_left P r (eSub.symm x) (eDual.symm y)).symm
    _ = P.deRhamPair x (eDual.symm y) := by rw [hx]

/-! ### Section 3: Orthogonal Filtrations, Tangent Pairings, and Syntomic `H¹_f` -/

/-- Orthogonality of Hodge submodules `filD ⊆ D` and `filDual ⊆ D'` under `B`. -/
def IsOrthogonalFiltration (B : D →ₗ[K] D' →ₗ[K] K)
    (filD : Submodule K D) (filDual : Submodule K D') : Prop :=
  ∀ x ∈ filD, ∀ y ∈ filDual, B x y = 0

/-- Induced Bloch-Kato tangent-differential pairing `(D ⧸ filD) →ₗ[K] filDual →ₗ[K] K`. -/
def inducedTangentPairing (P : CrystallineDualPair K D D')
    (filD : Submodule K D) (filDual : Submodule K D')
    (hOrth : IsOrthogonalFiltration P.deRhamPair filD filDual) :
    (D ⧸ filD) →ₗ[K] filDual →ₗ[K] K :=
  Submodule.liftQ filD (P.deRhamPair.flip.domRestrict filDual).flip
    (fun x hx => LinearMap.ext fun ω => hOrth x hx ω.1 ω.2)

/-- Induced cotangent-tangent de Rham pairing `filD →ₗ[K] (D' ⧸ filDual) →ₗ[K] K`. -/
def inducedCotangentPairing (P : CrystallineDualPair K D D')
    (filD : Submodule K D) (filDual : Submodule K D')
    (hOrth : IsOrthogonalFiltration P.deRhamPair filD filDual) :
    filD →ₗ[K] (D' ⧸ filDual) →ₗ[K] K :=
  (inducedTangentPairing P.symm filDual filD (fun y hy x hx => hOrth x hx y hy)).flip

/-- Evaluation of `inducedTangentPairing` on a quotient class `Submodule.Quotient.mk x`. -/
@[scoped simp]
theorem inducedTangentPairing_mk (P : CrystallineDualPair K D D')
    (filD : Submodule K D) (filDual : Submodule K D')
    (hOrth : IsOrthogonalFiltration P.deRhamPair filD filDual) (x : D) (ω : filDual) :
    inducedTangentPairing P filD filDual hOrth (Submodule.Quotient.mk x) ω = P.deRhamPair x ω.1 :=
  rfl

/-- Evaluation of `inducedCotangentPairing` on a quotient class `Submodule.Quotient.mk y`. -/
@[scoped simp]
theorem inducedCotangentPairing_mk (P : CrystallineDualPair K D D')
    (filD : Submodule K D) (filDual : Submodule K D')
    (hOrth : IsOrthogonalFiltration P.deRhamPair filD filDual) (u : filD) (y : D') :
    inducedCotangentPairing P filD filDual hOrth u (Submodule.Quotient.mk y) = P.deRhamPair u.1 y :=
  rfl

/-- Quotient-descent obstruction when `(filD, filDual)` is not `B`-orthogonal. -/
theorem no_quotient_descent_of_not_isOrthogonalFiltration (B : D →ₗ[K] D' →ₗ[K] K)
    (filD : Submodule K D) (filDual : Submodule K D')
    (hNotOrth : ¬ IsOrthogonalFiltration B filD filDual) :
    ¬ ∃ Q : (D ⧸ filD) →ₗ[K] filDual →ₗ[K] K,
      ∀ (x : D) (ω : filDual), Q (Submodule.Quotient.mk x) ω = B x ω.1 := by
  rintro ⟨Q, hQ⟩
  apply hNotOrth
  intro x hx y hy
  have hmk : (Submodule.Quotient.mk x : D ⧸ filD) = 0 := (Submodule.Quotient.mk_eq_zero filD).mpr hx
  have hval := hQ x ⟨y, hy⟩
  rw [hmk, map_zero, LinearMap.zero_apply] at hval
  exact hval.symm

/-- Fontaine-Messing syntomic differential `d_r(x) = ((1 - p^(-r) φ) x, [x])`. -/
def syntomicDiff (P : CrystallineDualPair K D D') (r : ℤ) (filD : Submodule K D) :
    D →ₗ[K] D × (D ⧸ filD) :=
  LinearMap.prod (frobSub P r) (Submodule.mkQ filD)

/-- Fontaine-Messing syntomic cohomology `H¹_syn(D, r) = (D × (D ⧸ filD)) ⧸ im(d_r)`. -/
abbrev SyntomicH1 (P : CrystallineDualPair K D D') (r : ℤ) (filD : Submodule K D) : Type _ :=
  (D × (D ⧸ filD)) ⧸ LinearMap.range (syntomicDiff P r filD)

/-- Unregularized Bloch-Kato tangent exponential `(D ⧸ filD) →ₗ[K] SyntomicH1 P r filD`. -/
def syntomicTangentExp (P : CrystallineDualPair K D D') (r : ℤ) (filD : Submodule K D) :
    (D ⧸ filD) →ₗ[K] SyntomicH1 P r filD :=
  (Submodule.mkQ (LinearMap.range (syntomicDiff P r filD))).comp (LinearMap.inr K D (D ⧸ filD))

end GeneralPair

/-- Cocycle-level syntomic retraction `(z, q) ↦ q - [eSub⁻¹ z]` onto `D ⧸ filD`. -/
def syntomicRetractCocycle {K D : Type*} [CommRing K] [AddCommGroup D] [Module K D]
    (filD : Submodule K D) (eSub : D ≃ₗ[K] D) : (D × (D ⧸ filD)) →ₗ[K] (D ⧸ filD) :=
  LinearMap.snd K D (D ⧸ filD) -
    ((Submodule.mkQ filD).comp eSub.symm.toLinearMap).comp (LinearMap.fst K D (D ⧸ filD))

section SyntomicAndHerr

variable {K D D' : Type*} [CommRing K] [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D']

/-- Kernel of the syntomic differential `d_r` equals `{x ∈ filD | (1 - p^(-r) φ) x = 0}` (`H⁰`). -/
theorem mem_ker_syntomicDiff_iff (P : CrystallineDualPair K D D') (r : ℤ)
    (filD : Submodule K D) (x : D) :
    x ∈ LinearMap.ker (syntomicDiff P r filD) ↔ frobSub P r x = 0 ∧ x ∈ filD := by
  change (frobSub P r x, (Submodule.Quotient.mk x : D ⧸ filD)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero]

/-- Bloch-Kato Theorem 4.1(1): `ker(syntomicTangentExp)` is the image of `ker(1 - p^(-r) φ)`. -/
theorem mem_ker_syntomicTangentExp_iff (P : CrystallineDualPair K D D') (r : ℤ)
    (filD : Submodule K D) (q : D ⧸ filD) :
    q ∈ LinearMap.ker (syntomicTangentExp P r filD) ↔
      ∃ u : D, frobSub P r u = 0 ∧ Submodule.Quotient.mk u = q := by
  change Submodule.Quotient.mk ((0 : D), q) = (0 : SyntomicH1 P r filD) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    have hpair : (frobSub P r u, (Submodule.Quotient.mk u : D ⧸ filD)) = (0, q) := hu
    exact ⟨u, (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
  · rintro ⟨u, hu0, huq⟩
    refine ⟨u, ?_⟩
    change (frobSub P r u, (Submodule.Quotient.mk u : D ⧸ filD)) = (0, q)
    rw [hu0, huq]

/-- The cocycle retraction `syntomicRetractCocycle` vanishes on coboundaries `im(d_r)`. -/
theorem syntomicRetractCocycle_comp_syntomicDiff (P : CrystallineDualPair K D D') (r : ℤ)
    (filD : Submodule K D) (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r) :
    (syntomicRetractCocycle filD eSub).comp (syntomicDiff P r filD) = 0 := by
  ext x
  change (Submodule.Quotient.mk x : D ⧸ filD) -
    Submodule.Quotient.mk (eSub.symm (frobSub P r x)) = 0
  have hx : eSub.symm (frobSub P r x) = x := by
    rw [← heSub]
    exact eSub.symm_apply_apply x
  rw [hx, sub_self]

/-- Cohomological syntomic retraction `SyntomicH1 P r filD →ₗ[K] (D ⧸ filD)`. -/
def syntomicRetract (P : CrystallineDualPair K D D') (r : ℤ) (filD : Submodule K D)
    (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r) :
    SyntomicH1 P r filD →ₗ[K] (D ⧸ filD) :=
  Submodule.liftQ (LinearMap.range (syntomicDiff P r filD)) (syntomicRetractCocycle filD eSub)
    (by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun (syntomicRetractCocycle_comp_syntomicDiff P r filD eSub heSub) x)

/-- Left inverse identity `syntomicRetract (syntomicTangentExp q) = q`. -/
@[scoped simp]
theorem syntomicRetract_syntomicTangentExp (P : CrystallineDualPair K D D') (r : ℤ)
    (filD : Submodule K D) (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r)
    (q : D ⧸ filD) :
    syntomicRetract P r filD eSub heSub (syntomicTangentExp P r filD q) = q := by
  change q - (Submodule.Quotient.mk (eSub.symm 0) : D ⧸ filD) = q
  rw [map_zero, Submodule.Quotient.mk_zero, sub_zero]

/-- Right inverse identity `syntomicTangentExp (syntomicRetract c) = c` on `SyntomicH1`. -/
@[scoped simp]
theorem syntomicTangentExp_syntomicRetract (P : CrystallineDualPair K D D') (r : ℤ)
    (filD : Submodule K D) (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r)
    (c : SyntomicH1 P r filD) :
    syntomicTangentExp P r filD (syntomicRetract P r filD eSub heSub c) = c := by
  refine Submodule.Quotient.induction_on _ c (fun zq => ?_)
  rcases zq with ⟨z, q⟩
  change Submodule.Quotient.mk ((0 : D), q - Submodule.Quotient.mk (eSub.symm z)) =
    Submodule.Quotient.mk (z, q)
  rw [Submodule.Quotient.eq]
  refine ⟨-(eSub.symm z), ?_⟩
  have hz : frobSub P r (eSub.symm z) = z := by
    rw [← heSub]
    exact eSub.apply_symm_apply z
  ext
  · change frobSub P r (-(eSub.symm z)) = (0 : D) - z
    rw [map_neg, hz, zero_sub]
  · change (Submodule.Quotient.mk (-(eSub.symm z)) : D ⧸ filD) =
      (q - Submodule.Quotient.mk (eSub.symm z)) - q
    rw [Submodule.Quotient.mk_neg]
    abel

/-- Bloch-Kato Theorem 4.1(2): `(D ⧸ filD) ≃ₗ[K] SyntomicH1 P r filD` when `1 - p^(-r) φ` is
invertible via `eSub`. -/
def syntomicTangentEquiv (P : CrystallineDualPair K D D') (r : ℤ) (filD : Submodule K D)
    (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r) :
    (D ⧸ filD) ≃ₗ[K] SyntomicH1 P r filD :=
  LinearEquiv.ofLinearMap (syntomicTangentExp P r filD) (syntomicRetract P r filD eSub heSub)
    (LinearMap.ext fun c => syntomicTangentExp_syntomicRetract P r filD eSub heSub c)
    (LinearMap.ext fun q => syntomicRetract_syntomicTangentExp P r filD eSub heSub q)

/-! ### Section 4: Kato's `bkDualExp`, Herr Cohomology `localTatePair`, and `bkExp` -/

/-- Kato's Euler-regularized dual exponential `(1 - p^(-r) φ)⁻¹ ∘ (1 - p^(r - 1) φ⁻¹)` on `D`. -/
def bkDualExp (P : CrystallineDualPair K D D') (r : ℤ) (eSub : D ≃ₗ[K] D) : D →ₗ[K] D :=
  eSub.symm.toLinearMap.comp (frobInvSub P r)

/-- Contragredient Euler-regularized dual exponential `(1 - p^(-(k - r)) φ')⁻¹ ∘ Ψ⁻_{k - r}`. -/
def dualBkDualExp (P : CrystallineDualPair K D D') (r : ℤ) (eDualSub : D' ≃ₗ[K] D') : D' →ₗ[K] D' :=
  eDualSub.symm.toLinearMap.comp (dualFrobInvSub P r)

/-- Coleman syntomic cohomology class `c_r(z) = [(- (1 - p^(r - 1) φ⁻¹) z, 0)] ∈ SyntomicH1`. -/
def colemanSyntomicClass (P : CrystallineDualPair K D D') (r : ℤ) (filD : Submodule K D) :
    D →ₗ[K] SyntomicH1 P r filD :=
  (Submodule.mkQ (LinearMap.range (syntomicDiff P r filD))).comp
    ((LinearMap.inl K D (D ⧸ filD)).comp (-(frobInvSub P r)))

/-- Dual Herr differential `δ_r(y) = (Ψ⁻_{k - r} y, Ψ⁺_{k - r} y)` into `D' × D'`. -/
def dualHerrDiff (P : CrystallineDualPair K D D') (r : ℤ) : D' →ₗ[K] D' × D' :=
  LinearMap.prod (dualFrobInvSub P r) (dualFrobSub P r)

/-- Dual Herr cohomology module `H¹_Herr(D', r) = (D' × D') ⧸ im(δ_r)`. -/
abbrev DualHerrH1 (P : CrystallineDualPair K D D') (r : ℤ) : Type _ :=
  (D' × D') ⧸ LinearMap.range (dualHerrDiff P r)

/-- Cocycle-level Herr pairing `z, (u', v') ↦ B(Φ⁻_r z, u') - B(Φ⁺_r z, v')`. -/
def herrCocyclePair (P : CrystallineDualPair K D D') (r : ℤ) : D →ₗ[K] (D' × D') →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun z uv => P.deRhamPair (frobInvSub P r z) uv.1 - P.deRhamPair (frobSub P r z) uv.2)
    (fun z₁ z₂ uv => by
      simp only [map_add, LinearMap.add_apply]
      ring)
    (fun c z uv => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun z uv₁ uv₂ => by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring)
    (fun c z uv => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      ring)

/-- The Herr cocycle pairing vanishes identically on coboundaries `dualHerrDiff P r y`. -/
theorem herrCocyclePair_dualHerrDiff (P : CrystallineDualPair K D D') (r : ℤ) (z : D) (y : D') :
    herrCocyclePair P r z (dualHerrDiff P r y) = 0 := by
  change P.deRhamPair (frobInvSub P r z) (dualFrobInvSub P r y) -
    P.deRhamPair (frobSub P r z) (dualFrobSub P r y) = 0
  rw [deRhamPair_frobInvSub_left, deRhamPair_frobSub_left]
  have hcomm := LinearMap.congr_fun (dualFrobSub_comp_dualFrobInvSub P r) y
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, sub_self]

/-- Cohomological local Tate pairing `D →ₗ[K] DualHerrH1 P r →ₗ[K] K`. -/
def localTatePair (P : CrystallineDualPair K D D') (r : ℤ) : D →ₗ[K] DualHerrH1 P r →ₗ[K] K where
  toFun z :=
    Submodule.liftQ (LinearMap.range (dualHerrDiff P r)) (herrCocyclePair P r z)
      (by
        rintro _ ⟨y, rfl⟩
        exact herrCocyclePair_dualHerrDiff P r z y)
  map_add' z₁ z₂ :=
    LinearMap.ext fun c => Submodule.Quotient.induction_on _ c fun _ => by
      simp only [Submodule.liftQ_apply, map_add, LinearMap.add_apply]
  map_smul' a z :=
    LinearMap.ext fun c => Submodule.Quotient.induction_on _ c fun _ => by
      simp only [Submodule.liftQ_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Evaluation of `localTatePair` on a quotient class `Submodule.Quotient.mk (u', v')`. -/
@[scoped simp]
theorem localTatePair_mk (P : CrystallineDualPair K D D') (r : ℤ) (z : D) (u' v' : D') :
    localTatePair P r z (Submodule.Quotient.mk (u', v')) =
      P.deRhamPair (frobInvSub P r z) u' - P.deRhamPair (frobSub P r z) v' := rfl

/-- Bloch-Kato exponential map `filDual →ₗ[K] DualHerrH1 P r` sending `ω ↦ [(eDual⁻¹ ω, 0)]`. -/
def bkExp (P : CrystallineDualPair K D D') (r : ℤ) (filDual : Submodule K D')
    (eDual : D' ≃ₗ[K] D') : filDual →ₗ[K] DualHerrH1 P r :=
  (Submodule.mkQ (LinearMap.range (dualHerrDiff P r))).comp
    ((LinearMap.inl K D' D').comp (eDual.symm.toLinearMap.comp filDual.subtype))

/-- Retracting `colemanSyntomicClass P r filD z` recovers `[bkDualExp P r eSub z]`. -/
theorem syntomicRetract_colemanSyntomicClass (P : CrystallineDualPair K D D') (r : ℤ)
    (filD : Submodule K D) (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r) (z : D) :
    syntomicRetract P r filD eSub heSub (colemanSyntomicClass P r filD z) =
      Submodule.Quotient.mk (bkDualExp P r eSub z) := by
  change (0 : D ⧸ filD) - Submodule.Quotient.mk (eSub.symm (-(frobInvSub P r z))) =
    Submodule.Quotient.mk (eSub.symm (frobInvSub P r z))
  rw [map_neg, Submodule.Quotient.mk_neg, zero_sub, neg_neg]

/-- Exact `B`-duality: `B(bkDualExp z, ω) = localTatePair z (bkExp ω)`. -/
theorem deRhamPair_bkDualExp_eq_localTatePair_bkExp (P : CrystallineDualPair K D D') (r : ℤ)
    (filDual : Submodule K D') (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r)
    (eDual : D' ≃ₗ[K] D') (heDual : eDual.toLinearMap = dualFrobInvSub P r) (z : D) (ω : filDual) :
    P.deRhamPair (bkDualExp P r eSub z) ω.1 =
      localTatePair P r z (bkExp P r filDual eDual ω) := by
  change P.deRhamPair (bkDualExp P r eSub z) ω.1 =
    P.deRhamPair (frobInvSub P r z) (eDual.symm ω.1) - P.deRhamPair (frobSub P r z) 0
  rw [map_zero, sub_zero]
  have hz : frobSub P r (bkDualExp P r eSub z) = frobInvSub P r z := by
    dsimp only [bkDualExp]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← heSub]
    exact eSub.apply_symm_apply (frobInvSub P r z)
  have hω : dualFrobInvSub P r (eDual.symm ω.1) = ω.1 := by
    rw [← heDual]
    exact eDual.apply_symm_apply ω.1
  rw [← hz, deRhamPair_frobSub_left, hω]

/-- Kato's syntomic tangent-differential explicit reciprocity formula. -/
theorem inducedTangentPairing_bkDualExp_eq_localTatePair_bkExp
    (P : CrystallineDualPair K D D') (r : ℤ) (filD : Submodule K D) (filDual : Submodule K D')
    (hOrth : IsOrthogonalFiltration P.deRhamPair filD filDual)
    (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r)
    (eDual : D' ≃ₗ[K] D') (heDual : eDual.toLinearMap = dualFrobInvSub P r) (z : D) (ω : filDual) :
    inducedTangentPairing P filD filDual hOrth
        (Submodule.Quotient.mk (bkDualExp P r eSub z)) ω =
      localTatePair P r z (bkExp P r filDual eDual ω) := by
  rw [inducedTangentPairing_mk]
  exact deRhamPair_bkDualExp_eq_localTatePair_bkExp P r filDual eSub heSub eDual heDual z ω

/-- Perrin-Riou contragredient isometry of `bkDualExp` and `dualBkDualExp` under `deRhamPair`. -/
theorem deRhamPair_bkDualExp_contragredient_isometry (P : CrystallineDualPair K D D') (r : ℤ)
    (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r)
    (eDualSub : D' ≃ₗ[K] D') (heDualSub : eDualSub.toLinearMap = dualFrobSub P r)
    (x : D) (y : D') :
    P.deRhamPair (bkDualExp P r eSub x) (dualBkDualExp P r eDualSub y) = P.deRhamPair x y := by
  have hcomm_dual : dualBkDualExp P r eDualSub y = dualFrobInvSub P r (eDualSub.symm y) := by
    apply eDualSub.injective
    have h1 : eDualSub (dualBkDualExp P r eDualSub y) = dualFrobInvSub P r y := by
      dsimp only [dualBkDualExp]
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, eDualSub.apply_symm_apply]
    have h2 : eDualSub (dualFrobInvSub P r (eDualSub.symm y)) = dualFrobInvSub P r y := by
      have heq : eDualSub (dualFrobInvSub P r (eDualSub.symm y)) =
          dualFrobSub P r (dualFrobInvSub P r (eDualSub.symm y)) := by
        rw [← heDualSub]
        rfl
      have hc := LinearMap.congr_fun (dualFrobSub_comp_dualFrobInvSub P r) (eDualSub.symm y)
      simp only [LinearMap.comp_apply] at hc
      have h3 : dualFrobSub P r (eDualSub.symm y) = y := by
        rw [← heDualSub]
        exact eDualSub.apply_symm_apply y
      rw [heq, hc, h3]
    rw [h1, h2]
  have hx : frobSub P r (bkDualExp P r eSub x) = frobInvSub P r x := by
    dsimp only [bkDualExp]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← heSub]
    exact eSub.apply_symm_apply (frobInvSub P r x)
  have hy : dualFrobSub P r (eDualSub.symm y) = y := by
    rw [← heDualSub]
    exact eDualSub.apply_symm_apply y
  rw [hcomm_dual, ← deRhamPair_frobSub_left, hx, deRhamPair_frobInvSub_left, hy]

/-- Action of `frobSub P r` on a Frobenius eigenvector `φ v = α • v`. -/
theorem frobSub_eigenvector (P : CrystallineDualPair K D D') (r : ℤ) {v : D} {α : K}
    (hv : P.phi v = α • v) :
    frobSub P r v = (1 - α * ((P.pUnit ^ (-r) : Kˣ) : K)) • v := by
  rw [frobSub_apply, hv, smul_smul, sub_smul, one_smul, mul_comm]

/-- Action of `frobInvSub P r` on an invertible-eigenvalue Frobenius eigenvector `φ v = α • v`. -/
theorem frobInvSub_eigenvector (P : CrystallineDualPair K D D') (r : ℤ) {v : D} (α : Kˣ)
    (hv : P.phi v = (α : K) • v) :
    frobInvSub P r v = (1 - ((α⁻¹ : Kˣ) : K) * ((P.pUnit ^ (r - 1) : Kˣ) : K)) • v := by
  have hsymm : P.phi.symm v = ((α⁻¹ : Kˣ) : K) • v := by
    apply P.phi.injective
    rw [P.phi.apply_symm_apply, map_smul, hv, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]
  rw [frobInvSub_apply, hsymm, smul_smul, sub_smul, one_smul, mul_comm]

/-- Quadratic Frobenius Euler multiplier `(1 - α p^(-r))⁻¹ * (1 - α⁻¹ p^(r - 1))` on `φ v = α v`. -/
theorem bkDualExp_eigenvector (P : CrystallineDualPair K D D') (r : ℤ)
    (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r)
    {v : D} (α u : Kˣ) (hv : P.phi v = (α : K) • v)
    (hu : (u : K) = 1 - (α : K) * ((P.pUnit ^ (-r) : Kˣ) : K)) :
    bkDualExp P r eSub v =
      (((u⁻¹ : Kˣ) : K) * (1 - ((α⁻¹ : Kˣ) : K) * ((P.pUnit ^ (r - 1) : Kˣ) : K))) • v := by
  have heinv : eSub.symm v = ((u⁻¹ : Kˣ) : K) • v := by
    apply eSub.injective
    rw [eSub.apply_symm_apply, map_smul]
    have hev : eSub v = (u : K) • v := by
      have h1 : eSub v = frobSub P r v := by
        rw [← heSub]
        rfl
      rw [h1, frobSub_eigenvector P r hv, ← hu]
    rw [hev, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  dsimp only [bkDualExp]
  rw [LinearMap.comp_apply, frobInvSub_eigenvector P r α hv, map_smul,
    LinearEquiv.coe_coe, heinv, smul_smul, mul_comm]

/-- Tangent pairing Euler-multiplier evaluation on a Frobenius eigenvector `φ v = α • v`. -/
theorem inducedTangentPairing_bkDualExp_eigenvector (P : CrystallineDualPair K D D') (r : ℤ)
    (filD : Submodule K D) (filDual : Submodule K D')
    (hOrth : IsOrthogonalFiltration P.deRhamPair filD filDual)
    (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r)
    {v : D} (α u : Kˣ) (hv : P.phi v = (α : K) • v)
    (hu : (u : K) = 1 - (α : K) * ((P.pUnit ^ (-r) : Kˣ) : K)) (ω : filDual) :
    inducedTangentPairing P filD filDual hOrth
        (Submodule.Quotient.mk (bkDualExp P r eSub v)) ω =
      (((u⁻¹ : Kˣ) : K) * (1 - ((α⁻¹ : Kˣ) : K) * ((P.pUnit ^ (r - 1) : Kˣ) : K))) *
        inducedTangentPairing P filD filDual hOrth (Submodule.Quotient.mk v) ω := by
  rw [bkDualExp_eigenvector P r eSub heSub α u hv hu, inducedTangentPairing_mk,
    inducedTangentPairing_mk, map_smul, LinearMap.smul_apply, smul_eq_mul]

end SyntomicAndHerr

/-! ### Section 5: Modular Rank-`2` Cayley-Hamilton Hecke Quadratic Theory -/

section HeckeQuadratic

variable {K D D' : Type*} [CommRing K] [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D']

/-- Modular Hecke quadratic Cayley-Hamilton relation `φ² - ap • φ + dp • id = 0`. -/
def IsHeckeQuadratic (phiLin : D →ₗ[K] D) (ap dp : K) : Prop :=
  ∀ x : D, phiLin (phiLin x) - ap • phiLin x + dp • x = 0

/-- Explicit linear inverse candidate `dp⁻¹ • (ap • id - φ)` when `dp : Kˣ`. -/
def heckeFrobInvLin (phiLin : D →ₗ[K] D) (ap : K) (dp : Kˣ) : D →ₗ[K] D :=
  ((dp⁻¹ : Kˣ) : K) • (ap • LinearMap.id - phiLin)

/-- Local Hecke Euler polynomial value `1 - ap * p^(-r) + dp * p^(-2r)` at twist `r`. -/
def heckeEulerFactor (pUnit : Kˣ) (ap dp : K) (r : ℤ) : K :=
  1 - ap * ((pUnit ^ (-r) : Kˣ) : K) + dp * ((pUnit ^ (-2 * r) : Kˣ) : K)

/-- Adjugate operator `(1 - ap * p^(-r)) • id + p^(-r) • φ` of `1 - p^(-r) • φ`. -/
def heckeFrobSubAdjugate (pUnit : Kˣ) (phiLin : D →ₗ[K] D) (ap : K) (r : ℤ) : D →ₗ[K] D :=
  (1 - ap * ((pUnit ^ (-r) : Kˣ) : K)) • LinearMap.id + ((pUnit ^ (-r) : Kˣ) : K) • phiLin

/-- Rational `id`-coefficient `(1 - ap * p^(-r)) * (1 - ap * dp⁻¹ * p^(r - 1)) - p⁻¹` in Kato's
`{id, φ}` basis expansion of `bkDualExp`. -/
def heckeDualExpIdCoeff (pUnit : Kˣ) (ap : K) (dp : Kˣ) (r : ℤ) : K :=
  (1 - ap * ((pUnit ^ (-r) : Kˣ) : K)) *
    (1 - ap * ((dp⁻¹ : Kˣ) : K) * ((pUnit ^ (r - 1) : Kˣ) : K)) - ((pUnit⁻¹ : Kˣ) : K)

/-- Rational `φ`-coefficient `p^(-r) + dp⁻¹ * p^(r - 1) - ap * dp⁻¹ * p⁻¹` in Kato's
`{id, φ}` basis expansion of `bkDualExp`. -/
def heckeDualExpPhiCoeff (pUnit : Kˣ) (ap : K) (dp : Kˣ) (r : ℤ) : K :=
  ((pUnit ^ (-r) : Kˣ) : K) + ((dp⁻¹ : Kˣ) : K) * ((pUnit ^ (r - 1) : Kˣ) : K) -
    ap * ((dp⁻¹ : Kˣ) : K) * ((pUnit⁻¹ : Kˣ) : K)

/-- Every scalar endomorphism `c • id` satisfies `IsHeckeQuadratic` with `(2 * c, c ^ 2)`. -/
theorem scalarLin_isHeckeQuadratic (c : K) :
    IsHeckeQuadratic (c • (LinearMap.id : D →ₗ[K] D)) (2 * c) (c ^ 2) := by
  intro x
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  module

private theorem phi_sq_eq {phiLin : D →ₗ[K] D} {ap dp : K}
    (hHecke : IsHeckeQuadratic phiLin ap dp) (x : D) :
    phiLin (phiLin x) = ap • phiLin x - dp • x := by
  have h := hHecke x
  calc phiLin (phiLin x)
      = (phiLin (phiLin x) - ap • phiLin x + dp • x) + (ap • phiLin x - dp • x) := by abel
    _ = 0 + (ap • phiLin x - dp • x) := by rw [h]
    _ = ap • phiLin x - dp • x := zero_add _

/-- Automatic Frobenius invertibility: any `phiLin` satisfying `φ² - ap • φ + dp • id = 0` with
`dp : Kˣ` upgrades canonically to `D ≃ₗ[K] D` with inverse `heckeFrobInvLin`. -/
def heckeFrobEquiv (phiLin : D →ₗ[K] D) (ap : K) (dp : Kˣ)
    (hHecke : IsHeckeQuadratic phiLin ap (dp : K)) : D ≃ₗ[K] D :=
  LinearEquiv.ofLinearMap phiLin (heckeFrobInvLin phiLin ap dp)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, heckeFrobInvLin,
        LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, phi_sq_eq hHecke x]
      have hsub : ap • phiLin x - (ap • phiLin x - (dp : K) • x) = (dp : K) • x := by abel
      rw [hsub, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, heckeFrobInvLin,
        LinearMap.smul_apply, LinearMap.sub_apply, phi_sq_eq hHecke x]
      have hsub : ap • phiLin x - (ap • phiLin x - (dp : K) • x) = (dp : K) • x := by abel
      rw [hsub, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])

/-- Forward evaluation of `heckeFrobEquiv`. -/
@[scoped simp]
theorem heckeFrobEquiv_apply (phiLin : D →ₗ[K] D) (ap : K) (dp : Kˣ)
    (hHecke : IsHeckeQuadratic phiLin ap (dp : K)) (x : D) :
    heckeFrobEquiv phiLin ap dp hHecke x = phiLin x := rfl

/-- Inverse evaluation of `heckeFrobEquiv`: `φ⁻¹ x = dp⁻¹ • (ap • x - φ x)`. -/
@[scoped simp]
theorem heckeFrobEquiv_symm_apply (phiLin : D →ₗ[K] D) (ap : K) (dp : Kˣ)
    (hHecke : IsHeckeQuadratic phiLin ap (dp : K)) (x : D) :
    (heckeFrobEquiv phiLin ap dp hHecke).symm x = ((dp⁻¹ : Kˣ) : K) • (ap • x - phiLin x) := rfl

/-- Right adjugate identity `(1 - p^(-r) φ) ∘ A_r = E_p(ap, dp, r) • id` on `D`. -/
theorem frobSub_comp_heckeFrobSubAdjugate (P : CrystallineDualPair K D D') (ap dp : K) (r : ℤ)
    (hHecke : IsHeckeQuadratic P.phi.toLinearMap ap dp) :
    (frobSub P r).comp (heckeFrobSubAdjugate P.pUnit P.phi.toLinearMap ap r) =
      heckeEulerFactor P.pUnit ap dp r • LinearMap.id := by
  ext x
  have hq2 : ((P.pUnit ^ (-2 * r) : Kˣ) : K) =
      ((P.pUnit ^ (-r) : Kˣ) : K) * ((P.pUnit ^ (-r) : Kˣ) : K) := by
    have hmul : (-2 * r : ℤ) = (-r) + (-r) := by ring
    rw [hmul, zpow_add, Units.val_mul]
  have hsq : P.phi (P.phi x) = ap • P.phi x - dp • x := phi_sq_eq hHecke x
  simp only [LinearMap.comp_apply, frobSub_apply, heckeFrobSubAdjugate, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_add, map_smul,
    heckeEulerFactor]
  rw [hsq, hq2]
  module

/-- Left adjugate identity `A_r ∘ (1 - p^(-r) φ) = E_p(ap, dp, r) • id` on `D`. -/
theorem heckeFrobSubAdjugate_comp_frobSub (P : CrystallineDualPair K D D') (ap dp : K) (r : ℤ)
    (hHecke : IsHeckeQuadratic P.phi.toLinearMap ap dp) :
    (heckeFrobSubAdjugate P.pUnit P.phi.toLinearMap ap r).comp (frobSub P r) =
      heckeEulerFactor P.pUnit ap dp r • LinearMap.id := by
  ext x
  have hq2 : ((P.pUnit ^ (-2 * r) : Kˣ) : K) =
      ((P.pUnit ^ (-r) : Kˣ) : K) * ((P.pUnit ^ (-r) : Kˣ) : K) := by
    have hmul : (-2 * r : ℤ) = (-r) + (-r) := by ring
    rw [hmul, zpow_add, Units.val_mul]
  have hsq : P.phi (P.phi x) = ap • P.phi x - dp • x := phi_sq_eq hHecke x
  simp only [LinearMap.comp_apply, frobSub_apply, heckeFrobSubAdjugate, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub, map_smul,
    heckeEulerFactor]
  rw [hsq, hq2]
  module

/-- Rational Cayley-Hamilton `LinearEquiv` lifting `frobSub P r` when `E_p` is a unit `eUnit`. -/
def heckeFrobSubEquiv (P : CrystallineDualPair K D D') (ap dp : K) (r : ℤ)
    (hHecke : IsHeckeQuadratic P.phi.toLinearMap ap dp)
    (eUnit : Kˣ) (heUnit : (eUnit : K) = heckeEulerFactor P.pUnit ap dp r) : D ≃ₗ[K] D :=
  LinearEquiv.ofLinearMap (frobSub P r)
    (((eUnit⁻¹ : Kˣ) : K) • heckeFrobSubAdjugate P.pUnit P.phi.toLinearMap ap r)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearMap.id_apply]
      have h := LinearMap.congr_fun (frobSub_comp_heckeFrobSubAdjugate P ap dp r hHecke) x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
      rw [h, ← heUnit, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have h := LinearMap.congr_fun (heckeFrobSubAdjugate_comp_frobSub P ap dp r hHecke) x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
      rw [h, ← heUnit, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])

/-- Forward evaluation of `heckeFrobSubEquiv` equals `frobSub P r`. -/
@[scoped simp]
theorem heckeFrobSubEquiv_apply (P : CrystallineDualPair K D D') (ap dp : K) (r : ℤ)
    (hHecke : IsHeckeQuadratic P.phi.toLinearMap ap dp)
    (eUnit : Kˣ) (heUnit : (eUnit : K) = heckeEulerFactor P.pUnit ap dp r) (x : D) :
    heckeFrobSubEquiv P ap dp r hHecke eUnit heUnit x = frobSub P r x := rfl

/-- Explicit rational inverse `(1 - p^(-r) φ)⁻¹ = E_p⁻¹ • ((1 - ap p^(-r)) id + p^(-r) φ)`. -/
@[scoped simp]
theorem heckeFrobSubEquiv_symm_apply (P : CrystallineDualPair K D D') (ap dp : K) (r : ℤ)
    (hHecke : IsHeckeQuadratic P.phi.toLinearMap ap dp)
    (eUnit : Kˣ) (heUnit : (eUnit : K) = heckeEulerFactor P.pUnit ap dp r) (x : D) :
    (heckeFrobSubEquiv P ap dp r hHecke eUnit heUnit).symm x =
      ((eUnit⁻¹ : Kˣ) : K) •
        ((1 - ap * ((P.pUnit ^ (-r) : Kˣ) : K)) • x + ((P.pUnit ^ (-r) : Kˣ) : K) • P.phi x) := rfl

/-- Rational `{id, φ}` basis formula for Kato's `bkDualExp` under `φ² - ap • φ + dp • id = 0`. -/
theorem bkDualExp_eq_hecke_basis (P : CrystallineDualPair K D D') (ap : K) (dp : Kˣ) (r : ℤ)
    (hHecke : IsHeckeQuadratic P.phi.toLinearMap ap (dp : K))
    (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r)
    (eUnit : Kˣ) (heUnit : (eUnit : K) = heckeEulerFactor P.pUnit ap (dp : K) r) (z : D) :
    bkDualExp P r eSub z = ((eUnit⁻¹ : Kˣ) : K) •
        (heckeDualExpIdCoeff P.pUnit ap dp r • z +
          heckeDualExpPhiCoeff P.pUnit ap dp r • P.phi z) := by
  have heq_symm : ∀ w : D,
      eSub.symm w = (heckeFrobSubEquiv P ap (dp : K) r hHecke eUnit heUnit).symm w := fun w =>
    eSub.injective (by
      rw [eSub.apply_symm_apply]
      have h1 : eSub ((heckeFrobSubEquiv P ap (dp : K) r hHecke eUnit heUnit).symm w) =
          frobSub P r ((heckeFrobSubEquiv P ap (dp : K) r hHecke eUnit heUnit).symm w) := by
        rw [← heSub]
        rfl
      rw [h1]
      exact ((heckeFrobSubEquiv P ap (dp : K) r hHecke eUnit heUnit).apply_symm_apply w).symm)
  have hsq : P.phi (P.phi z) = ap • P.phi z - (dp : K) • z := phi_sq_eq hHecke z
  have hphi_inv : P.phi.symm z = ((dp⁻¹ : Kˣ) : K) • (ap • z - P.phi z) :=
    P.phi.injective (by
      rw [P.phi.apply_symm_apply, map_smul, map_sub, map_smul, hsq]
      have hsub : ap • P.phi z - (ap • P.phi z - (dp : K) • z) = (dp : K) • z := by abel
      rw [hsub, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
  dsimp only [bkDualExp]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, heq_symm, heckeFrobSubEquiv_symm_apply]
  congr 1
  rw [frobInvSub_apply, hphi_inv, map_sub, map_smul, map_smul, map_sub, map_smul, hsq]
  have hp_prod :
      ((P.pUnit ^ (-r) : Kˣ) : K) * ((P.pUnit ^ (r - 1) : Kˣ) : K) = ((P.pUnit⁻¹ : Kˣ) : K) := by
    rw [← Units.val_mul, ← zpow_add]
    have hexp : (-r) + (r - 1) = -1 := by ring
    rw [hexp, zpow_neg_one]
  have hdp_prod : ((dp⁻¹ : Kˣ) : K) * (dp : K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  dsimp only [heckeDualExpIdCoeff, heckeDualExpPhiCoeff]
  have hpinv1 : ((P.pUnit⁻¹ : Kˣ) : K) = ((P.pUnit ^ (-r) : Kˣ) : K) *
      ((P.pUnit ^ (r - 1) : Kˣ) : K) * (((dp⁻¹ : Kˣ) : K) * (dp : K)) := by
    rw [hp_prod, hdp_prod, mul_one]
  have hpinv2 : ap * ((dp⁻¹ : Kˣ) : K) * ((P.pUnit⁻¹ : Kˣ) : K) = ap * ((dp⁻¹ : Kˣ) : K) *
      (((P.pUnit ^ (-r) : Kˣ) : K) * ((P.pUnit ^ (r - 1) : Kˣ) : K)) := by rw [hp_prod]
  rw [hpinv2, hpinv1]
  module

/-- Rational `{B(z, ω), B(φ z, ω)}` evaluation of `inducedTangentPairing [bkDualExp z] ω`. -/
theorem inducedTangentPairing_bkDualExp_hecke_basis
    (P : CrystallineDualPair K D D') (ap : K) (dp : Kˣ) (r : ℤ)
    (filD : Submodule K D) (filDual : Submodule K D')
    (hOrth : IsOrthogonalFiltration P.deRhamPair filD filDual)
    (hHecke : IsHeckeQuadratic P.phi.toLinearMap ap (dp : K))
    (eSub : D ≃ₗ[K] D) (heSub : eSub.toLinearMap = frobSub P r)
    (eUnit : Kˣ) (heUnit : (eUnit : K) = heckeEulerFactor P.pUnit ap (dp : K) r)
    (z : D) (ω : filDual) :
    inducedTangentPairing P filD filDual hOrth
        (Submodule.Quotient.mk (bkDualExp P r eSub z)) ω = ((eUnit⁻¹ : Kˣ) : K) *
      (heckeDualExpIdCoeff P.pUnit ap dp r * P.deRhamPair z ω.1 +
        heckeDualExpPhiCoeff P.pUnit ap dp r * P.deRhamPair (P.phi z) ω.1) := by
  rw [inducedTangentPairing_mk, bkDualExp_eq_hecke_basis P ap dp r hHecke eSub heSub eUnit heUnit z]
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]

/-- Critical functional-equation reflection symmetry `r ↔ k - r` when `dp = p^(k - 1)`. -/
theorem heckeDualExpCoeffs_functional_symm (pUnit : Kˣ) (ap : K) (k r : ℤ) :
    heckeDualExpIdCoeff pUnit ap (pUnit ^ (k - 1)) r =
        heckeDualExpIdCoeff pUnit ap (pUnit ^ (k - 1)) (k - r) ∧
      heckeDualExpPhiCoeff pUnit ap (pUnit ^ (k - 1)) r =
        heckeDualExpPhiCoeff pUnit ap (pUnit ^ (k - 1)) (k - r) := by
  have h1 : (((pUnit ^ (k - 1))⁻¹ : Kˣ) : K) * ((pUnit ^ (r - 1) : Kˣ) : K) =
      ((pUnit ^ (-(k - r)) : Kˣ) : K) := by
    rw [← zpow_neg, ← Units.val_mul, ← zpow_add]
    congr 2
    ring
  have h2 : (((pUnit ^ (k - 1))⁻¹ : Kˣ) : K) * ((pUnit ^ ((k - r) - 1) : Kˣ) : K) =
      ((pUnit ^ (-r) : Kˣ) : K) := by
    rw [← zpow_neg, ← Units.val_mul, ← zpow_add]
    congr 2
    ring
  dsimp only [heckeDualExpIdCoeff, heckeDualExpPhiCoeff]
  rw [mul_assoc ap, mul_assoc ap, h1, h2]
  exact ⟨by ring, by ring⟩

end HeckeQuadratic

/-! ### Section 6: Symplectic Companion Matrices and Rank-`2` Modular Pairs -/

/-- Standard rank-`2` symplectic Weil pairing `B((x₁, x₂), (y₁, y₂)) = x₁ y₂ - x₂ y₁` on `K × K`. -/
def symplecticPair (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ => by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun _ _ _ => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)
    (fun _ _ _ => by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun _ _ _ => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)

section CompanionSymplectic

variable {K : Type*} [CommRing K]

/-- `2 × 2` companion Frobenius matrix `[[0, -dp], [1, ap]]` of `X² - ap X + dp`. -/
def heckeCompanionMatrix (ap dp : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![0, -dp], ![1, ap]]

/-- Rank-`2` companion Frobenius `K`-linear map `(x₁, x₂) ↦ (-dp * x₂, x₁ + ap * x₂)` on `K × K`. -/
def heckeCompanionLin (ap dp : K) : (K × K) →ₗ[K] (K × K) :=
  LinearMap.prod (-dp • LinearMap.snd K K K) (LinearMap.fst K K K + ap • LinearMap.snd K K K)

/-- Trace of `heckeCompanionMatrix ap dp` equals `ap`. -/
theorem trace_heckeCompanionMatrix (ap dp : K) :
    Matrix.trace (heckeCompanionMatrix ap dp) = ap := by
  rw [Matrix.trace_fin_two]
  simp only [heckeCompanionMatrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_add]

/-- Determinant of `heckeCompanionMatrix ap dp` equals `dp`. -/
theorem det_heckeCompanionMatrix (ap dp : K) :
    Matrix.det (heckeCompanionMatrix ap dp) = dp := by
  rw [Matrix.det_fin_two]
  simp only [heckeCompanionMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Characteristic Euler determinant `det(1 - p^(-r) M) = heckeEulerFactor pUnit ap dp r`. -/
theorem det_one_sub_zpow_heckeCompanionMatrix (pUnit : Kˣ) (ap dp : K) (r : ℤ) :
    Matrix.det (1 - ((pUnit ^ (-r) : Kˣ) : K) • heckeCompanionMatrix ap dp) =
      heckeEulerFactor pUnit ap dp r := by
  set q : K := ((pUnit ^ (-r) : Kˣ) : K)
  rw [Matrix.det_fin_two]
  have h00 : (1 - q • heckeCompanionMatrix ap dp) 0 0 = 1 := by simp [heckeCompanionMatrix]
  have h01 : (1 - q • heckeCompanionMatrix ap dp) 0 1 = q * dp := by simp [heckeCompanionMatrix]
  have h10 : (1 - q • heckeCompanionMatrix ap dp) 1 0 = -q := by simp [heckeCompanionMatrix]
  have h11 : (1 - q • heckeCompanionMatrix ap dp) 1 1 = 1 - q * ap := by simp [heckeCompanionMatrix]
  rw [h00, h01, h10, h11]
  dsimp only [heckeEulerFactor, q]
  have hq2 : ((pUnit ^ (-2 * r) : Kˣ) : K) = q * q := by
    have hmul : (-2 * r : ℤ) = (-r) + (-r) := by ring
    rw [hmul, zpow_add, Units.val_mul]
  rw [hq2]
  ring

private theorem toLin'_companion_coords (ap dp : K) (w : Fin 2 → K) :
    (Matrix.toLin' (heckeCompanionMatrix ap dp) w) 0 = -dp * w 1 ∧
      (Matrix.toLin' (heckeCompanionMatrix ap dp) w) 1 = w 0 + ap * w 1 := by
  constructor
  · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      heckeCompanionMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      heckeCompanionMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- `Matrix.toLin' (heckeCompanionMatrix ap dp)` on `Fin 2 → K` satisfies `IsHeckeQuadratic`. -/
theorem toLin'_heckeCompanionMatrix_isHeckeQuadratic (ap dp : K) :
    IsHeckeQuadratic (Matrix.toLin' (heckeCompanionMatrix ap dp)) ap dp := by
  intro v
  rcases toLin'_companion_coords ap dp v with ⟨hv0, hv1⟩
  rcases toLin'_companion_coords ap dp (Matrix.toLin' (heckeCompanionMatrix ap dp) v) with
    ⟨hw0, hw1⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, hw0, hv0, hv1]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, hw1, hv0, hv1]
    ring

/-- `heckeCompanionLin ap dp` on `K × K` satisfies `IsHeckeQuadratic ap dp`. -/
theorem heckeCompanionLin_isHeckeQuadratic (ap dp : K) :
    IsHeckeQuadratic (heckeCompanionLin ap dp) ap dp := by
  intro x
  ext
  · simp [heckeCompanionLin]
    ring
  · simp [heckeCompanionLin]

/-- Symplectic Weil similitude `B_symp(φ x, φ y) = dp * B_symp(x, y)` for `heckeCompanionLin`. -/
theorem symplecticPair_heckeCompanionLin (ap dp : K) (x y : K × K) :
    symplecticPair K (heckeCompanionLin ap dp x) (heckeCompanionLin ap dp y) =
      dp * symplecticPair K x y := by
  simp [symplecticPair, heckeCompanionLin]
  ring

/-- Parametric rank-`2` modular symplectic `CrystallineDualPair` of weight `weight`, Hecke trace
`ap`, and Nebentypus value `epsUnit : Kˣ` (`dp = epsUnit * pUnit ^ (weight - 1)`). -/
def modularSymplecticPair (pUnit epsUnit : Kˣ) (weight : ℤ) (ap : K) :
    CrystallineDualPair K (K × K) (K × K) :=
  let dp : Kˣ := epsUnit * pUnit ^ (weight - 1)
  let phiEquiv : (K × K) ≃ₗ[K] (K × K) :=
    heckeFrobEquiv (heckeCompanionLin ap (dp : K)) ap dp
      (heckeCompanionLin_isHeckeQuadratic ap (dp : K))
  { deRhamPair := symplecticPair K
    pUnit := pUnit
    weight := weight
    phi := phiEquiv
    phiDual := epsUnit⁻¹ • phiEquiv
    frob_similitude := fun x y => by
      change symplecticPair K (phiEquiv x) (((epsUnit⁻¹ : Kˣ) : K) • phiEquiv y) =
        ((pUnit ^ (weight - 1) : Kˣ) : K) * symplecticPair K x y
      rw [map_smul, smul_eq_mul]
      have hsim := symplecticPair_heckeCompanionLin ap (dp : K) x y
      change symplecticPair K (phiEquiv x) (phiEquiv y) = (dp : K) * symplecticPair K x y at hsim
      rw [hsim]
      have hd :
          ((epsUnit⁻¹ : Kˣ) : K) * ((dp : K) * symplecticPair K x y) =
            ((((epsUnit⁻¹ * epsUnit : Kˣ) : K) * ((pUnit ^ (weight - 1) : Kˣ) : K)) *
              symplecticPair K x y) := by
        dsimp only [dp]
        rw [Units.val_mul, Units.val_mul]
        ring
      rw [hd, inv_mul_cancel, Units.val_one, one_mul] }

/-- Every cyclic line `K ∙ v ⊆ K × K` is self-orthogonal under `symplecticPair K`. -/
theorem isotropicLine_isOrthogonalFiltration (v : K × K) :
    IsOrthogonalFiltration (symplecticPair K) (Submodule.span K {v}) (Submodule.span K {v}) := by
  intro x hx y hy
  rw [Submodule.mem_span_singleton] at hx hy
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  simp only [map_smul, LinearMap.smul_apply, symplecticPair, LinearMap.mk₂_apply, smul_eq_mul]
  ring

end CompanionSymplectic

/-! ### Section 7: Concrete Arithmetic Producers and Sharpness Counterexamples -/

/-- Producer #1: Rank-`1` cyclotomic crystalline Dieudonne pair over `ℚ` at `p = 5, k = 2`,
with `φ(x) = (1/5) * x` and `φ'(y) = 25 * y` (`B(φ x, φ' y) = 5 * x * y`). -/
def cyclotomicPairQ5 : CrystallineDualPair ℚ ℚ ℚ where
  deRhamPair := LinearMap.mul ℚ ℚ
  pUnit := Units.mk0 (5 : ℚ) (by norm_num)
  weight := 2
  phi :=
    LinearEquiv.ofLinearMap ((1 / 5 : ℚ) • LinearMap.id) ((5 : ℚ) • LinearMap.id)
      (LinearMap.ext fun x => by simp [smul_eq_mul])
      (LinearMap.ext fun x => by simp [smul_eq_mul])
  phiDual :=
    LinearEquiv.ofLinearMap ((25 : ℚ) • LinearMap.id) ((1 / 25 : ℚ) • LinearMap.id)
      (LinearMap.ext fun x => by simp [smul_eq_mul])
      (LinearMap.ext fun x => by simp [smul_eq_mul])
  frob_similitude x y := by
    change ((1 / 5 : ℚ) * x) * ((25 : ℚ) * y) =
      ((Units.mk0 (5 : ℚ) (by norm_num) ^ ((2 : ℤ) - 1) : ℚˣ) : ℚ) * (x * y)
    norm_num
    ring

/-- Producer #2: Rank-`2` irreducible weight-`2` modular pair over `ℚ` for `X_0(11)` at `p = 3`. -/
def modularX011PairQ3 : CrystallineDualPair ℚ (ℚ × ℚ) (ℚ × ℚ) :=
  modularSymplecticPair (Units.mk0 (3 : ℚ) (by norm_num)) 1 2 (-1 : ℚ)

/-- Holomorphic `1`-dimensional Hodge filtration line `ℚ ∙ (1, 0) ⊆ ℚ × ℚ` for `X_0(11)`. -/
def modularX011Fil : Submodule ℚ (ℚ × ℚ) := Submodule.span ℚ {(1, 0)}

/-- Split-multiplicative weight-`2` pair over `ℚ` at `p = 3` (`a_3 = 4, d_3 = 3`). -/
def splitMultPairQ3 : CrystallineDualPair ℚ (ℚ × ℚ) (ℚ × ℚ) :=
  modularSymplecticPair (Units.mk0 (3 : ℚ) (by norm_num)) 1 2 (4 : ℚ)

/-- Orthogonality of `(⊥, ⊤)` on `cyclotomicPairQ5`. -/
theorem cyclotomicQ5_isOrthogonalFiltration :
    IsOrthogonalFiltration cyclotomicPairQ5.deRhamPair (⊥ : Submodule ℚ ℚ) (⊤ : Submodule ℚ ℚ) := by
  intro x hx _ _
  rw [Submodule.mem_bot] at hx
  rw [hx, map_zero, LinearMap.zero_apply]

/-- `cyclotomicPairQ5.phi` satisfies the rank-`1` Hecke quadratic `(2/5, 1/25)`. -/
theorem cyclotomicQ5_isHeckeQuadratic :
    IsHeckeQuadratic cyclotomicPairQ5.phi.toLinearMap (2 / 5 : ℚ) (1 / 25 : ℚ) := by
  intro x
  simp [cyclotomicPairQ5]
  ring

/-- Explicit `LinearEquiv` lifting `frobSub cyclotomicPairQ5 1 = (24 / 25) • id`. -/
def cyclotomicQ5EulerEquiv : ℚ ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofLinearMap (frobSub cyclotomicPairQ5 1) ((25 / 24 : ℚ) • LinearMap.id)
    (LinearMap.ext fun x => by
      simp [frobSub_apply, cyclotomicPairQ5]
      ring)
    (LinearMap.ext fun x => by
      simp [frobSub_apply, cyclotomicPairQ5]
      ring)

/-- Explicit `LinearEquiv` lifting `dualFrobInvSub cyclotomicPairQ5 1 = (24 / 25) • id`. -/
def cyclotomicQ5DualInvEquiv : ℚ ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofLinearMap (dualFrobInvSub cyclotomicPairQ5 1) ((25 / 24 : ℚ) • LinearMap.id)
    (LinearMap.ext fun x => by
      simp [dualFrobInvSub_apply, CrystallineDualPair.dualTwist, cyclotomicPairQ5]
      ring)
    (LinearMap.ext fun x => by
      simp [dualFrobInvSub_apply, CrystallineDualPair.dualTwist, cyclotomicPairQ5]
      ring)

/-- Exact evaluation `bkDualExp(z) = -(25 / 6) * z` on `cyclotomicPairQ5` at `r = 1`. -/
theorem cyclotomicQ5_bkDualExp_apply (z : ℚ) :
    bkDualExp cyclotomicPairQ5 1 cyclotomicQ5EulerEquiv z = -(25 / 6 : ℚ) * z := by
  simp [bkDualExp, frobInvSub_apply, cyclotomicQ5EulerEquiv, cyclotomicPairQ5]
  ring

/-- Non-zero reciprocity verification on `cyclotomicPairQ5` (`-25 / 6 ≠ 0`). -/
theorem cyclotomicQ5_reciprocity_nonzero :
    inducedTangentPairing cyclotomicPairQ5 ⊥ ⊤ cyclotomicQ5_isOrthogonalFiltration
        (Submodule.Quotient.mk (bkDualExp cyclotomicPairQ5 1 cyclotomicQ5EulerEquiv 1))
        ⟨1, Submodule.mem_top⟩ = -(25 / 6 : ℚ) ∧
      localTatePair cyclotomicPairQ5 1 1
        (bkExp cyclotomicPairQ5 1 ⊤ cyclotomicQ5DualInvEquiv ⟨1, Submodule.mem_top⟩) =
        -(25 / 6 : ℚ) ∧ (-(25 / 6 : ℚ)) ≠ 0 := by
  have htan :
      inducedTangentPairing cyclotomicPairQ5 ⊥ ⊤ cyclotomicQ5_isOrthogonalFiltration
        (Submodule.Quotient.mk (bkDualExp cyclotomicPairQ5 1 cyclotomicQ5EulerEquiv 1))
        ⟨1, Submodule.mem_top⟩ = -(25 / 6 : ℚ) := by
    rw [inducedTangentPairing_mk, cyclotomicQ5_bkDualExp_apply]
    simp [cyclotomicPairQ5]
  have hrec :=
    inducedTangentPairing_bkDualExp_eq_localTatePair_bkExp
      cyclotomicPairQ5 1 ⊥ ⊤ cyclotomicQ5_isOrthogonalFiltration
      cyclotomicQ5EulerEquiv rfl cyclotomicQ5DualInvEquiv rfl 1 ⟨1, Submodule.mem_top⟩
  refine ⟨htan, ?_, by norm_num⟩
  rw [← hrec, htan]

private theorem modularX011_phi_apply (x : ℚ × ℚ) :
    modularX011PairQ3.phi x = (-3 * x.2, x.1 - x.2) := by
  ext
  · change -((1 * Units.mk0 (3 : ℚ) (by norm_num) ^ ((2 : ℤ) - 1) : ℚˣ) : ℚ) * x.2 = -3 * x.2
    norm_num
  · change x.1 + (-1 : ℚ) * x.2 = x.1 - x.2
    ring

/-- `modularX011PairQ3.phi` satisfies `φ² + φ + 3 = 0` (`a_3 = -1, d_3 = 3`). -/
theorem modularX011Q3_isHeckeQuadratic :
    IsHeckeQuadratic modularX011PairQ3.phi.toLinearMap (-1 : ℚ) (3 : ℚ) := by
  intro x
  simp only [LinearEquiv.coe_coe, modularX011_phi_apply]
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
    ring
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
    ring

/-- Irreducibility over `ℚ`: `modularX011PairQ3.phi` has NO nonzero rational eigenvectors. -/
theorem modularX011Q3_no_rat_eigenvector (eig : ℚ) (v : ℚ × ℚ)
    (hv : modularX011PairQ3.phi v = eig • v) : v = 0 := by
  rw [modularX011_phi_apply] at hv
  have hfst : -3 * v.2 = eig * v.1 := congrArg Prod.fst hv
  have hsnd : v.1 - v.2 = eig * v.2 := congrArg Prod.snd hv
  have hx1 : v.1 = (eig + 1) * v.2 := by linarith
  have hquad : (eig ^ 2 + eig + 3) * v.2 = 0 := by linear_combination -hfst - eig * hx1
  have hpos : 0 < eig ^ 2 + eig + 3 := by
    have hsq : 0 ≤ (eig + 1 / 2) ^ 2 := sq_nonneg (eig + 1 / 2)
    linarith
  have hv2 : v.2 = 0 := by
    rcases mul_eq_zero.mp hquad with hq | hv2
    · exfalso
      linarith
    · exact hv2
  apply Prod.ext
  · change v.1 = 0
    rw [hx1, hv2, mul_zero]
  · exact hv2

/-- Orthogonality of `(modularX011Fil, modularX011Fil)` under the symplectic Weil pairing. -/
theorem modularX011Q3_isOrthogonalFiltration :
    IsOrthogonalFiltration modularX011PairQ3.deRhamPair modularX011Fil modularX011Fil :=
  isotropicLine_isOrthogonalFiltration (1, 0)

/-- The local Hecke Euler factor of `X_0(11)` at `p = 3, r = 1` equals `5 / 3 ≠ 0`. -/
theorem modularX011Q3_eulerFactor_eq :
    heckeEulerFactor modularX011PairQ3.pUnit (-1 : ℚ) (3 : ℚ) 1 = (5 / 3 : ℚ) ∧
      (5 / 3 : ℚ) ≠ 0 := by
  refine ⟨?_, by norm_num⟩
  simp only [heckeEulerFactor, modularX011PairQ3, modularSymplecticPair]
  norm_num

/-- Rational Cayley-Hamilton `LinearEquiv` inverting `1 - 3⁻¹ φ` on `modularX011PairQ3`. -/
def modularX011Q3EulerEquiv : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
  heckeFrobSubEquiv modularX011PairQ3 (-1 : ℚ) (3 : ℚ) 1 modularX011Q3_isHeckeQuadratic
    (Units.mk0 (5 / 3 : ℚ) (by norm_num)) modularX011Q3_eulerFactor_eq.1.symm

private theorem modularX011_phiDual_apply (x : ℚ × ℚ) :
    modularX011PairQ3.phiDual x = (-3 * x.2, x.1 - x.2) := by
  ext
  · change (1 : ℚ) * (-((1 * Units.mk0 (3 : ℚ) (by norm_num) ^ ((2 : ℤ) - 1) : ℚˣ) : ℚ) * x.2) =
      -3 * x.2
    norm_num
  · change (1 : ℚ) * (x.1 + (-1 : ℚ) * x.2) = x.1 - x.2
    ring

private theorem modularX011_phiDual_symm_apply (x : ℚ × ℚ) :
    modularX011PairQ3.phiDual.symm x = (-(1 / 3 : ℚ) * x.1 + x.2, -(1 / 3 : ℚ) * x.1) := by
  apply modularX011PairQ3.phiDual.injective
  rw [modularX011PairQ3.phiDual.apply_symm_apply, modularX011_phiDual_apply]
  ext
  · dsimp only
    ring
  · dsimp only
    ring

/-- Rational `LinearEquiv` inverting `dualFrobInvSub modularX011PairQ3 1 = 1 - φ⁻¹`. -/
def modularX011Q3DualInvEquiv : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
  have hp0 : ((modularX011PairQ3.pUnit ^ (modularX011PairQ3.dualTwist 1 - 1) : ℚˣ) : ℚ) = 1 := by
    simp [CrystallineDualPair.dualTwist, modularX011PairQ3, modularSymplecticPair]
  LinearEquiv.ofLinearMap (dualFrobInvSub modularX011PairQ3 1)
    ((1 / 5 : ℚ) • ((3 : ℚ) • LinearMap.id - modularX011PairQ3.phiDual.toLinearMap))
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, dualFrobInvSub_apply, hp0, one_smul,
        LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
        modularX011_phiDual_apply, modularX011_phiDual_symm_apply]
      ext
      · simp [smul_eq_mul]
        ring
      · simp [smul_eq_mul]
        ring)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, dualFrobInvSub_apply, hp0, one_smul,
        LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
        modularX011_phiDual_apply, modularX011_phiDual_symm_apply]
      ext
      · simp [smul_eq_mul]
        ring
      · simp [smul_eq_mul]
        ring)

/-- Explicit rational `bkDualExp` pairings on `(0, 1)` and `(1, 0)` against `ω = (1, 0)`. -/
theorem modularX011Q3_bkDualExp_pairing_basis :
    modularX011PairQ3.deRhamPair
        (bkDualExp modularX011PairQ3 1 modularX011Q3EulerEquiv (0, 1)) (1, 0) = -(2 / 5 : ℚ) ∧
    modularX011PairQ3.deRhamPair
        (bkDualExp modularX011PairQ3 1 modularX011Q3EulerEquiv (1, 0)) (1, 0) = -(7 / 15 : ℚ) := by
  have h1 :=
    bkDualExp_eq_hecke_basis modularX011PairQ3 (-1 : ℚ) (Units.mk0 (3 : ℚ) (by norm_num)) 1
      modularX011Q3_isHeckeQuadratic modularX011Q3EulerEquiv rfl
      (Units.mk0 (5 / 3 : ℚ) (by norm_num)) modularX011Q3_eulerFactor_eq.1.symm (0, 1)
  have h2 :=
    bkDualExp_eq_hecke_basis modularX011PairQ3 (-1 : ℚ) (Units.mk0 (3 : ℚ) (by norm_num)) 1
      modularX011Q3_isHeckeQuadratic modularX011Q3EulerEquiv rfl
      (Units.mk0 (5 / 3 : ℚ) (by norm_num)) modularX011Q3_eulerFactor_eq.1.symm (1, 0)
  rw [h1, h2]
  constructor
  · rw [modularX011_phi_apply]
    simp only [heckeDualExpIdCoeff, heckeDualExpPhiCoeff, modularX011PairQ3,
      modularSymplecticPair, symplecticPair, LinearMap.mk₂_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    norm_num
  · rw [modularX011_phi_apply]
    simp only [heckeDualExpIdCoeff, heckeDualExpPhiCoeff, modularX011PairQ3,
      modularSymplecticPair, symplecticPair, LinearMap.mk₂_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    norm_num

/-- Non-zero reciprocity verification on the irreducible rank-`2` `X_0(11)` pair (`-2 / 5 ≠ 0`). -/
theorem modularX011Q3_reciprocity_nonzero :
    let ω : modularX011Fil := ⟨(1, 0), Submodule.subset_span (Set.mem_singleton (1, 0))⟩
    inducedTangentPairing modularX011PairQ3 modularX011Fil modularX011Fil
        modularX011Q3_isOrthogonalFiltration
        (Submodule.Quotient.mk (bkDualExp modularX011PairQ3 1 modularX011Q3EulerEquiv (0, 1))) ω =
      -(2 / 5 : ℚ) ∧
    localTatePair modularX011PairQ3 1 (0, 1)
        (bkExp modularX011PairQ3 1 modularX011Fil modularX011Q3DualInvEquiv ω) = -(2 / 5 : ℚ) ∧
    (-(2 / 5 : ℚ)) ≠ 0 := by
  intro ω
  have htan :
      inducedTangentPairing modularX011PairQ3 modularX011Fil modularX011Fil
        modularX011Q3_isOrthogonalFiltration
        (Submodule.Quotient.mk (bkDualExp modularX011PairQ3 1 modularX011Q3EulerEquiv (0, 1))) ω =
      -(2 / 5 : ℚ) := by
    rw [inducedTangentPairing_mk]
    exact modularX011Q3_bkDualExp_pairing_basis.1
  have hrec :=
    inducedTangentPairing_bkDualExp_eq_localTatePair_bkExp
      modularX011PairQ3 1 modularX011Fil modularX011Fil modularX011Q3_isOrthogonalFiltration
      modularX011Q3EulerEquiv rfl modularX011Q3DualInvEquiv rfl (0, 1) ω
  refine ⟨htan, ?_, by norm_num⟩
  rw [← hrec, htan]

/-- `splitMultPairQ3.phi` satisfies `φ² - 4 φ + 3 = 0` (`a_3 = 4, d_3 = 3`). -/
theorem splitMultQ3_isHeckeQuadratic :
    IsHeckeQuadratic splitMultPairQ3.phi.toLinearMap (4 : ℚ) (3 : ℚ) := by
  intro x
  have hd : ((1 * Units.mk0 (3 : ℚ) (by norm_num) ^ ((2 : ℤ) - 1) : ℚˣ) : ℚ) = 3 := by norm_num
  have hx : ∀ y : ℚ × ℚ, splitMultPairQ3.phi y = (-3 * y.2, y.1 + 4 * y.2) := fun y => by
    ext
    · change -((1 * Units.mk0 (3 : ℚ) (by norm_num) ^ ((2 : ℤ) - 1) : ℚˣ) : ℚ) * y.2 = -3 * y.2
      rw [hd]
    · change y.1 + (4 : ℚ) * y.2 = y.1 + 4 * y.2
      rfl
  simp only [LinearEquiv.coe_coe, hx]
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
    ring
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
    ring

/-- Sharpness #1a (Mazur-Tate-Teitelbaum Exceptional Zero): `E_3(4, 3, 1) = 0`. -/
theorem splitMultQ3_eulerFactor_eq_zero :
    heckeEulerFactor splitMultPairQ3.pUnit (4 : ℚ) (3 : ℚ) 1 = 0 := by
  simp only [heckeEulerFactor, splitMultPairQ3, modularSymplecticPair]
  norm_num

/-- Sharpness #1b: nonzero vector `(-1, 1)` lies in `ker(1 - 3⁻¹ φ)` on `splitMultPairQ3`. -/
theorem splitMultQ3_frobSub_ker_nontrivial :
    ((-1 : ℚ), (1 : ℚ)) ≠ 0 ∧ ((-1 : ℚ), (1 : ℚ)) ∈ LinearMap.ker (frobSub splitMultPairQ3 1) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg Prod.snd h
    norm_num at h1
  · rw [LinearMap.mem_ker]
    ext
    · simp [frobSub_apply, splitMultPairQ3, modularSymplecticPair, heckeCompanionLin]
    · simp [frobSub_apply, splitMultPairQ3, modularSymplecticPair, heckeCompanionLin]
      norm_num

/-- Sharpness #1c: `frobSub splitMultPairQ3 1 = 1 - 3⁻¹ φ` is NOT bijective. -/
theorem splitMultQ3_frobSub_not_bijective :
    ¬ Function.Bijective (frobSub splitMultPairQ3 1) := by
  intro hbij
  rcases splitMultQ3_frobSub_ker_nontrivial with ⟨hne, hker⟩
  rw [LinearMap.mem_ker] at hker
  exact hne (hbij.injective (by rw [hker, map_zero]))

/-- First coordinate line `ℚ ∙ (1, 0) ⊆ ℚ × ℚ` for the non-orthogonal filtration counterexample. -/
def nonOrthogonalLine1Q : Submodule ℚ (ℚ × ℚ) := Submodule.span ℚ {(1, 0)}

/-- Second coordinate line `ℚ ∙ (0, 1) ⊆ ℚ × ℚ` for the non-orthogonal filtration counterexample. -/
def nonOrthogonalLine2Q : Submodule ℚ (ℚ × ℚ) := Submodule.span ℚ {(0, 1)}

/-- Sharpness #2a: `(nonOrthogonalLine1Q, nonOrthogonalLine2Q)` fails `IsOrthogonalFiltration`. -/
theorem nonOrthogonalLinesQ_not_isOrthogonalFiltration :
    ¬ IsOrthogonalFiltration (symplecticPair ℚ) nonOrthogonalLine1Q nonOrthogonalLine2Q := by
  intro hOrth
  have hzero := hOrth (1, 0) (Submodule.subset_span (Set.mem_singleton (1, 0)))
    (0, 1) (Submodule.subset_span (Set.mem_singleton (0, 1)))
  simp only [symplecticPair, LinearMap.mk₂_apply] at hzero
  norm_num at hzero

/-- Sharpness #2b: concrete failure of tangent quotient descent for non-orthogonal filtrations. -/
theorem nonOrthogonalLinesQ_no_quotient_descent :
    ¬ ∃ Q : ((ℚ × ℚ) ⧸ nonOrthogonalLine1Q) →ₗ[ℚ] nonOrthogonalLine2Q →ₗ[ℚ] ℚ,
      ∀ (x : ℚ × ℚ) (ω : nonOrthogonalLine2Q),
        Q (Submodule.Quotient.mk x) ω = symplecticPair ℚ x ω.1 :=
  no_quotient_descent_of_not_isOrthogonalFiltration (symplecticPair ℚ)
    nonOrthogonalLine1Q nonOrthogonalLine2Q nonOrthogonalLinesQ_not_isOrthogonalFiltration

end NumberTheory.Iwasawa.KatoSyntomic.KatoDualExponential
