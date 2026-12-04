module

public import
  PaperLib.NumberTheory.GaloisRepresentations.DisconnectedPolarizedGroup.ContragredientInvolution
public import
  PaperLib.NumberTheory.GaloisRepresentations.DisconnectedPolarizedGroup.SemidirectMultiplier
public import
  PaperLib.NumberTheory.GaloisRepresentations.DisconnectedPolarizedGroup.QuadraticGaloisLift
public import
  PaperLib.NumberTheory.GaloisRepresentations.DisconnectedPolarizedGroup.ConjugateDualPairing

/-!
# The Disconnected Polarized Group $\mathcal{G}_n$ and Conjugate-Self-Dual Galois Lifts

This headline synthesis module integrates the four leaf pillars of
`GaloisRepresentations.DisconnectedPolarizedGroup` (`ContragredientInvolution`,
`SemidirectMultiplier`, `QuadraticGaloisLift`, and `ConjugateDualPairing`) to establish the
algebraic Galois-lifting dictionary of Clozel, Harris, and Taylor (2008), *Publ. Math. Inst.
Hautes Études Sci.* **108**, §1.1 and §2.1–2.2 (Lemma 2.1.1 and Lemma 2.2.2) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PolarizedGaloisHom`: homomorphisms `r : Γ →* PolarizedGroupElem n R` compatible with a
  quadratic character pair `P : QuadraticCharPair Γ` via `(componentHom n R).comp r = P.signHom`.
* `PolarizedGaloisHom.kerRep`, `PolarizedGaloisHom.simChar`, `PolarizedGaloisHom.conjMat`,
  `PolarizedGaloisHom.pairingMat`: canonical extraction of the index-two subgroup representation
  `ρ : P.kerSubgroup →* GL_n(R)`, global multiplier `μ_Γ : Γ →* Rˣ`, odd-coset matrix `J`, and
  bilinear Gram matrix `B = J⁻¹`.
* `ConjugateDualLiftTriple` & `chtPolarizedLiftEquiv`: **Clozel–Harris–Taylor §2.1 Lemma 2.1.1**
  bijective equivalence between `PolarizedGaloisHom P n R` and compatible conjugate-self-dual
  triples `(ρ, μ_Γ, J)` over any commutative ring `R` and arbitrary group `Γ`.
* `PolarizedGaloisHom.odd_dim_sign_rigidity`: **CHT Odd-Dimension Sign Rigidity** forcing
  `r.simChar P.conjElem = -1` and symmetric pairing matrices whenever `P.conjElem ^ 2 = 1`,
  `Odd n`, and `(2 : R) ≠ 0`.
* `PolarizedGaloisHom.pullback` & `PolarizedGaloisHom.mapRing`: base-change restriction and
  change-of-coefficients functoriality for polarized Galois lifts.
* `PolarizedGaloisHom.finrank_chtAdjointFixed_of_orth`,
  `PolarizedGaloisHom.finrank_chtAdjointFixed_of_symp`,
  `PolarizedGaloisHom.finrank_chtAdjointFixed_odd_dim`, and
  `PolarizedGaloisHom.finrank_chtAdjointFixed_symp_orth_shift`: **CHT §2.2 Lemma 2.2.2**
  adjoint Lie fixed-subspace dimension dichotomy (`n(n-1)/2` vs `n(n+1)/2`, shifting by `+n`).
* Concrete `0`-hypothesis producers (`canonicalOrthLift`, `canonicalSympLift2`,
  `dihedralFourOrthLift`, over `ℤ`, `ℚ`, `ℂ`) and three sharpness counterexamples testing even
  dimension, non-involutive $c^2 \neq 1$, and characteristic $2$.
-/

@[expose] public section

namespace GaloisRepresentations.DisconnectedPolarizedGroup

open Matrix
open ContragredientInvolution SemidirectMultiplier QuadraticGaloisLift
open ConjugateDualPairing hiding glTranspose

/-! ### 1. Matrix Scalar-Unit Bridge Helpers -/

section MatrixHelpers

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma val_units_scalar_mul (μ : Rˣ) (A : Matrix (Fin n) (Fin n) R) :
    ((Units.map (Matrix.scalar (Fin n)).toMonoidHom μ :
        Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) * A =
      (μ : R) • A := by
  have hdiag : ((Units.map (Matrix.scalar (Fin n)).toMonoidHom μ :
      Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal (fun _ ↦ (μ : R)) := rfl
  ext i j
  rw [hdiag, Matrix.diagonal_mul]
  rfl

private lemma val_glTranspose_inv_eq (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (((SemidirectMultiplier.glTranspose g)⁻¹ :
        Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (g⁻¹).1.transpose := by
  rw [← SemidirectMultiplier.glTranspose_inv]
  exact SemidirectMultiplier.val_glTranspose g⁻¹

end MatrixHelpers

/-! ### 2. Polarized Galois Homomorphisms and Component Extraction -/

section PolarizedGaloisHomBasic

variable {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ) (n : ℕ) (R : Type*) [CommRing R]

/-- A polarized homomorphism from `(Γ, P)` into `PolarizedGroupElem n R` compatible with the
quadratic component character `P.signHom` via `(componentHom n R).comp hom = P.signHom`
(Clozel–Harris–Taylor 2008, §2.1). -/
@[ext]
structure PolarizedGaloisHom where
  /-- Underlying group homomorphism `Γ →* PolarizedGroupElem n R`. -/
  hom : Γ →* PolarizedGroupElem n R
  /-- Exact component compatibility `(componentHom n R) ∘ hom = P.signHom`. -/
  comp_eq : (componentHom n R).comp hom = P.signHom

variable {P n R}

namespace PolarizedGaloisHom

/-- Pointwise evaluation of `(componentHom n R)` on `r.hom γ`. -/
theorem componentHom_hom_apply (r : PolarizedGaloisHom P n R) (γ : Γ) :
    componentHom n R (r.hom γ) = P.signHom γ :=
  DFunLike.congr_fun r.comp_eq γ

/-- Every element `δ` of the index-two kernel `P.kerSubgroup` maps into the connected
component `comp = 0` of `PolarizedGroupElem n R`. -/
theorem comp_ker_eq_zero (r : PolarizedGaloisHom P n R) (δ : P.kerSubgroup) :
    (r.hom δ.1).comp = 0 := by
  rw [comp_eq_zero_iff_componentHom_eq_one, r.componentHom_hom_apply]
  exact δ.2

/-- The distinguished odd-coset element `P.conjElem` maps into the odd coset `comp = 1`. -/
theorem comp_conjElem_eq_one (r : PolarizedGaloisHom P n R) :
    (r.hom P.conjElem).comp = 1 := by
  have h := congrArg Multiplicative.toAdd (r.componentHom_hom_apply P.conjElem)
  rw [componentHom_apply, P.signHom_conjElem, toAdd_ofAdd, toAdd_ofAdd] at h
  exact h

/-- Restricted matrix representation `ρ : P.kerSubgroup →* GL_n(R)` extracted from the
connected component of `r : PolarizedGaloisHom P n R`. -/
def kerRep (r : PolarizedGaloisHom P n R) :
    P.kerSubgroup →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun δ := (r.hom δ.1).mat
  map_one' := by simp
  map_mul' δ₁ δ₂ := by
    change (r.hom (δ₁.1 * δ₂.1)).mat = (r.hom δ₁.1).mat * (r.hom δ₂.1).mat
    rw [r.hom.map_mul, mul_mat_of_comp_zero (r.comp_ker_eq_zero δ₁)]

/-- Global multiplier character `μ_Γ = ν ∘ r : Γ →* Rˣ` of a polarized Galois lift `r`,
using the CHT §1.1 convention `ν(jElem) = -1`. -/
def simChar (r : PolarizedGaloisHom P n R) : Γ →* Rˣ :=
  (multiplierHom n R).comp r.hom

/-- Odd-coset matrix `J = (r(c)).mat ∈ GL_n(R)` at `P.conjElem`. -/
def conjMat (r : PolarizedGaloisHom P n R) : Matrix.GeneralLinearGroup (Fin n) R :=
  (r.hom P.conjElem).mat

/-- Associated Gram pairing matrix `B = J⁻¹ ∈ GL_n(R)` (CHT §2.1 Lemma 2.1.1). -/
def pairingMat (r : PolarizedGaloisHom P n R) : Matrix.GeneralLinearGroup (Fin n) R :=
  r.conjMat⁻¹

/-- Inverting `r.pairingMat` recovers `r.conjMat`. -/
@[scoped simp]
theorem inv_pairingMat_eq_conjMat (r : PolarizedGaloisHom P n R) :
    r.pairingMat⁻¹ = r.conjMat :=
  inv_inv r.conjMat

/-- Pointwise evaluation of `r.kerRep` on `δ : P.kerSubgroup`. -/
@[scoped simp]
theorem kerRep_apply (r : PolarizedGaloisHom P n R) (δ : P.kerSubgroup) :
    r.kerRep δ = (r.hom δ.1).mat := rfl

/-- Pointwise evaluation of `r.simChar` on `γ : Γ`. -/
@[scoped simp]
theorem simChar_apply (r : PolarizedGaloisHom P n R) (γ : Γ) :
    r.simChar γ = multiplierHom n R (r.hom γ) := rfl

/-- On `δ : P.kerSubgroup`, `r.simChar δ.1` coincides with `(r.hom δ.1).sim`. -/
theorem simChar_coe_kerSubgroup (r : PolarizedGaloisHom P n R) (δ : P.kerSubgroup) :
    r.simChar δ.1 = (r.hom δ.1).sim :=
  multiplierHom_of_comp_zero (r.comp_ker_eq_zero δ)

/-- On `δ : P.kerSubgroup`, `r.hom δ.1 = connectedEmb n R (r.kerRep δ, r.simChar δ.1)`. -/
theorem hom_coe_kerSubgroup (r : PolarizedGaloisHom P n R) (δ : P.kerSubgroup) :
    r.hom δ.1 = connectedEmb n R (r.kerRep δ, r.simChar δ.1) := by
  rw [eq_connectedEmb_of_comp_zero (r.comp_ker_eq_zero δ), r.simChar_coe_kerSubgroup]
  rfl

/-- At `P.conjElem`, `r.hom P.conjElem = ⟨r.conjMat, -r.simChar P.conjElem, 1⟩` because
`multiplierHom` introduces a `-1` sign on the odd coset (`jElem ↦ -1`). -/
theorem hom_conjElem_eq (r : PolarizedGaloisHom P n R) :
    r.hom P.conjElem = ⟨r.conjMat, -r.simChar P.conjElem, 1⟩ := by
  apply PolarizedGroupElem.ext
  · rfl
  · exact sim_eq_neg_multiplierHom_of_comp_one r.comp_conjElem_eq_one
  · exact r.comp_conjElem_eq_one

/-- `r.simChar` is invariant under normal conjugation `P.conjAut` on `P.kerSubgroup`. -/
theorem simChar_conjAut_eq (r : PolarizedGaloisHom P n R) (δ : P.kerSubgroup) :
    r.simChar (P.conjAut δ).1 = r.simChar δ.1 := by
  rw [P.conjAut_apply_coe, map_mul, map_mul, map_inv]
  rw [mul_comm (r.simChar P.conjElem) (r.simChar δ.1), mul_assoc, mul_inv_cancel, mul_one]

/-- **Polarized Intertwining Law (Forward Direction of CHT Lemma 2.1.1)**:
for every `r : PolarizedGaloisHom P n R`, `r.pairingMat = r.conjMat⁻¹` satisfies
`IsPolarizedPairing P.conjAut r.kerRep (r.simChar.comp P.kerSubgroup.subtype) r.pairingMat`. -/
theorem kerRep_polarized (r : PolarizedGaloisHom P n R) :
    IsPolarizedPairing P.conjAut r.kerRep (r.simChar.comp P.kerSubgroup.subtype)
      r.pairingMat := by
  rw [pairingMat, isPolarizedPairing_inv_iff_cht_intertwining]
  intro δ
  have hconj : r.hom (P.conjAut δ).1 = r.hom P.conjElem * r.hom δ.1 * (r.hom P.conjElem)⁻¹ := by
    rw [P.conjAut_apply_coe, map_mul, map_mul, map_inv]
  rw [r.hom_conjElem_eq, r.hom_coe_kerSubgroup (P.conjAut δ), r.hom_coe_kerSubgroup δ,
    connectedEmb_apply, connectedEmb_apply, oddCoset_conj_mk] at hconj
  have hmat : r.kerRep (P.conjAut δ) =
      Units.map (Matrix.scalar (Fin n)).toMonoidHom (r.simChar δ.1) * r.conjMat *
        (SemidirectMultiplier.glTranspose (r.kerRep δ))⁻¹ * r.conjMat⁻¹ :=
    congrArg PolarizedGroupElem.mat hconj
  have hval := congrArg Units.val hmat
  rw [Units.val_mul, Units.val_mul, Units.val_mul, val_glTranspose_inv_eq,
    Matrix.mul_assoc (Units.map (Matrix.scalar (Fin n)).toMonoidHom (r.simChar δ.1)).1,
    Matrix.mul_assoc (Units.map (Matrix.scalar (Fin n)).toMonoidHom (r.simChar δ.1)).1,
    val_units_scalar_mul] at hval
  simpa [Matrix.mul_assoc] using hval

/-- **Odd-Coset Square Compatibility (Forward Direction of CHT Lemma 2.1.1)**:
for every `r : PolarizedGaloisHom P n R`, `(r.kerRep P.conjSqElem) * Jᵀ = -r.simChar(c) • J`. -/
theorem conjMat_sq_compat (r : PolarizedGaloisHom P n R) :
    (r.kerRep P.conjSqElem).1 * r.conjMat.1.transpose =
      -((r.simChar P.conjElem : Rˣ) : R) • r.conjMat.1 := by
  have hsq : r.hom P.conjSqElem.1 = r.hom P.conjElem ^ 2 := by
    rw [P.conjSqElem_coe, map_pow]
  rw [r.hom_coe_kerSubgroup, r.hom_conjElem_eq, oddCoset_sq_mk] at hsq
  have hmat : r.kerRep P.conjSqElem =
      Units.map (Matrix.scalar (Fin n)).toMonoidHom (-r.simChar P.conjElem) * r.conjMat *
        (SemidirectMultiplier.glTranspose r.conjMat)⁻¹ :=
    congrArg PolarizedGroupElem.mat hsq
  have hmul : r.kerRep P.conjSqElem * SemidirectMultiplier.glTranspose r.conjMat =
      Units.map (Matrix.scalar (Fin n)).toMonoidHom (-r.simChar P.conjElem) * r.conjMat := by
    rw [hmat, inv_mul_cancel_right]
  have hval := congrArg Units.val hmul
  rw [Units.val_mul, SemidirectMultiplier.val_glTranspose, Units.val_mul,
    val_units_scalar_mul, Units.val_neg] at hval
  exact hval

end PolarizedGaloisHom

end PolarizedGaloisHomBasic

/-! ### 3. Clozel–Harris–Taylor §2.1 Lemma 2.1.1 Bijective Equivalence -/

section CHTEquivalence

variable {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ) (n : ℕ) (R : Type*) [CommRing R]

/-- A compatible conjugate-self-dual lift triple `(kerRep, simChar, conjMat)` for `(Γ, P)` over
`R` (Clozel–Harris–Taylor 2008, §2.1, Lemma 2.1.1), consisting of:
* a representation `kerRep : P.kerSubgroup →* GL_n(R)`,
* a global multiplier character `simChar : Γ →* Rˣ`, and
* an invertible matrix `conjMat : GL_n(R)` whose inverse `B = conjMat⁻¹` satisfies
  `IsPolarizedPairing` and the odd-coset square relation
  `(kerRep P.conjSqElem).1 * conjMat.1.transpose = -(simChar P.conjElem) • conjMat.1`. -/
@[ext]
structure ConjugateDualLiftTriple where
  /-- Representation of the index-two kernel subgroup `P.kerSubgroup`. -/
  kerRep : P.kerSubgroup →* Matrix.GeneralLinearGroup (Fin n) R
  /-- Global multiplier character on `Γ`. -/
  simChar : Γ →* Rˣ
  /-- Odd-coset intertwining matrix `J ∈ GL_n(R)` (with Gram matrix `B = J⁻¹`). -/
  conjMat : Matrix.GeneralLinearGroup (Fin n) R
  /-- Conjugate-self-dual bilinear pairing law for `B = conjMat⁻¹`. -/
  polarized : IsPolarizedPairing P.conjAut kerRep (simChar.comp P.kerSubgroup.subtype) conjMat⁻¹
  /-- Odd-coset square compatibility `(kerRep (c²)) * Jᵀ = -simChar(c) • J`. -/
  sq_compat : (kerRep P.conjSqElem).1 * conjMat.1.transpose =
    -((simChar P.conjElem : Rˣ) : R) • conjMat.1

variable {P n R}

/-- Canonical extraction of a `ConjugateDualLiftTriple` from `r : PolarizedGaloisHom P n R`. -/
def PolarizedGaloisHom.toTriple (r : PolarizedGaloisHom P n R) :
    ConjugateDualLiftTriple P n R where
  kerRep := r.kerRep
  simChar := r.simChar
  conjMat := r.conjMat
  polarized := r.kerRep_polarized
  sq_compat := r.conjMat_sq_compat

@[simp]
theorem PolarizedGaloisHom.toTriple_kerRep (r : PolarizedGaloisHom P n R) :
    r.toTriple.kerRep = r.kerRep := rfl

@[simp]
theorem PolarizedGaloisHom.toTriple_simChar (r : PolarizedGaloisHom P n R) :
    r.toTriple.simChar = r.simChar := rfl

@[simp]
theorem PolarizedGaloisHom.toTriple_conjMat (r : PolarizedGaloisHom P n R) :
    r.toTriple.conjMat = r.conjMat := rfl

namespace ConjugateDualLiftTriple

/-- Connected-component kernel homomorphism `δ ↦ connectedEmb (t.kerRep δ, t.simChar δ.1)`. -/
def kerLiftHom (t : ConjugateDualLiftTriple P n R) :
    P.kerSubgroup →* PolarizedGroupElem n R :=
  (connectedEmb n R).comp (t.kerRep.prod (t.simChar.comp P.kerSubgroup.subtype))

/-- Odd-coset target element `⟨t.conjMat, -t.simChar P.conjElem, 1⟩` at `P.conjElem`. -/
def conjLiftElem (t : ConjugateDualLiftTriple P n R) : PolarizedGroupElem n R :=
  ⟨t.conjMat, -t.simChar P.conjElem, 1⟩

@[simp]
theorem conjLiftElem_mat (t : ConjugateDualLiftTriple P n R) :
    t.conjLiftElem.mat = t.conjMat := rfl

@[simp]
theorem conjLiftElem_sim (t : ConjugateDualLiftTriple P n R) :
    t.conjLiftElem.sim = -t.simChar P.conjElem := rfl

@[simp]
theorem conjLiftElem_comp (t : ConjugateDualLiftTriple P n R) :
    t.conjLiftElem.comp = 1 := rfl

/-- Schreier index-two compatibility of `(t.kerLiftHom, t.conjLiftElem)`. -/
theorem isCompatibleLift (t : ConjugateDualLiftTriple P n R) :
    IsCompatibleIndexTwoLift P t.kerLiftHom t.conjLiftElem := by
  constructor
  · rw [conjLiftElem, oddCoset_sq_mk]
    apply PolarizedGroupElem.ext
    · dsimp only [kerLiftHom, MonoidHom.comp_apply, MonoidHom.prod_apply]
      rw [connectedEmb_mat]
      have hgl : Units.map (Matrix.scalar (Fin n)).toMonoidHom (-t.simChar P.conjElem) *
          t.conjMat = t.kerRep P.conjSqElem * SemidirectMultiplier.glTranspose t.conjMat := by
        apply Units.ext
        rw [Units.val_mul, val_units_scalar_mul, Units.val_neg,
          Units.val_mul, SemidirectMultiplier.val_glTranspose, t.sq_compat]
      rw [hgl, mul_inv_cancel_right]
    · dsimp only [kerLiftHom, MonoidHom.comp_apply, MonoidHom.prod_apply]
      rw [connectedEmb_sim, neg_sq]
      change t.simChar P.conjElem ^ 2 = t.simChar P.conjSqElem.1
      rw [P.conjSqElem_coe, map_pow]
    · rfl
  · intro δ
    have hint := (isPolarizedPairing_inv_iff_cht_intertwining P.conjAut t.kerRep
      (t.simChar.comp P.kerSubgroup.subtype) t.conjMat).mp t.polarized δ
    change t.conjLiftElem * connectedEmb n R (t.kerRep δ, t.simChar δ.1) * t.conjLiftElem⁻¹ =
      connectedEmb n R (t.kerRep (P.conjAut δ), t.simChar (P.conjAut δ).1)
    rw [conjLiftElem, connectedEmb_apply, oddCoset_conj_mk]
    apply PolarizedGroupElem.ext
    · dsimp only
      rw [connectedEmb_mat]
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, Units.val_mul, val_glTranspose_inv_eq,
        Matrix.mul_assoc (Units.map (Matrix.scalar (Fin n)).toMonoidHom (t.simChar δ.1)).1,
        Matrix.mul_assoc (Units.map (Matrix.scalar (Fin n)).toMonoidHom (t.simChar δ.1)).1,
        val_units_scalar_mul]
      simpa [Matrix.mul_assoc] using hint.symm
    · dsimp only
      rw [connectedEmb_sim, P.conjAut_apply_coe, map_mul, map_mul, map_inv]
      rw [mul_comm (t.simChar P.conjElem) (t.simChar δ.1), mul_assoc, mul_inv_cancel, mul_one]
    · rfl

end ConjugateDualLiftTriple

/-- Reconstruction of a `PolarizedGaloisHom P n R` from `t : ConjugateDualLiftTriple P n R`
via the Schreier index-two extension homomorphism. -/
def PolarizedGaloisHom.ofTriple (t : ConjugateDualLiftTriple P n R) :
    PolarizedGaloisHom P n R where
  hom := indexTwoLiftHom P t.kerLiftHom t.conjLiftElem t.isCompatibleLift
  comp_eq := by
    refine comp_indexTwoLiftHom_eq_signHom P t.kerLiftHom t.conjLiftElem t.isCompatibleLift
      (componentHom n R) ?_ ?_
    · intro δ
      exact componentHom_connectedEmb _
    · rfl

@[simp]
theorem PolarizedGaloisHom.ofTriple_kerRep (t : ConjugateDualLiftTriple P n R) :
    (PolarizedGaloisHom.ofTriple t).kerRep = t.kerRep := by
  ext δ i j
  have h := indexTwoLiftHom_coe_kerSubgroup P t.kerLiftHom t.conjLiftElem t.isCompatibleLift δ
  change ((indexTwoLiftHom P t.kerLiftHom t.conjLiftElem t.isCompatibleLift δ.1).mat).1 i j =
    (t.kerRep δ).1 i j
  rw [h]
  rfl

@[simp]
theorem PolarizedGaloisHom.ofTriple_conjMat (t : ConjugateDualLiftTriple P n R) :
    (PolarizedGaloisHom.ofTriple t).conjMat = t.conjMat := by
  change (indexTwoLiftHom P t.kerLiftHom t.conjLiftElem t.isCompatibleLift P.conjElem).mat =
    t.conjMat
  rw [indexTwoLiftHom_conjElem]
  rfl

@[simp]
theorem PolarizedGaloisHom.ofTriple_simChar (t : ConjugateDualLiftTriple P n R) :
    (PolarizedGaloisHom.ofTriple t).simChar = t.simChar := by
  apply ext_of_kerSubgroup_and_conjElem P
  · intro δ
    change multiplierHom n R
      (indexTwoLiftHom P t.kerLiftHom t.conjLiftElem t.isCompatibleLift δ.1) = t.simChar δ.1
    rw [indexTwoLiftHom_coe_kerSubgroup]
    exact multiplierHom_connectedEmb _
  · change multiplierHom n R
      (indexTwoLiftHom P t.kerLiftHom t.conjLiftElem t.isCompatibleLift P.conjElem) =
      t.simChar P.conjElem
    rw [indexTwoLiftHom_conjElem, ConjugateDualLiftTriple.conjLiftElem,
      multiplierHom_mk_one, neg_neg]

@[simp]
theorem PolarizedGaloisHom.ofTriple_toTriple (r : PolarizedGaloisHom P n R) :
    PolarizedGaloisHom.ofTriple r.toTriple = r := by
  ext1
  apply ext_of_kerSubgroup_and_conjElem P
  · intro δ
    change indexTwoLiftHom P r.toTriple.kerLiftHom r.toTriple.conjLiftElem
      r.toTriple.isCompatibleLift δ.1 = r.hom δ.1
    rw [indexTwoLiftHom_coe_kerSubgroup, r.hom_coe_kerSubgroup]
    rfl
  · change indexTwoLiftHom P r.toTriple.kerLiftHom r.toTriple.conjLiftElem
      r.toTriple.isCompatibleLift P.conjElem = r.hom P.conjElem
    rw [indexTwoLiftHom_conjElem, r.hom_conjElem_eq]
    rfl

@[simp]
theorem PolarizedGaloisHom.toTriple_ofTriple (t : ConjugateDualLiftTriple P n R) :
    (PolarizedGaloisHom.ofTriple t).toTriple = t := by
  ext1
  · exact PolarizedGaloisHom.ofTriple_kerRep t
  · exact PolarizedGaloisHom.ofTriple_simChar t
  · exact PolarizedGaloisHom.ofTriple_conjMat t

end CHTEquivalence

/-- **Clozel–Harris–Taylor §2.1 Lemma 2.1.1 (Full Bijective Equivalence)**:
compatible polarized homomorphisms `r : Γ →* PolarizedGroupElem n R` correspond bijectively
to compatible conjugate-self-dual triples `(kerRep, simChar, conjMat)`. -/
def chtPolarizedLiftEquiv {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ) (n : ℕ)
    (R : Type*) [CommRing R] : PolarizedGaloisHom P n R ≃ ConjugateDualLiftTriple P n R where
  toFun := PolarizedGaloisHom.toTriple
  invFun := PolarizedGaloisHom.ofTriple
  left_inv := PolarizedGaloisHom.ofTriple_toTriple
  right_inv := PolarizedGaloisHom.toTriple_ofTriple

/-! ### 4. Involution Specialization ($c^2 = 1$), Gram Symmetry, and Odd-$n$ Rigidity -/

section InvolutionAndRigidity

variable {Γ : Type*} [Group Γ] {P : QuadraticCharPair Γ} {n : ℕ} {R : Type*} [CommRing R]

namespace PolarizedGaloisHom

/-- When `P.conjElem ^ 2 = 1`, `r.hom P.conjElem` is an odd-coset involution in
`PolarizedGroupElem n R`. -/
theorem isOddCosetInvolution_conjElem (r : PolarizedGaloisHom P n R)
    (hc : P.conjElem ^ 2 = 1) : IsOddCosetInvolution (r.hom P.conjElem) := by
  refine ⟨r.comp_conjElem_eq_one, ?_⟩
  rw [← map_pow, hc, map_one]

/-- When `P.conjElem ^ 2 = 1`, the multiplier sign `r.simChar P.conjElem` squares to `1`. -/
theorem simChar_conjElem_sq_eq_one (r : PolarizedGaloisHom P n R)
    (hc : P.conjElem ^ 2 = 1) : r.simChar P.conjElem ^ 2 = 1 := by
  rw [← map_pow, hc, map_one]

/-- When `P.conjElem ^ 2 = 1`, `r.conjMat` satisfies `Jᵀ = -r.simChar(c) • J`. -/
theorem conjMat_transpose_eq (r : PolarizedGaloisHom P n R) (hc : P.conjElem ^ 2 = 1) :
    r.conjMat.1.transpose = -((r.simChar P.conjElem : Rˣ) : R) • r.conjMat.1 := by
  have hsq : (r.hom P.conjElem) ^ 2 = 1 := (r.isOddCosetInvolution_conjElem hc).2
  exact transpose_mat_eq_neg_multiplierHom_smul r.comp_conjElem_eq_one hsq

/-- When `P.conjElem ^ 2 = 1`, the Gram matrix `B = r.pairingMat = J⁻¹` likewise satisfies
`Bᵀ = -r.simChar(c) • B`. -/
theorem pairingMat_transpose_eq (r : PolarizedGaloisHom P n R) (hc : P.conjElem ^ 2 = 1) :
    r.pairingMat.1.transpose = -((r.simChar P.conjElem : Rˣ) : R) • r.pairingMat.1 := by
  have hε : (-((r.simChar P.conjElem : Rˣ) : R)) ^ 2 = 1 := by
    rw [neg_sq, ← Units.val_pow_eq_pow_val, r.simChar_conjElem_sq_eq_one hc, Units.val_one]
  exact inv_transpose_eq_smul_of_transpose_eq_smul r.conjMat (r.conjMat_transpose_eq hc) hε

/-- When `P.conjElem ^ 2 = 1` and `r.simChar P.conjElem = -1` (orthogonal sign), both `J` and
`B = J⁻¹` are symmetric and `gramBilinForm B` is symmetric and nondegenerate. -/
theorem gramBilinForm_symm_of_simChar_neg_one (r : PolarizedGaloisHom P n R)
    (hc : P.conjElem ^ 2 = 1) (hν : r.simChar P.conjElem = -1) :
    r.conjMat.1.transpose = r.conjMat.1 ∧ r.pairingMat.1.transpose = r.pairingMat.1 ∧
      (gramBilinForm r.pairingMat.1).IsSymm ∧ (gramBilinForm r.pairingMat.1).Nondegenerate := by
  have hJ := r.conjMat_transpose_eq hc
  have hB := r.pairingMat_transpose_eq hc
  rw [hν, Units.val_neg, Units.val_one, neg_neg, one_smul] at hJ hB
  exact ⟨hJ, hB, (isSymm_gramBilinForm_iff r.pairingMat.1).mpr hB,
    nondegenerate_gramBilinForm r.pairingMat⟩

/-- When `P.conjElem ^ 2 = 1` and `r.simChar P.conjElem = 1` (symplectic sign), both `J` and
`B = J⁻¹` are skew-symmetric and `gramBilinForm B` is skew-symmetric and nondegenerate. -/
theorem gramBilinForm_skew_of_simChar_one (r : PolarizedGaloisHom P n R)
    (hc : P.conjElem ^ 2 = 1) (hν : r.simChar P.conjElem = 1) :
    r.conjMat.1.transpose = -r.conjMat.1 ∧ r.pairingMat.1.transpose = -r.pairingMat.1 ∧
      IsSkewSymmBilin (gramBilinForm r.pairingMat.1) ∧
      (gramBilinForm r.pairingMat.1).Nondegenerate := by
  have hJ := r.conjMat_transpose_eq hc
  have hB := r.pairingMat_transpose_eq hc
  rw [hν, Units.val_one, neg_one_smul] at hJ hB
  exact ⟨hJ, hB, (isSkewSymmBilin_gramBilinForm_iff r.pairingMat.1).mpr hB,
    nondegenerate_gramBilinForm r.pairingMat⟩

/-- Determinant polarization law on `P.kerSubgroup`:
`det(r.kerRep δ) * det(r.kerRep (P.conjAut δ)) = (r.simChar δ.1) ^ n`. -/
theorem det_kerRep_mul_twist_eq_pow (r : PolarizedGaloisHom P n R) (δ : P.kerSubgroup) :
    GeneralLinearGroup.det (r.kerRep δ) *
      GeneralLinearGroup.det (r.kerRep (P.conjAut δ)) = r.simChar δ.1 ^ n :=
  r.kerRep_polarized.det_mul_det_twist_eq_pow δ

/-- **CHT Odd-Dimension Galois Sign Rigidity** (Clozel–Harris–Taylor 2008, §2.1):
when `P.conjElem ^ 2 = 1`, `Odd n`, and `(2 : R) ≠ 0`, every polarized lift
`r : PolarizedGaloisHom P n R` satisfies `r.simChar P.conjElem = -1` (`≠ 1`), and both
`r.conjMat` and `r.pairingMat` are symmetric (`Jᵀ = J`, `Bᵀ = B`). -/
theorem odd_dim_sign_rigidity (r : PolarizedGaloisHom P n R) (hc : P.conjElem ^ 2 = 1)
    (hn : Odd n) (h2 : (2 : R) ≠ 0) :
    r.simChar P.conjElem = -1 ∧ r.simChar P.conjElem ≠ 1 ∧
      r.conjMat.1.transpose = r.conjMat.1 ∧ r.pairingMat.1.transpose = r.pairingMat.1 := by
  have hinv := r.isOddCosetInvolution_conjElem hc
  have hrig := cht_odd_dimension_involution_rigidity h2 hn hinv.1 hinv.2
  have hsymm := r.gramBilinForm_symm_of_simChar_neg_one hc hrig.1
  exact ⟨hrig.1, hrig.2.1, hsymm.1, hsymm.2.1⟩

end PolarizedGaloisHom

end InvolutionAndRigidity

/-! ### 5. Base-Change Pullback, Coefficient Functoriality, and Adjoint Lie Dichotomy -/

section FunctorialityAndLie

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] {P : QuadraticCharPair Γ}
variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

namespace PolarizedGaloisHom

/-- Base-change restriction of `r : PolarizedGaloisHom P n R` along `res : Γ' →* Γ` with chosen
odd-coset element `c' : Γ'` satisfying `P.signHom (res c') = Multiplicative.ofAdd 1`. -/
def pullback (r : PolarizedGaloisHom P n R) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1) :
    PolarizedGaloisHom (P.pullback res c' hc') n R where
  hom := r.hom.comp res
  comp_eq := by
    rw [← MonoidHom.comp_assoc, r.comp_eq]
    rfl

@[simp]
theorem pullback_kerRep (r : PolarizedGaloisHom P n R) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1) :
    (r.pullback res c' hc').kerRep = r.kerRep.comp (P.pullbackKerRes res c' hc') := by
  ext δ' i j
  rfl

@[simp]
theorem pullback_simChar (r : PolarizedGaloisHom P n R) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1) :
    (r.pullback res c' hc').simChar = r.simChar.comp res :=
  rfl

@[simp]
theorem pullback_conjMat (r : PolarizedGaloisHom P n R) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1) :
    (r.pullback res c' hc').conjMat = (r.hom (res c')).mat :=
  rfl

/-- Change of coefficient ring `f : R →+* S` on `PolarizedGaloisHom P n R`. -/
def mapRing (r : PolarizedGaloisHom P n R) (f : R →+* S) : PolarizedGaloisHom P n S where
  hom := (mapRingHom n f).comp r.hom
  comp_eq := by
    ext γ
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, componentHom_mapRingHom,
      r.componentHom_hom_apply]

@[simp]
theorem mapRing_conjMat (r : PolarizedGaloisHom P n R) (f : R →+* S) :
    (r.mapRing f).conjMat = Matrix.GeneralLinearGroup.map f r.conjMat := by
  exact mapRingHom_mat f (r.hom P.conjElem)

@[simp]
theorem mapRing_simChar (r : PolarizedGaloisHom P n R) (f : R →+* S) :
    (r.mapRing f).simChar = (Units.map f.toMonoidHom).comp r.simChar :=
  DFunLike.ext _ _ fun γ ↦ multiplierHom_mapRingHom f (r.hom γ)

/-- Compatibility between `ContragredientInvolution.chtLieInvolution` at trivial multiplier
`a = 0` and `ConjugateDualPairing.chtAdjointOp 1`. -/
theorem chtLieInvolution_eq_chtAdjointOp_one (X : Matrix (Fin n) (Fin n) R) :
    chtLieInvolution n R (X, 0) =
      (chtAdjointOp (1 : Matrix.GeneralLinearGroup (Fin n) R) X, 0) := by
  rw [chtLieInvolution_zero_right, chtAdjointOp_one]

/-- **CHT §2.2 Lemma 2.2.2 (Orthogonal / Odd-Multiplier Case $\nu(r(c)) = -1$)**:
when `P.conjElem ^ 2 = 1`, `(2 : K) ≠ 0`, and `r.simChar P.conjElem = -1`, the adjoint Lie
fixed subspace `chtAdjointFixed r.conjMat` has dimension `n * (n - 1) / 2`. -/
theorem finrank_chtAdjointFixed_of_orth {K : Type*} [Field K] (r : PolarizedGaloisHom P n K)
    (hc : P.conjElem ^ 2 = 1) (h2 : (2 : K) ≠ 0) (hν : r.simChar P.conjElem = -1) :
    Module.finrank K (chtAdjointFixed r.conjMat) = n * (n - 1) / 2 :=
  finrank_chtAdjointFixed_of_symm r.conjMat
    (r.gramBilinForm_symm_of_simChar_neg_one hc hν).1 h2

/-- **CHT §2.2 Lemma 2.2.2 (Symplectic / Even-Multiplier Case $\nu(r(c)) = +1$)**:
when `P.conjElem ^ 2 = 1` and `r.simChar P.conjElem = 1`, the adjoint Lie fixed subspace
`chtAdjointFixed r.conjMat` has dimension `n * (n + 1) / 2`. -/
theorem finrank_chtAdjointFixed_of_symp {K : Type*} [Field K] (r : PolarizedGaloisHom P n K)
    (hc : P.conjElem ^ 2 = 1) (hν : r.simChar P.conjElem = 1) :
    Module.finrank K (chtAdjointFixed r.conjMat) = n * (n + 1) / 2 :=
  finrank_chtAdjointFixed_of_skew r.conjMat
    (r.gramBilinForm_skew_of_simChar_one hc hν).1

/-- **Odd-Dimension Unconditional Adjoint Lie Formula** (combining CHT §2.1 & §2.2):
when `P.conjElem ^ 2 = 1`, `Odd n`, and `(2 : K) ≠ 0`, *every* polarized lift `r` automatically
satisfies `Module.finrank K (chtAdjointFixed r.conjMat) = n * (n - 1) / 2`. -/
theorem finrank_chtAdjointFixed_odd_dim {K : Type*} [Field K] (r : PolarizedGaloisHom P n K)
    (hc : P.conjElem ^ 2 = 1) (hn : Odd n) (h2 : (2 : K) ≠ 0) :
    Module.finrank K (chtAdjointFixed r.conjMat) = n * (n - 1) / 2 :=
  r.finrank_chtAdjointFixed_of_orth hc h2 (r.odd_dim_sign_rigidity hc hn h2).1

/-- **Local Deformation Tangent Shift between Symplectic and Orthogonal Lifts** (CHT §2.2):
for lifts `r_orth, r_symp : PolarizedGaloisHom P n K` with `r_orth.simChar P.conjElem = -1`
and `r_symp.simChar P.conjElem = 1` (`P.conjElem ^ 2 = 1`, `(2 : K) ≠ 0`), the adjoint fixed
dimension shifts upward by exactly `n`. -/
theorem finrank_chtAdjointFixed_symp_orth_shift {K : Type*} [Field K]
    (r_orth r_symp : PolarizedGaloisHom P n K) (hc : P.conjElem ^ 2 = 1) (h2 : (2 : K) ≠ 0)
    (horth : r_orth.simChar P.conjElem = -1) (hsymp : r_symp.simChar P.conjElem = 1) :
    Module.finrank K (chtAdjointFixed r_symp.conjMat) =
      Module.finrank K (chtAdjointFixed r_orth.conjMat) + n :=
  (chtAdjointFixed_finrank_shift r_orth.conjMat r_symp.conjMat
    (r_orth.gramBilinForm_symm_of_simChar_neg_one hc horth).1
    (r_symp.gramBilinForm_skew_of_simChar_one hc hsymp).1 h2).1

end PolarizedGaloisHom

end FunctorialityAndLie

/-! ### 6. Concrete Polarized Galois Lifts (`ℤ`, `ℚ`, `ℂ`) and Sharpness Counterexamples -/

section ConcreteAndSharpness

/-- Quadratic sign character `Γ →* Rˣ` associated to `P : QuadraticCharPair Γ`, sending
`P.kerSubgroup` to `1` and the odd coset (`P.conjElem`) to `-1`. -/
def quadraticSignChar {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ)
    (R : Type*) [CommRing R] : Γ →* Rˣ :=
  (multiplierHom 0 R).comp ((jSplitHom 0 R).comp P.signHom)

@[simp]
theorem quadraticSignChar_conjElem {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ)
    (R : Type*) [CommRing R] : quadraticSignChar P R P.conjElem = -1 := by
  change multiplierHom 0 R (jSplitHom 0 R (P.signHom P.conjElem)) = -1
  rw [P.signHom_conjElem, jSplitHom_ofAdd_one, multiplierHom_jElem]

theorem quadraticSignChar_coe_kerSubgroup {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ)
    (R : Type*) [CommRing R] (δ : P.kerSubgroup) : quadraticSignChar P R δ.1 = 1 := by
  change multiplierHom 0 R (jSplitHom 0 R (P.signHom δ.1)) = 1
  rw [δ.2]
  change multiplierHom 0 R (jSplitHom 0 R (Multiplicative.ofAdd 0)) = 1
  rw [jSplitHom_ofAdd_zero, map_one]

theorem quadraticSignChar_comp_subtype {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ)
    (R : Type*) [CommRing R] :
    (quadraticSignChar P R).comp P.kerSubgroup.subtype = 1 := by
  ext δ
  exact congrArg Units.val (quadraticSignChar_coe_kerSubgroup P R δ)

/-- Canonical unconditional orthogonal splitting lift `(jSplitHom n R) ∘ P.signHom` for any
`P : QuadraticCharPair Γ`, `n : ℕ`, and `CommRing R` (`simChar(c) = -1`). -/
def canonicalOrthLift {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ) (n : ℕ)
    (R : Type*) [CommRing R] : PolarizedGaloisHom P n R where
  hom := (jSplitHom n R).comp P.signHom
  comp_eq := by
    ext γ
    exact componentHom_jSplitHom (P.signHom γ)

@[simp]
theorem canonicalOrthLift_conjMat {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ) (n : ℕ)
    (R : Type*) [CommRing R] : (canonicalOrthLift P n R).conjMat = 1 := by
  change (jSplitHom n R (P.signHom P.conjElem)).mat = 1
  rw [P.signHom_conjElem, jSplitHom_ofAdd_one, jElem_mat]

@[simp]
theorem canonicalOrthLift_simChar_conjElem {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ)
    (n : ℕ) (R : Type*) [CommRing R] :
    (canonicalOrthLift P n R).simChar P.conjElem = -1 := by
  change multiplierHom n R (jSplitHom n R (P.signHom P.conjElem)) = -1
  rw [P.signHom_conjElem, jSplitHom_ofAdd_one, multiplierHom_jElem]

/-- Splitting homomorphism `Multiplicative (ZMod 2) →* PolarizedGroupElem 2 R` sending the
non-trivial element `ofAdd 1` to the symplectic odd-coset involution `sympInvolution2 R`. -/
def sympSplitHom2 (R : Type*) [CommRing R] :
    Multiplicative (ZMod 2) →* PolarizedGroupElem 2 R where
  toFun u := if u = 1 then 1 else sympInvolution2 R
  map_one' := by simp
  map_mul' u₁ u₂ := by
    rcases mulZModTwo_eq_one_or_ofAdd_one u₁ with rfl | rfl
    · simp
    · rcases mulZModTwo_eq_one_or_ofAdd_one u₂ with rfl | rfl
      · simp
      · rw [ofAdd_one_mul_self]
        simp [← sq, sympInvolution2_sq]

/-- Canonical unconditional rank-$2$ symplectic splitting lift `(sympSplitHom2 R) ∘ P.signHom`
with even multiplier `simChar P.conjElem = 1` and skew-symmetric matrix `sympGL2 R`. -/
def canonicalSympLift2 {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ)
    (R : Type*) [CommRing R] : PolarizedGaloisHom P 2 R where
  hom := (sympSplitHom2 R).comp P.signHom
  comp_eq := by
    ext γ
    change componentHom 2 R (if P.signHom γ = 1 then 1 else sympInvolution2 R) = P.signHom γ
    rcases P.signHom_eq_one_or_ofAdd_one γ with h0 | h1
    · simp [h0]
    · simp [h1, componentHom_apply, sympInvolution2_comp]

@[simp]
theorem canonicalSympLift2_conjMat {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ)
    (R : Type*) [CommRing R] : (canonicalSympLift2 P R).conjMat = sympGL2 R := by
  change (if P.signHom P.conjElem = 1 then 1 else sympInvolution2 R).mat = sympGL2 R
  simp [P.signHom_conjElem]
  rfl

@[simp]
theorem canonicalSympLift2_simChar_conjElem {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ)
    (R : Type*) [CommRing R] : (canonicalSympLift2 P R).simChar P.conjElem = 1 := by
  change multiplierHom 2 R (if P.signHom P.conjElem = 1 then 1 else sympInvolution2 R) = 1
  simp [P.signHom_conjElem, multiplierHom_sympInvolution2]

private lemma glTwoSympMatrix_pow_orthogonal (R : Type*) [CommRing R] (k : ℕ) :
    (((glTwoSympMatrix R ^ k)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R)).1.transpose =
      (glTwoSympMatrix R ^ k).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hbase : ((glTwoSympMatrix R)⁻¹).1.transpose = (glTwoSympMatrix R).1 := by
      ext i j
      fin_cases i
      · fin_cases j
        · rfl
        · rfl
      · fin_cases j
        · rfl
        · rfl
    rw [pow_succ, _root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul, hbase, ih,
      ← Units.val_mul]

/-- Non-abelian faithful dihedral $D_8$ conjugate-self-dual triple over an arbitrary commutative
ring `R`, extending `dihedralFourRotToGLTwo R` via `glTwoReflMatrix R`. -/
def dihedralFourOrthTriple (R : Type*) [CommRing R] :
    ConjugateDualLiftTriple (dihedralReflectionPair 4) 2 R where
  kerRep := dihedralFourRotToGLTwo R
  simChar := quadraticSignChar (dihedralReflectionPair 4) R
  conjMat := glTwoReflMatrix R
  polarized := by
    rw [quadraticSignChar_comp_subtype, isPolarizedPairing_inv_iff_cht_intertwining]
    intro δ
    obtain ⟨i, hi⟩ := (mem_dihedralReflectionPair_kerSubgroup_iff 4 δ.1).mp δ.2
    have hδ : δ = ⟨DihedralGroup.r i, rfl⟩ := Subtype.ext hi
    have hconj := (isCompatibleIndexTwoLift_dihedralFour_glTwo R).2 δ
    have horth : (((dihedralFourRotToGLTwo R δ)⁻¹).1).transpose =
        (dihedralFourRotToGLTwo R δ).1 := by
      rw [hδ, dihedralFourRotToGLTwo_r]
      exact glTwoSympMatrix_pow_orthogonal R i.val
    rw [MonoidHom.one_apply, Units.val_one, one_smul, horth]
    exact congrArg Units.val hconj.symm
  sq_compat := by
    have hsq1 : (dihedralReflectionPair 4).conjSqElem = 1 := Subtype.ext (by decide)
    have hrefl_symm : (glTwoReflMatrix R).1.transpose = (glTwoReflMatrix R).1 := by
      ext i j
      fin_cases i
      · fin_cases j
        · rfl
        · rfl
      · fin_cases j
        · rfl
        · rfl
    rw [hsq1, map_one, Units.val_one, Matrix.one_mul, hrefl_symm,
      quadraticSignChar_conjElem, Units.val_neg, Units.val_one, neg_neg, one_smul]

/-- Non-abelian faithful dihedral $D_8$ polarized Galois lift into `PolarizedGroupElem 2 R`
constructed via `PolarizedGaloisHom.ofTriple (dihedralFourOrthTriple R)`. -/
def dihedralFourOrthLift (R : Type*) [CommRing R] :
    PolarizedGaloisHom (dihedralReflectionPair 4) 2 R :=
  PolarizedGaloisHom.ofTriple (dihedralFourOrthTriple R)

/-- Concrete `0`-hypothesis integral $D_8$ polarized lift producer (`PolarizedGaloisHom`). -/
def dihedralOrthLiftInt : PolarizedGaloisHom (dihedralReflectionPair 4) 2 ℤ :=
  dihedralFourOrthLift ℤ

/-- Concrete `0`-hypothesis rational $D_8$ symplectic lift producer (`PolarizedGaloisHom`). -/
def dihedralSympLiftRat : PolarizedGaloisHom (dihedralReflectionPair 4) 2 ℚ :=
  canonicalSympLift2 (dihedralReflectionPair 4) ℚ

/-- Concrete `0`-hypothesis complex rank-$3$ $\mathrm{Gal}(\mathbb{C}/\mathbb{R})$ lift producer. -/
noncomputable def complexGalOrthLift3 :
    PolarizedGaloisHom complexQuadraticCharPair 3 ℂ :=
  canonicalOrthLift complexQuadraticCharPair 3 ℂ

/-- Concrete `0`-hypothesis integral $D_8$ triple producer (`ConjugateDualLiftTriple`). -/
def dihedralOrthTripleInt : ConjugateDualLiftTriple (dihedralReflectionPair 4) 2 ℤ :=
  dihedralFourOrthTriple ℤ

/-- Concrete `0`-hypothesis rational $D_8$ symplectic triple producer. -/
def dihedralSympTripleRat : ConjugateDualLiftTriple (dihedralReflectionPair 4) 2 ℚ :=
  dihedralSympLiftRat.toTriple

/-- Concrete `0`-hypothesis complex rank-$3$ triple producer (`ConjugateDualLiftTriple`). -/
noncomputable def complexGalOrthTriple3 :
    ConjugateDualLiftTriple complexQuadraticCharPair 3 ℂ :=
  complexGalOrthLift3.toTriple

/-- Faithfulness and CHT invariants of the non-abelian dihedral $D_8$ lift over $\mathbb{Q}$. -/
theorem dihedralFourOrthLift_rat_faithful_and_finrank :
    Function.Injective (dihedralFourOrthLift ℚ).hom ∧
      (dihedralFourOrthLift ℚ).simChar (dihedralReflectionPair 4).conjElem = -1 ∧
      Module.finrank ℚ (chtAdjointFixed (dihedralFourOrthLift ℚ).conjMat) = 1 ∧
      Module.finrank ℚ (chtAdjointFixed dihedralSympLiftRat.conjMat) = 3 := by
  have hinj : Function.Injective (dihedralFourOrthLift ℚ).hom := by
    have hker_inj : Function.Injective (dihedralFourOrthTriple ℚ).kerLiftHom := by
      intro δ₁ δ₂ hδ
      have hmat : dihedralFourRotToGLTwo ℚ δ₁ = dihedralFourRotToGLTwo ℚ δ₂ :=
        congrArg PolarizedGroupElem.mat hδ
      have h1 : dihedralFourToGLTwoRat δ₁.1 = dihedralFourRotToGLTwo ℚ δ₁ :=
        indexTwoLiftHom_coe_kerSubgroup _ _ _ _ δ₁
      have h2 : dihedralFourToGLTwoRat δ₂.1 = dihedralFourRotToGLTwo ℚ δ₂ :=
        indexTwoLiftHom_coe_kerSubgroup _ _ _ _ δ₂
      exact Subtype.ext (dihedralFourToGLTwoRat_injective (h1.trans (hmat.trans h2.symm)))
    exact indexTwoLiftHom_injective_of_sep (dihedralReflectionPair 4)
      (dihedralFourOrthTriple ℚ).kerLiftHom (dihedralFourOrthTriple ℚ).conjLiftElem
      (dihedralFourOrthTriple ℚ).isCompatibleLift hker_inj (componentHom 2 ℚ)
      (fun _ ↦ componentHom_connectedEmb _) ofAdd_one_ne_one
  have hc_sq : (dihedralReflectionPair 4).conjElem ^ 2 = 1 := by decide
  have hsim : (dihedralFourOrthLift ℚ).simChar (dihedralReflectionPair 4).conjElem = -1 := by
    rw [dihedralFourOrthLift, PolarizedGaloisHom.ofTriple_simChar]
    exact quadraticSignChar_conjElem (dihedralReflectionPair 4) ℚ
  have hf1 : Module.finrank ℚ (chtAdjointFixed (dihedralFourOrthLift ℚ).conjMat) = 1 :=
    (dihedralFourOrthLift ℚ).finrank_chtAdjointFixed_of_orth hc_sq two_ne_zero hsim
  have hf3 : Module.finrank ℚ (chtAdjointFixed dihedralSympLiftRat.conjMat) = 3 :=
    dihedralSympLiftRat.finrank_chtAdjointFixed_of_symp hc_sq
      (canonicalSympLift2_simChar_conjElem (dihedralReflectionPair 4) ℚ)
  exact ⟨hinj, hsim, hf1, hf3⟩

/-- Concrete complex rank-$3$ odd-dimension rigidity & Lie tangent verification on
$\mathrm{Gal}(\mathbb{C}/\mathbb{R})$. -/
theorem complexGalOrthLift3_rigidity_and_finrank :
    complexGalOrthLift3.simChar complexQuadraticCharPair.conjElem = -1 ∧
      complexGalOrthLift3.conjMat.1.transpose = complexGalOrthLift3.conjMat.1 ∧
      Module.finrank ℂ (chtAdjointFixed complexGalOrthLift3.conjMat) = 3 := by
  have hc : complexQuadraticCharPair.conjElem ^ 2 = 1 := by
    rw [sq]
    exact complex_conjAe_mul_self
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hrig := complexGalOrthLift3.odd_dim_sign_rigidity hc hodd two_ne_zero
  exact ⟨hrig.1, hrig.2.2.1,
    complexGalOrthLift3.finrank_chtAdjointFixed_odd_dim hc hodd two_ne_zero⟩

/-- **Sharpness 1 (Even-Dimension Hypothesis)**: in even dimension $n = 2$ over $\mathbb{Q}$ with
$c^2 = 1$ and $(2 : \mathbb{Q}) \neq 0$, `dihedralSympLiftRat` realizes `simChar(c) = +1` and
skew-symmetric `conjMat`, shifting `finrank (chtAdjointFixed)` from `1` up to `3`. -/
theorem sharpness_even_dim_symplectic_lift :
    Even 2 ∧ (dihedralReflectionPair 4).conjElem ^ 2 = 1 ∧
      dihedralSympLiftRat.simChar (dihedralReflectionPair 4).conjElem = 1 ∧
      dihedralSympLiftRat.conjMat.1.transpose = -dihedralSympLiftRat.conjMat.1 ∧
      Module.finrank ℚ (chtAdjointFixed dihedralSympLiftRat.conjMat) =
        Module.finrank ℚ (chtAdjointFixed (dihedralFourOrthLift ℚ).conjMat) + 2 := by
  have hc : (dihedralReflectionPair 4).conjElem ^ 2 = 1 := by decide
  have hν : dihedralSympLiftRat.simChar (dihedralReflectionPair 4).conjElem = 1 :=
    canonicalSympLift2_simChar_conjElem (dihedralReflectionPair 4) ℚ
  have horth : (dihedralFourOrthLift ℚ).simChar (dihedralReflectionPair 4).conjElem = -1 := by
    rw [dihedralFourOrthLift, PolarizedGaloisHom.ofTriple_simChar]
    exact quadraticSignChar_conjElem (dihedralReflectionPair 4) ℚ
  exact ⟨⟨1, rfl⟩, hc, hν, (dihedralSympLiftRat.gramBilinForm_skew_of_simChar_one hc hν).1,
    PolarizedGaloisHom.finrank_chtAdjointFixed_symp_orth_shift (dihedralFourOrthLift ℚ)
      dihedralSympLiftRat hc two_ne_zero horth hν⟩

/-- Non-involutive odd-dimension ($n = 1$) lift of `zmodFourQuadraticCharPair` over $\mathbb{Z}$
sending the order-$4$ generator `ofAdd 1` to `orderFourOddElem1 ℤ` (`simChar(c) = +1`). -/
def zmodFourOrderFourLift1 : PolarizedGaloisHom zmodFourQuadraticCharPair 1 ℤ where
  hom :=
    { toFun := fun u ↦ (orderFourOddElem1 ℤ) ^ (Multiplicative.toAdd u).val
      map_one' := rfl
      map_mul' := fun u₁ u₂ ↦
        pow_zmodFour_val_add (orderFourOddElem1_pow_four ℤ)
          (Multiplicative.toAdd u₁) (Multiplicative.toAdd u₂) }
  comp_eq := by
    ext u
    change componentHom 1 ℤ ((orderFourOddElem1 ℤ) ^ (Multiplicative.toAdd u).val) =
      zmodFourToTwoHom u
    rw [map_pow, componentHom_apply, orderFourOddElem1_comp]
    rcases zmodFour_cases (Multiplicative.toAdd u) with h | h | h | h
    · have hu : u = Multiplicative.ofAdd 0 := Multiplicative.toAdd.injective h
      subst hu
      decide
    · have hu : u = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h
      subst hu
      decide
    · have hu : u = Multiplicative.ofAdd 2 := Multiplicative.toAdd.injective h
      subst hu
      decide
    · have hu : u = Multiplicative.ofAdd 3 := Multiplicative.toAdd.injective h
      subst hu
      decide

/-- **Sharpness 2 (Involution Hypothesis $c^2 = 1$)**: when $c^2 \neq 1$
(`zmodFourQuadraticCharPair`), `zmodFourOrderFourLift1` has odd dimension $n = 1$ over
$\mathbb{Z}$ (`(2 : ℤ) ≠ 0`), yet achieves positive multiplier `simChar(c) = +1`. -/
theorem sharpness_non_involutive_odd_dim :
    Odd 1 ∧ (2 : ℤ) ≠ 0 ∧ zmodFourQuadraticCharPair.conjElem ^ 2 ≠ 1 ∧
      zmodFourOrderFourLift1.simChar zmodFourQuadraticCharPair.conjElem = 1 := by
  refine ⟨⟨0, rfl⟩, by decide, zmodFourQuadraticCharPair_conjElem_sq_ne_one, ?_⟩
  change multiplierHom 1 ℤ ((orderFourOddElem1 ℤ) ^ (1 : ZMod 4).val) = 1
  have hval : (1 : ZMod 4).val = 1 := rfl
  rw [hval, pow_one, multiplierHom_orderFourOddElem1]

/-- **Sharpness 3 (Characteristic Away from $2$)**: over `ZMod 2`, `(2 : ZMod 2) = 0`, and in odd
dimension $n = 1$ with $c^2 = 1$, `canonicalOrthLift` satisfies both `simChar(c) = -1` and
`simChar(c) = 1` simultaneously. -/
theorem sharpness_char_two_sign_collapse :
    let r := canonicalOrthLift (dihedralReflectionPair 4) 1 (ZMod 2)
    (2 : ZMod 2) = 0 ∧ Odd 1 ∧ (dihedralReflectionPair 4).conjElem ^ 2 = 1 ∧
      r.simChar (dihedralReflectionPair 4).conjElem = -1 ∧
      r.simChar (dihedralReflectionPair 4).conjElem = 1 := by
  refine ⟨by decide, ⟨0, rfl⟩, by decide,
    canonicalOrthLift_simChar_conjElem (dihedralReflectionPair 4) 1 (ZMod 2), ?_⟩
  rw [canonicalOrthLift_simChar_conjElem]
  decide

end ConcreteAndSharpness

end GaloisRepresentations.DisconnectedPolarizedGroup
