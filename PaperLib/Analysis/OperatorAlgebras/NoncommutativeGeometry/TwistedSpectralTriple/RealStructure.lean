module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TwistedSpectralTriple.Basic

/-!
# Real Structures and Inner Fluctuations of Twisted Spectral Triples

Weak and first-order twisted real structures `J` of KO-dimension signs `(ε, ε')` (and
`(ε, ε', ε'')` in the even case) on unbounded twisted spectral triples `(A, H, D, ρ)` over real
or complex `⋆`-algebras `A`, following Landi and Martinetti (2016, 2018). Covers the opposite
representation `b° = J π(b^*) J⁻¹` and opposite twist `ρ°(b°) = (ρ(b))°`, automatic twisted
`D`-Lipschitzness of opposite-algebra operators with exact commutator formula
`[D, b°]_{ρ°(b°)} = ε' J [D, b^*]_ρ J⁻¹`, the symmetric first-order commutator identity purely
from order-zero commutation and the twisted Leibniz rule, adjoint unitary operators `u J u J⁻¹`
and second-order inner fluctuations without the first-order condition, twisted one-form
commutation `ω b° = ρ°(b°) ω`, permanence of twisted real structures under self-adjoint twisted
one-form fluctuations `D_{A_ρ} = D + A_ρ + ε' J A_ρ J⁻¹`, the twisted gauge transformation
theorem, and the untwisted bridge from `TauCeti.SpectralTriple`, plus a finite-dimensional
separation witness on `EuclideanSpace ℂ (Fin 2 × Fin 2)`.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `NoncommutativeGeometry.TwistedSpectralTriple.WeakTwistedRealStructure`,
  `NoncommutativeGeometry.TwistedSpectralTriple.TwistedRealStructure`,
  `NoncommutativeGeometry.EvenTwistedSpectralTriple.TwistedRealStructure`
* `TwistedSpectralTriple.WeakTwistedRealStructure.oppRep`,
  `TwistedSpectralTriple.WeakTwistedRealStructure.oppTwistRep`,
  `TwistedSpectralTriple.WeakTwistedRealStructure.isTwistedOperatorLipschitz_oppRep`,
  `TwistedSpectralTriple.WeakTwistedRealStructure.twistedCommutatorCLM_oppRep`,
  `TwistedSpectralTriple.WeakTwistedRealStructure.twistedCommutator_mul_oppRep_sub`
* `TwistedSpectralTriple.WeakTwistedRealStructure.adUnitary`,
  `TwistedSpectralTriple.WeakTwistedRealStructure.twistAdUnitary`,
  `TwistedSpectralTriple.WeakTwistedRealStructure.fluctuatePotential`,
  `TwistedSpectralTriple.WeakTwistedRealStructure.fluctuateDirac`,
  `TwistedSpectralTriple.WeakTwistedRealStructure.fluctuateWeakRealStructure`,
  `TwistedSpectralTriple.WeakTwistedRealStructure.secondOrderPotential`,
  `TwistedSpectralTriple.WeakTwistedRealStructure.twistAdUnitary_dirac_adUnitary_star`
* `TwistedSpectralTriple.TwistedRealStructure.twistedOneForms_mul_oppRep`,
  `TwistedSpectralTriple.TwistedRealStructure.fluctuateDirac_twistedCommutator`,
  `TwistedSpectralTriple.TwistedRealStructure.fluctuateRealStructure`,
  `TwistedSpectralTriple.TwistedRealStructure.twistAdUnitary_vadd_fluctuatePotential`,
  `TwistedSpectralTriple.TwistedRealStructure.twistAdUnitary_fluctuateDirac_apply`,
  `EvenTwistedSpectralTriple.TwistedRealStructure.fluctuateEvenRealStructure`
* `TwistedSpectralTriple.TwistedRealStructure.ofRealStructure`,
  `EvenTwistedSpectralTriple.TwistedRealStructure.ofRealStructure`,
  `NoncommutativeGeometry.exists_evenTwistedSpectralTriple_twistedRealStructure`
-/

public section
noncomputable section
open Complex
open scoped ENNReal Topology InnerProductSpace ComplexStarModule

namespace NoncommutativeGeometry

section AntiunitaryHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem antiunitaryConjCLM_zero (J : H ≃ₗᵢ⋆[ℂ] H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM J (0 : H →L[ℂ] H) = 0 := by
  ext x; simp

private theorem antiunitaryConjCLM_one (J : H ≃ₗᵢ⋆[ℂ] H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM J (1 : H →L[ℂ] H) = 1 := by
  ext x; simp

private theorem antiunitaryConjCLM_add (J : H ≃ₗᵢ⋆[ℂ] H) (S₁ S₂ : H →L[ℂ] H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM J (S₁ + S₂) =
      TauCeti.SpectralTriple.antiunitaryConjCLM J S₁ +
        TauCeti.SpectralTriple.antiunitaryConjCLM J S₂ := by
  ext x; simp

private theorem antiunitaryConjCLM_neg (J : H ≃ₗᵢ⋆[ℂ] H) (S : H →L[ℂ] H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM J (-S) =
      -TauCeti.SpectralTriple.antiunitaryConjCLM J S := by
  ext x; simp

private theorem antiunitaryConjCLM_conj_apply (J : H ≃ₗᵢ⋆[ℂ] H) (S : H →L[ℂ] H) (x : H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM J S (J x) = J (S x) := by
  simp
end AntiunitaryHelpers

section Structures
variable {𝕜 A H : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)]

/-- A **weak twisted real structure** of KO-dimension signs `(ε, ε') ∈ {-1, 1}²` on a twisted
spectral triple `T : TwistedSpectralTriple 𝕜 A H`, assuming the order-zero commutation condition
`[π(a), J π(b^*) J⁻¹] = 0` without imposing the first-order condition. -/
@[ext] structure TwistedSpectralTriple.WeakTwistedRealStructure
    (T : TwistedSpectralTriple 𝕜 A H) (ε ε' : ℤ) where
  /-- The antiunitary charge-conjugation operator `J : H ≃ₗᵢ⋆[ℂ] H`. -/
  conj : H ≃ₗᵢ⋆[ℂ] H
  /-- Sign normalization `ε² = 1`. -/
  eps_sq : ε ^ 2 = 1
  /-- Sign normalization `ε'² = 1`. -/
  epsPrime_sq : ε' ^ 2 = 1
  /-- Involution-up-to-sign `J (J x) = ε • x`. -/
  conj_conj (x : H) : conj (conj x) = ε • x
  /-- Domain invariance `J(dom D) ⊆ dom D`. -/
  conj_mem_domain (x : T.dirac.domain) : conj x ∈ T.dirac.domain
  /-- Commutation / anticommutation `D (J x) = ε' • J (D x)` on `dom D`. -/
  dirac_conj (x : T.dirac.domain) : T.dirac ⟨conj x, conj_mem_domain x⟩ = ε' • conj (T.dirac x)
  /-- Order-zero condition: `π(a)` commutes with `b° = J π(b^*) J⁻¹`. -/
  commute_rep_oppRep (a b : A) :
    Commute (T.rep a) (TauCeti.SpectralTriple.antiunitaryConjCLM conj (T.rep (star b)))

/-- A **twisted real structure** of KO-dimension signs `(ε, ε') ∈ {-1, 1}²` on a twisted spectral
triple `T : TwistedSpectralTriple 𝕜 A H`, equipping `T.WeakTwistedRealStructure ε ε'` with the
twisted first-order condition `[[D, a]_ρ, b°]_{ρ°} = 0` of Landi and Martinetti. -/
@[ext] structure TwistedSpectralTriple.TwistedRealStructure
    (T : TwistedSpectralTriple 𝕜 A H) (ε ε' : ℤ) extends T.WeakTwistedRealStructure ε ε' where
  /-- Twisted first-order condition `[D, a]_ρ b° = ρ°(b°) [D, a]_ρ`. -/
  twistedFirstOrder (a b : A) :
    T.twistedCommutator a * TauCeti.SpectralTriple.antiunitaryConjCLM conj (T.rep (star b)) =
      TauCeti.SpectralTriple.antiunitaryConjCLM conj (T.rep (star (T.twist b))) *
        T.twistedCommutator a

/-- An **even twisted real structure** of KO-dimension signs `(ε, ε', ε'') ∈ {-1, 1}³` on an even
twisted spectral triple `E : EvenTwistedSpectralTriple 𝕜 A H`. -/
@[ext] structure EvenTwistedSpectralTriple.TwistedRealStructure
    (E : EvenTwistedSpectralTriple 𝕜 A H) (ε ε' ε'' : ℤ)
    extends E.toTwistedSpectralTriple.TwistedRealStructure ε ε' where
  /-- Sign normalization `ε''² = 1`. -/
  epsDoublePrime_sq : ε'' ^ 2 = 1
  /-- Grading commutation / anticommutation `J (γ x) = ε'' • γ (J x)`. -/
  conj_grading (x : H) : conj (E.grading x) = ε'' • E.grading (conj x)
end Structures

namespace TwistedSpectralTriple
namespace WeakTwistedRealStructure
section OppositeAndSecondOrder
variable {𝕜 A H : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)]
  {T : TwistedSpectralTriple 𝕜 A H} {ε ε' : ℤ} (R : T.WeakTwistedRealStructure ε ε')

/-- Explicit inverse formula `J⁻¹ x = ε • J x` from `J² = ε I` and `ε² = 1`. -/
theorem conj_symm_apply (x : H) : R.conj.symm x = ε • R.conj x :=
  R.conj.symm_apply_eq.mpr <| by rw [map_zsmul, R.conj_conj, smul_smul, ← sq, R.eps_sq, one_smul]

/-- Involution-up-to-sign for `J⁻¹`: `J⁻¹ (J⁻¹ x) = ε • x`. -/
theorem conj_symm_conj_symm (x : H) : R.conj.symm (R.conj.symm x) = ε • x := by
  rw [R.conj_symm_apply (R.conj.symm x), R.conj.apply_symm_apply]

/-- Applying `R.conj` to `(J S J⁻¹) x` intertwines `S` with `R.conj`:
`J ((J S J⁻¹) x) = S (J x)`. -/
theorem conj_antiunitaryConjCLM_apply (S : H →L[ℂ] H) (x : H) :
    R.conj (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj S x) = S (R.conj x) := by
  rw [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, R.conj_conj, ← map_zsmul S,
    R.conj_symm_apply, smul_smul, ← sq, R.eps_sq, one_smul]

/-- Antiunitary conjugation by `R.conj` is involutive on `H →L[ℂ] H`. -/
@[simp] theorem antiunitaryConjCLM_antiunitaryConjCLM (S : H →L[ℂ] H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM R.conj
      (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj S) = S := by
  ext x
  rw [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, R.conj_antiunitaryConjCLM_apply,
    R.conj.apply_symm_apply]

/-- `J⁻¹` preserves `T.dirac.domain`. -/
theorem conj_symm_mem_domain (x : T.dirac.domain) : R.conj.symm x ∈ T.dirac.domain := by
  rw [R.conj_symm_apply, ← Int.cast_smul_eq_zsmul ℂ]
  exact T.dirac.domain.smul_mem (ε : ℂ) (R.conj_mem_domain x)

/-- `D (J⁻¹ x) = ε' • J⁻¹ (D x)` on `T.dirac.domain`. -/
theorem dirac_conj_symm (x : T.dirac.domain) :
    T.dirac ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩ = ε' • R.conj.symm (T.dirac x) := by
  rw [show (⟨R.conj.symm x, R.conj_symm_mem_domain x⟩ : T.dirac.domain) =
      (ε : ℂ) • ⟨R.conj x, R.conj_mem_domain x⟩ from
      Subtype.ext (by simp [R.conj_symm_apply, Int.cast_smul_eq_zsmul ℂ]),
    T.dirac.map_smul, R.dirac_conj x, R.conj_symm_apply, ← Int.cast_smul_eq_zsmul ℂ ε',
    ← Int.cast_smul_eq_zsmul ℂ ε, ← Int.cast_smul_eq_zsmul ℂ ε', smul_comm]

/-- The **opposite representation** `b° := J π(b^*) J⁻¹ : H →L[ℂ] H`. -/
def oppRep (b : A) : H →L[ℂ] H :=
  TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (T.rep (star b))

/-- Definitional formula for `R.oppRep b`. -/
theorem oppRep_def (b : A) :
    R.oppRep b = TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (T.rep (star b)) := by rfl

/-- Evaluation formula `R.oppRep b x = R.conj (T.rep (star b) (R.conj.symm x))`. -/
@[simp, grind =] theorem oppRep_apply (b : A) (x : H) :
    R.oppRep b x = R.conj (T.rep (star b) (R.conj.symm x)) := by rfl

/-- The **opposite twisted representation** `ρ°(b°) := (ρ(b))° = J π((ρ b)^*) J⁻¹ : H →L[ℂ] H`. -/
def oppTwistRep (b : A) : H →L[ℂ] H := R.oppRep (T.twist b)

/-- Definitional formula `R.oppTwistRep b = R.oppRep (T.twist b)`. -/
theorem oppTwistRep_def (b : A) : R.oppTwistRep b = R.oppRep (T.twist b) := by rfl

/-- Evaluation formula `R.oppTwistRep b x = R.conj (T.rep (star (T.twist b)) (R.conj.symm x))`. -/
@[simp, grind =] theorem oppTwistRep_apply (b : A) (x : H) :
    R.oppTwistRep b x = R.conj (T.rep (star (T.twist b)) (R.conj.symm x)) := by rfl

/-- Operator formula `R.oppTwistRep b = J π((ρ b)^*) J⁻¹`. -/
theorem oppTwistRep_eq_antiunitaryConjCLM (b : A) :
    R.oppTwistRep b =
      TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (T.rep (star (T.twist b))) := by rfl

/-- Order-zero commutation `Commute (T.rep a) (R.oppRep b)`. -/
theorem commute_rep_oppRep' (a b : A) : Commute (T.rep a) (R.oppRep b) := by
  rw [oppRep_def]; exact R.commute_rep_oppRep a b

/-- Order-zero commutation `Commute (T.rep a) (R.oppTwistRep b)`. -/
theorem commute_rep_oppTwistRep (a b : A) : Commute (T.rep a) (R.oppTwistRep b) := by
  rw [oppTwistRep_def]; exact R.commute_rep_oppRep' a (T.twist b)

/-- The opposite representation sends `0` to `0`. -/
@[simp] theorem oppRep_zero {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [StarAddMonoid A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') : R'.oppRep 0 = 0 := by
  rw [oppRep_def, star_zero, map_zero, antiunitaryConjCLM_zero]

/-- Additivity of the opposite representation `R'.oppRep`. -/
@[simp] theorem oppRep_add {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [StarAddMonoid A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (a b : A') :
    R'.oppRep (a + b) = R'.oppRep a + R'.oppRep b := by
  rw [oppRep_def, star_add, map_add, antiunitaryConjCLM_add, ← oppRep_def, ← oppRep_def]

/-- Negation rule for `R'.oppRep`. -/
@[simp] theorem oppRep_neg {A' : Type*} [NonUnitalNonAssocRing A'] [Module 𝕜 A']
    [StarAddMonoid A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (b : A') :
    R'.oppRep (-b) = -R'.oppRep b := by
  rw [oppRep_def, star_neg, map_neg, antiunitaryConjCLM_neg, ← oppRep_def]

/-- Subtraction rule for `R'.oppRep`. -/
@[simp] theorem oppRep_sub {A' : Type*} [NonUnitalNonAssocRing A'] [Module 𝕜 A']
    [StarAddMonoid A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (a b : A') :
    R'.oppRep (a - b) = R'.oppRep a - R'.oppRep b := by
  rw [sub_eq_add_neg, oppRep_add, oppRep_neg, sub_eq_add_neg]

/-- Anti-multiplicativity of `R'.oppRep`: `(a * b)° = b° * a°`. -/
@[simp] theorem oppRep_mul {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A'] [StarRing A']
    {T' : TwistedSpectralTriple 𝕜 A' H} (R' : T'.WeakTwistedRealStructure ε ε') (a b : A') :
    R'.oppRep (a * b) = R'.oppRep b * R'.oppRep a := by
  rw [oppRep_def, star_mul, map_mul, TauCeti.SpectralTriple.antiunitaryConjCLM_mul, ← oppRep_def,
    ← oppRep_def]

/-- Under an involutive star on `A'`, `(star b)° = J π(b) J⁻¹`. -/
theorem oppRep_star_eq {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (b : A') :
    R'.oppRep (star b) = TauCeti.SpectralTriple.antiunitaryConjCLM R'.conj (T'.rep b) := by
  rw [oppRep_def, star_star]

/-- The opposite representation commutes with `star`: `(star b)° = star (b°)`. -/
@[simp] theorem oppRep_star {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (b : A') :
    R'.oppRep (star b) = star (R'.oppRep b) := by
  rw [oppRep_def, oppRep_def, TauCeti.SpectralTriple.star_antiunitaryConjCLM, ← map_star,
    star_star]

/-- When `T'.rep 1 = 1`, the opposite representation sends `1` to `1`. -/
theorem oppRep_one {A' : Type*} [NonAssocSemiring A'] [Module 𝕜 A'] [StarRing A']
    {T' : TwistedSpectralTriple 𝕜 A' H} (R' : T'.WeakTwistedRealStructure ε ε')
    (h1 : T'.rep 1 = 1) : R'.oppRep 1 = 1 := by
  rw [oppRep_def, star_one, h1, antiunitaryConjCLM_one]

/-- The opposite twisted representation sends `0` to `0`. -/
@[simp] theorem oppTwistRep_zero {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [StarAddMonoid A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') : R'.oppTwistRep 0 = 0 := by
  rw [oppTwistRep_def, map_zero, oppRep_zero]

/-- Additivity of `R'.oppTwistRep`. -/
@[simp] theorem oppTwistRep_add {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [StarAddMonoid A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (a b : A') :
    R'.oppTwistRep (a + b) = R'.oppTwistRep a + R'.oppTwistRep b := by
  rw [oppTwistRep_def, map_add, oppRep_add, ← oppTwistRep_def, ← oppTwistRep_def]

/-- Negation rule for `R'.oppTwistRep`. -/
@[simp] theorem oppTwistRep_neg {A' : Type*} [NonUnitalNonAssocRing A'] [Module 𝕜 A']
    [StarAddMonoid A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (b : A') :
    R'.oppTwistRep (-b) = -R'.oppTwistRep b := by
  rw [oppTwistRep_def, map_neg, oppRep_neg, ← oppTwistRep_def]

/-- Subtraction rule for `R'.oppTwistRep`. -/
@[simp] theorem oppTwistRep_sub {A' : Type*} [NonUnitalNonAssocRing A'] [Module 𝕜 A']
    [StarAddMonoid A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (a b : A') :
    R'.oppTwistRep (a - b) = R'.oppTwistRep a - R'.oppTwistRep b := by
  rw [sub_eq_add_neg, oppTwistRep_add, oppTwistRep_neg, sub_eq_add_neg]

/-- Anti-multiplicativity of `R'.oppTwistRep`: `ρ°((a * b)°) = ρ°(b°) * ρ°(a°)`. -/
@[simp] theorem oppTwistRep_mul {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [StarRing A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (a b : A') :
    R'.oppTwistRep (a * b) = R'.oppTwistRep b * R'.oppTwistRep a := by
  rw [oppTwistRep_def, map_mul, oppRep_mul, ← oppTwistRep_def, ← oppTwistRep_def]

/-- Under an involutive star on `A'`, `R'.oppTwistRep (star b) = J π(ρ b) J⁻¹`. -/
theorem oppTwistRep_star_eq {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (b : A') :
    R'.oppTwistRep (star b) =
      TauCeti.SpectralTriple.antiunitaryConjCLM R'.conj (T'.rep (T'.twist b)) := by
  rw [oppTwistRep_def, map_star, oppRep_star_eq]

/-- `R'.oppTwistRep` commutes with `star`. -/
@[simp] theorem oppTwistRep_star {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (b : A') :
    R'.oppTwistRep (star b) = star (R'.oppTwistRep b) := by
  rw [oppTwistRep_def, map_star, oppRep_star, ← oppTwistRep_def]

/-- When `T'.rep 1 = 1`, `R'.oppTwistRep 1 = 1`. -/
theorem oppTwistRep_one {A' : Type*} [NonAssocSemiring A'] [Module 𝕜 A'] [StarRing A']
    {T' : TwistedSpectralTriple 𝕜 A' H} (R' : T'.WeakTwistedRealStructure ε ε')
    (h1 : T'.rep 1 = 1) : R'.oppTwistRep 1 = 1 := by
  rw [oppTwistRep_def, map_one, R'.oppRep_one h1]

/-- Every opposite-algebra operator `R.oppRep b` preserves `T.dirac.domain`. -/
theorem oppRep_mem_domain (b : A) (x : T.dirac.domain) : R.oppRep b x ∈ T.dirac.domain := by
  rw [oppRep_apply]
  exact R.conj_mem_domain ⟨T.rep (star b) (R.conj.symm x),
    T.rep_mem_domain (star b) ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩⟩

private theorem dirac_oppRep_sub (b : A)
    (hdom : ∀ x : T.dirac.domain, R.oppRep b x ∈ T.dirac.domain) (x : T.dirac.domain) :
    T.dirac ⟨R.oppRep b x, hdom x⟩ - R.oppTwistRep b (T.dirac x) =
      (ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R.conj
        (T.twistedCommutator (star b))) x := by
  set y : T.dirac.domain := ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩
  have hds : R.conj.symm (T.dirac x) = ε' • T.dirac y := by
    have hm := congrArg (fun v : H ↦ ε' • v) (R.dirac_conj_symm x)
    rw [smul_smul, ← sq, R.epsPrime_sq, one_smul] at hm
    exact hm.symm
  have h1 := R.dirac_conj ⟨T.rep (star b) y, T.rep_mem_domain (star b) y⟩
  have hsub : (⟨R.oppRep b x, hdom x⟩ : T.dirac.domain) =
      ⟨R.conj (T.rep (star b) y), R.conj_mem_domain ⟨T.rep (star b) y, T.rep_mem_domain _ y⟩⟩ :=
    Subtype.ext (R.oppRep_apply b x)
  rw [hsub, h1, oppTwistRep_apply, ← map_star T.twist b, hds, map_zsmul, map_zsmul, ← smul_sub,
    ← map_sub, ← T.apply_twistedCommutator_domain (star b) y]
  rfl

/-- Every opposite-algebra pair `(R.oppRep b, R.oppTwistRep b)` is twisted `T.dirac`-Lipschitz. -/
theorem isTwistedOperatorLipschitz_oppRep (b : A) :
    T.dirac.IsTwistedOperatorLipschitz (R.oppRep b) (R.oppTwistRep b) := by
  set K : H →L[ℂ] H :=
    ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (T.twistedCommutator (star b))
  exact LinearPMap.isTwistedOperatorLipschitz_iff.mpr ⟨R.oppRep_mem_domain b, ‖K‖, norm_nonneg _,
    fun x ↦ R.dirac_oppRep_sub b (R.oppRep_mem_domain b) x ▸ K.le_opNorm x⟩

/-- Exact twisted commutator formula `[D, b°]_{ρ°(b°)} = ε' • J [D, b^*]_ρ J⁻¹`. -/
theorem twistedCommutatorCLM_oppRep (b : A)
    (h : T.dirac.IsTwistedOperatorLipschitz (R.oppRep b) (R.oppTwistRep b)) :
    T.dirac.twistedCommutatorCLM T.dense_domain h =
      ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (T.twistedCommutator (star b)) :=
  T.dirac.twistedCommutatorCLM_unique T.dense_domain h fun x ↦
    (R.dirac_oppRep_sub b h.map_mem_domain x).symm

/-- Operator-norm identity `‖[D, b°]_{ρ°(b°)}‖ = ‖[D, b^*]_ρ‖`. -/
@[simp] theorem norm_twistedCommutatorCLM_oppRep (b : A)
    (h : T.dirac.IsTwistedOperatorLipschitz (R.oppRep b) (R.oppTwistRep b)) :
    ‖T.dirac.twistedCommutatorCLM T.dense_domain h‖ = ‖T.twistedCommutator (star b)‖ := by
  have heps : ‖(ε' : ℂ)‖ = 1 := by
    have hsq : |(ε' : ℝ)| ^ 2 = 1 ^ 2 := by rw [sq_abs, one_pow]; exact_mod_cast R.epsPrime_sq
    simpa [Complex.norm_intCast] using (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
  rw [R.twistedCommutatorCLM_oppRep b h, ← Int.cast_smul_eq_zsmul ℂ, norm_smul, heps, one_mul,
    TauCeti.SpectralTriple.norm_antiunitaryConjCLM]

/-- **Symmetric first-order commutator identity** (purely from order-zero commutation and the
twisted Leibniz rule):
`[D, a]_ρ b° - ρ°(b°) [D, a]_ρ = [D, b°]_{ρ°(b°)} π(a) - π(ρ a) [D, b°]_{ρ°(b°)}`. -/
theorem twistedCommutator_mul_oppRep_sub (a b : A)
    (hb : T.dirac.IsTwistedOperatorLipschitz (R.oppRep b) (R.oppTwistRep b)) :
    T.twistedCommutator a * R.oppRep b - R.oppTwistRep b * T.twistedCommutator a =
      T.dirac.twistedCommutatorCLM T.dense_domain hb * T.rep a -
        T.rep (T.twist a) * T.dirac.twistedCommutatorCLM T.dense_domain hb := by
  have ha := T.isTwistedOperatorLipschitz_rep a
  have hcongr := LinearPMap.twistedCommutatorCLM_congr T.dense_domain (ha.mul hb) (hb.mul ha)
    (R.commute_rep_oppRep' a b) (R.commute_rep_oppTwistRep (T.twist a) b)
  rw [T.dirac.twistedCommutatorCLM_mul T.dense_domain ha hb (ha.mul hb),
    T.dirac.twistedCommutatorCLM_mul T.dense_domain hb ha (hb.mul ha),
    ← T.twistedCommutator_def a] at hcongr
  calc T.twistedCommutator a * R.oppRep b - R.oppTwistRep b * T.twistedCommutator a
      = (T.twistedCommutator a * R.oppRep b +
          T.rep (T.twist a) * T.dirac.twistedCommutatorCLM T.dense_domain hb) -
        (T.rep (T.twist a) * T.dirac.twistedCommutatorCLM T.dense_domain hb +
          R.oppTwistRep b * T.twistedCommutator a) := by abel
    _ = (T.dirac.twistedCommutatorCLM T.dense_domain hb * T.rep a +
          R.oppTwistRep b * T.twistedCommutator a) -
        (T.rep (T.twist a) * T.dirac.twistedCommutatorCLM T.dense_domain hb +
          R.oppTwistRep b * T.twistedCommutator a) := by rw [hcongr]
    _ = T.dirac.twistedCommutatorCLM T.dense_domain hb * T.rep a -
          T.rep (T.twist a) * T.dirac.twistedCommutatorCLM T.dense_domain hb := by abel

/-- Equivalence of the twisted first-order relation for `(a, b)` with its symmetric partner. -/
theorem twistedCommutator_mul_oppRep_eq_iff (a b : A)
    (hb : T.dirac.IsTwistedOperatorLipschitz (R.oppRep b) (R.oppTwistRep b)) :
    T.twistedCommutator a * R.oppRep b = R.oppTwistRep b * T.twistedCommutator a ↔
      T.dirac.twistedCommutatorCLM T.dense_domain hb * T.rep a =
        T.rep (T.twist a) * T.dirac.twistedCommutatorCLM T.dense_domain hb := by
  rw [← sub_eq_zero, R.twistedCommutator_mul_oppRep_sub a b hb, sub_eq_zero]

/-- The **adjoint gauge operator** `Ad(u) := π(u) (u^*)° : H →L[ℂ] H` (`π(u) J π(u) J⁻¹` when `⋆`
is involutive). -/
def adUnitary (u : A) : H →L[ℂ] H := T.rep u * R.oppRep (star u)

/-- Definitional formula `R.adUnitary u = T.rep u * R.oppRep (star u)`. -/
theorem adUnitary_def (u : A) : R.adUnitary u = T.rep u * R.oppRep (star u) := by rfl

/-- Evaluation formula `R.adUnitary u x = T.rep u (R.oppRep (star u) x)`. -/
@[simp, grind =] theorem adUnitary_apply (u : A) (x : H) :
    R.adUnitary u x = T.rep u (R.oppRep (star u) x) := by rfl

/-- Commuted factorization `R.adUnitary u = R.oppRep (star u) * T.rep u`. -/
theorem adUnitary_eq_oppRep_mul_rep (u : A) : R.adUnitary u = R.oppRep (star u) * T.rep u := by
  rw [adUnitary_def]; exact R.commute_rep_oppRep' u (star u)

/-- The **twisted adjoint gauge operator** `Ad(ρ u) := R.adUnitary (T.twist u) : H →L[ℂ] H`. -/
def twistAdUnitary (u : A) : H →L[ℂ] H := R.adUnitary (T.twist u)

/-- Definitional formula `R.twistAdUnitary u = R.adUnitary (T.twist u)`. -/
theorem twistAdUnitary_def (u : A) : R.twistAdUnitary u = R.adUnitary (T.twist u) := by rfl

/-- Evaluation formula
`R.twistAdUnitary u x = T.rep (T.twist u) (R.oppRep (star (T.twist u)) x)`. -/
@[simp, grind =] theorem twistAdUnitary_apply (u : A) (x : H) :
    R.twistAdUnitary u x = T.rep (T.twist u) (R.oppRep (star (T.twist u)) x) := by rfl

/-- Factorization `R.twistAdUnitary u = T.rep (T.twist u) * R.oppTwistRep (star u)`. -/
theorem twistAdUnitary_eq_rep_mul_oppTwistRep (u : A) :
    R.twistAdUnitary u = T.rep (T.twist u) * R.oppTwistRep (star u) := by
  rw [twistAdUnitary_def, adUnitary_def, ← map_star T.twist u, ← oppTwistRep_def]

/-- Every adjoint gauge operator `R.adUnitary u` preserves `T.dirac.domain`. -/
theorem adUnitary_mem_domain (u : A) (x : T.dirac.domain) :
    R.adUnitary u x ∈ T.dirac.domain := by
  rw [adUnitary_apply]
  exact T.rep_mem_domain u ⟨R.oppRep (star u) x, R.oppRep_mem_domain (star u) x⟩

/-- `R.adUnitary u` commutes with `R.conj` when `⋆` is involutive on `A'`. -/
theorem conj_adUnitary_apply {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (u : A') (x : H) :
    R'.conj (R'.adUnitary u x) = R'.adUnitary u (R'.conj x) := by
  have hcomm : T'.rep u (R'.oppRep (star u) x) = R'.oppRep (star u) (T'.rep u x) := by
    have h := congrArg (fun L : H →L[ℂ] H ↦ L x) (R'.adUnitary_eq_oppRep_mul_rep u)
    simpa [adUnitary_apply, mul_apply_eq_comp] using h
  rw [adUnitary_apply, hcomm, R'.oppRep_star_eq, R'.conj_antiunitaryConjCLM_apply,
    adUnitary_apply, R'.oppRep_star_eq, antiunitaryConjCLM_conj_apply]

/-- `R'.twistAdUnitary u` commutes with `R'.conj` when `⋆` is involutive on `A'`. -/
theorem conj_twistAdUnitary_apply {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (u : A') (x : H) :
    R'.conj (R'.twistAdUnitary u x) = R'.twistAdUnitary u (R'.conj x) := by
  rw [twistAdUnitary_def]
  exact R'.conj_adUnitary_apply (T'.twist u) x

/-- Hilbert-space adjoint rule `star (R'.adUnitary u) = R'.adUnitary (star u)`. -/
@[simp] theorem star_adUnitary {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (u : A') :
    star (R'.adUnitary u) = R'.adUnitary (star u) := by
  calc star (R'.adUnitary u)
      = star (R'.oppRep (star u)) * star (T'.rep u) := by rw [adUnitary_def, star_mul]
    _ = R'.oppRep (star (star u)) * T'.rep (star u) := by
          rw [← R'.oppRep_star (star u), map_star]
    _ = R'.adUnitary (star u) := (R'.adUnitary_eq_oppRep_mul_rep (star u)).symm

/-- Hilbert-space adjoint rule `star (R'.twistAdUnitary u) = R'.twistAdUnitary (star u)`. -/
@[simp] theorem star_twistAdUnitary {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') (u : A') :
    star (R'.twistAdUnitary u) = R'.twistAdUnitary (star u) := by
  rw [twistAdUnitary_def, R'.star_adUnitary, ← map_star T'.twist u, ← twistAdUnitary_def]

/-- Right inverse identity `R'.adUnitary u * R'.adUnitary (star u) = 1` when
`T'.rep u * T'.rep (star u) = 1`. -/
theorem adUnitary_mul_star {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') {u : A'} (hu1 : T'.rep u * T'.rep (star u) = 1) :
    R'.adUnitary u * R'.adUnitary (star u) = 1 := by
  have hopp : R'.oppRep (star u) * R'.oppRep u = 1 := by
    rw [R'.oppRep_star_eq, oppRep_def, ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul, hu1,
      antiunitaryConjCLM_one]
  calc R'.adUnitary u * R'.adUnitary (star u)
      = T'.rep u * (R'.oppRep (star u) * T'.rep (star u)) * R'.oppRep (star (star u)) := by
          simp only [adUnitary_def, mul_assoc]
    _ = (T'.rep u * T'.rep (star u)) * (R'.oppRep (star u) * R'.oppRep u) := by
          rw [(R'.commute_rep_oppRep' (star u) (star u)).symm, star_star]; simp only [mul_assoc]
    _ = 1 := by rw [hu1, hopp, one_mul]

/-- Left inverse identity `R'.adUnitary (star u) * R'.adUnitary u = 1` when
`T'.rep (star u) * T'.rep u = 1`. -/
theorem star_mul_adUnitary {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') {u : A'} (hu2 : T'.rep (star u) * T'.rep u = 1) :
    R'.adUnitary (star u) * R'.adUnitary u = 1 := by
  have h := R'.adUnitary_mul_star (u := star u) (by rwa [star_star])
  rwa [star_star] at h

/-- Right inverse identity `R'.twistAdUnitary u * R'.twistAdUnitary (star u) = 1` when
`T'.rep (T'.twist u) * T'.rep (T'.twist (star u)) = 1`. -/
theorem twistAdUnitary_mul_star {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') {u : A'}
    (hρu1 : T'.rep (T'.twist u) * T'.rep (T'.twist (star u)) = 1) :
    R'.twistAdUnitary u * R'.twistAdUnitary (star u) = 1 := by
  rw [twistAdUnitary_def, twistAdUnitary_def, map_star]
  exact R'.adUnitary_mul_star (by rwa [← map_star T'.twist u])

/-- Left inverse identity `R'.twistAdUnitary (star u) * R'.twistAdUnitary u = 1` when
`T'.rep (T'.twist (star u)) * T'.rep (T'.twist u) = 1`. -/
theorem star_mul_twistAdUnitary {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module 𝕜 A']
    [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') {u : A'}
    (hρu2 : T'.rep (T'.twist (star u)) * T'.rep (T'.twist u) = 1) :
    R'.twistAdUnitary (star u) * R'.twistAdUnitary u = 1 := by
  rw [twistAdUnitary_def, twistAdUnitary_def, map_star]
  exact R'.star_mul_adUnitary (by rwa [← map_star T'.twist u])

/-- The **inner-fluctuation potential** `Aρ + ε' J Aρ J⁻¹ : H →L[ℂ] H` associated with `Aρ`. -/
def fluctuatePotential (Aρ : H →L[ℂ] H) : H →L[ℂ] H :=
  Aρ + ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ

/-- Definitional formula `R.fluctuatePotential Aρ = Aρ + ε' • J Aρ J⁻¹`. -/
theorem fluctuatePotential_def (Aρ : H →L[ℂ] H) :
    R.fluctuatePotential Aρ =
      Aρ + ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ := by rfl

/-- Pointwise evaluation of `R.fluctuatePotential Aρ`. -/
@[simp, grind =] theorem fluctuatePotential_apply (Aρ : H →L[ℂ] H) (x : H) :
    R.fluctuatePotential Aρ x =
      Aρ x + ε' • R.conj (Aρ (R.conj.symm x)) := by rfl

/-- `R.fluctuatePotential` vanishes at `0`. -/
@[simp] theorem fluctuatePotential_zero : R.fluctuatePotential 0 = 0 := by
  rw [fluctuatePotential_def, antiunitaryConjCLM_zero, smul_zero, add_zero]

/-- Additivity of `R.fluctuatePotential`. -/
@[simp] theorem fluctuatePotential_add (A₁ A₂ : H →L[ℂ] H) :
    R.fluctuatePotential (A₁ + A₂) = R.fluctuatePotential A₁ + R.fluctuatePotential A₂ := by
  rw [fluctuatePotential_def, fluctuatePotential_def, fluctuatePotential_def,
    antiunitaryConjCLM_add, smul_add]
  abel

/-- `R.fluctuatePotential` commutes with the Hilbert-space adjoint `star`. -/
@[simp] theorem star_fluctuatePotential (Aρ : H →L[ℂ] H) :
    star (R.fluctuatePotential Aρ) = R.fluctuatePotential (star Aρ) := by
  rw [fluctuatePotential_def, fluctuatePotential_def, star_add, ← Int.cast_smul_eq_zsmul ℂ,
    star_smul, Complex.star_def, map_intCast, Int.cast_smul_eq_zsmul ℂ,
    TauCeti.SpectralTriple.star_antiunitaryConjCLM]

/-- Self-adjointness of `Aρ` is preserved by `R.fluctuatePotential`. -/
theorem isSelfAdjoint_fluctuatePotential {Aρ : H →L[ℂ] H} (hA : IsSelfAdjoint Aρ) :
    IsSelfAdjoint (R.fluctuatePotential Aρ) := by
  rw [IsSelfAdjoint, R.star_fluctuatePotential, hA.star_eq]

/-- Charge-conjugation equivariance
`J (fluctuatePotential Aρ x) = ε' • fluctuatePotential Aρ (J x)`. -/
theorem conj_fluctuatePotential_apply (Aρ : H →L[ℂ] H) (x : H) :
    R.conj (R.fluctuatePotential Aρ x) = ε' • R.fluctuatePotential Aρ (R.conj x) := by
  calc R.conj (R.fluctuatePotential Aρ x)
      = R.conj (Aρ x) + ε' • R.conj (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ x) := by
          rw [fluctuatePotential_def, _root_.add_apply, _root_.smul_apply, map_add, map_zsmul]
    _ = TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ (R.conj x) + ε' • Aρ (R.conj x) := by
          rw [R.conj_antiunitaryConjCLM_apply, antiunitaryConjCLM_conj_apply]
    _ = ε' • Aρ (R.conj x) +
          (ε' ^ 2) • TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ (R.conj x) := by
          rw [R.epsPrime_sq, one_smul, add_comm]
    _ = ε' • R.fluctuatePotential Aρ (R.conj x) := by
          rw [sq, ← smul_smul, ← smul_add, fluctuatePotential_def, _root_.add_apply,
            _root_.smul_apply]

/-- The **inner-fluctuated twisted spectral triple** `(A, H, D + Aρ + ε' J Aρ J⁻¹, ρ)` associated
with a self-adjoint operator `Aρ : H →L[ℂ] H`. -/
@[expose] def fluctuateDirac (Aρ : H →L[ℂ] H) (hA : IsSelfAdjoint Aρ) :
    TwistedSpectralTriple 𝕜 A H :=
  T.perturb (R.fluctuatePotential Aρ) (R.isSelfAdjoint_fluctuatePotential hA)

/-- Definitional unfolding of `R.fluctuateDirac Aρ hA` via `T.perturb`. -/
theorem fluctuateDirac_def (Aρ : H →L[ℂ] H) (hA : IsSelfAdjoint Aρ) :
    R.fluctuateDirac Aρ hA =
      T.perturb (R.fluctuatePotential Aρ) (R.isSelfAdjoint_fluctuatePotential hA) := rfl

/-- The representation of `R.fluctuateDirac Aρ hA` is `T.rep`. -/
@[simp, grind =] theorem fluctuateDirac_rep (Aρ : H →L[ℂ] H) (hA : IsSelfAdjoint Aρ) :
    (R.fluctuateDirac Aρ hA).rep = T.rep := rfl

/-- The twist of `R.fluctuateDirac Aρ hA` is `T.twist`. -/
@[simp, grind =] theorem fluctuateDirac_twist (Aρ : H →L[ℂ] H) (hA : IsSelfAdjoint Aρ) :
    (R.fluctuateDirac Aρ hA).twist = T.twist := rfl

/-- The Dirac operator of `R.fluctuateDirac Aρ hA` is `(R.fluctuatePotential Aρ) +ᵥ T.dirac`. -/
@[simp, grind =] theorem fluctuateDirac_dirac (Aρ : H →L[ℂ] H) (hA : IsSelfAdjoint Aρ) :
    (R.fluctuateDirac Aρ hA).dirac = (R.fluctuatePotential Aρ : H →ₗ[ℂ] H) +ᵥ T.dirac := rfl

/-- Inner fluctuation preserves compactness of a twisted spectral triple. -/
theorem isCompact_fluctuateDirac (hT : T.IsCompact) (Aρ : H →L[ℂ] H) (hA : IsSelfAdjoint Aρ) :
    (R.fluctuateDirac Aρ hA).IsCompact :=
  hT.perturb (R.fluctuatePotential Aρ) (R.isSelfAdjoint_fluctuatePotential hA)

/-- Every self-adjoint inner fluctuation `R.fluctuateDirac Aρ hA` preserves the weak twisted real
structure `(J, ε, ε')`. -/
@[expose] def fluctuateWeakRealStructure (Aρ : H →L[ℂ] H) (hA : IsSelfAdjoint Aρ) :
    (R.fluctuateDirac Aρ hA).WeakTwistedRealStructure ε ε' where
  conj := R.conj
  eps_sq := R.eps_sq
  epsPrime_sq := R.epsPrime_sq
  conj_conj := R.conj_conj
  conj_mem_domain x := R.conj_mem_domain x
  dirac_conj := fun ⟨x, hx⟩ ↦ by
    let y : T.dirac.domain := ⟨x, hx⟩
    change ((R.fluctuatePotential Aρ : H →ₗ[ℂ] H) +ᵥ T.dirac) ⟨R.conj y, R.conj_mem_domain y⟩ =
      ε' • R.conj (((R.fluctuatePotential Aρ : H →ₗ[ℂ] H) +ᵥ T.dirac) y)
    rw [LinearPMap.vadd_apply (R.fluctuatePotential Aρ : H →ₗ[ℂ] H) T.dirac
        ⟨R.conj y, R.conj_mem_domain y⟩,
      LinearPMap.vadd_apply (R.fluctuatePotential Aρ : H →ₗ[ℂ] H) T.dirac y,
      R.dirac_conj y, map_add, smul_add, ContinuousLinearMap.coe_coe,
      R.conj_fluctuatePotential_apply, smul_smul, ← sq, R.epsPrime_sq, one_smul]
  commute_rep_oppRep := R.commute_rep_oppRep

/-- Charge conjugation of `R.fluctuateWeakRealStructure Aρ hA` is `R.conj`. -/
@[simp, grind =] theorem fluctuateWeakRealStructure_conj (Aρ : H →L[ℂ] H)
    (hA : IsSelfAdjoint Aρ) : (R.fluctuateWeakRealStructure Aρ hA).conj = R.conj := rfl

/-- **Second-order gauge fluctuation potential** measuring the failure of the twisted first-order
condition under pure-gauge conjugation `Ad(ρ u) D Ad(u^*)`:
`π(ρ u) (ρ°((u^*)°) [D, u^*]_ρ u° - [D, u^*]_ρ)`. -/
def secondOrderPotential (u : A) : H →L[ℂ] H :=
  T.rep (T.twist u) *
    (R.oppTwistRep (star u) * T.twistedCommutator (star u) * R.oppRep u -
      T.twistedCommutator (star u))

/-- Definitional formula for `R.secondOrderPotential u`. -/
theorem secondOrderPotential_def (u : A) :
    R.secondOrderPotential u =
      T.rep (T.twist u) *
        (R.oppTwistRep (star u) * T.twistedCommutator (star u) * R.oppRep u -
          T.twistedCommutator (star u)) := by rfl

/-- Pointwise evaluation of `R.secondOrderPotential u`. -/
@[simp, grind =] theorem secondOrderPotential_apply (u : A) (x : H) :
    R.secondOrderPotential u x =
      T.rep (T.twist u)
        (R.oppTwistRep (star u) (T.twistedCommutator (star u) (R.oppRep u x)) -
          T.twistedCommutator (star u) x) := by rfl

/-- When `T'.rep u * T'.rep (star u) = 1`, `R'.secondOrderPotential u` factors directly through
the twisted first-order commutator `[D, u^*]_ρ (u^*)° - ρ°((u^*)°) [D, u^*]_ρ`. -/
theorem secondOrderPotential_eq_neg_commutator {A' : Type*} [NonUnitalNonAssocSemiring A']
    [Module 𝕜 A'] [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') {u : A'} (hu : T'.rep u * T'.rep (star u) = 1) :
    R'.secondOrderPotential u =
      -(T'.rep (T'.twist u) *
        (T'.twistedCommutator (star u) * R'.oppRep (star u) -
          R'.oppTwistRep (star u) * T'.twistedCommutator (star u)) * R'.oppRep u) := by
  have hopp : R'.oppRep (star u) * R'.oppRep u = 1 := by
    rw [R'.oppRep_star_eq, oppRep_def, ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul, hu,
      antiunitaryConjCLM_one]
  calc R'.secondOrderPotential u
      = T'.rep (T'.twist u) *
          (R'.oppTwistRep (star u) * T'.twistedCommutator (star u) * R'.oppRep u -
            T'.twistedCommutator (star u) * (R'.oppRep (star u) * R'.oppRep u)) := by
          rw [secondOrderPotential_def, hopp, mul_one]
    _ = -(T'.rep (T'.twist u) *
          (T'.twistedCommutator (star u) * R'.oppRep (star u) -
            R'.oppTwistRep (star u) * T'.twistedCommutator (star u)) * R'.oppRep u) := by
          simp only [mul_sub, sub_mul, mul_assoc, neg_sub]

/-- **Second-order pure-gauge fluctuation formula** without the first-order condition: when
`T'.rep (T'.twist u) * T'.rep (T'.twist (star u)) = 1`, `Ad(ρ u) (D (Ad(u^*) x))` equals
`D x + fluctuatePotential (π(ρ u) [D, u^*]_ρ) x + secondOrderPotential u x`. -/
theorem twistAdUnitary_dirac_adUnitary_star {A' : Type*} [NonUnitalNonAssocSemiring A']
    [Module 𝕜 A'] [InvolutiveStar A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R' : T'.WeakTwistedRealStructure ε ε') {u : A'}
    (hρu : T'.rep (T'.twist u) * T'.rep (T'.twist (star u)) = 1) (x : T'.dirac.domain) :
    R'.twistAdUnitary u
        (T'.dirac ⟨R'.adUnitary (star u) x, R'.adUnitary_mem_domain (star u) x⟩) =
      T'.dirac x + R'.fluctuatePotential (T'.rep (T'.twist u) * T'.twistedCommutator (star u)) x +
        R'.secondOrderPotential u x := by
  have hopp_lip := R'.isTwistedOperatorLipschitz_oppRep u
  set y : T'.dirac.domain := ⟨R'.oppRep u x, R'.oppRep_mem_domain u x⟩
  have had_eq : (⟨R'.adUnitary (star u) x, R'.adUnitary_mem_domain (star u) x⟩ :
      T'.dirac.domain) = ⟨T'.rep (star u) y, T'.rep_mem_domain (star u) y⟩ :=
    Subtype.ext (by simp [y, adUnitary_apply])
  have hD1 : T'.dirac ⟨T'.rep (star u) y, T'.rep_mem_domain (star u) y⟩ =
      T'.rep (T'.twist (star u)) (T'.dirac y) + T'.twistedCommutator (star u) y :=
    eq_add_of_sub_eq' (T'.apply_twistedCommutator_domain (star u) y).symm
  have hD2 : T'.dirac y = R'.oppTwistRep u (T'.dirac x) +
      (ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R'.conj
        (T'.twistedCommutator (star u))) x := by
    have hc := T'.dirac.twistedCommutatorCLM_apply_coe T'.dense_domain hopp_lip x
    rw [R'.twistedCommutatorCLM_oppRep u hopp_lip] at hc
    exact eq_add_of_sub_eq' hc.symm
  have hopp_id : R'.oppTwistRep (star u) * R'.oppTwistRep u = 1 := by
    rw [R'.oppTwistRep_star_eq, oppTwistRep_eq_antiunitaryConjCLM, ← map_star T'.twist u,
      ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul, hρu, antiunitaryConjCLM_one]
  have hterm1 : R'.twistAdUnitary u (T'.rep (T'.twist (star u)) (R'.oppTwistRep u (T'.dirac x))) =
      T'.dirac x := by
    change (R'.twistAdUnitary u * T'.rep (T'.twist (star u)) * R'.oppTwistRep u) (T'.dirac x) =
      T'.dirac x
    rw [R'.twistAdUnitary_eq_rep_mul_oppTwistRep, mul_assoc (T'.rep (T'.twist u)),
      (R'.commute_rep_oppTwistRep (T'.twist (star u)) (star u)).symm, ← mul_assoc, hρu, one_mul,
      hopp_id, one_apply_eq_self]
  have hterm2 : R'.twistAdUnitary u (T'.rep (T'.twist (star u))
        ((ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R'.conj
          (T'.twistedCommutator (star u))) x)) =
      (ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R'.conj
        (T'.rep (T'.twist u) * T'.twistedCommutator (star u))) x := by
    change (R'.twistAdUnitary u * T'.rep (T'.twist (star u)) *
        (ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R'.conj
          (T'.twistedCommutator (star u)))) x = _
    rw [R'.twistAdUnitary_eq_rep_mul_oppTwistRep, mul_assoc (T'.rep (T'.twist u)),
      (R'.commute_rep_oppTwistRep (T'.twist (star u)) (star u)).symm, ← mul_assoc, hρu, one_mul,
      mul_smul_comm, R'.oppTwistRep_star_eq, ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul]
  rw [had_eq, hD1, map_add, hD2, map_add, map_add, hterm1, hterm2]
  have hterm3 : R'.twistAdUnitary u (T'.twistedCommutator (star u) y) =
      (T'.rep (T'.twist u) * T'.twistedCommutator (star u)) x + R'.secondOrderPotential u x := by
    have htw := congrArg (fun L : H →L[ℂ] H ↦ L (T'.twistedCommutator (star u) y))
      (R'.twistAdUnitary_eq_rep_mul_oppTwistRep u)
    rw [htw, secondOrderPotential_apply]
    simp only [y, mul_apply_eq_comp, map_sub]
    abel
  rw [hterm3, fluctuatePotential_def, _root_.add_apply]
  abel

/-- Unital specialization of `twistAdUnitary_dirac_adUnitary_star` for `u * star u = 1`. -/
theorem twistAdUnitary_dirac_adUnitary_star_of_unitary {A' : Type*} [Semiring A'] [Module 𝕜 A']
    [StarRing A'] {T' : TwistedSpectralTriple 𝕜 A' H} (R' : T'.WeakTwistedRealStructure ε ε')
    (h1 : T'.rep 1 = 1) {u : A'} (hu : u * star u = 1) (x : T'.dirac.domain) :
    R'.twistAdUnitary u
        (T'.dirac ⟨R'.adUnitary (star u) x, R'.adUnitary_mem_domain (star u) x⟩) =
      T'.dirac x + R'.fluctuatePotential (T'.rep (T'.twist u) * T'.twistedCommutator (star u)) x +
        R'.secondOrderPotential u x := by
  refine R'.twistAdUnitary_dirac_adUnitary_star ?_ x
  rw [← map_mul T'.rep, ← map_mul T'.twist, hu, map_one, h1]
end OppositeAndSecondOrder
end WeakTwistedRealStructure

namespace TwistedRealStructure
section FirstOrderAndGauge
variable {𝕜 H : Type*} [CommSemiring 𝕜] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)] {ε ε' : ℤ}

/-- Twisted first-order condition written in terms of `R.oppRep` and `R.oppTwistRep`. -/
theorem twistedCommutator_mul_oppRep {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [Star A] {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε') (a b : A) :
    T.twistedCommutator a * R.oppRep b = R.oppTwistRep b * T.twistedCommutator a := by
  rw [WeakTwistedRealStructure.oppRep_def,
    WeakTwistedRealStructure.oppTwistRep_eq_antiunitaryConjCLM]
  exact R.twistedFirstOrder a b

/-- **Symmetric twisted first-order condition**:
`[D, b°]_{ρ°(b°)} * π(a) = π(ρ a) * [D, b°]_{ρ°(b°)}`. -/
theorem twistedCommutatorCLM_oppRep_mul_rep {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [Star A] {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε') (a b : A)
    (hb : T.dirac.IsTwistedOperatorLipschitz (R.oppRep b) (R.oppTwistRep b)) :
    T.dirac.twistedCommutatorCLM T.dense_domain hb * T.rep a =
      T.rep (T.twist a) * T.dirac.twistedCommutatorCLM T.dense_domain hb :=
  (R.twistedCommutator_mul_oppRep_eq_iff a b hb).mp (R.twistedCommutator_mul_oppRep a b)

/-- Under `R : T.TwistedRealStructure ε ε'`, the second-order pure-gauge potential vanishes
whenever `T.rep u * T.rep (star u) = 1`. -/
theorem secondOrderPotential_eq_zero {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε') {u : A}
    (hu : T.rep u * T.rep (star u) = 1) : R.secondOrderPotential u = 0 := by
  rw [R.secondOrderPotential_eq_neg_commutator hu,
    R.twistedCommutator_mul_oppRep (star u) (star u), sub_self, mul_zero, zero_mul, neg_zero]

/-- Every twisted differential one-form `ω ∈ Ω¹_D(A, ρ)` satisfies the twisted opposite-module
commutation law `ω * R.oppRep b = R.oppTwistRep b * ω`. -/
theorem twistedOneForms_mul_oppRep [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A]
    [Star A] {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε') {ω : H →L[ℂ] H}
    (hω : ω ∈ T.twistedOneForms) (b : A) : ω * R.oppRep b = R.oppTwistRep b * ω := by
  rw [T.twistedOneForms_def] at hω
  refine Submodule.span_induction (p := fun ω _ ↦ ω * R.oppRep b = R.oppTwistRep b * ω) ?_
    (by rw [zero_mul, mul_zero])
    (fun u v _ _ hu hv ↦ by rw [add_mul, mul_add, hu, hv])
    (fun c u _ hu ↦ by rw [smul_mul_assoc, mul_smul_comm, hu]) hω
  rintro _ ⟨a₁, a₂, rfl⟩
  rw [mul_assoc, R.twistedCommutator_mul_oppRep a₂ b, ← mul_assoc,
    R.commute_rep_oppTwistRep a₁ b, mul_assoc]

/-- Antiunitary-conjugated twisted one-forms `J ω J⁻¹` (`ω ∈ Ω¹_D(A, ρ)`) have **zero** twisted
commutator with `π(a)`: `(J ω J⁻¹) * π(a) = π(ρ a) * (J ω J⁻¹)`. -/
theorem antiunitaryConjCLM_twistedOneForms_mul_rep [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε')
    {ω : H →L[ℂ] H} (hω : ω ∈ T.twistedOneForms) (a : A) :
    TauCeti.SpectralTriple.antiunitaryConjCLM R.conj ω * T.rep a =
      T.rep (T.twist a) * TauCeti.SpectralTriple.antiunitaryConjCLM R.conj ω := by
  have h := congrArg (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj)
    (R.twistedOneForms_mul_oppRep hω (star a))
  rwa [TauCeti.SpectralTriple.antiunitaryConjCLM_mul,
    TauCeti.SpectralTriple.antiunitaryConjCLM_mul, R.oppRep_star_eq, R.oppTwistRep_star_eq,
    R.antiunitaryConjCLM_antiunitaryConjCLM, R.antiunitaryConjCLM_antiunitaryConjCLM] at h

/-- **Exact commutator simplification for twisted inner fluctuations**: for `Aρ ∈ Ω¹_D(A, ρ)`, the
antiunitary partner `ε' J Aρ J⁻¹` contributes zero to `[D_{Aρ}, a]_ρ`, leaving
`[D + Aρ + ε' J Aρ J⁻¹, a]_ρ = [D, a]_ρ + (Aρ π(a) - π(ρ a) Aρ)`. -/
@[simp] theorem fluctuateDirac_twistedCommutator [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε')
    {Aρ : H →L[ℂ] H} (hAω : Aρ ∈ T.twistedOneForms) (hA : IsSelfAdjoint Aρ) (a : A) :
    (R.fluctuateDirac Aρ hA).twistedCommutator a =
      T.twistedCommutator a + (Aρ * T.rep a - T.rep (T.twist a) * Aρ) := by
  rw [R.fluctuateDirac_def, T.perturb_twistedCommutator, R.fluctuatePotential_def, add_mul,
    mul_add, smul_mul_assoc, mul_smul_comm, R.antiunitaryConjCLM_twistedOneForms_mul_rep hAω a]
  abel

/-- **Permanence of twisted real structures under inner fluctuations**: when `Aρ ∈ Ω¹_D(A, ρ)` is
self-adjoint, `(R.fluctuateDirac Aρ hA)` inherits the full `TwistedRealStructure ε ε'`. -/
@[expose] def fluctuateRealStructure [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε')
    {Aρ : H →L[ℂ] H} (hAω : Aρ ∈ T.twistedOneForms) (hA : IsSelfAdjoint Aρ) :
    (R.fluctuateDirac Aρ hA).TwistedRealStructure ε ε' where
  toWeakTwistedRealStructure := R.fluctuateWeakRealStructure Aρ hA
  twistedFirstOrder a b := by
    rw [R.fluctuateDirac_twistedCommutator hAω hA a,
      WeakTwistedRealStructure.fluctuateDirac_twist,
      WeakTwistedRealStructure.fluctuateWeakRealStructure_conj,
      WeakTwistedRealStructure.fluctuateDirac_rep,
      ← WeakTwistedRealStructure.oppRep_def R.toWeakTwistedRealStructure b,
      ← WeakTwistedRealStructure.oppTwistRep_eq_antiunitaryConjCLM
        R.toWeakTwistedRealStructure b]
    have h1 : Aρ * T.rep a * R.oppRep b = R.oppTwistRep b * (Aρ * T.rep a) := by
      rw [mul_assoc, R.commute_rep_oppRep' a b, ← mul_assoc, R.twistedOneForms_mul_oppRep hAω b,
        mul_assoc]
    have h2 : T.rep (T.twist a) * Aρ * R.oppRep b =
        R.oppTwistRep b * (T.rep (T.twist a) * Aρ) := by
      rw [mul_assoc, R.twistedOneForms_mul_oppRep hAω b, ← mul_assoc,
        R.commute_rep_oppTwistRep (T.twist a) b, mul_assoc]
    rw [add_mul, mul_add, sub_mul, mul_sub, R.twistedCommutator_mul_oppRep a b, h1, h2]

/-- Underlying weak twisted real structure of `R.fluctuateRealStructure hAω hA`. -/
@[simp, grind =] theorem fluctuateRealStructure_toWeakTwistedRealStructure
    [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A] [InvolutiveStar A]
    {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε') {Aρ : H →L[ℂ] H}
    (hAω : Aρ ∈ T.twistedOneForms) (hA : IsSelfAdjoint Aρ) :
    (R.fluctuateRealStructure hAω hA).toWeakTwistedRealStructure =
      R.fluctuateWeakRealStructure Aρ hA := rfl

/-- Charge conjugation of `R.fluctuateRealStructure hAω hA` is `R.conj`. -/
@[simp, grind =] theorem fluctuateRealStructure_conj
    [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A] [InvolutiveStar A]
    {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε') {Aρ : H →L[ℂ] H}
    (hAω : Aρ ∈ T.twistedOneForms) (hA : IsSelfAdjoint Aρ) :
    (R.fluctuateRealStructure hAω hA).conj = R.conj := rfl

/-- Adjoint gauge covariance of `R.fluctuatePotential Aρ` for `Aρ ∈ Ω¹_D(A, ρ)`:
`Ad(ρ u) * fluctuatePotential Aρ * Ad(u^*) = fluctuatePotential (π(ρ u) * Aρ * π(u^*))`. -/
theorem twistAdUnitary_fluctuatePotential_adUnitary_star
    [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A] [InvolutiveStar A]
    {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε') {Aρ : H →L[ℂ] H}
    (hAω : Aρ ∈ T.twistedOneForms) {u : A}
    (hρu : T.rep (T.twist u) * T.rep (T.twist (star u)) = 1) :
    R.twistAdUnitary u * R.fluctuatePotential Aρ * R.adUnitary (star u) =
      R.fluctuatePotential (T.rep (T.twist u) * Aρ * T.rep (star u)) := by
  have hopp_id : R.oppTwistRep (star u) * R.oppTwistRep u = 1 := by
    rw [R.oppTwistRep_star_eq, WeakTwistedRealStructure.oppTwistRep_eq_antiunitaryConjCLM,
      ← map_star T.twist u, ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul, hρu,
      antiunitaryConjCLM_one]
  have hp1 : R.twistAdUnitary u * Aρ * R.adUnitary (star u) =
      T.rep (T.twist u) * Aρ * T.rep (star u) := by
    calc R.twistAdUnitary u * Aρ * R.adUnitary (star u)
        = T.rep (T.twist u) * (R.oppTwistRep (star u) * (Aρ *
            (T.rep (star u) * R.oppRep u))) := by
            rw [R.twistAdUnitary_eq_rep_mul_oppTwistRep, WeakTwistedRealStructure.adUnitary_def,
              star_star]; simp only [mul_assoc]
      _ = T.rep (T.twist u) * (R.oppTwistRep (star u) * ((Aρ * R.oppRep u) *
            T.rep (star u))) := by
            rw [R.commute_rep_oppRep' (star u) u]; simp only [mul_assoc]
      _ = T.rep (T.twist u) * ((R.oppTwistRep (star u) * R.oppTwistRep u) *
            (Aρ * T.rep (star u))) := by
            rw [R.twistedOneForms_mul_oppRep hAω u]; simp only [mul_assoc]
      _ = T.rep (T.twist u) * Aρ * T.rep (star u) := by rw [hopp_id, one_mul, mul_assoc]
  have hp2 : R.twistAdUnitary u *
        (ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ) * R.adUnitary (star u) =
      ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R.conj
        (T.rep (T.twist u) * Aρ * T.rep (star u)) := by
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc R.twistAdUnitary u * TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ *
            R.adUnitary (star u)
        = T.rep (T.twist u) * (R.oppTwistRep (star u) *
            ((TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ * T.rep (star u)) *
              R.oppRep u)) := by
            rw [R.twistAdUnitary_eq_rep_mul_oppTwistRep, WeakTwistedRealStructure.adUnitary_def,
              star_star]; simp only [mul_assoc]
      _ = T.rep (T.twist u) * ((R.oppTwistRep (star u) * T.rep (T.twist (star u))) *
            (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ * R.oppRep u)) := by
            rw [R.antiunitaryConjCLM_twistedOneForms_mul_rep hAω (star u)]; simp only [mul_assoc]
      _ = (T.rep (T.twist u) * T.rep (T.twist (star u))) * (R.oppTwistRep (star u) *
            (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ * R.oppRep u)) := by
            rw [(R.commute_rep_oppTwistRep (T.twist (star u)) (star u)).symm]
            simp only [mul_assoc]
      _ = R.oppTwistRep (star u) * TauCeti.SpectralTriple.antiunitaryConjCLM R.conj Aρ *
            R.oppRep u := by rw [hρu, one_mul, mul_assoc]
      _ = TauCeti.SpectralTriple.antiunitaryConjCLM R.conj
            (T.rep (T.twist u) * Aρ * T.rep (star u)) := by
            rw [R.oppTwistRep_star_eq, WeakTwistedRealStructure.oppRep_def,
              ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul,
              ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul]
  rw [WeakTwistedRealStructure.fluctuatePotential_def,
    WeakTwistedRealStructure.fluctuatePotential_def, mul_add, add_mul, hp1, hp2]

/-- **Twisted Gauge Transformation Theorem** (operator-perturbation form, without requiring
self-adjointness of `Aρ` or of `T.gaugeTransformOneForm u Aρ`): for `Aρ ∈ Ω¹_D(A, ρ)`,
`Ad(ρ u) ((fluctuatePotential Aρ + D) (Ad(u^*) x)) = (fluctuatePotential (Aρ^u) + D) x`. -/
theorem twistAdUnitary_vadd_fluctuatePotential [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε')
    {Aρ : H →L[ℂ] H} (hAω : Aρ ∈ T.twistedOneForms) {u : A}
    (hu : T.rep u * T.rep (star u) = 1)
    (hρu : T.rep (T.twist u) * T.rep (T.twist (star u)) = 1) (x : T.dirac.domain) :
    R.twistAdUnitary u
        (((R.fluctuatePotential Aρ : H →ₗ[ℂ] H) +ᵥ T.dirac)
          ⟨R.adUnitary (star u) x, R.adUnitary_mem_domain (star u) x⟩) =
      (((R.fluctuatePotential (T.gaugeTransformOneForm u Aρ) : H →ₗ[ℂ] H) +ᵥ T.dirac) x) := by
  rw [LinearPMap.vadd_apply, LinearPMap.vadd_apply, map_add, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, R.twistAdUnitary_dirac_adUnitary_star hρu x,
    R.secondOrderPotential_eq_zero hu, _root_.zero_apply, add_zero,
    show R.twistAdUnitary u (R.fluctuatePotential Aρ (R.adUnitary (star u) x)) =
      (R.twistAdUnitary u * R.fluctuatePotential Aρ * R.adUnitary (star u)) x from rfl,
    R.twistAdUnitary_fluctuatePotential_adUnitary_star hAω hρu, T.gaugeTransformOneForm_def,
    R.fluctuatePotential_add, _root_.add_apply]
  abel

/-- **Twisted Gauge Transformation Theorem** for `(R.fluctuateDirac Aρ hA).dirac` on
`T.dirac.domain`. -/
theorem twistAdUnitary_fluctuateDirac_apply [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε')
    {Aρ : H →L[ℂ] H} (hAω : Aρ ∈ T.twistedOneForms) (hA : IsSelfAdjoint Aρ) {u : A}
    (hu : T.rep u * T.rep (star u) = 1)
    (hρu : T.rep (T.twist u) * T.rep (T.twist (star u)) = 1) (x : T.dirac.domain) :
    R.twistAdUnitary u
        ((R.fluctuateDirac Aρ hA).dirac
          ⟨R.adUnitary (star u) x, R.adUnitary_mem_domain (star u) x⟩) =
      T.dirac x + R.fluctuatePotential (T.gaugeTransformOneForm u Aρ) x := by
  change R.twistAdUnitary u
      (((R.fluctuatePotential Aρ : H →ₗ[ℂ] H) +ᵥ T.dirac)
        ⟨R.adUnitary (star u) x, R.adUnitary_mem_domain (star u) x⟩) =
    T.dirac x + R.fluctuatePotential (T.gaugeTransformOneForm u Aρ) x
  rw [R.twistAdUnitary_vadd_fluctuatePotential hAω hu hρu x, LinearPMap.vadd_apply,
    ContinuousLinearMap.coe_coe, add_comm]

/-- Unital specialization of `twistAdUnitary_fluctuateDirac_apply` when `T.rep 1 = 1` and
`u * star u = 1` in `A`. -/
theorem twistAdUnitary_fluctuateDirac_apply_of_unitary [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*} [Semiring A] [Module 𝕜 A]
    [StarRing A] {T : TwistedSpectralTriple 𝕜 A H} (R : T.TwistedRealStructure ε ε')
    (h1 : T.rep 1 = 1) {Aρ : H →L[ℂ] H} (hAω : Aρ ∈ T.twistedOneForms) (hA : IsSelfAdjoint Aρ)
    {u : A} (hu : u * star u = 1) (x : T.dirac.domain) :
    R.twistAdUnitary u
        ((R.fluctuateDirac Aρ hA).dirac
          ⟨R.adUnitary (star u) x, R.adUnitary_mem_domain (star u) x⟩) =
      T.dirac x + R.fluctuatePotential (T.gaugeTransformOneForm u Aρ) x :=
  R.twistAdUnitary_fluctuateDirac_apply hAω hA (by rw [← map_mul T.rep, hu, h1])
    (by rw [← map_mul T.rep, ← map_mul T.twist, hu, map_one, h1]) x

/-- **Untwisted bridge**: every `TauCeti.SpectralTriple.RealStructure` lifts canonically to a
`TwistedRealStructure` on `TwistedSpectralTriple.ofSpectralTriple S`. -/
@[expose] def ofRealStructure {B : Type*} [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
    {S : TauCeti.SpectralTriple B H} (R : S.RealStructure ε ε') :
    (TwistedSpectralTriple.ofSpectralTriple S).TwistedRealStructure ε ε' where
  conj := R.conj
  eps_sq := R.eps_sq
  epsPrime_sq := R.epsPrime_sq
  conj_conj := R.conj_conj
  conj_mem_domain := R.conj_mem_domain
  dirac_conj := R.dirac_conj
  commute_rep_oppRep := R.commute_rep_oppRep
  twistedFirstOrder a b := by
    rw [TwistedSpectralTriple.ofSpectralTriple_twistedCommutator]
    exact R.commute_commutator_oppRep a b

/-- Charge conjugation of `ofRealStructure R` is `R.conj`. -/
@[simp, grind =] theorem ofRealStructure_conj {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] {S : TauCeti.SpectralTriple B H} (R : S.RealStructure ε ε') :
    (ofRealStructure R).conj = R.conj := rfl

/-- Opposite representation of `ofRealStructure R` agrees with `R.oppRep`. -/
@[simp, grind =] theorem ofRealStructure_oppRep {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] {S : TauCeti.SpectralTriple B H} (R : S.RealStructure ε ε') (b : B) :
    (ofRealStructure R).oppRep b = R.oppRep b := by rfl

/-- Opposite twisted representation of `ofRealStructure R` agrees with `R.oppRep`. -/
@[simp, grind =] theorem ofRealStructure_oppTwistRep {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] {S : TauCeti.SpectralTriple B H} (R : S.RealStructure ε ε') (b : B) :
    (ofRealStructure R).oppTwistRep b = R.oppRep b := by rfl

/-- Adjoint unitary operator of `ofRealStructure R` agrees with `S.rep u * R.oppRep (star u)`. -/
@[simp, grind =] theorem ofRealStructure_adUnitary {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] {S : TauCeti.SpectralTriple B H} (R : S.RealStructure ε ε') (u : B) :
    (ofRealStructure R).adUnitary u = S.rep u * R.oppRep (star u) := by rfl

/-- Twisted adjoint unitary operator of `ofRealStructure R` agrees with `adUnitary`. -/
@[simp, grind =] theorem ofRealStructure_twistAdUnitary {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] {S : TauCeti.SpectralTriple B H} (R : S.RealStructure ε ε') (u : B) :
    (ofRealStructure R).twistAdUnitary u = (ofRealStructure R).adUnitary u := by rfl

/-- Inner-fluctuation potential of `ofRealStructure R` agrees with `A₀ + ε' • J A₀ J⁻¹`. -/
@[simp, grind =] theorem ofRealStructure_fluctuatePotential {B : Type*}
    [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B] {S : TauCeti.SpectralTriple B H}
    (R : S.RealStructure ε ε') (A₀ : H →L[ℂ] H) :
    (ofRealStructure R).fluctuatePotential A₀ =
      A₀ + ε' • TauCeti.SpectralTriple.antiunitaryConjCLM R.conj A₀ := by rfl
end FirstOrderAndGauge
end TwistedRealStructure
end TwistedSpectralTriple

namespace EvenTwistedSpectralTriple
namespace TwistedRealStructure
variable {𝕜 H : Type*} [CommSemiring 𝕜] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)] {ε ε' ε'' : ℤ}

/-- Antiunitary conjugation of `E.grading` by `R.conj` equals `ε'' • E.grading`. -/
theorem antiunitaryConjCLM_grading {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
    {E : EvenTwistedSpectralTriple 𝕜 A H} (R : E.TwistedRealStructure ε ε' ε'') :
    TauCeti.SpectralTriple.antiunitaryConjCLM R.conj E.grading = ε'' • E.grading := by
  ext x
  rw [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, R.conj_grading,
    R.conj.apply_symm_apply, _root_.smul_apply]

/-- If `Aρ` anticommutes with `E.grading`, then `R.fluctuatePotential Aρ` also anticommutes with
`E.grading`. -/
theorem grading_mul_fluctuatePotential_of_anticommute {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module 𝕜 A] [Star A] {E : EvenTwistedSpectralTriple 𝕜 A H}
    (R : E.TwistedRealStructure ε ε' ε'') {Aρ : H →L[ℂ] H}
    (hγA : E.grading * Aρ = -(Aρ * E.grading)) :
    E.grading * R.fluctuatePotential Aρ = -(R.fluctuatePotential Aρ * E.grading) := by
  have hconj := congrArg (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj) hγA
  rw [antiunitaryConjCLM_neg, TauCeti.SpectralTriple.antiunitaryConjCLM_mul,
    TauCeti.SpectralTriple.antiunitaryConjCLM_mul, R.antiunitaryConjCLM_grading, smul_mul_assoc,
    mul_smul_comm, ← smul_neg] at hconj
  have hconj' := congrArg (fun L : H →L[ℂ] H ↦ ε'' • L) hconj
  rw [smul_smul, smul_smul, ← sq, R.epsDoublePrime_sq, one_smul, one_smul] at hconj'
  rw [TwistedSpectralTriple.WeakTwistedRealStructure.fluctuatePotential_def, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, hγA, hconj', smul_neg, neg_add]

/-- **Inner-fluctuated even twisted spectral triple** associated with an odd self-adjoint operator
`Aρ : H →L[ℂ] H`. -/
@[expose] def fluctuateEvenDirac {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
    {E : EvenTwistedSpectralTriple 𝕜 A H} (R : E.TwistedRealStructure ε ε' ε'') (Aρ : H →L[ℂ] H)
    (hA : IsSelfAdjoint Aρ) (hγA : E.grading * Aρ = -(Aρ * E.grading)) :
    EvenTwistedSpectralTriple 𝕜 A H :=
  E.perturb (R.fluctuatePotential Aρ) (R.isSelfAdjoint_fluctuatePotential hA)
    (R.grading_mul_fluctuatePotential_of_anticommute hγA)

/-- Underlying twisted spectral triple of `R.fluctuateEvenDirac Aρ hA hγA`. -/
@[simp, grind =] theorem fluctuateEvenDirac_toTwistedSpectralTriple {A : Type*}
    [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A] {E : EvenTwistedSpectralTriple 𝕜 A H}
    (R : E.TwistedRealStructure ε ε' ε'') (Aρ : H →L[ℂ] H) (hA : IsSelfAdjoint Aρ)
    (hγA : E.grading * Aρ = -(Aρ * E.grading)) :
    (R.fluctuateEvenDirac Aρ hA hγA).toTwistedSpectralTriple = R.fluctuateDirac Aρ hA := rfl

/-- Grading operator of `R.fluctuateEvenDirac Aρ hA hγA` is `E.grading`. -/
@[simp, grind =] theorem fluctuateEvenDirac_grading {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module 𝕜 A] [Star A] {E : EvenTwistedSpectralTriple 𝕜 A H}
    (R : E.TwistedRealStructure ε ε' ε'') (Aρ : H →L[ℂ] H) (hA : IsSelfAdjoint Aρ)
    (hγA : E.grading * Aρ = -(Aρ * E.grading)) :
    (R.fluctuateEvenDirac Aρ hA hγA).grading = E.grading := rfl

/-- **Permanence of even twisted real structures under odd twisted one-form fluctuations**. -/
@[expose] def fluctuateEvenRealStructure [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] {E : EvenTwistedSpectralTriple 𝕜 A H} (R : E.TwistedRealStructure ε ε' ε'')
    {Aρ : H →L[ℂ] H} (hAω : Aρ ∈ E.twistedOneForms) (hA : IsSelfAdjoint Aρ)
    (hγA : E.grading * Aρ = -(Aρ * E.grading)) :
    (R.fluctuateEvenDirac Aρ hA hγA).TwistedRealStructure ε ε' ε'' where
  toTwistedRealStructure := R.fluctuateRealStructure hAω hA
  epsDoublePrime_sq := R.epsDoublePrime_sq
  conj_grading := R.conj_grading

/-- Charge conjugation of `R.fluctuateEvenRealStructure hAω hA hγA` is `R.conj`. -/
@[simp, grind =] theorem fluctuateEvenRealStructure_conj
    [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A] [InvolutiveStar A]
    {E : EvenTwistedSpectralTriple 𝕜 A H} (R : E.TwistedRealStructure ε ε' ε'') {Aρ : H →L[ℂ] H}
    (hAω : Aρ ∈ E.twistedOneForms) (hA : IsSelfAdjoint Aρ)
    (hγA : E.grading * Aρ = -(Aρ * E.grading)) :
    (R.fluctuateEvenRealStructure hAω hA hγA).conj = R.conj := rfl

/-- **Untwisted even bridge**: lifts `TauCeti.SpectralTriple.RealStructure` compatible with
`E.grading` to `EvenTwistedSpectralTriple.ofEvenSpectralTriple E`. -/
@[expose] def ofRealStructure {B : Type*} [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
    {E : TauCeti.EvenSpectralTriple B H} (R : E.toSpectralTriple.RealStructure ε ε')
    (hε'' : ε'' ^ 2 = 1) (hγ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) :
    (EvenTwistedSpectralTriple.ofEvenSpectralTriple E).TwistedRealStructure ε ε' ε'' where
  toTwistedRealStructure := TwistedSpectralTriple.TwistedRealStructure.ofRealStructure R
  epsDoublePrime_sq := hε''
  conj_grading := hγ

/-- Underlying `TwistedRealStructure` of `EvenTwistedSpectralTriple.TwistedRealStructure`
`ofRealStructure`. -/
@[simp, grind =] theorem ofRealStructure_toTwistedRealStructure {B : Type*}
    [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B] {E : TauCeti.EvenSpectralTriple B H}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1) (hγ) :
    (ofRealStructure R hε'' hγ).toTwistedRealStructure =
      TwistedSpectralTriple.TwistedRealStructure.ofRealStructure R := rfl

/-- Charge conjugation of `EvenTwistedSpectralTriple.TwistedRealStructure.ofRealStructure` is
`R.conj`. -/
@[simp, grind =] theorem ofRealStructure_conj {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] {E : TauCeti.EvenSpectralTriple B H}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1) (hγ) :
    (ofRealStructure R hε'' hγ).conj = R.conj := rfl
end TwistedRealStructure
end EvenTwistedSpectralTriple

section Witness
private abbrev E22 := EuclideanSpace ℂ (Fin 2 × Fin 2)

private def fin2Flip : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

private def fin2Sign : Fin 2 → ℂ
  | 0 => 1
  | 1 => -1

private def pairCoord (p : ℂ × ℂ) : Fin 2 → ℂ
  | 0 => p.1
  | 1 => p.2

private def witnessFlipEquiv : (ℂ × ℂ) ≃⋆ₐ[ℂ] (ℂ × ℂ) where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv := Prod.swap_swap
  right_inv := Prod.swap_swap
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

private def witnessRep : (ℂ × ℂ) →⋆ₙₐ[ℂ] E22 →L[ℂ] E22 where
  toFun p := LinearMap.toContinuousLinearMap
    { toFun ψ := WithLp.toLp 2 fun ij ↦ pairCoord p ij.1 * ψ.ofLp ij
      map_add' x y := by ext ij; simp [mul_add]
      map_smul' c x := by ext ij; simp [mul_left_comm] }
  map_smul' c p := by
    ext ψ ⟨i, j⟩
    fin_cases i <;> simp [pairCoord, mul_assoc]
  map_zero' := by
    ext ψ ⟨i, j⟩
    fin_cases i <;> simp [pairCoord]
  map_add' p q := by
    ext ψ ⟨i, j⟩
    fin_cases i <;> simp [pairCoord, add_mul]
  map_mul' p q := by
    ext ψ ⟨i, j⟩
    fin_cases i <;> simp [pairCoord, mul_assoc]
  map_star' p := by
    refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    fin_cases i <;> simp [pairCoord, mul_left_comm, mul_comm]

@[simp] private theorem witnessRep_apply (p : ℂ × ℂ) (ψ : E22) (ij : Fin 2 × Fin 2) :
    (witnessRep p ψ).ofLp ij = pairCoord p ij.1 * ψ.ofLp ij := rfl

private def witnessDiracCLM : E22 →L[ℂ] E22 :=
  LinearMap.toContinuousLinearMap
    { toFun ψ := WithLp.toLp 2 fun ij ↦
        ψ.ofLp (fin2Flip ij.1, ij.2) + ψ.ofLp (ij.1, fin2Flip ij.2)
      map_add' x y := by ext ij; simp; abel
      map_smul' c x := by ext ij; simp [mul_add] }

@[simp] private theorem witnessDiracCLM_apply (ψ : E22) (ij : Fin 2 × Fin 2) :
    (witnessDiracCLM ψ).ofLp ij =
      ψ.ofLp (fin2Flip ij.1, ij.2) + ψ.ofLp (ij.1, fin2Flip ij.2) := rfl

private def witnessGradingCLM : E22 →L[ℂ] E22 :=
  LinearMap.toContinuousLinearMap
    { toFun ψ := WithLp.toLp 2 fun ij ↦ fin2Sign ij.1 * fin2Sign ij.2 * ψ.ofLp ij
      map_add' x y := by ext ij; simp [mul_add]
      map_smul' c x := by ext ij; simp [mul_left_comm] }

@[simp] private theorem witnessGradingCLM_apply (ψ : E22) (ij : Fin 2 × Fin 2) :
    (witnessGradingCLM ψ).ofLp ij = fin2Sign ij.1 * fin2Sign ij.2 * ψ.ofLp ij := rfl

private def witnessConj : E22 ≃ₗᵢ⋆[ℂ] E22 where
  toFun ψ := WithLp.toLp 2 fun ij ↦ starRingEnd ℂ (ψ.ofLp (ij.2, ij.1))
  invFun ψ := WithLp.toLp 2 fun ij ↦ starRingEnd ℂ (ψ.ofLp (ij.2, ij.1))
  left_inv ψ := by ext ⟨i, j⟩; simp
  right_inv ψ := by ext ⟨i, j⟩; simp
  map_add' x y := by ext ij; simp
  map_smul' c x := by ext ij; simp
  norm_map' ψ := by
    simp only [PiLp.norm_eq_of_L2]
    congr 1
    calc ∑ ij : Fin 2 × Fin 2, ‖starRingEnd ℂ (ψ.ofLp (ij.2, ij.1))‖ ^ 2
        = ∑ ij : Fin 2 × Fin 2, ‖ψ.ofLp (ij.2, ij.1)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun ij _ ↦ ?_; simp
      _ = ∑ ij : Fin 2 × Fin 2, ‖ψ.ofLp ij‖ ^ 2 :=
            Equiv.sum_comp (Equiv.prodComm (Fin 2) (Fin 2))
              (fun ij : Fin 2 × Fin 2 ↦ ‖ψ.ofLp ij‖ ^ 2)

@[simp] private theorem witnessConj_apply (ψ : E22) (ij : Fin 2 × Fin 2) :
    (witnessConj ψ).ofLp ij = starRingEnd ℂ (ψ.ofLp (ij.2, ij.1)) := rfl

@[simp] private theorem witnessConj_symm_apply (ψ : E22) (ij : Fin 2 × Fin 2) :
    (witnessConj.symm ψ).ofLp ij = starRingEnd ℂ (ψ.ofLp (ij.2, ij.1)) := rfl

private theorem isSelfAdjoint_witnessDiracCLM : IsSelfAdjoint witnessDiracCLM := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  simp only [witnessDiracCLM_apply, RCLike.inner_apply, map_add, add_mul, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two, fin2Flip, add_comm]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two, fin2Flip, add_comm]

private theorem isSelfAdjoint_witnessGradingCLM : IsSelfAdjoint witnessGradingCLM := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [fin2Sign, mul_comm]

/-- **Non-degenerate finite-dimensional witness**: `EuclideanSpace ℂ (Fin 2 × Fin 2)` carries a
compact `EvenTwistedSpectralTriple` over `ℂ × ℂ` with non-identity flip twist, nontrivial grading,
and a `TwistedRealStructure` of signs `(1, 1, 1)` whose twisted commutators satisfy the twisted
first-order condition while failing untwisted commutation with `R.oppRep`. -/
theorem exists_evenTwistedSpectralTriple_twistedRealStructure :
    ∃ (E : EvenTwistedSpectralTriple ℂ (ℂ × ℂ) (EuclideanSpace ℂ (Fin 2 × Fin 2)))
      (R : E.TwistedRealStructure 1 1 1),
      E.IsCompact ∧ E.grading ≠ 1 ∧ E.twist ≠ StarAlgEquiv.refl ℂ (ℂ × ℂ) ∧
        ∃ a b : ℂ × ℂ, ¬ Commute (E.twistedCommutator a) (R.oppRep b) := by
  let E := EvenTwistedSpectralTriple.ofFiniteDimensional witnessRep witnessFlipEquiv
    witnessDiracCLM isSelfAdjoint_witnessDiracCLM witnessGradingCLM
    isSelfAdjoint_witnessGradingCLM
    (by
      ext ψ ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [fin2Sign])
    (fun p ↦ by
      ext ψ ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [fin2Sign, pairCoord, mul_left_comm, mul_comm])
    (by
      ext ψ ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [fin2Sign, fin2Flip] <;> ring)
  have hopp_eval (b : ℂ × ℂ) (ψ : E22) (ij : Fin 2 × Fin 2) :
      (TauCeti.SpectralTriple.antiunitaryConjCLM witnessConj (E.rep (star b)) ψ).ofLp ij =
        pairCoord b ij.2 * ψ.ofLp ij := by
    rcases ij with ⟨i, j⟩
    change starRingEnd ℂ (pairCoord (star b) j * starRingEnd ℂ (ψ.ofLp (i, j))) =
      pairCoord b j * ψ.ofLp (i, j)
    rw [map_mul, RCLike.conj_conj]
    fin_cases j <;> simp [pairCoord]
  have hcomm_eval (a : ℂ × ℂ) :
      E.twistedCommutator a =
        witnessDiracCLM * witnessRep a - witnessRep (witnessFlipEquiv a) * witnessDiracCLM := by
    rw [TwistedSpectralTriple.twistedCommutator_def]
    exact LinearPMap.twistedCommutatorCLM_toPMap_top witnessDiracCLM (witnessRep a)
      (witnessRep (witnessFlipEquiv a)) E.dense_domain _
  let R : E.TwistedRealStructure 1 1 1 :=
    { conj := witnessConj
      eps_sq := by norm_num
      epsPrime_sq := by norm_num
      epsDoublePrime_sq := by norm_num
      conj_conj ψ := by ext ⟨i, j⟩; simp
      conj_mem_domain _ := Submodule.mem_top
      dirac_conj := fun ⟨ψ, _⟩ ↦ by
        ext ⟨i, j⟩
        change (witnessConj ψ).ofLp (fin2Flip i, j) + (witnessConj ψ).ofLp (i, fin2Flip j) =
          ((1 : ℤ) • witnessConj (witnessDiracCLM ψ)).ofLp (i, j)
        rw [one_smul]
        simp [add_comm]
      commute_rep_oppRep a b := by
        ext ψ ⟨i, j⟩
        simp only [E, mul_apply_eq_comp]
        change (witnessRep a (TauCeti.SpectralTriple.antiunitaryConjCLM witnessConj
            (witnessRep (star b)) ψ)).ofLp (i, j) =
          (TauCeti.SpectralTriple.antiunitaryConjCLM witnessConj (witnessRep (star b))
            (witnessRep a ψ)).ofLp (i, j)
        simp only [witnessRep_apply, TauCeti.SpectralTriple.antiunitaryConjCLM_apply,
          witnessConj_apply, witnessConj_symm_apply]
        fin_cases i <;> fin_cases j <;> simp [pairCoord, mul_left_comm]
      twistedFirstOrder a b := by
        ext ψ ⟨i, j⟩
        rw [hcomm_eval a]
        simp only [_root_.sub_apply, mul_apply_eq_comp]
        rw [hopp_eval (E.twist b)]
        have hrep : E.rep (star b) = witnessRep (star b) := rfl
        have htw : E.twist b = witnessFlipEquiv b := rfl
        simp only [hrep, htw]
        have hopp_vec : TauCeti.SpectralTriple.antiunitaryConjCLM witnessConj
            (witnessRep (star b)) ψ =
            WithLp.toLp 2 fun kl ↦ pairCoord b kl.2 * ψ.ofLp kl := by
          ext kl
          change (TauCeti.SpectralTriple.antiunitaryConjCLM witnessConj (E.rep (star b)) ψ).ofLp
              kl = _
          exact hopp_eval b ψ kl
        rw [hopp_vec]
        fin_cases i <;> fin_cases j <;> simp [witnessFlipEquiv, fin2Flip, pairCoord] <;> ring
      conj_grading ψ := by
        ext ⟨i, j⟩
        rw [one_smul]
        change (witnessConj (witnessGradingCLM ψ)).ofLp (i, j) =
          (witnessGradingCLM (witnessConj ψ)).ofLp (i, j)
        fin_cases i <;> fin_cases j <;> simp [fin2Sign, mul_comm] }
  refine ⟨E, R, EvenTwistedSpectralTriple.isCompact_ofFiniteDimensional .., ?_, ?_,
    ⟨(1, 0), (1, 0), ?_⟩⟩
  · intro hγ1
    let e01 : E22 := WithLp.toLp 2 fun ij ↦ if ij = (0, 1) then (1 : ℂ) else 0
    have hev := congrArg (fun L : E22 →L[ℂ] E22 ↦ (L e01).ofLp (0, 1)) hγ1
    have hlhs : (E.grading e01).ofLp (0, 1) = -1 := by
      change (witnessGradingCLM e01).ofLp (0, 1) = -1
      simp [fin2Sign, e01]
    have hrhs : ((1 : E22 →L[ℂ] E22) e01).ofLp (0, 1) = 1 := by simp [e01]
    rw [hlhs, hrhs] at hev
    norm_num at hev
  · intro hρ
    exact zero_ne_one (congrArg Prod.fst (congrArg (fun φ ↦ φ (1, 0)) hρ))
  · intro hcomm
    let e00 : E22 := WithLp.toLp 2 fun ij ↦ if ij = (0, 0) then (1 : ℂ) else 0
    have hev := congrArg (fun L : E22 →L[ℂ] E22 ↦ (L e00).ofLp (0, 1)) hcomm.eq
    rw [hcomm_eval (1, 0)] at hev
    simp only [_root_.sub_apply, mul_apply_eq_comp] at hev
    have hopp00 : R.oppRep (1, 0) e00 = e00 := by
      ext ⟨i, j⟩
      rw [TwistedSpectralTriple.WeakTwistedRealStructure.oppRep_def]
      have h := hopp_eval (1, 0) e00 (i, j)
      change (TauCeti.SpectralTriple.antiunitaryConjCLM witnessConj
        (E.rep (star (1, 0))) e00).ofLp (i, j) = e00.ofLp (i, j)
      rw [h]
      fin_cases i <;> fin_cases j <;> simp [pairCoord, e00]
    have hrep00 : witnessRep (1, 0) e00 = e00 := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [pairCoord, e00]
    have hrhs (v : E22) : (R.oppRep (1, 0) v).ofLp (0, 1) = 0 := by
      rw [TwistedSpectralTriple.WeakTwistedRealStructure.oppRep_def]
      have h := hopp_eval (1, 0) v (0, 1)
      change (TauCeti.SpectralTriple.antiunitaryConjCLM witnessConj
        (E.rep (star (1, 0))) v).ofLp (0, 1) = 0
      rw [h]
      simp [pairCoord]
    have hlhs : (witnessDiracCLM e00 -
        witnessRep (witnessFlipEquiv (1, 0)) (witnessDiracCLM e00)).ofLp (0, 1) = 1 := by
      simp [witnessFlipEquiv, fin2Flip, pairCoord, e00]
    rw [hopp00, hrep00, hlhs, hrhs] at hev
    norm_num at hev
end Witness

end NoncommutativeGeometry
end
