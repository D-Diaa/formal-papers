module

public import PaperLib.RepresentationTheory.Reductive.UnitaryEndoscopy.UnitaryTorusCentralizer
public import PaperLib.RepresentationTheory.Reductive.UnitaryEndoscopy.UnitaryGaloisCohomology
public import PaperLib.RepresentationTheory.Reductive.UnitaryEndoscopy.TateNakayamaCharacters
public import PaperLib.RepresentationTheory.Reductive.UnitaryEndoscopy.TwistedOrbitalIntegrals
public import PaperLib.RepresentationTheory.Reductive.UnitaryEndoscopy.FiniteAbelianFourier
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Padic

import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $\kappa$-Orbital Integrals, Stable Orbital Integrals, and Local Unitary Endoscopy

This primary entry module integrates the unitary torus centralizer theory
(`UnitaryTorusCentralizer`), local Galois cohomology and rational conjugacy invariants
(`UnitaryGaloisCohomology`), Tate–Nakayama character duality and global Kottwitz reciprocity
(`TateNakayamaCharacters`), $\theta$-twisted orbital integrals with Weyl discriminant
comparison (`TwistedOrbitalIntegrals`), and finite-abelian Fourier inversion
(`FiniteAbelianFourier`).

It develops:
1. Kottwitz-sign $\kappa$-orbital integrals $O_\gamma^\kappa(f)$ and stable orbital integrals
   $SO_\gamma(f) = O_\gamma^1(f)$, Fourier recovery of rational orbital integrals, and unitary
   $\kappa$-orbital integrals indexed by $\pi_0(\widehat{T}^\Gamma) / \pi_0(\widehat{G}^\Gamma)$
   evaluated on Weyl-normalized unitary orbital integrals `unitaryNormalizedOrbitalIntegral`.
2. A complete, unconditional $p$-adic witness over $\mathbb{Q}_3(\sqrt{-1}) / \mathbb{Q}_3$
   for the regular elliptic torus $E_3^1 \times E_3^1$ in quasi-split $U(1, 1)(\mathbb{Q}_3)$
   and its anisotropic inner form $U(2)(\mathbb{Q}_3)$, exhibiting explicit stably conjugate
   non-rationally-conjugate orbits, Fourier separation of orbital integrals, and matching
   twisted norm and Weyl discriminant factors.

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

namespace PaperLib.UnitaryEndoscopy

open Matrix MeasureTheory TauCeti BruhatTits

/-! ### Part 2: Kottwitz Signs, $\kappa$-Orbital Integrals, Stable Orbital Integrals, and Bridges -/

section KottwitzKappaOrbitals

/-- Kottwitz-sign $\kappa$-orbital integral
$O_\gamma^\kappa = \sum_{d \in D} e(d) \, \kappa(d) \, O(d)$ for a finite abelian cohomology
group `D`, Kottwitz sign function `e : D → ℤˣ`, normalized rational orbital integrals
`O : D → ℂ`, and character `κ : AddChar (Additive D) ℂ`. -/
def kottwitzKappaOrbital {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (O : D → ℂ) (κ : AddChar (Additive D) ℂ) : ℂ :=
  ∑ d : D, ((e d : ℤ) : ℂ) * κ (Additive.ofMul d) * O d

theorem kottwitzKappaOrbital_def {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (O : D → ℂ) (κ : AddChar (Additive D) ℂ) :
    kottwitzKappaOrbital e O κ =
      ∑ d : D, ((e d : ℤ) : ℂ) * κ (Additive.ofMul d) * O d := by rfl

/-- Kottwitz-sign stable orbital integral $SO_\gamma = O_\gamma^1 = \sum_{d \in D} e(d) \, O(d)$,
defined as `kottwitzKappaOrbital e O 0` at the trivial character. -/
def kottwitzStableOrbital {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (O : D → ℂ) : ℂ :=
  kottwitzKappaOrbital e O 0

theorem kottwitzStableOrbital_def {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (O : D → ℂ) :
    kottwitzStableOrbital e O = kottwitzKappaOrbital e O 0 := by rfl

theorem kottwitzStableOrbital_eq_sum {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (O : D → ℂ) :
    kottwitzStableOrbital e O = ∑ d : D, ((e d : ℤ) : ℂ) * O d := by
  simp [kottwitzStableOrbital, kottwitzKappaOrbital]

@[simp]
theorem kottwitzKappaOrbital_zero {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (κ : AddChar (Additive D) ℂ) :
    kottwitzKappaOrbital e 0 κ = 0 := by
  simp [kottwitzKappaOrbital]

@[simp]
theorem kottwitzStableOrbital_zero {D : Type*} [CommGroup D] [Fintype D] (e : D → ℤˣ) :
    kottwitzStableOrbital e 0 = 0 :=
  kottwitzKappaOrbital_zero e 0

theorem kottwitzKappaOrbital_smul {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (c : ℂ) (O : D → ℂ) (κ : AddChar (Additive D) ℂ) :
    kottwitzKappaOrbital e (c • O) κ = c * kottwitzKappaOrbital e O κ := by
  simp only [kottwitzKappaOrbital, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

theorem kottwitzStableOrbital_smul {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (c : ℂ) (O : D → ℂ) :
    kottwitzStableOrbital e (c • O) = c * kottwitzStableOrbital e O :=
  kottwitzKappaOrbital_smul e c O 0

theorem kottwitzKappaOrbital_add {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (O₁ O₂ : D → ℂ) (κ : AddChar (Additive D) ℂ) :
    kottwitzKappaOrbital e (O₁ + O₂) κ =
      kottwitzKappaOrbital e O₁ κ + kottwitzKappaOrbital e O₂ κ := by
  simp only [kottwitzKappaOrbital, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem kottwitzStableOrbital_add {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (O₁ O₂ : D → ℂ) :
    kottwitzStableOrbital e (O₁ + O₂) =
      kottwitzStableOrbital e O₁ + kottwitzStableOrbital e O₂ :=
  kottwitzKappaOrbital_add e O₁ O₂ 0

private theorem unitsInt_cast_mul_self (s : ℤˣ) :
    ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

private theorem norm_unitsInt_cast (s : ℤˣ) : ‖((s : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

/-- **Fourier Recovery of Rational Orbital Integrals**: each rational orbital integral `O d` is
recovered from the family of Kottwitz-sign $\kappa$-orbital integrals `{O^κ}_κ`. -/
theorem fourier_recovery_kottwitzOrbital {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (O : D → ℂ) (d : D) :
    O d = (((e d : ℤ) : ℂ) / (Fintype.card D : ℂ)) *
      ∑ κ : AddChar (Additive D) ℂ, κ (Additive.ofMul d⁻¹) * kottwitzKappaOrbital e O κ := by
  let F : D → ℂ := fun x ↦ ((e x : ℤ) : ℂ) * O x
  have hinv := finiteAbelian_fourier_inversion F d
  have hrewrite : ∀ κ : AddChar (Additive D) ℂ,
      ∑ x : D, κ (Additive.ofMul x) * F x = kottwitzKappaOrbital e O κ := fun κ ↦ by
    simp only [kottwitzKappaOrbital, F]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [hrewrite] at hinv
  calc O d = ((e d : ℤ) : ℂ) * F d := by
        dsimp [F]
        rw [← mul_assoc, unitsInt_cast_mul_self, one_mul]
    _ = ((e d : ℤ) : ℂ) * ((Fintype.card D : ℂ)⁻¹ *
          ∑ κ : AddChar (Additive D) ℂ,
            κ (Additive.ofMul d⁻¹) * kottwitzKappaOrbital e O κ) := by
        rw [hinv]
    _ = (((e d : ℤ) : ℂ) / (Fintype.card D : ℂ)) *
          ∑ κ : AddChar (Additive D) ℂ,
            κ (Additive.ofMul d⁻¹) * kottwitzKappaOrbital e O κ := by
        ring

/-- **Plancherel Identity for $\kappa$-Orbital Integrals**: the squared norm summed over all
characters equals `|D|` times the squared norm summed over rational orbits. -/
theorem plancherel_kottwitzOrbital {D : Type*} [CommGroup D] [Fintype D]
    (e : D → ℤˣ) (O : D → ℂ) :
    ∑ κ : AddChar (Additive D) ℂ, ‖kottwitzKappaOrbital e O κ‖ ^ 2 =
      (Fintype.card D : ℝ) * ∑ d : D, ‖O d‖ ^ 2 := by
  let F : D → ℂ := fun x ↦ ((e x : ℤ) : ℂ) * O x
  have hpl := finiteAbelian_plancherel F
  have hrewrite : ∀ κ : AddChar (Additive D) ℂ,
      ∑ x : D, κ (Additive.ofMul x) * F x = kottwitzKappaOrbital e O κ := fun κ ↦ by
    simp only [kottwitzKappaOrbital, F]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [hrewrite] at hpl
  rw [hpl]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  dsimp [F]
  rw [norm_mul, norm_unitsInt_cast, one_mul]

/-- The unique nontrivial complex character on `ℤˣ`, mapping `s ↦ (s : ℂ)`. -/
def signNontrivialAddChar : AddChar (Additive ℤˣ) ℂ :=
  homUnitsEquivAddChar ℤˣ (Units.map (Int.castRingHom ℂ).toMonoidHom)

@[simp]
theorem signNontrivialAddChar_apply (s : ℤˣ) :
    signNontrivialAddChar (Additive.ofMul s) = ((s : ℤ) : ℂ) := by
  simp [signNontrivialAddChar]

theorem signNontrivialAddChar_ne_zero : signNontrivialAddChar ≠ 0 := by
  intro h
  have h1 := congrArg (fun ψ : AddChar (Additive ℤˣ) ℂ ↦ ψ (Additive.ofMul (-1 : ℤˣ))) h
  norm_num at h1

/-- **Order-2 Specialization**: for `D = ℤˣ`, the stable and nontrivial $\kappa$-orbital
integrals explicitly determine both rational orbital integrals `O 1` and `O (-1)`. -/
theorem fourier_recovery_sign_two (e : ℤˣ → ℤˣ) (O : ℤˣ → ℂ) :
    kottwitzStableOrbital e O =
        ((e 1 : ℤ) : ℂ) * O 1 + ((e (-1) : ℤ) : ℂ) * O (-1) ∧
      kottwitzKappaOrbital e O signNontrivialAddChar =
        ((e 1 : ℤ) : ℂ) * O 1 - ((e (-1) : ℤ) : ℂ) * O (-1) ∧
      O 1 = ((e 1 : ℤ) : ℂ) *
        (kottwitzStableOrbital e O + kottwitzKappaOrbital e O signNontrivialAddChar) / 2 ∧
      O (-1) = ((e (-1) : ℤ) : ℂ) *
        (kottwitzStableOrbital e O - kottwitzKappaOrbital e O signNontrivialAddChar) / 2 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have hSO : kottwitzStableOrbital e O =
      ((e 1 : ℤ) : ℂ) * O 1 + ((e (-1) : ℤ) : ℂ) * O (-1) := by
    rw [kottwitzStableOrbital_eq_sum, huniv, Finset.sum_pair hne]
  have hK : kottwitzKappaOrbital e O signNontrivialAddChar =
      ((e 1 : ℤ) : ℂ) * O 1 - ((e (-1) : ℤ) : ℂ) * O (-1) := by
    rw [kottwitzKappaOrbital_def, huniv, Finset.sum_pair hne]
    simp only [signNontrivialAddChar_apply, Units.val_one, Int.cast_one, mul_one,
      Units.val_neg, Int.cast_neg]
    ring
  have he1 : ((e 1 : ℤ) : ℂ) * ((e 1 : ℤ) : ℂ) = 1 := unitsInt_cast_mul_self (e 1)
  have hem : ((e (-1) : ℤ) : ℂ) * ((e (-1) : ℤ) : ℂ) = 1 := unitsInt_cast_mul_self (e (-1))
  refine ⟨hSO, hK, ?_, ?_⟩
  · rw [hSO, hK]
    linear_combination -O 1 * he1
  · rw [hSO, hK]
    linear_combination -O (-1) * hem

/-! #### Unitary Group Normalized Orbital Integrals and Endoscopic $\kappa$-Orbital Integrals -/

section UnitaryOrbitalAPI

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Module.Finite F E] {n : ℕ}

/-- Weyl-normalized ordinary orbital integral on the unitary group `U(σ, H)`:
$|D_{U(\sigma, H)}(\gamma)|_v^{1/2} \, O_\gamma(f, \mu)$ for $\gamma \in U(\sigma, H)$. -/
noncomputable def unitaryNormalizedOrbitalIntegral (v : AbsoluteValue F ℝ)
    (σ : E ≃ₐ[F] E) (H : GL (Fin n) E)
    [TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H.1)]
    (γ : BruhatTits.unitaryGroup σ.toRingHom H.1)
    (f : BruhatTits.unitaryGroup σ.toRingHom H.1 → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (1 : MulAut (BruhatTits.unitaryGroup σ.toRingHom H.1)) γ)))
      (borel _)) : ℂ :=
  (unitaryWeylDiscriminantFactor v σ H γ.1 γ.2 : ℂ) *
    twistedOrbitalIntegral (1 : MulAut (BruhatTits.unitaryGroup σ.toRingHom H.1)) γ f μ

theorem unitaryNormalizedOrbitalIntegral_def (v : AbsoluteValue F ℝ)
    (σ : E ≃ₐ[F] E) (H : GL (Fin n) E)
    [TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H.1)]
    (γ : BruhatTits.unitaryGroup σ.toRingHom H.1)
    (f : BruhatTits.unitaryGroup σ.toRingHom H.1 → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (1 : MulAut (BruhatTits.unitaryGroup σ.toRingHom H.1)) γ)))
      (borel _)) :
    unitaryNormalizedOrbitalIntegral v σ H γ f μ =
      (unitaryWeylDiscriminantFactor v σ H γ.1 γ.2 : ℂ) *
        twistedOrbitalIntegral (1 : MulAut _) γ f μ := by rfl

@[simp]
theorem unitaryNormalizedOrbitalIntegral_zero (v : AbsoluteValue F ℝ)
    (σ : E ≃ₐ[F] E) (H : GL (Fin n) E)
    [TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H.1)]
    (γ : BruhatTits.unitaryGroup σ.toRingHom H.1)
    (μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (1 : MulAut (BruhatTits.unitaryGroup σ.toRingHom H.1)) γ)))
      (borel _)) :
    unitaryNormalizedOrbitalIntegral v σ H γ 0 μ = 0 := by
  rw [unitaryNormalizedOrbitalIntegral, twistedOrbitalIntegral_zero, mul_zero]

theorem unitaryNormalizedOrbitalIntegral_smul (v : AbsoluteValue F ℝ)
    (σ : E ≃ₐ[F] E) (H : GL (Fin n) E)
    [TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H.1)]
    (γ : BruhatTits.unitaryGroup σ.toRingHom H.1) (c : ℂ)
    (f : BruhatTits.unitaryGroup σ.toRingHom H.1 → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (1 : MulAut (BruhatTits.unitaryGroup σ.toRingHom H.1)) γ)))
      (borel _)) :
    unitaryNormalizedOrbitalIntegral v σ H γ (c • f) μ =
      c * unitaryNormalizedOrbitalIntegral v σ H γ f μ := by
  simp only [unitaryNormalizedOrbitalIntegral, twistedOrbitalIntegral_smul]; ring

theorem unitaryNormalizedOrbitalIntegral_add (v : AbsoluteValue F ℝ)
    (σ : E ≃ₐ[F] E) (H : GL (Fin n) E)
    [TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H.1)]
    (γ : BruhatTits.unitaryGroup σ.toRingHom H.1)
    {f₁ f₂ : BruhatTits.unitaryGroup σ.toRingHom H.1 → ℂ}
    {μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (1 : MulAut (BruhatTits.unitaryGroup σ.toRingHom H.1)) γ)))
      (borel _)}
    (h₁ : Integrable[borel _] (fun q ↦ f₁ (twistedOrbEval (1 : MulAut _) γ q)) μ)
    (h₂ : Integrable[borel _] (fun q ↦ f₂ (twistedOrbEval (1 : MulAut _) γ q)) μ) :
    unitaryNormalizedOrbitalIntegral v σ H γ (f₁ + f₂) μ =
      unitaryNormalizedOrbitalIntegral v σ H γ f₁ μ +
        unitaryNormalizedOrbitalIntegral v σ H γ f₂ μ := by
  simp only [unitaryNormalizedOrbitalIntegral, twistedOrbitalIntegral_add _ _ h₁ h₂, mul_add]

theorem unitaryNormalizedOrbitalIntegral_dirac (v : AbsoluteValue F ℝ)
    (σ : E ≃ₐ[F] E) (H : GL (Fin n) E)
    [TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H.1)]
    (γ g : BruhatTits.unitaryGroup σ.toRingHom H.1)
    (f : BruhatTits.unitaryGroup σ.toRingHom H.1 → ℂ)
    [@MeasurableSingletonClass
      (Quotient (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ))) (borel _)] :
    unitaryNormalizedOrbitalIntegral v σ H γ f
        (@Measure.dirac _ (borel _)
          (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ)) g)) =
      (unitaryWeylDiscriminantFactor v σ H γ.1 γ.2 : ℂ) * f (g⁻¹ * γ * g) := by
  rw [unitaryNormalizedOrbitalIntegral, twistedOrbitalIntegral_dirac]
  rfl

end UnitaryOrbitalAPI

/-- Bijection identifying the endoscopic quotient `π₀(T̂^Γ) / π₀(Ĝ^Γ)` with complex characters
`AddChar (Additive (unitaryCohomKernel I)) ℂ` via `endoscopicKappaQuotEquivDualKernel`. -/
noncomputable def endoscopicKappaAddCharEquiv (I : Type*) [Fintype I] :
    ((I → ℤˣ) ⧸ dualCenterDiag I) ≃ AddChar (Additive (unitaryCohomKernel I)) ℂ :=
  (endoscopicKappaQuotEquivDualKernel I).toEquiv.trans
    (homUnitsEquivAddChar (unitaryCohomKernel I))

@[simp]
theorem endoscopicKappaAddCharEquiv_mk_apply {I : Type*} [Fintype I]
    (κ : I → ℤˣ) (d : unitaryCohomKernel I) :
    endoscopicKappaAddCharEquiv I (QuotientGroup.mk κ) (Additive.ofMul d) =
      ((tateNakayamaPairing κ d.1 : ℂˣ) : ℂ) := by
  simp only [endoscopicKappaAddCharEquiv, Equiv.trans_apply, homUnitsEquivAddChar_apply]
  change (((endoscopicKappaQuotEquivDualKernel I) (QuotientGroup.mk κ) d : ℂˣ) : ℂ) = _
  rw [endoscopicKappaQuotEquivDualKernel_mk]

/-- Unitary $\kappa$-orbital integral indexed by the endoscopic quotient
`κ ∈ (I → ℤˣ) ⧸ dualCenterDiag I` via the Tate–Nakayama character pairing on
`unitaryCohomKernel I`. -/
noncomputable def unitaryKappaOrbital {I : Type*} [Fintype I]
    (e : unitaryCohomKernel I → ℤˣ) (O : unitaryCohomKernel I → ℂ)
    (κ : (I → ℤˣ) ⧸ dualCenterDiag I) : ℂ :=
  kottwitzKappaOrbital e O (endoscopicKappaAddCharEquiv I κ)

theorem unitaryKappaOrbital_def {I : Type*} [Fintype I]
    (e : unitaryCohomKernel I → ℤˣ) (O : unitaryCohomKernel I → ℂ)
    (κ : (I → ℤˣ) ⧸ dualCenterDiag I) :
    unitaryKappaOrbital e O κ =
      kottwitzKappaOrbital e O (endoscopicKappaAddCharEquiv I κ) := by rfl

theorem unitaryKappaOrbital_mk {I : Type*} [Fintype I]
    (e : unitaryCohomKernel I → ℤˣ) (O : unitaryCohomKernel I → ℂ) (κ : I → ℤˣ) :
    unitaryKappaOrbital e O (QuotientGroup.mk κ) =
      ∑ d : unitaryCohomKernel I,
        ((e d : ℤ) : ℂ) * ((tateNakayamaPairing κ d.1 : ℂˣ) : ℂ) * O d := by
  simp only [unitaryKappaOrbital, kottwitzKappaOrbital_def, endoscopicKappaAddCharEquiv_mk_apply]

theorem unitaryKappaOrbital_one {I : Type*} [Fintype I]
    (e : unitaryCohomKernel I → ℤˣ) (O : unitaryCohomKernel I → ℂ) :
    unitaryKappaOrbital e O 1 = kottwitzStableOrbital e O := by
  change kottwitzKappaOrbital e O (endoscopicKappaAddCharEquiv I 1) =
    kottwitzKappaOrbital e O 0
  have h1 : endoscopicKappaAddCharEquiv I 1 = 0 := by
    simp [endoscopicKappaAddCharEquiv, homUnitsEquivAddChar_one]
  rw [h1]

/-- **Unitary Fourier Inversion Theorem**: for any finite index set `I`, each rational orbit's
normalized orbital integral `O d` (`d ∈ unitaryCohomKernel I`) is recovered as the average
over `κ ∈ (I → ℤˣ) ⧸ dualCenterDiag I` of `κ(d)⁻¹ * unitaryKappaOrbital e O κ`. -/
theorem fourier_inversion_unitaryKappaOrbital {I : Type*} [Fintype I]
    (e : unitaryCohomKernel I → ℤˣ) (O : unitaryCohomKernel I → ℂ)
    (d : unitaryCohomKernel I) :
    O d = (((e d : ℤ) : ℂ) / (Fintype.card (unitaryCohomKernel I) : ℂ)) *
      ∑ κ : (I → ℤˣ) ⧸ dualCenterDiag I,
        ((endoscopicKappaQuotEquivDualKernel I κ d⁻¹ : ℂˣ) : ℂ) *
          unitaryKappaOrbital e O κ := by
  rw [fourier_recovery_kottwitzOrbital e O d]
  congr 1
  symm
  refine Fintype.sum_equiv (endoscopicKappaAddCharEquiv I) _ _ fun κ ↦ ?_
  rw [unitaryKappaOrbital_def]
  congr 1
  simp only [endoscopicKappaAddCharEquiv, Equiv.trans_apply, homUnitsEquivAddChar_apply]
  rfl

/-- Explicit `2 ^ (r - 1)` specialization of `fourier_inversion_unitaryKappaOrbital` for
`Fin r` with `1 ≤ r`. -/
theorem fourier_inversion_unitaryKappaOrbital_fin {r : ℕ}
    (hr : 1 ≤ r) (e : unitaryCohomKernel (Fin r) → ℤˣ) (O : unitaryCohomKernel (Fin r) → ℂ)
    (d : unitaryCohomKernel (Fin r)) :
    O d = (((e d : ℤ) : ℂ) / ((2 : ℂ) ^ (r - 1))) *
      ∑ κ : (Fin r → ℤˣ) ⧸ dualCenterDiag (Fin r),
        ((endoscopicKappaQuotEquivDualKernel (Fin r) κ d⁻¹ : ℂˣ) : ℂ) *
          unitaryKappaOrbital e O κ := by
  rw [fourier_inversion_unitaryKappaOrbital e O d, card_unitaryCohomKernel_fin hr]
  push_cast
  rfl

/-- **Unitary Plancherel Identity**: the $\ell^2$-energy of `unitaryKappaOrbital` over the
endoscopic quotient equals `|unitaryCohomKernel I|` times the $\ell^2$-energy of `O`. -/
theorem plancherel_unitaryKappaOrbital {I : Type*} [Fintype I]
    (e : unitaryCohomKernel I → ℤˣ) (O : unitaryCohomKernel I → ℂ) :
    ∑ κ : (I → ℤˣ) ⧸ dualCenterDiag I, ‖unitaryKappaOrbital e O κ‖ ^ 2 =
      (Fintype.card (unitaryCohomKernel I) : ℝ) * ∑ d : unitaryCohomKernel I, ‖O d‖ ^ 2 := by
  rw [← plancherel_kottwitzOrbital e O]
  refine Fintype.sum_equiv (endoscopicKappaAddCharEquiv I) _ _ fun κ ↦ rfl

/-! #### Unitary Normalized $\kappa$-Orbital and Stable Orbital Integral Formulas -/

section UnitaryNormalizedOrbitalBridge

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Module.Finite F E] {n : ℕ}

/-- Explicit expansion of `unitaryKappaOrbital` evaluated on a family of Weyl-normalized
unitary orbital integrals `unitaryNormalizedOrbitalIntegral` indexed by `unitaryCohomKernel I`. -/
theorem unitaryKappaOrbital_unitaryNormalizedOrbitalIntegral
    {I : Type*} [Fintype I] (v : AbsoluteValue F ℝ) (σ : E ≃ₐ[F] E) (H : GL (Fin n) E)
    [TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H.1)]
    (γ : unitaryCohomKernel I → BruhatTits.unitaryGroup σ.toRingHom H.1)
    (e : unitaryCohomKernel I → ℤˣ)
    (f : BruhatTits.unitaryGroup σ.toRingHom H.1 → ℂ)
    (μ : ∀ d : unitaryCohomKernel I,
      @Measure (Quotient (QuotientGroup.rightRel
        (twistedCentralizer (1 : MulAut (BruhatTits.unitaryGroup σ.toRingHom H.1)) (γ d))))
        (borel _))
    (κ : I → ℤˣ) :
    unitaryKappaOrbital e
        (fun d ↦ unitaryNormalizedOrbitalIntegral v σ H (γ d) f (μ d))
        (QuotientGroup.mk κ) =
      ∑ d : unitaryCohomKernel I,
        ((e d : ℤ) : ℂ) * ((tateNakayamaPairing κ d.1 : ℂˣ) : ℂ) *
          ((unitaryWeylDiscriminantFactor v σ H (γ d).1 (γ d).2 : ℂ) *
            twistedOrbitalIntegral (1 : MulAut _) (γ d) f (μ d)) := by
  rw [unitaryKappaOrbital_mk]
  rfl

/-- Explicit expansion of `kottwitzStableOrbital` evaluated on a family of Weyl-normalized
unitary orbital integrals `unitaryNormalizedOrbitalIntegral` indexed by `unitaryCohomKernel I`. -/
theorem kottwitzStableOrbital_unitaryNormalizedOrbitalIntegral
    {I : Type*} [Fintype I] (v : AbsoluteValue F ℝ) (σ : E ≃ₐ[F] E) (H : GL (Fin n) E)
    [TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H.1)]
    (γ : unitaryCohomKernel I → BruhatTits.unitaryGroup σ.toRingHom H.1)
    (e : unitaryCohomKernel I → ℤˣ)
    (f : BruhatTits.unitaryGroup σ.toRingHom H.1 → ℂ)
    (μ : ∀ d : unitaryCohomKernel I,
      @Measure (Quotient (QuotientGroup.rightRel
        (twistedCentralizer (1 : MulAut (BruhatTits.unitaryGroup σ.toRingHom H.1)) (γ d))))
        (borel _)) :
    kottwitzStableOrbital e
        (fun d ↦ unitaryNormalizedOrbitalIntegral v σ H (γ d) f (μ d)) =
      ∑ d : unitaryCohomKernel I,
        ((e d : ℤ) : ℂ) *
          ((unitaryWeylDiscriminantFactor v σ H (γ d).1 (γ d).2 : ℂ) *
            twistedOrbitalIntegral (1 : MulAut _) (γ d) f (μ d)) := by
  rw [kottwitzStableOrbital_eq_sum]
  rfl

/-- Fourier recovery of an individual Weyl-normalized unitary orbital integral
`unitaryNormalizedOrbitalIntegral v σ H (γ d) f (μ d)` from its endoscopic $\kappa$-orbital
integrals over `(I → ℤˣ) ⧸ dualCenterDiag I`. -/
theorem fourier_inversion_unitaryNormalizedOrbitalIntegral
    {I : Type*} [Fintype I] (v : AbsoluteValue F ℝ) (σ : E ≃ₐ[F] E) (H : GL (Fin n) E)
    [TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H.1)]
    (γ : unitaryCohomKernel I → BruhatTits.unitaryGroup σ.toRingHom H.1)
    (e : unitaryCohomKernel I → ℤˣ)
    (f : BruhatTits.unitaryGroup σ.toRingHom H.1 → ℂ)
    (μ : ∀ d : unitaryCohomKernel I,
      @Measure (Quotient (QuotientGroup.rightRel
        (twistedCentralizer (1 : MulAut (BruhatTits.unitaryGroup σ.toRingHom H.1)) (γ d))))
        (borel _))
    (d : unitaryCohomKernel I) :
    unitaryNormalizedOrbitalIntegral v σ H (γ d) f (μ d) =
      (((e d : ℤ) : ℂ) / (Fintype.card (unitaryCohomKernel I) : ℂ)) *
        ∑ κ : (I → ℤˣ) ⧸ dualCenterDiag I,
          ((endoscopicKappaQuotEquivDualKernel I κ d⁻¹ : ℂˣ) : ℂ) *
            unitaryKappaOrbital e
              (fun d' ↦ unitaryNormalizedOrbitalIntegral v σ H (γ d') f (μ d')) κ :=
  fourier_inversion_unitaryKappaOrbital e
    (fun d' ↦ unitaryNormalizedOrbitalIntegral v σ H (γ d') f (μ d')) d

end UnitaryNormalizedOrbitalBridge

end KottwitzKappaOrbitals

/-! ### Part 3: Local $p$-adic Witness for $U(1, 1)(\mathbb{Q}_3)$ and $U(2)(\mathbb{Q}_3)$ -/

section PadicThreeUnitaryWitness

/-- `-1` is not a square in `ℚ_[3]`. -/
private theorem not_isSquare_neg_one_padic3 : ¬ IsSquare (-1 : ℚ_[3]) :=
  Padic.not_isSquare_neg_one_of_mod_four_ne_one (p := 3) (by decide)

/-- `-1` is not a square in the unit group `𝒪[ℚ_[3]]ˣ` of the valuation ring of `ℚ_[3]`. -/
theorem not_isSquare_neg_one_padic3_integerUnits :
    ¬ IsSquare (-1 : (ValuativeRel.valuation ℚ_[3]).integerˣ) := by
  rintro ⟨u, hu⟩
  apply not_isSquare_neg_one_padic3
  refine ⟨((u : (ValuativeRel.valuation ℚ_[3]).integer) : ℚ_[3]), ?_⟩
  have h := congrArg (fun x : (ValuativeRel.valuation ℚ_[3]).integerˣ ↦
    ((x : (ValuativeRel.valuation ℚ_[3]).integer) : ℚ_[3])) hu
  simpa using h

/-- `∀ r : ℚ_[3], r ^ 2 ≠ -1 + 0 * r`, providing Mathlib's `Field` instance on
`QuadraticAlgebra ℚ_[3] (-1) 0`. -/
theorem sq_ne_neg_one_add_zero_mul_padic3 :
    ∀ r : ℚ_[3], r ^ 2 ≠ (-1 : ℚ_[3]) + 0 * r := by
  intro r hr
  apply not_isSquare_neg_one_padic3
  exact ⟨r, by linear_combination -hr⟩

local instance instFactSqNeNegOnePadic3 :
    Fact (∀ r : ℚ_[3], r ^ 2 ≠ (-1 : ℚ_[3]) + 0 * r) :=
  ⟨sq_ne_neg_one_add_zero_mul_padic3⟩

/-- The quadratic algebra `QuadraticAlgebra ℚ_[3] (-1) 0 ≅ ℚ_[3](√-1)` is a field. -/
theorem isField_quadraticNegOnePadic3 :
    IsField (QuadraticAlgebra ℚ_[3] (-1) 0) := by
  have : Fact (∀ r : ℚ_[3], r ^ 2 ≠ (-1 : ℚ_[3]) + 0 * r) :=
    ⟨sq_ne_neg_one_add_zero_mul_padic3⟩
  exact Field.toIsField (QuadraticAlgebra ℚ_[3] (-1) 0)

/-- Local Hilbert symbol `⟨-1, 3⟩_{ℚ_[3]} = -1`. -/
theorem hilbertSymbol_neg_one_three_padic3 :
    TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) (Units.mk0 (3 : ℚ_[3]) (by norm_num)) = -1 := by
  have h2u : IsUnit (2 : (ValuativeRel.valuation ℚ_[3]).integer) :=
    Padic.isUnit_two_integerRing (by decide)
  have hu : (TauCeti.normalizedValuation ℚ_[3] (-1 : ℚ_[3]ˣ)).toAdd = 0 := by
    have h2 : (-1 : ℚ_[3]ˣ) * (-1 : ℚ_[3]ˣ) = 1 := by simp
    have hm := congrArg (fun x : ℚ_[3]ˣ ↦ (TauCeti.normalizedValuation ℚ_[3] x).toAdd) h2
    rw [map_mul, map_one, toAdd_mul, toAdd_one] at hm
    omega
  have hϖ : TauCeti.IsUniformizer ℚ_[3] (Units.mk0 (3 : ℚ_[3]) (by norm_num)) :=
    TauCeti.Padic.isUniformizer_natCast_self (p := 3)
  rcases Int.units_eq_one_or
      (TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) (Units.mk0 (3 : ℚ_[3]) (by norm_num))) with
    h1 | hneg1
  · rcases (TauCeti.hilbertSymbol_eq_one_iff_isSquare_of_valuation_zero_of_isUniformizer
      h2u hu hϖ).mp h1 with ⟨y, hy⟩
    exact absurd ⟨(y : ℚ_[3]), by simpa using congrArg Units.val hy⟩ not_isSquare_neg_one_padic3
  · exact hneg1

/-- Local Hilbert symbol `⟨-1, -1⟩_{ℚ_[3]} = 1` (two units in an odd residue characteristic
local field always have trivial Hilbert symbol). -/
theorem hilbertSymbol_neg_one_neg_one_padic3 :
    TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) (-1 : ℚ_[3]ˣ) = 1 := by
  have h := TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one (p := 3)
    (by decide) (m := -1) (n := -1) (by decide) (by decide)
  have hu : Units.mk0 ((-1 : ℤ) : ℚ_[3]) (Int.cast_ne_zero.2 fun h0 ↦
      (by decide : ¬ (3 : ℤ) ∣ (-1 : ℤ)) (h0 ▸ dvd_zero _)) = (-1 : ℚ_[3]ˣ) :=
    Units.ext (by simp)
  simpa [hu] using h

/-- Local Hilbert symbol `⟨-1, -3⟩_{ℚ_[3]} = -1`, showing that the determinant ratio `-3`
between `diag(1, -1)` and `diag(1, 3)` is a non-norm in `ℚ_[3]`. -/
theorem hilbertSymbol_neg_one_neg_three_padic3 :
    TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) (Units.mk0 (-3 : ℚ_[3]) (by norm_num)) = -1 := by
  have h2 : (2 : ℚ_[3]) ≠ 0 := by norm_num
  have hsplit : Units.mk0 (-3 : ℚ_[3]) (by norm_num) =
      (-1 : ℚ_[3]ˣ) * Units.mk0 (3 : ℚ_[3]) (by norm_num) := Units.ext (by norm_num)
  rw [hsplit, TauCeti.hilbertSymbol_mul_right h2,
    hilbertSymbol_neg_one_neg_one_padic3, one_mul, hilbertSymbol_neg_one_three_padic3]

/-- The norm subgroup `N(ℚ_[3](√-1)ˣ)` has index `2` in `ℚ_[3]ˣ`. -/
theorem index_quadraticNormSubgroup_neg_one_padic3 :
    (TauCeti.quadraticNormSubgroup (-1 : ℚ_[3])).index = 2 := by
  have h2 : (2 : ℚ_[3]) ≠ 0 := by norm_num
  let φ : ℚ_[3]ˣ →* ℤˣ :=
    { toFun := fun b ↦ TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) b
      map_one' := TauCeti.hilbertSymbol_one_right (-1)
      map_mul' := TauCeti.hilbertSymbol_mul_right h2 (-1) }
  have hker : φ.ker = TauCeti.quadraticNormSubgroup (-1 : ℚ_[3]) := by
    ext b
    rw [MonoidHom.mem_ker, TauCeti.mem_quadraticNormSubgroup_iff_exists_norm_eq]
    exact TauCeti.hilbertSymbol_eq_one_iff_exists_norm_eq (-1 : ℚ_[3]ˣ) b
  have hsurj : Function.Surjective φ := fun s ↦ by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨1, TauCeti.hilbertSymbol_one_right (-1)⟩
    · exact ⟨Units.mk0 (3 : ℚ_[3]) (by norm_num), hilbertSymbol_neg_one_three_padic3⟩
  have heq : (ℚ_[3]ˣ ⧸ TauCeti.quadraticNormSubgroup (-1 : ℚ_[3])) ≃* ℤˣ :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  have hcard2 : Fintype.card ℤˣ = 2 := by decide
  rw [Subgroup.index, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, hcard2]

/-- The real-valued `p`-adic absolute value on `ℚ_[p]` induced by the `p`-adic norm. -/
noncomputable def padicRealAbsoluteValue (p : ℕ) [Fact p.Prime] : AbsoluteValue ℚ_[p] ℝ where
  toFun x := ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le

@[simp]
theorem padicRealAbsoluteValue_apply (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    padicRealAbsoluteValue p x = ‖x‖ := by rfl

/-- The `F`-algebra involution on `QuadraticAlgebra F a 0` given by `star`. -/
def quadraticConjAlgEquiv {F : Type*} [Field F] (a : F) :
    QuadraticAlgebra F a 0 ≃ₐ[F] QuadraticAlgebra F a 0 where
  toRingEquiv := quadraticConj a
  commutes' r := by
    change quadraticConj a (algebraMap F (QuadraticAlgebra F a 0) r) = _
    rw [quadraticConj_apply, QuadraticAlgebra.algebraMap_eq]
    ext <;> simp

@[simp]
theorem quadraticConjAlgEquiv_toRingEquiv {F : Type*} [Field F] (a : F) :
    (quadraticConjAlgEquiv a).toRingEquiv = quadraticConj a := by rfl

@[simp]
theorem quadraticConjAlgEquiv_apply {F : Type*} [Field F] (a : F)
    (z : QuadraticAlgebra F a 0) :
    quadraticConjAlgEquiv a z = star z :=
  quadraticConj_apply a z

theorem quadraticConjAlgEquiv_involutive {F : Type*} [Field F] (a : F) :
    Function.Involutive (quadraticConjAlgEquiv a) :=
  quadraticConj_involutive a

private theorem quadraticNegOnePadic3_two_ne_zero :
    (2 : QuadraticAlgebra ℚ_[3] (-1) 0) ≠ 0 := by
  intro h0
  have h2 : (2 : QuadraticAlgebra ℚ_[3] (-1) 0) = 1 + 1 := by ring
  rw [h2] at h0
  have hre := congrArg QuadraticAlgebra.re h0
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero] at hre
  norm_num at hre

private theorem quadraticNegOnePadic3_three_ne_zero :
    (3 : QuadraticAlgebra ℚ_[3] (-1) 0) ≠ 0 := by
  intro h0
  have h3 : (3 : QuadraticAlgebra ℚ_[3] (-1) 0) = 1 + 1 + 1 := by ring
  rw [h3] at h0
  have hre := congrArg QuadraticAlgebra.re h0
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero] at hre
  norm_num at hre

private theorem centralizer_diag_one_neg_one_is_diag {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    (t : GL (Fin 2) E)
    (ht : t ∈ Subgroup.centralizer
      ({diagonalGL ![(1 : E), -1] (fun i ↦ by fin_cases i <;> simp)} : Set (GL (Fin 2) E))) :
    t.1 0 1 = 0 ∧ t.1 1 0 = 0 := by
  have hcomm := congrArg Units.val (Subgroup.mem_centralizer_iff.mp ht _ rfl)
  constructor
  · have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) E ↦ M 0 1) hcomm
    simp only [Units.val_mul, coe_diagonalGL, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_neg, mul_one] at h01
    exact (mul_eq_zero.mp (show (2 : E) * t.1 0 1 = 0 by linear_combination h01)).resolve_left h2
  · have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) E ↦ M 1 0) hcomm
    simp only [Units.val_mul, coe_diagonalGL, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul, mul_one] at h10
    exact (mul_eq_zero.mp (show (2 : E) * t.1 1 0 = 0 by linear_combination -h10)).resolve_left h2

private theorem unitaryTwistAut_diagonalGL {E : Type*} [Field E]
    (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (h : Fin 2 → E) (hh_ne : ∀ i, h i ≠ 0) (hh_fix : ∀ i, σ (h i) = h i)
    (d : Fin 2 → E) (hd_ne : ∀ i, d i ≠ 0) :
    unitaryTwistAut σ hσ (diagonalGL h hh_ne) (diagonalGL_hermitian σ h hh_ne hh_fix)
        (diagonalGL d hd_ne) =
      diagonalGL (fun i ↦ (σ (d i))⁻¹)
        (fun i ↦ inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr (hd_ne i))) := by
  rw [unitaryTwistAut_apply]
  have hst : (sigmaTransposeGL (σ : E →+* E) (diagonalGL d hd_ne))⁻¹ =
      diagonalGL (fun i ↦ (σ (d i))⁻¹)
        (fun i ↦ inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr (hd_ne i))) := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_sigmaTransposeGL, Matrix.mul_apply, Fin.sum_univ_two,
        mul_inv_cancel₀ ((map_ne_zero_iff σ σ.injective).mpr (hd_ne _))]
  rw [hst]
  apply Units.ext
  simp only [Units.val_mul, coe_diagonalGL, coe_diagonalGL_inv, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_comm (h _)⁻¹, mul_assoc, mul_inv_cancel₀ (hh_ne _)]

private theorem conj_mem_unitary_of_scalar_twist_ratio {E : Type*} [Field E]
    (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (H : GL (Fin 2) E) (hH : (H.1.map σ)ᵀ = H.1)
    (γ₁ : BruhatTits.unitaryGroup (σ : E →+* E) H.1)
    (g : GL (Fin 2) E) (c : E) (hc : c ≠ 0)
    (hdiag : g * (unitaryTwistAut σ hσ H hH g)⁻¹ = diagonalGL (fun _ ↦ c) (fun _ ↦ hc)) :
    g⁻¹ * γ₁.1 * g ∈ BruhatTits.unitaryGroup (σ : E →+* E) H.1 := by
  let θ := unitaryTwistAut σ hσ H hH
  rw [← unitaryTwistAut_eq_self_iff σ hσ H hH]
  have hγ : θ γ₁.1 = γ₁.1 := (unitaryTwistAut_eq_self_iff σ hσ H hH γ₁.1).mpr γ₁.2
  have hcomm : g * (θ g)⁻¹ * γ₁.1 = γ₁.1 * (g * (θ g)⁻¹) := by
    rw [hdiag]
    apply Units.ext
    ext i j
    simp only [Units.val_mul, coe_diagonalGL, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  change θ (g⁻¹ * γ₁.1 * g) = g⁻¹ * γ₁.1 * g
  rw [map_mul, map_mul, map_inv, hγ]
  calc (θ g)⁻¹ * γ₁.1 * θ g
      = g⁻¹ * (g * (θ g)⁻¹ * γ₁.1) * θ g := by group
    _ = g⁻¹ * (γ₁.1 * (g * (θ g)⁻¹)) * θ g := by rw [hcomm]
    _ = g⁻¹ * γ₁.1 * g := by group

private theorem not_rationallyConjugate_of_diag_three
    (h : Fin 2 → QuadraticAlgebra ℚ_[3] (-1) 0)
    (hh_ne : ∀ i, h i ≠ 0)
    (hh_fix : ∀ i, quadraticConj (-1 : ℚ_[3]) (h i) = h i)
    (γ₁ γ₂ : BruhatTits.unitaryGroup (quadraticConj (-1 : ℚ_[3]) :
      QuadraticAlgebra ℚ_[3] (-1) 0 →+* QuadraticAlgebra ℚ_[3] (-1) 0)
      (diagonalGL h hh_ne).1)
    (hγ₁ : γ₁.1 = diagonalGL ![(1 : QuadraticAlgebra ℚ_[3] (-1) 0), -1]
      (fun i ↦ by fin_cases i <;> simp))
    (g : GL (Fin 2) (QuadraticAlgebra ℚ_[3] (-1) 0))
    (hg : g⁻¹ * γ₁.1 * g = γ₂.1)
    (h3 : ∀ _ : Fin 2, (3 : QuadraticAlgebra ℚ_[3] (-1) 0) ≠ 0)
    (hdiag3 : g * (unitaryTwistAut (quadraticConj (-1 : ℚ_[3]))
      (quadraticConj_involutive (-1 : ℚ_[3]))
      (diagonalGL h hh_ne)
      (diagonalGL_hermitian (quadraticConj (-1 : ℚ_[3])) h hh_ne hh_fix) g)⁻¹ =
      diagonalGL (fun _ : Fin 2 ↦ (3 : QuadraticAlgebra ℚ_[3] (-1) 0)) h3) :
    ¬ IsUnitaryRationallyConjugate (quadraticConj (-1 : ℚ_[3]) :
        QuadraticAlgebra ℚ_[3] (-1) 0 →+* QuadraticAlgebra ℚ_[3] (-1) 0)
        (diagonalGL h hh_ne).1 γ₁ γ₂ := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let E₃ := QuadraticAlgebra ℚ_[3] (-1) 0
  let σ := quadraticConj (-1 : ℚ_[3])
  let hσ := quadraticConj_involutive (-1 : ℚ_[3])
  let H := diagonalGL h hh_ne
  let hH := diagonalGL_hermitian σ h hh_ne hh_fix
  intro hrat
  have hst : IsUnitaryStablyConjugate (σ : E₃ →+* E₃) H.1 γ₁ γ₂ := ⟨g, hg⟩
  have hrefl : IsUnitaryStablyConjugate (σ : E₃ →+* E₃) H.1 γ₁ γ₁ := ⟨1, by simp⟩
  have heq_inv : conjInvariant σ hσ H hH γ₁ γ₂ hst = conjInvariant σ hσ H hH γ₁ γ₁ hrefl :=
    (conjInvariant_eq_iff_rationallyConjugate σ hσ H hH γ₁ γ₂ γ₁ hst hrefl).mpr
      (isUnitaryRationallyConjugate_symm hrat)
  rw [conjInvariant_eq_mk σ hσ H hH hg hst,
    conjInvariant_eq_mk σ hσ H hH (by simp : (1 : GL (Fin 2) E₃)⁻¹ * γ₁.1 * 1 = γ₁.1) hrefl,
    NonabelianH1.mk_eq_mk_iff] at heq_inv
  obtain ⟨t, ht⟩ := heq_inv
  have hval := congrArg (fun x : WithCentralizerAction σ hσ H hH γ₁ ↦ x.val.1) (ht galGen)
  rw [WithInvolutiveAction.val_mul, WithInvolutiveAction.val_mul, WithInvolutiveAction.val_inv,
    WithInvolutiveAction.galGen_smul_val] at hval
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_centralizerTwistAut,
    conjCocycle_galGen_val, map_one, inv_one, mul_one] at hval
  have ⟨ht01, ht10⟩ := centralizer_diag_one_neg_one_is_diag quadraticNegOnePadic3_two_ne_zero
    t.val.1 (hγ₁ ▸ t.val.2)
  have ht_diag : t.val.1.1 = Matrix.diagonal (fun i ↦ t.val.1.1 i i) := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [ht01, ht10]
  have ht_ne : ∀ i : Fin 2, t.val.1.1 i i ≠ 0 := fun i h0 ↦ by
    have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) E₃ ↦ M i i) (Units.mul_inv t.val.1)
    rw [ht_diag, Matrix.diagonal_mul, h0, zero_mul] at hm
    simp at hm
  have ht_eq : t.val.1 = diagonalGL (fun i ↦ t.val.1.1 i i) ht_ne := Units.ext ht_diag
  have hθt := unitaryTwistAut_diagonalGL σ hσ h hh_ne hh_fix (fun i ↦ t.val.1.1 i i) ht_ne
  rw [← ht_eq] at hθt
  have hrel00 : (1 : E₃) = (t.val.1.1 0 0)⁻¹ * 3 * (σ (t.val.1.1 0 0))⁻¹ := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) E₃ ↦ M 0 0)
      (congrArg Units.val hval)
    have ht_inv : (t.val.1⁻¹ : GL (Fin 2) E₃).1 = Matrix.diagonal (fun i ↦ (t.val.1.1 i i)⁻¹) := by
      rw [ht_eq, coe_diagonalGL_inv]; simp
    rw [hdiag3, hθt] at h00
    simpa [Units.val_mul, ht_inv, Matrix.diagonal_mul_diagonal] using h00
  have hnorm3 : (t.val.1.1 0 0).norm = (3 : ℚ_[3]) := by
    have hσ_ne : σ (t.val.1.1 0 0) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (ht_ne 0)
    have hmul : (t.val.1.1 0 0) * σ (t.val.1.1 0 0) = 3 := by
      calc t.val.1.1 0 0 * σ (t.val.1.1 0 0)
          = t.val.1.1 0 0 * (1 : E₃) * σ (t.val.1.1 0 0) := by ring
        _ = t.val.1.1 0 0 * ((t.val.1.1 0 0)⁻¹ * 3 * (σ (t.val.1.1 0 0))⁻¹) *
              σ (t.val.1.1 0 0) := by rw [← hrel00]
        _ = 3 := by field_simp [ht_ne 0, hσ_ne]
    have hre := congrArg QuadraticAlgebra.re hmul
    rw [QuadraticAlgebra.norm_def]
    have hre_mul : ((t.val.1.1 0 0) * star (t.val.1.1 0 0)).re =
        (t.val.1.1 0 0).re * (t.val.1.1 0 0).re +
          0 * (t.val.1.1 0 0).re * (t.val.1.1 0 0).im -
          (-1 : ℚ_[3]) * ((t.val.1.1 0 0).im * (t.val.1.1 0 0).im) := by
      simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    have h3re : (3 : E₃).re = (3 : ℚ_[3]) := by rfl
    rw [quadraticConj_apply] at hre
    rw [hre_mul, h3re] at hre
    simpa [sq] using hre
  have hhs1 : TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) (Units.mk0 (3 : ℚ_[3]) (by norm_num)) = 1 :=
    (TauCeti.hilbertSymbol_eq_one_iff_exists_norm_eq (-1 : ℚ_[3]ˣ)
      (Units.mk0 (3 : ℚ_[3]) (by norm_num))).mpr ⟨t.val.1.1 0 0, hnorm3⟩
  rw [hilbertSymbol_neg_one_three_padic3] at hhs1
  exact absurd hhs1 (by decide)

private theorem diag_three_anisotropic_padic3
    (x y : QuadraticAlgebra ℚ_[3] (-1) 0) (hxy : x ≠ 0 ∨ y ≠ 0) :
    quadraticConj (-1 : ℚ_[3]) x * x +
      (3 : QuadraticAlgebra ℚ_[3] (-1) 0) * (quadraticConj (-1 : ℚ_[3]) y * y) ≠ 0 := by
  intro h0
  have hre := congrArg QuadraticAlgebra.re h0
  have hnorm_eq : ∀ z : QuadraticAlgebra ℚ_[3] (-1) 0,
      (quadraticConj (-1 : ℚ_[3]) z * z).re = z.norm ∧
      (quadraticConj (-1 : ℚ_[3]) z * z).im = 0 := fun z ↦ by
    constructor
    · rw [QuadraticAlgebra.norm_def, quadraticConj_apply]
      simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    · rw [quadraticConj_apply]
      simp [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
      ring
  have hre' : x.norm + 3 * y.norm = 0 := by
    have h3 : (3 : QuadraticAlgebra ℚ_[3] (-1) 0) = ⟨3, 0⟩ := by rfl
    rw [QuadraticAlgebra.re_add, (hnorm_eq x).1, h3, QuadraticAlgebra.re_mul,
      (hnorm_eq y).1, (hnorm_eq y).2] at hre
    simpa using hre
  have haniso : ∀ z : QuadraticAlgebra ℚ_[3] (-1) 0, z.norm = 0 → z = 0 := fun z hz ↦ by
    rw [QuadraticAlgebra.norm_def] at hz
    by_cases him : z.im = 0
    · have hre0 : z.re = 0 := mul_self_eq_zero.mp (by simpa [him] using hz)
      ext <;> simp [hre0, him]
    · exfalso
      apply not_isSquare_neg_one_padic3
      refine ⟨z.re / z.im, ?_⟩
      field_simp [him]
      linear_combination -hz
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    have h0n : (0 : QuadraticAlgebra ℚ_[3] (-1) 0).norm = 0 := by
      rw [QuadraticAlgebra.norm_def]; simp
    rw [h0n, mul_zero, add_zero] at hre'
    exact hx (haniso x hre')
  · have hyn : y.norm ≠ 0 := fun h ↦ hy (haniso y h)
    have hmul_div : y * (x / y) = x := mul_div_cancel₀ x hy
    have hnorm_mul : y.norm * (x / y).norm = x.norm := by
      rw [← map_mul, hmul_div]
    have hnorm_neg3 : (x / y).norm = (-3 : ℚ_[3]) := by
      apply mul_left_cancel₀ hyn
      rw [hnorm_mul]
      linear_combination hre'
    have hhs_neg3 : TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ)
        (Units.mk0 (-3 : ℚ_[3]) (by norm_num)) = 1 :=
      (TauCeti.hilbertSymbol_eq_one_iff_exists_norm_eq (-1 : ℚ_[3]ˣ)
        (Units.mk0 (-3 : ℚ_[3]) (by norm_num))).mpr ⟨x / y, hnorm_neg3⟩
    rw [hilbertSymbol_neg_one_neg_three_padic3] at hhs_neg3
    exact absurd hhs_neg3 (by decide)

private theorem fin2_kernel_and_nontrivial_fiber :
    let _ : Fintype {ε : Fin 2 → ℤˣ // ε 0 * ε 1 = -1} := Fintype.ofFinite _
    Fintype.card (unitaryCohomKernel (Fin 2)) = 2 ∧
      (∀ ε : Fin 2 → ℤˣ, ε ∈ unitaryCohomKernel (Fin 2) ↔ ε = ![1, 1] ∨ ε = ![-1, -1]) ∧
      Fintype.card {ε : Fin 2 → ℤˣ // ε 0 * ε 1 = -1} = 2 ∧
      (∀ ε : Fin 2 → ℤˣ, ε 0 * ε 1 = -1 ↔ ε = ![1, -1] ∨ ε = ![-1, 1]) := by
  let _ : Fintype {ε : Fin 2 → ℤˣ // ε 0 * ε 1 = -1} := Fintype.ofFinite _
  have hker_iff : ∀ ε : Fin 2 → ℤˣ,
      ε ∈ unitaryCohomKernel (Fin 2) ↔ ε = ![1, 1] ∨ ε = ![-1, -1] := fun ε ↦ by
    rw [mem_unitaryCohomKernel_iff, Fin.prod_univ_two]
    constructor
    · intro h
      rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;>
        rcases Int.units_eq_one_or (ε 1) with h1 | h1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · simp [h0, h1] at h
      · simp [h0, h1] at h
      · right; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl) <;> decide
  have hfib_iff : ∀ ε : Fin 2 → ℤˣ,
      ε 0 * ε 1 = -1 ↔ ε = ![1, -1] ∨ ε = ![-1, 1] := fun ε ↦ by
    constructor
    · intro h
      rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;>
        rcases Int.units_eq_one_or (ε 1) with h1 | h1
      · simp [h0, h1] at h
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
      · simp [h0, h1] at h
    · rintro (rfl | rfl) <;> decide
  have hcard_ker : Fintype.card (unitaryCohomKernel (Fin 2)) = 2 := by
    simpa using card_unitaryCohomKernel_fin (r := 2) (by decide)
  have hcard_fib : Fintype.card {ε : Fin 2 → ℤˣ // ε 0 * ε 1 = -1} = 2 := by
    let e : Bool ≃ {ε : Fin 2 → ℤˣ // ε 0 * ε 1 = -1} :=
      { toFun := fun b ↦ if b then ⟨![1, -1], by decide⟩ else ⟨![-1, 1], by decide⟩
        invFun := fun x ↦ x.1 0 == 1
        left_inv := fun b ↦ by cases b <;> decide
        right_inv := fun ⟨ε, hε⟩ ↦ by
          apply Subtype.ext
          rcases (hfib_iff ε).mp hε with rfl | rfl <;> simp }
    rw [← Fintype.card_congr e]
    decide
  exact ⟨hcard_ker, hker_iff, hcard_fib, hfib_iff⟩

private theorem norm_four_padic3 : ‖(4 : ℚ_[3])‖ = 1 := by
  have h1 : padicNormE (4 : ℚ_[3]) = padicNorm 3 (4 : ℚ) := by
    simpa using padicNormE.eq_padic_norm' (p := 3) (4 : ℚ)
  have hval : padicValRat 3 (4 : ℚ) = 0 := by
    rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4)]
    rfl
  have hpnorm : padicNorm 3 (4 : ℚ) = 1 := by
    rw [padicNorm.eq_zpow_of_ne_zero (by norm_num), hval, neg_zero, zpow_zero]
  rw [← Padic.padicNormE.is_norm, h1, hpnorm]
  norm_num

private theorem quadraticConjAlgEquiv_fixed_mem_range {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (a : F) (x : QuadraticAlgebra F a 0) (hx : quadraticConjAlgEquiv a x = x) :
    x ∈ Set.range (algebraMap F (QuadraticAlgebra F a 0)) := by
  have him := congrArg QuadraticAlgebra.im hx
  rw [quadraticConjAlgEquiv_apply, QuadraticAlgebra.im_star] at him
  have him0 : x.im = 0 :=
    (mul_eq_zero.mp (show (2 : F) * x.im = 0 by linear_combination -him)).resolve_left h2
  refine ⟨x.re, ?_⟩
  ext
  · simp
  · simp [him0]

private theorem twistedNorm_and_discriminant_padic3 :
    let E₃ := QuadraticAlgebra ℚ_[3] (-1) 0
    let σ := quadraticConjAlgEquiv (-1 : ℚ_[3])
    let hσ := quadraticConjAlgEquiv_involutive (-1 : ℚ_[3])
    let hqs : Fin 2 → E₃ := ![1, -1]
    let hh_ne : ∀ i, hqs i ≠ 0 := fun i ↦ by fin_cases i <;> simp [hqs]
    let hh_fix : ∀ i, σ (hqs i) = hqs i := fun i ↦ by
      fin_cases i
      · exact map_one σ
      · exact (map_neg σ 1).trans (congrArg Neg.neg (map_one σ))
    let H_qs : GL (Fin 2) E₃ := diagonalGL hqs hh_ne
    let hH_qs : (H_qs.1.map σ)ᵀ = H_qs.1 :=
      diagonalGL_hermitian σ.toRingEquiv hqs hh_ne hh_fix
    let γ₁ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1 :=
      ⟨diagonalGL hqs hh_ne, by
        rw [coe_diagonalGL]
        exact diagonalGL_mem_unitaryGroup σ.toRingEquiv hqs hqs hh_ne
          (fun i ↦ by fin_cases i <;> (change σ (hqs _) * hqs _ = 1; rw [hh_fix]; simp [hqs]))⟩
    let ω : E₃ := ⟨0, 1⟩
    let hω : ω ≠ 0 := fun h0 ↦ by
      have him := congrArg QuadraticAlgebra.im h0
      norm_num [ω] at him
    let δ : GL (Fin 2) E₃ :=
      diagonalGL ![1, ω] (fun i ↦ by fin_cases i <;> simp [hω])
    unitaryBaseChangeInvolution σ hσ H_qs hH_qs δ = δ ∧
      twistedNorm (unitaryBaseChangeInvolution σ hσ H_qs hH_qs) δ = γ₁.1 ∧
      twistedWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ hσ H_qs hH_qs δ = 1 ∧
      unitaryWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ H_qs γ₁.1 γ₁.2 = 1 := by
  intro E₃ σ hσ hqs hh_ne hh_fix H_qs hH_qs γ₁ ω hω δ
  have hω_sq : ω * ω = -1 :=
    eq_neg_of_add_eq_zero_left (by
      change ((⟨0, 1⟩ : QuadraticAlgebra ℚ_[3] (-1) 0) * ⟨0, 1⟩ + 1) = 0
      ext <;> simp)
  have hσω : σ ω = -ω := by
    rw [quadraticConjAlgEquiv_apply]
    exact eq_neg_of_add_eq_zero_left (by
      change (star (⟨0, 1⟩ : QuadraticAlgebra ℚ_[3] (-1) 0) + ⟨0, 1⟩) = 0
      ext <;> simp)
  have hθδ : unitaryBaseChangeInvolution σ hσ H_qs hH_qs δ = δ := by
    have hst : (sigmaTransposeGL σ.toRingHom δ)⁻¹ = δ := by
      apply inv_eq_of_mul_eq_one_right
      apply Units.ext
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [δ, coe_sigmaTransposeGL, Matrix.mul_apply, Fin.sum_univ_two, hσω, hω_sq]
    rw [unitaryBaseChangeInvolution_apply]
    apply Units.ext
    rw [hst]
    simp only [H_qs, δ, Units.val_mul, coe_diagonalGL, coe_diagonalGL_inv,
      Matrix.diagonal_mul_diagonal]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [hqs]
  have hnormδ : twistedNorm (unitaryBaseChangeInvolution σ hσ H_qs hH_qs) δ = γ₁.1 := by
    rw [twistedNorm_def, hθδ]
    apply Units.ext
    simp only [δ, γ₁, Units.val_mul, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [hqs, hω_sq]
  have hdisc : unitaryWeylDiscriminant σ H_qs γ₁.1 γ₁.2 = (4 : ℚ_[3]) := by
    have hη : ∃ η : E₃, η ≠ 0 ∧ σ η = -η := ⟨ω, hω, hσω⟩
    have hdiag := unitaryWeylDiscriminant_diagonal σ hσ H_qs hH_qs
      (by norm_num : (2 : ℚ_[3]) ≠ 0) hη
      (quadraticConjAlgEquiv_fixed_mem_range (by norm_num) (-1 : ℚ_[3]))
      γ₁.1 γ₁.2 rfl (fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso
          change (1 : E₃) = -1 at hij
          exact quadraticNegOnePadic3_two_ne_zero (by linear_combination hij)
        · exfalso
          change (-1 : E₃) = 1 at hij
          exact quadraticNegOnePadic3_two_ne_zero (by linear_combination -hij)
        · rfl)
    apply FaithfulSMul.algebraMap_injective ℚ_[3] E₃
    rw [hdiag, Fin.prod_univ_two]
    have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_singleton]
    simp only [hqs, Matrix.cons_val_zero, Matrix.cons_val_one, inv_neg, inv_one, mul_neg,
      mul_one, sub_neg_eq_add]
    rw [map_ofNat]
    norm_num
  have hfac_γ : unitaryWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ H_qs γ₁.1 γ₁.2 = 1 := by
    rw [unitaryWeylDiscriminantFactor_def, hdisc, padicRealAbsoluteValue_apply,
      norm_four_padic3, Real.sqrt_one]
  have hfac_δ :
      twistedWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ hσ H_qs hH_qs δ = 1 := by
    have hη : ∃ η : E₃, η ≠ 0 ∧ σ η = -η := ⟨ω, hω, hσω⟩
    have hγmem : twistedNorm (unitaryBaseChangeInvolution σ hσ H_qs hH_qs) δ ∈
        BruhatTits.unitaryGroup σ.toRingHom H_qs.1 := hnormδ ▸ γ₁.2
    rw [twistedWeylDiscriminantFactor_eq_unitaryWeylDiscriminantFactor
      (padicRealAbsoluteValue 3) σ hσ H_qs hH_qs (by norm_num) hη δ hγmem]
    have heq : unitaryWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ H_qs
        (twistedNorm (unitaryBaseChangeInvolution σ hσ H_qs hH_qs) δ) hγmem =
        unitaryWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ H_qs γ₁.1 γ₁.2 := by
      simp only [unitaryWeylDiscriminantFactor_def]
      congr 2
      simp only [hnormδ]
    rw [heq, hfac_γ]
  exact ⟨hθδ, hnormδ, hfac_δ, hfac_γ⟩

/-- **Stable-conjugation invariance of `unitaryWeylDiscriminant`**: if `γ₂ = g⁻¹ * γ₁ * g` in
`GL_n(E)` with `γ₁, γ₂ ∈ U(σ, H)`, then `D_{U(σ, H)}(γ₂) = D_{U(σ, H)}(γ₁)`. -/
theorem unitaryWeylDiscriminant_conj {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] {n : ℕ}
    (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ) (H : GL (Fin n) E) (hH : (H.1.map σ)ᵀ = H.1)
    (h2 : (2 : F) ≠ 0) (hη : ∃ η : E, η ≠ 0 ∧ σ η = -η)
    (hfixed : ∀ x : E, σ x = x → x ∈ Set.range (algebraMap F E))
    {γ₁ γ₂ : GL (Fin n) E} (hγ₁ : γ₁ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1)
    (hγ₂ : γ₂ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1)
    (g : GL (Fin n) E) (hg : g⁻¹ * γ₁ * g = γ₂) :
    unitaryWeylDiscriminant σ H γ₂ hγ₂ = unitaryWeylDiscriminant σ H γ₁ hγ₁ := by
  apply FaithfulSMul.algebraMap_injective F E
  rw [algebraMap_unitaryWeylDiscriminant σ hσ H hH h2 hη hfixed γ₂ hγ₂,
    algebraMap_unitaryWeylDiscriminant σ hσ H hH h2 hη hfixed γ₁ hγ₁]
  let f₁ : Matrix (Fin n) (Fin n) E →ₗ[E] Matrix (Fin n) (Fin n) E :=
    LinearMap.id - adjointEndE γ₁
  let f₂ : Matrix (Fin n) (Fin n) E →ₗ[E] Matrix (Fin n) (Fin n) E :=
    LinearMap.id - adjointEndE γ₂
  have hg1 : g.1 * (g⁻¹).1 = 1 := by exact_mod_cast Units.mul_inv g
  have hg2 : (g⁻¹).1 * g.1 = 1 := by exact_mod_cast Units.inv_mul g
  let φ : Matrix (Fin n) (Fin n) E ≃ₗ[E] Matrix (Fin n) (Fin n) E :=
    { toFun := fun X ↦ (g⁻¹).1 * X * g.1
      invFun := fun X ↦ g.1 * X * (g⁻¹).1
      map_add' := fun X Y ↦ by simp [mul_add, add_mul]
      map_smul' := fun c X ↦ by simp
      left_inv := fun X ↦ by
        calc g.1 * ((g⁻¹).1 * X * g.1) * (g⁻¹).1
            = (g.1 * (g⁻¹).1) * X * (g.1 * (g⁻¹).1) := by simp [mul_assoc]
          _ = X := by rw [hg1]; simp
      right_inv := fun X ↦ by
        calc (g⁻¹).1 * (g.1 * X * (g⁻¹).1) * g.1
            = ((g⁻¹).1 * g.1) * X * ((g⁻¹).1 * g.1) := by simp [mul_assoc]
          _ = X := by rw [hg2]; simp }
  have hconj : ∀ X, f₂ (φ X) = φ (f₁ X) := fun X ↦ by
    simp only [f₁, f₂, LinearMap.sub_apply, LinearMap.id_apply, adjointEndE_apply, φ,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hγ₂v : γ₂.1 = (g⁻¹).1 * γ₁.1 * g.1 := by rw [← hg]; simp [Units.val_mul]
    have hγ₂i : (γ₂⁻¹).1 = (g⁻¹).1 * (γ₁⁻¹).1 * g.1 := by
      have : γ₂⁻¹ = g⁻¹ * γ₁⁻¹ * g := by rw [← hg]; group
      rw [this]; simp [Units.val_mul]
    rw [hγ₂v, hγ₂i, mul_sub, sub_mul]
    congr 1
    calc (g⁻¹).1 * γ₁.1 * g.1 * ((g⁻¹).1 * X * g.1) * ((g⁻¹).1 * (γ₁⁻¹).1 * g.1)
        = (g⁻¹).1 * γ₁.1 * (g.1 * (g⁻¹).1) * X * (g.1 * (g⁻¹).1) * (γ₁⁻¹).1 * g.1 := by
            simp [mul_assoc]
      _ = (g⁻¹).1 * (γ₁.1 * X * (γ₁⁻¹).1) * g.1 := by rw [hg1]; simp [mul_assoc]
  let φQ : (Matrix (Fin n) (Fin n) E ⧸ LinearMap.ker f₁) ≃ₗ[E]
      (Matrix (Fin n) (Fin n) E ⧸ LinearMap.ker f₂) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ (LinearMap.ker f₁) (LinearMap.ker f₂) φ.toLinearMap
        (fun X hX ↦ by
          rw [Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_coe, hconj,
            LinearMap.mem_ker.mp hX, map_zero]))
      (Submodule.mapQ (LinearMap.ker f₂) (LinearMap.ker f₁) φ.symm.toLinearMap
        (fun Y hY ↦ by
          rw [Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_coe]
          apply φ.injective
          rw [← hconj, φ.apply_symm_apply, LinearMap.mem_ker.mp hY, map_zero]))
      (by ext X; simp)
      (by ext X; simp)
  have hconjQ : Submodule.mapQ (LinearMap.ker f₂) (LinearMap.ker f₂) f₂
        (fun _ hx ↦ by change f₂ (f₂ _) = 0; rw [LinearMap.mem_ker.mp hx, map_zero]) =
      φQ.toLinearMap.comp
        ((Submodule.mapQ (LinearMap.ker f₁) (LinearMap.ker f₁) f₁
          (fun _ hx ↦ by change f₁ (f₁ _) = 0; rw [LinearMap.mem_ker.mp hx, map_zero])).comp
            φQ.symm.toLinearMap) := by
    ext X
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, φQ, LinearEquiv.symm_ofLinearMap,
      LinearEquiv.coe_ofLinearMap]
    have hX := hconj (φ.symm X)
    rw [φ.apply_symm_apply] at hX
    exact congrArg Submodule.Quotient.mk hX
  rw [hconjQ, LinearMap.det_conj]

/-- **Complete Local $p$-adic Unitary Endoscopy Witness over $\mathbb{Q}_3(\sqrt{-1}) /
\mathbb{Q}_3$**: instantiates all 7 structural pillars simultaneously for quasi-split
$U(1, 1)(\mathbb{Q}_3)$ and its anisotropic inner form $U(2)(\mathbb{Q}_3)$ under standard Lean
axioms:
1. Regular elliptic centralizer torus $T \simeq E_3^1 \times E_3^1$.
2. Local Galois cohomology $H^1(\Gamma_2, T) \simeq (\mathbb{Z}^\times)^2$ of cardinality `4`.
3. Cohomology kernel $\mathcal{D}(T/\mathbb{Q}_3) = \{(1, 1), (-1, -1)\}$ of cardinality `2`
   and nontrivial fiber $\{(1, -1), (-1, 1)\}$ of cardinality `2`.
4. Explicit stably conjugate, non-rationally-conjugate pair $(\gamma_1, \gamma_2)$ in
   quasi-split $U(1, 1)(\mathbb{Q}_3)$ with $g_{\mathrm{qs}} \theta(g_{\mathrm{qs}})^{-1} =
   \mathrm{diag}(3, 3)$ and local sign $(-1, -1) \neq (1, 1)$.
5. Explicit anisotropic form $H_{\mathrm{aniso}} = \mathrm{diag}(1, 3)$ and stably conjugate,
   non-rationally-conjugate pair $(\gamma_{1,a}, \gamma_{2,a})$ in $U(2)(\mathbb{Q}_3)$
   with $g_{\mathrm{aniso}} \theta(g_{\mathrm{aniso}})^{-1} = \mathrm{diag}(3, 3)$.
6. Exact $SO_\gamma$, $O_\gamma^\kappa$, and Fourier recovery for $\kappa = (1, -1)$, plus
   Dirac orbit-measure separation on `{γ₁}` vs `{γ₁, γ₂}`.
7. Explicit twisted norm match $N_\theta(\mathrm{diag}(1, \omega)) = \mathrm{diag}(1, -1)$
   with matching Weyl discriminant factors
   $|D_{G,\theta}(\delta)|_{\mathbb{Q}_3}^{1/2} = |D_{U(1,1)}(\gamma_1)|_{\mathbb{Q}_3}^{1/2} =
     1$. -/
private theorem witness_padic3_u11_and_u2_endoscopy :
    let _ : Fact (∀ r : ℚ_[3], r ^ 2 ≠ (-1 : ℚ_[3]) + 0 * r) :=
      ⟨sq_ne_neg_one_add_zero_mul_padic3⟩
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let _ : Fintype {ε : Fin 2 → ℤˣ // ε 0 * ε 1 = -1} := Fintype.ofFinite _
    let E₃ := QuadraticAlgebra ℚ_[3] (-1) 0
    let σ := quadraticConjAlgEquiv (-1 : ℚ_[3])
    let hσ := quadraticConjAlgEquiv_involutive (-1 : ℚ_[3])
    let hqs : Fin 2 → E₃ := ![1, -1]
    let han : Fin 2 → E₃ := ![1, 3]
    let hhqs_ne : ∀ i, hqs i ≠ 0 := fun i ↦ by fin_cases i <;> simp [hqs]
    let hhan_ne : ∀ i, han i ≠ 0 := fun i ↦ by
      fin_cases i
      · simp [han]
      · exact quadraticNegOnePadic3_three_ne_zero
    let hhqs_fix : ∀ i, σ (hqs i) = hqs i := fun i ↦ by
      fin_cases i
      · exact map_one σ
      · exact (map_neg σ 1).trans (congrArg Neg.neg (map_one σ))
    let H_qs : GL (Fin 2) E₃ := diagonalGL hqs hhqs_ne
    let H_aniso : GL (Fin 2) E₃ := diagonalGL han hhan_ne
    let hH_qs : (H_qs.1.map σ)ᵀ = H_qs.1 :=
      diagonalGL_hermitian σ.toRingEquiv hqs hhqs_ne hhqs_fix
    let γ₁ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1 :=
      ⟨diagonalGL hqs hhqs_ne, by
        rw [coe_diagonalGL]
        exact diagonalGL_mem_unitaryGroup σ.toRingEquiv hqs hqs hhqs_ne
          (fun i ↦ by fin_cases i <;> (change σ (hqs _) * hqs _ = 1; rw [hhqs_fix]; simp [hqs]))⟩
    let γ₁_a : BruhatTits.unitaryGroup σ.toRingHom H_aniso.1 :=
      ⟨diagonalGL hqs hhqs_ne, by
        rw [coe_diagonalGL]
        exact diagonalGL_mem_unitaryGroup σ.toRingEquiv han hqs hhqs_ne
          (fun i ↦ by fin_cases i <;> (change σ (hqs _) * hqs _ = 1; rw [hhqs_fix]; simp [hqs]))⟩
    let _ : TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H_qs.1) := ⊥
    -- 1. Centralizer torus isomorphism
    Nonempty (unitaryCentralizer σ.toRingHom H_qs.1 γ₁ ≃*
        (Fin 2 → involutionNormOne σ.toRingEquiv)) ∧
    -- 2. Local Galois cohomology of rank-2 elliptic torus
    (Nat.card (NonabelianH1 (Multiplicative (ZMod 2))
        (Fin 2 → WithNormOneAction (quadraticConj (-1 : ℚ_[3]))
          (quadraticConj_involutive (-1 : ℚ_[3])))) = 4) ∧
    -- 3. Kernel and nontrivial fiber cardinalities & explicit elements
    (Fintype.card (unitaryCohomKernel (Fin 2)) = 2 ∧
      (∀ ε : Fin 2 → ℤˣ, ε ∈ unitaryCohomKernel (Fin 2) ↔ ε = ![1, 1] ∨ ε = ![-1, -1]) ∧
      Fintype.card {ε : Fin 2 → ℤˣ // ε 0 * ε 1 = -1} = 2 ∧
      (∀ ε : Fin 2 → ℤˣ, ε 0 * ε 1 = -1 ↔ ε = ![1, -1] ∨ ε = ![-1, 1])) ∧
    -- 4. Quasi-split U(1, 1)(ℚ_[3]): two stably conjugate, non-rationally-conjugate orbits
    (∃ γ₂ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1,
      IsUnitaryStablyConjugate σ.toRingHom H_qs.1 γ₁ γ₂ ∧
      ¬ IsUnitaryRationallyConjugate σ.toRingHom H_qs.1 γ₁ γ₂ ∧
      γ₁ ≠ γ₂ ∧
      -- 6b. Concrete test-function separation via Dirac orbit measures on {γ₁} vs {γ₁, γ₂}
      let d₁ : unitaryCohomKernel (Fin 2) := ⟨![1, 1], mem_unitaryCohomKernel_iff.mpr (by decide)⟩
      let d₂ : unitaryCohomKernel (Fin 2) :=
        ⟨![-1, -1], mem_unitaryCohomKernel_iff.mpr (by decide)⟩
      let κ_end : (Fin 2 → ℤˣ) ⧸ dualCenterDiag (Fin 2) := QuotientGroup.mk ![1, -1]
      let μ₁ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ₁)))
          (borel _) :=
        @Measure.dirac _ (borel _)
          (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ₁)) 1)
      let μ₂ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ₂)))
          (borel _) :=
        @Measure.dirac _ (borel _)
          (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ₂)) 1)
      let f₁ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1 → ℂ :=
        Set.indicator ({γ₁} : Set _) (fun _ ↦ 1)
      let f₁₂ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1 → ℂ :=
        Set.indicator ({γ₁, γ₂} : Set _) (fun _ ↦ 1)
      let O₁ : unitaryCohomKernel (Fin 2) → ℂ := fun d ↦
        if d = d₁ then unitaryNormalizedOrbitalIntegral (padicRealAbsoluteValue 3) σ H_qs γ₁ f₁ μ₁
        else unitaryNormalizedOrbitalIntegral (padicRealAbsoluteValue 3) σ H_qs γ₂ f₁ μ₂
      let O₁₂ : unitaryCohomKernel (Fin 2) → ℂ := fun d ↦
        if d = d₁ then unitaryNormalizedOrbitalIntegral (padicRealAbsoluteValue 3) σ H_qs γ₁ f₁₂ μ₁
        else unitaryNormalizedOrbitalIntegral (padicRealAbsoluteValue 3) σ H_qs γ₂ f₁₂ μ₂
      O₁ d₁ = 1 ∧ O₁ d₂ = 0 ∧
        kottwitzStableOrbital (fun _ ↦ 1) O₁ = 1 ∧
        unitaryKappaOrbital (fun _ ↦ 1) O₁ κ_end = 1 ∧
      O₁₂ d₁ = 1 ∧ O₁₂ d₂ = 1 ∧
        kottwitzStableOrbital (fun _ ↦ 1) O₁₂ = 2 ∧
        unitaryKappaOrbital (fun _ ↦ 1) O₁₂ κ_end = 0) ∧
    -- 5. Anisotropic U(2)(ℚ_[3]): anisotropy + two stably conjugate, non-rationally-conjugate
    -- orbits
    ((∀ x y : E₃, (x ≠ 0 ∨ y ≠ 0) → σ x * x + (3 : E₃) * (σ y * y) ≠ 0) ∧
      ∃ γ₂_a : BruhatTits.unitaryGroup σ.toRingHom H_aniso.1,
        γ₂_a.1 = diagonalGL ![(-1 : E₃), 1] (fun i ↦ by fin_cases i <;> simp) ∧
        IsUnitaryStablyConjugate σ.toRingHom H_aniso.1 γ₁_a γ₂_a ∧
        ¬ IsUnitaryRationallyConjugate σ.toRingHom H_aniso.1 γ₁_a γ₂_a) ∧
    -- 6a. Exact SO, O^κ, and Fourier recovery identities for κ = ![1, -1]
    (∀ O : unitaryCohomKernel (Fin 2) → ℂ,
      let d₁ : unitaryCohomKernel (Fin 2) := ⟨![1, 1], mem_unitaryCohomKernel_iff.mpr (by decide)⟩
      let d₂ : unitaryCohomKernel (Fin 2) :=
        ⟨![-1, -1], mem_unitaryCohomKernel_iff.mpr (by decide)⟩
      let κ_end : (Fin 2 → ℤˣ) ⧸ dualCenterDiag (Fin 2) := QuotientGroup.mk ![1, -1]
      kottwitzStableOrbital (fun _ ↦ 1) O = O d₁ + O d₂ ∧
        unitaryKappaOrbital (fun _ ↦ 1) O κ_end = O d₁ - O d₂ ∧
        O d₁ = (kottwitzStableOrbital (fun _ ↦ 1) O +
          unitaryKappaOrbital (fun _ ↦ 1) O κ_end) / 2 ∧
        O d₂ = (kottwitzStableOrbital (fun _ ↦ 1) O -
          unitaryKappaOrbital (fun _ ↦ 1) O κ_end) / 2) ∧
    -- 7. Explicit twisted norm match and Weyl discriminant factors = 1
    (∃ δ : GL (Fin 2) E₃,
      unitaryBaseChangeInvolution σ hσ H_qs hH_qs δ = δ ∧
      twistedNorm (unitaryBaseChangeInvolution σ hσ H_qs hH_qs) δ = γ₁.1 ∧
      twistedWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ hσ H_qs hH_qs δ = 1 ∧
      unitaryWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ H_qs γ₁.1 γ₁.2 = 1) := by
  let _ : Fact (∀ r : ℚ_[3], r ^ 2 ≠ (-1 : ℚ_[3]) + 0 * r) :=
    ⟨sq_ne_neg_one_add_zero_mul_padic3⟩
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let _ : Fintype {ε : Fin 2 → ℤˣ // ε 0 * ε 1 = -1} := Fintype.ofFinite _
  let E₃ := QuadraticAlgebra ℚ_[3] (-1) 0
  let σ := quadraticConjAlgEquiv (-1 : ℚ_[3])
  let hσ := quadraticConjAlgEquiv_involutive (-1 : ℚ_[3])
  let hqs : Fin 2 → E₃ := ![1, -1]
  let han : Fin 2 → E₃ := ![1, 3]
  have hhqs_ne : ∀ i, hqs i ≠ 0 := fun i ↦ by fin_cases i <;> simp [hqs]
  have hhan_ne : ∀ i, han i ≠ 0 := fun i ↦ by
    fin_cases i
    · simp [han]
    · exact quadraticNegOnePadic3_three_ne_zero
  have hhqs_fix : ∀ i, σ (hqs i) = hqs i := fun i ↦ by
    fin_cases i
    · exact map_one σ
    · exact (map_neg σ 1).trans (congrArg Neg.neg (map_one σ))
  have hhan_fix : ∀ i, σ (han i) = han i := fun i ↦ by
    fin_cases i
    · exact map_one σ
    · exact map_ofNat σ 3
  let H_qs : GL (Fin 2) E₃ := diagonalGL hqs hhqs_ne
  let H_aniso : GL (Fin 2) E₃ := diagonalGL han hhan_ne
  have hH_qs : (H_qs.1.map σ)ᵀ = H_qs.1 :=
    diagonalGL_hermitian σ.toRingEquiv hqs hhqs_ne hhqs_fix
  have hH_aniso : (H_aniso.1.map σ)ᵀ = H_aniso.1 :=
    diagonalGL_hermitian σ.toRingEquiv han hhan_ne hhan_fix
  let γ₁ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1 :=
    ⟨diagonalGL hqs hhqs_ne, by
      rw [coe_diagonalGL]
      exact diagonalGL_mem_unitaryGroup σ.toRingEquiv hqs hqs hhqs_ne
        (fun i ↦ by fin_cases i <;> (change σ (hqs _) * hqs _ = 1; rw [hhqs_fix]; simp [hqs]))⟩
  let γ₁_a : BruhatTits.unitaryGroup σ.toRingHom H_aniso.1 :=
    ⟨diagonalGL hqs hhqs_ne, by
      rw [coe_diagonalGL]
      exact diagonalGL_mem_unitaryGroup σ.toRingEquiv han hqs hhqs_ne
        (fun i ↦ by fin_cases i <;> (change σ (hqs _) * hqs _ = 1; rw [hhqs_fix]; simp [hqs]))⟩
  let _ : TopologicalSpace (BruhatTits.unitaryGroup σ.toRingHom H_qs.1) := ⊥
  have hmeas_disc : ∀ γ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1,
      @MeasurableSingletonClass
        (Quotient (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ))) (borel _) :=
    fun γ ↦ by
      let _ : MeasurableSpace
          (Quotient (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ))) := borel _
      have _ : DiscreteTopology
          (Quotient (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ))) :=
        ⟨eq_bot_iff.mpr fun _ _ ↦ isOpen_coinduced.mpr trivial⟩
      have _ : BorelSpace
          (Quotient (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ))) := ⟨rfl⟩
      infer_instance
  -- Part 1: Centralizer torus
  have hpart1 : Nonempty (unitaryCentralizer σ.toRingHom H_qs.1 γ₁ ≃*
      (Fin 2 → involutionNormOne σ.toRingEquiv)) := by
    have hinj : Function.Injective hqs := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        change (1 : E₃) = -1 at hij
        have h20 : (2 : E₃) = 0 := by linear_combination hij
        exact quadraticNegOnePadic3_two_ne_zero h20
      · exfalso
        change (-1 : E₃) = 1 at hij
        have h20 : (2 : E₃) = 0 := by linear_combination -hij
        exact quadraticNegOnePadic3_two_ne_zero h20
      · rfl
    exact ⟨diagonalUnitaryCentralizerEquiv σ.toRingEquiv hqs hhqs_ne hqs hinj
      (fun i ↦ by fin_cases i <;> (change σ (hqs _) * hqs _ = 1; rw [hhqs_fix]; simp [hqs]))⟩
  -- Part 2: Local H¹ cardinality
  have hpart2 : Nat.card (NonabelianH1 (Multiplicative (ZMod 2))
      (Fin 2 → WithNormOneAction (quadraticConj (-1 : ℚ_[3]))
        (quadraticConj_involutive (-1 : ℚ_[3])))) = 4 := by
    simpa using card_h1LocalNormOnePi (F := ℚ_[3]) (r := 2) (by norm_num)
      (fun _ : Fin 2 ↦ (-1 : ℚ_[3]ˣ)) (fun _ ↦ index_quadraticNormSubgroup_neg_one_padic3)
  -- Part 3: Kernel and fiber
  have hpart3 := fin2_kernel_and_nontrivial_fiber
  -- Part 6a: General Fin 2 Fourier recovery for κ = ![1, -1]
  have hpart6a : ∀ O : unitaryCohomKernel (Fin 2) → ℂ,
      let d₁ : unitaryCohomKernel (Fin 2) := ⟨![1, 1], mem_unitaryCohomKernel_iff.mpr (by decide)⟩
      let d₂ : unitaryCohomKernel (Fin 2) :=
        ⟨![-1, -1], mem_unitaryCohomKernel_iff.mpr (by decide)⟩
      let κ_end : (Fin 2 → ℤˣ) ⧸ dualCenterDiag (Fin 2) := QuotientGroup.mk ![1, -1]
      kottwitzStableOrbital (fun _ ↦ 1) O = O d₁ + O d₂ ∧
        unitaryKappaOrbital (fun _ ↦ 1) O κ_end = O d₁ - O d₂ ∧
        O d₁ = (kottwitzStableOrbital (fun _ ↦ 1) O +
          unitaryKappaOrbital (fun _ ↦ 1) O κ_end) / 2 ∧
        O d₂ = (kottwitzStableOrbital (fun _ ↦ 1) O -
          unitaryKappaOrbital (fun _ ↦ 1) O κ_end) / 2 := fun O ↦ by
    intro d₁ d₂ κ_end
    have hdne : d₁ ≠ d₂ := by decide
    have huniv : (Finset.univ : Finset (unitaryCohomKernel (Fin 2))) = {d₁, d₂} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hpart3.2.1 x.1 |>.mp x.2 with hx | hx
      · left; exact Subtype.ext hx
      · right; exact Subtype.ext hx
    have hSO : kottwitzStableOrbital (fun _ ↦ 1) O = O d₁ + O d₂ := by
      rw [kottwitzStableOrbital_eq_sum, huniv, Finset.sum_pair hdne]
      simp
    have hK : unitaryKappaOrbital (fun _ ↦ 1) O κ_end = O d₁ - O d₂ := by
      rw [unitaryKappaOrbital_mk, huniv, Finset.sum_pair hdne]
      have hp1 : ((tateNakayamaPairing (![1, -1] : Fin 2 → ℤˣ) d₁.1 : ℂˣ) : ℂ) = 1 := by
        rw [tateNakayamaPairing_def, Fin.prod_univ_two]
        simp [d₁, signPairing_one_right]
      have hp2 : ((tateNakayamaPairing (![1, -1] : Fin 2 → ℤˣ) d₂.1 : ℂˣ) : ℂ) = -1 := by
        rw [tateNakayamaPairing_def, Fin.prod_univ_two]
        simp [d₂, signPairing_neg_one_right]
      rw [hp1, hp2]
      simp only [Units.val_one, Int.cast_one, one_mul]
      ring
    refine ⟨hSO, hK, ?_, ?_⟩
    · rw [hSO, hK]; ring
    · rw [hSO, hK]; ring
  -- Part 7: Twisted norm match and discriminant factors = 1
  have hpart7_raw := twistedNorm_and_discriminant_padic3
  let ω : E₃ := ⟨0, 1⟩
  have hω : ω ≠ 0 := fun h0 ↦ by
    have him := congrArg QuadraticAlgebra.im h0
    norm_num [ω] at him
  have hpart7 : ∃ δ : GL (Fin 2) E₃,
      unitaryBaseChangeInvolution σ hσ H_qs hH_qs δ = δ ∧
      twistedNorm (unitaryBaseChangeInvolution σ hσ H_qs hH_qs) δ = γ₁.1 ∧
      twistedWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ hσ H_qs hH_qs δ = 1 ∧
      unitaryWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ H_qs γ₁.1 γ₁.2 = 1 :=
    ⟨diagonalGL ![1, ω] (fun i ↦ by fin_cases i <;> simp [hω]), hpart7_raw⟩
  -- Part 4 + 6b: Quasi-split U(1, 1)(ℚ_[3]) explicit second orbit & Dirac separation
  have h3ne : (3 : E₃) ≠ 0 := quadraticNegOnePadic3_three_ne_zero
  let g_qs_mat : Matrix (Fin 2) (Fin 2) E₃ := Matrix.of ![![2, 1], ![1, 2]]
  let g_qs_inv : Matrix (Fin 2) (Fin 2) E₃ := Matrix.of ![![2 / 3, -(1 / 3)], ![-(1 / 3), 2 / 3]]
  have hg_qs_val : g_qs_mat * g_qs_inv = 1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [g_qs_mat, g_qs_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h3ne] <;> ring
  have hg_qs_inv : g_qs_inv * g_qs_mat = 1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [g_qs_mat, g_qs_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h3ne] <;> ring
  let g_qs : GL (Fin 2) E₃ := ⟨g_qs_mat, g_qs_inv, hg_qs_val, hg_qs_inv⟩
  have hg_qs_ratio : g_qs * (unitaryTwistAut σ.toRingEquiv hσ H_qs hH_qs g_qs)⁻¹ =
      diagonalGL (fun _ : Fin 2 ↦ (3 : E₃)) (fun _ ↦ h3ne) := by
    rw [unitaryTwistAut_apply]
    have hst_g : (sigmaTransposeGL (σ.toRingEquiv : E₃ →+* E₃) g_qs).1 = g_qs.1 := by
      rw [coe_sigmaTransposeGL]
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [g_qs, g_qs_mat, map_ofNat]
    have hinv_twist :
        (H_qs⁻¹ * (sigmaTransposeGL (σ.toRingEquiv : E₃ →+* E₃) g_qs)⁻¹ * H_qs : GL (Fin 2) E₃)⁻¹ =
        H_qs⁻¹ * sigmaTransposeGL (σ.toRingEquiv : E₃ →+* E₃) g_qs * H_qs := by group
    rw [hinv_twist]
    apply Units.ext
    simp only [Units.val_mul, hst_g, H_qs, g_qs, coe_diagonalGL, coe_diagonalGL_inv]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [g_qs_mat, hqs, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hγ₂_mem : g_qs⁻¹ * γ₁.1 * g_qs ∈ BruhatTits.unitaryGroup σ.toRingHom H_qs.1 :=
    conj_mem_unitary_of_scalar_twist_ratio σ.toRingEquiv hσ H_qs hH_qs γ₁ g_qs 3 h3ne hg_qs_ratio
  let γ₂ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1 := ⟨g_qs⁻¹ * γ₁.1 * g_qs, hγ₂_mem⟩
  have hst_qs : IsUnitaryStablyConjugate σ.toRingHom H_qs.1 γ₁ γ₂ := ⟨g_qs, rfl⟩
  have hnotrat_qs : ¬ IsUnitaryRationallyConjugate σ.toRingHom H_qs.1 γ₁ γ₂ :=
    not_rationallyConjugate_of_diag_three hqs hhqs_ne hhqs_fix γ₁ γ₂ rfl g_qs rfl
      (fun _ ↦ h3ne) hg_qs_ratio
  have hne_qs : γ₁ ≠ γ₂ := fun h ↦ hnotrat_qs (h ▸ isUnitaryRationallyConjugate_refl _ _ γ₁)
  -- Discriminant factor of γ₂ equals that of γ₁ (hence 1) since γ₂ = g_qs⁻¹ γ₁ g_qs
  have hdisc_γ₂ :
      unitaryWeylDiscriminantFactor (padicRealAbsoluteValue 3) σ H_qs γ₂.1 γ₂.2 = 1 := by
    have hη : ∃ η : E₃, η ≠ 0 ∧ σ η = -η := ⟨ω, hω, by
      rw [quadraticConjAlgEquiv_apply]
      exact eq_neg_of_add_eq_zero_left (by
        change (star (⟨0, 1⟩ : QuadraticAlgebra ℚ_[3] (-1) 0) + ⟨0, 1⟩) = 0
        ext <;> simp)⟩
    have hdet_eq := unitaryWeylDiscriminant_conj σ hσ H_qs hH_qs (by norm_num) hη
      (quadraticConjAlgEquiv_fixed_mem_range (by norm_num) (-1 : ℚ_[3])) γ₁.2 γ₂.2 g_qs rfl
    rw [unitaryWeylDiscriminantFactor_def, hdet_eq, ← unitaryWeylDiscriminantFactor_def,
      hpart7_raw.2.2.2]
  have hpart4 : ∃ γ₂ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1,
      IsUnitaryStablyConjugate σ.toRingHom H_qs.1 γ₁ γ₂ ∧
      ¬ IsUnitaryRationallyConjugate σ.toRingHom H_qs.1 γ₁ γ₂ ∧
      γ₁ ≠ γ₂ ∧
      let d₁ : unitaryCohomKernel (Fin 2) := ⟨![1, 1], mem_unitaryCohomKernel_iff.mpr (by decide)⟩
      let d₂ : unitaryCohomKernel (Fin 2) :=
        ⟨![-1, -1], mem_unitaryCohomKernel_iff.mpr (by decide)⟩
      let κ_end : (Fin 2 → ℤˣ) ⧸ dualCenterDiag (Fin 2) := QuotientGroup.mk ![1, -1]
      let μ₁ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ₁)))
          (borel _) :=
        @Measure.dirac _ (borel _)
          (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ₁)) 1)
      let μ₂ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ₂)))
          (borel _) :=
        @Measure.dirac _ (borel _)
          (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut _) γ₂)) 1)
      let f₁ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1 → ℂ :=
        Set.indicator ({γ₁} : Set _) (fun _ ↦ 1)
      let f₁₂ : BruhatTits.unitaryGroup σ.toRingHom H_qs.1 → ℂ :=
        Set.indicator ({γ₁, γ₂} : Set _) (fun _ ↦ 1)
      let O₁ : unitaryCohomKernel (Fin 2) → ℂ := fun d ↦
        if d = d₁ then unitaryNormalizedOrbitalIntegral (padicRealAbsoluteValue 3) σ H_qs γ₁ f₁ μ₁
        else unitaryNormalizedOrbitalIntegral (padicRealAbsoluteValue 3) σ H_qs γ₂ f₁ μ₂
      let O₁₂ : unitaryCohomKernel (Fin 2) → ℂ := fun d ↦
        if d = d₁ then unitaryNormalizedOrbitalIntegral (padicRealAbsoluteValue 3) σ H_qs γ₁ f₁₂ μ₁
        else unitaryNormalizedOrbitalIntegral (padicRealAbsoluteValue 3) σ H_qs γ₂ f₁₂ μ₂
      O₁ d₁ = 1 ∧ O₁ d₂ = 0 ∧
        kottwitzStableOrbital (fun _ ↦ 1) O₁ = 1 ∧
        unitaryKappaOrbital (fun _ ↦ 1) O₁ κ_end = 1 ∧
      O₁₂ d₁ = 1 ∧ O₁₂ d₂ = 1 ∧
        kottwitzStableOrbital (fun _ ↦ 1) O₁₂ = 2 ∧
        unitaryKappaOrbital (fun _ ↦ 1) O₁₂ κ_end = 0 := by
    refine ⟨γ₂, hst_qs, hnotrat_qs, hne_qs, ?_⟩
    intro d₁ d₂ κ_end μ₁ μ₂ f₁ f₁₂ O₁ O₁₂
    have _ := hmeas_disc γ₁
    have _ := hmeas_disc γ₂
    have hdne : d₂ ≠ d₁ := by decide
    have hO1_1 : O₁ d₁ = 1 := by
      simp only [O₁, μ₁, ↓reduceIte]
      rw [unitaryNormalizedOrbitalIntegral_dirac, hpart7_raw.2.2.2]
      simp only [Complex.ofReal_one, one_mul, inv_one, mul_one, f₁]
      exact Set.indicator_of_mem (Set.mem_singleton γ₁) _
    have hO1_2 : O₁ d₂ = 0 := by
      simp only [O₁, μ₂, hdne, ↓reduceIte]
      rw [unitaryNormalizedOrbitalIntegral_dirac, hdisc_γ₂]
      simp only [Complex.ofReal_one, one_mul, inv_one, mul_one, f₁]
      exact Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne_qs.symm) _
    have hO12_1 : O₁₂ d₁ = 1 := by
      simp only [O₁₂, μ₁, ↓reduceIte]
      rw [unitaryNormalizedOrbitalIntegral_dirac, hpart7_raw.2.2.2]
      simp only [Complex.ofReal_one, one_mul, inv_one, mul_one, f₁₂]
      exact Set.indicator_of_mem (Set.mem_insert γ₁ {γ₂}) _
    have hO12_2 : O₁₂ d₂ = 1 := by
      simp only [O₁₂, μ₂, hdne, ↓reduceIte]
      rw [unitaryNormalizedOrbitalIntegral_dirac, hdisc_γ₂]
      simp only [Complex.ofReal_one, one_mul, inv_one, mul_one, f₁₂]
      exact Set.indicator_of_mem (Set.mem_insert_of_mem γ₁ (Set.mem_singleton γ₂)) _
    have hrec1 := hpart6a O₁
    have hrec12 := hpart6a O₁₂
    refine ⟨hO1_1, hO1_2, ?_, ?_, hO12_1, hO12_2, ?_, ?_⟩
    · rw [hrec1.1, hO1_1, hO1_2, add_zero]
    · rw [hrec1.2.1, hO1_1, hO1_2, sub_zero]
    · rw [hrec12.1, hO12_1, hO12_2]; norm_num
    · rw [hrec12.2.1, hO12_1, hO12_2, sub_self]
  -- Part 5: Anisotropic U(2)(ℚ_[3])
  let g_an_mat : Matrix (Fin 2) (Fin 2) E₃ := Matrix.of ![![0, 3], ![1, 0]]
  let g_an_inv : Matrix (Fin 2) (Fin 2) E₃ := Matrix.of ![![0, 1], ![1 / 3, 0]]
  have hg_an_val : g_an_mat * g_an_inv = 1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [g_an_mat, g_an_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hg_an_inv : g_an_inv * g_an_mat = 1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [g_an_mat, g_an_inv, Matrix.mul_apply, Fin.sum_univ_two]
  let g_an : GL (Fin 2) E₃ := ⟨g_an_mat, g_an_inv, hg_an_val, hg_an_inv⟩
  have hg_an_ratio : g_an * (unitaryTwistAut σ.toRingEquiv hσ H_aniso hH_aniso g_an)⁻¹ =
      diagonalGL (fun _ : Fin 2 ↦ (3 : E₃)) (fun _ ↦ h3ne) := by
    rw [unitaryTwistAut_apply]
    have hinv_twist :
        (H_aniso⁻¹ * (sigmaTransposeGL (σ.toRingEquiv : E₃ →+* E₃) g_an)⁻¹ * H_aniso :
          GL (Fin 2) E₃)⁻¹ =
        H_aniso⁻¹ * sigmaTransposeGL (σ.toRingEquiv : E₃ →+* E₃) g_an * H_aniso := by group
    rw [hinv_twist]
    apply Units.ext
    simp only [Units.val_mul, coe_sigmaTransposeGL, H_aniso, g_an, coe_diagonalGL,
      coe_diagonalGL_inv]
    have hσ3 : σ (3 : E₃) = 3 := map_ofNat σ 3
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [g_an_mat, han, Matrix.mul_apply, Fin.sum_univ_two, hσ3]
  have hγ₂a_mem : g_an⁻¹ * γ₁_a.1 * g_an ∈ BruhatTits.unitaryGroup σ.toRingHom H_aniso.1 :=
    conj_mem_unitary_of_scalar_twist_ratio σ.toRingEquiv hσ H_aniso hH_aniso γ₁_a g_an 3 h3ne
      hg_an_ratio
  let γ₂_a : BruhatTits.unitaryGroup σ.toRingHom H_aniso.1 := ⟨g_an⁻¹ * γ₁_a.1 * g_an, hγ₂a_mem⟩
  have hγ₂a_eq : γ₂_a.1 = diagonalGL ![(-1 : E₃), 1] (fun i ↦ by fin_cases i <;> simp) := by
    apply Units.ext
    change g_an_inv * Matrix.diagonal hqs * g_an_mat = Matrix.diagonal ![(-1 : E₃), 1]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [g_an_mat, g_an_inv, hqs, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMul, dotProduct]
  have hst_an : IsUnitaryStablyConjugate σ.toRingHom H_aniso.1 γ₁_a γ₂_a := ⟨g_an, rfl⟩
  have hnotrat_an : ¬ IsUnitaryRationallyConjugate σ.toRingHom H_aniso.1 γ₁_a γ₂_a :=
    not_rationallyConjugate_of_diag_three han hhan_ne hhan_fix γ₁_a γ₂_a rfl g_an rfl
      (fun _ ↦ h3ne) hg_an_ratio
  have hpart5 : (∀ x y : E₃, (x ≠ 0 ∨ y ≠ 0) → σ x * x + (3 : E₃) * (σ y * y) ≠ 0) ∧
      ∃ γ₂_a : BruhatTits.unitaryGroup σ.toRingHom H_aniso.1,
        γ₂_a.1 = diagonalGL ![(-1 : E₃), 1] (fun i ↦ by fin_cases i <;> simp) ∧
        IsUnitaryStablyConjugate σ.toRingHom H_aniso.1 γ₁_a γ₂_a ∧
        ¬ IsUnitaryRationallyConjugate σ.toRingHom H_aniso.1 γ₁_a γ₂_a :=
    ⟨diag_three_anisotropic_padic3, ⟨γ₂_a, hγ₂a_eq, hst_an, hnotrat_an⟩⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5, hpart6a, hpart7⟩

end PadicThreeUnitaryWitness

end PaperLib.UnitaryEndoscopy
end
