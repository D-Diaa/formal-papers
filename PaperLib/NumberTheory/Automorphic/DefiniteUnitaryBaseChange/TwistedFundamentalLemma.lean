/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicEllipticTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.StableConjugacyUnitary
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.UnitaryHeckeAlgebra

import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedOrbitalTransfer
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Base-Change and Elliptic Endoscopic Fundamental Lemma for Unitary Groups

Unconditional algebraic and Satake-spectral unramified fundamental lemma framework for base change
and elliptic endoscopy of unitary groups (Kottwitz 1986; Arthur–Clozel 1989; Clozel 1990; Rogawski
1990, Ch. 4; Labesse 1999; Labesse 2011, Ch. [L.IV.A], §§1.5–1.6 & §§4.2–4.4):
(1) `glDetShiftAut`, spherical pairings, `sphericalSpectralPairing_baseChange_duality`,
`tempered_conjDual_baseChange_compat`, `tensor_algHom_ext_of_eval_separating`,
`glSatakeTensor_ext_eval`, `unitarySatakeTensor_ext_eval`, `mixedParabolicSatakeTensor_ext_eval`;
(2) split fundamental lemma (`splitFundamentalLemma_unit`,
`splitFundamentalLemma_eval_eq_iff_isSplitSatakeSelfDualPair`,
`splitFundamentalLemma_matching_and_spectral`, `splitFundamentalLemma_saitoShintani_trace`,
`splitBaseChangeHom_glHeckeGen_tmul`, `splitBaseChangeHom_glHeckeGen_complementary_and_det`,
`splitTwistedSwap_glHeckeGen_tmul`, `splitBaseChangeHom_antiInvariant_and_detShift`);
(3) inert fundamental lemma & parabolic descent (`inertFundamentalLemma_unit`,
`inertBaseChangeHom_signTwist_compat`, `inertFundamentalLemma_eval_and_spectral`,
`glParabolicDescent`, `unitaryParabolicDescent`, `glCongrAlgHom`,
`glParabolicDescent_splitBaseChangeHom_comm`, `unitaryParabolicDescent_comp_inertBaseChangeHom`);
(4) endoscopic fundamental lemma ($\mathrm{U}(n_1) \times \mathrm{U}(n_2) \hookrightarrow
\mathrm{U}(n)$: `endoscopicParitySignComplex`, `endoscopicTorusEmbed`, `endoscopicHeckeTransfer`,
`endoscopicHeckeTransfer_comp_inertBaseChangeHom`,
`endoscopicHeckeTransfer_comp_inertBaseChangeStdHom`, `unitaryBlockSphericalPairing`,
`endoscopicFundamentalLemma_kappaOrbitSum_matching`, `endoscopicFundamentalLemma_fourier_recovery`);
(5) low-rank formulas ($n = 1, 2, 3$: `fundamentalLemma_fin_one_and_u1_u1`,
`fundamentalLemma_fin_two`, `fundamentalLemma_fin_three_and_u2_u1`) and five sharpness
counterexamples.

## References
* Arthur–Clozel (Ann. Math. Stud. **120**, 1989); Clozel (Perspect. Math. **10**, 1990, 77–159).
* Kottwitz (Compositio Math. **60**, 1986, 237–250; Math. Ann. **275**, 1986, 365–399).
* Labesse (Astérisque **257**, 1999; Ch. [L.IV.A], in *On the Stabilization of the Trace Formula*,
  Vol. 1, Int. Press, 2011, 429–470); Rogawski (1990, Ch. 4);
  Satake (Publ. Math. IHÉS **18**, 1963, 5–69).

## Tags
fundamental lemma, twisted base change, spherical Hecke algebra, Satake isomorphism,
parabolic descent, elliptic endoscopy, unitary group
-/

public noncomputable section

open Complex Polynomial
open MvPolynomial (esymm)
open AddMonoidAlgebra (single)
open PaperLib.AutomorphicForm (unramifiedSatakeInvPoly unramifiedSatakeInvPoly_def
  coeff_unramifiedSatakeInvPoly)
open scoped BigOperators TensorProduct

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Unramified Spectral–Orbital Pairing, Central Shifts, and Base-Change Duality -/

section SpectralOrbitalPairingAndDuality
private lemma splitSatakeBaseChange_eq {n : ℕ} (α : Fin n → ℂˣ) :
    splitSatakeBaseChange α = (α, fun j ↦ (α j)⁻¹) := rfl
private lemma isSplitSatakeSelfDualPair_iff {n : ℕ} (p : (Fin n → ℂˣ) × (Fin n → ℂˣ)) :
    IsSplitSatakeSelfDualPair p ↔ unramifiedSatakeInvPoly (fun j ↦ (p.2 j : ℂ)) =
      unramifiedSatakeInvPoly (fun j ↦ (((p.1 j)⁻¹ : ℂˣ) : ℂ)) := Iff.rfl
private lemma inertTwistedSatakeTuple_apply {n : ℕ} (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) (i : Fin n) :
    inertTwistedSatakeTuple η z i = if h₁ : i.1 < n / 2 then η * z ⟨i.1, h₁⟩
      else if h₂ : n - 1 - i.1 < n / 2 then η * (z ⟨n - 1 - i.1, h₂⟩)⁻¹ else η := rfl
private lemma inertBaseChangeStdHom_eq (n : ℕ) :
    inertBaseChangeStdHom n = inertBaseChangeHom n 1 := rfl
private lemma signKappaOrbitSum_eq {α A : Type*} [Fintype α] [CommGroup A]
    (inv : α → A) (O : α → ℂ) (κ : A →* ℤˣ) :
    signKappaOrbitSum inv O κ = ∑ x : α, (((κ (inv x) : ℤˣ) : ℤ) : ℂ) * O x := rfl
private lemma glSatakeEvalHom_mk {n : ℕ} (α : Fin n → ℂˣ) (f : (Fin n → ℂˣ) → ℂ)
    (hi : ∀ σ : Equiv.Perm (Fin n), ∀ β, f (β ∘ σ) = f β)
    (hl : ∃ p : AddMonoidAlgebra ℂ (Fin n → ℤ), ∀ β, f β = laurentSatakeEval β p) :
    glSatakeEvalHom α ⟨f, hi, hl⟩ = f α := rfl
private lemma laurentSatakeEval_single_tfl {n : ℕ} (α : Fin n → ℂˣ) (e : Fin n → ℤ) (c : ℂ) :
    laurentSatakeEval α (single e c) = c * ((∏ i : Fin n, (α i) ^ (e i) : ℂˣ) : ℂ) := by
  change AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) _ (single e c) = _
  simp [smul_eq_mul]
private lemma laurentAlgHom_ext_single {n : ℕ} {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ₁ φ₂ : AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] A}
    (h : ∀ e : Fin n → ℤ, φ₁ (single e 1) = φ₂ (single e 1)) : φ₁ = φ₂ :=
  AlgHom.ext fun f ↦ by
    rw [AddMonoidAlgebra.lift_unique φ₁ f, AddMonoidAlgebra.lift_unique φ₂ f]
    exact Finsupp.sum_congr fun e _ ↦ by rw [h e]
private lemma esymm_aeval_smul {m : ℕ} (c : ℂ) (v : Fin m → ℂ) (r : ℕ) :
    MvPolynomial.aeval (fun j ↦ c * v j) (esymm (Fin m) ℂ r) =
      c ^ r * MvPolynomial.aeval v (esymm (Fin m) ℂ r) := by
  simp only [esymm, map_sum, map_prod, MvPolynomial.aeval_X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
private lemma fin_append_comp {α β : Type*} {m₁ m₂ : ℕ} (g : α → β) (u : Fin m₁ → α)
    (v : Fin m₂ → α) : (fun k ↦ g (Fin.append u v k)) = Fin.append (g ∘ u) (g ∘ v) :=
  funext fun k ↦ by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp [Fin.append_left, Fin.append_right]
/-- **Central / Determinant-Shift Automorphism** $(\chi_c f)(\alpha) = f(c \cdot \alpha)$. -/
def glDetShiftAut (n : ℕ) (c : ℂˣ) : GLSatakeAlg n ≃ₐ[ℂ] GLSatakeAlg n :=
  let scale (u : ℂˣ) : AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) :=
    AddMonoidAlgebra.lift ℂ _ (Fin n → ℤ)
      { toFun := fun e ↦ single (Multiplicative.toAdd e)
          ((u ^ (∑ i : Fin n, Multiplicative.toAdd e i) : ℂˣ) : ℂ)
        map_one' := by
          change single (0 : Fin n → ℤ) ((u ^ (∑ _ : Fin n, (0 : ℤ)) : ℂˣ) : ℂ) = 1
          simp only [Finset.sum_const_zero, zpow_zero, Units.val_one]; rfl
        map_mul' := fun _ _ ↦ by
          simp only [toAdd_mul, Pi.add_apply, Finset.sum_add_distrib, zpow_add, Units.val_mul,
            AddMonoidAlgebra.single_mul_single] }
  let hzpow (u : ℂˣ) (s : Finset (Fin n)) (e : Fin n → ℤ) :
      u ^ (∑ i ∈ s, e i) = ∏ i ∈ s, u ^ (e i) := by
    classical induction s using Finset.induction with
    | empty => simp | @insert _ _ hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx,
        zpow_add, ih]
  let hsc (u : ℂˣ) (α : Fin n → ℂˣ) (p : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
      laurentSatakeEval α (scale u p) = laurentSatakeEval (fun i ↦ u * α i) p :=
    congrArg (fun φ ↦ φ p) (show (laurentSatakeEval α).comp (scale u) =
        laurentSatakeEval (fun i ↦ u * α i) from laurentAlgHom_ext_single fun e ↦ by
      simp only [AlgHom.comp_apply, scale, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk,
        OneHom.coe_mk, toAdd_ofAdd, one_smul, laurentSatakeEval_single_tfl, one_mul]
      rw [← Units.val_mul]; congr 1; rw [hzpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (mul_zpow u (α i) (e i)).symm)
  let fwd (u : ℂˣ) (f : GLSatakeAlg n) : GLSatakeAlg n :=
    ⟨fun α ↦ f.toFun (fun i ↦ u * α i), fun σ α ↦ f.inv σ (fun i ↦ u * α i),
      let ⟨p, hp⟩ := f.is_laurent; ⟨scale u p, fun α ↦ by rw [hsc, hp]⟩⟩
  { toFun := fwd c, invFun := fwd c⁻¹
    left_inv := fun f ↦ glSatakeAlg_ext_eval fun α ↦ by
      change f.toFun (fun i ↦ c * (c⁻¹ * α i)) = f.toFun α; simp
    right_inv := fun f ↦ glSatakeAlg_ext_eval fun α ↦ by
      change f.toFun (fun i ↦ c⁻¹ * (c * α i)) = f.toFun α; simp
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
@[simp] theorem glSatakeEvalHom_glDetShiftAut {n : ℕ} (c : ℂˣ) (α : Fin n → ℂˣ)
    (f : GLSatakeAlg n) :
    glSatakeEvalHom α (glDetShiftAut n c f) = glSatakeEvalHom (fun i ↦ c * α i) f := by rfl
/-- Group-action, involutivity, and contragredient-intertwining laws for `glDetShiftAut n`. -/
theorem glDetShiftAut_laws (n : ℕ) (c₁ c₂ : ℂˣ) (f : GLSatakeAlg n) :
    glDetShiftAut n (c₁ * c₂) f = glDetShiftAut n c₁ (glDetShiftAut n c₂ f) ∧
    glDetShiftAut n 1 f = f ∧
    (c₁ ^ 2 = 1 → glDetShiftAut n c₁ (glDetShiftAut n c₁ f) = f) ∧
    glSatakeContragredient n (glDetShiftAut n c₁ f) =
      glDetShiftAut n c₁⁻¹ (glSatakeContragredient n f) := by
  have hmul : ∀ u v : ℂˣ, glDetShiftAut n (u * v) f = glDetShiftAut n u (glDetShiftAut n v f) :=
    fun u v ↦ glSatakeAlg_ext_eval fun α ↦ by
      simpa only [glSatakeEvalHom_glDetShiftAut] using congrArg (fun β ↦ glSatakeEvalHom β f)
        (funext fun i ↦ by rw [mul_assoc, mul_left_comm])
  have hone : glDetShiftAut n 1 f = f := glSatakeAlg_ext_eval fun _ ↦ by simp
  exact ⟨hmul c₁ c₂, hone, fun hc ↦ by rw [← hmul c₁ c₁, ← sq, hc, hone],
    glSatakeAlg_ext_eval fun α ↦ by
      simp only [glSatakeEvalHom_contragredient, glSatakeEvalHom_glDetShiftAut]
      exact congrArg (fun β ↦ glSatakeEvalHom β f) (funext fun i ↦ by rw [mul_inv, inv_inv,
        mul_comm])⟩
/-- **Central Scaling on Symmetric and Normalized Hecke Generators** and determinant powers. -/
theorem glDetShiftAut_glHeckeGen_and_det_zpow (q n r : ℕ) (c : ℂˣ) (k : ℤ) (α : Fin n → ℂˣ)
    (f : GLSatakeAlg n) :
    glDetShiftAut n c (glSatakeEsymm n r) = ((c : ℂ) ^ r) • glSatakeEsymm n r ∧
    glDetShiftAut n c (glHeckeGen q n r) = ((c : ℂ) ^ r) • glHeckeGen q n r ∧
    glSatakeEvalHom α ((((glHeckeDetUnit q n ^ k : (GLSatakeAlg n)ˣ) : GLSatakeAlg n)) * f) =
      (∏ i : Fin n, (α i : ℂ)) ^ k * glSatakeEvalHom α f :=
  ⟨glSatakeAlg_ext_eval fun β ↦ by
      simp only [glSatakeEvalHom_glDetShiftAut, map_smul, smul_eq_mul,
        glSatakeEvalHom_glSatakeEsymm]
      simpa only [Units.val_mul] using esymm_aeval_smul (c : ℂ) (fun i ↦ (β i : ℂ)) r,
    glSatakeAlg_ext_eval fun β ↦ by
      simp only [glSatakeEvalHom_glDetShiftAut, map_smul, smul_eq_mul, glSatakeEvalHom_glHeckeGen,
        sphericalHeckeScalar_eq_cpow_mul_sign_coeff, coeff_unramifiedSatakeInvPoly, Units.val_mul]
      rw [esymm_aeval_smul (c : ℂ) (fun i ↦ (β i : ℂ)) r]; ring,
    by rw [map_mul]; congr 1
       change (Units.map (glSatakeEvalHom α).toMonoidHom (glHeckeDetUnit q n ^ k) : ℂ) = _
       rw [map_zpow, Units.val_zpow_eq_zpow_val]; congr 1
       exact (glSatakeEvalHom_glHeckeDetUnit q n α).1⟩
/-- **Unramified $\mathrm{GL}_n$, $\mathrm{U}_n$, and Split-Twisted Spectral–Orbital Pairings**. -/
@[expose] def glSphericalSpectralPairing {n : ℕ} {ι : Type*} (S : Finset ι) (m : ι → ℂ)
    (α : ι → Fin n → ℂˣ) : GLSatakeAlg n →ₗ[ℂ] ℂ :=
  ∑ i ∈ S, m i • (glSatakeEvalHom (α i)).toLinearMap
@[simp] theorem glSphericalSpectralPairing_apply {n : ℕ} {ι : Type*} (S : Finset ι) (m : ι → ℂ)
    (α : ι → Fin n → ℂˣ) (f : GLSatakeAlg n) :
    glSphericalSpectralPairing S m α f = ∑ i ∈ S, m i * glSatakeEvalHom (α i) f := by
  simp [glSphericalSpectralPairing, LinearMap.sum_apply, smul_eq_mul]
/-- Unramified $\mathrm{U}_n$ spherical spectral–orbital pairing. -/
@[expose] def unitarySphericalSpectralPairing {n : ℕ} {ι : Type*} (S : Finset ι) (m : ι → ℂ)
    (z : ι → Fin (n / 2) → ℂˣ) : UnitarySatakeAlg n →ₗ[ℂ] ℂ :=
  ∑ i ∈ S, m i • (unitarySatakeEvalHom (z i)).toLinearMap
@[simp] theorem unitarySphericalSpectralPairing_apply {n : ℕ} {ι : Type*} (S : Finset ι)
    (m : ι → ℂ) (z : ι → Fin (n / 2) → ℂˣ) (g : UnitarySatakeAlg n) :
    unitarySphericalSpectralPairing S m z g = ∑ i ∈ S, m i * unitarySatakeEvalHom (z i) g := by
  simp [unitarySphericalSpectralPairing, LinearMap.sum_apply, smul_eq_mul]
/-- Split-twisted $\mathrm{GL}_n \times \mathrm{GL}_n$ spherical spectral–orbital pairing. -/
@[expose] def splitTwistedSphericalPairing {n : ℕ} {ι : Type*} (S : Finset ι) (m : ι → ℂ)
    (p : ι → (Fin n → ℂˣ) × (Fin n → ℂˣ)) : (GLSatakeAlg n ⊗[ℂ] GLSatakeAlg n) →ₗ[ℂ] ℂ :=
  ∑ i ∈ S, m i • (glSatakePairEvalHom (p i)).toLinearMap
@[simp] theorem splitTwistedSphericalPairing_apply {n : ℕ} {ι : Type*} (S : Finset ι) (m : ι → ℂ)
    (p : ι → (Fin n → ℂˣ) × (Fin n → ℂˣ)) (F : GLSatakeAlg n ⊗[ℂ] GLSatakeAlg n) :
    splitTwistedSphericalPairing S m p F = ∑ i ∈ S, m i * glSatakePairEvalHom (p i) F := by
  simp [splitTwistedSphericalPairing, LinearMap.sum_apply, smul_eq_mul]
/-- **Split and Inert Base-Change Spectral-Transfer Adjointness & Self-Adjointness**. -/
theorem sphericalSpectralPairing_baseChange_duality {n : ℕ} {ι : Type*} (S : Finset ι) (m : ι → ℂ)
    (α : ι → Fin n → ℂˣ) (z : ι → Fin (n / 2) → ℂˣ) {η : ℂˣ} (hη : η ^ 2 = 1) :
    (glSphericalSpectralPairing S m α).comp (splitBaseChangeHom n).toLinearMap =
      splitTwistedSphericalPairing S m (fun i ↦ splitSatakeBaseChange (α i)) ∧
    (unitarySphericalSpectralPairing S m z).comp (inertBaseChangeHom n η).toLinearMap =
      glSphericalSpectralPairing S m (fun i ↦ inertTwistedSatakeTuple η (z i)) ∧
    (∀ F, splitTwistedSphericalPairing S m (fun i ↦ splitSatakeBaseChange (α i))
        (splitTwistedSwap n F) =
      splitTwistedSphericalPairing S m (fun i ↦ splitSatakeBaseChange (α i)) F) ∧
    (∀ f, glSphericalSpectralPairing S m (fun i ↦ inertTwistedSatakeTuple η (z i))
        (glSatakeContragredient n f) =
      glSphericalSpectralPairing S m (fun i ↦ inertTwistedSatakeTuple η (z i)) f) := by
  have hsp : (glSphericalSpectralPairing S m α).comp (splitBaseChangeHom n).toLinearMap =
      splitTwistedSphericalPairing S m (fun i ↦ splitSatakeBaseChange (α i)) :=
    LinearMap.ext fun F ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, glSphericalSpectralPairing_apply,
        splitTwistedSphericalPairing_apply]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (m i * ·)
        (AlgHom.congr_fun (glSatakeEvalHom_comp_splitBaseChangeHom (α i)) F)
  have hin : (unitarySphericalSpectralPairing S m z).comp (inertBaseChangeHom n η).toLinearMap =
      glSphericalSpectralPairing S m (fun i ↦ inertTwistedSatakeTuple η (z i)) :=
    LinearMap.ext fun f ↦ by
      simp [unitarySphericalSpectralPairing_apply, glSphericalSpectralPairing_apply,
        unitarySatakeEvalHom_inertBaseChangeHom]
  exact ⟨hsp, hin, fun F ↦ by
      rw [← LinearMap.congr_fun hsp, ← LinearMap.congr_fun hsp]
      exact congrArg (glSphericalSpectralPairing S m α)
        (AlgHom.congr_fun (splitBaseChangeHom_comp_splitTwistedSwap n) F),
    fun f ↦ by
      rw [← LinearMap.congr_fun hin, ← LinearMap.congr_fun hin]
      simp [inertBaseChangeHom_contragredient hη f]⟩
/-- **Tempered Conjugate-Dual Unitarity Compatibility** on unit-circle Satake parameters. -/
theorem tempered_conjDual_baseChange_compat {n : ℕ} {α : Fin n → ℂˣ}
    (hα : ∀ i : Fin n, ‖(α i : ℂ)‖ = 1) {z : Fin (n / 2) → ℂˣ}
    (hz : ∀ k : Fin (n / 2), ‖(z k : ℂ)‖ = 1) {η : ℂˣ} (hη : η ^ 2 = 1) :
    (∀ f, glSatakeEvalHom α (glSatakeConjDual n f) = star (glSatakeEvalHom α f)) ∧
    (∀ f₁ f₂,
      glSatakeEvalHom α (splitBaseChangeHom n (glSatakeConjDual n f₁ ⊗ₜ[ℂ] glSatakeConjDual n f₂)) =
        star (glSatakeEvalHom α (splitBaseChangeHom n (f₁ ⊗ₜ[ℂ] f₂)))) ∧
    (∀ f, unitarySatakeEvalHom z (inertBaseChangeHom n η (glSatakeConjDual n f)) =
        star (unitarySatakeEvalHom z (inertBaseChangeHom n η f))) := by
  have hfix : ∀ {m : ℕ} (β : Fin m → ℂˣ), (∀ i, ‖(β i : ℂ)‖ = 1) → satakeConjInv β = β :=
    fun β hβ ↦ funext fun i ↦ Units.ext <| by
      have hst : (starRingEnd ℂ) (β i : ℂ) = (β i : ℂ)⁻¹ := mul_left_cancel₀ (β i).ne_zero (by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hβ i, one_pow, Complex.ofReal_one,
          mul_inv_cancel₀ (β i).ne_zero])
      change (((Units.map (starRingEnd ℂ).toMonoidHom (β i))⁻¹ : ℂˣ) : ℂ) = (β i : ℂ)
      rw [Units.val_inv_eq_inv_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, hst, inv_inv]
  have hηn : ‖(η : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by simpa [sq] using congrArg Units.val hη) two_ne_zero
  exact ⟨fun f ↦ by rw [glSatakeEvalHom_conjDual, hfix α hα],
    fun f₁ f₂ ↦ by
      simp only [glSatakeEvalHom_splitBaseChangeHom_tmul, glSatakeEvalHom_conjDual, hfix α hα,
        hfix (fun i ↦ (α i)⁻¹) (fun i ↦ by rw [Units.val_inv_eq_inv_val, norm_inv, hα i, inv_one]),
        star_mul'],
    fun f ↦ by
      simp only [unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_conjDual]
      rw [hfix (inertTwistedSatakeTuple η z) (fun i ↦ by
        rw [inertTwistedSatakeTuple_apply]; split_ifs <;> simp [hηn, hz])]⟩
/-- **General Tensor-Product Evaluation Separation**. -/
theorem tensor_algHom_ext_of_eval_separating
    {A B X Y : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (evA : X → (A →ₐ[ℂ] ℂ)) (evB : Y → (B →ₐ[ℂ] ℂ))
    (hA : ∀ {a₁ a₂ : A}, (∀ x, evA x a₁ = evA x a₂) → a₁ = a₂)
    (hB : ∀ {b₁ b₂ : B}, (∀ y, evB y b₁ = evB y b₂) → b₁ = b₂) {t₁ t₂ : A ⊗[ℂ] B}
    (ht : ∀ (x : X) (y : Y),
      Algebra.TensorProduct.lift (evA x) (evB y) (fun _ _ ↦ Commute.all _ _) t₁ =
        Algebra.TensorProduct.lift (evA x) (evB y) (fun _ _ ↦ Commute.all _ _) t₂) : t₁ = t₂ := by
  classical
  let L (x : X) (y : Y) := Algebra.TensorProduct.lift (evA x) (evB y) (fun _ _ ↦ Commute.all _ _)
  suffices hzero : ∀ t : A ⊗[ℂ] B, (∀ x y, L x y t = 0) → t = 0 from
    sub_eq_zero.mp (hzero (t₁ - t₂) fun x y ↦ by rw [map_sub, ht x y, sub_self])
  intro t ht0; let b := Module.Basis.ofVectorSpace ℂ B
  let ψ (x : X) : A ⊗[ℂ] B →ₗ[ℂ] B :=
    (TensorProduct.lid ℂ B).toLinearMap.comp (LinearMap.rTensor B (evA x).toLinearMap)
  have hψ0 : ∀ x, ψ x t = 0 := fun x ↦ hB fun y ↦ by
    rw [show evB y (ψ x t) = L x y t from t.inductionOn (fun _ _ ↦ by simp [ψ, L, smul_eq_mul])
      (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂]), ht0 x y, map_zero]
  let φ (i : Module.Basis.ofVectorSpaceIndex ℂ B) : A ⊗[ℂ] B →ₗ[ℂ] A :=
    (TensorProduct.rid ℂ A).toLinearMap.comp (LinearMap.lTensor A (b.coord i))
  have hφ0 : ∀ i, φ i t = 0 := fun i ↦ hA fun x ↦ by
    rw [show evA x (φ i t) = b.coord i (ψ x t) from t.inductionOn
      (fun _ _ ↦ by simp [φ, ψ, smul_eq_mul, mul_comm]) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂]),
      hψ0 x, map_zero, map_zero]
  obtain ⟨s, a, ht_eq⟩ : ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex ℂ B))
      (a : Module.Basis.ofVectorSpaceIndex ℂ B → A), t = ∑ i ∈ s, a i ⊗ₜ[ℂ] b i :=
    t.inductionOn (fun a₀ v ↦ ⟨(b.repr v).support, fun i ↦ (b.repr v i) • a₀, by
        conv_lhs => rw [← b.linearCombination_repr v]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.smul_tmul _ _ _).symm⟩)
      (fun _ _ ⟨s₁, a₁, h₁⟩ ⟨s₂, a₂, h₂⟩ ↦
        ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then a₁ i else 0) + (if i ∈ s₂ then a₂ i else 0), by
          rw [h₁, h₂]; simp_rw [TensorProduct.add_tmul, Finset.sum_add_distrib]
          have hs : ∀ (S : Finset _) (g : _ → A), S ⊆ s₁ ∪ s₂ →
              ∑ i ∈ S, g i ⊗ₜ[ℂ] b i = ∑ i ∈ s₁ ∪ s₂, (if i ∈ S then g i else 0) ⊗ₜ[ℂ] b i :=
            fun S g hS ↦ (Finset.sum_congr rfl fun _ hi ↦ by simp [hi]).trans
              (Finset.sum_subset hS fun _ _ hi ↦ by simp [hi])
          exact congrArg₂ (· + ·) (hs s₁ a₁ Finset.subset_union_left)
            (hs s₂ a₂ Finset.subset_union_right)⟩)
  rw [ht_eq]; refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hai : a i = 0 := by
    have h0 := hφ0 i; rw [ht_eq, map_sum] at h0
    rwa [Finset.sum_congr rfl fun j _ ↦ (by
        simp only [φ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
          TensorProduct.rid_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]; split_ifs with hji <;> simp [hji] :
        φ i (a j ⊗ₜ[ℂ] b j) = if j = i then a j else 0),
      Finset.sum_ite_eq' s i, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)] at h0
  rw [hai, TensorProduct.zero_tmul]
/-- Block-pair and mixed parabolic Satake evaluation homomorphisms with extensionality. -/
@[expose] def glSatakeBlockEvalHom {n₁ n₂ : ℕ} (α₁ : Fin n₁ → ℂˣ) (α₂ : Fin n₂ → ℂˣ) :
    (GLSatakeAlg n₁ ⊗[ℂ] GLSatakeAlg n₂) →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (glSatakeEvalHom α₁) (glSatakeEvalHom α₂) (fun _ _ ↦ Commute.all _ _)
@[simp] theorem glSatakeBlockEvalHom_tmul {n₁ n₂ : ℕ} (α₁ : Fin n₁ → ℂˣ) (α₂ : Fin n₂ → ℂˣ)
    (f₁ : GLSatakeAlg n₁) (f₂ : GLSatakeAlg n₂) : glSatakeBlockEvalHom α₁ α₂ (f₁ ⊗ₜ[ℂ] f₂) =
      glSatakeEvalHom α₁ f₁ * glSatakeEvalHom α₂ f₂ := by simp [glSatakeBlockEvalHom]
theorem glSatakeTensor_ext_eval {n₁ n₂ : ℕ} {t₁ t₂ : GLSatakeAlg n₁ ⊗[ℂ] GLSatakeAlg n₂}
    (h : ∀ α₁ α₂, glSatakeBlockEvalHom α₁ α₂ t₁ = glSatakeBlockEvalHom α₁ α₂ t₂) : t₁ = t₂ :=
  tensor_algHom_ext_of_eval_separating glSatakeEvalHom glSatakeEvalHom
    (fun h₁ ↦ glSatakeAlg_ext_eval h₁) (fun h₂ ↦ glSatakeAlg_ext_eval h₂) h
/-- Block Satake evaluation homomorphism on `UnitarySatakeAlg n₁ ⊗[ℂ] UnitarySatakeAlg n₂`. -/
@[expose] def unitarySatakeBlockEvalHom {n₁ n₂ : ℕ} (z₁ : Fin (n₁ / 2) → ℂˣ)
    (z₂ : Fin (n₂ / 2) → ℂˣ) : (UnitarySatakeAlg n₁ ⊗[ℂ] UnitarySatakeAlg n₂) →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (unitarySatakeEvalHom z₁) (unitarySatakeEvalHom z₂)
    (fun _ _ ↦ Commute.all _ _)
@[simp] theorem unitarySatakeBlockEvalHom_tmul {n₁ n₂ : ℕ} (z₁ : Fin (n₁ / 2) → ℂˣ)
    (z₂ : Fin (n₂ / 2) → ℂˣ) (g₁ : UnitarySatakeAlg n₁) (g₂ : UnitarySatakeAlg n₂) :
    unitarySatakeBlockEvalHom z₁ z₂ (g₁ ⊗ₜ[ℂ] g₂) =
      unitarySatakeEvalHom z₁ g₁ * unitarySatakeEvalHom z₂ g₂ := by simp [unitarySatakeBlockEvalHom]
theorem unitarySatakeTensor_ext_eval {n₁ n₂ : ℕ}
    {t₁ t₂ : UnitarySatakeAlg n₁ ⊗[ℂ] UnitarySatakeAlg n₂}
    (h : ∀ z₁ z₂, unitarySatakeBlockEvalHom z₁ z₂ t₁ = unitarySatakeBlockEvalHom z₁ z₂ t₂) :
    t₁ = t₂ :=
  tensor_algHom_ext_of_eval_separating unitarySatakeEvalHom unitarySatakeEvalHom
    (fun h₁ ↦ unitarySatakeAlg_ext_eval h₁) (fun h₂ ↦ unitarySatakeAlg_ext_eval h₂) h
/-- Mixed parabolic Satake evaluation on `GLSatakeAlg r ⊗[ℂ] UnitarySatakeAlg n₀`. -/
@[expose] def mixedParabolicSatakeEvalHom {r n₀ : ℕ} (α : Fin r → ℂˣ) (z : Fin (n₀ / 2) → ℂˣ) :
    (GLSatakeAlg r ⊗[ℂ] UnitarySatakeAlg n₀) →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (glSatakeEvalHom α) (unitarySatakeEvalHom z)
    (fun _ _ ↦ Commute.all _ _)
@[simp] theorem mixedParabolicSatakeEvalHom_tmul {r n₀ : ℕ} (α : Fin r → ℂˣ)
    (z : Fin (n₀ / 2) → ℂˣ) (f : GLSatakeAlg r) (g : UnitarySatakeAlg n₀) :
    mixedParabolicSatakeEvalHom α z (f ⊗ₜ[ℂ] g) =
      glSatakeEvalHom α f * unitarySatakeEvalHom z g := by simp [mixedParabolicSatakeEvalHom]
theorem mixedParabolicSatakeTensor_ext_eval {r n₀ : ℕ}
    {t₁ t₂ : GLSatakeAlg r ⊗[ℂ] UnitarySatakeAlg n₀}
    (h : ∀ α z, mixedParabolicSatakeEvalHom α z t₁ = mixedParabolicSatakeEvalHom α z t₂) :
    t₁ = t₂ :=
  tensor_algHom_ext_of_eval_separating glSatakeEvalHom unitarySatakeEvalHom
    (fun h₁ ↦ glSatakeAlg_ext_eval h₁) (fun h₂ ↦ unitarySatakeAlg_ext_eval h₂) h

end SpectralOrbitalPairingAndDuality

/-! ### 2. Split-Place Unramified Fundamental Lemma ($\mathrm{GL}_n \times \mathrm{GL}_n \rtimes
\langle\sigma\rangle \to \mathrm{GL}_n$) -/

section SplitUnramifiedFundamentalLemma
/-- **Split-Place Unramified Fundamental Lemma**: unit transfer, exact matching criterion,
spectral–orbital pairing matching, and Saito–Shintani spherical operator-trace realization. -/
theorem splitFundamentalLemma_unit (n : ℕ) (α : Fin n → ℂˣ) :
    splitBaseChangeHom n ((1 : GLSatakeAlg n) ⊗ₜ[ℂ] 1) = 1 ∧
    glSatakePairEvalHom (splitSatakeBaseChange α) ((1 : GLSatakeAlg n) ⊗ₜ[ℂ] 1) = 1 ∧
    glSatakeEvalHom α (splitBaseChangeHom n ((1 : GLSatakeAlg n) ⊗ₜ[ℂ] 1)) = 1 := by
  have h1 : splitBaseChangeHom n ((1 : GLSatakeAlg n) ⊗ₜ[ℂ] 1) = 1 := by
    rw [splitBaseChangeHom_tmul, map_one, mul_one]
  exact ⟨h1, by rw [splitSatakeBaseChange_eq,
    ← AlgHom.congr_fun (glSatakeEvalHom_comp_splitBaseChangeHom α), AlgHom.comp_apply, h1,
    map_one], by rw [h1, map_one]⟩
theorem splitFundamentalLemma_eval_eq_iff_isSplitSatakeSelfDualPair {n : ℕ}
    (p : (Fin n → ℂˣ) × (Fin n → ℂˣ)) :
    glSatakePairEvalHom p = (glSatakeEvalHom p.1).comp (splitBaseChangeHom n) ↔
      IsSplitSatakeSelfDualPair p := by
  refine ⟨fun h ↦ ?_, fun hcsd ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := (glSatakeEvalHom_eq_iff_exists_perm p.2 (fun j ↦ (p.1 j)⁻¹)).mp <|
      AlgHom.ext fun f ↦ by
        have hf := AlgHom.congr_fun h ((1 : GLSatakeAlg n) ⊗ₜ[ℂ] f)
        change glSatakeBlockEvalHom p.1 p.2 ((1 : GLSatakeAlg n) ⊗ₜ[ℂ] f) = _ at hf
        simpa [glSatakeBlockEvalHom_tmul, glSatakeEvalHom_splitBaseChangeHom_tmul,
          glSatakeEvalHom_contragredient] using hf
    rw [isSplitSatakeSelfDualPair_iff, hσ]
    exact (splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mp
      (splitSatakeMultiset_comp_perm (fun j ↦ (((p.1 j)⁻¹ : ℂˣ) : ℂ)) σ)
  · obtain ⟨σ, hσ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
      ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr
        ((isSplitSatakeSelfDualPair_iff p).mp hcsd))
    refine Algebra.TensorProduct.ext' fun f₁ f₂ ↦ ?_
    change glSatakeBlockEvalHom p.1 p.2 (f₁ ⊗ₜ[ℂ] f₂) = _
    rw [glSatakeBlockEvalHom_tmul,
      show p.2 = (fun j ↦ (p.1 j)⁻¹) ∘ σ from funext fun j ↦ Units.ext (congrFun hσ j),
      glSatakeEvalHom_comp_perm, AlgHom.comp_apply, glSatakeEvalHom_splitBaseChangeHom_tmul]
theorem splitFundamentalLemma_matching_and_spectral {n : ℕ} {ι : Type*} (S : Finset ι) (m : ι → ℂ)
    (p : ι → (Fin n → ℂˣ) × (Fin n → ℂˣ)) (hp : ∀ i ∈ S, IsSplitSatakeSelfDualPair (p i))
    (F : GLSatakeAlg n ⊗[ℂ] GLSatakeAlg n) :
    (∀ i ∈ S, glSatakePairEvalHom (p i) F = glSatakeEvalHom (p i).1 (splitBaseChangeHom n F) ∧
      glSatakePairEvalHom (p i) (splitTwistedSwap n F) = glSatakePairEvalHom (p i) F) ∧
    splitTwistedSphericalPairing S m p F =
      glSphericalSpectralPairing S m (fun i ↦ (p i).1) (splitBaseChangeHom n F) ∧
    splitTwistedSphericalPairing S m p (splitTwistedSwap n F) =
      splitTwistedSphericalPairing S m p F := by
  have hpt : ∀ i ∈ S, glSatakePairEvalHom (p i) F =
      glSatakeEvalHom (p i).1 (splitBaseChangeHom n F) ∧
      glSatakePairEvalHom (p i) (splitTwistedSwap n F) = glSatakePairEvalHom (p i) F := fun i hi ↦
    by
      have heq := (splitFundamentalLemma_eval_eq_iff_isSplitSatakeSelfDualPair (p i)).mpr (hp i hi)
      have h1 := AlgHom.congr_fun heq F
      have hsw := AlgHom.congr_fun (splitBaseChangeHom_comp_splitTwistedSwap n) F
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1 hsw
      exact ⟨h1, by rw [AlgHom.congr_fun heq (splitTwistedSwap n F), AlgHom.comp_apply, hsw, h1]⟩
  exact ⟨hpt, by simp only [splitTwistedSphericalPairing_apply, glSphericalSpectralPairing_apply]
                 exact Finset.sum_congr rfl fun i hi ↦ congrArg (m i * ·) (hpt i hi).1,
    by simp only [splitTwistedSphericalPairing_apply]
       exact Finset.sum_congr rfl fun i hi ↦ congrArg (m i * ·) (hpt i hi).2⟩
theorem splitFundamentalLemma_saitoShintani_trace {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (φ : Module.Dual ℂ V) (v₀ : V) (hφ : φ v₀ = 1)
    {p : (Fin n → ℂˣ) × (Fin n → ℂˣ)} (hp : IsSplitSatakeSelfDualPair p)
    (f₁ f₂ : GLSatakeAlg n) (A₁ A₂ : V →ₗ[ℂ] V)
    (hA₁ : φ (A₁ v₀) = glSatakeEvalHom p.1 f₁) (hA₂ : φ (A₂ v₀) = glSatakeEvalHom p.2 f₂) :
    let P : V →ₗ[ℂ] V := φ.smulRight v₀
    LinearMap.trace ℂ (V ⊗[ℂ] V)
        ((TensorProduct.map (P.comp (A₁.comp P)) (P.comp (A₂.comp P))).comp
          (tensorSwapLinearEquiv ℂ V).toLinearMap) =
      glSatakeEvalHom p.1 (splitBaseChangeHom n (f₁ ⊗ₜ[ℂ] f₂)) := by
  intro P; rw [(trace_tensorSwap_sphericalProj φ v₀ hφ A₁ A₂).1, hA₁, hA₂]
  have hm := AlgHom.congr_fun
    ((splitFundamentalLemma_eval_eq_iff_isSplitSatakeSelfDualPair p).mpr hp) (f₁ ⊗ₜ[ℂ] f₂)
  change glSatakeBlockEvalHom p.1 p.2 (f₁ ⊗ₜ[ℂ] f₂) = _ at hm; simpa using hm
/-- **Explicit Split Convolution Formulas on $T_{n, k} \otimes T_{n, j}$**, determinant powers,
swap-contragredient action, $\sigma$-anti-invariant vanishing, and central-twist equivariance. -/
theorem splitBaseChangeHom_glHeckeGen_tmul (q : ℕ) {n k j : ℕ} (hj : j ≤ n) (α : Fin n → ℂˣ) :
    splitBaseChangeHom n (glHeckeGen q n k ⊗ₜ[ℂ] glHeckeGen q n j) =
      glHeckeGen q n k * (((glHeckeDetUnit q n)⁻¹ : (GLSatakeAlg n)ˣ) : GLSatakeAlg n) *
        glHeckeGen q n (n - j) ∧
    glSatakeEvalHom α (splitBaseChangeHom n (glHeckeGen q n k ⊗ₜ[ℂ] glHeckeGen q n j)) =
      sphericalHeckeScalar q n k (fun i ↦ (α i : ℂ)) * (∏ i : Fin n, (α i : ℂ))⁻¹ *
        sphericalHeckeScalar q n (n - j) (fun i ↦ (α i : ℂ)) := by
  have h1 : splitBaseChangeHom n (glHeckeGen q n k ⊗ₜ[ℂ] glHeckeGen q n j) =
      glHeckeGen q n k * (((glHeckeDetUnit q n)⁻¹ : (GLSatakeAlg n)ˣ) : GLSatakeAlg n) *
        glHeckeGen q n (n - j) := by
    rw [splitBaseChangeHom_tmul, glSatakeContragredient_glHeckeGen q hj, mul_assoc]
  exact ⟨h1, by rw [h1, map_mul, map_mul, glSatakeEvalHom_glHeckeGen,
    (glSatakeEvalHom_glHeckeDetUnit q n α).2, glSatakeEvalHom_glHeckeGen]⟩
theorem splitBaseChangeHom_glHeckeGen_complementary_and_det (q : ℕ) {n k : ℕ} (hk : k ≤ n)
    (a b : ℤ) :
    splitBaseChangeHom n (glHeckeGen q n k ⊗ₜ[ℂ] glHeckeGen q n (n - k)) =
      (((glHeckeDetUnit q n)⁻¹ : (GLSatakeAlg n)ˣ) : GLSatakeAlg n) * glHeckeGen q n k ^ 2 ∧
    splitBaseChangeHom n (glHeckeGen q n n ⊗ₜ[ℂ] glHeckeGen q n n) = 1 ∧
    splitBaseChangeHom n
        ((((glHeckeDetUnit q n ^ a : (GLSatakeAlg n)ˣ) : GLSatakeAlg n)) ⊗ₜ[ℂ]
          (((glHeckeDetUnit q n ^ b : (GLSatakeAlg n)ˣ) : GLSatakeAlg n))) =
      (((glHeckeDetUnit q n ^ (a - b) : (GLSatakeAlg n)ˣ) : GLSatakeAlg n)) ∧
    ∀ {r j : ℕ}, (n < r ∨ n < j) →
      splitBaseChangeHom n (glHeckeGen q n r ⊗ₜ[ℂ] glHeckeGen q n j) = 0 := by
  have hdet : ∀ (m : ℤ) (β : Fin n → ℂˣ),
      glSatakeEvalHom β (((glHeckeDetUnit q n ^ m : (GLSatakeAlg n)ˣ) : GLSatakeAlg n)) =
        (∏ i : Fin n, (β i : ℂ)) ^ m := fun m β ↦ by
    simpa using (glDetShiftAut_glHeckeGen_and_det_zpow q n 0 1 m β 1).2.2
  exact ⟨by rw [(splitBaseChangeHom_glHeckeGen_tmul q (Nat.sub_le n k) (fun _ ↦ 1)).1,
      Nat.sub_sub_self hk, sq]; ring,
    glSatakeAlg_ext_eval fun α ↦ by
      rw [(splitBaseChangeHom_glHeckeGen_tmul q (le_refl n) α).2, Nat.sub_self,
        sphericalHeckeScalar_self, sphericalHeckeScalar_zero, mul_one, map_one,
        mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (α i).ne_zero)],
    glSatakeAlg_ext_eval fun α ↦ by
      rw [glSatakeEvalHom_splitBaseChangeHom_tmul, hdet a α, hdet b (fun i ↦ (α i)⁻¹),
        hdet (a - b) α, show (∏ i : Fin n, (((α i)⁻¹ : ℂˣ) : ℂ)) = (∏ i : Fin n, (α i : ℂ))⁻¹ by
          simp [Units.val_inv_eq_inv_val], inv_zpow, ← zpow_neg,
        ← zpow_add₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (α i).ne_zero), sub_eq_add_neg],
    fun hrj ↦ hrj.elim (fun hr ↦ by rw [(glHeckeGen_zero_and_of_gt q n).2 hr,
      TensorProduct.zero_tmul, map_zero]) (fun hj ↦ by rw [(glHeckeGen_zero_and_of_gt q n).2 hj,
      TensorProduct.tmul_zero, map_zero])⟩
theorem splitTwistedSwap_glHeckeGen_tmul (q : ℕ) {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n) :
    splitTwistedSwap n (glHeckeGen q n k ⊗ₜ[ℂ] glHeckeGen q n j) =
      ((((glHeckeDetUnit q n)⁻¹ : (GLSatakeAlg n)ˣ) : GLSatakeAlg n) * glHeckeGen q n (n - j)) ⊗ₜ[ℂ]
      ((((glHeckeDetUnit q n)⁻¹ : (GLSatakeAlg n)ˣ) : GLSatakeAlg n) * glHeckeGen q n (n - k)) := by
  rw [splitTwistedSwap_tmul, glSatakeContragredient_glHeckeGen q hj,
    glSatakeContragredient_glHeckeGen q hk]
theorem splitBaseChangeHom_antiInvariant_and_detShift {n : ℕ}
    {F : GLSatakeAlg n ⊗[ℂ] GLSatakeAlg n} (hF : splitTwistedSwap n F = -F)
    (c : ℂˣ) (f₁ f₂ : GLSatakeAlg n) :
    splitBaseChangeHom n F = 0 ∧
    (∀ p : (Fin n → ℂˣ) × (Fin n → ℂˣ), IsSplitSatakeSelfDualPair p →
      glSatakePairEvalHom p F = 0) ∧
    splitBaseChangeHom n (glDetShiftAut n c f₁ ⊗ₜ[ℂ] glDetShiftAut n c⁻¹ f₂) =
      glDetShiftAut n c (splitBaseChangeHom n (f₁ ⊗ₜ[ℂ] f₂)) := by
  have hb0 : splitBaseChangeHom n F = 0 := by
    have hsw := AlgHom.congr_fun (splitBaseChangeHom_comp_splitTwistedSwap n) F
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hF, map_neg] at hsw
    exact glSatakeAlg_ext_eval fun α ↦ by
      have hα := congrArg (glSatakeEvalHom α) hsw
      rw [map_neg] at hα; rw [map_zero]; linear_combination -hα / 2
  refine ⟨hb0, fun p hp ↦ by
      rw [AlgHom.congr_fun
        ((splitFundamentalLemma_eval_eq_iff_isSplitSatakeSelfDualPair p).mpr hp) F,
        AlgHom.comp_apply, hb0, map_zero],
    glSatakeAlg_ext_eval fun α ↦ ?_⟩
  rw [glSatakeEvalHom_splitBaseChangeHom_tmul, glSatakeEvalHom_glDetShiftAut,
    glSatakeEvalHom_glDetShiftAut, glSatakeEvalHom_glDetShiftAut,
    glSatakeEvalHom_splitBaseChangeHom_tmul]
  exact congrArg (_ * ·) (congrArg (fun β ↦ glSatakeEvalHom β f₂)
    (funext fun i ↦ by rw [mul_inv, mul_comm]))

end SplitUnramifiedFundamentalLemma

/-! ### 3. Inert-Place Unramified Fundamental Lemma and Parabolic Constant-Term Descent -/

section InertFundamentalLemmaAndParabolicDescent
/-- **Inert Unit-Element Fundamental Lemma** (Kottwitz 1986; Labesse 2011). -/
theorem inertFundamentalLemma_unit (n : ℕ) (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) :
    inertBaseChangeHom n η 1 = 1 ∧ inertBaseChangeStdHom n 1 = 1 ∧
    inertBaseChangeTwistedHom n 1 = 1 ∧
    unitarySatakeEvalHom z (inertBaseChangeHom n η 1) = 1 :=
  ⟨map_one _, map_one _, map_one _, by rw [map_one, map_one]⟩
/-- **Sign-Twist Compatibility of Inert Base Change**:
$b_{\mathrm{inert}}^{(\eta)} = b_{\mathrm{inert}}^{(+1)} \circ \chi_\eta$, scaling $T_{n, k}$
by $\eta^k$ (and by $(-1)^k$ for unstable $\eta = -1$). -/
theorem inertBaseChangeHom_signTwist_compat (q n k : ℕ) (η : ℂˣ) :
    inertBaseChangeHom n η = (inertBaseChangeStdHom n).comp (glDetShiftAut n η).toAlgHom ∧
    inertBaseChangeHom n η (glHeckeGen q n k) =
      ((η : ℂ) ^ k) • inertBaseChangeStdHom n (glHeckeGen q n k) ∧
    inertBaseChangeTwistedHom n (glHeckeGen q n k) =
      ((-1 : ℂ) ^ k) • inertBaseChangeStdHom n (glHeckeGen q n k) := by
  have hfac : ∀ u : ℂˣ, inertBaseChangeHom n u =
      (inertBaseChangeStdHom n).comp (glDetShiftAut n u).toAlgHom := fun u ↦
    AlgHom.ext fun f ↦ unitarySatakeAlg_ext_eval fun z ↦ by
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, inertBaseChangeStdHom_eq,
        unitarySatakeEvalHom_inertBaseChangeHom, unitarySatakeEvalHom_inertBaseChangeHom,
        glSatakeEvalHom_glDetShiftAut]
      exact congrArg (fun β ↦ glSatakeEvalHom β f) (funext fun i ↦ by
        rw [inertTwistedSatakeTuple_apply, inertTwistedSatakeTuple_apply]; split_ifs <;> simp)
  have hgen : ∀ u : ℂˣ, inertBaseChangeHom n u (glHeckeGen q n k) =
      ((u : ℂ) ^ k) • inertBaseChangeStdHom n (glHeckeGen q n k) := fun u ↦ by
    rw [hfac u, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      (glDetShiftAut_glHeckeGen_and_det_zpow q n k u 0 (fun _ ↦ 1) 1).2.1, map_smul]
  exact ⟨hfac η, hgen η, by change inertBaseChangeHom n (-1) _ = _; simpa using hgen (-1)⟩
/-- **Kottwitz–Labesse Inert Spherical Fundamental Lemma (Exact Matching & Duality)**. -/
theorem inertFundamentalLemma_eval_and_spectral {n : ℕ} (η : ℂˣ) (α₀ : Fin n → ℂˣ)
    (z₀ : Fin (n / 2) → ℂˣ) :
    (glSatakeEvalHom α₀ = (unitarySatakeEvalHom z₀).comp (inertBaseChangeHom n η) ↔
      unramifiedSatakeInvPoly (fun i ↦ (α₀ i : ℂ)) =
        unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z₀ i : ℂ))) ∧
    (η ^ 2 = 1 → ∀ {ι : Type*} (S : Finset ι) (m : ι → ℂ) (α : ι → Fin n → ℂˣ)
      (z : ι → Fin (n / 2) → ℂˣ),
      (∀ i ∈ S, unramifiedSatakeInvPoly (fun j ↦ (α i j : ℂ)) =
        unramifiedSatakeInvPoly (fun j ↦ (inertTwistedSatakeTuple η (z i) j : ℂ))) →
      ∀ f : GLSatakeAlg n,
        glSphericalSpectralPairing S m α f =
          unitarySphericalSpectralPairing S m z (inertBaseChangeHom n η f) ∧
        glSphericalSpectralPairing S m α (glSatakeContragredient n f) =
          glSphericalSpectralPairing S m α f) := by
  have hiff : ∀ (α : Fin n → ℂˣ) (z : Fin (n / 2) → ℂˣ),
      glSatakeEvalHom α = (unitarySatakeEvalHom z).comp (inertBaseChangeHom n η) ↔
        unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ)) =
          unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ)) := fun α z ↦ by
    rw [show (unitarySatakeEvalHom z).comp (inertBaseChangeHom n η) =
        glSatakeEvalHom (inertTwistedSatakeTuple η z) from
        AlgHom.ext fun f ↦ unitarySatakeEvalHom_inertBaseChangeHom η z f,
      glSatakeEvalHom_eq_iff_exists_perm, ← splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq,
      splitSatakeMultiset_eq_iff_exists_perm]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, funext fun i ↦ congrArg Units.val (congrFun hσ i)⟩,
      fun ⟨σ, hσ⟩ ↦ ⟨σ, funext fun i ↦ Units.ext (congrFun hσ i)⟩⟩
  refine ⟨hiff α₀ z₀, fun hη _ S m α z hmatch f ↦ ⟨by
      simp only [glSphericalSpectralPairing_apply, unitarySphericalSpectralPairing_apply]
      exact Finset.sum_congr rfl fun i hi ↦ congrArg (m i * ·)
        (by simpa using AlgHom.congr_fun ((hiff _ _).mpr (hmatch i hi)) f), by
      simp only [glSphericalSpectralPairing_apply]
      refine Finset.sum_congr rfl fun i hi ↦ congrArg (m i * ·) ?_
      have heq := (hiff (α i) (z i)).mpr (hmatch i hi)
      have h1 := AlgHom.congr_fun heq (glSatakeContragredient n f)
      have h2 := AlgHom.congr_fun heq f
      simp only [AlgHom.comp_apply, inertBaseChangeHom_contragredient hη f] at h1 h2
      exact h1.trans h2.symm⟩⟩
private def glParabolicDescentPair (n₁ n₂ : ℕ) :
    { φ : GLSatakeAlg (n₁ + n₂) →ₐ[ℂ] GLSatakeAlg n₁ ⊗[ℂ] GLSatakeAlg n₂ //
      ∀ α₁ α₂ f, glSatakeBlockEvalHom α₁ α₂ (φ f) = glSatakeEvalHom (Fin.append α₁ α₂) f } := by
  let reynolds (n : ℕ) : AddMonoidAlgebra ℂ (Fin n → ℤ) →ₗ[ℂ] GLSatakeAlg n :=
    let perm (σ : Equiv.Perm (Fin n)) :
        AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) :=
      AddMonoidAlgebra.lift ℂ _ (Fin n → ℤ)
        { toFun := fun e ↦ single (fun i ↦ Multiplicative.toAdd e (σ.symm i)) 1
          map_one' := rfl
          map_mul' := fun _ _ ↦ by rw [AddMonoidAlgebra.single_mul_single, one_mul]; rfl }
    let hp (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ) (p : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
        laurentSatakeEval α (perm σ p) = laurentSatakeEval (α ∘ σ) p :=
      congrArg (fun φ ↦ φ p) (show (laurentSatakeEval α).comp (perm σ) =
          laurentSatakeEval (α ∘ σ) from laurentAlgHom_ext_single fun e ↦ by
        simp only [AlgHom.comp_apply, perm, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk,
          OneHom.coe_mk, toAdd_ofAdd, one_smul, laurentSatakeEval_single_tfl, one_mul]
        congr 1; exact (Equiv.prod_comp σ (fun j ↦ (α j) ^ (e (σ.symm j)))).symm.trans
          (Finset.prod_congr rfl fun _ _ ↦ by simp))
    let c : ℂ := ((n.factorial : ℕ) : ℂ)⁻¹
    { toFun := fun p ↦ ⟨fun α ↦ c * ∑ σ : Equiv.Perm (Fin n), laurentSatakeEval (α ∘ σ) p,
         fun τ α ↦ congrArg _ <| Equiv.sum_comp (Equiv.mulLeft τ)
           (fun σ : Equiv.Perm (Fin n) ↦ laurentSatakeEval (α ∘ σ) p),
         ⟨c • ∑ σ : Equiv.Perm (Fin n), perm σ p, fun α ↦ by simp [hp]⟩⟩
      map_add' := fun _ _ ↦ glSatakeAlg_ext_eval fun _ ↦ by
        simp only [map_add, glSatakeEvalHom_mk, Finset.sum_add_distrib, mul_add]
      map_smul' := fun _ _ ↦ glSatakeAlg_ext_eval fun _ ↦ by
        simp only [map_smul, glSatakeEvalHom_mk, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
  let lsplit : AddMonoidAlgebra ℂ (Fin (n₁ + n₂) → ℤ) →ₐ[ℂ]
      AddMonoidAlgebra ℂ (Fin n₁ → ℤ) ⊗[ℂ] AddMonoidAlgebra ℂ (Fin n₂ → ℤ) :=
    AddMonoidAlgebra.lift ℂ _ (Fin (n₁ + n₂) → ℤ)
      { toFun := fun e ↦ single (fun i : Fin n₁ ↦ Multiplicative.toAdd e (Fin.castAdd n₂ i)) 1 ⊗ₜ[ℂ]
          single (fun j : Fin n₂ ↦ Multiplicative.toAdd e (Fin.natAdd n₁ j)) 1
        map_one' := rfl
        map_mul' := fun _ _ ↦ by rw [Algebra.TensorProduct.tmul_mul_tmul,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul]; rfl }
  let L (β₁ : Fin n₁ → ℂˣ) (β₂ : Fin n₂ → ℂˣ) :=
    Algebra.TensorProduct.lift (laurentSatakeEval β₁) (laurentSatakeEval β₂)
      (fun _ _ ↦ Commute.all _ _)
  let raw (f : GLSatakeAlg (n₁ + n₂)) : GLSatakeAlg n₁ ⊗[ℂ] GLSatakeAlg n₂ :=
    TensorProduct.map (reynolds n₁) (reynolds n₂) (lsplit (Classical.choose f.is_laurent))
  have hraw : ∀ α₁ α₂ f,
      glSatakeBlockEvalHom α₁ α₂ (raw f) = glSatakeEvalHom (Fin.append α₁ α₂) f := fun α₁ α₂ f ↦ by
    have hsp : ∀ β₁ β₂ p, L β₁ β₂ (lsplit p) = laurentSatakeEval (Fin.append β₁ β₂) p :=
      fun β₁ β₂ p ↦ congrArg (fun φ ↦ φ p) (show (L β₁ β₂).comp lsplit =
          laurentSatakeEval (Fin.append β₁ β₂) from laurentAlgHom_ext_single fun e ↦ by
        simp only [AlgHom.comp_apply, lsplit, L, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk,
          OneHom.coe_mk, toAdd_ofAdd, one_smul, Algebra.TensorProduct.lift_tmul,
          laurentSatakeEval_single_tfl, one_mul]
        rw [← Units.val_mul, Fin.prod_univ_add]; congr 1; simp [Fin.append_left, Fin.append_right])
    dsimp only [raw]
    rw [show glSatakeBlockEvalHom α₁ α₂ (TensorProduct.map (reynolds n₁) (reynolds n₂)
          (lsplit (Classical.choose f.is_laurent))) =
        (((n₁.factorial : ℕ) : ℂ)⁻¹ * ((n₂.factorial : ℕ) : ℂ)⁻¹) *
          ∑ σ₁ : Equiv.Perm (Fin n₁), ∑ σ₂ : Equiv.Perm (Fin n₂),
            L (α₁ ∘ σ₁) (α₂ ∘ σ₂) (lsplit (Classical.choose f.is_laurent)) from
      (lsplit (Classical.choose f.is_laurent)).inductionOn (fun _ _ ↦ by
        rw [TensorProduct.map_tmul, glSatakeBlockEvalHom_tmul]
        dsimp only [reynolds, LinearMap.coe_mk, AddHom.coe_mk]
        rw [glSatakeEvalHom_mk, glSatakeEvalHom_mk]
        simp_rw [L, Algebra.TensorProduct.lift_tmul, ← Finset.mul_sum, ← Finset.sum_mul]; ring)
        (fun _ _ h₁ h₂ ↦ by simp_rw [map_add, h₁, h₂, Finset.sum_add_distrib, mul_add])]
    simp_rw [show ∀ (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)),
        L (α₁ ∘ σ₁) (α₂ ∘ σ₂) (lsplit (Classical.choose f.is_laurent)) =
        f.toFun (Fin.append α₁ α₂) from fun σ₁ σ₂ ↦ by
      rw [hsp, ← Classical.choose_spec f.is_laurent]
      let π : Equiv.Perm (Fin (n₁ + n₂)) :=
        finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv)
      rw [show Fin.append (α₁ ∘ σ₁) (α₂ ∘ σ₂) = Fin.append α₁ α₂ ∘ π from funext fun k ↦ by
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;>
          simp [π, Fin.append_left, Fin.append_right], f.inv π],
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₁),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₂)]; rfl
  exact ⟨{ toFun := raw, map_one' := glSatakeTensor_ext_eval fun _ _ ↦ by rw [hraw]; simp
           map_mul' := fun _ _ ↦ glSatakeTensor_ext_eval fun _ _ ↦ by simp only [hraw, map_mul]
           map_zero' := glSatakeTensor_ext_eval fun _ _ ↦ by rw [hraw]; simp
           map_add' := fun _ _ ↦ glSatakeTensor_ext_eval fun _ _ ↦ by simp only [hraw, map_add]
           commutes' := fun _ ↦ glSatakeTensor_ext_eval fun _ _ ↦ by
             rw [hraw, AlgHom.commutes, AlgHom.commutes] }, hraw⟩
/-- **$\mathrm{GL}_{n_1 + n_2}$ Parabolic Satake Constant-Term Descent**. -/
def glParabolicDescent (n₁ n₂ : ℕ) :
    GLSatakeAlg (n₁ + n₂) →ₐ[ℂ] GLSatakeAlg n₁ ⊗[ℂ] GLSatakeAlg n₂ :=
  (glParabolicDescentPair n₁ n₂).1
@[simp] theorem glSatakeBlockEvalHom_glParabolicDescent {n₁ n₂ : ℕ} (α₁ : Fin n₁ → ℂˣ)
    (α₂ : Fin n₂ → ℂˣ) (f : GLSatakeAlg (n₁ + n₂)) :
    glSatakeBlockEvalHom α₁ α₂ (glParabolicDescent n₁ n₂ f) =
      glSatakeEvalHom (Fin.append α₁ α₂) f := (glParabolicDescentPair n₁ n₂).2 α₁ α₂ f
private lemma esymm_aeval_of_invPoly_mul {m m₁ m₂ : ℕ} (w : Fin m → ℂ) (w₁ : Fin m₁ → ℂ)
    (w₂ : Fin m₂ → ℂ)
    (hpoly : unramifiedSatakeInvPoly w = unramifiedSatakeInvPoly w₁ * unramifiedSatakeInvPoly w₂)
    (d : ℕ) : MvPolynomial.aeval w (esymm (Fin m) ℂ d) =
      ∑ i ∈ Finset.range (d + 1), MvPolynomial.aeval w₁ (esymm (Fin m₁) ℂ i) *
        MvPolynomial.aeval w₂ (esymm (Fin m₂) ℂ (d - i)) := by
  have hc := congrArg (fun P : ℂ[X] ↦ P.coeff d) hpoly
  rw [coeff_unramifiedSatakeInvPoly, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp_rw [coeff_unramifiedSatakeInvPoly] at hc
  rw [Finset.sum_congr rfl fun i hi ↦ (by
      have hid : i + (d - i) = d := by have := Finset.mem_range.mp hi; omega
      rw [← mul_assoc, mul_right_comm ((-1 : ℂ) ^ i), ← pow_add, hid, mul_assoc] :
        (-1 : ℂ) ^ i * MvPolynomial.aeval w₁ (esymm (Fin m₁) ℂ i) *
          ((-1 : ℂ) ^ (d - i) * MvPolynomial.aeval w₂ (esymm (Fin m₂) ℂ (d - i))) =
        (-1 : ℂ) ^ d * (MvPolynomial.aeval w₁ (esymm (Fin m₁) ℂ i) *
          MvPolynomial.aeval w₂ (esymm (Fin m₂) ℂ (d - i)))), ← Finset.mul_sum] at hc
  exact mul_left_cancel₀ (pow_ne_zero d (by norm_num : (-1 : ℂ) ≠ 0)) hc
private lemma invPoly_fin_append {m₁ m₂ : ℕ} (w₁ : Fin m₁ → ℂ) (w₂ : Fin m₂ → ℂ) :
    unramifiedSatakeInvPoly (Fin.append w₁ w₂) =
      unramifiedSatakeInvPoly w₁ * unramifiedSatakeInvPoly w₂ := by
  rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def,
    Fin.prod_univ_add]
  congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦ by simp [Fin.append_left, Fin.append_right]
/-- **Vandermonde Parabolic Descent on Elementary Symmetric Elements and Determinant Unit**. -/
theorem glParabolicDescent_glSatakeEsymm_and_det (q n₁ n₂ k : ℕ) :
    glParabolicDescent n₁ n₂ (glSatakeEsymm (n₁ + n₂) k) =
      ∑ i ∈ Finset.range (k + 1), glSatakeEsymm n₁ i ⊗ₜ[ℂ] glSatakeEsymm n₂ (k - i) ∧
    glParabolicDescent n₁ n₂ (glHeckeGen q (n₁ + n₂) (n₁ + n₂)) =
      glHeckeGen q n₁ n₁ ⊗ₜ[ℂ] glHeckeGen q n₂ n₂ :=
  ⟨glSatakeTensor_ext_eval fun α₁ α₂ ↦ by
      rw [glSatakeBlockEvalHom_glParabolicDescent, glSatakeEvalHom_glSatakeEsymm, map_sum,
        fin_append_comp (fun x : ℂˣ ↦ (x : ℂ)) α₁ α₂,
        esymm_aeval_of_invPoly_mul _ _ _ (invPoly_fin_append _ _)]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [glSatakeBlockEvalHom_tmul, glSatakeEvalHom_glSatakeEsymm, glSatakeEvalHom_glSatakeEsymm]
        rfl,
    glSatakeTensor_ext_eval fun α₁ α₂ ↦ by
      rw [glSatakeBlockEvalHom_glParabolicDescent, glSatakeBlockEvalHom_tmul,
        glSatakeEvalHom_glHeckeGen, glSatakeEvalHom_glHeckeGen, glSatakeEvalHom_glHeckeGen,
        sphericalHeckeScalar_self, sphericalHeckeScalar_self, sphericalHeckeScalar_self,
        Fin.prod_univ_add]
      congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦ by simp [Fin.append_left, Fin.append_right]⟩
/-- Compatibility of `glParabolicDescent` with contragredient, central shifts, and split base
change. -/
theorem glParabolicDescent_splitBaseChangeHom_comm (n₁ n₂ : ℕ) (c : ℂˣ)
    (f₁ f₂ : GLSatakeAlg (n₁ + n₂)) :
    glParabolicDescent n₁ n₂ (glSatakeContragredient (n₁ + n₂) f₂) =
      (Algebra.TensorProduct.map (glSatakeContragredient n₁).toAlgHom
        (glSatakeContragredient n₂).toAlgHom) (glParabolicDescent n₁ n₂ f₂) ∧
    glParabolicDescent n₁ n₂ (glDetShiftAut (n₁ + n₂) c f₁) =
      (Algebra.TensorProduct.map (glDetShiftAut n₁ c).toAlgHom
        (glDetShiftAut n₂ c).toAlgHom) (glParabolicDescent n₁ n₂ f₁) ∧
    glParabolicDescent n₁ n₂ (splitBaseChangeHom (n₁ + n₂) (f₁ ⊗ₜ[ℂ] f₂)) =
      glParabolicDescent n₁ n₂ f₁ *
        (Algebra.TensorProduct.map (glSatakeContragredient n₁).toAlgHom
          (glSatakeContragredient n₂).toAlgHom) (glParabolicDescent n₁ n₂ f₂) := by
  have hcomp : ∀ (g : ℂˣ → ℂˣ) (φ : ∀ m, GLSatakeAlg m →ₐ[ℂ] GLSatakeAlg m),
      (∀ m α x, glSatakeEvalHom α (φ m x) = glSatakeEvalHom (g ∘ α) x) →
      ∀ f, glParabolicDescent n₁ n₂ (φ (n₁ + n₂) f) =
        Algebra.TensorProduct.map (φ n₁) (φ n₂) (glParabolicDescent n₁ n₂ f) :=
    fun g φ hφ f ↦ glSatakeTensor_ext_eval fun α₁ α₂ ↦ by
      have hm : (glSatakeBlockEvalHom α₁ α₂).comp (Algebra.TensorProduct.map (φ n₁) (φ n₂)) =
          glSatakeBlockEvalHom (g ∘ α₁) (g ∘ α₂) := Algebra.TensorProduct.ext' fun _ _ ↦ by
        simp [hφ]
      rw [glSatakeBlockEvalHom_glParabolicDescent, hφ,
        ← AlgHom.comp_apply (glSatakeBlockEvalHom α₁ α₂), hm,
        glSatakeBlockEvalHom_glParabolicDescent,
        show g ∘ Fin.append α₁ α₂ = Fin.append (g ∘ α₁) (g ∘ α₂) from fin_append_comp g α₁ α₂]
  have hvee := hcomp Inv.inv (fun m ↦ (glSatakeContragredient m).toAlgHom)
    (fun _ _ _ ↦ glSatakeEvalHom_contragredient _ _) f₂
  have hsh := hcomp (c * ·) (fun m ↦ (glDetShiftAut m c).toAlgHom)
    (fun _ _ _ ↦ glSatakeEvalHom_glDetShiftAut c _ _) f₁
  exact ⟨hvee, hsh, by rw [splitBaseChangeHom_tmul, map_mul]; exact congrArg (_ * ·) hvee⟩
private def unitarySatakeAlgHomOfEsymm {n : ℕ} {A X : Type*} [CommRing A] [Algebra ℂ A]
    (evA : X → (A →ₐ[ℂ] ℂ)) (hsep : ∀ {a₁ a₂ : A}, (∀ x, evA x a₁ = evA x a₂) → a₁ = a₂)
    (emb : X → (Fin (n / 2) → ℂˣ)) (E : Fin (n / 2) → A)
    (hE : ∀ (x : X) (k : Fin (n / 2)), evA x (E k) =
      MvPolynomial.aeval (fun j ↦ (emb x j : ℂ) + (emb x j : ℂ)⁻¹)
        (esymm (Fin (n / 2)) ℂ (k.1 + 1))) :
    { φ : UnitarySatakeAlg n →ₐ[ℂ] A // ∀ x g, evA x (φ g) = unitarySatakeEvalHom (emb x) g } := by
  have hcomp : ∀ (φ : A →ₐ[ℂ] ℂ) (Q : MvPolynomial (Fin (n / 2)) ℂ),
      φ (MvPolynomial.aeval E Q) = MvPolynomial.aeval (fun k ↦ φ (E k)) Q := fun φ Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C _ => simp [← MvPolynomial.algebraMap_eq] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X _ _ ih => simp [map_mul, ih]
  have hesym : ∀ (w : Fin (n / 2) → ℂ) (Q : MvPolynomial (Fin (n / 2)) ℂ),
      MvPolynomial.aeval w (MvPolynomial.esymmAlgHom (Fin (n / 2)) ℂ (n / 2) Q).1 =
        MvPolynomial.aeval (fun k : Fin (n / 2) ↦
          MvPolynomial.aeval w (esymm (Fin (n / 2)) ℂ (k.1 + 1))) Q := fun w Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C _ => simp [← MvPolynomial.algebraMap_eq] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X _ _ ih =>
      simp only [map_mul, Subalgebra.coe_mul, ih, MvPolynomial.aeval_X]
      congr 1; simp [MvPolynomial.esymmAlgHom]
  let raw (g : UnitarySatakeAlg n) : A := MvPolynomial.aeval E (Classical.choose
    (MvPolynomial.esymmAlgHom_surjective (σ := Fin (n / 2)) ℂ (le_of_eq (Fintype.card_fin _))
      (Classical.choose (symmTraceToUnitarySatake_surjective n g))))
  have hraw : ∀ x g, evA x (raw g) = unitarySatakeEvalHom (emb x) g := fun x g ↦ by
    dsimp only [raw]
    rw [hcomp, show (fun k : Fin (n / 2) ↦ evA x (E k)) = fun k ↦
        MvPolynomial.aeval (fun j ↦ (emb x j : ℂ) + (emb x j : ℂ)⁻¹)
          (esymm (Fin (n / 2)) ℂ (k.1 + 1)) from funext (hE x), ← hesym,
      Classical.choose_spec (MvPolynomial.esymmAlgHom_surjective (σ := Fin (n / 2)) ℂ
        (le_of_eq (Fintype.card_fin _)) _), ← unitarySatakeEvalHom_symmTraceToUnitarySatake,
      Classical.choose_spec (symmTraceToUnitarySatake_surjective n g)]
  exact ⟨{ toFun := raw, map_one' := hsep fun _ ↦ by simp [hraw]
           map_mul' := fun _ _ ↦ hsep fun _ ↦ by simp [hraw]
           map_zero' := hsep fun _ ↦ by simp [hraw]
           map_add' := fun _ _ ↦ hsep fun _ ↦ by simp [hraw]
           commutes' := fun _ ↦ hsep fun _ ↦ by rw [hraw, AlgHom.commutes, AlgHom.commutes] }, hraw⟩
/-- Torus embedding and constant-term descent for
$\mathrm{Res}_{E/F}\mathrm{GL}_r \times \mathrm{U}(n_0) \subset \mathrm{U}(2r + n_0)$. -/
@[expose] def unitaryParabolicTorusEmbed (r n₀ : ℕ) (α : Fin r → ℂˣ) (z₀ : Fin (n₀ / 2) → ℂˣ) :
    Fin ((2 * r + n₀) / 2) → ℂˣ :=
  Fin.append α z₀ ∘ finCongr (by omega : (2 * r + n₀) / 2 = r + n₀ / 2)
private def traceCoordPolyHom_tfl (m : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin m → ℤ) :=
  MvPolynomial.aeval fun k : Fin m ↦
    AddMonoidAlgebra.single (Pi.single k (1 : ℤ)) (1 : ℂ) +
      AddMonoidAlgebra.single (Pi.single k (-1 : ℤ)) (1 : ℂ)

private lemma laurentSatakeEval_traceCoordPolyHom_tfl {m : ℕ} (z : Fin m → ℂˣ)
    (P : MvPolynomial (Fin m) ℂ) :
    laurentSatakeEval z (traceCoordPolyHom_tfl m P) =
      MvPolynomial.aeval (fun k : Fin m ↦ (z k : ℂ) + (z k : ℂ)⁻¹) P :=
  congrArg (fun φ ↦ φ P) (show (laurentSatakeEval z).comp (traceCoordPolyHom_tfl m) =
      MvPolynomial.aeval (fun k : Fin m ↦ (z k : ℂ) + (z k : ℂ)⁻¹) from
    MvPolynomial.algHom_ext fun k ↦ by
      simp only [AlgHom.comp_apply, traceCoordPolyHom_tfl, MvPolynomial.aeval_X, map_add,
        laurentSatakeEval_single_tfl, one_mul]
      have hp : ∀ a : ℤ, (∏ j : Fin m, (z j) ^ ((Pi.single k a : Fin m → ℤ) j)) = (z k) ^ a :=
        fun a ↦ by
          rw [Finset.prod_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
            (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
      rw [hp 1, hp (-1), zpow_one, zpow_neg_one, Units.val_inv_eq_inv_val])

private def unitaryParabolicDescentPair (r n₀ : ℕ) :
    { φ : UnitarySatakeAlg (2 * r + n₀) →ₐ[ℂ] GLSatakeAlg r ⊗[ℂ] UnitarySatakeAlg n₀ //
      ∀ (p : (Fin r → ℂˣ) × (Fin (n₀ / 2) → ℂˣ)) (g : UnitarySatakeAlg (2 * r + n₀)),
        mixedParabolicSatakeEvalHom p.1 p.2 (φ g) =
          unitarySatakeEvalHom (unitaryParabolicTorusEmbed r n₀ p.1 p.2) g } :=
  let glTr (d : ℕ) : GLSatakeAlg r :=
    ⟨fun α ↦ MvPolynomial.aeval (fun i : Fin r ↦ (α i : ℂ) + (α i : ℂ)⁻¹) (esymm (Fin r) ℂ d),
     fun σ α ↦ by
       change MvPolynomial.aeval ((fun i : Fin r ↦ (α i : ℂ) + (α i : ℂ)⁻¹) ∘ σ) _ = _
       rw [← MvPolynomial.aeval_rename, MvPolynomial.esymm_isSymmetric (Fin r) ℂ d σ],
     ⟨traceCoordPolyHom_tfl r (esymm (Fin r) ℂ d),
       fun α ↦ (laurentSatakeEval_traceCoordPolyHom_tfl α _).symm⟩⟩
  unitarySatakeAlgHomOfEsymm (n := 2 * r + n₀)
    (fun p : (Fin r → ℂˣ) × (Fin (n₀ / 2) → ℂˣ) ↦ mixedParabolicSatakeEvalHom p.1 p.2)
    (fun h ↦ mixedParabolicSatakeTensor_ext_eval fun α z ↦ h (α, z))
    (fun p ↦ unitaryParabolicTorusEmbed r n₀ p.1 p.2)
    (fun k ↦ ∑ i ∈ Finset.range (k.1 + 2), glTr i ⊗ₜ[ℂ]
      symmTraceToUnitarySatake n₀ ⟨esymm (Fin (n₀ / 2)) ℂ (k.1 + 1 - i),
        MvPolynomial.esymm_isSymmetric _ _ _⟩) fun ⟨α, z₀⟩ k ↦ by
    have hpoly : unramifiedSatakeInvPoly (fun j ↦ (unitaryParabolicTorusEmbed r n₀ α z₀ j : ℂ) +
        (unitaryParabolicTorusEmbed r n₀ α z₀ j : ℂ)⁻¹) =
      unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ) + (α i : ℂ)⁻¹) *
        unramifiedSatakeInvPoly (fun j ↦ (z₀ j : ℂ) + (z₀ j : ℂ)⁻¹) := by
      rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def,
        ← Equiv.prod_comp (finCongr (by omega : (2 * r + n₀) / 2 = r + n₀ / 2)).symm,
        Fin.prod_univ_add]
      congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦ by
        simp [unitaryParabolicTorusEmbed, Fin.append_left, Fin.append_right]
    rw [map_sum, esymm_aeval_of_invPoly_mul _ _ _ hpoly]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [mixedParabolicSatakeEvalHom_tmul, unitarySatakeEvalHom_symmTraceToUnitarySatake]; rfl
/-- Parabolic Satake constant-term descent from `UnitarySatakeAlg (2 * r + n₀)`. -/
def unitaryParabolicDescent (r n₀ : ℕ) :
    UnitarySatakeAlg (2 * r + n₀) →ₐ[ℂ] GLSatakeAlg r ⊗[ℂ] UnitarySatakeAlg n₀ :=
  (unitaryParabolicDescentPair r n₀).1
@[simp] theorem mixedParabolicSatakeEvalHom_unitaryParabolicDescent {r n₀ : ℕ} (α : Fin r → ℂˣ)
    (z₀ : Fin (n₀ / 2) → ℂˣ) (g : UnitarySatakeAlg (2 * r + n₀)) :
    mixedParabolicSatakeEvalHom α z₀ (unitaryParabolicDescent r n₀ g) =
      unitarySatakeEvalHom (unitaryParabolicTorusEmbed r n₀ α z₀) g :=
  (unitaryParabolicDescentPair r n₀).2 (α, z₀) g
/-- Canonical reindexing isomorphism `GLSatakeAlg m →ₐ[ℂ] GLSatakeAlg n` along `m = n`. -/
@[expose] def glCongrAlgHom {m n : ℕ} (h : m = n) : GLSatakeAlg m →ₐ[ℂ] GLSatakeAlg n :=
  h ▸ AlgHom.id ℂ (GLSatakeAlg m)
@[simp] theorem glSatakeEvalHom_glCongrAlgHom {m n : ℕ} (h : m = n) (β : Fin n → ℂˣ)
    (f : GLSatakeAlg m) :
    glSatakeEvalHom β (glCongrAlgHom h f) = glSatakeEvalHom (β ∘ finCongr h) f := by subst h; rfl
/-- **Commutativity of Inert Base Change with Parabolic Constant-Term Descent** (Clozel 1990;
Labesse 2011, §4.4). -/
theorem unitaryParabolicDescent_comp_inertBaseChangeHom (r n₀ : ℕ) (η : ℂˣ) :
    let bGLr : GLSatakeAlg (r + r) →ₐ[ℂ] GLSatakeAlg r :=
      ((splitBaseChangeHom r).comp
        (Algebra.TensorProduct.map (glDetShiftAut r η).toAlgHom (glDetShiftAut r η).toAlgHom)).comp
          (glParabolicDescent r r)
    (unitaryParabolicDescent r n₀).comp (inertBaseChangeHom (2 * r + n₀) η) =
      ((Algebra.TensorProduct.map bGLr (inertBaseChangeHom n₀ η)).comp
        (glParabolicDescent (r + r) n₀)).comp
          (glCongrAlgHom (by omega : 2 * r + n₀ = (r + r) + n₀)) := by
  intro bGLr; have hre : 2 * r + n₀ = (r + r) + n₀ := by omega
  refine AlgHom.ext fun f ↦ mixedParabolicSatakeTensor_ext_eval fun α z₀ ↦ ?_
  have hb : (glSatakeEvalHom α).comp ((splitBaseChangeHom r).comp
      (Algebra.TensorProduct.map (glDetShiftAut r η).toAlgHom (glDetShiftAut r η).toAlgHom)) =
      glSatakeBlockEvalHom (fun i ↦ η * α i) (fun i ↦ η * (α i)⁻¹) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
        glSatakeEvalHom_splitBaseChangeHom_tmul, glSatakeBlockEvalHom_tmul]; rfl
  have hmap : ((mixedParabolicSatakeEvalHom α z₀).comp
        (Algebra.TensorProduct.map bGLr (inertBaseChangeHom n₀ η))) =
      glSatakeBlockEvalHom (Fin.append (fun i ↦ η * α i) (fun i ↦ η * (α i)⁻¹))
        (inertTwistedSatakeTuple η z₀) := Algebra.TensorProduct.ext' fun f₁ _ ↦ by
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, mixedParabolicSatakeEvalHom_tmul,
      glSatakeBlockEvalHom_tmul, unitarySatakeEvalHom_inertBaseChangeHom]
    exact congrArg (· * _) ((AlgHom.congr_fun hb (glParabolicDescent r r f₁)).trans
      (glSatakeBlockEvalHom_glParabolicDescent _ _ f₁))
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    mixedParabolicSatakeEvalHom_unitaryParabolicDescent, unitarySatakeEvalHom_inertBaseChangeHom,
    ← AlgHom.comp_apply (mixedParabolicSatakeEvalHom α z₀), hmap,
    glSatakeBlockEvalHom_glParabolicDescent, glSatakeEvalHom_glCongrAlgHom]
  let lhsTup := inertTwistedSatakeTuple η (unitaryParabolicTorusEmbed r n₀ α z₀)
  let rhsTup := Fin.append (Fin.append (fun i ↦ η * α i) (fun i ↦ η * (α i)⁻¹))
    (inertTwistedSatakeTuple η z₀) ∘ finCongr hre
  have hpoly : unramifiedSatakeInvPoly (fun i ↦ (lhsTup i : ℂ)) =
      unramifiedSatakeInvPoly (fun i ↦ (rhsTup i : ℂ)) := by
    have hodd : Odd (2 * r + n₀) ↔ Odd n₀ := by rw [Nat.odd_iff, Nat.odd_iff]; omega
    rw [unramifiedSatakeInvPoly_inertTwistedSatakeTuple,
      ← Equiv.prod_comp (finCongr (by omega : (2 * r + n₀) / 2 = r + n₀ / 2)).symm,
      Fin.prod_univ_add]
    simp only [unitaryParabolicTorusEmbed, Function.comp_apply, Equiv.apply_symm_apply,
      Fin.append_left, Fin.append_right]
    rw [Finset.prod_mul_distrib, show (if Odd (2 * r + n₀) then (1 - C (η : ℂ) * X) else 1) =
        if Odd n₀ then (1 - C (η : ℂ) * X) else 1 by simp [hodd], mul_assoc,
      ← unramifiedSatakeInvPoly_inertTwistedSatakeTuple, unramifiedSatakeInvPoly_def]
    conv_rhs => rw [unramifiedSatakeInvPoly_def, ← Equiv.prod_comp (finCongr hre).symm,
      Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [rhsTup, Function.comp_apply, Equiv.apply_symm_apply, Fin.append_left,
      Fin.append_right]
  obtain ⟨σ, hσ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
    ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr hpoly)
  change glSatakeEvalHom lhsTup f = glSatakeEvalHom rhsTup f
  rw [show lhsTup = rhsTup ∘ σ from funext fun i ↦ Units.ext (congrFun hσ i),
    glSatakeEvalHom_comp_perm]

end InertFundamentalLemmaAndParabolicDescent

/-! ### 4. Endoscopic Fundamental Lemma Compatibility ($\mathrm{U}(n_1) \times \mathrm{U}(n_2)
\hookrightarrow \mathrm{U}(n)$) -/

section EndoscopicFundamentalLemma
/-- Complex-unit cast of `endoscopicParitySign n m = (-1)^{n - m} ∈ ℤˣ`. -/
@[expose] def endoscopicParitySignComplex (n m : ℕ) : ℂˣ :=
  Units.map (Int.castRingHom ℂ).toMonoidHom (endoscopicParitySign n m)
/-- Value and involutivity properties of `endoscopicParitySignComplex`. -/
theorem endoscopicParitySignComplex_props (n₁ n₂ : ℕ) :
    endoscopicParitySignComplex (n₁ + n₂) n₁ = (-1 : ℂˣ) ^ n₂ ∧
    endoscopicParitySignComplex (n₁ + n₂) n₂ = (-1 : ℂˣ) ^ n₁ ∧
    (endoscopicParitySignComplex (n₁ + n₂) n₁) ^ 2 = 1 ∧
    (endoscopicParitySignComplex (n₁ + n₂) n₂) ^ 2 = 1 := by
  have h1 : endoscopicParitySignComplex (n₁ + n₂) n₁ = (-1 : ℂˣ) ^ n₂ := by
    rw [endoscopicParitySignComplex, endoscopicParitySign_add_left, map_pow]; congr 1; ext; simp
  have h2 : endoscopicParitySignComplex (n₁ + n₂) n₂ = (-1 : ℂˣ) ^ n₁ := by
    rw [endoscopicParitySignComplex, endoscopicParitySign_add_right, map_pow]; congr 1; ext; simp
  exact ⟨h1, h2, by rw [h1, ← pow_mul, mul_comm, pow_mul]; simp,
    by rw [h2, ← pow_mul, mul_comm, pow_mul]; simp⟩
/-- **Unramified Elliptic Endoscopic Dual-Torus Embedding** with Kottwitz–Labesse parity twists. -/
@[expose] def endoscopicTorusEmbed (n₁ n₂ : ℕ) (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) :
    Fin ((n₁ + n₂) / 2) → ℂˣ := fun k ↦
  if h₁ : k.1 < n₁ / 2 then endoscopicParitySignComplex (n₁ + n₂) n₁ * z₁ ⟨k.1, h₁⟩
  else if h₂ : k.1 - n₁ / 2 < n₂ / 2 then
    endoscopicParitySignComplex (n₁ + n₂) n₂ * z₂ ⟨k.1 - n₁ / 2, h₂⟩
  else (-1 : ℂˣ)
private lemma prod_endoscopicTorusEmbed {M : Type*} [CommMonoid M] (n₁ n₂ : ℕ)
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) (F : ℂˣ → M) :
    (∏ k : Fin ((n₁ + n₂) / 2), F (endoscopicTorusEmbed n₁ n₂ z₁ z₂ k)) =
      (∏ i : Fin (n₁ / 2), F (endoscopicParitySignComplex (n₁ + n₂) n₁ * z₁ i)) *
      (∏ j : Fin (n₂ / 2), F (endoscopicParitySignComplex (n₁ + n₂) n₂ * z₂ j)) *
      (F (-1 : ℂˣ)) ^ ((n₁ + n₂) / 2 - (n₁ / 2 + n₂ / 2)) := by
  let e : Fin ((n₁ + n₂) / 2) ≃
      (Fin (n₁ / 2) ⊕ Fin (n₂ / 2)) ⊕ Fin ((n₁ + n₂) / 2 - (n₁ / 2 + n₂ / 2)) :=
    (finCongr (by omega : (n₁ + n₂) / 2 = (n₁ / 2 + n₂ / 2) + ((n₁ + n₂) / 2 - (n₁ / 2 + n₂ / 2)))
      ).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))
  rw [Fintype.prod_equiv e (fun k ↦ F (endoscopicTorusEmbed n₁ n₂ z₁ z₂ k))
      (fun x ↦ F (endoscopicTorusEmbed n₁ n₂ z₁ z₂ (e.symm x))) (fun _ ↦ by simp),
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ congrArg F <| by
        simp [e, endoscopicTorusEmbed, i.2]
    · exact Finset.prod_congr rfl fun j _ ↦ congrArg F <| by
        have h1 : ¬ (n₁ / 2 + j.1 < n₁ / 2) := by omega
        simp [e, endoscopicTorusEmbed, h1, j.2]
  · rw [Finset.prod_congr rfl fun u _ ↦ congrArg F (by
        have h1 : ¬ (n₁ / 2 + n₂ / 2 + u.1 < n₁ / 2) := by omega
        have h2 : ¬ (n₁ / 2 + n₂ / 2 + u.1 - n₁ / 2 < n₂ / 2) := by omega
        simp [e, endoscopicTorusEmbed, h1, h2] :
        endoscopicTorusEmbed n₁ n₂ z₁ z₂ (e.symm (.inr u)) = (-1 : ℂˣ)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- **Exact Inverse Satake Polynomial Factorization for `endoscopicTorusEmbed`** (all parities). -/
theorem unramifiedSatakeInvPoly_inertTwisted_endoscopicTorusEmbed (n₁ n₂ : ℕ) (η : ℂˣ)
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) :
    unramifiedSatakeInvPoly
        (fun i ↦ (inertTwistedSatakeTuple η (endoscopicTorusEmbed n₁ n₂ z₁ z₂) i : ℂ)) =
      unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple
          (η * endoscopicParitySignComplex (n₁ + n₂) n₁) z₁ i : ℂ)) *
      unramifiedSatakeInvPoly (fun j ↦ (inertTwistedSatakeTuple
          (η * endoscopicParitySignComplex (n₁ + n₂) n₂) z₂ j : ℂ)) := by
  rw [unramifiedSatakeInvPoly_inertTwistedSatakeTuple,
    unramifiedSatakeInvPoly_inertTwistedSatakeTuple,
    unramifiedSatakeInvPoly_inertTwistedSatakeTuple, prod_endoscopicTorusEmbed n₁ n₂ z₁ z₂
      (fun u ↦ (1 - C ((η * u : ℂˣ) : ℂ) * X) * (1 - C ((η * u⁻¹ : ℂˣ) : ℂ) * X))]
  set ε₁ := endoscopicParitySignComplex (n₁ + n₂) n₁ with hε₁d
  set ε₂ := endoscopicParitySignComplex (n₁ + n₂) n₂ with hε₂d
  have h1i : ε₁⁻¹ = ε₁ := inv_eq_of_mul_eq_one_left
    (by simpa [sq] using (endoscopicParitySignComplex_props n₁ n₂).2.2.1)
  have h2i : ε₂⁻¹ = ε₂ := inv_eq_of_mul_eq_one_left
    (by simpa [sq] using (endoscopicParitySignComplex_props n₁ n₂).2.2.2)
  simp_rw [← mul_assoc η ε₁, ← mul_assoc η ε₂, show ∀ i : Fin (n₁ / 2),
      η * (ε₁ * z₁ i)⁻¹ = η * ε₁ * (z₁ i)⁻¹ from fun _ ↦ by rw [mul_inv, h1i, ← mul_assoc],
    show ∀ j : Fin (n₂ / 2), η * (ε₂ * z₂ j)⁻¹ = η * ε₂ * (z₂ j)⁻¹ from
      fun _ ↦ by rw [mul_inv, h2i, ← mul_assoc],
    show (-1 : ℂˣ)⁻¹ = -1 from inv_eq_of_mul_eq_one_left (by ext; simp)]
  have hrem : ((1 - C ((η * -1 : ℂˣ) : ℂ) * X) * (1 - C ((η * -1 : ℂˣ) : ℂ) * X)) ^
        ((n₁ + n₂) / 2 - (n₁ / 2 + n₂ / 2)) *
        (if Odd (n₁ + n₂) then 1 - C (η : ℂ) * X else 1) =
      (if Odd n₁ then 1 - C ((η * ε₁ : ℂˣ) : ℂ) * X else 1) *
      (if Odd n₂ then 1 - C ((η * ε₂ : ℂˣ) : ℂ) * X else 1) := by
    have h1 := (endoscopicParitySignComplex_props n₁ n₂).1
    have h2 := (endoscopicParitySignComplex_props n₁ n₂).2.1
    rcases Nat.even_or_odd n₁ with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Nat.even_or_odd n₂ with ⟨b, hb⟩ | ⟨b, hb⟩
    · have hn1 : ¬ Odd n₁ := Nat.not_odd_iff_even.mpr ⟨a, ha⟩
      have hn2 : ¬ Odd n₂ := Nat.not_odd_iff_even.mpr ⟨b, hb⟩
      have hn12 : ¬ Odd (n₁ + n₂) := Nat.not_odd_iff_even.mpr ⟨a + b, by omega⟩
      simp only [show (n₁ + n₂) / 2 - (n₁ / 2 + n₂ / 2) = 0 by omega, pow_zero, hn1, hn2, hn12,
        ↓reduceIte, mul_one]
    · have hε2 : ε₂ = 1 := by rw [hε₂d, h2, ha, ← two_mul, pow_mul]; ext; simp
      have hn1 : ¬ Odd n₁ := Nat.not_odd_iff_even.mpr ⟨a, ha⟩
      have hn2 : Odd n₂ := ⟨b, hb⟩
      have hn12 : Odd (n₁ + n₂) := ⟨a + b, by omega⟩
      simp only [show (n₁ + n₂) / 2 - (n₁ / 2 + n₂ / 2) = 0 by omega, pow_zero, one_mul, hn1, hn2,
        hn12, ↓reduceIte, hε2, mul_one]
    · have hε1 : ε₁ = 1 := by rw [hε₁d, h1, hb, ← two_mul, pow_mul]; ext; simp
      have hn1 : Odd n₁ := ⟨a, ha⟩
      have hn2 : ¬ Odd n₂ := Nat.not_odd_iff_even.mpr ⟨b, hb⟩
      have hn12 : Odd (n₁ + n₂) := ⟨a + b, by omega⟩
      simp only [show (n₁ + n₂) / 2 - (n₁ / 2 + n₂ / 2) = 0 by omega, pow_zero, one_mul, hn1, hn2,
        hn12, ↓reduceIte, hε1, mul_one]
    · have hε1 : ε₁ = -1 := by rw [hε₁d, h1, hb, pow_succ, pow_mul]; ext; simp
      have hε2 : ε₂ = -1 := by rw [hε₂d, h2, ha, pow_succ, pow_mul]; ext; simp
      have hn1 : Odd n₁ := ⟨a, ha⟩
      have hn2 : Odd n₂ := ⟨b, hb⟩
      have hn12 : ¬ Odd (n₁ + n₂) := Nat.not_odd_iff_even.mpr ⟨a + b + 1, by omega⟩
      simp only [show (n₁ + n₂) / 2 - (n₁ / 2 + n₂ / 2) = 1 by omega, pow_one, hn1, hn2, hn12,
        ↓reduceIte, mul_one, hε1, hε2]
  have hmul : ∀ A B C D E F : ℂ[X], C * D = E * F → A * B * C * D = A * E * (B * F) :=
    fun A B _ _ _ _ h ↦ by linear_combination A * B * h
  exact hmul _ _ _ _ _ _ hrem
private def endoscopicHeckeTransferPair (n₁ n₂ : ℕ) :
    { φ : UnitarySatakeAlg (n₁ + n₂) →ₐ[ℂ] UnitarySatakeAlg n₁ ⊗[ℂ] UnitarySatakeAlg n₂ //
      ∀ (p : (Fin (n₁ / 2) → ℂˣ) × (Fin (n₂ / 2) → ℂˣ)) (g : UnitarySatakeAlg (n₁ + n₂)),
        unitarySatakeBlockEvalHom p.1 p.2 (φ g) =
          unitarySatakeEvalHom (endoscopicTorusEmbed n₁ n₂ p.1 p.2) g } := by
  let ε₁ := endoscopicParitySignComplex (n₁ + n₂) n₁
  let ε₂ := endoscopicParitySignComplex (n₁ + n₂) n₂
  let E0 (d : ℕ) : UnitarySatakeAlg n₁ ⊗[ℂ] UnitarySatakeAlg n₂ :=
    ∑ i ∈ Finset.range (d + 1), (((ε₁ : ℂ) ^ i * (ε₂ : ℂ) ^ (d - i)) •
        symmTraceToUnitarySatake n₁ ⟨esymm (Fin (n₁ / 2)) ℂ i,
          MvPolynomial.esymm_isSymmetric _ _ _⟩) ⊗ₜ[ℂ]
      symmTraceToUnitarySatake n₂ ⟨esymm (Fin (n₂ / 2)) ℂ (d - i),
        MvPolynomial.esymm_isSymmetric _ _ _⟩
  let δ := (n₁ + n₂) / 2 - (n₁ / 2 + n₂ / 2)
  refine unitarySatakeAlgHomOfEsymm (n := n₁ + n₂)
    (fun p : (Fin (n₁ / 2) → ℂˣ) × (Fin (n₂ / 2) → ℂˣ) ↦ unitarySatakeBlockEvalHom p.1 p.2)
    (fun h ↦ unitarySatakeTensor_ext_eval fun z₁ z₂ ↦ h (z₁, z₂))
    (fun p ↦ endoscopicTorusEmbed n₁ n₂ p.1 p.2)
    (fun k ↦ if δ = 0 then E0 (k.1 + 1) else E0 (k.1 + 1) + (-2 : ℂ) • E0 k.1) fun ⟨z₁, z₂⟩ k ↦ ?_
  have h1i : (ε₁ : ℂ)⁻¹ = (ε₁ : ℂ) := inv_eq_of_mul_eq_one_left
    (by simpa [sq] using congrArg Units.val (endoscopicParitySignComplex_props n₁ n₂).2.2.1)
  have h2i : (ε₂ : ℂ)⁻¹ = (ε₂ : ℂ) := inv_eq_of_mul_eq_one_left
    (by simpa [sq] using congrArg Units.val (endoscopicParitySignComplex_props n₁ n₂).2.2.2)
  let w₁ : Fin (n₁ / 2) → ℂ := fun i ↦ (ε₁ : ℂ) * ((z₁ i : ℂ) + (z₁ i : ℂ)⁻¹)
  let w₂ : Fin (n₂ / 2) → ℂ := fun j ↦ (ε₂ : ℂ) * ((z₂ j : ℂ) + (z₂ j : ℂ)⁻¹)
  have hE0 : ∀ d : ℕ, unitarySatakeBlockEvalHom z₁ z₂ (E0 d) =
      MvPolynomial.aeval (Fin.append w₁ w₂) (esymm (Fin (n₁ / 2 + n₂ / 2)) ℂ d) := fun d ↦ by
    rw [esymm_aeval_of_invPoly_mul _ _ _ (invPoly_fin_append w₁ w₂), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [unitarySatakeBlockEvalHom_tmul, map_smul, smul_eq_mul,
        unitarySatakeEvalHom_symmTraceToUnitarySatake,
        unitarySatakeEvalHom_symmTraceToUnitarySatake, esymm_aeval_smul (ε₁ : ℂ) _ i,
        esymm_aeval_smul (ε₂ : ℂ) _ (d - i)]; ring
  let wEmb : Fin ((n₁ + n₂) / 2) → ℂ :=
    fun j ↦ (endoscopicTorusEmbed n₁ n₂ z₁ z₂ j : ℂ) + (endoscopicTorusEmbed n₁ n₂ z₁ z₂ j : ℂ)⁻¹
  have hpoly : unramifiedSatakeInvPoly wEmb =
      unramifiedSatakeInvPoly (Fin.append w₁ w₂) * (1 + C (2 : ℂ) * X) ^ δ := by
    rw [unramifiedSatakeInvPoly_def, prod_endoscopicTorusEmbed n₁ n₂ z₁ z₂
        (fun u ↦ 1 - C ((u : ℂ) + (u : ℂ)⁻¹) * X), unramifiedSatakeInvPoly_def, Fin.prod_univ_add]
    congr 1
    · congr 1
      · exact Finset.prod_congr rfl fun _ _ ↦ by
          simp only [Fin.append_left, w₁, Units.val_mul]; congr 2; congr 1; rw [mul_inv, h1i]; ring
      · exact Finset.prod_congr rfl fun _ _ ↦ by
          simp only [Fin.append_right, w₂, Units.val_mul]; congr 2; congr 1; rw [mul_inv, h2i]; ring
    · congr 1; simp only [Units.val_neg, Units.val_one, inv_neg, inv_one,
        show (-1 : ℂ) + -1 = -(2 : ℂ) by ring, map_neg]; ring
  rcases (by omega : δ = 0 ∨ δ = 1) with h0 | h1
  · simp only [h0, ↓reduceIte, hE0]
    have hc := congrArg (fun P : ℂ[X] ↦ P.coeff (k.1 + 1)) hpoly
    rw [h0, pow_zero, mul_one, coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly] at hc
    exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hc).symm
  · simp only [h1, Nat.one_ne_zero, ↓reduceIte, map_add, map_smul, smul_eq_mul, hE0]
    have hc := congrArg (fun P : ℂ[X] ↦ P.coeff (k.1 + 1)) hpoly
    rw [h1, pow_one, mul_add, mul_one, mul_left_comm _ (C (2 : ℂ)), coeff_add, coeff_C_mul,
      coeff_mul_X, coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly,
      coeff_unramifiedSatakeInvPoly] at hc
    have hn1 : (-1 : ℂ) ^ (k.1 + 1) * (-1 : ℂ) ^ (k.1 + 1) = 1 := by rw [← mul_pow]; norm_num
    have hnk : (-1 : ℂ) ^ k.1 * (-1 : ℂ) ^ k.1 = 1 := by rw [← mul_pow]; norm_num
    have hn2 : (-1 : ℂ) ^ (k.1 + 1) * (2 * (-1 : ℂ) ^ k.1) = -2 := by
      rw [pow_succ]; linear_combination (-2 : ℂ) * hnk
    linear_combination -(congrArg ((-1 : ℂ) ^ (k.1 + 1) * ·) hc) +
      MvPolynomial.aeval wEmb (esymm (Fin ((n₁ + n₂) / 2)) ℂ (k.1 + 1)) * hn1 -
      MvPolynomial.aeval (Fin.append w₁ w₂) (esymm (Fin (n₁ / 2 + n₂ / 2)) ℂ (k.1 + 1)) * hn1 -
      MvPolynomial.aeval (Fin.append w₁ w₂) (esymm (Fin (n₁ / 2 + n₂ / 2)) ℂ k.1) * hn2
/-- **Unramified Elliptic Endoscopic Spherical Hecke Transfer Homomorphism** (Kottwitz 1986;
Rogawski 1990, §4.6; Labesse 2011, §§1.5–1.6). -/
def endoscopicHeckeTransfer (n₁ n₂ : ℕ) :
    UnitarySatakeAlg (n₁ + n₂) →ₐ[ℂ] UnitarySatakeAlg n₁ ⊗[ℂ] UnitarySatakeAlg n₂ :=
  (endoscopicHeckeTransferPair n₁ n₂).1
@[simp] theorem unitarySatakeBlockEvalHom_endoscopicHeckeTransfer {n₁ n₂ : ℕ}
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) (g : UnitarySatakeAlg (n₁ + n₂)) :
    unitarySatakeBlockEvalHom z₁ z₂ (endoscopicHeckeTransfer n₁ n₂ g) =
      unitarySatakeEvalHom (endoscopicTorusEmbed n₁ n₂ z₁ z₂) g :=
  (endoscopicHeckeTransferPair n₁ n₂).2 (z₁, z₂) g
/-- **Endoscopic Fundamental Lemma Transitivity with Inert Base Change**. -/
theorem endoscopicHeckeTransfer_comp_inertBaseChangeHom (n₁ n₂ : ℕ) (η : ℂˣ) :
    (endoscopicHeckeTransfer n₁ n₂).comp (inertBaseChangeHom (n₁ + n₂) η) =
      (Algebra.TensorProduct.map
          (inertBaseChangeHom n₁ (η * endoscopicParitySignComplex (n₁ + n₂) n₁))
          (inertBaseChangeHom n₂ (η * endoscopicParitySignComplex (n₁ + n₂) n₂))).comp
        (glParabolicDescent n₁ n₂) := by
  refine AlgHom.ext fun f ↦ unitarySatakeTensor_ext_eval fun z₁ z₂ ↦ ?_
  set ε₁ := endoscopicParitySignComplex (n₁ + n₂) n₁
  set ε₂ := endoscopicParitySignComplex (n₁ + n₂) n₂
  rw [AlgHom.comp_apply, AlgHom.comp_apply, unitarySatakeBlockEvalHom_endoscopicHeckeTransfer,
    unitarySatakeEvalHom_inertBaseChangeHom, ← AlgHom.comp_apply (unitarySatakeBlockEvalHom z₁ z₂),
    show (unitarySatakeBlockEvalHom z₁ z₂).comp (Algebra.TensorProduct.map
        (inertBaseChangeHom n₁ (η * ε₁)) (inertBaseChangeHom n₂ (η * ε₂))) =
      glSatakeBlockEvalHom (inertTwistedSatakeTuple (η * ε₁) z₁)
        (inertTwistedSatakeTuple (η * ε₂) z₂) from Algebra.TensorProduct.ext' fun _ _ ↦ by
          simp [unitarySatakeEvalHom_inertBaseChangeHom],
    glSatakeBlockEvalHom_glParabolicDescent]
  have hpoly : unramifiedSatakeInvPoly
      (fun i ↦ (inertTwistedSatakeTuple η (endoscopicTorusEmbed n₁ n₂ z₁ z₂) i : ℂ)) =
      unramifiedSatakeInvPoly (fun i ↦ ((Fin.append (inertTwistedSatakeTuple (η * ε₁) z₁)
        (inertTwistedSatakeTuple (η * ε₂) z₂) i : ℂˣ) : ℂ)) := by
    rw [unramifiedSatakeInvPoly_inertTwisted_endoscopicTorusEmbed n₁ n₂ η z₁ z₂,
      fin_append_comp (fun x : ℂˣ ↦ (x : ℂ)), invPoly_fin_append]; rfl
  obtain ⟨σ, hσ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
    ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr hpoly)
  rw [show inertTwistedSatakeTuple η (endoscopicTorusEmbed n₁ n₂ z₁ z₂) =
      Fin.append (inertTwistedSatakeTuple (η * ε₁) z₁) (inertTwistedSatakeTuple (η * ε₂) z₂) ∘ σ
    from funext fun i ↦ Units.ext (congrFun hσ i), glSatakeEvalHom_comp_perm]
theorem endoscopicHeckeTransfer_comp_inertBaseChangeStdHom (n₁ n₂ : ℕ) :
    (endoscopicHeckeTransfer n₁ n₂).comp (inertBaseChangeStdHom (n₁ + n₂)) =
      (Algebra.TensorProduct.map
          (inertBaseChangeHom n₁ (endoscopicParitySignComplex (n₁ + n₂) n₁))
          (inertBaseChangeHom n₂ (endoscopicParitySignComplex (n₁ + n₂) n₂))).comp
        (glParabolicDescent n₁ n₂) := by
  rw [inertBaseChangeStdHom_eq]
  simpa using endoscopicHeckeTransfer_comp_inertBaseChangeHom n₁ n₂ 1
/-- **Block-Unitary Spherical Spectral–Orbital Pairing**. -/
@[expose] def unitaryBlockSphericalPairing {n₁ n₂ : ℕ} {ι : Type*} (S : Finset ι) (m : ι → ℂ)
    (z₁ : ι → Fin (n₁ / 2) → ℂˣ) (z₂ : ι → Fin (n₂ / 2) → ℂˣ) :
    (UnitarySatakeAlg n₁ ⊗[ℂ] UnitarySatakeAlg n₂) →ₗ[ℂ] ℂ :=
  ∑ i ∈ S, m i • (unitarySatakeBlockEvalHom (z₁ i) (z₂ i)).toLinearMap
@[simp] theorem unitaryBlockSphericalPairing_apply {n₁ n₂ : ℕ} {ι : Type*} (S : Finset ι)
    (m : ι → ℂ) (z₁ : ι → Fin (n₁ / 2) → ℂˣ) (z₂ : ι → Fin (n₂ / 2) → ℂˣ)
    (t : UnitarySatakeAlg n₁ ⊗[ℂ] UnitarySatakeAlg n₂) :
    unitaryBlockSphericalPairing S m z₁ z₂ t =
      ∑ i ∈ S, m i * unitarySatakeBlockEvalHom (z₁ i) (z₂ i) t := by
  simp [unitaryBlockSphericalPairing, LinearMap.sum_apply, smul_eq_mul]
/-- **$\kappa_{n_1, n_2}$-Orbital Sum Endoscopic Fundamental Lemma Matching** & Fourier Recovery. -/
theorem endoscopicFundamentalLemma_kappaOrbitSum_matching
    {n₁ n₂ : ℕ} {α Q : Type*} [Fintype α] [CommGroup Q] (ω : Q →* ℤˣ)
    (inv : α → Fin (n₁ + n₂) → Q) (hker : ∀ x : α, ∏ k : Fin (n₁ + n₂), inv x k = 1)
    (c : α → ℂ) (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) :
    let κ := ellipticEndoscopicChar n₁ n₂ ω
    let OG : α → UnitarySatakeAlg (n₁ + n₂) → ℂ := fun x g ↦
      c x * (((κ (inv x) : ℤˣ) : ℤ) : ℂ) *
        unitarySatakeEvalHom (endoscopicTorusEmbed n₁ n₂ z₁ z₂) g
    (∀ g, signKappaOrbitSum inv (fun x ↦ OG x g) κ =
        (∑ x : α, c x) * unitarySatakeBlockEvalHom z₁ z₂ (endoscopicHeckeTransfer n₁ n₂ g)) ∧
    (∀ g, signKappaOrbitSum inv (fun x ↦ OG x g) κ =
        ∑ x : α, (((∏ i : Fin n₁, ω (inv x (Fin.castAdd n₂ i)) : ℤˣ) : ℤ) : ℂ) * OG x g) ∧
    (∀ (c₀ : Q), ω c₀ = -1 → ∀ g,
      signKappaOrbitSum (fun x k ↦ c₀⁻¹ * inv x k) (fun x ↦ OG x g) κ =
        (((endoscopicParitySign (n₁ + n₂) n₁ : ℤˣ) : ℤ) : ℂ) *
          signKappaOrbitSum inv (fun x ↦ OG x g) κ) ∧
    (∀ (η : ℂˣ), ∀ f : GLSatakeAlg (n₁ + n₂),
      signKappaOrbitSum inv (fun x ↦ OG x (inertBaseChangeHom (n₁ + n₂) η f)) κ =
        (∑ x : α, c x) * unitarySatakeBlockEvalHom z₁ z₂
          (Algebra.TensorProduct.map
            (inertBaseChangeHom n₁ (η * endoscopicParitySignComplex (n₁ + n₂) n₁))
            (inertBaseChangeHom n₂ (η * endoscopicParitySignComplex (n₁ + n₂) n₂))
            (glParabolicDescent n₁ n₂ f))) := by
  intro κ OG
  have h1 : ∀ g, signKappaOrbitSum inv (fun x ↦ OG x g) κ =
      (∑ x : α, c x) * unitarySatakeBlockEvalHom z₁ z₂ (endoscopicHeckeTransfer n₁ n₂ g) := fun g ↦
    by
      rw [signKappaOrbitSum_eq, unitarySatakeBlockEvalHom_endoscopicHeckeTransfer, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsq : (((κ (inv x) : ℤˣ) : ℤ) : ℂ) * (((κ (inv x) : ℤˣ) : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (κ (inv x)) with h | h <;> simp [h]
      linear_combination c x * unitarySatakeEvalHom (endoscopicTorusEmbed n₁ n₂ z₁ z₂) g * hsq
  exact ⟨h1, fun g ↦ by
      rw [signKappaOrbitSum_eq]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [ellipticEndoscopicChar_eq_left_block n₁ n₂ ω (hker x)],
    fun c₀ hc₀ g ↦ by
      rw [signKappaOrbitSum_eq_kappaOrbitSum, signKappaOrbitSum_eq_kappaOrbitSum,
        show (fun x k ↦ c₀⁻¹ * inv x k) = fun x ↦ (fun _ ↦ c₀)⁻¹ * inv x from rfl,
        kappaOrbitSum_basepoint_shift inv (fun x ↦ OG x g) (fun _ ↦ c₀) (signCharToComplex κ)]
      congr 1; rw [Units.val_inv_eq_inv_val, coe_signCharToComplex,
        ellipticEndoscopicChar_const_neg_one n₁ n₂ ω hc₀]
      rcases Int.units_eq_one_or (endoscopicParitySign (n₁ + n₂) n₁) with h | h <;> simp [h],
    fun η f ↦ by
      rw [h1, ← AlgHom.comp_apply (endoscopicHeckeTransfer n₁ n₂),
        endoscopicHeckeTransfer_comp_inertBaseChangeHom n₁ n₂ η, AlgHom.comp_apply]⟩
theorem endoscopicFundamentalLemma_fourier_recovery {n : ℕ} {α A : Type*} [Fintype α] [CommGroup A]
    [Finite A] [Fintype (A →* ℤˣ)] (h2 : ∀ a : A, a ^ 2 = 1) (e : α ≃ A)
    (O : α → UnitarySatakeAlg n → ℂ) (SO_endo : (A →* ℤˣ) → UnitarySatakeAlg n → ℂ)
    (hmatch : ∀ κ g, signKappaOrbitSum e (fun x ↦ O x g) κ = SO_endo κ g)
    (x₀ : α) (g : UnitarySatakeAlg n) :
    (Fintype.card (A →* ℤˣ) : ℂ)⁻¹ *
      ∑ κ : A →* ℤˣ, (((κ (e x₀) : ℤˣ) : ℤ) : ℂ) * SO_endo κ g = O x₀ g := by
  simpa [hmatch] using signKappaOrbitSum_inversion h2 e (fun x ↦ O x g) x₀

end EndoscopicFundamentalLemma

/-! ### 5. Low-Rank Explicit Fundamental Lemma Formulas ($n = 1, 2, 3$) and Sharpness -/

section LowRankFormulasAndSharpness
/-- **Low-Rank Explicit Fundamental Lemma Formulas ($n = 1, 2, 3$)** including
$\mathrm{U}(1) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(2)$ and Rogawski's
$\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(3)$. -/
theorem fundamentalLemma_fin_one_and_u1_u1 (q : ℕ) (α : Fin 1 → ℂˣ)
    (z₁ : Fin (1 / 2) → ℂˣ) (z₂ : Fin (1 / 2) → ℂˣ) :
    glSatakeEvalHom α (splitBaseChangeHom 1 (glHeckeGen q 1 1 ⊗ₜ[ℂ] glHeckeGen q 1 1)) = 1 ∧
    inertBaseChangeTwistedHom 1 (glHeckeGen q 1 1) = -inertBaseChangeStdHom 1 (glHeckeGen q 1 1) ∧
    unitarySatakeBlockEvalHom z₁ z₂
        (endoscopicHeckeTransfer 1 1 (inertBaseChangeStdHom 2 (glHeckeGen q 2 1))) =
      (-2 : ℂ) * (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) :=
  ⟨(baseChange_fin_one q (one_pow 2) α).2.2.1,
    by simpa using (inertBaseChangeHom_signTwist_compat q 1 1 1).2.2,
    by rw [unitarySatakeBlockEvalHom_endoscopicHeckeTransfer, inertBaseChangeStdHom_eq,
         (baseChange_fin_two q (one_pow 2) (fun _ ↦ 1) (endoscopicTorusEmbed 1 1 z₁ z₂)).2.2.1,
         show endoscopicTorusEmbed 1 1 z₁ z₂ 0 = (-1 : ℂˣ) by simp [endoscopicTorusEmbed]]
       simp; ring⟩
theorem fundamentalLemma_fin_two (q : ℕ) (α : Fin 2 → ℂˣ) (z : Fin 1 → ℂˣ)
    (z₀ : Fin (0 / 2) → ℂˣ) (η : ℂˣ) :
    glSatakeEvalHom α (splitBaseChangeHom 2 (glHeckeGen q 2 1 ⊗ₜ[ℂ] glHeckeGen q 2 1)) =
      (q : ℂ) * ((α 0 : ℂ) + (α 1 : ℂ)) * ((α 0 : ℂ)⁻¹ + (α 1 : ℂ)⁻¹) ∧
    glSatakeEvalHom α (splitBaseChangeHom 2 (glHeckeGen q 2 1 ⊗ₜ[ℂ] glHeckeGen q 2 2)) =
      (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((α 0 : ℂ)⁻¹ + (α 1 : ℂ)⁻¹) ∧
    splitBaseChangeHom 2 (glHeckeGen q 2 2 ⊗ₜ[ℂ] glHeckeGen q 2 2) = 1 ∧
    inertBaseChangeTwistedHom 2 (glHeckeGen q 2 1) = -inertBaseChangeStdHom 2 (glHeckeGen q 2 1) ∧
    inertBaseChangeTwistedHom 2 (glHeckeGen q 2 2) = inertBaseChangeStdHom 2 (glHeckeGen q 2 2) ∧
    mixedParabolicSatakeEvalHom z z₀
        (unitaryParabolicDescent 1 0 (inertBaseChangeHom 2 η (glHeckeGen q 2 1))) =
      (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((η : ℂ) * ((z 0 : ℂ) + (z 0 : ℂ)⁻¹)) := by
  have h21 : ∀ β : Fin 2 → ℂˣ, glSatakeEvalHom β (glHeckeGen q 2 1) =
      (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((β 0 : ℂ) + (β 1 : ℂ)) := fun β ↦ by
    simpa [glSatakeEvalHom_splitBaseChangeHom_tmul] using (baseChange_fin_two q (one_pow 2) β z).1
  have hqhalf : (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (q : ℂ) := by
    by_cases hq : q = 0
    · subst hq; simp
    · rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hq),
        show (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) = 1 by norm_num, Complex.cpow_one]
  exact ⟨by rw [glSatakeEvalHom_splitBaseChangeHom_tmul, h21 α, h21 (fun i ↦ (α i)⁻¹)]
            simp only [Units.val_inv_eq_inv_val]
            linear_combination (((α 0 : ℂ) + (α 1 : ℂ)) * ((α 0 : ℂ)⁻¹ + (α 1 : ℂ)⁻¹)) * hqhalf,
    by rw [glSatakeEvalHom_splitBaseChangeHom_tmul, h21 α, glSatakeEvalHom_glHeckeGen,
         sphericalHeckeScalar_self, Fin.prod_univ_two]; simp only [Units.val_inv_eq_inv_val]
       have h0 := (α 0).ne_zero; have h1 := (α 1).ne_zero; field_simp [h0, h1]; ring,
    (splitBaseChangeHom_glHeckeGen_complementary_and_det q (n := 2) (k := 1) (by omega) 0 0).2.1,
    by simpa using (inertBaseChangeHom_signTwist_compat q 2 1 1).2.2,
    by simpa using (inertBaseChangeHom_signTwist_compat q 2 2 1).2.2,
    by rw [mixedParabolicSatakeEvalHom_unitaryParabolicDescent,
         (inertBaseChangeHom_signTwist_compat q 2 1 η).2.1, map_smul, smul_eq_mul,
         inertBaseChangeStdHom_eq,
         (baseChange_fin_two q (one_pow 2) α (unitaryParabolicTorusEmbed 1 0 z z₀)).2.2.1,
         show unitaryParabolicTorusEmbed 1 0 z z₀ 0 = z 0 from Fin.append_left z z₀ 0]
       simp only [pow_one, Units.val_one, one_mul]; ring⟩
theorem fundamentalLemma_fin_three_and_u2_u1 (q : ℕ) (α : Fin 3 → ℂˣ) (z : ℂˣ)
    (z₂ : Fin (1 / 2) → ℂˣ) {η : ℂˣ} (hη : η ^ 2 = 1) :
    let z₁ : Fin (2 / 2) → ℂˣ := fun _ ↦ z
    glSatakeEvalHom α (splitBaseChangeHom 3 (glHeckeGen q 3 1 ⊗ₜ[ℂ] glHeckeGen q 3 2)) =
      (q : ℂ) ^ 2 * ((α 0 : ℂ) + (α 1 : ℂ) + (α 2 : ℂ)) *
        ((α 0 : ℂ)⁻¹ * (α 1 : ℂ)⁻¹ + (α 0 : ℂ)⁻¹ * (α 2 : ℂ)⁻¹ + (α 1 : ℂ)⁻¹ * (α 2 : ℂ)⁻¹) ∧
    splitBaseChangeHom 3 (glHeckeGen q 3 3 ⊗ₜ[ℂ] glHeckeGen q 3 3) = 1 ∧
    inertBaseChangeTwistedHom 3 (glHeckeGen q 3 1) = -inertBaseChangeStdHom 3 (glHeckeGen q 3 1) ∧
    inertBaseChangeTwistedHom 3 (glHeckeGen q 3 2) = inertBaseChangeStdHom 3 (glHeckeGen q 3 2) ∧
    inertBaseChangeTwistedHom 3 (glHeckeGen q 3 3) = -inertBaseChangeStdHom 3 (glHeckeGen q 3 3) ∧
    unitarySatakeBlockEvalHom z₁ z₂
        (endoscopicHeckeTransfer 2 1 (inertBaseChangeHom 3 η (glHeckeGen q 3 1))) =
      (q : ℂ) * ((η : ℂ) * (1 - ((z : ℂ) + (z : ℂ)⁻¹))) ∧
    unitarySatakeBlockEvalHom z₁ z₂
        (endoscopicHeckeTransfer 2 1 (inertBaseChangeHom 3 η (glHeckeGen q 3 2))) =
      (q : ℂ) * (1 - ((z : ℂ) + (z : ℂ)⁻¹)) ∧
    unitarySatakeBlockEvalHom z₁ z₂
        (endoscopicHeckeTransfer 2 1 (inertBaseChangeHom 3 η (glHeckeGen q 3 3))) = (η : ℂ) := by
  intro z₁; have hsp := splitBaseChangeHom_fin_three q α
  have h31 := hsp.1; rw [glSatakeEvalHom_splitBaseChangeHom_tmul, map_one, mul_one] at h31
  have h32i := hsp.2.2.2; rw [glSatakeEvalHom_splitBaseChangeHom_tmul, map_one, one_mul] at h32i
  have hemb : endoscopicTorusEmbed 2 1 z₁ z₂ = fun _ : Fin 1 ↦ -z := funext fun k ↦ by
    fin_cases k; simp [endoscopicTorusEmbed, (endoscopicParitySignComplex_props 2 1).1, z₁]
  have hrog := inertBaseChangeHom_fin_three_rogawski q hη (-z)
  exact ⟨by rw [glSatakeEvalHom_splitBaseChangeHom_tmul, h31, h32i]; ring,
    (splitBaseChangeHom_glHeckeGen_complementary_and_det q (n := 3) (k := 1) (by omega) 0 0).2.1,
    by simpa using (inertBaseChangeHom_signTwist_compat q 3 1 1).2.2,
    by simpa using (inertBaseChangeHom_signTwist_compat q 3 2 1).2.2,
    by rw [(inertBaseChangeHom_signTwist_compat q 3 3 1).2.2,
        show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_smul],
    by rw [unitarySatakeBlockEvalHom_endoscopicHeckeTransfer, hemb, hrog.1]
       simp only [Units.val_neg, inv_neg]; ring,
    by rw [unitarySatakeBlockEvalHom_endoscopicHeckeTransfer, hemb, hrog.2.1]
       simp only [Units.val_neg, inv_neg]; ring,
    by rw [unitarySatakeBlockEvalHom_endoscopicHeckeTransfer, hrog.2.2.2.2, AlgHom.commutes]; simp⟩
/-- **Sharpness 1–5**: necessity of contragredient twist at split places, $\eta^2 = 1$ at inert
places, parity sign twist in $\mathrm{U}(n_1) \times \mathrm{U}(n_2)$ endoscopy, conjugate-self-
duality of Satake parameters, and $\kappa_{n_1, n_2}$ character weighting. -/
theorem sharpness_split_drop_contragredient_twist {q : ℕ} (hq : q ≠ 0) :
    let α : Fin 2 → ℂˣ := ![Units.mk0 2 two_ne_zero, 1]
    glSatakeEvalHom α ((1 : GLSatakeAlg 2) * glHeckeGen q 2 1) ≠
      glSatakePairEvalHom (splitSatakeBaseChange α)
        ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1) := by
  intro α heq
  rw [one_mul, splitSatakeBaseChange_eq,
    ← AlgHom.congr_fun (glSatakeEvalHom_comp_splitBaseChangeHom α), AlgHom.comp_apply] at heq
  have hL := (baseChange_fin_two q (one_pow 2) α (fun _ ↦ 1)).1
  rw [glSatakeEvalHom_splitBaseChangeHom_tmul, map_one, mul_one] at hL
  rw [hL, (baseChange_fin_two q (one_pow 2) α (fun _ ↦ 1)).2.1] at heq
  exact mul_ne_zero (sphericalHeckeScalar_cpow_ne_zero hq _) (by norm_num : (3 / 2 : ℂ) ≠ 0) (by
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0, Units.val_one,
      inv_one] at heq; linear_combination heq)
theorem sharpness_inert_drop_eta_sq_eq_one (q : ℕ) :
    let η : ℂˣ := Units.mk0 2 two_ne_zero
    η ^ 2 ≠ 1 ∧ inertBaseChangeHom 2 η (glHeckeGen q 2 2) ≠ 1 ∧
    inertBaseChangeHom 2 η (glSatakeContragredient 2 (glHeckeGen q 2 2)) ≠
      inertBaseChangeHom 2 η (glHeckeGen q 2 2) := by
  intro η
  have h22 : unitarySatakeEvalHom (fun _ : Fin 1 ↦ (1 : ℂˣ))
      (inertBaseChangeHom 2 η (glHeckeGen q 2 2)) = 4 := by
    rw [unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_glHeckeGen,
      sphericalHeckeScalar_self, Fin.prod_univ_two, inertTwistedSatakeTuple_apply,
      inertTwistedSatakeTuple_apply]; norm_num [η]
  have h22i : unitarySatakeEvalHom (fun _ : Fin 1 ↦ (1 : ℂˣ))
      (inertBaseChangeHom 2 η (glSatakeContragredient 2 (glHeckeGen q 2 2))) = (4 : ℂ)⁻¹ := by
    rw [unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_contragredient,
      glSatakeEvalHom_glHeckeGen, sphericalHeckeScalar_self, Fin.prod_univ_two,
      inertTwistedSatakeTuple_apply, inertTwistedSatakeTuple_apply]; norm_num [η]
  exact ⟨fun h ↦ by have hv := congrArg Units.val h; norm_num [η, sq] at hv,
    fun h ↦ by have hv := congrArg (unitarySatakeEvalHom (fun _ : Fin 1 ↦ 1)) h
               rw [h22, map_one] at hv; norm_num at hv,
    fun h ↦ by have hv := congrArg (unitarySatakeEvalHom (fun _ : Fin 1 ↦ 1)) h
               rw [h22i, h22] at hv; norm_num at hv⟩
theorem sharpness_endoscopic_drop_parity_sign {q : ℕ} (hq : q ≠ 0) :
    (Algebra.TensorProduct.map (inertBaseChangeStdHom 2) (inertBaseChangeStdHom 1))
        (glParabolicDescent 2 1 (glHeckeGen q 3 1)) ≠
      endoscopicHeckeTransfer 2 1 (inertBaseChangeStdHom 3 (glHeckeGen q 3 1)) ∧
    (Algebra.TensorProduct.map (inertBaseChangeStdHom 1) (inertBaseChangeStdHom 1))
        (glParabolicDescent 1 1 (glHeckeGen q 2 1)) ≠
      endoscopicHeckeTransfer 1 1 (inertBaseChangeStdHom 2 (glHeckeGen q 2 1)) := by
  have hmap : ∀ (n₁ n₂ : ℕ) (f : GLSatakeAlg (n₁ + n₂)),
      unitarySatakeBlockEvalHom (fun _ : Fin (n₁ / 2) ↦ 1) (fun _ : Fin (n₂ / 2) ↦ 1)
        (Algebra.TensorProduct.map (inertBaseChangeStdHom n₁) (inertBaseChangeStdHom n₂)
          (glParabolicDescent n₁ n₂ f)) = glSatakeEvalHom (fun _ ↦ 1) f := fun n₁ n₂ f ↦ by
    have htriv : ∀ m, inertTwistedSatakeTuple (n := m) 1 (fun _ ↦ 1) = fun _ ↦ 1 := fun m ↦
      funext fun i ↦ by rw [inertTwistedSatakeTuple_apply]; split_ifs <;> simp
    have hc : (unitarySatakeBlockEvalHom (fun _ : Fin (n₁ / 2) ↦ 1) (fun _ : Fin (n₂ / 2) ↦ 1)).comp
          (Algebra.TensorProduct.map (inertBaseChangeStdHom n₁) (inertBaseChangeStdHom n₂)) =
        glSatakeBlockEvalHom (fun _ ↦ 1) (fun _ ↦ 1) := Algebra.TensorProduct.ext' fun _ _ ↦ by
      simp [inertBaseChangeStdHom_eq, unitarySatakeEvalHom_inertBaseChangeHom, htriv]
    rw [← AlgHom.comp_apply (unitarySatakeBlockEvalHom _ _), hc,
      glSatakeBlockEvalHom_glParabolicDescent]
    exact congrArg (fun β ↦ glSatakeEvalHom β f) (funext fun i ↦ by
      obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i <;>
        simp [Fin.append_left, Fin.append_right])
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hv := congrArg (unitarySatakeBlockEvalHom (fun _ : Fin 1 ↦ 1) (fun _ : Fin 0 ↦ 1)) heq
    rw [hmap 2 1, inertBaseChangeStdHom_eq,
      (fundamentalLemma_fin_three_and_u2_u1 q (fun _ ↦ 1) 1 (fun _ ↦ 1) (one_pow 2)).2.2.2.2.2.1]
      at hv
    have h31 := (splitBaseChangeHom_fin_three q (fun _ ↦ 1)).1
    rw [glSatakeEvalHom_splitBaseChangeHom_tmul, map_one, mul_one] at h31; rw [h31] at hv
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hq) (by norm_num : (4 : ℂ) ≠ 0)
      (by simp only [Units.val_one, inv_one] at hv; linear_combination hv)
  · have hv := congrArg (unitarySatakeBlockEvalHom (fun _ : Fin 0 ↦ 1) (fun _ : Fin 0 ↦ 1)) heq
    rw [hmap 1 1, (fundamentalLemma_fin_one_and_u1_u1 q (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)).2.2]
      at hv
    have h21 := (baseChange_fin_two q (one_pow 2) (fun _ ↦ 1) (fun _ ↦ 1)).1
    rw [glSatakeEvalHom_splitBaseChangeHom_tmul, map_one, mul_one] at h21; rw [h21] at hv
    exact mul_ne_zero (sphericalHeckeScalar_cpow_ne_zero hq _) (by norm_num : (4 : ℂ) ≠ 0)
      (by simp only [Units.val_one] at hv; linear_combination hv)
theorem sharpness_split_drop_conjugate_self_dual {q : ℕ} (hq : q ≠ 0) :
    let α : Fin 2 → ℂˣ := ![Units.mk0 2 two_ne_zero, 1]
    let p : (Fin 2 → ℂˣ) × (Fin 2 → ℂˣ) := (α, α)
    ¬ IsSplitSatakeSelfDualPair p ∧
    glSatakePairEvalHom p ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1) ≠
      glSatakeEvalHom p.1 (splitBaseChangeHom 2 ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1)) ∧
    glSatakePairEvalHom p (splitTwistedSwap 2 (glHeckeGen q 2 1 ⊗ₜ[ℂ] 1)) ≠
      glSatakePairEvalHom p (glHeckeGen q 2 1 ⊗ₜ[ℂ] 1) := by
  intro α p
  have hne : glSatakePairEvalHom p ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1) ≠
      glSatakeEvalHom p.1 (splitBaseChangeHom 2 ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1)) := by
    rw [show glSatakePairEvalHom p ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1) =
        glSatakeEvalHom α ((1 : GLSatakeAlg 2) * glHeckeGen q 2 1) by
        change glSatakeBlockEvalHom α α _ = _; simp,
      show glSatakeEvalHom p.1
          (splitBaseChangeHom 2 ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1)) =
        glSatakePairEvalHom (splitSatakeBaseChange α)
          ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1) by
        rw [splitSatakeBaseChange_eq,
          ← AlgHom.congr_fun (glSatakeEvalHom_comp_splitBaseChangeHom α)]; rfl]
    exact sharpness_split_drop_contragredient_twist hq
  refine ⟨fun hcsd ↦ hne (by
      simpa only [AlgHom.comp_apply] using AlgHom.congr_fun
        ((splitFundamentalLemma_eval_eq_iff_isSplitSatakeSelfDualPair p).mpr hcsd)
        ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1)), hne, fun hsw ↦ hne <| by
    have hswL : glSatakePairEvalHom p (splitTwistedSwap 2 (glHeckeGen q 2 1 ⊗ₜ[ℂ] 1)) =
        glSatakeEvalHom p.1 (splitBaseChangeHom 2 ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1)) :=
      by rw [splitTwistedSwap_tmul, map_one]; change glSatakeBlockEvalHom α α _ = _
         simp [glSatakeEvalHom_contragredient]; rfl
    have hswR : glSatakePairEvalHom p (glHeckeGen q 2 1 ⊗ₜ[ℂ] 1) =
        glSatakePairEvalHom p ((1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1) := by
      change glSatakeBlockEvalHom α α _ = glSatakeBlockEvalHom α α _; simp
    rw [hswL, hswR] at hsw; exact hsw.symm⟩
theorem sharpness_kappa_orbital_drop_character :
    let _ : Fintype (SignNormKernel 2) :=
      Fintype.ofEquiv (Fin 1 → ℤˣ) (signNormKernelSuccEquiv 1).symm
    let O : SignNormKernel 2 → ℂ := fun s ↦ (((s.1 1 : ℤˣ) : ℤ) : ℂ)
    stableOrbitSum O = 0 ∧
      signKappaOrbitSum (fun s : SignNormKernel 2 ↦ s.1) O
        (ellipticEndoscopicChar 1 1 (MonoidHom.id ℤˣ)) = 2 := by
  intro _ O
  have hcard : Fintype.card (SignNormKernel 2) = 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_signNormKernel_succ 1]; norm_num
  refine ⟨?_, by rw [signKappaOrbitSum_eq, Finset.sum_congr rfl fun s _ ↦ (by
      rw [ellipticEndoscopicChar_apply, Fin.prod_univ_one]
      change (((s.1 1 : ℤˣ) : ℤ) : ℂ) * (((s.1 1 : ℤˣ) : ℤ) : ℂ) = 1
      rcases Int.units_eq_one_or (s.1 1) with h | h <;> simp [h] :
        (((ellipticEndoscopicChar 1 1 (MonoidHom.id ℤˣ) s.1 : ℤˣ) : ℤ) : ℂ) * O s = 1),
      Finset.sum_const, Finset.card_univ, hcard]; norm_num⟩
  let negAll : SignNormKernel 2 := ⟨fun _ ↦ -1, by
    change ∏ _ : Fin 2, (-1 : ℤˣ) = 1; rw [Fin.prod_univ_two]; simp⟩
  have hshift : stableOrbitSum O = -stableOrbitSum O := by
    change (∑ s : SignNormKernel 2, O s) = -∑ s : SignNormKernel 2, O s
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft negAll) O]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      change ((((-1 : ℤˣ) * s.1 1 : ℤˣ) : ℤ) : ℂ) = -(((s.1 1 : ℤˣ) : ℤ) : ℂ)
      rcases Int.units_eq_one_or (s.1 1) with h | h <;> simp [h]
  linear_combination hshift / 2

end LowRankFormulasAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
