/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedDeformationLift
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SolvableBaseChange
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.ArchimedeanWeightIntertwiner
public import PaperLib.NumberTheory.GaloisDeformation.CrystallineDeformation
public import PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace
public import PaperLib.NumberTheory.GaloisDeformation.ThorneAdequacy
public import PaperLib.NumberTheory.ModularityLifting.BigImage
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Potentially Diagonalizable Polarized Lifts, Component-Connectedness, and Adequacy Transport
Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
BLGGT (2014, §§1.4, 2.1, 2.3), Gee (2011), and Thorne (2012, §2) on potentially diagonalizable
polarized lifts (`diagCharGL`, `signedPermGL`, `IsPairedDiagChars`, `diagPolarizedCHTHom`),
Hodge--Tate weight pairing, minimal-prime connectedness (`SameIrredComponent`, `LiftRepClass`,
`SubgroupLiftClass`, `PolarizedLiftClass`, `ConnectsToLift`, `ConnectsToPolarizedLift`,
`IsPotentiallyDiagonalizable`, `semisimpleLiftClass`, `evenPolarizedLiftClass`,
`evenPolarizedSubgroupClass`), solvable CM adequacy and sign-rigidity transport
(`IsDisjointFromKer`), change-of-weight inheritance, witnesses, and sharpness counterexamples.
-/
public noncomputable section
open CategoryTheory GaloisDeformation IsLocalRing Matrix NumberField Polynomial TauCeti.Deformation
open PaperLib.GaloisDeformation
open PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace
open PaperLib.ArchimedeanWeightIntertwiner
open PaperLib.GaloisRep PaperLib.GaloisRepresentation
open scoped BigOperators MatrixGroups NumberField Topology
namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
universe u
/-! ### 1. Diagonal Polarized Lifts, Charpoly Factorization, and Hodge--Tate Weight Pairing -/
section DiagAndSignedPerm
variable {H R S : Type*} [Monoid H] [CommRing R] [CommRing S] {n : ℕ}
/-- Diagonal `GL_n(R)`-representation `σ ↦ diag(χ_0(σ), ..., χ_{n-1}(σ))`. -/
@[expose] def diagCharGL (χ : Fin n → (H →* Rˣ)) : H →* GL (Fin n) R where
  toFun σ := ⟨Matrix.diagonal fun i ↦ (χ i σ).val, Matrix.diagonal fun i ↦ ((χ i σ)⁻¹).val,
    by rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases eq_or_ne i j with rfl | h <;> simp [*],
    by rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases eq_or_ne i j with rfl | h <;> simp [*]⟩
  map_one' := Units.ext <| by ext i j; rcases eq_or_ne i j with rfl | h <;> simp [*]
  map_mul' _ _ := Units.ext <| by
    rw [Units.val_mul]; change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; simp
private lemma coe_diagCharGL (χ : Fin n → (H →* Rˣ)) (σ : H) :
    (diagCharGL χ σ).val = Matrix.diagonal fun i ↦ (χ i σ).val := rfl
private lemma coe_inv_diagCharGL (χ : Fin n → (H →* Rˣ)) (σ : H) :
    ((diagCharGL χ σ)⁻¹).val = Matrix.diagonal fun i ↦ ((χ i σ)⁻¹).val := rfl
/-- Reversed charpoly, ordinary charpoly, determinant, and trace formulas for `diagCharGL χ σ`. -/
theorem diagCharGL_charpoly_det_trace (χ : Fin n → (H →* Rˣ)) (σ : H) :
    (diagCharGL χ σ : Matrix (Fin n) (Fin n) R).charpolyRev = ∏ i, (1 - C (χ i σ : R) * X) ∧
      (diagCharGL χ σ : Matrix (Fin n) (Fin n) R).charpoly = ∏ i, (X - C (χ i σ : R)) ∧
      GeneralLinearGroup.det (diagCharGL χ σ) = (∏ i : Fin n, χ i σ) ∧
      (diagCharGL χ σ : Matrix (Fin n) (Fin n) R).det = (∏ i : Fin n, (χ i σ : R)) ∧
      Matrix.trace (diagCharGL χ σ : Matrix (Fin n) (Fin n) R) = ∑ i : Fin n, (χ i σ : R) :=
  ⟨by rw [coe_diagCharGL, Matrix.charpolyRev_diagonal],
   by rw [coe_diagCharGL, Matrix.charpoly_diagonal], Units.ext (by simp [coe_diagCharGL]),
   by rw [coe_diagCharGL, Matrix.det_diagonal], by rw [coe_diagCharGL, Matrix.trace_diagonal]⟩
/-- Precomposing `diagCharGL χ` with `ι : H' →* H` restricts each character. -/
@[simp] theorem diagCharGL_comp {H' : Type*} [Monoid H'] (χ : Fin n → (H →* Rˣ)) (ι : H' →* H) :
    (diagCharGL χ).comp ι = diagCharGL (fun i ↦ (χ i).comp ι) := MonoidHom.ext fun _ ↦ Units.ext rfl
/-- Postcomposing `diagCharGL χ` with `GeneralLinearGroup.map φ` maps each character along `φ`. -/
@[simp] theorem map_diagCharGL (φ : R →+* S) (χ : Fin n → (H →* Rˣ)) :
    (GeneralLinearGroup.map φ).comp (diagCharGL χ) =
      diagCharGL (fun i ↦ (Units.map φ.toMonoidHom).comp (χ i)) := by
  ext σ i j; rcases eq_or_ne i j with rfl | h <;> simp [coe_diagCharGL, *]
/-- The inverse-transpose dual of `diagCharGL χ` is `diagCharGL (fun i ↦ (χ i)⁻¹)`. -/
@[simp] theorem glInvTranspose_diagCharGL {G : Type*} [Group G] (χ : Fin n → (G →* Rˣ)) (σ : G) :
    glInvTranspose (Fin n) R (diagCharGL χ σ) = diagCharGL (fun i ↦ (χ i)⁻¹) σ :=
  Units.ext <| by rw [val_glInvTranspose, coe_inv_diagCharGL, coe_diagCharGL,
    Matrix.diagonal_transpose]; rfl
/-- Signed permutation matrix `A_{i, j} = s_i · δ_{j, π(i)}` in `GL (Fin n) R`. -/
@[expose] def signedPermGL (π : Equiv.Perm (Fin n)) (s : Fin n → Rˣ) : GL (Fin n) R where
  val := Matrix.of fun i j ↦ if j = π i then (s i).val else 0
  inv := Matrix.of fun i j ↦ if j = π.symm i then ((s (π.symm i))⁻¹).val else 0
  val_inv := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (π i) (fun k hk ↦ by simp [hk])]
    rcases eq_or_ne i j with rfl | h <;> simp [*, Ne.symm]
  inv_val := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (π.symm i) (fun k hk ↦ by simp [hk])]
    rcases eq_or_ne i j with rfl | h <;> simp [*, Ne.symm]
/-- Conjugating a diagonal matrix by `signedPermGL π s` permutes its diagonal entries by `π`. -/
theorem signedPermGL_conj_diagonal (π : Equiv.Perm (Fin n)) (s : Fin n → Rˣ) (d : Fin n → R) :
    (signedPermGL π s).val * Matrix.diagonal d * (signedPermGL π s)⁻¹.val =
      Matrix.diagonal (d ∘ π) := Matrix.ext fun i j ↦ by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (π i) fun k hk ↦ by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (π i) (fun l hl ↦ by simp [signedPermGL, hl])]
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hk)],
    Matrix.mul_apply, Fintype.sum_eq_single (π i) (fun l hl ↦ by simp [signedPermGL, hl])]
  rcases eq_or_ne i j with rfl | hij <;> simp [signedPermGL, mul_right_comm, Ne.symm, *]
/-- Transpose entry formula for `signedPermGL π s` when `π` is an involution. -/
theorem signedPermGL_transpose_entry_of_involution {π : Equiv.Perm (Fin n)}
    (hπ : ∀ i : Fin n, π (π i) = i) (s : Fin n → Rˣ) (i j : Fin n) :
    (signedPermGL π s : Matrix (Fin n) (Fin n) R)ᵀ i j =
      if j = π i then (s (π i)).val else 0 := by
  rw [Matrix.transpose_apply]; change (if i = π j then (s j).val else 0) = _
  by_cases h : j = π i
  · subst h; simp [hπ i]
  · simp [h, show i ≠ π j from fun heq ↦ h (by rw [heq, hπ j])]
end DiagAndSignedPerm
section PolarizedDiagonalConstruction
variable {G L : Type*} [Group G] [Field L] {n : ℕ}
/-- Conjugate-self-dual pairing conditions for characters `χ : Fin n → (H →* Lˣ)`. -/
@[expose] def IsPairedDiagChars (H : Subgroup G) (hH : H.index = 2) (c : G) (ν : G →* Lˣ)
    (ε : Lˣ) (π : Equiv.Perm (Fin n)) (s : Fin n → Lˣ) (χ : Fin n → (H →* Lˣ)) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ (∀ i : Fin n, π (π i) = i) ∧
  (∀ (i : Fin n) (σ : H), χ i (conjByIndexTwo H hH c σ) * χ (π i) σ = ν σ.1) ∧
  (∀ i : Fin n, χ i ⟨c * c, indexTwo_mul_self_mem hH c⟩ * s (π i) = -(ε * ν c) * s i)
/-- Conjugate-paired characters define `IsPolarizedMatrixExtension` via `signedPermGL`. -/
theorem isPolarizedMatrixExtension_diagCharGL {H : Subgroup G} (hH : H.index = 2) (c : G)
    (ν : G →* Lˣ) (ε : Lˣ) (π : Equiv.Perm (Fin n)) (s : Fin n → Lˣ) (χ : Fin n → (H →* Lˣ))
    (hpair : IsPairedDiagChars H hH c ν ε π s χ) :
    IsPolarizedMatrixExtension H hH c ν ε (diagCharGL χ) (signedPermGL π s) := by
  rw [isPolarizedMatrixExtension_iff_matrix]; refine ⟨hpair.1, fun σ ↦ ?_, ?_⟩
  · rw [show (((diagCharGL χ σ)⁻¹).val)ᵀ = Matrix.diagonal fun i ↦ ((χ i σ)⁻¹).val by
        rw [coe_inv_diagCharGL, Matrix.diagonal_transpose],
      signedPermGL_conj_diagonal, coe_diagCharGL]
    ext i j; rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, Function.comp_apply]
      rw [← congrArg Units.val (hpair.2.2.1 i σ), Units.val_mul, mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, mul_one]
    · simp [Matrix.diagonal_apply_ne _ hij]
  · ext i j
    rw [coe_diagCharGL, Matrix.diagonal_mul, signedPermGL_transpose_entry_of_involution hpair.2.1,
      Matrix.smul_apply, smul_eq_mul]; change _ = _ * (if j = π i then (s i).val else 0)
    by_cases hij : j = π i
    · subst hij; simpa only [↓reduceIte, Units.val_mul] using congrArg Units.val (hpair.2.2.2 i)
    · simp [hij]
/-- Explicit `CHTGroup` diagonal polarized lift attached to conjugate-paired characters `χ`. -/
@[expose] def diagPolarizedCHTHom {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (ν : G →* Lˣ) (ε : Lˣ) (π : Equiv.Perm (Fin n)) (s : Fin n → Lˣ) (χ : Fin n → (H →* Lˣ))
    (hpair : IsPairedDiagChars H hH c ν ε π s χ) : G →* CHTGroup (Fin n) L :=
  chtHomOfPolarized H hH hc ν ε (diagCharGL χ) (signedPermGL π s)
    (isPolarizedMatrixExtension_diagCharGL hH c ν ε π s χ hpair)
section Eval
variable {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν : G →* Lˣ) (ε : Lˣ)
  (π : Equiv.Perm (Fin n)) (s : Fin n → Lˣ) (χ : Fin n → (H →* Lˣ))
  (hpair : IsPairedDiagChars H hH c ν ε π s χ)
/-- Evaluation of `diagPolarizedCHTHom` on `H`. -/
@[simp] theorem diagPolarizedCHTHom_of_mem (σ : H) :
    diagPolarizedCHTHom hH hc ν ε π s χ hpair σ.1 = CHTGroup.ofConnected (diagCharGL χ σ, ν σ.1) :=
  chtHomOfPolarized_of_mem H hH hc ν ε (diagCharGL χ) (signedPermGL π s) _ σ
/-- Evaluation of `diagPolarizedCHTHom` at `c`. -/
@[simp] theorem diagPolarizedCHTHom_c :
    diagPolarizedCHTHom hH hc ν ε π s χ hpair c =
      CHTGroup.ofConnected (signedPermGL π s, -(ε * ν c)) * CHTGroup.jElem (Fin n) L :=
  chtHomOfPolarized_c H hH hc ν ε (diagCharGL χ) (signedPermGL π s) _
/-- Even subgroup of `diagPolarizedCHTHom` equals `H`. -/
@[simp] theorem diagPolarizedCHTHom_evenSubgroup :
    evenSubgroup (diagPolarizedCHTHom hH hc ν ε π s χ hpair) = H :=
  chtHomOfPolarized_evenSubgroup H hH hc ν ε (diagCharGL χ) (signedPermGL π s) _
/-- Polarization sign of `diagPolarizedCHTHom` equals `ε`. -/
@[simp] theorem diagPolarizedCHTHom_chtSign :
    chtSign c ν (diagPolarizedCHTHom hH hc ν ε π s χ hpair) = ε := by
  change CHTGroup.multiplier _ * (ν c)⁻¹ = ε; rw [diagPolarizedCHTHom_c]; simp
end Eval
/-- Matrix polarization, reversed charpoly, dual Euler, and det laws for `diagPolarizedCHTHom`. -/
theorem diagPolarizedCHTHom_matrixPolarized_charpolyRev_and_det {H : Subgroup G} (hH : H.index = 2)
    {c : G} (hc : c ∉ H) (ν : G →* Lˣ) (ε : Lˣ) (π : Equiv.Perm (Fin n)) (s : Fin n → Lˣ)
    (χ : Fin n → (H →* Lˣ)) (hpair : IsPairedDiagChars H hH c ν ε π s χ) :
    IsMatrixPolarized (conjByIndexTwo H hH c).toMonoidHom (ν.comp H.subtype) (diagCharGL χ)
        (signedPermGL π s)⁻¹ ∧
      ∀ σ : H,
        (diagCharGL χ σ : Matrix (Fin n) (Fin n) L).charpolyRev =
            ∏ i : Fin n, (1 - C (χ i σ : L) * X) ∧
          (diagCharGL χ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L).charpolyRev =
            PaperLib.dualEulerPoly n (ν σ.1 : L)
              ((diagCharGL χ σ : Matrix (Fin n) (Fin n) L).charpolyRev) ∧
          (diagCharGL χ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L).det *
            (diagCharGL χ σ : Matrix (Fin n) (Fin n) L).det = (ν σ.1 : L) ^ n := by
  let r := diagPolarizedCHTHom hH hc ν ε π s χ hpair
  have hr : IsCHTExtension H r := diagPolarizedCHTHom_evenSubgroup ..
  have hν : ∀ τ : H, CHTGroup.multiplier (r τ.1) = ν τ.1 :=
    fun τ ↦ by rw [diagPolarizedCHTHom_of_mem, CHTGroup.multiplier_ofConnected]
  have hres : restrictEvenGLHom r (fun τ ↦ ((isCHTExtension_iff hH hc r).mp hr).1 τ.1 τ.2) =
      diagCharGL χ := MonoidHom.ext fun τ ↦ by
    change (r τ.1).mat = _; rw [diagPolarizedCHTHom_of_mem]; rfl
  have hrc : (r c).mat = signedPermGL π s := by rw [diagPolarizedCHTHom_c]; exact mul_one _
  exact ⟨by simpa only [hres, hrc] using isMatrixPolarized_of_chtHom hH hc ν r hr hν, fun σ ↦
    ⟨(diagCharGL_charpoly_det_trace χ σ).1,
     hres ▸ (charpolyRev_conjByIndexTwo_of_chtHom hH hc ν r hr hν σ).2.1,
     hres ▸ (trace_det_and_pseudorep_conjByIndexTwo_of_chtHom hH hc ν r hr hν σ).2.1⟩⟩
end PolarizedDiagonalConstruction
section HodgeTateWeightPairing
/-- Conjugate-self-dual Hodge--Tate weight pairing `h_{τ̄}(π i) + h_τ(i) = w`. -/
@[expose] def IsPairedHodgeTateWeights {E : Type*} [Field E] {n : ℕ} (w : ℤ)
    (π : Equiv.Perm (Fin n)) (h : (E →+* ℂ) → Fin n → ℤ) : Prop :=
  ∀ (τ : E →+* ℂ) (i : Fin n), h ((starRingEnd ℂ).comp τ) (π i) + h τ i = w
/-- Multiset reflection `{w - h_τ(i)} = {h_{τ̄}(i)}` and total weight sum `n · w`. -/
theorem multiset_and_sum_pairedHodgeTateWeights {E : Type*} [Field E] {n : ℕ} {w : ℤ}
    {π : Equiv.Perm (Fin n)} {h : (E →+* ℂ) → Fin n → ℤ}
    (hpair : IsPairedHodgeTateWeights w π h) (τ : E →+* ℂ) :
    Multiset.map (fun x : ℤ ↦ w - x) (Finset.univ.val.map (h τ)) =
        Finset.univ.val.map (h ((starRingEnd ℂ).comp τ)) ∧
      (∑ i : Fin n, h ((starRingEnd ℂ).comp τ) i) + ∑ i : Fin n, h τ i = (n : ℤ) * w :=
  ⟨by rw [Multiset.map_map, ← (show Finset.univ.val.map (h ((starRingEnd ℂ).comp τ) ∘ π) =
        Finset.univ.val.map (h ((starRingEnd ℂ).comp τ)) by
        rw [← Multiset.map_map]; exact congrArg _ (congrArg Finset.val (Finset.map_univ_equiv π)))]
      exact congrArg (Finset.univ.val.map) (funext fun i ↦ by have := hpair τ i; dsimp; omega),
   by rw [← Equiv.sum_comp π (h ((starRingEnd ℂ).comp τ)), ← Finset.sum_add_distrib]
      simp only [hpair τ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]⟩
/-- Equivalence of `ConjSelfDualWeight a` and `IsPairedHodgeTateWeights (n - 1) Fin.revPerm`. -/
theorem conjSelfDualWeight_iff_isPairedHodgeTateWeights {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) :
    ConjSelfDualWeight a ↔
      IsPairedHodgeTateWeights ((n : ℤ) - 1) Fin.revPerm (shiftedHodgeTateWeight a) :=
  conjSelfDualWeight_iff_shiftedHodgeTateWeight_add a
/-- Local regular diagonal Hodge--Tate cyclotomic rep `diag(ε_ℓ^{h_τ(0)}, ..., ε_ℓ^{h_τ(n-1)})`. -/
@[expose] def regDiagHodgeTateGL {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    Field.absoluteGaloisGroup ℚ_[ℓ] →* GL (Fin n) ℚ_[ℓ] :=
  diagCharGL (hodgeTateCyclotomicPower ℓ a τ)
/-- Reversed charpoly, cyclotomic det, and paired det `ε_ℓ^{n(n-1)}` for `regDiagHodgeTateGL`. -/
theorem regDiagHodgeTateGL_charpolyRev_and_det_paired {E : Type*} [Field E] (ℓ : ℕ)
    [Fact ℓ.Prime] {n : ℕ} {a : (E →+* ℂ) → Fin n → ℤ}
    (ha : AutomorphicForm.IsRegularCAlgebraicWeight a) (τ : E →+* ℂ)
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    (regDiagHodgeTateGL ℓ a τ g : Matrix (Fin n) (Fin n) ℚ_[ℓ]).charpolyRev =
        ∏ i : Fin n, (1 - C (hodgeTateCyclotomicPower ℓ a τ i g : ℚ_[ℓ]) * X) ∧
      GeneralLinearGroup.det (regDiagHodgeTateGL ℓ a τ g) =
        TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (∑ i : Fin n, shiftedHodgeTateWeight a τ i)
          g ∧
      GeneralLinearGroup.det (regDiagHodgeTateGL ℓ a ((starRingEnd ℂ).comp τ) g) *
          GeneralLinearGroup.det (regDiagHodgeTateGL ℓ a τ g) =
        TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] ((n : ℤ) * ((n : ℤ) - 1)) g := by
  have hdet : ∀ σ : E →+* ℂ, GeneralLinearGroup.det (regDiagHodgeTateGL ℓ a σ g) =
      TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (∑ i, shiftedHodgeTateWeight a σ i) g :=
    fun σ ↦ by
      rw [regDiagHodgeTateGL, (diagCharGL_charpoly_det_trace _ g).2.2.1]
      exact Finset.induction_on (s := Finset.univ) (by simp [TauCeti.cyclotomicCharacterPow_zero])
        (fun x t hxt ih ↦ by
          rw [Finset.prod_insert hxt, Finset.sum_insert hxt, ih]
          exact (DFunLike.congr_fun (TauCeti.cyclotomicCharacterPow_add ℓ ℚ_[ℓ] ℚ_[ℓ] _ _) g).symm)
  exact ⟨(diagCharGL_charpoly_det_trace _ g).1, hdet τ, by
    rw [hdet _, hdet _]
    exact (DFunLike.congr_fun (TauCeti.cyclotomicCharacterPow_add ℓ ℚ_[ℓ] ℚ_[ℓ] _ _) g).symm.trans
      (congrArg (fun m ↦ TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g)
        (multiset_and_sum_pairedHodgeTateWeights ((conjSelfDualWeight_iff_isPairedHodgeTateWeights
          a).mp ((isRegularCAlgebraicWeight_iff_antitone_and_conjSelfDualWeight a).mp ha).2) τ).2)⟩
end HodgeTateWeightPairing
/-! ### 2. Irreducible-Component Connectedness (`~`) and Potential Diagonalizability -/
private lemma reflTransGen_symm {α : Type*} {r : α → α → Prop} (hsym : ∀ {a b}, r a b → r b a)
    {x y : α} (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x :=
  h.rec Relation.ReflTransGen.refl fun _ hab ih ↦ (Relation.ReflTransGen.single (hsym hab)).trans ih
section SpecMinimalPrimes
variable {R R' L : Type*} [CommRing R] [CommRing R'] [Field L]
/-- Two `L`-points `φ₁, φ₂ : R →+* L` share an irreducible component of `Spec R` (BLGGT §1.4). -/
@[expose] def SameIrredComponent (φ₁ φ₂ : R →+* L) : Prop :=
  ∃ p ∈ minimalPrimes R, p ≤ RingHom.ker φ₁ ∧ p ≤ RingHom.ker φ₂
/-- Reflexivity of `SameIrredComponent`. -/
theorem sameIrredComponent_refl (φ : R →+* L) : SameIrredComponent φ φ :=
  have _ : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := RingHom.ker φ) bot_le
  ⟨p, hp, hle, hle⟩
/-- Symmetry of `SameIrredComponent`. -/
theorem sameIrredComponent_symm {φ₁ φ₂ : R →+* L} (h : SameIrredComponent φ₁ φ₂) :
    SameIrredComponent φ₂ φ₁ := let ⟨p, hp, h₁, h₂⟩ := h; ⟨p, hp, h₂, h₁⟩
/-- Over an integral domain `R`, every pair of `L`-points lies on the unique minimal prime `⊥`. -/
theorem sameIrredComponent_of_isDomain [IsDomain R] (φ₁ φ₂ : R →+* L) : SameIrredComponent φ₁ φ₂ :=
  ⟨⊥, (IsDomain.minimalPrimes_eq_singleton_bot R).symm ▸ Set.mem_singleton ⊥, bot_le, bot_le⟩
/-- Transitivity of `SameIrredComponent` through any unibranch point. -/
theorem sameIrredComponent_trans_of_unique_minimalPrime {φ₁ φ₂ φ₃ : R →+* L}
    (huniq : ∃! p : Ideal R, p ∈ minimalPrimes R ∧ p ≤ RingHom.ker φ₂)
    (h₁₂ : SameIrredComponent φ₁ φ₂) (h₂₃ : SameIrredComponent φ₂ φ₃) :
    SameIrredComponent φ₁ φ₃ :=
  let ⟨p₁, hp₁, h₁, h₂⟩ := h₁₂; let ⟨_, hp₂, h₂', h₃⟩ := h₂₃
  ⟨p₁, hp₁, h₁, huniq.unique ⟨hp₁, h₂⟩ ⟨hp₂, h₂'⟩ ▸ h₃⟩
/-- Functorial pushforward of `SameIrredComponent` along any ring map `f : R' →+* R`. -/
theorem sameIrredComponent_comp (f : R' →+* R) {φ₁ φ₂ : R →+* L}
    (h : SameIrredComponent φ₁ φ₂) : SameIrredComponent (φ₁.comp f) (φ₂.comp f) :=
  let ⟨p, hp, h₁, h₂⟩ := h; have _ : (p.comap f).IsPrime := hp.isPrime.comap f
  let ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R')) (J := p.comap f) bot_le
  ⟨q, hq, fun _ hx ↦ h₁ (hqle hx), fun _ hx ↦ h₂ (hqle hx)⟩
/-- Component-chain connectedness on `Spec R` (reflexive-transitive closure). -/
@[expose] def ComponentChain (φ₁ φ₂ : R →+* L) : Prop :=
  Relation.ReflTransGen (SameIrredComponent (R := R) (L := L)) φ₁ φ₂
/-- `ComponentChain` is an equivalence relation on `R →+* L`. -/
theorem equivalence_componentChain : Equivalence (ComponentChain (R := R) (L := L)) :=
  ⟨fun _ ↦ .refl, reflTransGen_symm sameIrredComponent_symm, Relation.ReflTransGen.trans⟩
/-- Functoriality of `ComponentChain` along any ring homomorphism `f : R' →+* R`. -/
theorem componentChain_comp (f : R' →+* R) {φ₁ φ₂ : R →+* L} (h : ComponentChain φ₁ φ₂) :
    ComponentChain (φ₁.comp f) (φ₂.comp f) :=
  h.rec .refl fun _ hstep ih ↦ ih.tail (sameIrredComponent_comp f hstep)
end SpecMinimalPrimes
section RepConstructions
variable {H R S : Type*} [Monoid H] [CommRing R] [CommRing S]
private lemma reindex_finSum_mul {n₁ n₂ : ℕ} (A B : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) R) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv A *
        Matrix.reindex finSumFinEquiv finSumFinEquiv B =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (A * B) := Matrix.ext fun i j ↦ by
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp finSumFinEquiv.symm (fun k ↦ A _ k * B k _)
/-- Block-diagonal direct sum `ρ₁ ⊕ ρ₂ : H →* GL (Fin (n₁ + n₂)) R` via `finSumFinEquiv`. -/
@[expose] def directSumGLHom {n₁ n₂ : ℕ} (ρ₁ : H →* GL (Fin n₁) R) (ρ₂ : H →* GL (Fin n₂) R) :
    H →* GL (Fin (n₁ + n₂)) R where
  toFun σ := ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ₁ σ).val 0 0 (ρ₂ σ).val),
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (ρ₁ σ)⁻¹.val 0 0 (ρ₂ σ)⁻¹.val),
    by rw [reindex_finSum_mul, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one],
    by rw [reindex_finSum_mul, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]⟩
  map_one' := Units.ext <| by simp [Matrix.fromBlocks_one]
  map_mul' _ _ := Units.ext <| by
    rw [Units.val_mul]; change Matrix.reindex _ _ _ = _ * _
    rw [reindex_finSum_mul, Matrix.fromBlocks_multiply]; simp
private lemma map_directSumGLHom (φ : R →+* S) {n₁ n₂ : ℕ} (ρ₁ : H →* GL (Fin n₁) R)
    (ρ₂ : H →* GL (Fin n₂) R) : (GeneralLinearGroup.map φ).comp (directSumGLHom ρ₁ ρ₂) =
      directSumGLHom ((GeneralLinearGroup.map φ).comp ρ₁) ((GeneralLinearGroup.map φ).comp ρ₂) := by
  ext σ i j
  change φ (Matrix.fromBlocks (ρ₁ σ).val 0 0 (ρ₂ σ).val (finSumFinEquiv.symm i)
      (finSumFinEquiv.symm j)) = Matrix.fromBlocks (GeneralLinearGroup.map φ (ρ₁ σ)).val 0 0
      (GeneralLinearGroup.map φ (ρ₂ σ)).val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp
/-- Direct sum of two diagonal character representations is diagonal. -/
theorem directSumGLHom_diagCharGL {n₁ n₂ : ℕ} (χ₁ : Fin n₁ → (H →* Rˣ))
    (χ₂ : Fin n₂ → (H →* Rˣ)) :
    directSumGLHom (diagCharGL χ₁) (diagCharGL χ₂) =
      diagCharGL (fun k ↦ Sum.elim χ₁ χ₂ (finSumFinEquiv.symm k)) := by
  ext σ i j
  change Matrix.fromBlocks (Matrix.diagonal fun a ↦ (χ₁ a σ).val) 0 0
      (Matrix.diagonal fun b ↦ (χ₂ b σ).val) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
    Matrix.diagonal (fun k ↦ (Sum.elim χ₁ χ₂ (finSumFinEquiv.symm k) σ).val) i j
  rcases eq_or_ne i j with rfl | hij
  · rcases hi : finSumFinEquiv.symm i with a | a <;> simp [hi]
  · have hne := finSumFinEquiv.symm.injective.ne hij; rw [Matrix.diagonal_apply_ne _ hij]
    rcases hi : finSumFinEquiv.symm i with a | a <;> rcases hj : finSumFinEquiv.symm j with b | b
    · rw [Matrix.fromBlocks_apply₁₁]
      exact Matrix.diagonal_apply_ne _ fun (h : a = b) ↦ hne (by rw [hi, hj, h])
    · exact Matrix.fromBlocks_apply₁₂ ..
    · exact Matrix.fromBlocks_apply₂₁ ..
    · rw [Matrix.fromBlocks_apply₂₂]
      exact Matrix.diagonal_apply_ne _ fun (h : a = b) ↦ hne (by rw [hi, hj, h])
/-- Character twist `ψ ⊗ ρ : H →* GL (Fin n) R` sending `σ ↦ ψ(σ) · ρ(σ)`. -/
@[expose] def charTwistGLHom {n : ℕ} (ψ : H →* Rˣ) (ρ : H →* GL (Fin n) R) : H →* GL (Fin n) R where
  toFun σ := GeneralLinearGroup.scalar (Fin n) (ψ σ) * ρ σ
  map_one' := by simp
  map_mul' σ₁ σ₂ := by
    simp only [map_mul]; rw [mul_assoc, ← mul_assoc (GeneralLinearGroup.scalar (Fin n) (ψ σ₂)),
      GeneralLinearGroup.scalar_commute (ψ σ₂), mul_assoc, ← mul_assoc]
private lemma map_charTwistGLHom (φ : R →+* S) {n : ℕ} (ψ : H →* Rˣ) (ρ : H →* GL (Fin n) R) :
    (GeneralLinearGroup.map φ).comp (charTwistGLHom ψ ρ) =
      charTwistGLHom ((Units.map φ.toMonoidHom).comp ψ) ((GeneralLinearGroup.map φ).comp ρ) :=
  MonoidHom.ext fun σ ↦ by
    change GeneralLinearGroup.map φ (GeneralLinearGroup.scalar (Fin n) (ψ σ) * ρ σ) = _
    rw [map_mul]; congr 1; exact Units.ext <| Matrix.ext fun i j ↦ by
      simp only [GeneralLinearGroup.map_apply, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply]; split_ifs <;> simp
/-- Twisting `diagCharGL χ` by `ψ` multiplies each character by `ψ`. -/
theorem charTwistGLHom_diagCharGL {n : ℕ} (ψ : H →* Rˣ) (χ : Fin n → (H →* Rˣ)) :
    charTwistGLHom ψ (diagCharGL χ) = diagCharGL (fun i ↦ ψ * χ i) :=
  MonoidHom.ext fun σ ↦ Units.ext <| by
    change (GeneralLinearGroup.scalar (Fin n) (ψ σ) * diagCharGL χ σ).val = _
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, coe_diagCharGL,
      Matrix.diagonal_mul_diagonal]; rfl
/-- Contragredient dual `ρ^∨ = (ρ^{-1})^T : H →* GL (Fin n) R`. -/
@[expose] def dualGLHom {G : Type*} [Group G] {n : ℕ} (ρ : G →* GL (Fin n) R) :
    G →* GL (Fin n) R := (glInvTranspose (Fin n) R).toMonoidHom.comp ρ
/-- Dual of `diagCharGL χ` is `diagCharGL (fun i ↦ (χ i)⁻¹)`. -/
theorem dualGLHom_diagCharGL {G : Type*} [Group G] {n : ℕ} (χ : Fin n → (G →* Rˣ)) :
    dualGLHom (diagCharGL χ) = diagCharGL (fun i ↦ (χ i)⁻¹) :=
  MonoidHom.ext (glInvTranspose_diagCharGL χ)
end RepConstructions
/-- **Algebraic Path-Connectedness of `GL_n(L)`**: `L[T]_{det((1-T)I+Tg)}` connects `1` to `g`. -/
theorem exists_domain_algHom_connecting_one_and_gl {L : Type u} [Field L] {n : ℕ}
    (g : GL (Fin n) L) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra L R) (U : GL (Fin n) R)
      (φ₀ φ₁ : R →ₐ[L] L),
      GeneralLinearGroup.map φ₀.toRingHom U = 1 ∧ GeneralLinearGroup.map φ₁.toRingHom U = g := by
  let M : Matrix (Fin n) (Fin n) L[X] :=
    (1 - (X : L[X])) • (1 : Matrix (Fin n) (Fin n) L[X]) + (X : L[X]) • g.val.map C
  have hM0 : (Polynomial.aeval (0 : L)).toRingHom.mapMatrix M = 1 :=
    Matrix.ext fun i j ↦ by rcases eq_or_ne i j with rfl | h <;> simp [M, *]
  have hM1 : (Polynomial.aeval (1 : L)).toRingHom.mapMatrix M = g.val :=
    Matrix.ext fun i j ↦ by rcases eq_or_ne i j with rfl | h <;> simp [M, *]
  have hf0 : Polynomial.aeval (0 : L) M.det = 1 :=
    (RingHom.map_det _ M).trans (by rw [hM0, Matrix.det_one])
  let R := Localization.Away M.det; let jR : L[X] →+* R := algebraMap L[X] R
  have hdom : IsDomain R := IsLocalization.isDomain_localization fun _ ⟨k, hk⟩ ↦
    hk ▸ mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k fun h0 ↦
      one_ne_zero (hf0.symm.trans (by rw [h0, map_zero])))
  let mkAlg : ∀ (a : L), IsUnit (Polynomial.aeval a M.det) →
      { φ : R →ₐ[L] L // ∀ p : L[X], φ (jR p) = Polynomial.aeval a p } := fun a ha ↦
    let φr := IsLocalization.Away.lift M.det (g := (Polynomial.aeval a).toRingHom) ha
    ⟨{ toRingHom := φr, commutes' := fun c ↦ by
        change φr (algebraMap L R c) = c; rw [IsScalarTower.algebraMap_apply L L[X] R]
        change φr (algebraMap L[X] R (C c)) = c; rw [IsLocalization.Away.lift_eq]; simp },
     fun p ↦ by change φr (algebraMap L[X] R p) = _; rw [IsLocalization.Away.lift_eq]; rfl⟩
  let e₀ := mkAlg 0 (hf0 ▸ isUnit_one)
  let e₁ := mkAlg 1 (((RingHom.map_det _ M).trans (by rw [hM1])) ▸
    (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)
  exact ⟨R, inferInstance, hdom, inferInstance, GeneralLinearGroup.mk'' (jR.mapMatrix M)
      (by rw [← RingHom.map_det]; exact IsLocalization.Away.algebraMap_isUnit M.det), e₀.1, e₁.1,
    Units.ext <| Matrix.ext fun i j ↦ (e₀.2 (M i j)).trans (congrFun (congrFun hM0 i) j),
    Units.ext <| Matrix.ext fun i j ↦ (e₁.2 (M i j)).trans (congrFun (congrFun hM1 i) j)⟩
/-- Lifting-ring class of `GL_n`-representations of a monoid `H` over `L`-algebras. -/
abbrev LiftRepClass (H : Type*) [Monoid H] (L : Type u) [Field L] (n : ℕ) :=
  ∀ (R : Type u) [CommRing R] [Algebra L R], (H →* GL (Fin n) R) → Prop
/-- Subgroup-indexed lifting-ring class of `GL_n`-representations of `H` over `L`-algebras. -/
abbrev SubgroupLiftClass (H : Type*) [Group H] (L : Type u) [Field L] (n : ℕ) :=
  ∀ (H' : Subgroup H), LiftRepClass H' L n
/-- Polarized lifting-ring class of `CHTGroup`-representations of `G` over `L`-algebras. -/
abbrev PolarizedLiftClass (G : Type*) [Group G] (L : Type u) [Field L] (n : ℕ) :=
  ∀ (R : Type u) [CommRing R] [Algebra L R], (G →* CHTGroup (Fin n) R) → Prop
section MonoidLift
variable {H : Type*} [Monoid H] {L : Type u} [Field L] {n : ℕ}
/-- Single component step connecting `ρ₁, ρ₂ : H →* GL (Fin n) L` inside `C` (BLGGT §1.4). -/
@[expose] def SameComponentInClass (C : LiftRepClass H L n) (ρ₁ ρ₂ : H →* GL (Fin n) L) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : Algebra L R) (ρ : H →* GL (Fin n) R) (φ₁ φ₂ : R →ₐ[L] L),
    C R ρ ∧ SameIrredComponent φ₁.toRingHom φ₂.toRingHom ∧
      (GeneralLinearGroup.map φ₁.toRingHom).comp ρ = ρ₁ ∧
      (GeneralLinearGroup.map φ₂.toRingHom).comp ρ = ρ₂
/-- Component-chain connectedness `ρ₁ ~ ρ₂` inside class `C`. -/
@[expose] def ConnectsToLift (C : LiftRepClass H L n) (ρ₁ ρ₂ : H →* GL (Fin n) L) : Prop :=
  Relation.ReflTransGen (SameComponentInClass C) ρ₁ ρ₂
/-- `ConnectsToLift C` is an equivalence relation on `H →* GL (Fin n) L`. -/
theorem equivalence_connectsToLift (C : LiftRepClass H L n) : Equivalence (ConnectsToLift C) :=
  ⟨fun _ ↦ .refl, reflTransGen_symm fun ⟨R, _, _, ρ, φ₁, φ₂, hC, hcomp, h₁, h₂⟩ ↦
    ⟨R, inferInstance, inferInstance, ρ, φ₂, φ₁, hC, sameIrredComponent_symm hcomp, h₂, h₁⟩,
   Relation.ReflTransGen.trans⟩
/-- **Restriction / Base-Change Preservation** for `ConnectsToLift` along any `ι : H' →* H`. -/
theorem connectsToLift_comp {H' : Type*} [Monoid H'] {C : LiftRepClass H L n}
    {C' : LiftRepClass H' L n} (ι : H' →* H)
    (hC : ∀ (R : Type u) [CommRing R] [Algebra L R] (ρ : H →* GL (Fin n) R),
      C R ρ → C' R (ρ.comp ι))
    {ρ₁ ρ₂ : H →* GL (Fin n) L} (h : ConnectsToLift C ρ₁ ρ₂) :
    ConnectsToLift C' (ρ₁.comp ι) (ρ₂.comp ι) :=
  h.rec .refl fun _ ⟨R, _, _, ρ, φ₁, φ₂, hρ, hcomp, h₁, h₂⟩ ih ↦
    ih.tail ⟨R, inferInstance, inferInstance, ρ.comp ι, φ₁, φ₂, hC R ρ hρ, hcomp,
      by rw [← MonoidHom.comp_assoc, h₁], by rw [← MonoidHom.comp_assoc, h₂]⟩
private lemma algHom_map_comp_algebraMap {R : Type*} [CommRing R] [Algebra L R] {m : ℕ}
    (φ : R →ₐ[L] L) (ρ : H →* GL (Fin m) L) :
    (GeneralLinearGroup.map φ.toRingHom).comp
        ((GeneralLinearGroup.map (algebraMap L R)).comp ρ) = ρ := by
  ext σ i j; change φ (algebraMap L R ((ρ σ).val i j)) = _; exact φ.commutes _
/-- **Direct-Sum Preservation** for `ConnectsToLift` via two-step specialization. -/
theorem connectsToLift_directSum {n₁ n₂ : ℕ} {C₁ : LiftRepClass H L n₁}
    {C₂ : LiftRepClass H L n₂} {Csum : LiftRepClass H L (n₁ + n₂)}
    {ρ₁ ρ₂ : H →* GL (Fin n₁) L} {σ₁ σ₂ : H →* GL (Fin n₂) L}
    (hL : ∀ (R : Type u) [CommRing R] [Algebra L R] (ρ : H →* GL (Fin n₁) R),
      C₁ R ρ → Csum R (directSumGLHom ρ ((GeneralLinearGroup.map (algebraMap L R)).comp σ₁)))
    (hR : ∀ (R : Type u) [CommRing R] [Algebra L R] (σ : H →* GL (Fin n₂) R),
      C₂ R σ → Csum R (directSumGLHom ((GeneralLinearGroup.map (algebraMap L R)).comp ρ₂) σ))
    (h₁ : ConnectsToLift C₁ ρ₁ ρ₂) (h₂ : ConnectsToLift C₂ σ₁ σ₂) :
    ConnectsToLift Csum (directSumGLHom ρ₁ σ₁) (directSumGLHom ρ₂ σ₂) := by
  have hL' : ConnectsToLift Csum (directSumGLHom ρ₁ σ₁) (directSumGLHom ρ₂ σ₁) :=
    h₁.rec .refl fun _ ⟨R, _, _, ρ, φ₁, φ₂, hC, hcomp, hφ₁, hφ₂⟩ ih ↦
      ih.tail ⟨R, inferInstance, inferInstance,
        directSumGLHom ρ ((GeneralLinearGroup.map (algebraMap L R)).comp σ₁), φ₁, φ₂,
        hL R ρ hC, hcomp, by rw [map_directSumGLHom, hφ₁, algHom_map_comp_algebraMap],
        by rw [map_directSumGLHom, hφ₂, algHom_map_comp_algebraMap]⟩
  exact hL'.trans (h₂.rec .refl fun _ ⟨R, _, _, σ, φ₁, φ₂, hC, hcomp, hφ₁, hφ₂⟩ ih ↦
    ih.tail ⟨R, inferInstance, inferInstance,
      directSumGLHom ((GeneralLinearGroup.map (algebraMap L R)).comp ρ₂) σ, φ₁, φ₂,
      hR R σ hC, hcomp, by rw [map_directSumGLHom, algHom_map_comp_algebraMap, hφ₁],
      by rw [map_directSumGLHom, algHom_map_comp_algebraMap, hφ₂]⟩)
/-- **Character-Twist Preservation** for `ConnectsToLift`. -/
theorem connectsToLift_charTwist {C Ctw : LiftRepClass H L n} (ψ : H →* Lˣ)
    (hC : ∀ (R : Type u) [CommRing R] [Algebra L R] (ρ : H →* GL (Fin n) R),
      C R ρ → Ctw R (charTwistGLHom ((Units.map (algebraMap L R).toMonoidHom).comp ψ) ρ))
    {ρ₁ ρ₂ : H →* GL (Fin n) L} (h : ConnectsToLift C ρ₁ ρ₂) :
    ConnectsToLift Ctw (charTwistGLHom ψ ρ₁) (charTwistGLHom ψ ρ₂) :=
  have hψ : ∀ (R : Type u) [CommRing R] [Algebra L R] (φ : R →ₐ[L] L),
      (Units.map φ.toRingHom.toMonoidHom).comp ((Units.map (algebraMap L R).toMonoidHom).comp ψ) =
        ψ := fun _ _ _ φ ↦ MonoidHom.ext fun σ ↦ Units.ext (φ.commutes (ψ σ : L))
  h.rec .refl fun _ ⟨R, _, _, ρ, φ₁, φ₂, hρ, hcomp, h₁, h₂⟩ ih ↦
    ih.tail ⟨R, inferInstance, inferInstance,
      charTwistGLHom ((Units.map (algebraMap L R).toMonoidHom).comp ψ) ρ, φ₁, φ₂, hC R ρ hρ,
      hcomp, by rw [map_charTwistGLHom, hψ, h₁], by rw [map_charTwistGLHom, hψ, h₂]⟩
/-- **`GL_n(L)`-Conjugation Self-Connectedness** in conjugation- and base-change-closed classes. -/
theorem sameComponentInClass_conjGlRep_self {C : LiftRepClass H L n}
    (hconj : ∀ (R : Type u) [CommRing R] [Algebra L R] (u : GL (Fin n) R)
      (ρ : H →* GL (Fin n) R), C R ρ → C R (conjGlRep u ρ))
    (hbase : ∀ (R : Type u) [CommRing R] [Algebra L R] (ρ : H →* GL (Fin n) L),
      C L ρ → C R ((GeneralLinearGroup.map (algebraMap L R)).comp ρ))
    {ρ : H →* GL (Fin n) L} (hρ : C L ρ) (g : GL (Fin n) L) :
    SameComponentInClass C ρ (conjGlRep g ρ) := by
  obtain ⟨R, _, _, _, U, φ₀, φ₁, hU₀, hU₁⟩ := exists_domain_algHom_connecting_one_and_gl g
  have hspec : ∀ (φ : R →ₐ[L] L) (h : GL (Fin n) L), GeneralLinearGroup.map φ.toRingHom U = h →
      (GeneralLinearGroup.map φ.toRingHom).comp
        (conjGlRep U ((GeneralLinearGroup.map (algebraMap L R)).comp ρ)) = conjGlRep h ρ :=
    fun φ h hU ↦ MonoidHom.ext fun σ ↦ by
      change GeneralLinearGroup.map φ.toRingHom (U * GeneralLinearGroup.map (algebraMap L R)
        (ρ σ) * U⁻¹) = h * ρ σ * h⁻¹
      rw [map_mul, map_mul, map_inv, hU]; congr 1; congr 1
      exact DFunLike.congr_fun (algHom_map_comp_algebraMap φ ρ) σ
  exact ⟨R, inferInstance, inferInstance,
    conjGlRep U ((GeneralLinearGroup.map (algebraMap L R)).comp ρ), φ₀, φ₁,
    hconj R U _ (hbase R ρ hρ), sameIrredComponent_of_isDomain φ₀.toRingHom φ₁.toRingHom,
    (hspec φ₀ 1 hU₀).trans (MonoidHom.ext fun σ ↦ by change 1 * ρ σ * 1⁻¹ = ρ σ; simp),
    hspec φ₁ g hU₁⟩
/-- **Ramakrishna Closed-Class Bridge**: `IsSubobjectProductClosedRepClass` connects conjugates. -/
theorem connectsToLift_conjGlRep_of_isSubobjectProductClosedRepClass {Λ : Type*} [CommRing Λ]
    {k : Type u} [Field k] [Algebra Λ k] [instΛL : Algebra Λ L] {ρ₀ : H →* GL (Fin n) k}
    {Q : ∀ (R : Type u) [CommRing R] [Algebra Λ R], (H →* GL (Fin n) R) → Prop}
    (hQ : IsSubobjectProductClosedRepClass Λ ρ₀ Q) {ρ : H →* GL (Fin n) L} (hρ : Q L ρ)
    (g : GL (Fin n) L) :
    ConnectsToLift (fun R _ _ τ ↦
      let _ : Algebra Λ R := Algebra.compHom R (algebraMap Λ L); Q R τ) ρ (conjGlRep g ρ) :=
  have hEq : Algebra.compHom L (algebraMap Λ L) = instΛL := Algebra.algebra_ext _ _ fun _ ↦ rfl
  .single (sameComponentInClass_conjGlRep_self
    (C := fun R _ _ τ ↦ let _ : Algebra Λ R := Algebra.compHom R (algebraMap Λ L); Q R τ)
    (fun R _ _ u τ hτ ↦ let _ : Algebra Λ R := Algebra.compHom R (algebraMap Λ L); hQ.conj_mem u hτ)
    (fun R _ _ τ hτ ↦ let _ : Algebra Λ R := Algebra.compHom R (algebraMap Λ L)
      hQ.map_mem ({ algebraMap L R with commutes' := fun _ ↦ rfl } : L →ₐ[Λ] R) (hEq ▸ hτ))
    (by change @Q L _ (Algebra.compHom L (algebraMap Λ L)) ρ; rwa [hEq]) g)
end MonoidLift
section GroupPotDiag
variable {H : Type*} [Group H] {L : Type u} [Field L] {n : ℕ}
/-- **Dual Preservation** for `ConnectsToLift` under `dualGLHom`. -/
theorem connectsToLift_dual {C Cdual : LiftRepClass H L n}
    (hC : ∀ (R : Type u) [CommRing R] [Algebra L R] (ρ : H →* GL (Fin n) R),
      C R ρ → Cdual R (dualGLHom ρ))
    {ρ₁ ρ₂ : H →* GL (Fin n) L} (h : ConnectsToLift C ρ₁ ρ₂) :
    ConnectsToLift Cdual (dualGLHom ρ₁) (dualGLHom ρ₂) :=
  h.rec .refl fun _ ⟨R, _, _, ρ, φ₁, φ₂, hρ, hcomp, h₁, h₂⟩ ih ↦
    ih.tail ⟨R, inferInstance, inferInstance, dualGLHom ρ, φ₁, φ₂, hC R ρ hρ, hcomp,
      (MonoidHom.ext fun σ ↦ map_glInvTranspose φ₁.toRingHom (ρ σ)).trans (congrArg dualGLHom h₁),
      (MonoidHom.ext fun σ ↦ map_glInvTranspose φ₂.toRingHom (ρ σ)).trans (congrArg dualGLHom h₂)⟩
/-- **Potential Diagonalizability in `C`** (BLGGT 2014, §1.4) on a finite-index subgroup `H'`. -/
@[expose] def IsPotentiallyDiagonalizable (C : SubgroupLiftClass H L n) (ρ : H →* GL (Fin n) L) :
    Prop :=
  ∃ (H' : Subgroup H), H'.FiniteIndex ∧ ∃ χ : Fin n → (H' →* Lˣ),
    C H' L (ρ.comp H'.subtype) ∧ C H' L (diagCharGL χ) ∧
    ConnectsToLift (C H') (ρ.comp H'.subtype) (diagCharGL χ)
/-- Every diagonal `diagCharGL χ` lying in `C ⊤ L` is potentially diagonalizable in `C`. -/
theorem isPotentiallyDiagonalizable_diagCharGL {C : SubgroupLiftClass H L n}
    (χ : Fin n → (H →* Lˣ)) (hdiag : C ⊤ L ((diagCharGL χ).comp (⊤ : Subgroup H).subtype)) :
    IsPotentiallyDiagonalizable C (diagCharGL χ) :=
  ⟨⊤, inferInstance, fun i ↦ (χ i).comp (⊤ : Subgroup H).subtype, hdiag,
    by rwa [← diagCharGL_comp], .refl⟩
/-- Potential diagonalizability in `C` is invariant under component-connectedness `~`. -/
theorem IsPotentiallyDiagonalizable.of_connectsToLift {C₀ : LiftRepClass H L n}
    {C : SubgroupLiftClass H L n}
    (hres : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H →* GL (Fin n) R), C₀ R τ → C H' R (τ.comp H'.subtype))
    {ρ₁ ρ₂ : H →* GL (Fin n) L} (hρ₁ : C₀ L ρ₁) (hconn : ConnectsToLift C₀ ρ₁ ρ₂)
    (h₂ : IsPotentiallyDiagonalizable C ρ₂) : IsPotentiallyDiagonalizable C ρ₁ :=
  let ⟨H', hfin, χ, _, hχ, hdiag⟩ := h₂; let _ : H'.FiniteIndex := hfin
  ⟨H', hfin, χ, hres H' L ρ₁ hρ₁, hχ, (connectsToLift_comp H'.subtype (hres H') hconn).trans hdiag⟩
/-- **Base-Change Preservation** of `IsPotentiallyDiagonalizable` along any subgroup `H₁ ≤ H`. -/
theorem IsPotentiallyDiagonalizable.restrict_subgroup {C : SubgroupLiftClass H L n}
    {ρ : H →* GL (Fin n) L} (hρ : IsPotentiallyDiagonalizable C ρ) (H₁ : Subgroup H)
    {C₁ : SubgroupLiftClass H₁ L n}
    (hres : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H' →* GL (Fin n) R), C H' R τ →
      C₁ (H'.subgroupOf H₁) R (τ.comp ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩)) :
    IsPotentiallyDiagonalizable C₁ (ρ.comp H₁.subtype) :=
  let ⟨H', hfin, χ, hρ', hχ, hdiag⟩ := hρ; let _ : H'.FiniteIndex := hfin
  let ι : H'.subgroupOf H₁ →* H' := ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
  ⟨H'.subgroupOf H₁, inferInstance, fun i ↦ (χ i).comp ι, hres H' L _ hρ',
    diagCharGL_comp χ ι ▸ hres H' L _ hχ,
    diagCharGL_comp χ ι ▸ connectsToLift_comp ι (hres H') hdiag⟩
/-- **Direct-Sum Closure** of `IsPotentiallyDiagonalizable` in stable classes `(C₁, C₂, Csum)`. -/
theorem IsPotentiallyDiagonalizable.directSum {n₁ n₂ : ℕ}
    {C₁ : SubgroupLiftClass H L n₁} {C₂ : SubgroupLiftClass H L n₂}
    {Csum : SubgroupLiftClass H L (n₁ + n₂)}
    (hres₁ : ∀ {H₁ H₂ : Subgroup H} (hle : H₁ ≤ H₂) (R : Type u) [CommRing R] [Algebra L R]
      (τ : H₂ →* GL (Fin n₁) R), C₁ H₂ R τ → C₁ H₁ R (τ.comp (Subgroup.inclusion hle)))
    (hres₂ : ∀ {H₁ H₂ : Subgroup H} (hle : H₁ ≤ H₂) (R : Type u) [CommRing R] [Algebra L R]
      (τ : H₂ →* GL (Fin n₂) R), C₂ H₂ R τ → C₂ H₁ R (τ.comp (Subgroup.inclusion hle)))
    (hL : ∀ (K : Subgroup H) [K.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (ρ : K →* GL (Fin n₁) R) (σ : K →* GL (Fin n₂) L), C₁ K R ρ → C₂ K L σ →
      Csum K R (directSumGLHom ρ ((GeneralLinearGroup.map (algebraMap L R)).comp σ)))
    (hR : ∀ (K : Subgroup H) [K.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (ρ : K →* GL (Fin n₁) L) (σ : K →* GL (Fin n₂) R), C₁ K L ρ → C₂ K R σ →
      Csum K R (directSumGLHom ((GeneralLinearGroup.map (algebraMap L R)).comp ρ) σ))
    {ρ₁ : H →* GL (Fin n₁) L} {ρ₂ : H →* GL (Fin n₂) L}
    (h₁ : IsPotentiallyDiagonalizable C₁ ρ₁) (h₂ : IsPotentiallyDiagonalizable C₂ ρ₂) :
    IsPotentiallyDiagonalizable Csum (directSumGLHom ρ₁ ρ₂) := by
  obtain ⟨H₁, hfin₁, χ₁, hρ₁, hχ₁, hd₁⟩ := h₁; obtain ⟨H₂, hfin₂, χ₂, hρ₂, hχ₂, hd₂⟩ := h₂
  let _ : H₁.FiniteIndex := hfin₁; let _ : H₂.FiniteIndex := hfin₂
  let ι₁ : (H₁ ⊓ H₂ : Subgroup H) →* H₁ := Subgroup.inclusion inf_le_left
  let ι₂ : (H₁ ⊓ H₂ : Subgroup H) →* H₂ := Subgroup.inclusion inf_le_right
  have hρ₁' : C₁ (H₁ ⊓ H₂) L (ρ₁.comp (H₁ ⊓ H₂).subtype) := hres₁ inf_le_left L _ hρ₁
  have hρ₂' : C₂ (H₁ ⊓ H₂) L (ρ₂.comp (H₁ ⊓ H₂).subtype) := hres₂ inf_le_right L _ hρ₂
  have hχ₁' : C₁ (H₁ ⊓ H₂) L (diagCharGL fun i ↦ (χ₁ i).comp ι₁) :=
    diagCharGL_comp χ₁ ι₁ ▸ hres₁ inf_le_left L _ hχ₁
  have hid : ∀ {m} (τ : (H₁ ⊓ H₂ : Subgroup H) →* GL (Fin m) L),
      (GeneralLinearGroup.map (algebraMap L L)).comp τ = τ := fun _ ↦ MonoidHom.ext fun _ ↦ rfl
  have hds : (directSumGLHom ρ₁ ρ₂).comp (H₁ ⊓ H₂).subtype =
      directSumGLHom (ρ₁.comp (H₁ ⊓ H₂).subtype) (ρ₂.comp (H₁ ⊓ H₂).subtype) :=
    MonoidHom.ext fun _ ↦ Units.ext rfl
  exact ⟨H₁ ⊓ H₂, inferInstance, fun k ↦ Sum.elim (fun i ↦ (χ₁ i).comp ι₁)
      (fun j ↦ (χ₂ j).comp ι₂) (finSumFinEquiv.symm k),
    by rw [hds]; simpa only [hid] using hL (H₁ ⊓ H₂) L _ _ hρ₁' hρ₂',
    by rw [← directSumGLHom_diagCharGL]; simpa only [hid] using hL (H₁ ⊓ H₂) L _ _ hχ₁'
         (diagCharGL_comp χ₂ ι₂ ▸ hres₂ inf_le_right L _ hχ₂),
    by rw [hds, ← directSumGLHom_diagCharGL]; exact connectsToLift_directSum
         (fun R _ _ ρ hC ↦ hL (H₁ ⊓ H₂) R ρ _ hC hρ₂')
         (fun R _ _ σ hC ↦ hR (H₁ ⊓ H₂) R _ σ hχ₁' hC)
         (diagCharGL_comp χ₁ ι₁ ▸ connectsToLift_comp ι₁ (hres₁ inf_le_left) hd₁)
         (diagCharGL_comp χ₂ ι₂ ▸ connectsToLift_comp ι₂ (hres₂ inf_le_right) hd₂)⟩
/-- **Character-Twist Closure** of `IsPotentiallyDiagonalizable`. -/
theorem IsPotentiallyDiagonalizable.charTwist {C Ctw : SubgroupLiftClass H L n}
    {ρ : H →* GL (Fin n) L} (hρ : IsPotentiallyDiagonalizable C ρ) (ψ : H →* Lˣ)
    (hC : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H' →* GL (Fin n) R), C H' R τ → Ctw H' R (charTwistGLHom
        ((Units.map (algebraMap L R).toMonoidHom).comp (ψ.comp H'.subtype)) τ)) :
    IsPotentiallyDiagonalizable Ctw (charTwistGLHom ψ ρ) :=
  let ⟨H', hfin, χ, hρ', hχ, hdiag⟩ := hρ; let _ : H'.FiniteIndex := hfin
  have hid : (Units.map (algebraMap L L).toMonoidHom).comp (ψ.comp H'.subtype) =
      ψ.comp H'.subtype := MonoidHom.ext fun _ ↦ Units.ext rfl
  have htw : (charTwistGLHom ψ ρ).comp H'.subtype =
      charTwistGLHom (ψ.comp H'.subtype) (ρ.comp H'.subtype) := MonoidHom.ext fun _ ↦ rfl
  ⟨H', hfin, fun i ↦ ψ.comp H'.subtype * χ i,
    by rw [htw]; simpa only [hid] using hC H' L _ hρ',
    by rw [← charTwistGLHom_diagCharGL]; simpa only [hid] using hC H' L _ hχ,
    by rw [htw, ← charTwistGLHom_diagCharGL]; exact connectsToLift_charTwist _ (hC H') hdiag⟩
/-- **Dual Closure** of `IsPotentiallyDiagonalizable`. -/
theorem IsPotentiallyDiagonalizable.dual {C Cdual : SubgroupLiftClass H L n}
    {ρ : H →* GL (Fin n) L} (hρ : IsPotentiallyDiagonalizable C ρ)
    (hC : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H' →* GL (Fin n) R), C H' R τ → Cdual H' R (dualGLHom τ)) :
    IsPotentiallyDiagonalizable Cdual (dualGLHom ρ) :=
  let ⟨H', hfin, χ, hρ', hχ, hdiag⟩ := hρ; let _ : H'.FiniteIndex := hfin
  have hdu : (dualGLHom ρ).comp H'.subtype = dualGLHom (ρ.comp H'.subtype) :=
    MonoidHom.ext fun _ ↦ rfl
  ⟨H', hfin, fun i ↦ (χ i)⁻¹, hdu ▸ hC H' L _ hρ', dualGLHom_diagCharGL χ ▸ hC H' L _ hχ,
    by rw [hdu, ← dualGLHom_diagCharGL]; exact connectsToLift_dual (hC H') hdiag⟩
/-- **`GL_n(L)`-Conjugation Invariance** of `IsPotentiallyDiagonalizable`. -/
theorem IsPotentiallyDiagonalizable.conjGlRep {C : SubgroupLiftClass H L n}
    (hconj : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (u : GL (Fin n) R) (τ : H' →* GL (Fin n) R),
      C H' R τ → C H' R (GaloisDeformation.conjGlRep u τ))
    (hbase : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H' →* GL (Fin n) L), C H' L τ →
      C H' R ((GeneralLinearGroup.map (algebraMap L R)).comp τ))
    {ρ : H →* GL (Fin n) L} (hρ : IsPotentiallyDiagonalizable C ρ) (g : GL (Fin n) L) :
    IsPotentiallyDiagonalizable C (GaloisDeformation.conjGlRep g ρ) :=
  let ⟨H', hfin, χ, hρ', hχ, hdiag⟩ := hρ; let _ : H'.FiniteIndex := hfin
  have hcj : (GaloisDeformation.conjGlRep g ρ).comp H'.subtype =
      GaloisDeformation.conjGlRep g (ρ.comp H'.subtype) := MonoidHom.ext fun _ ↦ rfl
  ⟨H', hfin, χ, hcj ▸ hconj H' L g _ hρ', hχ, hcj ▸
    ((equivalence_connectsToLift (C H')).symm
      (.single (sameComponentInClass_conjGlRep_self (hconj H') (hbase H') hρ' g))).trans hdiag⟩
/-- Lifting-ring class of `GL_n`-lifts whose every `L`-specialization is semisimple. -/
@[expose] def semisimpleLiftClass : SubgroupLiftClass H L n :=
  fun _ _ _ _ ρ ↦ ∀ φ : _ →ₐ[L] L,
    (matrixToLinRep ((GeneralLinearGroup.map φ.toRingHom).comp ρ)).IsSemisimpleRepresentation
/-- Every diagonal character representation `diagCharGL χ` is semisimple. -/
theorem isSemisimpleRepresentation_diagCharGL (χ : Fin n → (H →* Lˣ)) :
    (matrixToLinRep (diagCharGL χ)).IsSemisimpleRepresentation := by
  classical
  let S : Finset (Fin n) → Subrepresentation (matrixToLinRep (diagCharGL χ)) := fun I ↦
    ⟨⟨⟨⟨{v | ∀ j ∉ I, v j = 0}, fun ha hb j hj ↦ by simp [ha j hj, hb j hj]⟩, fun _ _ ↦ rfl⟩,
        fun _ _ ha j hj ↦ by simp [ha j hj]⟩, fun σ v hv j hj ↦ by
      change (Matrix.diagonal (fun i ↦ (χ i σ).val) *ᵥ v) j = 0
      rw [Matrix.mulVec_diagonal, hv j hj, mul_zero]⟩
  refine ⟨fun W ↦ ?_⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun I ↦ W ⊓ S I = ⊥)
    Finset.card ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subrepresentation.ext <|
      le_antisymm (fun v ⟨_, hv⟩ ↦ funext fun j ↦ hv j (Finset.notMem_empty j)) bot_le⟩⟩
  have hdisj : W ⊓ S I = ⊥ := (Finset.mem_filter.mp hI).2
  refine ⟨S I, disjoint_iff.mpr hdisj, codisjoint_iff.mpr (top_le_iff.mp fun v _ ↦ ?_)⟩
  rw [← (Pi.basisFun L (Fin n)).sum_repr v]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  rw [Pi.basisFun_apply]
  by_cases hk : k ∈ I
  · exact Submodule.mem_sup_right fun j hj ↦ Pi.single_eq_of_ne (by rintro rfl; exact hj hk) _
  · obtain ⟨u, hu, hu0⟩ : ∃ u ∈ (W ⊓ S (insert k I)).toSubmodule, u ≠ 0 := by
      by_contra h; push Not at h
      exact not_le.mpr (by rw [Finset.card_insert_of_notMem hk]; omega : I.card < (insert k I).card)
        (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Subrepresentation.ext ((Submodule.eq_bot_iff _).mpr h)⟩))
    have hbot : (W ⊓ S I).toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hdisj
    have huk : u k ≠ 0 := fun h0 ↦ hu0 <| (Submodule.mem_bot L).mp <| hbot ▸ (⟨hu.1, fun j hj ↦ by
      rcases eq_or_ne j k with rfl | hjk <;> [exact h0; exact hu.2 j (by simp [hj, hjk])]⟩ :
      u ∈ (W ⊓ S I).toSubmodule)
    exact (show Pi.single k (1 : L) = (u k)⁻¹ • u + (-(u k)⁻¹) • Function.update u k 0 by
      ext j; rcases eq_or_ne j k with rfl | hjk <;> simp [*]) ▸
      Submodule.add_mem _ (Submodule.mem_sup_left (W.toSubmodule.smul_mem _ hu.1))
        (Submodule.mem_sup_right ((S I).toSubmodule.smul_mem _ fun j hj ↦ by
          rcases eq_or_ne j k with rfl | hjk <;> [simp; simp [hjk, hu.2 j (by simp [hj, hjk])]]))
end GroupPotDiag
section PolarizedComponentConnectedness
variable {G : Type*} [Group G] {L : Type u} [Field L] {n : ℕ}
/-- Single irreducible-component step connecting `r₁, r₂ : G →* CHTGroup (Fin n) L` inside `C`. -/
@[expose] def SameComponentPolarizedInClass (C : PolarizedLiftClass G L n)
    (r₁ r₂ : G →* CHTGroup (Fin n) L) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : Algebra L R) (r : G →* CHTGroup (Fin n) R)
    (φ₁ φ₂ : R →ₐ[L] L),
    C R r ∧ SameIrredComponent φ₁.toRingHom φ₂.toRingHom ∧
      (CHTGroup.map φ₁.toRingHom).comp r = r₁ ∧ (CHTGroup.map φ₂.toRingHom).comp r = r₂
/-- Polarized component-chain connectedness `r₁ ~ r₂` inside `C`. -/
@[expose] def ConnectsToPolarizedLift (C : PolarizedLiftClass G L n)
    (r₁ r₂ : G →* CHTGroup (Fin n) L) : Prop :=
  Relation.ReflTransGen (SameComponentPolarizedInClass C) r₁ r₂
/-- `ConnectsToPolarizedLift C` is an equivalence relation on `G →* CHTGroup (Fin n) L`. -/
theorem equivalence_connectsToPolarizedLift (C : PolarizedLiftClass G L n) :
    Equivalence (ConnectsToPolarizedLift C) :=
  ⟨fun _ ↦ .refl, reflTransGen_symm fun ⟨R, _, _, r, φ₁, φ₂, hC, hcomp, h₁, h₂⟩ ↦
    ⟨R, inferInstance, inferInstance, r, φ₂, φ₁, hC, sameIrredComponent_symm hcomp, h₂, h₁⟩,
   Relation.ReflTransGen.trans⟩
/-- Fixed-even-subgroup, fixed-multiplier polarized class on `L`-algebras. -/
@[expose] def fixedMultPolarizedClass (H : Subgroup G) (μ : G →* Lˣ) : PolarizedLiftClass G L n :=
  fun R _ _ r ↦ IsCHTExtension H r ∧
    ∀ g : G, CHTGroup.multiplier (r g) = Units.map (algebraMap L R).toMonoidHom (μ g)
private lemma isCHTExtension_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {H : Subgroup G} {r : G →* CHTGroup (Fin n) R} (hr : IsCHTExtension H r) :
    IsCHTExtension H ((CHTGroup.map φ).comp r) := Subgroup.ext fun _ ↦
  (mem_evenSubgroup_iff (r₀ := (CHTGroup.map φ).comp r)).trans <| by
    rw [MonoidHom.comp_apply, CHTGroup.map_parity]
    exact (mem_evenSubgroup_iff (r₀ := r)).symm.trans (by rw [show evenSubgroup r = H from hr])
private lemma isCHTExtension_comp_subtype {R : Type*} [CommRing R] {H G' : Subgroup G}
    {r : G →* CHTGroup (Fin n) R} (hr : IsCHTExtension H r) :
    IsCHTExtension (H.subgroupOf G') (r.comp G'.subtype) := Subgroup.ext fun _ ↦
  (mem_evenSubgroup_iff (r₀ := r.comp G'.subtype)).trans <|
    (mem_evenSubgroup_iff (r₀ := r)).symm.trans (by rw [show evenSubgroup r = H from hr]; rfl)
/-- Endpoints of a step in `fixedMultPolarizedClass H μ` share `IsCHTExtension H` and `μ`. -/
theorem fixedMultPolarizedClass_endpoints {H : Subgroup G} {μ : G →* Lˣ}
    {r₁ r₂ : G →* CHTGroup (Fin n) L}
    (h : SameComponentPolarizedInClass (fixedMultPolarizedClass H μ) r₁ r₂) :
    IsCHTExtension H r₁ ∧ IsCHTExtension H r₂ ∧
      CHTGroup.multiplier.comp r₁ = μ ∧ CHTGroup.multiplier.comp r₂ = μ :=
  let ⟨R, _, _, r, φ₁, φ₂, ⟨hr_even, hr_mult⟩, _, h₁, h₂⟩ := h
  have hmu : ∀ φ : R →ₐ[L] L, CHTGroup.multiplier.comp ((CHTGroup.map φ.toRingHom).comp r) = μ :=
    fun φ ↦ MonoidHom.ext fun γ ↦ Units.ext <| by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, CHTGroup.multiplier_map, hr_mult γ]
      exact φ.commutes (μ γ : L)
  ⟨h₁ ▸ isCHTExtension_map _ hr_even, h₂ ▸ isCHTExtension_map _ hr_even, h₁ ▸ hmu φ₁, h₂ ▸ hmu φ₂⟩
/-- Conjugating `r` by `g : GL (Fin n) L` connects `r` to `conjCHTByGL g r` at fixed multiplier. -/
theorem connectsToPolarizedLift_conjCHTByGL_fixedMult {H : Subgroup G} {μ : G →* Lˣ}
    {r : G →* CHTGroup (Fin n) L} (hr : IsCHTExtension H r)
    (hμ : ∀ g : G, CHTGroup.multiplier (r g) = μ g) (g : GL (Fin n) L) :
    ConnectsToPolarizedLift (fixedMultPolarizedClass H μ) r (conjCHTByGL g r) := by
  obtain ⟨R, _, _, _, U, φ₀, φ₁, hU₀, hU₁⟩ := exists_domain_algHom_connecting_one_and_gl g
  let rR := conjCHTByGL U ((CHTGroup.map (algebraMap L R)).comp r)
  have hspec : ∀ (φ : R →ₐ[L] L) h, GeneralLinearGroup.map φ.toRingHom U = h →
      (CHTGroup.map φ.toRingHom).comp rR = conjCHTByGL h r := fun φ h hU ↦ MonoidHom.ext fun γ ↦ by
    change CHTGroup.map φ.toRingHom (CHTGroup.ofGL U * CHTGroup.map (algebraMap L R) (r γ) *
      (CHTGroup.ofGL U)⁻¹) = CHTGroup.ofGL h * r γ * (CHTGroup.ofGL h)⁻¹
    rw [map_mul, map_mul, map_inv, CHTGroup.map_ofGL, hU, ← MonoidHom.comp_apply (CHTGroup.map _),
      ← CHTGroup.map_comp, show φ.toRingHom.comp (algebraMap L R) = .id L from
        RingHom.ext φ.commutes, CHTGroup.map_id, MonoidHom.id_apply]
  exact .single ⟨R, inferInstance, inferInstance, rR, φ₀, φ₁,
    ⟨by change evenSubgroup rR = H; rw [conjCHTByGL_evenSubgroup]; exact isCHTExtension_map _ hr,
     fun γ ↦ by rw [conjCHTByGL_multiplier, MonoidHom.comp_apply, CHTGroup.multiplier_map, hμ γ]⟩,
    sameIrredComponent_of_isDomain φ₀.toRingHom φ₁.toRingHom,
    (hspec φ₀ 1 hU₀).trans (MonoidHom.ext fun γ ↦ by
      change CHTGroup.ofGL 1 * r γ * (CHTGroup.ofGL 1)⁻¹ = r γ; simp), hspec φ₁ g hU₁⟩
/-- Restriction of a polarized component chain along `ι : G' →* G`. -/
theorem connectsToPolarizedLift_comp {G' : Type*} [Group G'] {C : PolarizedLiftClass G L n}
    {C' : PolarizedLiftClass G' L n} (ι : G' →* G)
    (hC : ∀ (R : Type u) [CommRing R] [Algebra L R] (r : G →* CHTGroup (Fin n) R),
      C R r → C' R (r.comp ι))
    {r₁ r₂ : G →* CHTGroup (Fin n) L} (h : ConnectsToPolarizedLift C r₁ r₂) :
    ConnectsToPolarizedLift C' (r₁.comp ι) (r₂.comp ι) :=
  h.rec .refl fun _ ⟨R, _, _, r, φ₁, φ₂, hr, hcomp, h₁, h₂⟩ ih ↦
    ih.tail ⟨R, inferInstance, inferInstance, r.comp ι, φ₁, φ₂, hC R r hr, hcomp,
      by rw [← MonoidHom.comp_assoc, h₁], by rw [← MonoidHom.comp_assoc, h₂]⟩
/-- `GL_n`-lift class on `H` extending to a polarized lift in `fixedMultPolarizedClass H μ`. -/
@[expose] def evenPolarizedLiftClass (H : Subgroup G) (μ : G →* Lˣ) : LiftRepClass H L n :=
  fun R _ _ ρ ↦ ∃ (r : G →* CHTGroup (Fin n) R) (hr : fixedMultPolarizedClass H μ R r),
    restrictEvenGLHom r (fun σ ↦
      mem_evenSubgroup_iff.mp ((show evenSubgroup r = H from hr.1).symm ▸ σ.2)) = ρ
/-- Subgroup-indexed `GL_n`-lift class on `H` extending to `fixedMultPolarizedClass` on `G'`. -/
@[expose] def evenPolarizedSubgroupClass (H : Subgroup G) (μ : G →* Lˣ) :
    SubgroupLiftClass H L n :=
  fun K R _ _ ρ ↦ ∃ (G' : Subgroup G) (hK : G'.subgroupOf H = K) (r : G' →* CHTGroup (Fin n) R),
    fixedMultPolarizedClass (H.subgroupOf G') (μ.comp G'.subtype) R r ∧
      ∀ x : K, (r ⟨x.1.1, show x.1 ∈ G'.subgroupOf H from hK.symm ▸ x.2⟩).mat = ρ x
/-- Forgetting odd elements maps a polarized chain to a chain in `evenPolarizedLiftClass H μ`. -/
theorem connectsToLift_even_of_connectsToPolarizedLift {H : Subgroup G} {μ : G →* Lˣ}
    {r₁ r₂ : G →* CHTGroup (Fin n) L} (hpar₁ : ∀ σ : H, (r₁ σ.1).parity = false)
    (hpar₂ : ∀ σ : H, (r₂ σ.1).parity = false)
    (h : ConnectsToPolarizedLift (fixedMultPolarizedClass H μ) r₁ r₂) :
    ConnectsToLift (evenPolarizedLiftClass H μ)
      (restrictEvenGLHom r₁ hpar₁) (restrictEvenGLHom r₂ hpar₂) :=
  h.rec (motive := fun y _ ↦ ∀ hy, ConnectsToLift (evenPolarizedLiftClass H μ)
      (restrictEvenGLHom r₁ hpar₁) (restrictEvenGLHom y hy))
    (fun _ ↦ .refl) (fun _ ⟨R, _, _, r, φ₁, φ₂, hr, hcomp, h₁, h₂⟩ ih _ ↦
      have hparR : ∀ σ : H, (r σ.1).parity = false := fun σ ↦
        mem_evenSubgroup_iff.mp ((show evenSubgroup r = H from hr.1).symm ▸ σ.2)
      (ih fun σ ↦ by rw [← h₁]; exact hparR σ).tail
        ⟨R, inferInstance, inferInstance, restrictEvenGLHom r hparR, φ₁, φ₂, ⟨r, hr, rfl⟩, hcomp,
         MonoidHom.ext fun σ ↦ congrArg CHTGroup.mat (DFunLike.congr_fun h₁ σ.1),
         MonoidHom.ext fun σ ↦ congrArg CHTGroup.mat (DFunLike.congr_fun h₂ σ.1)⟩) hpar₂
/-- **Artinian Polarized Framed-Lift Bridge**: `SameIrredComponent` specializations connect in
`fixedMultPolarizedClass` and share multiplier `χ`. -/
theorem polarizedFramedLift_multiplier_eq_of_sameIrredComponent
    {k : Type u} [Field k] [Algebra L k] {r₀ : G →* CHTGroup (Fin n) k}
    {χ : G →* Lˣ} {A : ArtinLocalAlg L k} (r : PolarizedFramedLift r₀ χ A)
    (φ₁ φ₂ : A.obj.left →ₐ[L] L) (hcomp : SameIrredComponent φ₁.toRingHom φ₂.toRingHom) :
    SameComponentPolarizedInClass (fixedMultPolarizedClass (evenSubgroup r₀) χ)
        ((CHTGroup.map φ₁.toRingHom).comp r.hom) ((CHTGroup.map φ₂.toRingHom).comp r.hom) ∧
      CHTGroup.multiplier.comp ((CHTGroup.map φ₁.toRingHom).comp r.hom) = χ ∧
      CHTGroup.multiplier.comp ((CHTGroup.map φ₁.toRingHom).comp r.hom) =
        CHTGroup.multiplier.comp ((CHTGroup.map φ₂.toRingHom).comp r.hom) :=
  have hev : IsCHTExtension (evenSubgroup r₀) r.hom := by
    change evenSubgroup r.hom = evenSubgroup r₀; ext γ
    rw [mem_evenSubgroup_iff, mem_evenSubgroup_iff, r.parity_hom_apply]
  have hμ : ∀ φ : A.obj.left →ₐ[L] L,
      CHTGroup.multiplier.comp ((CHTGroup.map φ.toRingHom).comp r.hom) = χ := fun φ ↦
    MonoidHom.ext fun γ ↦ Units.ext <| by
      simp only [MonoidHom.comp_apply, CHTGroup.multiplier_map, r.multiplier_map γ, Units.coe_map]
      exact φ.commutes (χ γ : L)
  ⟨⟨A.obj.left, inferInstance, inferInstance, r.hom, φ₁, φ₂, ⟨hev, r.multiplier_map⟩,
    hcomp, rfl, rfl⟩, hμ φ₁, (hμ φ₁).trans (hμ φ₂).symm⟩
/-- For index-$2$ `H ≤ G` and `G' ≤ G` containing `c ∉ H`, `H.subgroupOf G'` has index `2`. -/
theorem index_subgroupOf_eq_two_of_notMem {H G' : Subgroup G} (hH : H.index = 2) {c : G}
    (hc : c ∉ H) (hcG' : c ∈ G') : (H.subgroupOf G').index = 2 := by
  let f : G' ⧸ H.subgroupOf G' → G ⧸ H := Quotient.lift (fun g : G' ↦ QuotientGroup.mk g.1)
    (fun _ _ h ↦ QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := H.subgroupOf G')).mp h))
  have hbij : Function.Bijective f := ⟨fun x y hxy ↦ by
      obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective y
      exact QuotientGroup.eq.mpr ((QuotientGroup.eq (s := H)).mp hxy), fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rcases indexTwo_mem_or_mul_inv_mem hH hc g with hg | hgc
      · exact ⟨QuotientGroup.mk 1, QuotientGroup.eq.mpr (by simpa using hg)⟩
      · exact ⟨QuotientGroup.mk ⟨c, hcG'⟩, QuotientGroup.eq.mpr (by
          simpa [mul_assoc] using (indexTwo_normal hH).conj_mem _ hgc c⁻¹)⟩⟩
  rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective f hbij),
    ← Subgroup.index_eq_card, hH]
/-- **Potential Polarized Diagonalizability**: connects on finite-index `G' ∋ c` to diagonal. -/
@[expose] def IsPotentiallyPolarizedDiagonalizable (H : Subgroup G) (hH : H.index = 2) {c : G}
    (hc : c ∉ H) (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) : Prop :=
  ∃ (G' : Subgroup G) (hcG' : c ∈ G'), G'.FiniteIndex ∧
    let H' := H.subgroupOf G'
    let hH' := index_subgroupOf_eq_two_of_notMem hH hc hcG'
    ∃ (ε : Lˣ) (π : Equiv.Perm (Fin n)) (s : Fin n → Lˣ) (χ : Fin n → (H' →* Lˣ))
      (hpair : IsPairedDiagChars H' hH' ⟨c, hcG'⟩ (ν.comp G'.subtype) ε π s χ),
      ConnectsToPolarizedLift
        (fixedMultPolarizedClass H' (CHTGroup.multiplier.comp (r.comp G'.subtype)))
        (r.comp G'.subtype)
        (diagPolarizedCHTHom hH' (show (⟨c, hcG'⟩ : G') ∉ H' from hc)
          (ν.comp G'.subtype) ε π s χ hpair)
/-- Every `diagPolarizedCHTHom` is potentially polarized diagonalizable. -/
theorem isPotentiallyPolarizedDiagonalizable_diagPolarizedCHTHom {H : Subgroup G} (hH : H.index = 2)
    {c : G} (hc : c ∉ H) (ν : G →* Lˣ) (ε : Lˣ) (π : Equiv.Perm (Fin n)) (s : Fin n → Lˣ)
    (χ : Fin n → (H →* Lˣ)) (hpair : IsPairedDiagChars H hH c ν ε π s χ) :
    IsPotentiallyPolarizedDiagonalizable H hH hc ν
      (diagPolarizedCHTHom hH hc ν ε π s χ hpair) := by
  let eH : H.subgroupOf (⊤ : Subgroup G) ≃* H :=
    ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, trivial⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let hH' := index_subgroupOf_eq_two_of_notMem hH hc (Subgroup.mem_top c)
  have hpair' : IsPairedDiagChars (H.subgroupOf (⊤ : Subgroup G)) hH' ⟨c, Subgroup.mem_top c⟩
      (ν.comp (⊤ : Subgroup G).subtype) ε π s (fun i ↦ (χ i).comp eH.toMonoidHom) :=
    ⟨hpair.1, hpair.2.1, fun i σ ↦ hpair.2.2.1 i (eH σ), hpair.2.2.2⟩
  refine ⟨⊤, Subgroup.mem_top c, inferInstance, ε, π, s, _, hpair', ?_⟩
  suffices h : (diagPolarizedCHTHom hH hc ν ε π s χ hpair).comp (⊤ : Subgroup G).subtype =
      diagPolarizedCHTHom hH' (show (⟨c, Subgroup.mem_top c⟩ : (⊤ : Subgroup G)) ∉ H.subgroupOf ⊤
        from hc) (ν.comp (⊤ : Subgroup G).subtype) ε π s _ hpair' by rw [h]; exact .refl
  refine MonoidHom.ext fun g ↦ ?_; by_cases hg : g.1 ∈ H
  · exact (diagPolarizedCHTHom_of_mem _ _ _ _ _ _ _ hpair ⟨g.1, hg⟩).trans
      (diagPolarizedCHTHom_of_mem _ _ _ _ _ _ _ hpair' ⟨g, hg⟩).symm
  · have hg' := (indexTwo_mem_or_mul_inv_mem hH hc g.1).resolve_left hg
    rw [show g = ⟨g.1 * c⁻¹, trivial⟩ * ⟨c, Subgroup.mem_top c⟩ from Subtype.ext (by simp),
      map_mul, map_mul]
    exact congrArg₂ (· * ·) ((diagPolarizedCHTHom_of_mem _ _ _ _ _ _ _ hpair ⟨_, hg'⟩).trans
        (diagPolarizedCHTHom_of_mem _ _ _ _ _ _ _ hpair' ⟨⟨_, trivial⟩, hg'⟩).symm)
      ((diagPolarizedCHTHom_c _ _ _ _ _ _ _ hpair).trans
        (diagPolarizedCHTHom_c _ _ _ _ _ _ _ hpair').symm)
private def subgroupOfSwapEquiv (H G' : Subgroup G) : G'.subgroupOf H ≃* H.subgroupOf G' :=
  ⟨⟨fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
   fun _ _ ↦ rfl⟩
/-- Potentially polarized diagonalizable lifts restrict to `evenPolarizedSubgroupClass` on `H`. -/
theorem IsPotentiallyPolarizedDiagonalizable.to_even_isPotentiallyDiagonalizable {H : Subgroup G}
    (hH : H.index = 2) {c : G} (hc : c ∉ H) {ν : G →* Lˣ} {r : G →* CHTGroup (Fin n) L}
    (hr : IsCHTExtension H r) (hpot : IsPotentiallyPolarizedDiagonalizable H hH hc ν r) :
    IsPotentiallyDiagonalizable (evenPolarizedSubgroupClass H (CHTGroup.multiplier.comp r))
      (restrictEvenGLHom r fun σ ↦ ((isCHTExtension_iff hH hc r).mp hr).1 σ.1 σ.2) := by
  obtain ⟨G', hcG', hfinG', ε, π, s, χ, hpair, hconn⟩ := hpot; let _ : G'.FiniteIndex := hfinG'
  let rdiag := diagPolarizedCHTHom (index_subgroupOf_eq_two_of_notMem hH hc hcG')
    (show (⟨c, hcG'⟩ : G') ∉ H.subgroupOf G' from hc) (ν.comp G'.subtype) ε π s χ hpair
  have hpar₂ : ∀ σ : H.subgroupOf G', (rdiag σ.1).parity = false :=
    fun σ ↦ by rw [diagPolarizedCHTHom_of_mem]; rfl
  have hdiag_mult : CHTGroup.multiplier.comp rdiag = (CHTGroup.multiplier.comp r).comp G'.subtype :=
    hconn.rec (motive := fun y _ ↦ CHTGroup.multiplier.comp y = _) rfl
      fun _ hstep _ ↦ (fixedMultPolarizedClass_endpoints hstep).2.2.2
  have heven := connectsToLift_even_of_connectsToPolarizedLift
    (fun σ ↦ ((isCHTExtension_iff hH hc r).mp hr).1 σ.1.1 σ.2) hpar₂ hconn
  rw [show restrictEvenGLHom rdiag hpar₂ = diagCharGL χ from MonoidHom.ext fun σ ↦ by
    change (rdiag σ.1).mat = _; rw [diagPolarizedCHTHom_of_mem]; rfl] at heven
  exact ⟨G'.subgroupOf H, inferInstance, fun i ↦ (χ i).comp (subgroupOfSwapEquiv H G').toMonoidHom,
    ⟨G', rfl, r.comp G'.subtype, ⟨isCHTExtension_comp_subtype hr, fun _ ↦ Units.ext rfl⟩,
      fun _ ↦ rfl⟩,
    ⟨G', rfl, rdiag, ⟨diagPolarizedCHTHom_evenSubgroup .., fun γ ↦
      (DFunLike.congr_fun hdiag_mult γ).trans (Units.ext rfl)⟩, fun x ↦
        congrArg CHTGroup.mat (diagPolarizedCHTHom_of_mem _ _ _ _ _ _ _ hpair
          (subgroupOfSwapEquiv H G' x))⟩,
    diagCharGL_comp χ (subgroupOfSwapEquiv H G').toMonoidHom ▸
      connectsToLift_comp (subgroupOfSwapEquiv H G').toMonoidHom
        (fun R _ _ τ ⟨t, ht, hτ⟩ ↦ ⟨G', rfl, t, ht, fun x ↦ by rw [← hτ]; rfl⟩) heven⟩
end PolarizedComponentConnectedness
/-! ### 3. Adequacy and Big-Image Preservation Across Solvable CM Base Change -/
section DisjointnessFromKernel
variable {H M : Type*} [Group H] [Group M]
/-- Linear disjointness of `H' ≤ H` from the splitting field of `ρ : H →* M`. -/
@[expose] def IsDisjointFromKer (H' : Subgroup H) (ρ : H →* M) : Prop :=
  ∀ h : H, ∃ h' : H', ρ h'.1 = ρ h
/-- Exact group-theoretic characterization: `IsDisjointFromKer H' ρ ↔ H' ⊔ ρ.ker = ⊤`. -/
theorem isDisjointFromKer_iff_sup_ker_eq_top (H' : Subgroup H) (ρ : H →* M) :
    IsDisjointFromKer H' ρ ↔ H' ⊔ ρ.ker = ⊤ :=
  ⟨fun h ↦ eq_top_iff.mpr fun g _ ↦ let ⟨⟨h', hh'⟩, hEq⟩ := h g
    (show g = h' * (h'⁻¹ * g) by group) ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left hh')
      (Subgroup.mem_sup_right (by rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel])),
   fun htop g ↦ by
    have hg : g ∈ ((H' ⊔ ρ.ker : Subgroup H) : Set H) := htop.symm ▸ Subgroup.mem_top g
    rw [Subgroup.mul_normal H' ρ.ker] at hg; rcases hg with ⟨h', hh', k, hk, rfl⟩
    exact ⟨⟨h', hh'⟩, by rw [map_mul, MonoidHom.mem_ker.mp hk, mul_one]⟩⟩
/-- Equivalent image-equality characterization: `(ρ.comp H'.subtype).range = ρ.range`. -/
theorem isDisjointFromKer_iff_range_comp_eq (H' : Subgroup H) (ρ : H →* M) :
    IsDisjointFromKer H' ρ ↔ (ρ.comp H'.subtype).range = ρ.range :=
  ⟨fun h ↦ le_antisymm (fun _ ⟨x, hx⟩ ↦ ⟨x.1, hx⟩) (fun _ ⟨g, hg⟩ ↦ let ⟨h', hEq⟩ := h g
     ⟨h', hEq.trans hg⟩), fun h g ↦ (h.symm ▸ ⟨g, rfl⟩ : ρ g ∈ (ρ.comp H'.subtype).range)⟩
/-- Transitivity of `IsDisjointFromKer` across solvable towers `H'' ≤ H' ≤ H`. -/
theorem isDisjointFromKer_tower {H' : Subgroup H} {H'' : Subgroup H'} {ρ : H →* M}
    (h₁ : IsDisjointFromKer H' ρ) (h₂ : IsDisjointFromKer H'' (ρ.comp H'.subtype)) :
    IsDisjointFromKer (H''.map H'.subtype) ρ := fun g ↦
  let ⟨h', hh'⟩ := h₁ g; let ⟨h'', hh''⟩ := h₂ h'
  ⟨⟨h''.1.1, ⟨h''.1, h''.2, rfl⟩⟩, hh''.trans hh'⟩
/-- Galois-theoretic specialization to `SolvableBaseChange.galoisFixingSubgroup E'`. -/
theorem isDisjointFromKer_galoisFixingSubgroup_iff {E : Type*} [Field E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E))
    (ρ : Field.absoluteGaloisGroup E →* M) :
    IsDisjointFromKer (galoisFixingSubgroup E') ρ ↔ galoisFixingSubgroup E' ⊔ ρ.ker = ⊤ :=
  isDisjointFromKer_iff_sup_ker_eq_top (galoisFixingSubgroup E') ρ
end DisjointnessFromKernel
section ResidualAdequacyAndSchlessinger
variable {H k : Type*} [Group H] [Field k] {n : ℕ}
/-- `HasScalarCentralizer` is preserved under disjoint restriction. -/
theorem hasScalarCentralizer_restrict_of_isDisjointFromKer {H' : Subgroup H}
    {ρ : H →* GL (Fin n) k} (hdisj : IsDisjointFromKer H' ρ) (hscal : HasScalarCentralizer ρ) :
    HasScalarCentralizer (ρ.comp H'.subtype) :=
  hasScalarCentralizer_iff.mpr fun X hX ↦ hasScalarCentralizer_iff.mp hscal X fun h ↦
    let ⟨h', hh'⟩ := hdisj h; by simpa [hh'] using hX h'
/-- `ThorneAdequacy.IsIrreducibleMatrixRep` is preserved under disjoint restriction. -/
theorem isIrreducibleMatrixRep_restrict_of_isDisjointFromKer {H' : Subgroup H}
    {ρ : H →* GL (Fin n) k} (hdisj : IsDisjointFromKer H' ρ) (hirr : IsIrreducibleMatrixRep ρ) :
    IsIrreducibleMatrixRep (ρ.comp H'.subtype) :=
  isIrreducibleMatrixRep_iff.mpr ⟨(isIrreducibleMatrixRep_iff.mp hirr).1, fun W hW ↦
    (isIrreducibleMatrixRep_iff.mp hirr).2 W fun h v hv ↦
      let ⟨h', hh'⟩ := hdisj h; by simpa [hh'] using hW h' v hv⟩
/-- Both `semisimpleSpan` and `semisimpleImages` are invariant under disjoint restriction. -/
theorem semisimpleSpan_and_images_restrict_of_isDisjointFromKer {H' : Subgroup H}
    {ρ : H →* GL (Fin n) k} (hdisj : IsDisjointFromKer H' ρ) :
    semisimpleSpan (ρ.comp H'.subtype) = semisimpleSpan ρ ∧
      semisimpleImages (ρ.comp H'.subtype) = semisimpleImages ρ := by
  refine ⟨congrArg (Submodule.span k) ?_, ?_⟩ <;> exact Set.ext fun _ ↦
    ⟨fun ⟨h', hss, hM⟩ ↦ ⟨h'.1, hss, hM⟩, fun ⟨h, hss, hM⟩ ↦
      let ⟨h', hh'⟩ := hdisj h; ⟨h', by simpa [hh'] using hss, by simpa [hh'] using hM⟩⟩
/-- **Thorne Image-Group Adequacy Preservation (Thorne 2012, Def. 2.3 / BLGGT §2.1)**. -/
theorem adequacy_range_restrict_iff_of_isDisjointFromKer {H' : Subgroup H} {ρ : H →* GL (Fin n) k}
    (hdisj : IsDisjointFromKer H' ρ) :
    (IsAdequateRep (ρ.comp H'.subtype).range.subtype ↔ IsAdequateRep ρ.range.subtype) ∧
      (IsThorneAdequate (ρ.comp H'.subtype).range.subtype ↔ IsThorneAdequate ρ.range.subtype) := by
  rw [(isDisjointFromKer_iff_range_comp_eq H' ρ).mp hdisj]; exact ⟨Iff.rfl, Iff.rfl⟩
/-- **Group-Level Thorne Adequacy Preservation** for finite groups of order invertible in `k`. -/
theorem isAdequateRep_restrict_of_coprime_card_of_isDisjointFromKer [Fintype H] [Nonempty (Fin n)]
    {H' : Subgroup H} {ρ : H →* GL (Fin n) k} (hcard : IsUnit (Fintype.card H : k))
    (hdisj : IsDisjointFromKer H' ρ) (hadq : IsAdequateRep ρ) :
    IsAdequateRep (ρ.comp H'.subtype) ∧ IsThorneAdequate (ρ.comp H'.subtype) := by
  let _ := Fintype.ofFinite H'
  obtain ⟨m, hm⟩ : Fintype.card H' ∣ Fintype.card H := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H'
  have hcard' : IsUnit (Fintype.card H' : k) := isUnit_of_mul_isUnit_left
    ((show (Fintype.card H' : k) * (m : k) = _ by rw [← Nat.cast_mul, ← hm]).symm ▸ hcard)
  have hspan : semisimpleSpan (ρ.comp H'.subtype) = ⊤ :=
    (semisimpleSpan_and_images_restrict_of_isDisjointFromKer hdisj).1.trans
      hadq.semisimple_span_eq_top
  exact ⟨isAdequateRep_of_coprime_card_and_semisimple_span hcard' hspan,
    isThorneAdequate_of_unit_card_and_span hcard'.unit (IsUnit.unit_spec hcard') (by
      rw [eq_top_iff, ← hspan]; exact Submodule.span_mono fun _ ⟨h', _, hM⟩ ↦ ⟨h', hM.symm⟩)⟩
/-- **Schlessinger `(H_1)`, `(H_2)`, `(H_4)` Preservation** on `closedDeformationSubfunctor`. -/
theorem satisfiesH1_H2_H4_closedDeformationSubfunctor_restrict_of_isDisjointFromKer
    {Λ : Type*} [CommRing Λ] [Algebra Λ k] {H' : Subgroup H} {ρ₀ : H →* GL (Fin n) k}
    (hdisj : IsDisjointFromKer H' ρ₀) (hscal : HasScalarCentralizer ρ₀)
    {P : ∀ (A : ArtinLocalAlg Λ k), (H' →* GL (Fin n) A.obj.left) → Prop}
    (hP : IsClosedRepClass (Λ := Λ) (ρ₀.comp H'.subtype) P) :
    SatisfiesH1 (closedDeformationSubfunctor (ρ₀.comp H'.subtype) P hP).toFunctor ∧
      SatisfiesH2 (closedDeformationSubfunctor (ρ₀.comp H'.subtype) P hP).toFunctor ∧
      SatisfiesH4 (closedDeformationSubfunctor (ρ₀.comp H'.subtype) P hP).toFunctor :=
  ⟨satisfiesH1_closedDeformationSubfunctor _ _ hP, satisfiesH2_closedDeformationSubfunctor _ _ hP,
   satisfiesH4_closedDeformationSubfunctor_of_hasScalarCentralizer _ _
     (hasScalarCentralizer_restrict_of_isDisjointFromKer hdisj hscal) hP⟩
end ResidualAdequacyAndSchlessinger
/-- **Taylor--Wiles Big-Image Preservation** across any disjoint restriction `G'_cyc ≤ G_cyc`. -/
theorem hasTaylorWilesBigImage_restrict_of_isDisjointFromKer {G : Type*} [Group G] {k : Type u}
    [Field k] {p : ℕ} {G_cyc G'_cyc : Subgroup G} (hle : G'_cyc ≤ G_cyc) {ρ : G →* GL (Fin 2) k}
    (hdisj : IsDisjointFromKer (G'_cyc.subgroupOf G_cyc) (ρ.comp G_cyc.subtype))
    (hbig : GeneralLinearGroup.HasTaylorWilesBigImage p G_cyc ρ) :
    GeneralLinearGroup.HasTaylorWilesBigImage p G'_cyc ρ := by
  rw [GeneralLinearGroup.hasTaylorWilesBigImage_iff] at hbig ⊢
  refine ⟨GeneralLinearGroup.isAbsIrreducibleOnSubgroup_iff.mpr fun k' _ _ W hW hinv ↦
      (GeneralLinearGroup.isAbsIrreducibleOnSubgroup_iff.mp hbig.1) k' W hW fun h hh v hv ↦
        let ⟨h', hh'⟩ := hdisj ⟨h, hh⟩; (show ρ h'.1.1 = ρ h from hh') ▸ hinv h'.1.1 h'.2 v hv,
    fun hp ⟨e⟩ hker ↦ ?_⟩
  let f : G'_cyc →* G_cyc ⧸ GeneralLinearGroup.projectiveKer (ρ.comp G_cyc.subtype) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion hle)
  have hf_surj : Function.Surjective f := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨h', hh'⟩ := hdisj g
    refine ⟨⟨h'.1.1, h'.2⟩, QuotientGroup.eq.mpr ?_⟩
    change GeneralLinearGroup.IsScalarGL2 (ρ (h'.1.1⁻¹ * g.1))
    rw [map_mul, map_inv, show (ρ h'.1.1)⁻¹ * ρ g.1 = 1 by
      simpa using (congrArg ((ρ h'.1.1)⁻¹ * ·) hh').symm]; exact GeneralLinearGroup.isScalarGL2_one
  exact hbig.2 hp ⟨((QuotientGroup.quotientMulEquivOfEq (show f.ker =
      GeneralLinearGroup.projectiveKer (ρ.comp G'_cyc.subtype) by
        ext x; simp [f, GeneralLinearGroup.mem_projectiveKer_iff]).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)).symm.trans e⟩ (hker.trans hle)
section CMPolarizedBaseChangeAndSignDescent
private lemma hasScalarCentralizer_subgroupOf_even {G L : Type*} [Group G] [Field L] {n : ℕ}
    {H G' : Subgroup G} {r : G →* CHTGroup (Fin n) L}
    (hpar : ∀ σ : H, (r σ.1).parity = false)
    (hpar' : ∀ σ : H.subgroupOf G', (r.comp G'.subtype σ.1).parity = false)
    (hdisj : IsDisjointFromKer (G'.subgroupOf H) (restrictEvenGLHom r hpar))
    (hscal : HasScalarCentralizer (restrictEvenGLHom r hpar)) :
    HasScalarCentralizer (restrictEvenGLHom (r.comp G'.subtype) hpar') :=
  hasScalarCentralizer_iff.mpr fun X hX ↦
    hasScalarCentralizer_iff.mp (hasScalarCentralizer_restrict_of_isDisjointFromKer hdisj hscal)
      X fun σ ↦ hX (subgroupOfSwapEquiv H G' σ)
/-- **Master Solvable CM Base-Change Transport**: across disjoint `G' ∋ c`, `IsCHTExtension`,
scalar centralizer, adequacy, `(H_1)`--`(H_4)`, and `chtToDoubleGL` semisimplicity descend. -/
theorem polarized_baseChange_adequacy_schlessinger_and_doubleGL
    {Λ : Type*} [CommRing Λ] {G k : Type*} [Group G] [Field k] [Algebra Λ k] (h2 : (2 : k) ≠ 0)
    {n : ℕ} [NeZero n] {H G' : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (hcG' : c ∈ G')
    (ν₀ : G →* kˣ) (χ : G →* Λˣ) (r₀ : G →* CHTGroup (Fin n) k) (hr₀ : IsCHTExtension H r₀)
    (hν₀ : ∀ σ : H, CHTGroup.multiplier (r₀ σ.1) = ν₀ σ.1)
    (hdisj : IsDisjointFromKer (G'.subgroupOf H)
      (restrictEvenGLHom r₀ fun σ ↦ ((isCHTExtension_iff hH hc r₀).mp hr₀).1 σ.1 σ.2))
    (hscal : HasScalarCentralizer
      (restrictEvenGLHom r₀ fun σ ↦ ((isCHTExtension_iff hH hc r₀).mp hr₀).1 σ.1 σ.2)) :
    let H' := H.subgroupOf G'
    let r₀' := r₀.comp G'.subtype
    let hpar' : ∀ σ : H', (r₀' σ.1).parity = false := fun σ ↦
      ((isCHTExtension_iff hH hc r₀).mp hr₀).1 σ.1.1 σ.2
    IsCHTExtension H' r₀' ∧ HasScalarCentralizer (restrictEvenGLHom r₀' hpar') ∧
      (IsAdequateRep (restrictEvenGLHom r₀' hpar').range.subtype ↔
        IsAdequateRep (restrictEvenGLHom r₀ fun σ ↦
          ((isCHTExtension_iff hH hc r₀).mp hr₀).1 σ.1 σ.2).range.subtype) ∧
      PolarizedCentralizerTrivial r₀' ∧
      SatisfiesH4 (polarizedDeformationFunctor (Λ := Λ) r₀' (χ.comp G'.subtype)) ∧
      (∀ (P : ∀ (A : ArtinLocalAlg Λ k), (H' →* GL (Fin n) A.obj.left) → Prop)
        (hP : IsClosedRepClass (Λ := Λ) (restrictEvenGLHom r₀' hpar') P),
        SatisfiesH1 (closedDeformationSubfunctor (restrictEvenGLHom r₀' hpar') P hP).toFunctor ∧
        SatisfiesH2 (closedDeformationSubfunctor (restrictEvenGLHom r₀' hpar') P hP).toFunctor ∧
        SatisfiesH4 (closedDeformationSubfunctor (restrictEvenGLHom r₀' hpar') P hP).toFunctor) ∧
      ((glSumToLinRep ((chtToDoubleGL (Fin n) k).comp r₀')).IsSemisimpleRepresentation ↔
        (matrixToLinRep (restrictEvenGLHom r₀' hpar')).IsSemisimpleRepresentation) := by
  intro H' r₀' hpar'; have hr₀' : IsCHTExtension H' r₀' := isCHTExtension_comp_subtype hr₀
  let ρ₀ := restrictEvenGLHom r₀ fun σ ↦ ((isCHTExtension_iff hH hc r₀).mp hr₀).1 σ.1 σ.2
  have hscal' := hasScalarCentralizer_subgroupOf_even _ hpar' hdisj hscal
  have hrange_eq : (restrictEvenGLHom r₀' hpar').range = ρ₀.range := by
    rw [← (isDisjointFromKer_iff_range_comp_eq (G'.subgroupOf H) ρ₀).mp hdisj]; ext M
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨(subgroupOfSwapEquiv H G').symm y, hy⟩,
      fun ⟨x, hx⟩ ↦ ⟨subgroupOfSwapEquiv H G' x, hx⟩⟩
  have hcent' : PolarizedCentralizerTrivial r₀' :=
    polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep h2
      (hasScalarCentralizer_iff.mpr fun X hX ↦ hasScalarCentralizer_iff.mp hscal' X fun σ ↦ by
        have hσ := hX ⟨σ.1, (show evenSubgroup r₀' = H' from hr₀').symm ▸ σ.2⟩
        rwa [evenRep_apply] at hσ) ⟨⟨c, hcG'⟩, ((isCHTExtension_iff hH hc r₀).mp hr₀).2⟩
  exact ⟨hr₀', hscal', by rw [hrange_eq], hcent',
    satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial _ hcent',
    fun P hP ↦ ⟨satisfiesH1_closedDeformationSubfunctor _ _ hP,
      satisfiesH2_closedDeformationSubfunctor _ _ hP,
      satisfiesH4_closedDeformationSubfunctor_of_hasScalarCentralizer _ _ hscal' hP⟩,
    isSemisimple_chtToDoubleGL_iff h2 (index_subgroupOf_eq_two_of_notMem hH hc hcG')
      (show (⟨c, hcG'⟩ : G') ∉ H' from hc) (ν₀.comp G'.subtype) r₀' hr₀'
      (fun σ ↦ hν₀ ⟨σ.1.1, σ.2⟩)⟩
/-- **Sign-Rigidity Descent**: disjoint `GL_n`-conjugacy forces equal multipliers and `chtSign`. -/
theorem chtSign_eq_of_disjoint_baseChange_conj {G L : Type*} [Group G] [Field L] {n : ℕ}
    [NeZero n] {H G' : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (hcG' : c ∈ G')
    (ν : G →* Lˣ) (g : GL (Fin n) L) (r₁ r₂ : G →* CHTGroup (Fin n) L)
    (hr₁ : IsCHTExtension H r₁) (hr₂ : IsCHTExtension H r₂)
    (hν₁ : ∀ σ : H, CHTGroup.multiplier (r₁ σ.1) = ν σ.1)
    (hν₂ : ∀ σ : H, CHTGroup.multiplier (r₂ σ.1) = ν σ.1)
    (hdisj : IsDisjointFromKer (G'.subgroupOf H)
      (restrictEvenGLHom r₁ fun σ ↦ ((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2))
    (hscal : HasScalarCentralizer
      (restrictEvenGLHom r₁ fun σ ↦ ((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2))
    (hconj : ∀ σ : H.subgroupOf G', (r₂ σ.1.1).mat = g * (r₁ σ.1.1).mat * g⁻¹) :
    CHTGroup.multiplier.comp r₁ = CHTGroup.multiplier.comp r₂ ∧
      chtSign c ν r₁ = chtSign c ν r₂ := by
  have hsign : chtSign c ν r₁ = chtSign c ν r₂ :=
    (chtSign_eq_of_conj_hasScalarCentralizer (index_subgroupOf_eq_two_of_notMem hH hc hcG')
      (show (⟨c, hcG'⟩ : G') ∉ H.subgroupOf G' from hc) (ν.comp G'.subtype) g (r₁.comp G'.subtype)
      (r₂.comp G'.subtype) (isCHTExtension_comp_subtype hr₁) (isCHTExtension_comp_subtype hr₂)
      (fun σ ↦ hν₁ ⟨σ.1.1, σ.2⟩) (fun σ ↦ hν₂ ⟨σ.1.1, σ.2⟩) hconj
      (hasScalarCentralizer_subgroupOf_even _ _ hdisj hscal)).2
  have hm := fun (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
      (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) (γ : G) ↦ by
    have h := DFunLike.congr_fun (chtHomOfPolarized_multiplier H hH hc ν (chtSign c ν r) _ _
      (polarizedOfCHTHom hH hc ν r hr hν)) γ
    rwa [chtHomOfPolarized_polarizedOfCHTHom hH hc ν r hr hν] at h
  exact ⟨MonoidHom.ext fun γ ↦ by rw [hm r₁ hr₁ hν₁, hm r₂ hr₂ hν₂]; simp [hsign], hsign⟩
end CMPolarizedBaseChangeAndSignDescent
/-! ### 4. Change-of-Weight and Regular Diagonalizability Bridge -/
section ChangeOfWeightBridge
/-- **Diagonal Polarized Lift Inheritance**: inherits `H`, multiplier, `ε`, and det law. -/
theorem polarized_connected_to_diag_inherits_multiplier_and_sign
    {G : Type*} [Group G] {L : Type u} [Field L] {n : ℕ}
    {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν : G →* Lˣ) (ε : Lˣ)
    (π : Equiv.Perm (Fin n)) (s : Fin n → Lˣ) (χ : Fin n → (H →* Lˣ))
    (hpair : IsPairedDiagChars H hH c ν ε π s χ) {r : G →* CHTGroup (Fin n) L}
    (hconn : ConnectsToPolarizedLift
      (fixedMultPolarizedClass H
        (CHTGroup.multiplier.comp (diagPolarizedCHTHom hH hc ν ε π s χ hpair)))
      r (diagPolarizedCHTHom hH hc ν ε π s χ hpair)) :
    let hεsq : ε * ε = 1 := by rcases hpair.1 with rfl | rfl <;> simp
    IsCHTExtension H r ∧ CHTGroup.multiplier.comp r = ν * quadParityChar H hH ε hεsq ∧
      chtSign c ν r = ε ∧
      (∀ (hpar : ∀ τ : H, (r τ.1).parity = false) (σ : H),
        (restrictEvenGLHom r hpar (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L).det *
          (restrictEvenGLHom r hpar σ : Matrix (Fin n) (Fin n) L).det = (ν σ.1 : L) ^ n) := by
  intro hεsq
  obtain ⟨hr_even, hr_mult⟩ := hconn.rec (motive := fun y _ ↦ IsCHTExtension H y ∧
      CHTGroup.multiplier.comp y = _ → IsCHTExtension H r ∧ CHTGroup.multiplier.comp r = _)
    id (fun _ hs ih _ ↦ let he := fixedMultPolarizedClass_endpoints hs; ih ⟨he.1, he.2.2.1⟩)
    ⟨diagPolarizedCHTHom_evenSubgroup .., rfl⟩
  have hr_mult_eq := hr_mult.trans
    (chtHomOfPolarized_multiplier H hH hc ν ε (diagCharGL χ) (signedPermGL π s) _)
  have hr_ν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1 := fun σ ↦ by
    simpa [quadParityChar_of_mem H hH ε hεsq σ.2] using DFunLike.congr_fun hr_mult_eq σ.1
  exact ⟨hr_even, hr_mult_eq, by
    have hc_val := DFunLike.congr_fun hr_mult_eq c
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply,
      quadParityChar_of_notMem H hH ε hεsq hc] at hc_val
    change CHTGroup.multiplier (r c) * (ν c)⁻¹ = ε; rw [hc_val, mul_comm _ ε, mul_inv_cancel_right],
    fun _ σ ↦ (trace_det_and_pseudorep_conjByIndexTwo_of_chtHom hH hc ν r hr_even hr_ν σ).2.1⟩
/-- **Regular $C$-Algebraic Shifted Hodge--Tate Pairing**: `IsPairedHodgeTateWeights (n-1)` and
multiset reflection at every complex embedding `τ`. -/
theorem regularCAlgebraicWeight_pairedHodgeTate_and_multiset {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : AutomorphicForm.IsRegularCAlgebraicWeight a) :
    IsPairedHodgeTateWeights ((n : ℤ) - 1) Fin.revPerm (shiftedHodgeTateWeight a) ∧
      (∀ τ : E →+* ℂ, Multiset.map (fun x : ℤ ↦ ((n : ℤ) - 1) - x)
        (Finset.univ.val.map (shiftedHodgeTateWeight a τ)) =
        Finset.univ.val.map (shiftedHodgeTateWeight a ((starRingEnd ℂ).comp τ))) :=
  have hht := (conjSelfDualWeight_iff_isPairedHodgeTateWeights a).mp
    ((isRegularCAlgebraicWeight_iff_antitone_and_conjSelfDualWeight a).mp ha).2
  ⟨hht, fun τ ↦ (multiset_and_sum_pairedHodgeTateWeights hht τ).1⟩
/-- **Change-of-Weight Transitivity**: preserves `chtSign` and polarized diagonalizability. -/
theorem changeOfWeight_connectsToPolarizedLift_trans {G : Type*} [Group G] {L : Type u} [Field L]
    {n : ℕ} {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν : G →* Lˣ) (μ : G →* Lˣ)
    {r r₁ r₂ : G →* CHTGroup (Fin n) L}
    (h₀₁ : ConnectsToPolarizedLift (fixedMultPolarizedClass H μ) r r₁)
    (h₁₂ : ConnectsToPolarizedLift (fixedMultPolarizedClass H μ) r₁ r₂)
    (hμ₁ : CHTGroup.multiplier.comp r₁ = μ) (hμ₂ : CHTGroup.multiplier.comp r₂ = μ) :
    ConnectsToPolarizedLift (fixedMultPolarizedClass H μ) r r₂ ∧ chtSign c ν r = chtSign c ν r₂ ∧
      (IsPotentiallyPolarizedDiagonalizable H hH hc ν r₂ →
        IsPotentiallyPolarizedDiagonalizable H hH hc ν r) := by
  have h₀₂ := h₀₁.trans h₁₂
  have hμr : CHTGroup.multiplier.comp r = μ :=
    h₀₁.rec (motive := fun y _ ↦ CHTGroup.multiplier.comp y = μ → CHTGroup.multiplier.comp r = μ)
      id (fun _ hstep ih _ ↦ ih (fixedMultPolarizedClass_endpoints hstep).2.2.1) hμ₁
  refine ⟨h₀₂,
    congrArg (· * (ν c)⁻¹) ((DFunLike.congr_fun hμr c).trans (DFunLike.congr_fun hμ₂ c).symm),
    fun ⟨G', hcG', hfinG', ε, π, s, χ, hpair, hconn₂⟩ ↦ ⟨G', hcG', hfinG', ε, π, s, χ, hpair, ?_⟩⟩
  have h₀₂' := connectsToPolarizedLift_comp G'.subtype
    (C' := fixedMultPolarizedClass (H.subgroupOf G') (μ.comp G'.subtype))
    (fun _ _ _ _ ⟨ht_ev, ht_m⟩ ↦ ⟨isCHTExtension_comp_subtype ht_ev, fun x ↦ ht_m x.1⟩) h₀₂
  rw [← MonoidHom.comp_assoc, hμ₂] at hconn₂; rw [← MonoidHom.comp_assoc, hμr]
  exact h₀₂'.trans hconn₂
end ChangeOfWeightBridge
/-! ### 5. Concrete Non-Vacuous Witnesses and Sharpness Counterexamples -/
section ConcreteWitnessesAndSharpness
private lemma index_ker_snd_zmod {A : Type*} [Group A] (m : ℕ) [NeZero m] :
    (MonoidHom.snd A (Multiplicative (ZMod m))).ker.index = m := by
  rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (MonoidHom.snd A (Multiplicative (ZMod m))) fun b ↦ ⟨(1, b), rfl⟩).toEquiv,
    Nat.card_eq_fintype_card, ← Fintype.card_of_bijective Multiplicative.ofAdd.bijective,
    ZMod.card m]
private abbrev PDWGrp := Multiplicative ℤ × Multiplicative (ZMod 2)
private def pdwEven : Subgroup PDWGrp := (MonoidHom.snd _ _).ker
private lemma pdwEven_index : pdwEven.index = 2 := index_ker_snd_zmod 2
private def pdwLift : PDWGrp := (1, Multiplicative.ofAdd 1)
private lemma pdwLift_notMem : pdwLift ∉ pdwEven := fun h ↦
  (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)
private lemma pdwLift_sq : pdwLift * pdwLift = 1 :=
  Prod.ext (by simp [pdwLift]) (show Multiplicative.ofAdd ((1 : ZMod 2) + 1) = 1 from ofAdd_zero)
private lemma pdwConj_eq (σ : pdwEven) : conjByIndexTwo pdwEven pdwEven_index pdwLift σ = σ :=
  Subtype.ext <| Prod.ext (by change 1 * σ.1.1 * 1⁻¹ = σ.1.1; simp) (by
    have h2 : σ.1.2 = 1 := σ.2; change _ * σ.1.2 * _ = _; simp [pdwLift, h2])
private def pdwZPow (u : ℚˣ) : PDWGrp →* ℚˣ :=
  ⟨⟨fun g ↦ u ^ Multiplicative.toAdd g.1, by simp⟩, fun _ _ ↦ by simp [_root_.zpow_add]⟩
private def pdwNu1 : PDWGrp →* ℚˣ := quadParityChar pdwEven pdwEven_index (-1 : ℚˣ) (by simp)
private def pdwU2 : ℚˣ := Units.mk0 2 (by norm_num)
private lemma pdwSq : (⟨pdwLift * pdwLift, indexTwo_mul_self_mem pdwEven_index pdwLift⟩ : pdwEven) =
    1 := Subtype.ext pdwLift_sq
private lemma pdwPair1 : IsPairedDiagChars (n := 1) pdwEven pdwEven_index pdwLift pdwNu1 1 1
    (fun _ ↦ 1) (fun _ ↦ (pdwZPow (-1 : ℚˣ)).comp pdwEven.subtype) :=
  ⟨.inl rfl, fun _ ↦ rfl, fun _ σ ↦ by
     rw [pdwConj_eq, pdwNu1, quadParityChar_of_mem _ _ _ _ σ.2]
     change (-1 : ℚˣ) ^ Multiplicative.toAdd σ.1.1 * (-1 : ℚˣ) ^ Multiplicative.toAdd σ.1.1 = 1
     rw [← mul_zpow]; simp,
   fun _ ↦ by simp [pdwSq, pdwNu1, quadParityChar_of_notMem _ _ _ _ pdwLift_notMem]⟩
private lemma pdwPair2 : IsPairedDiagChars pdwEven pdwEven_index pdwLift (pdwZPow pdwU2) 1
    (Equiv.swap 0 1) ![1, -1] ![1, (pdwZPow pdwU2).comp pdwEven.subtype] :=
  ⟨.inl rfl, fun i ↦ by fin_cases i <;> decide,
   fun i _ ↦ by rw [pdwConj_eq]; fin_cases i <;> simp [pdwZPow],
   fun i ↦ by rw [pdwSq]; fin_cases i <;> simp [pdwZPow, pdwLift]⟩
private lemma pdwPair3 : IsPairedDiagChars pdwEven pdwEven_index pdwLift 1 (-1) Fin.revPerm
    (fun _ ↦ 1)
    ![(pdwZPow pdwU2).comp pdwEven.subtype, 1, (pdwZPow pdwU2⁻¹).comp pdwEven.subtype] :=
  ⟨.inr rfl, fun i ↦ by fin_cases i <;> decide,
   fun i _ ↦ by rw [pdwConj_eq]; fin_cases i <;> simp [pdwZPow], fun _ ↦ by rw [pdwSq]; simp⟩
/-- Concrete **Rank-$1$ Diagonal Polarized Lift** over `ℚ` built via `diagPolarizedCHTHom`. -/
def rankOneDiagPolarizedCHTHom : Multiplicative ℤ × Multiplicative (ZMod 2) →* CHTGroup (Fin 1) ℚ :=
  diagPolarizedCHTHom pdwEven_index pdwLift_notMem pdwNu1 1 1 (fun _ ↦ 1)
    (fun _ ↦ (pdwZPow (-1 : ℚˣ)).comp pdwEven.subtype) pdwPair1
/-- Concrete **Rank-$2$ Symplectic Diagonal Polarized Lift** over `ℚ`. -/
def rankTwoSymplecticDiagCHTHom :
    Multiplicative ℤ × Multiplicative (ZMod 2) →* CHTGroup (Fin 2) ℚ :=
  diagPolarizedCHTHom pdwEven_index pdwLift_notMem (pdwZPow pdwU2) 1 (Equiv.swap 0 1)
    ![1, -1] ![1, (pdwZPow pdwU2).comp pdwEven.subtype] pdwPair2
/-- Concrete **Rank-$3$ Orthogonal Diagonal Polarized Lift** over `ℚ`. -/
def rankThreeOrthogonalDiagCHTHom :
    Multiplicative ℤ × Multiplicative (ZMod 2) →* CHTGroup (Fin 3) ℚ :=
  diagPolarizedCHTHom pdwEven_index pdwLift_notMem 1 (-1) Fin.revPerm (fun _ ↦ 1)
    ![(pdwZPow pdwU2).comp pdwEven.subtype, 1, (pdwZPow pdwU2⁻¹).comp pdwEven.subtype] pdwPair3
/-- **Unified Rank-$1/2/3$ Diagonal Polarized Verification**: nontriviality, `stdSymplecticJ2`,
`charpolyRev`, `det = 1`, `chtSign = ±1`, pairings, `(H_4)`, and polarized diagonalizability. -/
theorem diagPolarizedCHTHom_rank123_properties :
    let H := (MonoidHom.snd (Multiplicative ℤ) (Multiplicative (ZMod 2))).ker
    let c : Multiplicative ℤ × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    let g₁ : Multiplicative ℤ × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
    (evenSubgroup rankOneDiagPolarizedCHTHom = H ∧ rankOneDiagPolarizedCHTHom g₁ ≠ 1 ∧
      PolarizedCentralizerTrivial rankOneDiagPolarizedCHTHom ∧
      SatisfiesH4 (polarizedDeformationFunctor (Λ := ℚ) rankOneDiagPolarizedCHTHom
        (CHTGroup.multiplier.comp rankOneDiagPolarizedCHTHom))) ∧
    (evenSubgroup rankTwoSymplecticDiagCHTHom = H ∧
      (rankTwoSymplecticDiagCHTHom c).mat = stdSymplecticJ2 ℚ ∧
      ((rankTwoSymplecticDiagCHTHom g₁).mat : Matrix (Fin 2) (Fin 2) ℚ).charpolyRev =
        (1 - X) * (1 - C (2 : ℚ) * X) ∧
      (Matrix.toBilin' ((rankTwoSymplecticDiagCHTHom c).mat⁻¹).val).IsAlt) ∧
    (evenSubgroup rankThreeOrthogonalDiagCHTHom = H ∧ rankThreeOrthogonalDiagCHTHom g₁ ≠ 1 ∧
      ((rankThreeOrthogonalDiagCHTHom g₁).mat : Matrix (Fin 3) (Fin 3) ℚ).charpolyRev =
        (1 - C (2 : ℚ) * X) * (1 - X) * (1 - C (2⁻¹ : ℚ) * X) ∧
      ((rankThreeOrthogonalDiagCHTHom g₁).mat : Matrix (Fin 3) (Fin 3) ℚ).det = 1 ∧
      chtSign c 1 rankThreeOrthogonalDiagCHTHom = -1 ∧
      (Matrix.toBilin' ((rankThreeOrthogonalDiagCHTHom c).mat⁻¹).val).IsSymm) ∧
    (∃ (hH : H.index = 2) (hc : c ∉ H)
      (ν₁ ν₂ : Multiplicative ℤ × Multiplicative (ZMod 2) →* ℚˣ),
      chtSign c ν₁ rankOneDiagPolarizedCHTHom = 1 ∧
      chtSign c ν₂ rankTwoSymplecticDiagCHTHom = 1 ∧
      IsPotentiallyPolarizedDiagonalizable H hH hc ν₁ rankOneDiagPolarizedCHTHom ∧
      IsPotentiallyPolarizedDiagonalizable H hH hc ν₂ rankTwoSymplecticDiagCHTHom ∧
      IsPotentiallyPolarizedDiagonalizable H hH hc 1 rankThreeOrthogonalDiagCHTHom) := by
  let σ₁ : pdwEven := ⟨(Multiplicative.ofAdd 1, 1), rfl⟩
  have hcent1 : PolarizedCentralizerTrivial rankOneDiagPolarizedCHTHom :=
    polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep two_ne_zero
      (hasScalarCentralizer_iff.mpr fun X _ ↦ ⟨X 0 0, Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp⟩)
      ⟨pdwLift, by rw [rankOneDiagPolarizedCHTHom, diagPolarizedCHTHom_c]; rfl⟩
  have hs2 := isSignedPolarized_of_chtHom pdwEven_index pdwLift_notMem (pdwZPow pdwU2) _
    (diagPolarizedCHTHom_evenSubgroup _ pdwLift_notMem _ _ _ _ _ pdwPair2) fun σ ↦ by
      rw [diagPolarizedCHTHom_of_mem _ _ _ _ _ _ _ _ σ, CHTGroup.multiplier_ofConnected]
  dsimp only at hs2; rw [pdwSq, map_one] at hs2
  simp only [diagPolarizedCHTHom_chtSign, pdwZPow, pdwLift, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_one, zpow_zero, one_mul] at hs2
  have hs3 := isSignedPolarized_of_chtHom pdwEven_index pdwLift_notMem 1 _
    (diagPolarizedCHTHom_evenSubgroup _ pdwLift_notMem _ _ _ _ _ pdwPair3) fun σ ↦ by
      rw [diagPolarizedCHTHom_of_mem _ _ _ _ _ _ _ _ σ, CHTGroup.multiplier_ofConnected]
  dsimp only at hs3
  simp only [pdwSq, map_one, diagPolarizedCHTHom_chtSign, MonoidHom.one_apply, mul_one, neg_neg]
    at hs3
  have hm2 : (rankTwoSymplecticDiagCHTHom σ₁.1).mat = diagCharGL _ σ₁ :=
    congrArg CHTGroup.mat (diagPolarizedCHTHom_of_mem _ _ _ _ _ _ _ pdwPair2 σ₁)
  have hm3 : (rankThreeOrthogonalDiagCHTHom σ₁.1).mat = diagCharGL _ σ₁ :=
    congrArg CHTGroup.mat (diagPolarizedCHTHom_of_mem _ _ _ _ _ _ _ pdwPair3 σ₁)
  exact ⟨⟨diagPolarizedCHTHom_evenSubgroup .., fun h1 ↦ by
      have h00 := congrArg (fun z : CHTGroup (Fin 1) ℚ ↦ z.mat.val 0 0) h1
      rw [rankOneDiagPolarizedCHTHom, diagPolarizedCHTHom_of_mem _ _ _ _ _ _ _ _ σ₁] at h00
      change (diagCharGL _ σ₁).val 0 0 = 1 at h00
      simp [coe_diagCharGL, pdwZPow, σ₁] at h00; norm_num at h00,
    hcent1, satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial _ hcent1⟩,
    ⟨diagPolarizedCHTHom_evenSubgroup .., by
      change (rankTwoSymplecticDiagCHTHom pdwLift).mat = _
      rw [rankTwoSymplecticDiagCHTHom, diagPolarizedCHTHom_c]; refine Units.ext <| Matrix.ext
        fun i j ↦ ?_; change (signedPermGL (Equiv.swap (0 : Fin 2) 1) ![1, -1] *
          (1 : GL (Fin 2) ℚ)).val i j = _; rw [mul_one]; fin_cases i <;> fin_cases j <;> rfl,
    by rw [hm2, (diagCharGL_charpoly_det_trace _ σ₁).1, Fin.prod_univ_two]
       simp [σ₁, pdwZPow, pdwU2], hs2.isAlt_of_id_neg_one two_ne_zero⟩,
    ⟨diagPolarizedCHTHom_evenSubgroup .., fun h1 ↦ by
      have h00 := congrArg (fun z : CHTGroup (Fin 3) ℚ ↦ z.mat.val 0 0) h1
      rw [hm3] at h00; simp [coe_diagCharGL, pdwZPow, pdwU2, σ₁] at h00,
    by rw [hm3, (diagCharGL_charpoly_det_trace _ σ₁).1, Fin.prod_univ_three]
       simp [σ₁, pdwZPow, pdwU2],
    by rw [hm3, (diagCharGL_charpoly_det_trace _ σ₁).2.2.2.1, Fin.prod_univ_three]
       simp [σ₁, pdwZPow, pdwU2],
    diagPolarizedCHTHom_chtSign .., hs3.isSymm_of_id_one⟩, pdwEven_index, pdwLift_notMem, pdwNu1,
    pdwZPow pdwU2, diagPolarizedCHTHom_chtSign .., diagPolarizedCHTHom_chtSign ..,
    isPotentiallyPolarizedDiagonalizable_diagPolarizedCHTHom ..,
    isPotentiallyPolarizedDiagonalizable_diagPolarizedCHTHom ..,
    isPotentiallyPolarizedDiagonalizable_diagPolarizedCHTHom ..⟩
attribute [local instance] factPrimeFive
/-- **Concrete Disjoint Adequacy Preservation**: `D_8 × (ℤ/3ℤ)` over `𝔽_5` preserves adequacy,
scalar centralizer, and `(H_4)` on `ker(snd)`. -/
theorem disjoint_baseChange_adequacy_dihedralModFive :
    let G := dihedralSubgroupModFive × Multiplicative (ZMod 3)
    let H' : Subgroup G := (MonoidHom.snd _ _).ker
    let ρ : G →* GL (Fin 2) (ZMod 5) := dihedralSubgroupModFive.subtype.comp (MonoidHom.fst _ _)
    H'.Normal ∧ H'.index = 3 ∧ IsDisjointFromKer H' ρ ∧
      IsAdequateRep ρ ∧ IsAdequateRep (ρ.comp H'.subtype) ∧
      IsThorneAdequate (ρ.comp H'.subtype) ∧ HasScalarCentralizer (ρ.comp H'.subtype) ∧
      SatisfiesH4 (closedDeformationSubfunctor (Λ := ZMod 5) (ρ.comp H'.subtype)
        (fun _ τ ↦ unramifiedRepPred (⊥ : Submonoid H') τ)
        (isClosedRepClass_unramified _ ⊥ (fun _ h ↦ by
          rw [Submonoid.mem_bot.mp h, map_one]))).toFunctor := by
  intro G H' ρ
  have _ : Finite dihedralSubgroupModFive :=
    Nat.finite_of_card_ne_zero (by rw [card_dihedralSubgroupModFive]; norm_num)
  let _ := Fintype.ofFinite dihedralSubgroupModFive
  have hunitG : IsUnit (Fintype.card G : ZMod 5) := by
    rw [Fintype.card_prod, Fintype.card_eq_nat_card, card_dihedralSubgroupModFive,
      ← Fintype.card_of_bijective Multiplicative.ofAdd.bijective, ZMod.card 3]
    exact isUnit_iff_ne_zero.mpr (by decide)
  have hdisj : IsDisjointFromKer H' ρ := fun g ↦ ⟨⟨(g.1, 1), rfl⟩, rfl⟩
  have hadqG : IsAdequateRep ρ := isAdequateRep_of_coprime_card_and_semisimple_span hunitG (by
    rw [eq_top_iff, ← isAdequateRep_dihedralSubgroupModFive.semisimple_span_eq_top]
    exact Submodule.span_mono fun _ ⟨d, hss, hM⟩ ↦ ⟨(d, 1), hss, hM⟩)
  obtain ⟨hadqH', hthH'⟩ :=
    isAdequateRep_restrict_of_coprime_card_of_isDisjointFromKer hunitG hdisj hadqG
  exact ⟨(MonoidHom.snd dihedralSubgroupModFive (Multiplicative (ZMod 3))).normal_ker,
    index_ker_snd_zmod 3, hdisj, hadqG, hadqH', hthH',
    hadqH'.hasScalarCentralizer,
    satisfiesH4_closedDeformationSubfunctor_of_hasScalarCentralizer _ _
      hadqH'.hasScalarCentralizer _⟩
/-- **Sharpness 1**: index-$2$ diagonal subgroup of `dihedralSubgroupModFive` loses adequacy. -/
theorem exists_nondisjoint_baseChange_destroying_adequacy :
    ∃ H_diag : Subgroup dihedralSubgroupModFive,
      H_diag.Normal ∧ H_diag.index = 2 ∧ IsAdequateRep dihedralSubgroupModFive.subtype ∧
      ¬ IsDisjointFromKer H_diag dihedralSubgroupModFive.subtype ∧
      ¬ HasScalarCentralizer (dihedralSubgroupModFive.subtype.comp H_diag.subtype) ∧
      ¬ IsAdequateRep (dihedralSubgroupModFive.subtype.comp H_diag.subtype) := by
  let H_diag : Subgroup dihedralSubgroupModFive :=
    { carrier := {x | x.1.val 0 1 = 0 ∧ x.1.val 1 0 = 0}, one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun ha hb ↦ ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, ha.2, hb.2]⟩
      inv_mem' := fun {a} ha ↦ by
        have h := fun i j ↦ congrFun (congrFun a.1.val_inv i) j
        have h01 := h 0 1; have h10 := h 1 0; have h00 := h 0 0; have h11 := h 1 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, zero_mul, add_zero, zero_add,
          Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] at h01 h10 h00 h11
        exact ⟨(mul_eq_zero.mp h01).resolve_left fun h0 ↦ by simp [h0] at h00,
          (mul_eq_zero.mp h10).resolve_left fun h0 ↦ by simp [h0] at h11⟩ }
  let sE : dihedralSubgroupModFive := ⟨dihedralGenS, Subgroup.subset_closure (.inr rfl)⟩
  let dE : dihedralSubgroupModFive := ⟨dihedralGenD, Subgroup.subset_closure (.inl rfl)⟩
  let n1 : GL (Fin 2) (ZMod 5) := GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 5)ˣ)
  have hn1 : n1 ∈ dihedralSubgroupModFive := have hJ := mul_mem sE.2 dE.2
    (Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> decide :
      dihedralGenJ * dihedralGenJ = n1) ▸ mul_mem hJ hJ
  have hn1d : (⟨n1, hn1⟩ : dihedralSubgroupModFive) ∈ H_diag := ⟨by simp [n1], by simp [n1]⟩
  have hcard_ge : 4 ≤ Nat.card H_diag := by
    let f : Fin 4 → H_diag := ![⟨1, ⟨rfl, rfl⟩⟩, ⟨dE, ⟨rfl, rfl⟩⟩, ⟨⟨n1, hn1⟩, hn1d⟩,
      ⟨⟨n1, hn1⟩ * dE, H_diag.mul_mem hn1d ⟨rfl, rfl⟩⟩]
    have _ : Finite dihedralSubgroupModFive :=
      Nat.finite_of_card_ne_zero (by rw [card_dihedralSubgroupModFive]; norm_num)
    let _ := Fintype.ofFinite H_diag; rw [Nat.card_eq_fintype_card]
    have hv : ∀ k : Fin 4, ((f k).1.1.val 0 0, (f k).1.1.val 1 1) =
        ![((1 : ZMod 5), (1 : ZMod 5)), (1, 4), (4, 4), (4, 1)] k := fun k ↦ by
      fin_cases k <;> try rfl
      change ((n1.val * dihedralGenD.val) 0 0, (n1.val * dihedralGenD.val) 1 1) = (4, 1); decide
    simpa using Fintype.card_le_of_injective f fun i j hij ↦ by
      have h00 := (hv i).symm.trans ((congrArg (fun x : H_diag ↦
        (x.1.1.val 0 0, x.1.1.val 1 1)) hij).trans (hv j))
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h00 (by decide)
  have hind : H_diag.index = 2 := by
    have hmul := Subgroup.card_mul_index H_diag; rw [card_dihedralSubgroupModFive] at hmul
    have hne1 : H_diag.index ≠ 1 := fun h1 ↦ (by decide : (1 : ZMod 5) ≠ 0)
      (((Subgroup.index_eq_one.mp h1).symm ▸ Subgroup.mem_top sE : sE ∈ H_diag).1)
    have hpos : 0 < H_diag.index := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmul
    have hle2 : H_diag.index ≤ 2 := by nlinarith
    omega
  have hnot_scal : ¬ HasScalarCentralizer (dihedralSubgroupModFive.subtype.comp H_diag.subtype) :=
    fun hscal ↦ by
      obtain ⟨c, hc⟩ := hasScalarCentralizer_iff.mp hscal (Matrix.diagonal ![1, 0]) fun h ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h.2.1, h.2.2]
      exact one_ne_zero ((by simpa using congrFun (congrFun hc 0) 0 : (1 : ZMod 5) = c).trans
        (by simpa using congrFun (congrFun hc 1) 1 : (0 : ZMod 5) = c).symm)
  exact ⟨H_diag, indexTwo_normal hind, hind, isAdequateRep_dihedralSubgroupModFive,
    fun hd ↦ let ⟨h', hh'⟩ := hd sE; (by decide : (1 : ZMod 5) ≠ 0)
      ((congrArg (fun M : GL (Fin 2) (ZMod 5) ↦ M.val 0 1) hh').symm.trans h'.2.1),
    hnot_scal, fun hadq ↦ hnot_scal hadq.hasScalarCentralizer⟩
private lemma exists_fixedPoint_of_involution_odd {n : ℕ} (hn : Odd n)
    {π : Equiv.Perm (Fin n)} (hπ : ∀ i : Fin n, π (π i) = i) : ∃ i : Fin n, π i = i := by
  by_contra hall; push Not at hall
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i < π i
  have hdisj : Disjoint S (S.map π.toEmbedding) := Finset.disjoint_left.mpr fun x hx hx' ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx'
    exact lt_asymm (Finset.mem_filter.mp hy).2 (by simpa [hπ y] using (Finset.mem_filter.mp hx).2)
  have hc := congrArg Finset.card (show S ∪ S.map π.toEmbedding = Finset.univ from Finset.ext
    fun x ↦ by
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, iff_true]
      rcases lt_trichotomy x (π x) with h | h | h
      exacts [.inl h, (hall x h.symm).elim, .inr ⟨π x, by simpa [hπ x] using h, hπ x⟩])
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    ← two_mul] at hc; obtain ⟨k, hk⟩ := hn; omega
/-- **Sharpness 2a**: odd rank `n` and odd weight `w` forbid paired Hodge--Tate weights over `ℚ`. -/
theorem not_isPairedHodgeTateWeights_odd_weight_of_odd_rank_rat {n : ℕ} (hn : Odd n) {w : ℤ}
    (hw : ¬ Even w) {π : Equiv.Perm (Fin n)} (hπ : ∀ i : Fin n, π (π i) = i) :
    ¬ ∃ h : (ℚ →+* ℂ) → Fin n → ℤ, IsPairedHodgeTateWeights w π h := fun ⟨h, hpair⟩ ↦
  let ⟨i, hi⟩ := exists_fixedPoint_of_involution_odd hn hπ
  have hsum := hpair (algebraMap ℚ ℂ) i
  hw ⟨h (algebraMap ℚ ℂ) i, by
    rw [show (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ from
      RingHom.ext fun q ↦ Complex.conj_ofReal (q : ℝ), hi] at hsum; exact hsum.symm⟩
/-- **Sharpness 2b**: odd rank `n`, `2 ≠ 0`, `c^2 = 1`, `ε ν(c) = 1` forbid matrix polarization. -/
theorem not_isPolarizedMatrixExtension_symplectic_of_odd_rank {G L : Type*} [Group G] [Field L]
    (h2 : (2 : L) ≠ 0) {n : ℕ} (hn : Odd n) {H : Subgroup G} (hH : H.index = 2) {c : G}
    (hc2 : c * c = 1) (ν : G →* Lˣ) (ε : Lˣ) (hsign : ε * ν c = 1) (ρ : H →* GL (Fin n) L) :
    ¬ ∃ A : GL (Fin n) L, IsPolarizedMatrixExtension H hH c ν ε ρ A := fun ⟨A, hpol⟩ ↦ by
  have hsym := ((isPolarizedMatrixExtension_iff_of_sq_eq_one H hH hc2 ν ε ρ A).mp hpol).2.2
  rw [hsign] at hsym
  have hdet := congrArg Matrix.det (show A.val = -A.valᵀ by simpa using hsym)
  rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_transpose, hn.neg_one_pow, neg_one_mul] at hdet
  exact ((Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit).ne_zero
    ((mul_eq_zero.mp (show (2 : L) * A.val.det = 0 by linear_combination hdet)).resolve_left h2)
/-- Concrete rank-$3$ rational specialization of both parity and symplectic obstructions. -/
theorem rankThree_parity_and_symplectic_obstruction :
    let H := (MonoidHom.snd (Multiplicative ℤ) (Multiplicative (ZMod 2))).ker
    let c : Multiplicative ℤ × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    (¬ ∃ h : (ℚ →+* ℂ) → Fin 3 → ℤ, IsPairedHodgeTateWeights 1 Fin.revPerm h) ∧
      (∃ hH : H.index = 2, ¬ ∃ A : GL (Fin 3) ℚ,
        IsPolarizedMatrixExtension H hH c 1 1 (1 : H →* GL (Fin 3) ℚ) A) :=
  ⟨not_isPairedHodgeTateWeights_odd_weight_of_odd_rank_rat (by decide) (by decide)
    (fun i ↦ by fin_cases i <;> decide),
   ⟨pdwEven_index, not_isPolarizedMatrixExtension_symplectic_of_odd_rank two_ne_zero (by decide)
    pdwEven_index pdwLift_sq 1 1 (by simp) 1⟩⟩
/-- Unipotent rank-$2$ log-cocycle `k ↦ [[1, k], [0, 1]]` on `Multiplicative ℤ`. -/
@[expose] def unipotentLogCocycle (L : Type*) [Field L] : Multiplicative ℤ →* GL (Fin 2) L where
  toFun k := ⟨!![1, ((Multiplicative.toAdd k : ℤ) : L); 0, 1],
    !![1, -((Multiplicative.toAdd k : ℤ) : L); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_one' := Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' _ _ := Units.ext <| by
    rw [Units.val_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
/-- **Sharpness 3 (Class-Constrained Non-Triviality)**: in characteristic `0`, diagonal reps are
`IsPotentiallyDiagonalizable semisimpleLiftClass`, whereas `unipotentLogCocycle L` is not. -/
theorem not_isPotentiallyDiagonalizable_unipotentLogCocycle_semisimple {L : Type u} [Field L]
    [CharZero L] :
    unipotentLogCocycle L (Multiplicative.ofAdd 1) ≠ 1 ∧
      (∀ χ : Fin 2 → (Multiplicative ℤ →* Lˣ),
        IsPotentiallyDiagonalizable semisimpleLiftClass (diagCharGL χ)) ∧
      (∀ (H' : Subgroup (Multiplicative ℤ)) [H'.FiniteIndex] (χ : Fin 2 → (H' →* Lˣ)),
        ¬ ConnectsToLift (semisimpleLiftClass H')
            ((unipotentLogCocycle L).comp H'.subtype) (diagCharGL χ)) ∧
      ¬ IsPotentiallyDiagonalizable semisimpleLiftClass (unipotentLogCocycle L) := by
  have hnot_ss : ∀ (H' : Subgroup (Multiplicative ℤ)) [H'.FiniteIndex],
      ¬ (matrixToLinRep ((unipotentLogCocycle L).comp H'.subtype)).IsSemisimpleRepresentation := by
    intro H' _ hss
    let m := H'.index; have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero
    have _ : Finite (Multiplicative ℤ ⧸ H') := Subgroup.finite_quotient_of_finiteIndex
    let _ := Fintype.ofFinite (Multiplicative ℤ ⧸ H')
    let g : H' := ⟨(Multiplicative.ofAdd (1 : ℤ)) ^ m, by
      have h1 : (QuotientGroup.mk (s := H') (Multiplicative.ofAdd (1 : ℤ))) ^ m = 1 := by
        rw [show m = Fintype.card (Multiplicative ℤ ⧸ H') by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]]; exact pow_card_eq_one
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1⟩
    let W : Subrepresentation (matrixToLinRep ((unipotentLogCocycle L).comp H'.subtype)) :=
      ⟨⟨⟨⟨{v | v 1 = 0}, fun {a b} (ha : a 1 = 0) (hb : b 1 = 0) ↦ by
          change a 1 + b 1 = 0; rw [ha, hb, add_zero]⟩, rfl⟩,
        fun c a (ha : a 1 = 0) ↦ by change c * a 1 = 0; rw [ha, mul_zero]⟩,
        fun k v hv ↦ by
          change (!![1, ((Multiplicative.toAdd k.1 : ℤ) : L); 0, 1] *ᵥ v) 1 = 0
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, show v 1 = 0 from hv]⟩
    have _ : ComplementedLattice (Subrepresentation _) := hss
    obtain ⟨W', hdisj, hcodisj⟩ := exists_isCompl W
    obtain ⟨w, hw, v, hv, hwv⟩ := Submodule.mem_sup.mp
      (show (![0, 1] : Fin 2 → L) ∈ (W ⊔ W').toSubmodule by rw [codisjoint_iff.mp hcodisj]; trivial)
    have hv1 : v 1 = 1 := by simpa [show w 1 = 0 from hw] using congrFun hwv 1
    let u : Fin 2 → L := matrixToLinRep ((unipotentLogCocycle L).comp H'.subtype) g v - v
    have huBot : u ∈ (W ⊓ W').toSubmodule := ⟨by
        change (!![1, ((Multiplicative.toAdd g.1 : ℤ) : L); 0, 1] *ᵥ v) 1 - v 1 = 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      W'.toSubmodule.sub_mem (W'.apply_mem_toSubmodule g hv) hv⟩
    rw [disjoint_iff.mp hdisj] at huBot
    exact hm0 ((show u 0 = (m : L) by
      change (!![1, ((Multiplicative.toAdd g.1 : ℤ) : L); 0, 1] *ᵥ v) 0 - v 0 = (m : L)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, g, hv1]).symm.trans (congrFun huBot 0))
  have hnot_conn : ∀ (H' : Subgroup (Multiplicative ℤ)) [H'.FiniteIndex] (χ : Fin 2 → (H' →* Lˣ)),
      ¬ ConnectsToLift (semisimpleLiftClass H')
          ((unipotentLogCocycle L).comp H'.subtype) (diagCharGL χ) := fun H' _ χ hconn ↦ by
    rcases Relation.ReflTransGen.cases_head hconn with
      heq | ⟨_, ⟨_, _, _, _, φ₁, _, hC, _, h₁, _⟩, _⟩
    exacts [hnot_ss H' (heq ▸ isSemisimpleRepresentation_diagCharGL χ), hnot_ss H' (h₁ ▸ hC φ₁)]
  exact ⟨fun h1 ↦ by
      have h01 := congrArg (fun M : GL (Fin 2) L ↦ M.val 0 1) h1
      simp [unipotentLogCocycle] at h01,
    fun χ ↦ isPotentiallyDiagonalizable_diagCharGL χ fun φ ↦ by
      rw [diagCharGL_comp, map_diagCharGL]; exact isSemisimpleRepresentation_diagCharGL _,
    hnot_conn, fun ⟨H', hfin, χ, _, _, hconn⟩ ↦
      let _ : H'.FiniteIndex := hfin; hnot_conn H' χ hconn⟩
end ConcreteWitnessesAndSharpness
end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
