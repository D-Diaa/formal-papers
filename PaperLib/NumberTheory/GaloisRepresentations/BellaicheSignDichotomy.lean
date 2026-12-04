module

public import PaperLib.NumberTheory.GaloisRepresentations.DisconnectedPolarizedGroup
public import
  PaperLib.NumberTheory.GaloisRepresentations.BellaicheSignDichotomy.SchurPairingSign
public import
  PaperLib.NumberTheory.GaloisRepresentations.BellaicheSignDichotomy.SignTensorTwist
public import
  PaperLib.NumberTheory.GaloisRepresentations.BellaicheSignDichotomy.HodgeTateParity
public import
  PaperLib.NumberTheory.GaloisRepresentations.BellaicheSignDichotomy.DihedralQuaternionSigns

/-!
# The Bellaïche–Chenevier & BLGGT Sign Dichotomy for Polarized Galois Representations

This module combines `DisconnectedPolarizedGroup` with `SchurPairingSign`, `SignTensorTwist`,
`HodgeTateParity`, and `DihedralQuaternionSigns` to establish the global sign dichotomy,
functorial sign laws, Hodge–Tate weight-parity rigidity, and dihedral vs. quaternionic
realizations following Barnet-Lamb, Gee, Geraghty, and Taylor (2014), *Ann. of Math.* **179**,
§2.1, and Clozel, Harris, and Taylor (2008), *Publ. Math. IHÉS* **108**, §2.1–2.2.

## Main declarations

* `HasBellaicheSign`, `toPolarizedMatrixRep`, `ofPolarizedMatrixRep`: bridge between involutive
  polarized Galois lifts `PolarizedGaloisHom P n R` (`P.conjElem ^ 2 = 1`),
  `PolarizedMatrixRep`, and `PolarizedSign` (`ν(r(c)) = chtMultiplierSign s R`).
* `existsUnique_bellaicheSign`, `simChar_conjElem_eq_of_conjRep`,
  `bellaiche_blggt_sign_dichotomy`: BLGGT §2.1 sign uniqueness and basis-invariance dichotomy
  showing that for an involutive lift over a field `K` (`(2 : K) ≠ 0`) with Schur-irreducible
  `r.kerRep`, the sign `s : PolarizedSign` is uniquely determined, invariant across
  basis-conjugate lifts, forces `Even n` when `s = .symplectic`, forces `s = .orthogonal` when
  `Odd n`, and governs the CHT §2.2 adjoint Lie fixed-subspace dimension (`n(n-1)/2` vs.
  `n(n+1)/2`).
* `tensorPolarizedLift`, `tensor_bellaiche_sign_law`, `sym2PolarizedLift3`,
  `sym2_lifts_symplectic_to_orthogonal_three`: functoriality of Bellaïche signs under Kronecker
  tensor products and $\mathrm{Sym}^2 : \mathrm{GL}_2 \to \mathrm{GL}_3$ (mapping symplectic sign
  `ν = +1` to odd-dimensional orthogonal sign `ν = -1`).
* `PolarizedHodgeTate` & `blggt_polarized_galois_cyclotomic_twist`: BLGGT §2.1 odd-dimension
  cyclotomic-CM twist theorem uniting `PolarizedGaloisHom` pairing matrices with parallel
  conjugate-self-dual regular Hodge–Tate profiles and CHT dominant weights.
* `dihedral_quaternion_bellaiche_synthesis` & `bellaiche_four_way_sharpness`: bridge to the
  $D_8 / Q_8$ four-regime induced dichotomy and counterexamples demonstrating sharpness of the
  hypotheses.
-/

public section

namespace GaloisRepresentations.BellaicheSignDichotomy

open Matrix
open DisconnectedPolarizedGroup
open DisconnectedPolarizedGroup.SemidirectMultiplier
open DisconnectedPolarizedGroup.QuadraticGaloisLift
open DisconnectedPolarizedGroup.ConjugateDualPairing hiding glTranspose
open SignTensorTwist HodgeTateParity
open scoped SignTensorTwist.PolarizedSign HodgeTateParity.CMPlaceInvolution

/-! ### 1. Dictionary Between `PolarizedGaloisHom`, `PolarizedMatrixRep`, and `PolarizedSign` -/

section PolarizedSignBridge

variable {Γ : Type*} [Group Γ] {P : QuadraticCharPair Γ} {n : ℕ} {R : Type*} [CommRing R]

/-- A polarized Galois homomorphism `r : PolarizedGaloisHom P n R` has **Bellaïche–BLGGT sign**
`s : PolarizedSign` if its odd-coset CHT multiplier equals `chtMultiplierSign s R`
(`-1` for `.orthogonal`, `+1` for `.symplectic`). -/
@[expose] def HasBellaicheSign (r : PolarizedGaloisHom P n R) (s : PolarizedSign) : Prop :=
  r.simChar P.conjElem = chtMultiplierSign s R

@[simp]
theorem hasBellaicheSign_orthogonal_iff (r : PolarizedGaloisHom P n R) :
    HasBellaicheSign r .orthogonal ↔ r.simChar P.conjElem = -1 := by
  rw [HasBellaicheSign, chtMultiplierSign_orthogonal]

@[simp]
theorem hasBellaicheSign_symplectic_iff (r : PolarizedGaloisHom P n R) :
    HasBellaicheSign r .symplectic ↔ r.simChar P.conjElem = 1 := by
  rw [HasBellaicheSign, chtMultiplierSign_symplectic]

/-- Over any ring with `(2 : R) ≠ 0`, `.orthogonal` and `.symplectic` signs are mutually
exclusive on `PolarizedGaloisHom P n R`. -/
theorem not_hasBellaicheSign_both (r : PolarizedGaloisHom P n R) (h2 : (2 : R) ≠ 0) :
    ¬ (HasBellaicheSign r .orthogonal ∧ HasBellaicheSign r .symplectic) := by
  rintro ⟨horth, hsymp⟩
  rw [hasBellaicheSign_orthogonal_iff] at horth
  rw [hasBellaicheSign_symplectic_iff] at hsymp
  exact units_one_ne_neg_one_of_two_ne_zero h2 (hsymp.symm.trans horth)

/-- Extraction of a `PolarizedMatrixRep P.kerSubgroup P.conjAut R n` from an involutive
polarized Galois lift `r : PolarizedGaloisHom P n R` (`P.conjElem ^ 2 = 1`) of sign `s`. -/
@[expose] def toPolarizedMatrixRep (r : PolarizedGaloisHom P n R) (hc : P.conjElem ^ 2 = 1)
    (s : PolarizedSign) (hs : HasBellaicheSign r s) :
    PolarizedMatrixRep P.kerSubgroup P.conjAut R n where
  rep := r.kerRep
  mult := r.simChar.comp P.kerSubgroup.subtype
  form := r.pairingMat
  sign := s
  intertwines := r.kerRep_polarized
  transpose_form := by
    have hB := r.pairingMat_transpose_eq hc
    rw [hs, chtMultiplierSign, Units.val_neg, neg_neg] at hB
    exact hB

@[simp]
theorem toPolarizedMatrixRep_sign (r : PolarizedGaloisHom P n R) (hc : P.conjElem ^ 2 = 1)
    (s : PolarizedSign) (hs : HasBellaicheSign r s) :
    (toPolarizedMatrixRep r hc s hs).sign = s := rfl

@[simp]
theorem toPolarizedMatrixRep_form (r : PolarizedGaloisHom P n R) (hc : P.conjElem ^ 2 = 1)
    (s : PolarizedSign) (hs : HasBellaicheSign r s) :
    (toPolarizedMatrixRep r hc s hs).form = r.pairingMat := rfl

/-- Reconstruction of a `PolarizedGaloisHom P n R` (`P.conjElem ^ 2 = 1`) from a
`PolarizedMatrixRep P.kerSubgroup P.conjAut R n` and compatible global multiplier `μ_Γ`. -/
@[expose] def ofPolarizedMatrixRep (D : PolarizedMatrixRep P.kerSubgroup P.conjAut R n)
    (hc : P.conjElem ^ 2 = 1) (μ_Γ : Γ →* Rˣ)
    (hmult : μ_Γ.comp P.kerSubgroup.subtype = D.mult)
    (hsign : μ_Γ P.conjElem = chtMultiplierSign D.sign R) :
    PolarizedGaloisHom P n R :=
  PolarizedGaloisHom.ofTriple
    { kerRep := D.rep
      simChar := μ_Γ
      conjMat := D.form⁻¹
      polarized := by
        rw [inv_inv, hmult]
        exact D.intertwines
      sq_compat := by
        have hsq1 : P.conjSqElem = 1 := Subtype.ext hc
        have hε : ((pairingScalar D.sign R : Rˣ) : R) ^ 2 = 1 := by
          rcases D.sign with _ | _
          · simp
          · simp
        have hinv := inv_transpose_eq_smul_of_transpose_eq_smul D.form D.transpose_form hε
        rw [hsq1, map_one, Units.val_one, Matrix.one_mul, hinv, hsign,
          chtMultiplierSign, Units.val_neg, neg_neg] }

@[simp]
theorem hasBellaicheSign_ofPolarizedMatrixRep
    (D : PolarizedMatrixRep P.kerSubgroup P.conjAut R n)
    (hc : P.conjElem ^ 2 = 1) (μ_Γ : Γ →* Rˣ)
    (hmult : μ_Γ.comp P.kerSubgroup.subtype = D.mult)
    (hsign : μ_Γ P.conjElem = chtMultiplierSign D.sign R) :
    HasBellaicheSign (ofPolarizedMatrixRep D hc μ_Γ hmult hsign) D.sign := by
  rw [HasBellaicheSign, ofPolarizedMatrixRep, PolarizedGaloisHom.ofTriple_simChar]
  exact hsign

end PolarizedSignBridge

/-- Canonical orthogonal splitting `canonicalOrthLift P n R` always has `.orthogonal` sign. -/
theorem hasBellaicheSign_canonicalOrthLift {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ)
    (n : ℕ) (R : Type*) [CommRing R] : HasBellaicheSign (canonicalOrthLift P n R) .orthogonal := by
  rw [hasBellaicheSign_orthogonal_iff, canonicalOrthLift_simChar_conjElem]

/-- Canonical rank-$2$ symplectic splitting `canonicalSympLift2 P R` has `.symplectic` sign. -/
theorem hasBellaicheSign_canonicalSympLift2 {Γ : Type*} [Group Γ] (P : QuadraticCharPair Γ)
    (R : Type*) [CommRing R] : HasBellaicheSign (canonicalSympLift2 P R) .symplectic := by
  rw [hasBellaicheSign_symplectic_iff, canonicalSympLift2_simChar_conjElem]

/-! ### 2. Master BLGGT §2.1 / Bellaïche–Chenevier Sign Uniqueness & Basis-Invariance Dichotomy -/

section MasterSignDichotomy

variable {Γ : Type*} [Group Γ] {P : QuadraticCharPair Γ} {n : ℕ} {K : Type*} [Field K]

private lemma conjAut_eq_schurConjAut (P : QuadraticCharPair Γ) :
    P.conjAut = SchurPairingSign.conjAut P.signHom P.conjElem := by
  ext δ
  rfl

lemma schur_mult_inv (r : PolarizedGaloisHom P n K) :
    ∀ δ : P.signHom.ker,
      (r.simChar.comp P.kerSubgroup.subtype)
        (SchurPairingSign.conjAut P.signHom P.conjElem δ) =
        (r.simChar.comp P.kerSubgroup.subtype) δ := by
  intro δ
  rw [← conjAut_eq_schurConjAut P]
  exact r.simChar_conjAut_eq δ

lemma schur_pairing_intertwines (r : PolarizedGaloisHom P n K) :
    ∀ δ : P.signHom.ker,
      (r.kerRep δ).1.transpose * r.pairingMat.1 *
        (r.kerRep (SchurPairingSign.conjAut P.signHom P.conjElem δ)).1 =
        ((r.simChar.comp P.kerSubgroup.subtype) δ : K) • r.pairingMat.1 := by
  intro δ
  rw [← conjAut_eq_schurConjAut P]
  exact r.kerRep_polarized δ

/-- Connection between `r.simChar P.conjElem` (`P.conjElem ^ 2 = 1`) and the intrinsic
`SchurPairingSign.schurPairingConstant` of `r.kerRep`: `-r.simChar(c) = κ`. -/
theorem neg_simChar_conjElem_eq_schurPairingConstant (r : PolarizedGaloisHom P n K)
    (hc : P.conjElem ^ 2 = 1) (hρ : SchurPairingSign.IsSchurIrreducible r.kerRep) :
    -r.simChar P.conjElem =
      SchurPairingSign.schurPairingConstant P.signHom P.conjElem r.kerRep
        (r.simChar.comp P.kerSubgroup.subtype) r.pairingMat hρ
        (schur_mult_inv r) (schur_pairing_intertwines r) := by
  have hsq1 : SchurPairingSign.sqElem P.signHom P.conjElem = 1 :=
    (SchurPairingSign.sqElem_eq_one_iff P.signHom P.conjElem).mpr hc
  apply SchurPairingSign.eq_schurPairingConstant_of_transpose_eq P.signHom P.conjElem hρ
    (schur_mult_inv r) (schur_pairing_intertwines r)
  rw [hsq1]
  change r.pairingMat.1.transpose =
    ((-r.simChar P.conjElem : Kˣ) : K) • (r.pairingMat.1 * (r.kerRep (1 : P.kerSubgroup)).1)
  rw [map_one, Units.val_one, Matrix.mul_one, Units.val_neg]
  exact r.pairingMat_transpose_eq hc

/-- **Universal Basis-Conjugation & Lift Invariance of the Odd-Coset Sign** (BLGGT §2.1):
if `r₁, r₂ : PolarizedGaloisHom P n K` (`P.conjElem ^ 2 = 1`) have Schur-irreducible `r₁.kerRep`,
conjugate kernel representations `r₂.kerRep = SchurPairingSign.conjRep Q r₁.kerRep`, and identical
restricted multipliers on `P.kerSubgroup`, then `r₁.simChar P.conjElem = r₂.simChar P.conjElem`. -/
theorem simChar_conjElem_eq_of_conjRep (r₁ r₂ : PolarizedGaloisHom P n K)
    (hc : P.conjElem ^ 2 = 1) (hρ : SchurPairingSign.IsSchurIrreducible r₁.kerRep)
    (Q : Matrix.GeneralLinearGroup (Fin n) K)
    (hrep : r₂.kerRep = SchurPairingSign.conjRep Q r₁.kerRep)
    (hmult : r₂.simChar.comp P.kerSubgroup.subtype = r₁.simChar.comp P.kerSubgroup.subtype) :
    r₁.simChar P.conjElem = r₂.simChar P.conjElem := by
  let ρ' : P.signHom.ker →* Matrix.GeneralLinearGroup (Fin n) K :=
    SchurPairingSign.conjRep Q r₁.kerRep
  have hρ' : SchurPairingSign.IsSchurIrreducible ρ' := hρ.conjRep Q
  have h₁ := neg_simChar_conjElem_eq_schurPairingConstant r₁ hc hρ
  have hM₂' : ∀ δ : P.signHom.ker,
      (ρ' δ).1.transpose * r₂.pairingMat.1 *
        (ρ' (SchurPairingSign.conjAut P.signHom P.conjElem δ)).1 =
        ((r₁.simChar.comp P.kerSubgroup.subtype) δ : K) • r₂.pairingMat.1 := by
    intro δ
    change (SchurPairingSign.conjRep Q r₁.kerRep δ).1.transpose * r₂.pairingMat.1 *
        (SchurPairingSign.conjRep Q r₁.kerRep
          (SchurPairingSign.conjAut P.signHom P.conjElem δ)).1 = _
    rw [← hrep, ← hmult]
    exact schur_pairing_intertwines r₂ δ
  have hcongr := SchurPairingSign.schurPairingConstant_conjRep_eq P.signHom P.conjElem
    r₁.kerRep (r₁.simChar.comp P.kerSubgroup.subtype) Q r₁.pairingMat r₂.pairingMat
    hρ (schur_mult_inv r₁) (schur_pairing_intertwines r₁) hM₂'
  have h₂' : -r₂.simChar P.conjElem =
      SchurPairingSign.schurPairingConstant P.signHom P.conjElem ρ'
        (r₁.simChar.comp P.kerSubgroup.subtype) r₂.pairingMat
        hρ' (schur_mult_inv r₁) hM₂' := by
    have hsq1 : SchurPairingSign.sqElem P.signHom P.conjElem = 1 :=
      (SchurPairingSign.sqElem_eq_one_iff P.signHom P.conjElem).mpr hc
    apply SchurPairingSign.eq_schurPairingConstant_of_transpose_eq P.signHom P.conjElem
      hρ' (schur_mult_inv r₁) hM₂'
    rw [hsq1, map_one, Units.val_one, Matrix.mul_one, Units.val_neg]
    exact r₂.pairingMat_transpose_eq hc
  exact neg_inj.mp (h₁.trans (hcongr.symm.trans h₂'.symm))

/-- **Existence and Uniqueness of the Bellaïche Sign** over any field `K` with `(2 : K) ≠ 0`
when `P.conjElem ^ 2 = 1`. -/
theorem existsUnique_bellaicheSign (r : PolarizedGaloisHom P n K)
    (hc : P.conjElem ^ 2 = 1) (h2 : (2 : K) ≠ 0) :
    ∃! s : PolarizedSign, HasBellaicheSign r s := by
  rcases multiplierHom_eq_one_or_neg_one_of_sq_eq_one
      (r.isOddCosetInvolution_conjElem hc).2 with hpos | hneg
  · refine ⟨.symplectic, (hasBellaicheSign_symplectic_iff r).mpr hpos, ?_⟩
    intro s hs
    rcases s with _ | _
    · exfalso
      exact not_hasBellaicheSign_both r h2 ⟨hs, (hasBellaicheSign_symplectic_iff r).mpr hpos⟩
    · rfl
  · refine ⟨.orthogonal, (hasBellaicheSign_orthogonal_iff r).mpr hneg, ?_⟩
    intro s hs
    rcases s with _ | _
    · rfl
    · exfalso
      exact not_hasBellaicheSign_both r h2 ⟨(hasBellaicheSign_orthogonal_iff r).mpr hneg, hs⟩

/-- **Master BLGGT §2.1 / Bellaïche–Chenevier Sign Dichotomy Theorem**:
for any involutive polarized Galois lift `r : PolarizedGaloisHom P n K` (`P.conjElem ^ 2 = 1`,
`(2 : K) ≠ 0`) with Schur-irreducible `r.kerRep`, either:
1. **Orthogonal branch**: `HasBellaicheSign r .orthogonal` (`r.simChar c = -1`), symmetric Gram
   pairing, and CHT §2.2 Lie fixed dimension `n * (n - 1) / 2` (forced whenever `Odd n`); or
2. **Symplectic branch**: `HasBellaicheSign r .symplectic` (`r.simChar c = +1`), skew-symmetric
   Gram pairing, `Even n`, and CHT §2.2 Lie fixed dimension `n * (n + 1) / 2`;
and any conjugate lift `(Q, r')` with the same restricted multiplier carries the identical sign. -/
theorem bellaiche_blggt_sign_dichotomy (r : PolarizedGaloisHom P n K)
    (hc : P.conjElem ^ 2 = 1) (h2 : (2 : K) ≠ 0)
    (hρ : SchurPairingSign.IsSchurIrreducible r.kerRep) :
    ((HasBellaicheSign r .orthogonal ∧ ¬ HasBellaicheSign r .symplectic ∧
        r.pairingMat.1.transpose = r.pairingMat.1 ∧
        Module.finrank K (chtAdjointFixed r.conjMat) = n * (n - 1) / 2) ∨
      (HasBellaicheSign r .symplectic ∧ ¬ HasBellaicheSign r .orthogonal ∧ Even n ∧
        r.pairingMat.1.transpose = -r.pairingMat.1 ∧
        Module.finrank K (chtAdjointFixed r.conjMat) = n * (n + 1) / 2)) ∧
      (Odd n → HasBellaicheSign r .orthogonal) ∧
      ∀ (r' : PolarizedGaloisHom P n K) (Q : Matrix.GeneralLinearGroup (Fin n) K),
        r'.kerRep = SchurPairingSign.conjRep Q r.kerRep →
        r'.simChar.comp P.kerSubgroup.subtype = r.simChar.comp P.kerSubgroup.subtype →
        ∀ s : PolarizedSign, HasBellaicheSign r' s ↔ HasBellaicheSign r s := by
  obtain ⟨s, hs, _⟩ := existsUnique_bellaicheSign r hc h2
  refine ⟨?_, ?_, ?_⟩
  · rcases s with _ | _
    · left
      have hν : r.simChar P.conjElem = -1 := (hasBellaicheSign_orthogonal_iff r).mp hs
      exact ⟨hs, fun hsymp ↦ not_hasBellaicheSign_both r h2 ⟨hs, hsymp⟩,
        (r.gramBilinForm_symm_of_simChar_neg_one hc hν).2.1,
        r.finrank_chtAdjointFixed_of_orth hc h2 hν⟩
    · right
      have hν : r.simChar P.conjElem = 1 := (hasBellaicheSign_symplectic_iff r).mp hs
      have hskew := (r.gramBilinForm_skew_of_simChar_one hc hν).2.1
      have heven := (SchurPairingSign.even_dim_of_skewSymmetric_gl h2 r.pairingMat hskew).2.1
      exact ⟨hs, fun horth ↦ not_hasBellaicheSign_both r h2 ⟨horth, hs⟩, heven, hskew,
        r.finrank_chtAdjointFixed_of_symp hc hν⟩
  · intro hodd
    exact (hasBellaicheSign_orthogonal_iff r).mpr (r.odd_dim_sign_rigidity hc hodd h2).1
  · intro r' Q hrep hmult s'
    have heq := simChar_conjElem_eq_of_conjRep r r' hc hρ Q hrep hmult
    rw [HasBellaicheSign, HasBellaicheSign, heq]

end MasterSignDichotomy

/-! ### 3. Tensor Product and $\mathrm{Sym}^2$ Sign Functoriality -/

section FunctorialSignCalculus

variable {Γ : Type*} [Group Γ] {P : QuadraticCharPair Γ}

/-- Kronecker tensor product of two involutive polarized Galois lifts into
`PolarizedGaloisHom P (n₁ * n₂) R`. -/
@[expose] def tensorPolarizedLift {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (r₁ : PolarizedGaloisHom P n₁ R) (r₂ : PolarizedGaloisHom P n₂ R)
    (hc : P.conjElem ^ 2 = 1) (s₁ s₂ : PolarizedSign)
    (hs₁ : HasBellaicheSign r₁ s₁) (hs₂ : HasBellaicheSign r₂ s₂) :
    PolarizedGaloisHom P (n₁ * n₂) R :=
  ofPolarizedMatrixRep
    ((toPolarizedMatrixRep r₁ hc s₁ hs₁).tensor (toPolarizedMatrixRep r₂ hc s₂ hs₂)) hc
    (quadraticSignChar P R * (r₁.simChar * r₂.simChar))
    (by
      ext δ
      change ((quadraticSignChar P R δ.1 * (r₁.simChar δ.1 * r₂.simChar δ.1) : Rˣ) : R) =
        ((r₁.simChar δ.1 * r₂.simChar δ.1 : Rˣ) : R)
      rw [quadraticSignChar_coe_kerSubgroup, one_mul])
    (by
      change quadraticSignChar P R P.conjElem *
          (r₁.simChar P.conjElem * r₂.simChar P.conjElem) =
        chtMultiplierSign (s₁ * s₂) R
      rw [quadraticSignChar_conjElem, hs₁, hs₂, chtMultiplierSign, chtMultiplierSign,
        chtMultiplierSign, neg_mul_neg, ← pairingScalar_mul, neg_one_mul])

/-- Tensor product of two involutive polarized Galois lifts multiplies their `PolarizedSign`s
(`orthogonal * s = s`, `symplectic * symplectic = orthogonal`). -/
theorem tensor_bellaiche_sign_law {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (r₁ : PolarizedGaloisHom P n₁ R) (r₂ : PolarizedGaloisHom P n₂ R)
    (hc : P.conjElem ^ 2 = 1) (s₁ s₂ : PolarizedSign)
    (hs₁ : HasBellaicheSign r₁ s₁) (hs₂ : HasBellaicheSign r₂ s₂) :
    HasBellaicheSign (tensorPolarizedLift r₁ r₂ hc s₁ s₂ hs₁ hs₂) (s₁ * s₂) := by
  simpa [tensorPolarizedLift, PolarizedMatrixRep.tensor_sign] using
    hasBellaicheSign_ofPolarizedMatrixRep
      ((toPolarizedMatrixRep r₁ hc s₁ hs₁).tensor (toPolarizedMatrixRep r₂ hc s₂ hs₂)) hc
      (quadraticSignChar P R * (r₁.simChar * r₂.simChar)) _ _

/-- Symmetric-square $\mathrm{Sym}^2 : \mathrm{GL}_2(K) \to \mathrm{GL}_3(K)$ lift of any
$2$-dimensional `.symplectic` Galois lift into `PolarizedGaloisHom P 3 K`. -/
@[expose] def sym2PolarizedLift3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (r : PolarizedGaloisHom P 2 K) (hc : P.conjElem ^ 2 = 1)
    (hs : HasBellaicheSign r .symplectic) : PolarizedGaloisHom P 3 K :=
  ofPolarizedMatrixRep
    ((toPolarizedMatrixRep r hc .symplectic hs).sym2Polarized h2
      (toPolarizedMatrixRep_sign r hc .symplectic hs)) hc
    (quadraticSignChar P K * r.simChar ^ 2)
    (by
      ext δ
      change ((quadraticSignChar P K δ.1 * r.simChar δ.1 ^ 2 : Kˣ) : K) =
        ((r.simChar δ.1 ^ 2 : Kˣ) : K)
      rw [quadraticSignChar_coe_kerSubgroup, one_mul])
    (by
      have hν : r.simChar P.conjElem = 1 := (hasBellaicheSign_symplectic_iff r).mp hs
      change quadraticSignChar P K P.conjElem * r.simChar P.conjElem ^ 2 = -1
      rw [quadraticSignChar_conjElem, hν, one_pow, mul_one])

/-- Symmetric square $\mathrm{Sym}^2 : \mathrm{GL}_2(K) \to \mathrm{GL}_3(K)$ converts any
$2$-dimensional `.symplectic` Galois lift (`ν(r(c)) = +1`, Lie fixed dimension $3$) into a
$3$-dimensional `.orthogonal` Galois lift (`ν(r(c)) = -1`, Lie fixed dimension $3$). -/
theorem sym2_lifts_symplectic_to_orthogonal_three {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (r : PolarizedGaloisHom P 2 K) (hc : P.conjElem ^ 2 = 1)
    (hs : HasBellaicheSign r .symplectic) :
    let r3 := sym2PolarizedLift3 h2 r hc hs
    HasBellaicheSign r3 .orthogonal ∧ r3.simChar P.conjElem = -1 ∧
      Module.finrank K (chtAdjointFixed r3.conjMat) = 3 := by
  intro r3
  have horth : HasBellaicheSign r3 .orthogonal := by
    have h := hasBellaicheSign_ofPolarizedMatrixRep
      ((toPolarizedMatrixRep r hc .symplectic hs).sym2Polarized h2
        (toPolarizedMatrixRep_sign r hc .symplectic hs)) hc
      (quadraticSignChar P K * r.simChar ^ 2)
      (by
        ext δ
        change ((quadraticSignChar P K δ.1 * r.simChar δ.1 ^ 2 : Kˣ) : K) =
          ((r.simChar δ.1 ^ 2 : Kˣ) : K)
        rw [quadraticSignChar_coe_kerSubgroup, one_mul])
      (by
        have hν : r.simChar P.conjElem = 1 := (hasBellaicheSign_symplectic_iff r).mp hs
        change quadraticSignChar P K P.conjElem * r.simChar P.conjElem ^ 2 = -1
        rw [quadraticSignChar_conjElem, hν, one_pow, mul_one])
    exact h
  have hν3 : r3.simChar P.conjElem = -1 := (hasBellaicheSign_orthogonal_iff r3).mp horth
  exact ⟨horth, hν3, r3.finrank_chtAdjointFixed_of_orth hc h2 hν3⟩

end FunctorialSignCalculus

/-! ### 4. Hodge–Tate Weight Parity and BLGGT Odd-Dimension Cyclotomic Twist Synthesis -/

section HodgeTateGaloisSynthesis

/-- Bundled regular conjugate-self-dual Hodge–Tate profile over a CM place involution `I`,
recording the purity weight `w : ℤ`, regular profile `h : HodgeTateProfile ι n`, and CHT
dominant weight preimage via `chtDominantProfileEquivRegularHT`. -/
structure PolarizedHodgeTate (ι : Type*) (n : ℕ) where
  /-- Complex-conjugation involution on embeddings `ι`. -/
  cmInv : CMPlaceInvolution ι
  /-- Purity weight `w : ℤ` satisfying `h τ i + h (cmInv.conj τ) (rev i) = w`. -/
  purityWeight : ℤ
  /-- Underlying Hodge–Tate weight profile `ι → Fin n → ℤ`. -/
  profile : HodgeTateProfile ι n
  /-- Regularity (`StrictMono` at every embedding `τ : ι`). -/
  regular : IsRegularHT profile
  /-- Conjugate-self-duality of purity weight `purityWeight`. -/
  conjSelfDual : IsConjugateSelfDualHT cmInv purityWeight profile

/-- Canonical CHT dominant weight tuple `ι → Fin n → ℤ` (`Antitone` at each embedding)
extracted from `B : PolarizedHodgeTate ι n` via `chtDominantProfileEquivRegularHT`. -/
@[expose] def PolarizedHodgeTate.dominantWeight {ι : Type*} {n : ℕ}
    (B : PolarizedHodgeTate ι n) : ι → Fin n → ℤ :=
  ((chtDominantProfileEquivRegularHT ι n).symm ⟨B.profile, B.regular⟩).1

@[simp]
theorem PolarizedHodgeTate.chtProfileToHT_dominantWeight {ι : Type*} {n : ℕ}
    (B : PolarizedHodgeTate ι n) :
    chtProfileToHT B.dominantWeight = B.profile :=
  chtProfileToHT_htProfileToCHT B.profile

/-- Dominant-weight property (`IsCHTDominantWeight`) at every embedding `τ : ι`. -/
theorem PolarizedHodgeTate.isCHTDominantWeight_dominantWeight {ι : Type*} {n : ℕ}
    (B : PolarizedHodgeTate ι n) (τ : ι) :
    IsCHTDominantWeight (B.dominantWeight τ) :=
  ((chtDominantProfileEquivRegularHT ι n).symm ⟨B.profile, B.regular⟩).2 τ

/-- Elliptic-curve ($n = 2, w = 1$) `PolarizedHodgeTate` example. -/
@[expose] def ellipticCurvePolarHT : PolarizedHodgeTate Bool 2 where
  cmInv := boolCMInvolution
  purityWeight := 1
  profile := ellipticCurveHTProfile
  regular := by
    intro τ i j hij
    cases τ
    · fin_cases i
      · fin_cases j
        · exact absurd hij (lt_irrefl 0)
        · decide
      · fin_cases j
        · exact absurd hij (not_lt_of_ge (by decide))
        · exact absurd hij (lt_irrefl 1)
    · fin_cases i
      · fin_cases j
        · exact absurd hij (lt_irrefl 0)
        · decide
      · fin_cases j
        · exact absurd hij (not_lt_of_ge (by decide))
        · exact absurd hij (lt_irrefl 1)
  conjSelfDual := by
    intro τ i
    cases τ
    · fin_cases i
      · decide
      · decide
    · fin_cases i
      · decide
      · decide

/-- Ramanujan $\Delta$ ($n = 2, w = 11$) `PolarizedHodgeTate` example. -/
@[expose] def ramanujanDeltaPolarHT : PolarizedHodgeTate Bool 2 where
  cmInv := boolCMInvolution
  purityWeight := 11
  profile := ramanujanDeltaHTProfile
  regular := by
    intro τ i j hij
    cases τ
    · fin_cases i
      · fin_cases j
        · exact absurd hij (lt_irrefl 0)
        · decide
      · fin_cases j
        · exact absurd hij (not_lt_of_ge (by decide))
        · exact absurd hij (lt_irrefl 1)
    · fin_cases i
      · fin_cases j
        · exact absurd hij (lt_irrefl 0)
        · decide
      · fin_cases j
        · exact absurd hij (not_lt_of_ge (by decide))
        · exact absurd hij (lt_irrefl 1)
  conjSelfDual := by
    intro τ i
    cases τ
    · fin_cases i
      · decide
      · decide
    · fin_cases i
      · decide
      · decide

/-- Rank-$3$ canonical CHT ($n = 3, w = 2$) `PolarizedHodgeTate` example. -/
@[expose] def standardRankThreePolarHT : PolarizedHodgeTate Bool 3 where
  cmInv := boolCMInvolution
  purityWeight := 2
  profile := standardCHTThreeBool
  regular := fun _ _ _ hij ↦ Int.ofNat_lt.mpr hij
  conjSelfDual := by
    intro τ i
    cases τ
    · fin_cases i
      · decide
      · decide
      · decide
    · fin_cases i
      · decide
      · decide
      · decide

/-- **BLGGT §2.1 Odd-Dimension Galois & Cyclotomic-CM Twist Theorem**:
let `K` be a characteristic-zero field, `P.conjElem ^ 2 = 1`, `Odd n`, and let
`B : PolarizedHodgeTate ι n` have a parallel embedding `B.profile (B.cmInv.conj τ) =
B.profile τ`. For any `r : PolarizedGaloisHom P n K` whose odd-coset multiplier matches
`(r.simChar P.conjElem : K) = (cyclotomicCMSign B.purityWeight m : K)`, `Even B.purityWeight`
holds, `m = 0` is obstructed, `Odd m` (`m ≠ 0`) is forced, `HasBellaicheSign r .orthogonal`
holds, and the Lie tangent fixed dimension equals `n * (n - 1) / 2`. -/
theorem blggt_polarized_galois_cyclotomic_twist {Γ ι : Type*} [Group Γ]
    {P : QuadraticCharPair Γ} {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (hc : P.conjElem ^ 2 = 1) (hodd : Odd n)
    (B : PolarizedHodgeTate ι n) {τ : ι}
    (hpar : B.profile (B.cmInv.conj τ) = B.profile τ)
    (r : PolarizedGaloisHom P n K) (m : ℤ)
    (hcm : ((r.simChar P.conjElem : Kˣ) : K) = (cyclotomicCMSign B.purityWeight m : K)) :
    Even B.purityWeight ∧ cyclotomicCMSign B.purityWeight 0 = 1 ∧ Odd m ∧ m ≠ 0 ∧
      HasBellaicheSign r .orthogonal ∧
      Module.finrank K (chtAdjointFixed r.conjMat) = n * (n - 1) / 2 := by
  have hblggt := blggt_odd_dim_cyclotomic_twist_necessity hodd B.conjSelfDual hpar
  have hB_tr :
      r.pairingMat.1.transpose = (-cyclotomicCMSign B.purityWeight m) • r.pairingMat.1 := by
    have h1 := r.pairingMat_transpose_eq hc
    rw [hcm, ← Int.cast_neg, Int.cast_smul_eq_zsmul] at h1
    exact h1
  have hdet_unit : IsUnit r.pairingMat.1.det :=
    (Matrix.isUnit_iff_isUnit_det r.pairingMat.1).mp r.pairingMat.isUnit
  have hm_odd : Odd m := hblggt.2.2.2 m r.pairingMat.1 hdet_unit hB_tr
  have hm_ne : m ≠ 0 := by
    rintro rfl
    rcases hm_odd with ⟨k, hk⟩
    omega
  have horth : HasBellaicheSign r .orthogonal :=
    (hasBellaicheSign_orthogonal_iff r).mpr (r.odd_dim_sign_rigidity hc hodd two_ne_zero).1
  exact ⟨hblggt.1, hblggt.2.1, hm_odd, hm_ne, horth,
    r.finrank_chtAdjointFixed_odd_dim hc hodd two_ne_zero⟩

end HodgeTateGaloisSynthesis

/-! ### 5. Dihedral vs. Quaternionic Realizations and Four-Way Hypothesis Sharpness -/

section DihedralQuaternionAndSharpness

/-- Bridge between `DihedralQuaternionSigns` ($D_8$ vs. $Q_8$ induced representations over
$\mathbb{C}$) and `PolarizedSign` (`pairingScalar` and `chtMultiplierSign`): passing from $D_8$
($t^2 = 1$) to $Q_8$ ($j^2 = -1$, unimodular $\mathrm{SL}_2(\mathbb{C})$ embedding) flips
`.orthogonal` and `.symplectic` across both trivial and quadratic-sign multipliers. -/
theorem dihedral_quaternion_bellaiche_synthesis :
    (DihedralQuaternionSigns.inducedSign DihedralQuaternionSigns.dihedralComplexInd 1 =
        pairingScalar .orthogonal ℂ ∧
      DihedralQuaternionSigns.chtConjMultiplier DihedralQuaternionSigns.dihedralComplexInd 1 =
        chtMultiplierSign .orthogonal ℂ) ∧
    (DihedralQuaternionSigns.inducedSign DihedralQuaternionSigns.dihedralComplexInd
        (DihedralQuaternionSigns.quadSignChar ℂ DihedralQuaternionSigns.dihedralEta) =
        pairingScalar .symplectic ℂ ∧
      DihedralQuaternionSigns.chtConjMultiplier DihedralQuaternionSigns.dihedralComplexInd
        (DihedralQuaternionSigns.quadSignChar ℂ DihedralQuaternionSigns.dihedralEta) =
        chtMultiplierSign .symplectic ℂ) ∧
    (DihedralQuaternionSigns.inducedSign DihedralQuaternionSigns.quaternionComplexInd 1 =
        pairingScalar .symplectic ℂ ∧
      DihedralQuaternionSigns.chtConjMultiplier DihedralQuaternionSigns.quaternionComplexInd 1 =
        chtMultiplierSign .symplectic ℂ ∧
      Function.Injective DihedralQuaternionSigns.quaternionSL2Rep) ∧
    (DihedralQuaternionSigns.inducedSign DihedralQuaternionSigns.quaternionComplexInd
        (DihedralQuaternionSigns.quadSignChar ℂ DihedralQuaternionSigns.quaternionEta) =
        pairingScalar .orthogonal ℂ ∧
      DihedralQuaternionSigns.chtConjMultiplier DihedralQuaternionSigns.quaternionComplexInd
        (DihedralQuaternionSigns.quadSignChar ℂ DihedralQuaternionSigns.quaternionEta) =
        chtMultiplierSign .orthogonal ℂ) := by
  have hd1 := DihedralQuaternionSigns.dihedral_trivialMultiplier_orthogonal_regime
  have hd2 := DihedralQuaternionSigns.dihedral_signMultiplier_symplectic_regime
  have hq1 := DihedralQuaternionSigns.quaternion_trivialMultiplier_symplectic_regime
  have hq2 := DihedralQuaternionSigns.quaternion_signMultiplier_orthogonal_regime
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, DihedralQuaternionSigns.injective_quaternionSL2Rep⟩,
    ⟨?_, ?_⟩⟩
  · simpa using hd1.1
  · simpa using hd1.2.2.1
  · simpa using hd2.1
  · simpa using hd2.2.2.1
  · simpa using hq1.1
  · simpa using hq1.2.2.1
  · simpa using hq2.1
  · simpa using hq2.2.2.1

/-- Concrete verification of `PolarizedHodgeTate` dominant weights on elliptic curves
(`![0, 0]`), Ramanujan $\Delta$ (`![10, 0]`), and rank $3$ (`![0, 0, 0]`), together with
rational dihedral lifts of orthogonal and symplectic signs. -/
theorem concrete_polar_ht_dominant_weights :
    ellipticCurvePolarHT.dominantWeight true = ![0, 0] ∧
      ramanujanDeltaPolarHT.dominantWeight true = ![10, 0] ∧
      standardRankThreePolarHT.dominantWeight true = ![0, 0, 0] ∧
      HasBellaicheSign (dihedralFourOrthLift ℚ) .orthogonal ∧
      HasBellaicheSign dihedralSympLiftRat .symplectic := by
  refine ⟨?_, ?_, ?_, ?_, hasBellaicheSign_canonicalSympLift2 (dihedralReflectionPair 4) ℚ⟩
  · ext j
    fin_cases j
    · rfl
    · rfl
  · ext j
    fin_cases j
    · rfl
    · rfl
  · ext j
    fin_cases j
    · rfl
    · rfl
    · rfl
  · rw [hasBellaicheSign_orthogonal_iff]
    exact dihedralFourOrthLift_rat_faithful_and_finrank.2.1

/-- **Four-Way Hypothesis Sharpness Suite for the Bellaïche–BLGGT Sign Dichotomy**:
1. **Reducibility (`¬ IsSchurIrreducible`)**: reducible $D_8$ trivial induction over $\mathbb{Q}$
   simultaneously admits both orthogonal and symplectic pairings for the same multiplier.
2. **Characteristic $2$ (`(2 : ZMod 2) = 0`)**: `.orthogonal` and `.symplectic` signs coincide on
   the same odd-dimensional ($n = 1$) lift.
3. **Non-involutive $c^2 \neq 1$**: on $\mathbb{Z}/4\mathbb{Z}$, odd dimension $n = 1$ over
   $\mathbb{Z}$ (`2 ≠ 0`) realizes `.symplectic` sign (`simChar c = +1`).
4. **Non-parallel CM Hodge–Tate profile**: in odd dimension $n = 1$, `cmHeckeCharHTProfile` is
   regular and conjugate-self-dual of odd purity weight $w = 1$ (`¬ Even 1`) because it is not
   parallel across complex conjugation. -/
theorem bellaiche_four_way_sharpness :
    (DihedralQuaternionSigns.IsOrthogonalPairing
        (DihedralQuaternionSigns.quadInducedRep DihedralQuaternionSigns.dihedralTrivialInd)
        (DihedralQuaternionSigns.quadSignChar ℚ DihedralQuaternionSigns.dihedralEta)
        (Matrix.of ![![(1 : ℚ), 0], ![0, -1]]) ∧
      DihedralQuaternionSigns.IsSymplecticPairing
        (DihedralQuaternionSigns.quadInducedRep DihedralQuaternionSigns.dihedralTrivialInd)
        (DihedralQuaternionSigns.quadSignChar ℚ DihedralQuaternionSigns.dihedralEta)
        (DihedralQuaternionSigns.inducedPairingMat DihedralQuaternionSigns.dihedralTrivialInd
          (DihedralQuaternionSigns.quadSignChar ℚ DihedralQuaternionSigns.dihedralEta))) ∧
    (HasBellaicheSign (canonicalOrthLift (dihedralReflectionPair 4) 1 (ZMod 2)) .orthogonal ∧
      HasBellaicheSign (canonicalOrthLift (dihedralReflectionPair 4) 1 (ZMod 2)) .symplectic) ∧
    (Odd 1 ∧ zmodFourQuadraticCharPair.conjElem ^ 2 ≠ 1 ∧
      HasBellaicheSign zmodFourOrderFourLift1 .symplectic) ∧
    (IsRegularHT cmHeckeCharHTProfile ∧
      IsConjugateSelfDualHT boolCMInvolution 1 cmHeckeCharHTProfile ∧
      ¬ IsParallelProfile boolCMInvolution cmHeckeCharHTProfile ∧ ¬ Even (1 : ℤ)) := by
  refine ⟨DihedralQuaternionSigns.dihedralTrivial_both_orthogonal_and_symplectic, ⟨?_, ?_⟩,
    ⟨⟨0, rfl⟩, sharpness_non_involutive_odd_dim.2.2.1, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact hasBellaicheSign_canonicalOrthLift (dihedralReflectionPair 4) 1 (ZMod 2)
  · rw [hasBellaicheSign_symplectic_iff]
    exact sharpness_char_two_sign_collapse.2.2.2.2
  · rw [hasBellaicheSign_symplectic_iff]
    exact sharpness_non_involutive_odd_dim.2.2.2
  · intro τ i j hij
    exact absurd hij (Subsingleton.elim i j ▸ lt_irrefl i)
  · intro τ i
    cases τ
    · fin_cases i
      · decide
    · fin_cases i
      · decide
  · intro hpar
    have h0 := congrFun (hpar true) 0
    exact absurd h0 (by decide)
  · rintro ⟨k, hk⟩
    omega

end DihedralQuaternionAndSharpness

end GaloisRepresentations.BellaicheSignDichotomy
