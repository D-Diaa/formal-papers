module

public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.HermitianFourierExpansion
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.CanonicalAutomorphyFactor
public import PaperLib.NumberTheory.ModularForms.SiegelTheta.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Ring

/-!
# Algebraic Fourier–Jacobi Expansions, CM Lattices, and Heisenberg Theta Coefficients

This module develops CM Hermitian lattices over CM fields `K/F`, localizations `O_{K,(p)}`
and general subrings `R ⊆ ℂ`, CM base change on `GU(r, s)`, Fourier–Jacobi expansions on
general-signature unitary tube domains `UnitaryTubeSpace γ₀` and `SiegelPicardDomain T₀`,
`[0, 1]^d` torus inversion, strip-boundedness Koecher positivity, Heisenberg theta cocycle
identities, subring closure of algebraic Fourier–Jacobi expansions, and the explicit holomorphic
`GU(2, 1)` Heisenberg theta series `picard21Theta`.

All results are proved strictly from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.HermitianModular.IsCMHermitian`,
  `PaperLib.HermitianModular.IsCMHermitianPosSemidef`,
  `PaperLib.HermitianModular.IsCMHermitianPosDef`,
  `PaperLib.HermitianModular.cmDualLattice`,
  `PaperLib.HermitianModular.fractionRingLocalizedToComplex`,
  `PaperLib.HermitianModular.cmTubeGUPosMap`:
  CM Hermitian matrices, CM trace dual lattices, canonical embeddings `O_{K,(p)} →+* ℂ`, and
  base change of CM unitary similitude groups on `skewTubeForm`.
* `PaperLib.HermitianModular.vaddTubeHermitian`,
  `PaperLib.HermitianModular.tubeSubdomainEmbedSpace`:
  Hermitian shifts and `HermitianUpperHalfSpace` boundary embeddings into `UnitaryTubeSpace`.
* `PaperLib.HermitianModular.HasTubeFourierJacobiExpansion`,
  `PaperLib.HermitianModular.HasTubeUnboundedFourierJacobiExpansion`,
  `PaperLib.HermitianModular.HasSiegelPicardFourierJacobiExpansion`,
  `PaperLib.HermitianModular.IsBoundedOnTubeStrip`:
  Fourier–Jacobi `q`-expansions on `UnitaryTubeSpace` and `SiegelPicardDomain`.
* `PaperLib.HermitianModular.IsHeisenbergThetaCoeff`,
  `PaperLib.HermitianModular.tubeFourierJacobiConvolution`,
  `PaperLib.HermitianModular.HasTubeSubringFourierJacobiExpansion`:
  Heisenberg theta transformation law, convolution, and subring-valued Fourier–Jacobi
  coefficients.
* `PaperLib.HermitianModular.picard21Theta`:
  explicit holomorphic `GU(2, 1)` Heisenberg theta series.

## Main results

* `PaperLib.HermitianModular.tubeFourierJacobiInversion`,
  `PaperLib.HermitianModular.tubeFourierJacobiCoeff_unique`:
  torus `[0, 1]^d` inversion and uniqueness of Fourier–Jacobi coefficients.
* `PaperLib.HermitianModular.tubeFourierJacobi_posSemidef_of_bounded`:
  Koecher positivity for strip-bounded Fourier–Jacobi expansions on unitary tubes.
* `PaperLib.HermitianModular.hasHermitianFourierExpansion_tubeSubdomainEmbed`:
  restriction to `w = 0` recovers the Hermitian Fourier expansion on `H_s`.
* `PaperLib.HermitianModular.isHeisenbergThetaCoeff_of_tubeHeisenberg_invariant`:
  derivation of the exact Heisenberg theta cocycle from `TubeHeisenberg` invariance.
* `PaperLib.HermitianModular.hasTubeFourierJacobiExpansion_mul`,
  `PaperLib.HermitianModular.tubeFourierJacobi_subring_closed`:
  `R`-subalgebra closure of Fourier–Jacobi expansions.
* `PaperLib.HermitianModular.differentiable_picard21Theta`,
  `PaperLib.HermitianModular.picard21Theta_gaussianInt_cocycle`,
  `PaperLib.HermitianModular.picard21Theta_zero_ne_zero`:
  holomorphicity, Gaussian-lattice Heisenberg theta cocycle, and nonvanishing witness on
  `GU(2, 1)`.

## References

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Reg. Conf. Ser. Math. 93,
  Amer. Math. Soc., 1997, ISBN 978-0-8218-0574-9.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Math. Surveys Monogr. 82,
  Amer. Math. Soc., 2000, ISBN 978-0-8218-2671-3.
* M. Harris, *Arithmetic vector bundles and automorphic forms on Shimura varieties. I*,
  Invent. Math. 82 (1985), 151–189, doi:10.1007/BF01394784.
-/

public section

noncomputable section

open Matrix
open UnitarySimilitude
open PaperLib.UnitarySimilitude
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace PaperLib.HermitianModular

/-! ### 1. CM Hermitian Matrices, Localized Subrings `O_{K,(p)} ⊆ ℂ`, and CM `GU(r, s)` -/

section CMHermitian

/-- A matrix over a CM field `K` is `φ`-Hermitian if its image under `φ : K →+* ℂ` is
Hermitian. -/
def IsCMHermitian {K I : Type*} [Field K] (φ : K →+* ℂ) (β : Matrix I I K) : Prop :=
  (β.map φ).IsHermitian

/-- A matrix over a CM field `K` is `φ`-positive semidefinite if its `φ`-image is positive
semidefinite over `ℂ`. -/
def IsCMHermitianPosSemidef {K I : Type*} [Field K] (φ : K →+* ℂ) (β : Matrix I I K) : Prop :=
  (β.map φ).PosSemidef

/-- A matrix over a CM field `K` is `φ`-positive definite if its `φ`-image is positive definite
over `ℂ`. -/
def IsCMHermitianPosDef {K I : Type*} [Field K] (φ : K →+* ℂ) (β : Matrix I I K) : Prop :=
  (β.map φ).PosDef

theorem IsCMHermitian.zero {K I : Type*} [Field K] (φ : K →+* ℂ) :
    IsCMHermitian φ (0 : Matrix I I K) := by
  unfold IsCMHermitian
  rw [Matrix.map_zero _ φ.map_zero]
  exact Matrix.isHermitian_zero

theorem IsCMHermitian.add {K I : Type*} [Field K] {φ : K →+* ℂ} {β₁ β₂ : Matrix I I K}
    (h₁ : IsCMHermitian φ β₁) (h₂ : IsCMHermitian φ β₂) : IsCMHermitian φ (β₁ + β₂) := by
  unfold IsCMHermitian at h₁ h₂ ⊢
  rw [Matrix.map_add _ φ.map_add]
  exact Matrix.IsHermitian.add h₁ h₂

theorem IsCMHermitian.neg {K I : Type*} [Field K] {φ : K →+* ℂ} {β : Matrix I I K}
    (h : IsCMHermitian φ β) : IsCMHermitian φ (-β) := by
  unfold IsCMHermitian at h ⊢
  rw [Matrix.map_neg _ φ.map_neg]
  exact Matrix.IsHermitian.neg h

/-- Additive subgroup of `φ`-Hermitian matrices over `K`. -/
def cmHermitianSubgroup {K : Type*} [Field K] (φ : K →+* ℂ) (I : Type*) :
    AddSubgroup (Matrix I I K) where
  carrier := {β | IsCMHermitian φ β}
  zero_mem' := IsCMHermitian.zero φ
  add_mem' := IsCMHermitian.add
  neg_mem' := IsCMHermitian.neg

@[simp, grind =] theorem mem_cmHermitianSubgroup_iff {K I : Type*} [Field K] (φ : K →+* ℂ)
    {β : Matrix I I K} : β ∈ cmHermitianSubgroup φ I ↔ IsCMHermitian φ β := Iff.rfl

private def matrixMapAddHom {K I : Type*} [Field K] (φ : K →+* ℂ) :
    Matrix I I K →+ Matrix I I ℂ where
  toFun X := X.map φ
  map_zero' := Matrix.map_zero _ φ.map_zero
  map_add' _ _ := by ext i j; simp

/-- Image of a lattice `L_K ≤ M_I(K)` inside `M_I(ℂ)` under `φ : K →+* ℂ`. -/
def cmHermitianLatticeMap {K I : Type*} [Field K] (φ : K →+* ℂ)
    (L_K : AddSubgroup (Matrix I I K)) : AddSubgroup (Matrix I I ℂ) :=
  L_K.map (matrixMapAddHom φ)

theorem mem_cmHermitianLatticeMap_iff {K I : Type*} [Field K] (φ : K →+* ℂ)
    {L_K : AddSubgroup (Matrix I I K)} {X : Matrix I I ℂ} :
    X ∈ cmHermitianLatticeMap φ L_K ↔ ∃ X₀ ∈ L_K, X₀.map φ = X := Iff.rfl

theorem map_mem_cmHermitianLatticeMap {K I : Type*} [Field K] (φ : K →+* ℂ)
    {L_K : AddSubgroup (Matrix I I K)} {X₀ : Matrix I I K} (hX₀ : X₀ ∈ L_K) :
    X₀.map φ ∈ cmHermitianLatticeMap φ L_K := ⟨X₀, hX₀, rfl⟩

/-- Trace dual lattice in `M_I(K)` with respect to `L_K` under `φ : K →+* ℂ`. -/
def cmDualLattice {K I : Type*} [Field K] [Fintype I] (φ : K →+* ℂ)
    (L_K : AddSubgroup (Matrix I I K)) : AddSubgroup (Matrix I I K) :=
  (hermitianDualLattice (cmHermitianLatticeMap φ L_K)).comap (matrixMapAddHom φ)

@[simp, grind =] theorem mem_cmDualLattice_iff {K I : Type*} [Field K] [Fintype I] (φ : K →+* ℂ)
    {L_K : AddSubgroup (Matrix I I K)} {β : Matrix I I K} :
    β ∈ cmDualLattice φ L_K ↔ β.map φ ∈ hermitianDualLattice (cmHermitianLatticeMap φ L_K) :=
  Iff.rfl

/-- Canonical embedding `Localization.AtPrime p →+* ℂ` for a domain `A` with fraction field `K`,
embedding `φ : K →+* ℂ`, and prime ideal `p : Ideal A` (covering both `O_{K,(p)} →+* ℂ` and
`ℤ_{(p)} →+* ℂ`). -/
def fractionRingLocalizedToComplex {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (φ : K →+* ℂ) (p : Ideal A) [p.IsPrime] :
    Localization.AtPrime p →+* ℂ :=
  φ.comp <| IsLocalization.lift (M := p.primeCompl) (S := Localization.AtPrime p)
    (g := algebraMap A K) fun y ↦
      IsUnit.mk0 (algebraMap A K y.1) fun hy ↦ y.2 <| by
        have hy0 : (y.1 : A) = 0 :=
          IsFractionRing.injective A K (by simpa [RingHom.map_zero] using hy)
        rw [hy0]
        exact p.zero_mem

theorem fractionRingLocalizedToComplex_algebraMap {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (φ : K →+* ℂ) (p : Ideal A) [p.IsPrime]
    (a : A) :
    fractionRingLocalizedToComplex φ p (algebraMap A (Localization.AtPrime p) a) =
      φ (algebraMap A K a) := by
  simp [fractionRingLocalizedToComplex, IsLocalization.lift_eq]

/-- Subring of `ℂ` cut out by the image of a ring homomorphism `ι : R₀ →+* ℂ` (such as
`O_{K,(p)} →+* ℂ` or `ℤ_{(p)} →+* ℂ`). -/
def ringHomImageSubring {R₀ : Type*} [CommRing R₀] (ι : R₀ →+* ℂ) : Subring ℂ :=
  ι.range

theorem mem_ringHomImageSubring_iff {R₀ : Type*} [CommRing R₀] (ι : R₀ →+* ℂ)
    {z : ℂ} : z ∈ ringHomImageSubring ι ↔ ∃ r : R₀, ι r = z := Iff.rfl

@[simp] theorem ringHom_mem_ringHomImageSubring {R₀ : Type*} [CommRing R₀] (ι : R₀ →+* ℂ)
    (r : R₀) : ι r ∈ ringHomImageSubring ι := ⟨r, rfl⟩

private lemma skewTubeForm_map {s t K : Type*} [DecidableEq s] [Field K] [StarRing K]
    (φ : K →+* ℂ) (γ_K : Matrix t t K) :
    (skewTubeForm s γ_K).map φ = skewTubeForm s (γ_K.map φ) := by
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [skewTubeForm_def, tubeTopIncl_def, Matrix.one_apply]

/-- Positive-similitude CM unitary subgroup `GU^+(S_{γ_K})(K)` relative to `φ : K →+* ℂ`. -/
def cmTubeGUPos (s : Type*) {t K : Type*} [Fintype s] [DecidableEq s] [Nonempty s] [Fintype t]
    [DecidableEq t] [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K]
    (φ : K →+* ℂ) (γ_K : Matrix t t K) : Subgroup (GU (skewTubeForm s γ_K)) where
  carrier := {g | 0 < (φ (similitude (skewTubeForm s γ_K) g : K)).re}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have ha_im := im_complexEmbedding_similitude (skewTubeForm s γ_K) φ a
    have hb_im := im_complexEmbedding_similitude (skewTubeForm s γ_K) φ b
    change 0 < (φ (similitude (skewTubeForm s γ_K) (a * b) : K)).re
    rw [similitude_mul, Units.val_mul, map_mul, Complex.mul_re, ha_im, hb_im, mul_zero, sub_zero]
    exact mul_pos ha hb
  inv_mem' {a} ha := by
    have ha_im := im_complexEmbedding_similitude (skewTubeForm s γ_K) φ a
    have ha_eq : φ (similitude (skewTubeForm s γ_K) a : K) =
        ((φ (similitude (skewTubeForm s γ_K) a : K)).re : ℂ) := Complex.ext rfl ha_im
    change 0 < (φ (similitude (skewTubeForm s γ_K) a⁻¹ : K)).re
    rw [similitude_inv, Units.val_inv_eq_inv_val, map_inv₀, ha_eq, ← Complex.ofReal_inv,
      Complex.ofReal_re]
    exact inv_pos.mpr ha

@[simp, grind =] theorem mem_cmTubeGUPos_iff (s : Type*) {t K : Type*} [Fintype s] [DecidableEq s]
    [Nonempty s] [Fintype t] [DecidableEq t] [Field K] [CharZero K] [Algebra.IsIntegral ℚ K]
    [NumberField.IsCMField K] (φ : K →+* ℂ) (γ_K : Matrix t t K)
    {g : GU (skewTubeForm s γ_K)} :
    g ∈ cmTubeGUPos s φ γ_K ↔ 0 < (φ (similitude (skewTubeForm s γ_K) g : K)).re := Iff.rfl

/-- CM base-change homomorphism `cmTubeGUPos s φ γ_K →* GUPos (skewTubeForm s (γ_K.map φ))`
associated to a complex embedding `φ : K →+* ℂ`. -/
def cmTubeGUPosMap (s : Type*) {t K : Type*} [Fintype s] [DecidableEq s] [Nonempty s] [Fintype t]
    [DecidableEq t] [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K]
    (φ : K →+* ℂ) (γ_K : Matrix t t K) :
    cmTubeGUPos s φ γ_K →* GUPos (skewTubeForm s (γ_K.map φ)) where
  toFun g :=
    let g0 := cmGUMap φ (skewTubeForm s γ_K) g.1
    let μ : ℂˣ := Units.map (cmStarRingHom φ : K →* ℂ) (similitude (skewTubeForm s γ_K) g.1)
    have hμ_im : (μ : ℂ).im = 0 := by
      simp [μ, cmStarRingHom_apply, im_complexEmbedding_similitude]
    have hμ_star : star (μ : ℂ) = μ := Complex.conj_eq_iff_im.mpr hμ_im
    have hsim : (g0.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) * skewTubeForm s (γ_K.map φ) *
        (g0.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)ᴴ =
        (μ : ℂ) • skewTubeForm s (γ_K.map φ) := by
      have hm := congrArg (Matrix.map · φ) (mul_form_mul_conjTranspose g.1)
      have hmap_conj : ((g.1.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) K).map φ)ᴴ =
          ((g.1.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) K)ᴴ).map φ := by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def]
        exact (NumberField.IsCMField.complexEmbedding_complexConj K φ _).symm
      have hmap_smul : ((similitude (skewTubeForm s γ_K) g.1 : K) • skewTubeForm s γ_K).map φ =
          (μ : ℂ) • skewTubeForm s (γ_K.map φ) := by
        rw [← skewTubeForm_map φ γ_K]; ext i j; simp [μ, cmStarRingHom_apply]
      rw [coe_cmGUMap, hmap_conj, ← skewTubeForm_map φ γ_K, ← Matrix.map_mul, ← Matrix.map_mul,
        hm, hmap_smul, skewTubeForm_map]
    let g2 : GU (skewTubeForm s (γ_K.map φ)) := ⟨g0.1, mem_GU_iff.mpr ⟨μ, hμ_star, hsim⟩⟩
    have hpos : 0 < (φ (similitude (skewTubeForm s γ_K) g.1 : K)).re := g.2
    ⟨g2, by
      rw [mem_GUPos_iff, (similitude_eq_iff g2 μ).mpr hsim]
      simpa only [μ, Units.coe_map, MonoidHom.coe_ofClass, cmStarRingHom_apply] using hpos⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun x : GU ((skewTubeForm s γ_K).map φ) ↦ x.1)
      (map_one (cmGUMap φ (skewTubeForm s γ_K)))
  map_mul' a b := by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun x : GU ((skewTubeForm s γ_K).map φ) ↦ x.1)
      (map_mul (cmGUMap φ (skewTubeForm s γ_K)) a.1 b.1)

@[simp, grind =] theorem coe_cmTubeGUPosMap (s : Type*) {t K : Type*} [Fintype s] [DecidableEq s]
    [Nonempty s] [Fintype t] [DecidableEq t] [Field K] [CharZero K] [Algebra.IsIntegral ℚ K]
    [NumberField.IsCMField K] (φ : K →+* ℂ) (γ_K : Matrix t t K)
    (g : cmTubeGUPos s φ γ_K) :
    ((cmTubeGUPosMap s φ γ_K g).1.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) =
      (g.1.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) K).map φ := by
  unfold cmTubeGUPosMap
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  exact coe_cmGUMap φ (skewTubeForm s γ_K) g.1

end CMHermitian

/-! ### 2. Shifts, Boundary Embeddings, and Fourier–Jacobi Expansions on Unitary Tubes -/

section TubeFourierJacobi

section TubeOperations
variable {s t : Type*} [Fintype t] [DecidableEq t]

private lemma tau_eq_tubeTau {γ₀ : GL t ℂ} (Z : UnitaryTubeSpace (s := s) γ₀) :
    Z.tau = tubeTau Z.val := by
  rw [← tubeTau_tubePoint Z.tau Z.w, Z.tubePoint_tau_w]

private lemma w_eq_tubeW {γ₀ : GL t ℂ} (Z : UnitaryTubeSpace (s := s) γ₀) :
    Z.w = tubeW Z.val := by
  rw [← tubeW_tubePoint Z.tau Z.w, Z.tubePoint_tau_w]

/-- Translating the Hermitian coordinate `τ` of `Z ∈ UnitaryTubeSpace γ₀` by a Hermitian
matrix `H` preserves the tube kernel and remains in `UnitaryTubeSpace γ₀`. -/
def vaddTubeHermitian {γ₀ : GL t ℂ} (Z : UnitaryTubeSpace (s := s) γ₀)
    (H : Matrix s s ℂ) (hH : H.IsHermitian) : UnitaryTubeSpace (s := s) γ₀ :=
  UnitaryTubeSpace.ofIsInUnitaryTubeDomain <| by
    have hk : tubeKernel γ₀ (tubePoint (Z.tau + H) Z.w) = tubeKernel γ₀ Z.val := by
      rw [tubeKernel_def, tubeTau_tubePoint, tubeW_tubePoint]
      have hH' : Hᴴ = H := hH.eq
      have htau : (Z.tau + H)ᴴ - (Z.tau + H) = (Z.tau)ᴴ - Z.tau := by
        rw [conjTranspose_add, hH']; abel
      rw [htau, tau_eq_tubeTau, w_eq_tubeW, ← tubeKernel_def]
    rw [isInUnitaryTubeDomain_iff, hk]
    exact Z.posDef_kernel

@[simp] theorem val_vaddTubeHermitian {γ₀ : GL t ℂ} (Z : UnitaryTubeSpace (s := s) γ₀)
    (H : Matrix s s ℂ) (hH : H.IsHermitian) :
    (vaddTubeHermitian Z H hH).val = tubePoint (Z.tau + H) Z.w :=
  UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain _

@[simp] theorem tau_vaddTubeHermitian {γ₀ : GL t ℂ} (Z : UnitaryTubeSpace (s := s) γ₀)
    (H : Matrix s s ℂ) (hH : H.IsHermitian) :
    (vaddTubeHermitian Z H hH).tau = Z.tau + H := by
  rw [tau_eq_tubeTau, val_vaddTubeHermitian, tubeTau_tubePoint]

@[simp] theorem w_vaddTubeHermitian {γ₀ : GL t ℂ} (Z : UnitaryTubeSpace (s := s) γ₀)
    (H : Matrix s s ℂ) (hH : H.IsHermitian) :
    (vaddTubeHermitian Z H hH).w = Z.w := by
  rw [w_eq_tubeW, val_vaddTubeHermitian, tubeW_tubePoint]

theorem tubeKernel_vaddTubeHermitian {γ₀ : GL t ℂ} (Z : UnitaryTubeSpace (s := s) γ₀)
    (H : Matrix s s ℂ) (hH : H.IsHermitian) :
    tubeKernel γ₀ (vaddTubeHermitian Z H hH).val = tubeKernel γ₀ Z.val := by
  rw [val_vaddTubeHermitian, tubeKernel_def, tubeTau_tubePoint, tubeW_tubePoint]
  have htau : (Z.tau + H)ᴴ - (Z.tau + H) = (Z.tau)ᴴ - Z.tau := by
    rw [conjTranspose_add, hH.eq]; abel
  rw [htau, tau_eq_tubeTau, w_eq_tubeW, ← tubeKernel_def]

/-- Holomorphic boundary embedding `HermitianUpperHalfSpace s → UnitaryTubeSpace γ₀` sending
`τ` to `tubePoint τ 0`. -/
def tubeSubdomainEmbedSpace [Fintype s] (γ₀ : GL t ℂ) (τ : HermitianUpperHalfSpace s) :
    UnitaryTubeSpace (s := s) γ₀ :=
  UnitaryTubeSpace.ofIsInUnitaryTubeDomain <| by
    rw [isInUnitaryTubeDomain_iff, tubeKernel_tubePoint γ₀ τ.val 0]
    simp only [conjTranspose_zero, Matrix.zero_mul, sub_zero]
    have him : Complex.I • (τ.valᴴ - τ.val) = (2 : ℝ) • τ.val.hermitianIm := by
      ext i j
      simp only [hermitianIm_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
        smul_eq_mul, Complex.real_smul]
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; push_cast; ring
    rw [him]
    exact τ.posDef_im.smul (by norm_num : (0 : ℝ) < 2)

@[simp] theorem val_tubeSubdomainEmbedSpace [Fintype s] (γ₀ : GL t ℂ)
    (τ : HermitianUpperHalfSpace s) :
    (tubeSubdomainEmbedSpace γ₀ τ).val = tubePoint τ.val 0 :=
  UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain _

@[simp] theorem tau_tubeSubdomainEmbedSpace [Fintype s] (γ₀ : GL t ℂ)
    (τ : HermitianUpperHalfSpace s) :
    (tubeSubdomainEmbedSpace γ₀ τ).tau = τ.val := by
  rw [tau_eq_tubeTau, val_tubeSubdomainEmbedSpace, tubeTau_tubePoint]

@[simp] theorem w_tubeSubdomainEmbedSpace [Fintype s] (γ₀ : GL t ℂ)
    (τ : HermitianUpperHalfSpace s) :
    (tubeSubdomainEmbedSpace γ₀ τ).w = 0 := by
  rw [w_eq_tubeW, val_tubeSubdomainEmbedSpace, tubeW_tubePoint]

end TubeOperations

/-- `HasTubeFourierJacobiExpansion L γ₀ f FJ` states that `f : UnitaryTubeSpace γ₀ → V`
admits a Fourier–Jacobi expansion `f Z = ∑' β, expTwoPiI (tr(β Z.tau)) • FJ β Z.w` supported
on `β ∈ L* ∩ Herm_s^+(ℂ)`. -/
def HasTubeFourierJacobiExpansion {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [SMul ℂ V]
    (L : AddSubgroup (Matrix s s ℂ)) (γ₀ : GL t ℂ)
    (f : UnitaryTubeSpace (s := s) γ₀ → V) (FJ : Matrix s s ℂ → Matrix t s ℂ → V) : Prop :=
  (∀ β : Matrix s s ℂ, FJ β ≠ 0 → β ∈ hermitianDualLattice L ∧ β.PosSemidef) ∧
    ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      HasSum (fun β : Matrix s s ℂ ↦ Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w) (f Z)

theorem hasTubeFourierJacobiExpansion_iff {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [SMul ℂ V]
    (L : AddSubgroup (Matrix s s ℂ)) (γ₀ : GL t ℂ)
    (f : UnitaryTubeSpace (s := s) γ₀ → V) (FJ : Matrix s s ℂ → Matrix t s ℂ → V) :
    HasTubeFourierJacobiExpansion L γ₀ f FJ ↔
      (∀ β : Matrix s s ℂ, FJ β ≠ 0 → β ∈ hermitianDualLattice L ∧ β.PosSemidef) ∧
        ∀ Z : UnitaryTubeSpace (s := s) γ₀,
          HasSum (fun β : Matrix s s ℂ ↦ Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w)
            (f Z) := Iff.rfl

/-- Unbounded Fourier–Jacobi expansion without positive-semidefiniteness support hypothesis
(used to prove Koecher positivity). -/
def HasTubeUnboundedFourierJacobiExpansion {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [SMul ℂ V]
    (L : AddSubgroup (Matrix s s ℂ)) (γ₀ : GL t ℂ)
    (f : UnitaryTubeSpace (s := s) γ₀ → V) (FJ : Matrix s s ℂ → Matrix t s ℂ → V) : Prop :=
  (∀ β : Matrix s s ℂ, FJ β ≠ 0 → β ∈ hermitianDualLattice L) ∧
    ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      HasSum (fun β : Matrix s s ℂ ↦ Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w) (f Z)

theorem hasTubeUnboundedFourierJacobiExpansion_iff {s t : Type*} [Fintype s] [Fintype t]
    [DecidableEq t] {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [SMul ℂ V]
    (L : AddSubgroup (Matrix s s ℂ)) (γ₀ : GL t ℂ)
    (f : UnitaryTubeSpace (s := s) γ₀ → V) (FJ : Matrix s s ℂ → Matrix t s ℂ → V) :
    HasTubeUnboundedFourierJacobiExpansion L γ₀ f FJ ↔
      (∀ β : Matrix s s ℂ, FJ β ≠ 0 → β ∈ hermitianDualLattice L) ∧
        ∀ Z : UnitaryTubeSpace (s := s) γ₀,
          HasSum (fun β : Matrix s s ℂ ↦ Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w)
            (f Z) := Iff.rfl

theorem HasTubeFourierJacobiExpansion.hasTubeUnboundedFourierJacobiExpansion {s t : Type*}
    [Fintype s] [Fintype t] [DecidableEq t] {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    [SMul ℂ V] {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    {f : UnitaryTubeSpace (s := s) γ₀ → V} {FJ : Matrix s s ℂ → Matrix t s ℂ → V}
    (h : HasTubeFourierJacobiExpansion L γ₀ f FJ) :
    HasTubeUnboundedFourierJacobiExpansion L γ₀ f FJ :=
  ⟨fun β hβ ↦ (h.1 β hβ).1, h.2⟩

/-- Fourier–Jacobi expansion on `SiegelPicardDomain T₀`. -/
def HasSiegelPicardFourierJacobiExpansion {s t : Type*} [Fintype s] [Fintype t]
    {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [SMul ℂ V]
    (L : AddSubgroup (Matrix s s ℂ)) (T₀ : Matrix t t ℂ)
    (f : SiegelPicardDomain (s := s) T₀ → V) (FJ : Matrix s s ℂ → Matrix s t ℂ → V) : Prop :=
  (∀ β : Matrix s s ℂ, FJ β ≠ 0 → β ∈ hermitianDualLattice L ∧ β.PosSemidef) ∧
    ∀ q : SiegelPicardDomain (s := s) T₀,
      HasSum (fun β : Matrix s s ℂ ↦ Complex.expTwoPiI ((β * q.z).trace) • FJ β q.w) (f q)

theorem siegelPicardKernel_tau_w_posDef {s t : Type*} [Fintype t] [DecidableEq t]
    {T₀ : Matrix t t ℂ} (hT₀ : T₀.PosDef)
    (Z : UnitaryTubeSpace (s := s) (skewParamOfPosDef hT₀)) :
    (siegelPicardKernel T₀ Z.tau Z.wᴴ).PosDef := by
  have hkern := Z.posDef_kernel
  rw [← Z.tubePoint_tau_w, show Z.w = (Z.wᴴ)ᴴ from (conjTranspose_conjTranspose _).symm,
    tubeKernel_skewParamOfPosDef hT₀, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.coe_smul] at hkern
  have hhalf := hkern.smul (inv_pos.mpr (two_pos : (0 : ℝ) < 2))
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hhalf

theorem hasSiegelPicardFourierJacobiExpansion_iff_tube {s t : Type*} [Fintype s]
    [Fintype t] [DecidableEq t] {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [SMul ℂ V]
    (L : AddSubgroup (Matrix s s ℂ)) {T₀ : Matrix t t ℂ} (hT₀ : T₀.PosDef)
    (f : SiegelPicardDomain (s := s) T₀ → V) (FJ : Matrix s s ℂ → Matrix s t ℂ → V) :
    HasSiegelPicardFourierJacobiExpansion L T₀ f FJ ↔
      HasTubeFourierJacobiExpansion L (skewParamOfPosDef hT₀)
        (fun Z ↦ f ⟨Z.tau, Z.wᴴ, siegelPicardKernel_tau_w_posDef hT₀ Z⟩)
        (fun β w ↦ FJ β wᴴ) := by
  classical
  constructor
  · rintro ⟨hsupp, hsum⟩
    refine ⟨fun β hβ ↦ hsupp β fun h0 ↦ hβ (funext fun w ↦ by simpa using congrFun h0 wᴴ), ?_⟩
    intro Z
    simpa using hsum ⟨Z.tau, Z.wᴴ, siegelPicardKernel_tau_w_posDef hT₀ Z⟩
  · rintro ⟨hsupp, hsum⟩
    refine ⟨fun β hβ ↦ hsupp β fun h0 ↦ hβ (funext fun w ↦ by
      have := congrFun h0 wᴴ; simpa using this), ?_⟩
    intro q
    let Z : UnitaryTubeSpace (s := s) (skewParamOfPosDef hT₀) :=
      UnitaryTubeSpace.ofIsInUnitaryTubeDomain <| by
        rw [isInUnitaryTubeDomain_iff, tubeKernel_skewParamOfPosDef hT₀,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.coe_smul]
        exact q.posDef_kernel.smul two_pos
    have htau : Z.tau = q.z := by
      rw [tau_eq_tubeTau, UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain, tubeTau_tubePoint]
    have hw : Z.w = q.wᴴ := by
      rw [w_eq_tubeW, UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain, tubeW_tubePoint]
    have hq_eq : (⟨Z.tau, Z.wᴴ, siegelPicardKernel_tau_w_posDef hT₀ Z⟩ :
        SiegelPicardDomain (s := s) T₀) = q := by ext <;> simp [htau, hw]
    simpa [htau, hw, hq_eq] using hsum Z

/-- Restriction of a tube Fourier–Jacobi expansion to `w = 0` yields a Hermitian Fourier
expansion on `HermitianUpperHalfSpace s`. -/
theorem hasHermitianFourierExpansion_tubeSubdomainEmbed {s t : Type*} [Fintype s]
    [Fintype t] [DecidableEq t] {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [Module ℂ V]
    {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    {f : UnitaryTubeSpace (s := s) γ₀ → V} {FJ : Matrix s s ℂ → Matrix t s ℂ → V}
    (hFJ : HasTubeFourierJacobiExpansion L γ₀ f FJ) :
    HasHermitianFourierExpansion L (fun τ ↦ f (tubeSubdomainEmbedSpace γ₀ τ))
      (fun β ↦ FJ β 0) := by
  rw [hasHermitianFourierExpansion_iff]
  refine ⟨fun β hβ ↦ hFJ.1 β (fun h0 ↦ hβ (congrFun h0 0)), fun τ ↦ ?_⟩
  simpa using hFJ.2 (tubeSubdomainEmbedSpace γ₀ τ)

theorem hasTubeFourierJacobiExpansion_const {s t : Type*} [Fintype s]
    [Fintype t] [DecidableEq t] (L : AddSubgroup (Matrix s s ℂ)) (γ₀ : GL t ℂ) (c : ℂ) :
    HasTubeFourierJacobiExpansion L γ₀ (fun _ ↦ c)
      (fun β _ ↦ if β = 0 then c else 0) := by
  classical
  refine ⟨fun β hβ ↦ ?_, fun Z ↦ ?_⟩
  · by_cases h0 : β = 0
    · subst h0; exact ⟨(hermitianDualLattice L).zero_mem, Matrix.PosSemidef.zero⟩
    · exfalso; apply hβ; ext w; simp [h0]
  · convert hasSum_ite_eq (0 : Matrix s s ℂ) c with β
    by_cases h0 : β = 0 <;> simp [h0]

theorem hasTubeFourierJacobiExpansion_add {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [ContinuousAdd V]
    [Module ℂ V] {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    {f₁ f₂ : UnitaryTubeSpace (s := s) γ₀ → V} {FJ₁ FJ₂ : Matrix s s ℂ → Matrix t s ℂ → V}
    (h₁ : HasTubeFourierJacobiExpansion L γ₀ f₁ FJ₁)
    (h₂ : HasTubeFourierJacobiExpansion L γ₀ f₂ FJ₂) :
    HasTubeFourierJacobiExpansion L γ₀ (f₁ + f₂) (FJ₁ + FJ₂) := by
  refine ⟨fun β hβ ↦ ?_, fun Z ↦ ?_⟩
  · by_cases hβ₁ : FJ₁ β ≠ 0
    · exact h₁.1 β hβ₁
    · push Not at hβ₁
      refine h₂.1 β fun hβ₂ ↦ hβ ?_
      simp [hβ₁, hβ₂]
  · exact ((h₁.2 Z).add (h₂.2 Z)).congr_fun fun β ↦ by simp [smul_add]

theorem hasTubeFourierJacobiExpansion_neg {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [Module ℂ V] {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    {f : UnitaryTubeSpace (s := s) γ₀ → V} {FJ : Matrix s s ℂ → Matrix t s ℂ → V}
    (h : HasTubeFourierJacobiExpansion L γ₀ f FJ) :
    HasTubeFourierJacobiExpansion L γ₀ (-f) (-FJ) := by
  refine ⟨fun β hβ ↦ h.1 β (by simpa using hβ), fun Z ↦ ?_⟩
  exact (h.2 Z).neg.congr_fun fun β ↦ by simp [smul_neg]

theorem hasTubeFourierJacobiExpansion_smul {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [Module ℂ V]
    [ContinuousConstSMul ℂ V] {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    (c : ℂ) {f : UnitaryTubeSpace (s := s) γ₀ → V} {FJ : Matrix s s ℂ → Matrix t s ℂ → V}
    (h : HasTubeFourierJacobiExpansion L γ₀ f FJ) :
    HasTubeFourierJacobiExpansion L γ₀ (c • f) (c • FJ) := by
  refine ⟨fun β hβ ↦ h.1 β fun h0 ↦ hβ (by simp [h0]), fun Z ↦ ?_⟩
  exact ((h.2 Z).const_smul c).congr_fun fun β ↦ by
    dsimp only [Pi.smul_apply]
    rw [smul_comm]

/-- Central Heisenberg translation invariance `f(⟨0, X⟩ • Z) = f(Z)` for `X ∈ L`. -/
theorem tubeHeisenbergCentralInvariance {s t : Type*} [Fintype s]
    [Fintype t] [DecidableEq t] {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    {hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)}
    {V : Type*} [AddCommGroup V] [TopologicalSpace V] [T2Space V] [Module ℂ V]
    {f : UnitaryTubeSpace (s := s) γ₀ → V} {FJ : Matrix s s ℂ → Matrix t s ℂ → V}
    (hFJ : HasTubeUnboundedFourierJacobiExpansion L γ₀ f FJ)
    {X : Matrix s s ℂ} (hX_mem : X ∈ L) (hX_herm : X.IsHermitian)
    (Z : UnitaryTubeSpace (s := s) γ₀) :
    f (({ w := 0, z := X, hz := hX_herm } : TubeHeisenberg s hγ) • Z) = f Z := by
  classical
  let n : TubeHeisenberg s hγ := { w := 0, z := X, hz := hX_herm }
  have h1 := hFJ.2 (n • Z)
  have h2 := hFJ.2 Z
  have hterm : (fun β : Matrix s s ℂ ↦
      Complex.expTwoPiI ((β * (n • Z).tau).trace) • FJ β (n • Z).w) =
      (fun β : Matrix s s ℂ ↦ Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w) := by
    ext β
    rw [tubeHeisenberg_smul_tau, tubeHeisenberg_smul_w]
    simp only [n, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero,
      smul_zero]
    by_cases hβ0 : FJ β Z.w = 0
    · simp [hβ0]
    · have hβL : β ∈ hermitianDualLattice L :=
        hFJ.1 β fun hfun ↦ hβ0 (congrFun hfun Z.w)
      obtain ⟨k, hk⟩ := (mem_hermitianDualLattice_iff.mp hβL).2 X hX_mem
      rw [Matrix.mul_add, Matrix.trace_add, Complex.expTwoPiI_add, hk,
        Complex.expTwoPiI_intCast, mul_one]
  rw [hterm] at h1
  exact h1.unique h2

end TubeFourierJacobi

/-! ### 3. Torus `[0, 1]^d` Inversion, Uniqueness, and Strip-Boundedness Koecher -/

section InversionAndKoecher

private lemma linearIndependent_of_trace_dual_pair {I : Type*} [Fintype I] {d : ℕ}
    {b bDual : Fin d → Matrix I I ℂ}
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0) :
    LinearIndependent ℝ bDual := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have htr : ((∑ k : Fin d, c k • bDual k) * b j).trace = 0 := by
    rw [hc, Matrix.zero_mul, Matrix.trace_zero]
  rw [Matrix.sum_mul, Matrix.trace_sum] at htr
  simp only [Matrix.smul_mul, Matrix.trace_smul] at htr
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hpair k j, hk])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)] at htr
  simpa [hpair j j, Complex.real_smul] using htr

private lemma tubeFourierJacobiInversion_core {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    {d : ℕ} {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    (b bDual : Fin d → Matrix s s ℂ) (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : UnitaryTubeSpace (s := s) γ₀ → V} {g : Matrix s s ℂ → V}
    (hsupp : ∀ β : Matrix s s ℂ, g β ≠ 0 → β ∈ hermitianDualLattice L)
    (Z₀ : UnitaryTubeSpace (s := s) γ₀)
    (hsum : ∀ x : Fin d → ℝ,
      HasSum (fun β : Matrix s s ℂ ↦
        Complex.expTwoPiI ((β * (Z₀.tau + ∑ k : Fin d, (x k : ℂ) • b k)).trace) • g β)
        (f (vaddTubeHermitian Z₀ (∑ k : Fin d, (x k : ℂ) • b k)
          (isHermitian_sum_real_smul b hb_herm x))))
    (hsZ₀ : Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z₀.tau).trace) • g β‖)
    {β₀ : Matrix s s ℂ} (hβ₀ : β₀ ∈ hermitianDualLattice L) :
    unitCubeIntegral d (fun x : Fin d → ℝ ↦
      Complex.expTwoPiI (-((β₀ * (Z₀.tau + ∑ k : Fin d, (x k : ℂ) • b k)).trace)) •
        f (vaddTubeHermitian Z₀ (∑ k : Fin d, (x k : ℂ) • b k)
          (isHermitian_sum_real_smul b hb_herm x))) = g β₀ := by
  classical
  let φ : (Fin d → ℤ) → Matrix s s ℂ := fun m ↦ ∑ j : Fin d, m j • bDual j
  have hφ_inj : Function.Injective φ := fun m₁ m₂ hm ↦ by
    have hdiff : ∑ j : Fin d, ((m₁ j - m₂ j : ℤ) : ℝ) • bDual j = 0 := by
      rw [← sub_eq_zero.mpr hm]
      simp only [φ, ← Finset.sum_sub_distrib, ← sub_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext p q
      simp [Complex.real_smul, zsmul_eq_mul]
    have hzero :=
      (Fintype.linearIndependent_iff.mp (linearIndependent_of_trace_dual_pair hpair)) _ hdiff
    ext j
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp (hzero j))
  have hmem_φ : ∀ β ∈ hermitianDualLattice L, ∃ m : Fin d → ℤ, φ m = β := fun β hβ ↦ by
    rwa [hLdual, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun] at hβ
  obtain ⟨m₀, hm₀⟩ := hmem_φ β₀ hβ₀
  let c : (Fin d → ℤ) → V := fun m ↦ Complex.expTwoPiI (((φ m - β₀) * Z₀.tau).trace) • g (φ m)
  have hcsum : Summable fun m : Fin d → ℤ ↦ ‖c m‖ := by
    have hnorm : ∀ m : Fin d → ℤ,
        ‖c m‖ = ‖Complex.expTwoPiI (-((β₀ * Z₀.tau).trace))‖ *
          ‖Complex.expTwoPiI ((φ m * Z₀.tau).trace) • g (φ m)‖ := fun m ↦ by
      dsimp only [c]
      rw [Matrix.sub_mul, Matrix.trace_sub, sub_eq_add_neg, add_comm, Complex.expTwoPiI_add,
        ← smul_smul, norm_smul]
    simp_rw [hnorm]
    exact (hsZ₀.comp_injective hφ_inj).mul_left _
  have hφ_trace_b : ∀ (m : Fin d → ℤ) (k : Fin d), (φ m * b k).trace = (m k : ℂ) := fun m k ↦ by
    simp only [φ, Matrix.sum_mul, Matrix.trace_sum, ← Int.cast_smul_eq_zsmul ℂ, Matrix.smul_mul,
      Matrix.trace_smul]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hpair j k, hj])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp [hpair k k]
  have hfun_eq : (fun x : Fin d → ℝ ↦
      Complex.expTwoPiI (-((β₀ * (Z₀.tau + ∑ k : Fin d, (x k : ℂ) • b k)).trace)) •
        f (vaddTubeHermitian Z₀ (∑ k : Fin d, (x k : ℂ) • b k)
          (isHermitian_sum_real_smul b hb_herm x))) =
      fun x : Fin d → ℝ ↦ ∑' m : Fin d → ℤ,
        (∏ k : Fin d, Complex.expTwoPiI (((m k - m₀ k : ℤ) : ℂ) * (x k : ℂ))) • c m := by
    ext x
    let H := ∑ k : Fin d, (x k : ℂ) • b k
    let hβexp : Matrix s s ℂ → V := fun β ↦
      Complex.expTwoPiI (-((β₀ * (Z₀.tau + H)).trace)) •
        (Complex.expTwoPiI ((β * (Z₀.tau + H)).trace) • g β)
    have hsupp_exp : Function.support hβexp ⊆ Set.range φ := fun β hβ ↦
      hmem_φ β (hsupp β fun h0 ↦ hβ (by simp [hβexp, h0]))
    rw [← ((hsum x).const_smul (Complex.expTwoPiI (-((β₀ * (Z₀.tau + H)).trace)))).tsum_eq]
    change ∑' β, hβexp β = _
    rw [← tsum_subtype_eq_of_support_subset hsupp_exp,
      ← (Equiv.ofInjective φ hφ_inj).tsum_eq (fun u ↦ hβexp u.1)]
    refine tsum_congr fun m ↦ ?_
    have htr_m : ((φ m - β₀) * H).trace = ∑ k : Fin d, ((m k - m₀ k : ℤ) : ℂ) * (x k : ℂ) := by
      rw [Matrix.sub_mul, Matrix.trace_sub, ← hm₀]
      simp only [H, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, hφ_trace_b, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    have hexp_prod : ∀ (S : Finset (Fin d)) (h : Fin d → ℂ),
        Complex.expTwoPiI (∑ k ∈ S, h k) = ∏ k ∈ S, Complex.expTwoPiI (h k) := fun S h ↦ by
      induction S using Finset.induction_on with
      | empty => simp [Complex.expTwoPiI_zero]
      | insert k S hk ih =>
          rw [Finset.sum_insert hk, Finset.prod_insert hk, Complex.expTwoPiI_add, ih]
    dsimp only [hβexp, c]
    have heq : ((Equiv.ofInjective φ hφ_inj m) : Matrix s s ℂ) = φ m := rfl
    rw [heq, smul_smul, smul_smul, ← Complex.expTwoPiI_add, ← hexp_prod,
      ← Complex.expTwoPiI_add]
    congr 2
    have harg : -((β₀ * (Z₀.tau + H)).trace) + (φ m * (Z₀.tau + H)).trace =
        ((φ m - β₀) * (Z₀.tau + H)).trace := by
      rw [Matrix.sub_mul, Matrix.trace_sub]; ring
    rw [harg, Matrix.mul_add, Matrix.trace_add, htr_m, add_comm]
  rw [hfun_eq, unitCubeIntegral_tsum_expTwoPiI d (fun m k ↦ m k - m₀ k) c hcsum,
    tsum_eq_single m₀]
  · simp [c, hm₀]
  · intro m hm
    simp [show ¬ ∀ k : Fin d, m k - m₀ k = 0 from fun h ↦
      hm (funext fun k ↦ sub_eq_zero.mp (h k))]

/-- Torus `[0, 1]^d` Fourier–Jacobi inversion formula on `UnitaryTubeSpace γ₀`. -/
theorem tubeFourierJacobiInversion {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    {d : ℕ} {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    (b bDual : Fin d → Matrix s s ℂ) (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : UnitaryTubeSpace (s := s) γ₀ → V} {FJ : Matrix s s ℂ → Matrix t s ℂ → V}
    (hFJ : HasTubeUnboundedFourierJacobiExpansion L γ₀ f FJ)
    (Z₀ : UnitaryTubeSpace (s := s) γ₀)
    (hsZ₀ : Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z₀.tau).trace) • FJ β Z₀.w‖)
    {β₀ : Matrix s s ℂ} (hβ₀ : β₀ ∈ hermitianDualLattice L) :
    unitCubeIntegral d (fun x : Fin d → ℝ ↦
        Complex.expTwoPiI (-((β₀ * (Z₀.tau + ∑ k : Fin d, (x k : ℂ) • b k)).trace)) •
          f (vaddTubeHermitian Z₀ (∑ k : Fin d, (x k : ℂ) • b k)
            (isHermitian_sum_real_smul b hb_herm x))) =
      FJ β₀ Z₀.w :=
  tubeFourierJacobiInversion_core b bDual hb_herm hpair hLdual
    (fun β hβ ↦ hFJ.1 β fun hfun ↦ hβ (congrFun hfun Z₀.w)) Z₀
    (fun x ↦ by
      simpa [tau_vaddTubeHermitian, w_vaddTubeHermitian] using
        hFJ.2 (vaddTubeHermitian Z₀ (∑ k : Fin d, (x k : ℂ) • b k)
          (isHermitian_sum_real_smul b hb_herm x)))
    hsZ₀ hβ₀

/-- Uniqueness of Fourier–Jacobi coefficients on `UnitaryTubeSpace γ₀`. -/
theorem tubeFourierJacobiCoeff_unique {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    {d : ℕ} {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    (b bDual : Fin d → Matrix s s ℂ) (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : UnitaryTubeSpace (s := s) γ₀ → V} {FJ₁ FJ₂ : Matrix s s ℂ → Matrix t s ℂ → V}
    (h₁ : HasTubeUnboundedFourierJacobiExpansion L γ₀ f FJ₁)
    (h₂ : HasTubeUnboundedFourierJacobiExpansion L γ₀ f FJ₂)
    (Z₀ : UnitaryTubeSpace (s := s) γ₀)
    (hs₁ : Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z₀.tau).trace) • FJ₁ β Z₀.w‖)
    (hs₂ : Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z₀.tau).trace) • FJ₂ β Z₀.w‖)
    (β₀ : Matrix s s ℂ) : FJ₁ β₀ Z₀.w = FJ₂ β₀ Z₀.w := by
  by_cases hβ : β₀ ∈ hermitianDualLattice L
  · rw [← tubeFourierJacobiInversion b bDual hb_herm hpair hLdual h₁ Z₀ hs₁ hβ,
      ← tubeFourierJacobiInversion b bDual hb_herm hpair hLdual h₂ Z₀ hs₂ hβ]
  · have h01 : FJ₁ β₀ = 0 := by by_contra h; exact hβ (h₁.1 β₀ h)
    have h02 : FJ₂ β₀ = 0 := by by_contra h; exact hβ (h₂.1 β₀ h)
    simp [h01, h02]

/-- A function on `UnitaryTubeSpace γ₀` is bounded on tube strips if for every `K₀.PosDef`,
`‖f Z‖` is uniformly bounded on `{Z | (tubeKernel γ₀ Z - K₀).PosSemidef}`. -/
def IsBoundedOnTubeStrip {s t : Type*} [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} {V : Type*} [NormedAddCommGroup V]
    (f : UnitaryTubeSpace (s := s) γ₀ → V) : Prop :=
  ∀ K₀ : Matrix s s ℂ, K₀.PosDef →
    ∃ C : ℝ, ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      (tubeKernel γ₀ Z.val - K₀).PosSemidef → ‖f Z‖ ≤ C

theorem isBoundedOnTubeStrip_iff {s t : Type*} [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} {V : Type*} [NormedAddCommGroup V]
    (f : UnitaryTubeSpace (s := s) γ₀ → V) :
    IsBoundedOnTubeStrip f ↔ ∀ K₀ : Matrix s s ℂ, K₀.PosDef →
      ∃ C : ℝ, ∀ Z : UnitaryTubeSpace (s := s) γ₀,
        (tubeKernel γ₀ Z.val - K₀).PosSemidef → ‖f Z‖ ≤ C := Iff.rfl

private lemma posSemidef_vecMulVec_self_star {I : Type*} [Finite I] (v : I → ℂ) :
    (vecMulVec v (star v)).PosSemidef := by
  let _ := Fintype.ofFinite I
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; simp [vecMulVec_apply, mul_comm], fun z ↦ ?_⟩
  have hdot :
      star z ⬝ᵥ (vecMulVec v (star v) *ᵥ z) = star (star v ⬝ᵥ z) * (star v ⬝ᵥ z) := by
    simp only [dotProduct, mulVec, vecMulVec_apply, star_sum, star_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.star_apply, star_star]; ring
  exact hdot ▸ star_mul_self_nonneg _

/-- Strip-boundedness Koecher positivity theorem on `UnitaryTubeSpace γ₀`: if `f` has an
unbounded Fourier–Jacobi expansion and is bounded on every tube strip `tubeKernel ≥ K₀`, then
every nonzero Fourier–Jacobi index `β` is positive semidefinite. -/
theorem tubeFourierJacobi_posSemidef_of_bounded {s t : Type*} [Fintype s]
    [Fintype t] [DecidableEq t] {d : ℕ} {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (b bDual : Fin d → Matrix s s ℂ) (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : UnitaryTubeSpace (s := s) γ₀ → V} {FJ : Matrix s s ℂ → Matrix t s ℂ → V}
    (hFJ : HasTubeUnboundedFourierJacobiExpansion L γ₀ f FJ)
    (hs : ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w‖)
    (hbdd : IsBoundedOnTubeStrip f) {β₀ : Matrix s s ℂ} {w₀ : Matrix t s ℂ}
    (hβ₀ : FJ β₀ w₀ ≠ 0) : β₀.PosSemidef := by
  classical
  have hβL : β₀ ∈ hermitianDualLattice L := hFJ.1 β₀ fun h0 ↦ hβ₀ (congrFun h0 w₀)
  have hβ_herm : β₀.IsHermitian := (mem_hermitianDualLattice_iff.mp hβL).1
  by_contra hnot
  obtain ⟨u, hu⟩ := exists_gaussianInt_dotProduct_mulVec_re_neg hβ_herm hnot
  let v : s → ℂ := fun k ↦ (u k : ℂ)
  let δ : ℝ := -(star v ⬝ᵥ (β₀ *ᵥ v)).re
  have hδ : 0 < δ := neg_pos.mpr hu
  let ε : ℝ := min 1 (δ / (2 * (|β₀.trace.re| + 1)))
  have hε_pos : 0 < ε := lt_min one_pos (div_pos hδ (by positivity))
  let Y₀ : Matrix s s ℂ := vecMulVec v (star v) + (ε : ℂ) • (1 : Matrix s s ℂ)
  have hY₀ : Y₀.PosDef := by
    have hpd1 : (vecMulVec v (star v)).PosSemidef := posSemidef_vecMulVec_self_star v
    have hpd2 : ((ε : ℂ) • (1 : Matrix s s ℂ)).PosDef := by
      rw [show (ε : ℂ) • (1 : Matrix s s ℂ) = ε • (1 : Matrix s s ℂ) by
        ext i j; simp [Complex.real_smul]]
      exact (Matrix.PosDef.one : (1 : Matrix s s ℂ).PosDef).smul hε_pos
    have hH : Y₀.IsHermitian := hpd1.isHermitian.add hpd2.isHermitian
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
    dsimp only [Y₀]
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos (hpd1.dotProduct_mulVec_nonneg z) (hpd2.dotProduct_mulVec_pos hz)
  have htr_neg : (β₀ * Y₀).trace.re < 0 := by
    have hmul : β₀ * Y₀ = β₀ * vecMulVec v (star v) + (ε : ℂ) • β₀ := by
      simp [Y₀, Matrix.mul_add]
    have htr1 : (β₀ * vecMulVec v (star v)).trace = star v ⬝ᵥ (β₀ *ᵥ v) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, Matrix.trace_add, htr1, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hε_le : ε ≤ δ / (2 * (|β₀.trace.re| + 1)) := min_le_right _ _
    have hbound : ε * β₀.trace.re ≤ δ / 2 := by
      calc ε * β₀.trace.re
          ≤ ε * |β₀.trace.re| := mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
        _ ≤ (δ / (2 * (|β₀.trace.re| + 1))) * (|β₀.trace.re| + 1) := by gcongr; linarith
        _ = δ / 2 := by field_simp
    have _hv_re : (star v ⬝ᵥ (β₀ *ᵥ v)).re = -δ := by dsimp only [δ]; ring
    linarith
  obtain ⟨C, hC⟩ := hbdd ((2 : ℂ) • Y₀) (by
    rw [show (2 : ℂ) • Y₀ = (2 : ℝ) • Y₀ by ext i j; simp [Complex.real_smul]]
    exact hY₀.smul (by norm_num : (0 : ℝ) < 2))
  let W₀ : Matrix s s ℂ := -((2⁻¹ : ℂ) • (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w₀))
  have him_r : ∀ r : ℝ, ((r : ℂ) • (Complex.I • Y₀)).hermitianIm = (r : ℝ) • Y₀ := fun r ↦ by
    rw [show (r : ℂ) • (Complex.I • Y₀) = Complex.I • ((r : ℝ) • Y₀) by
        ext i j; simp [Complex.real_smul]; ring,
      hermitianIm_I_smul,
      (hY₀.isHermitian.smul (isSelfAdjoint_iff.mpr (star_trivial r))).hermitianRe]
  have hsh : ∀ r : ℝ, ((r : ℂ) • (Complex.I • Y₀) + W₀) +
      (2⁻¹ : ℂ) • (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w₀) =
      (r : ℂ) • (Complex.I • Y₀) := fun r ↦ by dsimp only [W₀]; abel
  let Zof : ∀ r : ℝ, 1 ≤ r → UnitaryTubeSpace (s := s) γ₀ := fun r hr ↦
    UnitaryTubeSpace.ofIsInUnitaryTubeDomain <| by
      rw [isHermitianUpperHalf_shiftedHermitianTau_iff hγ_pos, shiftedHermitianTau_tubePoint,
        hsh r, isHermitianUpperHalf_iff, him_r r]
      exact hY₀.smul (by linarith)
  have hZof_ker : ∀ (r : ℝ) (hr : 1 ≤ r),
      (tubeKernel γ₀ (Zof r hr).val - (2 : ℂ) • Y₀).PosSemidef := fun r hr ↦ by
    have hk : tubeKernel γ₀ (Zof r hr).val = ((2 * r : ℝ) : ℂ) • Y₀ := by
      rw [← two_smul_hermitianIm_shiftedHermitianTau hγ_pos (Zof r hr).val,
        UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain, shiftedHermitianTau_tubePoint, hsh r, him_r r]
      ext i j; simp [Complex.real_smul]; ring
    rw [hk, show ((2 * r : ℝ) : ℂ) • Y₀ - (2 : ℂ) • Y₀ = (2 * (r - 1) : ℝ) • Y₀ by
      ext i j; simp [Complex.real_smul]; ring]
    exact hY₀.posSemidef.smul (by linarith)
  have hbound : ∀ r : ℝ, 1 ≤ r → ‖FJ β₀ w₀‖ ≤ max C 0 *
      Real.exp (2 * Real.pi * ((β₀ * W₀).trace.im + r * (β₀ * Y₀).trace.re)) := fun r hr ↦ by
    let Z := Zof r hr
    have hZ_tau : Z.tau = (r : ℂ) • (Complex.I • Y₀) + W₀ := by
      rw [tau_eq_tubeTau, UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain, tubeTau_tubePoint]
    have hZ_w : Z.w = w₀ := by
      rw [w_eq_tubeW, UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain, tubeW_tubePoint]
    have hinv := tubeFourierJacobiInversion b bDual hb_herm hpair hLdual hFJ Z (hs Z) hβL
    rw [hZ_w] at hinv; rw [← hinv]
    refine norm_unitCubeIntegral_le d fun x _ ↦ ?_
    let X := ∑ k : Fin d, (x k : ℂ) • b k
    have hX := isHermitian_sum_real_smul b hb_herm x
    have hC0 : ‖f (vaddTubeHermitian Z X hX)‖ ≤ max C 0 :=
      (hC _ (by rw [tubeKernel_vaddTubeHermitian]; exact hZof_ker r hr)).trans (le_max_left C 0)
    have himX : (β₀ * X).trace.im = 0 := im_trace_mul_eq_zero_of_isHermitian hβ_herm hX
    have him : (-((β₀ * (Z.tau + X)).trace)).im =
        -((β₀ * W₀).trace.im + r * (β₀ * Y₀).trace.re) := by
      rw [hZ_tau, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Complex.neg_im,
        Complex.add_im, Complex.add_im, himX, add_zero, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, zero_add]
      ring
    rw [norm_smul, Complex.norm_expTwoPiI, him,
      show -2 * Real.pi * -((β₀ * W₀).trace.im + r * (β₀ * Y₀).trace.re) =
        2 * Real.pi * ((β₀ * W₀).trace.im + r * (β₀ * Y₀).trace.re) by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right hC0 (Real.exp_pos _).le
  have hFJpos : 0 < ‖FJ β₀ w₀‖ := norm_pos_iff.mpr hβ₀
  let a : ℝ := -(2 * Real.pi * (β₀ * Y₀).trace.re)
  have ha : 0 < a := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) htr_neg)
  let M : ℝ := max (max C 0) 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let r0 : ℝ := max 1 (((Real.log (‖FJ β₀ w₀‖ / (2 * M)) -
      2 * Real.pi * (β₀ * W₀).trace.im) / (-a)) + 1)
  have hbr := hbound r0 (le_max_left _ _)
  have hexp_lt : max C 0 *
      Real.exp (2 * Real.pi * ((β₀ * W₀).trace.im + r0 * (β₀ * Y₀).trace.re)) < ‖FJ β₀ w₀‖ := by
    have hr_gt : (Real.log (‖FJ β₀ w₀‖ / (2 * M)) -
        2 * Real.pi * (β₀ * W₀).trace.im) / (-a) < r0 := by
      dsimp only [r0]
      linarith [le_max_right 1 (((Real.log (‖FJ β₀ w₀‖ / (2 * M)) -
        2 * Real.pi * (β₀ * W₀).trace.im) / (-a)) + 1)]
    have hmul_lt : 2 * Real.pi * ((β₀ * W₀).trace.im + r0 * (β₀ * Y₀).trace.re) <
        Real.log (‖FJ β₀ w₀‖ / (2 * M)) := by
      have ha_neg : -a < 0 := neg_lt_zero.mpr ha
      have h1 := mul_lt_mul_of_neg_left hr_gt ha_neg
      rw [mul_div_cancel₀ _ ha_neg.ne, show -a = 2 * Real.pi * (β₀ * Y₀).trace.re by simp [a]] at h1
      linarith
    have hexp_eval : Real.exp (2 * Real.pi * ((β₀ * W₀).trace.im + r0 * (β₀ * Y₀).trace.re)) <
        ‖FJ β₀ w₀‖ / (2 * M) :=
      (Real.exp_lt_exp.mpr hmul_lt).trans_eq (Real.exp_log (div_pos hFJpos (by positivity)))
    calc max C 0 * Real.exp (2 * Real.pi * ((β₀ * W₀).trace.im + r0 * (β₀ * Y₀).trace.re))
        ≤ M * Real.exp (2 * Real.pi * ((β₀ * W₀).trace.im + r0 * (β₀ * Y₀).trace.re)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ < M * (‖FJ β₀ w₀‖ / (2 * M)) := mul_lt_mul_of_pos_left hexp_eval hM
      _ = ‖FJ β₀ w₀‖ / 2 := by field_simp [hM.ne']
      _ < ‖FJ β₀ w₀‖ := half_lt_self hFJpos
  linarith

end InversionAndKoecher

/-! ### 4. Heisenberg Theta Cocycle and Subring Closure -/

section HeisenbergCocycleAndSubalgebra

/-- Exact Heisenberg theta transformation cocycle for a `β`-indexed Fourier–Jacobi
coefficient `g : Matrix t s ℂ → V` on `UnitaryTubeSpace γ₀`. -/
def IsHeisenbergThetaCoeff {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    {V : Type*} [SMul ℂ V] (γ₀ : GL t ℂ) (β : Matrix s s ℂ)
    (g : Matrix t s ℂ → V) : Prop :=
  ∀ w w₀ : Matrix t s ℂ,
    g (w + w₀) = Complex.expTwoPiI ((β * (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w +
      (2⁻¹ : ℂ) • (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w₀))).trace) • g w

/-- Derivation of the exact Heisenberg theta transformation law `IsHeisenbergThetaCoeff` from
invariance under `TubeHeisenberg` translations. -/
theorem isHeisenbergThetaCoeff_of_tubeHeisenberg_invariant {s t : Type*} [Fintype s]
    [Fintype t] [DecidableEq t] {d : ℕ} {L : AddSubgroup (Matrix s s ℂ)}
    {γ₀ : GL t ℂ} {hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)}
    (b bDual : Fin d → Matrix s s ℂ) (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : UnitaryTubeSpace (s := s) γ₀ → V} {FJ : Matrix s s ℂ → Matrix t s ℂ → V}
    (hFJ : HasTubeUnboundedFourierJacobiExpansion L γ₀ f FJ)
    (hs : ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w‖)
    (hinv : ∀ (w₀ : Matrix t s ℂ) (Z : UnitaryTubeSpace (s := s) γ₀),
      f (({ w := w₀, z := 0, hz := Matrix.isHermitian_zero } : TubeHeisenberg s hγ) • Z) = f Z)
    {β₀ : Matrix s s ℂ} (hβ₀ : β₀ ∈ hermitianDualLattice L)
    (Z₀ : UnitaryTubeSpace (s := s) γ₀) (w₀ : Matrix t s ℂ) :
    FJ β₀ (Z₀.w + w₀) = Complex.expTwoPiI ((β₀ *
      (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * Z₀.w +
        (2⁻¹ : ℂ) • (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w₀))).trace) • FJ β₀ Z₀.w := by
  classical
  let n : TubeHeisenberg s hγ := { w := w₀, z := 0, hz := Matrix.isHermitian_zero }
  let c : Matrix s s ℂ → ℂ := fun β ↦
    Complex.expTwoPiI (-((β * (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * Z₀.w +
      (2⁻¹ : ℂ) • (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w₀))).trace))
  let g : Matrix s s ℂ → V := fun β ↦ c β • FJ β (Z₀.w + w₀)
  have hg_supp : ∀ β : Matrix s s ℂ, g β ≠ 0 → β ∈ hermitianDualLattice L :=
    fun β hβ ↦ hFJ.1 β fun hfun ↦ hβ (by simp [g, hfun])
  have hshift : ∀ x : Fin d → ℝ,
      HasSum (fun β : Matrix s s ℂ ↦
        Complex.expTwoPiI ((β * (Z₀.tau + ∑ k : Fin d, (x k : ℂ) • b k)).trace) • g β)
        (f (vaddTubeHermitian Z₀ (∑ k : Fin d, (x k : ℂ) • b k)
          (isHermitian_sum_real_smul b hb_herm x))) := by
    intro x
    let X := ∑ k : Fin d, (x k : ℂ) • b k
    let hX := isHermitian_sum_real_smul b hb_herm x
    have hsum := hFJ.2 (n • vaddTubeHermitian Z₀ X hX)
    rw [hinv w₀ (vaddTubeHermitian Z₀ X hX)] at hsum
    refine hsum.congr_fun fun β ↦ ?_
    rw [tubeHeisenberg_smul_tau, tubeHeisenberg_smul_w]
    simp only [n, tau_vaddTubeHermitian, w_vaddTubeHermitian]
    dsimp only [g, c]
    rw [smul_smul, ← Complex.expTwoPiI_add]
    congr 2
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Matrix.mul_zero, Matrix.trace_zero]
    ring
  have hs' : Summable fun β : Matrix s s ℂ ↦
      ‖Complex.expTwoPiI ((β * Z₀.tau).trace) • g β‖ := by
    refine (hs (n • Z₀)).congr fun β ↦ congrArg norm ?_
    rw [tubeHeisenberg_smul_tau, tubeHeisenberg_smul_w]
    dsimp only [n, g, c]
    rw [smul_smul, ← Complex.expTwoPiI_add]
    congr 2
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Matrix.mul_zero, Matrix.trace_zero]
    ring
  have hInv1 := tubeFourierJacobiInversion b bDual hb_herm hpair hLdual hFJ Z₀ (hs Z₀) hβ₀
  have hInv2 := tubeFourierJacobiInversion_core b bDual hb_herm hpair hLdual hg_supp Z₀ hshift
    hs' hβ₀
  have heqFJ : FJ β₀ Z₀.w = c β₀ • FJ β₀ (Z₀.w + w₀) := hInv1.symm.trans hInv2
  have hc_mul := congrArg (fun v ↦ Complex.expTwoPiI ((β₀ *
    (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * Z₀.w +
      (2⁻¹ : ℂ) • (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w₀))).trace) • v) heqFJ
  dsimp only [c] at hc_mul
  rw [smul_smul, ← Complex.expTwoPiI_add, add_neg_cancel, Complex.expTwoPiI_zero,
    one_smul] at hc_mul
  exact hc_mul.symm

/-- Convolution of Fourier–Jacobi coefficient families on `UnitaryTubeSpace γ₀`. -/
def tubeFourierJacobiConvolution {s t : Type*} (FJ₁ FJ₂ : Matrix s s ℂ → Matrix t s ℂ → ℂ)
    (β : Matrix s s ℂ) (w : Matrix t s ℂ) : ℂ :=
  ∑' p : {p : Matrix s s ℂ × Matrix s s ℂ // p.1 + p.2 = β}, FJ₁ p.1.1 w * FJ₂ p.1.2 w

private lemma hasTubeFourierJacobiExpansion_mul_aux {s t : Type*} [Fintype s] [Fintype t]
    [DecidableEq t] {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    {f₁ f₂ : UnitaryTubeSpace (s := s) γ₀ → ℂ} {FJ₁ FJ₂ : Matrix s s ℂ → Matrix t s ℂ → ℂ}
    (h₁ : HasTubeFourierJacobiExpansion L γ₀ f₁ FJ₁)
    (h₂ : HasTubeFourierJacobiExpansion L γ₀ f₂ FJ₂)
    (hs₁ : ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) • FJ₁ β Z.w‖)
    (hs₂ : ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) • FJ₂ β Z.w‖) :
    HasTubeFourierJacobiExpansion L γ₀ (f₁ * f₂) (tubeFourierJacobiConvolution FJ₁ FJ₂) ∧
      ∀ Z : UnitaryTubeSpace (s := s) γ₀, Summable fun β : Matrix s s ℂ ↦
        ‖Complex.expTwoPiI ((β * Z.tau).trace) •
          tubeFourierJacobiConvolution FJ₁ FJ₂ β Z.w‖ := by
  classical
  have hsupp : ∀ β, tubeFourierJacobiConvolution FJ₁ FJ₂ β ≠ 0 →
      β ∈ hermitianDualLattice L ∧ β.PosSemidef := fun β hβ ↦ by
    by_contra hnot
    apply hβ
    ext w
    have hz : ∀ p : {p : Matrix s s ℂ × Matrix s s ℂ // p.1 + p.2 = β},
        FJ₁ p.1.1 w * FJ₂ p.1.2 w = 0 := fun ⟨⟨β₁, β₂⟩, hp⟩ ↦ by
      by_cases h1 : FJ₁ β₁ = 0; · simp [h1]
      by_cases h2 : FJ₂ β₂ = 0; · simp [h2]
      exact (hnot ⟨hp ▸ (hermitianDualLattice L).add_mem (h₁.1 β₁ h1).1 (h₂.1 β₂ h2).1,
        hp ▸ (h₁.1 β₁ h1).2.add (h₂.1 β₂ h2).2⟩).elim
    simp only [Pi.zero_apply, tubeFourierJacobiConvolution, hz, tsum_zero]
  have hconv : ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      HasSum (fun β ↦ Complex.expTwoPiI ((β * Z.tau).trace) •
        tubeFourierJacobiConvolution FJ₁ FJ₂ β Z.w) (f₁ Z * f₂ Z) ∧
        Summable fun β ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) •
          tubeFourierJacobiConvolution FJ₁ FJ₂ β Z.w‖ := fun Z ↦ by
    let a₁ : Matrix s s ℂ → ℂ := fun β ↦ Complex.expTwoPiI ((β * Z.tau).trace) * FJ₁ β Z.w
    let a₂ : Matrix s s ℂ → ℂ := fun β ↦ Complex.expTwoPiI ((β * Z.tau).trace) * FJ₂ β Z.w
    have hs1' : HasSum a₁ (f₁ Z) := by simpa [a₁, smul_eq_mul] using h₁.2 Z
    have hs2' : HasSum a₂ (f₂ Z) := by simpa [a₂, smul_eq_mul] using h₂.2 Z
    have hs1_norm : Summable fun β ↦ ‖a₁ β‖ := by simpa [a₁, smul_eq_mul] using hs₁ Z
    have hs2_norm : Summable fun β ↦ ‖a₂ β‖ := by simpa [a₂, smul_eq_mul] using hs₂ Z
    have hprod_sum := summable_mul_of_summable_norm hs1_norm hs2_norm
    have hprod_norm : Summable fun p : Matrix s s ℂ × Matrix s s ℂ ↦ ‖a₁ p.1 * a₂ p.2‖ :=
      summable_norm_iff.mpr hprod_sum
    let eqv := Equiv.sigmaFiberEquiv (fun p : Matrix s s ℂ × Matrix s s ℂ ↦ p.1 + p.2)
    let g : (Σ β : Matrix s s ℂ, {p : Matrix s s ℂ × Matrix s s ℂ // p.1 + p.2 = β}) → ℂ :=
      fun q ↦ a₁ q.2.1.1 * a₂ q.2.1.2
    have hsig_norm : Summable fun q ↦ ‖g q‖ := by
      rw [show (fun q ↦ ‖g q‖) = (fun p ↦ ‖a₁ p.1 * a₂ p.2‖) ∘ eqv from rfl, eqv.summable_iff]
      exact hprod_norm
    have hterm_eq : ∀ β, Complex.expTwoPiI ((β * Z.tau).trace) •
        tubeFourierJacobiConvolution FJ₁ FJ₂ β Z.w =
        ∑' p : {p : Matrix s s ℂ × Matrix s s ℂ // p.1 + p.2 = β}, a₁ p.1.1 * a₂ p.1.2 :=
      fun β ↦ by
        rw [smul_eq_mul]; unfold tubeFourierJacobiConvolution; rw [← tsum_mul_left]
        refine tsum_congr fun ⟨⟨β₁, β₂⟩, hp⟩ ↦ ?_
        have hadd : (β * Z.tau).trace = (β₁ * Z.tau).trace + (β₂ * Z.tau).trace := by
          rw [← hp, Matrix.add_mul, Matrix.trace_add]
        simp only [a₁, a₂, hadd, Complex.expTwoPiI_add]; ring
    have houter := hsig_norm.of_norm.hasSum.sigma fun β ↦ (hprod_sum.subtype _).hasSum
    rw [show (∑' b : (β : Matrix s s ℂ) × {p : Matrix s s ℂ × Matrix s s ℂ // p.1 + p.2 = β},
        g b) = ∑' p : Matrix s s ℂ × Matrix s s ℂ, a₁ p.1 * a₂ p.2 from
        eqv.tsum_eq (fun p ↦ a₁ p.1 * a₂ p.2),
      (tsum_mul_tsum_of_summable_norm hs1_norm hs2_norm).symm, hs1'.tsum_eq, hs2'.tsum_eq]
      at houter
    refine ⟨houter.congr_fun hterm_eq, (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun β ↦ norm_tsum_le_tsum_norm (hprod_norm.subtype _)) hsig_norm.sigma).congr
      fun β ↦ congrArg norm (hterm_eq β).symm⟩
  exact ⟨⟨hsupp, fun Z ↦ (hconv Z).1⟩, fun Z ↦ (hconv Z).2⟩

/-- Product of two tube Fourier–Jacobi expansions has Fourier–Jacobi expansion given by
`tubeFourierJacobiConvolution`. -/
theorem hasTubeFourierJacobiExpansion_mul {s t : Type*} [Fintype s]
    [Fintype t] [DecidableEq t] {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    {f₁ f₂ : UnitaryTubeSpace (s := s) γ₀ → ℂ} {FJ₁ FJ₂ : Matrix s s ℂ → Matrix t s ℂ → ℂ}
    (h₁ : HasTubeFourierJacobiExpansion L γ₀ f₁ FJ₁)
    (h₂ : HasTubeFourierJacobiExpansion L γ₀ f₂ FJ₂)
    (hs₁ : ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) • FJ₁ β Z.w‖)
    (hs₂ : ∀ Z : UnitaryTubeSpace (s := s) γ₀,
      Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) • FJ₂ β Z.w‖) :
    HasTubeFourierJacobiExpansion L γ₀ (f₁ * f₂) (tubeFourierJacobiConvolution FJ₁ FJ₂) :=
  (hasTubeFourierJacobiExpansion_mul_aux h₁ h₂ hs₁ hs₂).1

/-- Predicate asserting that `f : UnitaryTubeSpace γ₀ → ℂ` admits a Fourier–Jacobi expansion
whose coefficients take values in a subring `R ⊆ ℂ` at every `w ∈ W₀` (e.g. `W₀ = {0}` or
`W₀ = Set.univ`). -/
def HasTubeSubringFourierJacobiExpansion {s t : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    (L : AddSubgroup (Matrix s s ℂ)) (γ₀ : GL t ℂ) (W₀ : Set (Matrix t s ℂ)) (R : Subring ℂ)
    (f : UnitaryTubeSpace (s := s) γ₀ → ℂ) : Prop :=
  ∃ FJ : Matrix s s ℂ → Matrix t s ℂ → ℂ,
    HasTubeFourierJacobiExpansion L γ₀ f FJ ∧
      (∀ Z : UnitaryTubeSpace (s := s) γ₀,
        Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w‖) ∧
      (∀ (β : Matrix s s ℂ) (w : Matrix t s ℂ), w ∈ W₀ → FJ β w ∈ R)

theorem hasTubeSubringFourierJacobiExpansion_iff {s t : Type*} [Fintype s] [Fintype t]
    [DecidableEq t] (L : AddSubgroup (Matrix s s ℂ)) (γ₀ : GL t ℂ) (W₀ : Set (Matrix t s ℂ))
    (R : Subring ℂ) (f : UnitaryTubeSpace (s := s) γ₀ → ℂ) :
    HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R f ↔
      ∃ FJ : Matrix s s ℂ → Matrix t s ℂ → ℂ, HasTubeFourierJacobiExpansion L γ₀ f FJ ∧
        (∀ Z : UnitaryTubeSpace (s := s) γ₀,
          Summable fun β : Matrix s s ℂ ↦ ‖Complex.expTwoPiI ((β * Z.tau).trace) • FJ β Z.w‖) ∧
        (∀ (β : Matrix s s ℂ) (w : Matrix t s ℂ), w ∈ W₀ → FJ β w ∈ R) := Iff.rfl

/-- Subring closure of `HasTubeSubringFourierJacobiExpansion` under constants in `R`, addition,
negation, scalar multiplication by elements of `R`, and pointwise multiplication. -/
theorem tubeFourierJacobi_subring_closed {s t : Type*} [Fintype s]
    [Fintype t] [DecidableEq t] {d : ℕ} {L : AddSubgroup (Matrix s s ℂ)} {γ₀ : GL t ℂ}
    (bDual : Fin d → Matrix s s ℂ) (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual))
    (W₀ : Set (Matrix t s ℂ)) (R : Subring ℂ) :
    (∀ c ∈ R, HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R (fun _ ↦ c)) ∧
      (∀ {f₁ f₂}, HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R f₁ →
        HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R f₂ →
        HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R (f₁ + f₂)) ∧
      (∀ {f}, HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R f →
        HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R (-f)) ∧
      (∀ {c : ℂ}, c ∈ R → ∀ {f}, HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R f →
        HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R (c • f)) ∧
      (∀ {f₁ f₂}, HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R f₁ →
        HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R f₂ →
        HasTubeSubringFourierJacobiExpansion L γ₀ W₀ R (f₁ * f₂)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    refine ⟨fun β _ ↦ if β = 0 then c else 0,
      hasTubeFourierJacobiExpansion_const L γ₀ c, fun Z ↦ ?_, fun β _ _ ↦ ?_⟩
    · exact ((hasSum_ite_eq (0 : Matrix s s ℂ) ‖c‖).congr_fun fun β ↦ by
        by_cases h0 : β = 0 <;> simp [h0]).summable
    · by_cases h0 : β = 0 <;> simp [h0, hc, R.zero_mem]
  · rintro f₁ f₂ ⟨FJ₁, h₁, hs₁, hR₁⟩ ⟨FJ₂, h₂, hs₂, hR₂⟩
    refine ⟨FJ₁ + FJ₂, hasTubeFourierJacobiExpansion_add h₁ h₂, fun Z ↦ ?_, fun β w hw ↦ ?_⟩
    · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun β ↦ by rw [Pi.add_apply, Pi.add_apply, smul_add]; exact norm_add_le _ _)
        ((hs₁ Z).add (hs₂ Z))
    · exact R.add_mem (hR₁ β w hw) (hR₂ β w hw)
  · rintro f ⟨FJ, h, hs, hR⟩
    refine ⟨-FJ, hasTubeFourierJacobiExpansion_neg h,
      fun Z ↦ (hs Z).congr fun β ↦ by simp [norm_neg], fun β w hw ↦ R.neg_mem (hR β w hw)⟩
  · intro c hc f ⟨FJ, h, hs, hR⟩
    refine ⟨c • FJ, hasTubeFourierJacobiExpansion_smul c h, fun Z ↦ ?_, fun β w hw ↦ ?_⟩
    · exact ((hs Z).mul_left ‖c‖).congr fun β ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring
    · exact R.mul_mem hc (hR β w hw)
  · rintro f₁ f₂ ⟨FJ₁, h₁, hs₁, hR₁⟩ ⟨FJ₂, h₂, hs₂, hR₂⟩
    obtain ⟨hmul, hsmul⟩ := hasTubeFourierJacobiExpansion_mul_aux h₁ h₂ hs₁ hs₂
    refine ⟨tubeFourierJacobiConvolution FJ₁ FJ₂, hmul, hsmul, fun β w hw ↦ ?_⟩
    have hfin := finite_hermitianDualLattice_posSemidef_trace_le bDual hb_ind hsub
      (Matrix.PosDef.one : (1 : Matrix s s ℂ).PosDef) β.trace.re
    let P : Type _ := {p : Matrix s s ℂ × Matrix s s ℂ // p.1 + p.2 = β}
    let ψ : Matrix s s ℂ → P := fun β₁ ↦ ⟨(β₁, β - β₁), add_sub_cancel β₁ β⟩
    have hS_fin : {p : P | FJ₁ p.1.1 w * FJ₂ p.1.2 w ≠ 0}.Finite := by
      refine (hfin.image ψ).subset fun ⟨⟨β₁, β₂⟩, hp⟩ hne ↦ ?_
      have hm₁ := h₁.1 β₁ fun h0 ↦ left_ne_zero_of_mul hne (congrFun h0 w)
      have hm₂ := h₂.1 β₂ fun h0 ↦ right_ne_zero_of_mul hne (congrFun h0 w)
      have hnn2 : 0 ≤ β₂.trace.re := by
        simpa using (re_trace_mul_nonneg_of_posSemidef_posDef hm₂.2
          (Matrix.PosDef.one : (1 : Matrix s s ℂ).PosDef)).1
      have hle : (β₁ * (1 : Matrix s s ℂ)).trace.re ≤ β.trace.re := by
        rw [Matrix.mul_one, ← hp, Matrix.trace_add, Complex.add_re]; linarith
      exact ⟨β₁, ⟨hm₁.1, hm₁.2, hle⟩,
        Subtype.ext (Prod.ext rfl (by dsimp [ψ]; rw [← hp]; abel))⟩
    unfold tubeFourierJacobiConvolution
    rw [tsum_eq_sum (s := hS_fin.toFinset)]
    · exact R.sum_mem fun p _ ↦ R.mul_mem (hR₁ p.1.1 w hw) (hR₂ p.1.2 w hw)
    · intro p hp; by_contra hne; exact hp (hS_fin.mem_toFinset.mpr hne)

end HeisenbergCocycleAndSubalgebra

/-! ### 5. Explicit Holomorphic `GU(2, 1)` Heisenberg Theta Series -/

section Picard21Theta

/-- Canonical Picard `GU(2, 1)` parameter `γ₀ = (i/2) • 1` corresponding to `T₀ = 1` in
`SiegelPicardDomain`. -/
def picard21SkewParam : GL (Fin 1) ℂ :=
  skewParamOfPosDef (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef)

theorem coe_picard21SkewParam :
    (picard21SkewParam : Matrix (Fin 1) (Fin 1) ℂ) = (Complex.I / 2) • 1 := by
  unfold picard21SkewParam; rw [coe_skewParamOfPosDef, inv_one]

theorem posDef_neg_I_smul_picard21SkewParam :
    (-Complex.I • (picard21SkewParam : Matrix (Fin 1) (Fin 1) ℂ)).PosDef :=
  posDef_neg_I_smul_skewParamOfPosDef (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef)

theorem picard21SkewParam_conjTranspose :
    (picard21SkewParam : Matrix (Fin 1) (Fin 1) ℂ)ᴴ =
      -(picard21SkewParam : Matrix (Fin 1) (Fin 1) ℂ) :=
  conjTranspose_eq_neg_of_posDef_neg_I_smul posDef_neg_I_smul_picard21SkewParam

theorem coe_inv_picard21SkewParam :
    ((picard21SkewParam⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) =
      (-2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hmul : ((-2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
      (picard21SkewParam : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    rw [coe_picard21SkewParam, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      show (-2 * Complex.I) * (Complex.I / 2) = 1 by linear_combination -Complex.I_mul_I, one_smul]
  calc ((picard21SkewParam⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ)
      = (((-2 * Complex.I) • 1) * (picard21SkewParam : Matrix (Fin 1) (Fin 1) ℂ)) *
          ((picard21SkewParam⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) := by
          rw [hmul, Matrix.one_mul]
    _ = (-2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          rw [Matrix.mul_assoc, ← Units.val_mul]; simp

/-- Explicit holomorphic `GU(2, 1)` Heisenberg theta series of index `k` and characteristic `r`. -/
def picard21Theta (k : ℕ) (r : ℤ) (u : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * (k : ℂ) * u ^ 2) *
    ModularForm.siegelJacobiTheta (1 : Matrix (Fin 1) (Fin 1) ℝ)
      !![((r : ℝ) / (4 * (k : ℝ)))] 0 ((4 * (k : ℂ) * Complex.I) • 1) ((4 * (k : ℂ) * u) • 1)

private lemma isSiegelUpperHalf_four_k_I {k : ℕ} (hk : 0 < k) :
    ((4 * (k : ℂ) * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).IsSiegelUpperHalf := by
  rw [Matrix.isSiegelUpperHalf_fin_one_iff]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.mul_im,
    Complex.mul_re, Complex.I_re, Complex.I_im]
  norm_num; linarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk]

private lemma siegelJacobiThetaTerm_finOne (k : ℕ) (r : ℤ) (z : ℂ)
    (g : Matrix (Fin 1) (Fin 1) ℤ) :
    ModularForm.siegelJacobiThetaTerm (1 : Matrix (Fin 1) (Fin 1) ℝ)
        !![((r : ℝ) / (4 * (k : ℝ)))] 0 ((4 * (k : ℂ) * Complex.I) • 1)
        ((4 * (k : ℂ) * z) • 1) g =
      Complex.expTwoPiI
        ((2 * (k : ℂ) * Complex.I * ((g 0 0 : ℂ) + ↑((r : ℝ) / (4 * (k : ℝ)))) ^ 2) +
          ((g 0 0 : ℂ) + ↑((r : ℝ) / (4 * (k : ℝ)))) * (4 * (k : ℂ) * z)) := by
  rw [ModularForm.siegelJacobiThetaTerm_def]
  congr 1
  have ha0 : (!![((r : ℝ) / (4 * (k : ℝ)))] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
      (r : ℝ) / (4 * (k : ℝ)) := rfl
  simp only [Matrix.trace_fin_one, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply_eq, Matrix.zero_apply,
    Fin.sum_univ_one, smul_eq_mul, ha0, Complex.ofReal_zero, Complex.ofReal_one]
  ring

theorem picard21Theta_add_one {k : ℕ} (hk : 0 < k) (r : ℤ) (u : ℂ) :
    picard21Theta k r (u + 1) =
      Complex.exp (2 * Real.pi * (k : ℂ) * (2 * u + 1)) * picard21Theta k r u := by
  unfold picard21Theta
  have hk_real : (4 * (k : ℝ)) ≠ 0 := by positivity
  have htheta :
      ModularForm.siegelJacobiTheta (1 : Matrix (Fin 1) (Fin 1) ℝ)
        !![((r : ℝ) / (4 * (k : ℝ)))] 0 ((4 * (k : ℂ) * Complex.I) • 1)
        ((4 * (k : ℂ) * (u + 1)) • 1) =
      ModularForm.siegelJacobiTheta (1 : Matrix (Fin 1) (Fin 1) ℝ)
        !![((r : ℝ) / (4 * (k : ℝ)))] 0 ((4 * (k : ℂ) * Complex.I) • 1)
        ((4 * (k : ℂ) * u) • 1) := by
    simp only [ModularForm.siegelJacobiTheta_def, siegelJacobiThetaTerm_finOne]
    refine tsum_congr fun g ↦ ?_
    have hexp :
        2 * (k : ℂ) * Complex.I * ((g 0 0 : ℂ) + ↑((r : ℝ) / (4 * (k : ℝ)))) ^ 2 +
            ((g 0 0 : ℂ) + ↑((r : ℝ) / (4 * (k : ℝ)))) * (4 * (k : ℂ) * (u + 1)) =
          (2 * (k : ℂ) * Complex.I * ((g 0 0 : ℂ) + ↑((r : ℝ) / (4 * (k : ℝ)))) ^ 2 +
            ((g 0 0 : ℂ) + ↑((r : ℝ) / (4 * (k : ℝ)))) * (4 * (k : ℂ) * u)) +
            ((4 * (k : ℤ) * g 0 0 + r : ℤ) : ℂ) := by
      push_cast; have hkC : (4 * (k : ℂ)) ≠ 0 := by exact_mod_cast hk_real
      field_simp [hkC]; ring
    rw [hexp, Complex.expTwoPiI_add, Complex.expTwoPiI_intCast, mul_one]
  rw [htheta, show Complex.exp (2 * Real.pi * (k : ℂ) * (u + 1) ^ 2) =
      Complex.exp (2 * Real.pi * (k : ℂ) * (2 * u + 1)) *
        Complex.exp (2 * Real.pi * (k : ℂ) * u ^ 2) by
    rw [← Complex.exp_add]; congr 1; ring]; ring

theorem picard21Theta_add_I {k : ℕ} (_hk : 0 < k) (r : ℤ) (u : ℂ) :
    picard21Theta k r (u + Complex.I) =
      Complex.exp (2 * Real.pi * (k : ℂ) - 4 * Real.pi * Complex.I * (k : ℂ) * u) *
        picard21Theta k r u := by
  unfold picard21Theta
  have htheta :
      ModularForm.siegelJacobiTheta (1 : Matrix (Fin 1) (Fin 1) ℝ)
        !![((r : ℝ) / (4 * (k : ℝ)))] 0 ((4 * (k : ℂ) * Complex.I) • 1)
        ((4 * (k : ℂ) * (u + Complex.I)) • 1) =
      Complex.exp (4 * Real.pi * (k : ℂ) - 8 * Real.pi * Complex.I * (k : ℂ) * u) *
        ModularForm.siegelJacobiTheta (1 : Matrix (Fin 1) (Fin 1) ℝ)
          !![((r : ℝ) / (4 * (k : ℝ)))] 0 ((4 * (k : ℂ) * Complex.I) • 1)
          ((4 * (k : ℂ) * u) • 1) := by
    simp only [ModularForm.siegelJacobiTheta_def, ← tsum_mul_left]
    rw [← (Equiv.addRight (-Matrix.of fun _ _ : Fin 1 ↦ (1 : ℤ))).tsum_eq]
    refine tsum_congr fun g ↦ ?_
    simp only [Equiv.coe_addRight, siegelJacobiThetaTerm_finOne, Matrix.add_apply,
      Matrix.neg_apply, Matrix.of_apply, Int.cast_add, Int.cast_neg, Int.cast_one]
    have harg :
        2 * (k : ℂ) * Complex.I * ((g 0 0 : ℂ) + -1 + ↑((r : ℝ) / (4 * (k : ℝ)))) ^ 2 +
            ((g 0 0 : ℂ) + -1 + ↑((r : ℝ) / (4 * (k : ℝ)))) *
              (4 * (k : ℂ) * (u + Complex.I)) =
          (-2 * (k : ℂ) * Complex.I - 4 * (k : ℂ) * u) +
            (2 * (k : ℂ) * Complex.I * ((g 0 0 : ℂ) + ↑((r : ℝ) / (4 * (k : ℝ)))) ^ 2 +
              ((g 0 0 : ℂ) + ↑((r : ℝ) / (4 * (k : ℝ)))) * (4 * (k : ℂ) * u)) := by ring
    rw [harg, Complex.expTwoPiI_add, Complex.expTwoPiI_def]
    congr 1; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hexp_u : Complex.exp (2 * Real.pi * (k : ℂ) * (u + Complex.I) ^ 2) =
      Complex.exp (-2 * Real.pi * (k : ℂ) + 4 * Real.pi * Complex.I * (k : ℂ) * u) *
        Complex.exp (2 * Real.pi * (k : ℂ) * u ^ 2) := by
    rw [← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  rw [htheta, hexp_u, show ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) from
    fun _ _ _ _ ↦ by ring, ← Complex.exp_add]
  congr 2; ring

private lemma picard21Cocycle_finOne (k : ℕ) (u u₀ : ℂ) :
    Complex.expTwoPiI ((((k : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
      ((u₀ • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
          ((picard21SkewParam⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) *
          (u • (1 : Matrix (Fin 1) (Fin 1) ℂ)) +
        (2⁻¹ : ℂ) • ((u₀ • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
          ((picard21SkewParam⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) *
          (u₀ • (1 : Matrix (Fin 1) (Fin 1) ℂ))))).trace) =
      Complex.exp (4 * Real.pi * (k : ℂ) * star u₀ * u +
        2 * Real.pi * (k : ℂ) * star u₀ * u₀) := by
  rw [coe_inv_picard21SkewParam, Matrix.trace_fin_one, Complex.expTwoPiI_def]
  congr 1
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Fin.sum_univ_one, smul_eq_mul, mul_one]
  ring_nf; rw [Complex.I_sq]; ring

/-- Full Gaussian-integer `ℤ[i]` Heisenberg theta transformation law for `picard21Theta`. -/
theorem picard21Theta_gaussianInt_cocycle {k : ℕ} (hk : 0 < k) (r : ℤ) (u : ℂ)
    (g : GaussianInt) :
    picard21Theta k r (u + (g : ℂ)) =
      Complex.expTwoPiI ((((k : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        ((((g : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
            ((picard21SkewParam⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) *
            (u • (1 : Matrix (Fin 1) (Fin 1) ℂ))) +
          (2⁻¹ : ℂ) • (((g : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
            ((picard21SkewParam⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) *
            ((g : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))))).trace) *
        picard21Theta k r u := by
  rw [picard21Cocycle_finOne]
  have hreal : ∀ (a : ℤ) (z : ℂ), picard21Theta k r (z + (a : ℂ)) =
      Complex.exp (4 * Real.pi * (k : ℂ) * (a : ℂ) * z +
        2 * Real.pi * (k : ℂ) * (a : ℂ) * (a : ℂ)) * picard21Theta k r z := by
    intro a; induction a using Int.induction_on with
    | zero => intro z; simp
    | succ n ih =>
      intro z; rw [Int.cast_add, Int.cast_one, ← add_assoc, picard21Theta_add_one hk, ih z,
        ← mul_assoc, ← Complex.exp_add]; congr 1; congr 1; ring
    | pred n ih =>
      intro z
      have h := picard21Theta_add_one hk r (z + ((-(n : ℤ) - 1 : ℤ) : ℂ))
      rw [show z + (((-(n : ℤ) - 1 : ℤ) : ℤ) : ℂ) + 1 = z + ((-(n : ℤ) : ℤ) : ℂ) by
        push_cast; ring] at h
      have h1 := congrArg (Complex.exp (-(2 * Real.pi * (k : ℂ) *
        (2 * (z + ((-(n : ℤ) - 1 : ℤ) : ℂ)) + 1))) * ·) h
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
        Int.cast_sub, Int.cast_one] at h1
      rw [Int.cast_sub, Int.cast_one, ← h1, ih z, ← mul_assoc, ← Complex.exp_add]; congr 1
      congr 1; ring
  have himag : ∀ (b : ℤ) (z : ℂ), picard21Theta k r (z + (b : ℂ) * Complex.I) =
      Complex.exp (-4 * Real.pi * (k : ℂ) * (b : ℂ) * Complex.I * z +
        2 * Real.pi * (k : ℂ) * (b : ℂ) * (b : ℂ)) * picard21Theta k r z := by
    intro b; induction b using Int.induction_on with
    | zero => intro z; simp
    | succ n ih =>
      intro z; rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
        picard21Theta_add_I hk, ih z, ← mul_assoc, ← Complex.exp_add]
      congr 1; congr 1; ring_nf; rw [Complex.I_sq]; ring
    | pred n ih =>
      intro z
      have h := picard21Theta_add_I hk r (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * Complex.I)
      rw [show z + (((-(n : ℤ) - 1 : ℤ) : ℂ)) * Complex.I + Complex.I =
        z + ((-(n : ℤ) : ℤ) : ℂ) * Complex.I by push_cast; ring] at h
      have h1 := congrArg (Complex.exp (-(2 * Real.pi * (k : ℂ) - 4 * Real.pi * Complex.I *
        (k : ℂ) * (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * Complex.I))) * ·) h
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
        Int.cast_sub, Int.cast_one] at h1
      rw [Int.cast_sub, Int.cast_one, ← h1, ih z, ← mul_assoc, ← Complex.exp_add]
      congr 1; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hg : (g : ℂ) = (g.re : ℂ) + (g.im : ℂ) * Complex.I := by simp [GaussianInt.toComplex_def]
  have hstar_g : star ((g.re : ℂ) + (g.im : ℂ) * Complex.I) =
      (g.re : ℂ) - (g.im : ℂ) * Complex.I := by
    rw [Complex.star_def, map_add, map_mul, map_intCast, map_intCast, Complex.conj_I]; ring
  rw [hg, ← add_assoc, himag g.im, hreal g.re, ← mul_assoc, ← Complex.exp_add, hstar_g]
  congr 1
  rw [show (-4 * Real.pi * (k : ℂ) * (g.im : ℂ) * Complex.I * (u + (g.re : ℂ)) +
      2 * Real.pi * (k : ℂ) * (g.im : ℂ) * (g.im : ℂ)) +
      (4 * Real.pi * (k : ℂ) * (g.re : ℂ) * u +
      2 * Real.pi * (k : ℂ) * (g.re : ℂ) * (g.re : ℂ)) =
      (4 * Real.pi * (k : ℂ) * ((g.re : ℂ) - (g.im : ℂ) * Complex.I) * u +
      2 * Real.pi * (k : ℂ) * ((g.re : ℂ) - (g.im : ℂ) * Complex.I) *
      ((g.re : ℂ) + (g.im : ℂ) * Complex.I)) +
      2 * Real.pi * Complex.I * ((-2 * (k : ℤ) * g.re * g.im : ℤ) : ℂ) by
    push_cast; ring_nf; rw [Complex.I_sq]; ring, Complex.exp_add, ← Complex.expTwoPiI_def,
    Complex.expTwoPiI_intCast, mul_one]

theorem picard21Theta_zero_ne_zero {k : ℕ} (hk : 0 < k) : picard21Theta k 0 0 ≠ 0 := by
  unfold picard21Theta
  rw [show (2 * Real.pi * (k : ℂ) * (0 : ℂ) ^ 2) = 0 by ring, Complex.exp_zero, one_mul]
  let a₀ : Matrix (Fin 1) (Fin 1) ℝ := !![((0 : ℤ) : ℝ) / (4 * (k : ℝ))]
  let τ₀ : Matrix (Fin 1) (Fin 1) ℂ := (4 * (k : ℂ) * Complex.I) • 1
  let z₀ : Matrix (Fin 1) (Fin 1) ℂ := (4 * (k : ℂ) * (0 : ℂ)) • 1
  have hsum : Summable (ModularForm.siegelJacobiThetaTerm (1 : Matrix (Fin 1) (Fin 1) ℝ)
      a₀ 0 τ₀ z₀) := ModularForm.summable_siegelJacobiThetaTerm
    (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) a₀ 0
    (isSiegelUpperHalf_four_k_I hk) z₀
  have hterm_re : ∀ g : Matrix (Fin 1) (Fin 1) ℤ,
      (ModularForm.siegelJacobiThetaTerm (1 : Matrix (Fin 1) (Fin 1) ℝ) a₀ 0 τ₀ z₀ g).re =
        Real.exp (-4 * Real.pi * (k : ℝ) * (g 0 0 : ℝ) ^ 2) := fun g ↦ by
    dsimp only [a₀, τ₀, z₀]
    rw [siegelJacobiThetaTerm_finOne, Complex.expTwoPiI_def]
    have harg : 2 * Real.pi * Complex.I *
        (2 * (k : ℂ) * Complex.I * ((g 0 0 : ℂ) + ↑(((0 : ℤ) : ℝ) / (4 * (k : ℝ)))) ^ 2 +
          ((g 0 0 : ℂ) + ↑(((0 : ℤ) : ℝ) / (4 * (k : ℝ)))) * (4 * (k : ℂ) * 0)) =
        ((-4 * Real.pi * (k : ℝ) * (g 0 0 : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hre : 0 < (ModularForm.siegelJacobiTheta (1 : Matrix (Fin 1) (Fin 1) ℝ) a₀ 0 τ₀ z₀).re := by
    rw [ModularForm.siegelJacobiTheta_def, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum]
    simp_rw [Complex.reCLM_apply, hterm_re]
    exact Summable.tsum_pos (by simpa [hterm_re] using Complex.reCLM.summable hsum)
      (fun g ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
  intro h0
  dsimp only [a₀, τ₀, z₀] at hre; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre

theorem differentiable_picard21Theta {k : ℕ} (hk : 0 < k) (r : ℤ) :
    Differentiable ℂ (picard21Theta k r) := by
  refine Differentiable.mul (by fun_prop) fun u ↦ ?_
  let R : ℝ := ‖u‖ + 1
  let F : Matrix (Fin 1) (Fin 1) ℤ → ℂ → ℂ := fun g z ↦
    ModularForm.siegelJacobiThetaTerm (1 : Matrix (Fin 1) (Fin 1) ℝ)
      !![((r : ℝ) / (4 * (k : ℝ)))] 0 ((4 * (k : ℂ) * Complex.I) • 1) ((4 * (k : ℂ) * z) • 1) g
  let M : Matrix (Fin 1) (Fin 1) ℤ → ℝ :=
    fun g ↦ ‖F g (-(R : ℂ) * Complex.I)‖ + ‖F g ((R : ℂ) * Complex.I)‖
  have hnorm : ∀ (g : Matrix (Fin 1) (Fin 1) ℤ) (z : ℂ), ‖F g z‖ =
      Real.exp (-4 * Real.pi * (k : ℝ) * ((g 0 0 : ℝ) + (r : ℝ) / (4 * (k : ℝ))) ^ 2 -
        8 * Real.pi * (k : ℝ) * ((g 0 0 : ℝ) + (r : ℝ) / (4 * (k : ℝ))) * z.im) := by
    intro g z; dsimp only [F]; rw [siegelJacobiThetaTerm_finOne, Complex.norm_expTwoPiI]; congr 1
    set x : ℝ := (g 0 0 : ℝ) + (r : ℝ) / (4 * (k : ℝ))
    have hx : (g 0 0 : ℂ) + ↑((r : ℝ) / (4 * (k : ℝ))) = (x : ℂ) := by
      dsimp only [x]; push_cast; rfl
    rw [hx, show 2 * (k : ℂ) * Complex.I * (x : ℂ) ^ 2 + (x : ℂ) * (4 * (k : ℂ) * z) =
        (((2 * (k : ℝ) * x ^ 2 : ℝ) : ℂ) * Complex.I) + (((4 * (k : ℝ) * x : ℝ) : ℂ) * z) by
      push_cast; ring, Complex.add_im]
    simp [Complex.mul_im, -Complex.ofReal_pow]; ring
  let σ : ∀ w : Matrix (Fin 1) (Fin 1) ℂ, Summable fun g ↦ ‖ModularForm.siegelJacobiThetaTerm
      (1 : Matrix (Fin 1) (Fin 1) ℝ) !![((r : ℝ) / (4 * (k : ℝ)))] 0
        ((4 * (k : ℂ) * Complex.I) • 1) w g‖ := fun w ↦
    ModularForm.summable_norm_siegelJacobiThetaTerm
      (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
      !![((r : ℝ) / (4 * (k : ℝ)))] 0 (isSiegelUpperHalf_four_k_I hk) w
  have hM_sum : Summable M :=
    (σ ((4 * (k : ℂ) * (-(R : ℂ) * Complex.I)) • 1)).add
      (σ ((4 * (k : ℂ) * ((R : ℂ) * Complex.I)) • 1))
  have hbound : ∀ (g : Matrix (Fin 1) (Fin 1) ℤ) (z : ℂ), z ∈ Metric.ball u 1 → ‖F g z‖ ≤ M g := by
    intro g z hz
    have hz_norm : ‖z‖ ≤ R := by
      have hdist : ‖z - u‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have := norm_add_le (z - u) u; rw [sub_add_cancel] at this; linarith
    obtain ⟨hle_neg, hle_pos⟩ := abs_le.mp ((Complex.abs_im_le_norm z).trans hz_norm)
    let x : ℝ := (g 0 0 : ℝ) + (r : ℝ) / (4 * (k : ℝ))
    have hkpi : (0 : ℝ) ≤ 8 * Real.pi * (k : ℝ) := by positivity
    rcases le_or_gt 0 x with hx | hx
    · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
      rw [hnorm g z, hnorm g (-(R : ℂ) * Complex.I), Real.exp_le_exp]
      have : (-(R : ℂ) * Complex.I).im = -R := by simp
      have hmul := mul_le_mul_of_nonneg_right hle_neg (mul_nonneg hkpi hx)
      rw [this]; change _ - 8 * Real.pi * (k : ℝ) * x * z.im ≤ _ - 8 * Real.pi * (k : ℝ) * x * (-R)
      linarith
    · refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
      rw [hnorm g z, hnorm g ((R : ℂ) * Complex.I), Real.exp_le_exp]
      have : ((R : ℂ) * Complex.I).im = R := by simp
      have hmul := mul_le_mul_of_nonpos_right hle_pos (by nlinarith : 8 * Real.pi * (k : ℝ) * x ≤ 0)
      rw [this]; change _ - 8 * Real.pi * (k : ℝ) * x * z.im ≤ _ - 8 * Real.pi * (k : ℝ) * x * R
      linarith
  have hdiff_F : ∀ g : Matrix (Fin 1) (Fin 1) ℤ, DifferentiableOn ℂ (F g) (Metric.ball u 1) := by
    intro g z _; dsimp only [F]
    simp only [siegelJacobiThetaTerm_finOne, Complex.expTwoPiI_def]; fun_prop
  exact ((Complex.differentiableOn_tsum_of_summable_norm hM_sum hdiff_F Metric.isOpen_ball
    hbound).differentiableAt (Metric.ball_mem_nhds u one_pos)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by simp only [ModularForm.siegelJacobiTheta_def, F])

-- Concrete `GU(2, 1)` Fourier–Jacobi theta witness at `Z₀ = origin (Fin 1) picard21SkewParam`.
example :
    let γ₀ := picard21SkewParam
    let L := AddSubgroup.closure {(1 : Matrix (Fin 1) (Fin 1) ℂ)}
    let f : UnitaryTubeSpace (s := Fin 1) γ₀ → ℂ :=
      fun Z ↦ Complex.expTwoPiI (Z.tau 0 0) * picard21Theta 1 0 (Z.w 0 0)
    let FJ : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ → ℂ :=
      fun β w ↦ if β = (1 : Matrix (Fin 1) (Fin 1) ℂ) then picard21Theta 1 0 (w 0 0) else 0
    HasTubeFourierJacobiExpansion L γ₀ f FJ ∧
      (∀ g : GaussianInt, picard21Theta 1 0 (0 + (g : ℂ)) =
        Complex.expTwoPiI ((((1 : ℕ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) *
          ((2⁻¹ : ℂ) • (((g : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
            ((picard21SkewParam⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) *
            ((g : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))))).trace) * picard21Theta 1 0 0) ∧
      f (UnitaryTubeSpace.origin (Fin 1) γ₀) ≠ 0 := by
  classical
  refine ⟨⟨fun β hβ ↦ ?_, fun Z ↦ ?_⟩, fun g ↦ ?_, ?_⟩
  · have h1 : β = 1 := by by_contra hne; exact hβ (by ext w; simp [hne])
    subst h1
    refine ⟨mem_hermitianDualLattice_iff.mpr ⟨Matrix.isHermitian_one, fun X hX ↦ ?_⟩,
      Matrix.PosSemidef.one⟩
    induction hX using AddSubgroup.closure_induction with
    | mem x hx => rcases hx with rfl; exact ⟨1, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy => obtain ⟨kx, hkx⟩ := ihx; obtain ⟨ky, hky⟩ := ihy; exact ⟨kx + ky, by
        rw [Matrix.one_mul] at hkx hky ⊢; rw [Matrix.trace_add, hkx, hky, Int.cast_add]⟩
    | neg x _ ihx =>
      obtain ⟨kx, hkx⟩ := ihx
      exact ⟨-kx, by rw [Matrix.one_mul] at hkx ⊢; rw [Matrix.trace_neg, hkx, Int.cast_neg]⟩
  · convert hasSum_ite_eq (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (Complex.expTwoPiI (Z.tau 0 0) * picard21Theta 1 0 (Z.w 0 0)) with β
    by_cases h1 : β = 1 <;> [(subst h1; simp [Matrix.trace_fin_one]); simp [h1]]
  · simpa using picard21Theta_gaussianInt_cocycle one_pos 0 0 g
  · dsimp only
    rw [tau_eq_tubeTau, w_eq_tubeW, UnitaryTubeSpace.val_origin, tubeTau_tubePoint, tubeW_tubePoint]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply]
    exact mul_ne_zero (Complex.expTwoPiI_ne_zero _) (picard21Theta_zero_ne_zero one_pos)

end Picard21Theta

end PaperLib.HermitianModular
