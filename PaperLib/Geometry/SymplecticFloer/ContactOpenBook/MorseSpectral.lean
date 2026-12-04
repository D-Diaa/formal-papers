/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.SpectralSequence.HomologicalCollapse
public import PaperLib.Geometry.SymplecticFloer.ConleyZehnder.Basic
public import PaperLib.Geometry.SymplecticFloer.ConleyZehnder.Defs
public import PaperLib.Geometry.SymplecticFloer.ConleyZehnder.FixedPoint
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Basic
public import TauCeti.Analysis.Matrix.Cayley
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Localization

/-!
# General Morse–Conley–Zehnder Shift and Filtered Floer Borel–Moore Spectral Sequences

Reusable Layer 3 infrastructure for general Morse critical-point Conley–Zehnder index shifts and
action-filtered Floer homology spectral sequences abutting from Borel–Moore homology:

1. **General Morse–Conley–Zehnder shift**: over any $2n$-dimensional boundaryless smooth manifold
   and any tangent trivialization $\Phi \colon T_{x_0} M \simeq \mathbb{R}^n \times \mathbb{R}^n$
   (in particular, any Darboux symplectomorphism on a symplectic manifold, without diagonal
   assumptions on the critical Hessian), the signature identity for the symmetric critical Hessian
   matrix and the Robbin–Salamon Conley–Zehnder localization shift
   $n - \mathrm{ind}_{\mathrm{Morse}}(f, x_0)$.
2. **Action-filtered McLean Floer & Borel–Moore spectral sequence
   (`TauCeti.ActionFilteredFloerComplex`, `CochainComplex.floerFirstPageBorelMooreIso`)**: proved in
   standard Lean axioms, spectral sequence interface built on
   `CochainComplex.homologicalFiltrationSpectralSequence` and
   `TauCeti.LocalCoefficientSystem.borelMooreHomology`, identifying the $E^1$ page with a direct
   sum $\bigoplus_i H_*^{\mathrm{BM}}(B_i; \mathbb{Z}/2\mathbb{Z})$ over action-separated
   fixed-point components, together with single-component abutment and global vanishing corollaries.
3. **Concrete `[Nontrivial]` witnesses**: non-diagonal symmetric Morse–CZ witness on
   $\mathbb{R} \times \mathbb{R}$ (`TauCeti.nonDiagMorseCZ_witness`) and nontrivial single-point
   Floer Borel–Moore spectral-sequence witness (`TauCeti.floerSpectralSequence_witness`).

## Main declarations

- `TauCeti.signature_criticalHessianMatrix_eq`, `TauCeti.morse_conleyZehnderIndex_eq_sub`.
- `TauCeti.ActionFilteredFloerComplex`, `TauCeti.ActionFilteredFloerComplex.spectralSequence`,
  `TauCeti.ActionFilteredFloerComplex.firstPageIsoBorelMoore`,
  `TauCeti.ActionFilteredFloerComplex.isZero_firstPage_of_not_mem`,
  `CochainComplex.floerFirstPageBorelMooreIso`,
  `CochainComplex.floerSingleComponentAbutmentIso`,
  `CochainComplex.floer_isZero_homology_of_borelMoore_isZero`.
- `TauCeti.nonDiagMorseCZ_witness`, `TauCeti.floerSpectralSequence_witness`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Category Limits Matrix Matrix.UnitaryGroup Module Set Topology
open scoped Manifold MatrixOrder

namespace TauCeti

/-! ### 1. General Morse Critical-Point and Fixed-Point Conley–Zehnder Shift -/

section GeneralMorseCZ

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- At any nondegenerate critical point `x₀` of a smooth function `f : M → ℝ` and any linear
tangent trivialization
`Φ : TangentSpace I x₀ ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`
(in particular, any Darboux symplectomorphism on a symplectic manifold `(M, ω)`, without any
diagonal assumption on the Hessian), the signature of the symmetric Hessian Gram matrix in the
transported basis equals `2 * n - 2 * manifoldMorseIndex I f x₀`. -/
theorem signature_criticalHessianMatrix_eq
    {n : ℕ} {f : M → ℝ} {x₀ : M}
    (hnd : IsManifoldNondegenerateCriticalPoint I f x₀)
    (Φ : TangentSpace I x₀ ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    let b : Basis (Fin n ⊕ Fin n) ℝ (TangentSpace I x₀) :=
      (stdSymplecticBasis (Fin n)).map Φ.toLinearEquiv.symm
    Matrix.signature (b.criticalHessianMatrix (I := I) (x := x₀) f) =
      (2 * n : ℤ) - 2 * (manifoldMorseIndex I f x₀ : ℤ) := by
  intro b
  let Hmat := b.criticalHessianMatrix (I := I) (x := x₀) f
  let Q := Hmat.toQuadraticForm'
  have hQ_nd : Q.Nondegenerate := by
    rw [← QuadraticMap.nondegenerate_polar_iff]
    have hdet : Hmat.det ≠ 0 :=
      b.criticalHessian_isInvertible_iff_det_ne_zero.mp hnd.isInvertible_criticalHessian
    have hsym : Hmat.IsSymm :=
      b.criticalHessianMatrix_isSymm hnd.contMDiffAt
    have hsym_uv (u v : (Fin n ⊕ Fin n) → ℝ) : v ⬝ᵥ Hmat *ᵥ u = u ⬝ᵥ Hmat *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym.apply j i]
      ring
    have hpol : ∀ u v : (Fin n ⊕ Fin n) → ℝ,
        QuadraticMap.polarBilin Q u v = 2 * (u ⬝ᵥ Hmat *ᵥ v) := fun u v ↦ by
      change (Q (u + v) - Q u - Q v) = 2 * (u ⬝ᵥ Hmat *ᵥ v)
      simp only [Q, Matrix.toQuadraticForm'_apply]
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym_uv u v]
      ring
    have hsepL : (QuadraticMap.polarBilin Q).SeparatingLeft := by
      refine LinearMap.separatingLeft_iff_ker_eq_bot.mpr (LinearMap.ker_eq_bot'.mpr fun u hu ↦ ?_)
      have hHu0 : Hmat *ᵥ u = 0 := by
        ext i
        dsimp
        have hi : QuadraticMap.polarBilin Q u (Pi.single i 1) = 0 := by rw [hu]; rfl
        rw [hpol] at hi
        have hdot : Pi.single i (1 : ℝ) ⬝ᵥ Hmat *ᵥ u = (Hmat *ᵥ u) i := by simp
        have h0 : 2 * (Hmat *ᵥ u) i = 0 := by
          calc 2 * (Hmat *ᵥ u) i = 2 * (Pi.single i (1 : ℝ) ⬝ᵥ Hmat *ᵥ u) := by rw [hdot]
            _ = 2 * (u ⬝ᵥ Hmat *ᵥ Pi.single i 1) := by rw [hsym_uv]
            _ = 0 := hi
        linarith
      exact Matrix.eq_zero_of_mulVec_eq_zero hdet hHu0
    have hsym_pol : (QuadraticMap.polarBilin Q).IsSymm :=
      ⟨fun u v ↦ by rw [hpol, hpol, hsym_uv]; rfl⟩
    exact hsym_pol.isRefl.nondegenerate_iff_separatingLeft.2 hsepL
  have hsum : _root_.sigPos Q + _root_.sigNeg Q = 2 * n := by
    have hs := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQ_nd
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at hs
    omega
  have hneg : _root_.sigNeg Q = manifoldMorseIndex I f x₀ :=
    b.sigNeg_toQuadraticForm_criticalHessianMatrix
  rw [Matrix.signature_def]
  dsimp only [Q, Hmat] at hsum hneg
  omega

/-- **General Morse–Conley–Zehnder localization shift**: for any nondegenerate critical point `x₀`
of a smooth function `f : M → ℝ`, any linear tangent trivialization `Φ` (in particular, any
Darboux symplectomorphism on a symplectic manifold `(M, ω)`), and any continuous path
`Ψ : Path A₀ A₁` in `GLSymplectic (Fin n) ℝ` whose graph unitary frames have Souriau maps given by
the Cayley transforms of a symmetric path interpolating from `0` to the critical Hessian matrix
`H₀ = b.criticalHessianMatrix f`, the Conley–Zehnder path index equals
`n - manifoldMorseIndex I f x₀` (with zero diagonal assumption on `H₀`). -/
theorem morse_conleyZehnderIndex_eq_sub
    {n : ℕ} {f : M → ℝ} {x₀ : M}
    (hnd : IsManifoldNondegenerateCriticalPoint I f x₀)
    (Φ : TangentSpace I x₀ ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    {A₀ A₁ : GLSymplectic (Fin n) ℝ} (Ψ : Path A₀ A₁)
    {S : unitInterval → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hSc : Continuous S) (hS : ∀ t, (S t).IsHermitian)
    (hS0 : S 0 = 0)
    (hS1 : S 1 = ((stdSymplecticBasis (Fin n)).map Φ.toLinearEquiv.symm).criticalHessianMatrix f)
    (hΨ : ∀ t, (Matrix.UnitaryGroup.souriau (GLSymplectic.graphUnitaryFrame (Ψ t)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
      Matrix.cayley ((S t).map ((↑) : ℝ → ℂ))) :
    GLSymplectic.conleyZehnderIndex Ψ = (n : ℝ) - (manifoldMorseIndex I f x₀ : ℝ) := by
  rw [GLSymplectic.conleyZehnderIndex_def,
    Matrix.UnitaryGroup.maslovIndex_eq_signature_sub_of_souriau_eq_cayley
      (Ψ.map GLSymplectic.continuous_graphUnitaryFrame) hSc hS (fun t ↦ hΨ t),
    hS0, hS1, Matrix.signature_zero, Int.cast_zero, sub_zero,
    signature_criticalHessianMatrix_eq hnd Φ]
  push_cast
  ring

end GeneralMorseCZ

/-! ### 2. Action-Filtered McLean Floer & Borel–Moore Spectral Sequence Interface -/

section FilteredFloerSpectralSequence

/-- An **action-filtered Floer cochain complex** over `ZMod 2` associated with finitely many
action-ordered fixed-point components `components : Fin N → TopCat`: a `ℤ`-graded cochain complex
`complex` over `ModuleCat (ZMod 2)`, an increasing finite filtration
`filtration : ℤ → Subobject complex` starting at `⊥` (`p ≤ 0`) and reaching `⊤` (`N ≤ p`),
together with graded-piece isomorphisms identifying each subquotient homology `(F_{i+1} / F_i)`
with the shifted Borel–Moore homology of `components i` shifted by `degreeShift i`. -/
structure ActionFilteredFloerComplex (N : ℕ) where
  /-- The action-ordered compact connected fixed-point components `B_0, ..., B_{N-1}`. -/
  components : Fin N → TopCat.{0}
  /-- Maslov / Conley–Zehnder degree shift of each component `B_i`. -/
  degreeShift : Fin N → ℤ
  /-- The underlying Floer cochain complex over `ZMod 2`. -/
  complex : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ
  /-- The action filtration on the Floer complex. -/
  filtration : ℤ → Subobject complex
  /-- Monotonicity of the action filtration. -/
  monotone_filtration : Monotone filtration
  /-- Lower bound: the filtration vanishes below level `0`. -/
  filtration_zero : filtration 0 = ⊥
  /-- Upper bound: the filtration exhausts the complex at level `N`. -/
  filtration_top : filtration (N : ℤ) = ⊤
  /-- Identification of the `(i + 1)`-th graded piece homology with the Borel–Moore homology of
  `components i` shifted by `degreeShift i`. -/
  gradedHomologyIso : ∀ (i : Fin N) (q : ℤ),
    (cokernel (Subobject.ofLE (filtration (i : ℤ)) (filtration ((i : ℤ) + 1))
      (monotone_filtration (by lia)))).homology (-(((i : ℤ) + 1) + q)) ≅
      (if 0 ≤ (i : ℤ) + 1 + q - degreeShift i then
        LocalCoefficientSystem.borelMooreHomology
          ((LocalCoefficientSystem.constantFunctor (components i)).obj
            (ModuleCat.of (ZMod 2) (ZMod 2)))
          ((i : ℤ) + 1 + q - degreeShift i).toNat
      else ModuleCat.of (ZMod 2) PUnit)

namespace ActionFilteredFloerComplex

variable {N : ℕ} (C : ActionFilteredFloerComplex N)

/-- The canonical homological spectral sequence of the action filtration on `C.complex`. -/
def spectralSequence :
    SpectralSequence (ModuleCat.{0} (ZMod 2))
      (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 :=
  CochainComplex.homologicalFiltrationSpectralSequence C.filtration C.monotone_filtration

@[simp]
theorem spectralSequence_def :
    C.spectralSequence =
      CochainComplex.homologicalFiltrationSpectralSequence C.filtration C.monotone_filtration :=
  rfl

/-- Each `E¹_{i + 1, q}` term of the action-filtration spectral sequence is canonically
isomorphic to the shifted Borel–Moore homology of the `i`-th fixed-point component `B_i` over
`ZMod 2`. -/
def firstPageIsoBorelMoore (i : Fin N) (q : ℤ) :
    (C.spectralSequence.page 1 le_rfl).X ((i : ℤ) + 1, q) ≅
      (if 0 ≤ (i : ℤ) + 1 + q - C.degreeShift i then
        LocalCoefficientSystem.borelMooreHomology
          ((LocalCoefficientSystem.constantFunctor (C.components i)).obj
            (ModuleCat.of (ZMod 2) (ZMod 2)))
          ((i : ℤ) + 1 + q - C.degreeShift i).toNat
      else ModuleCat.of (ZMod 2) PUnit) :=
  (CochainComplex.homologicalFiltrationSpectralSequenceFirstPageXIso
    C.filtration C.monotone_filtration ((i : ℤ) + 1) q) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} (ZMod 2)) _ _).mapIso
      (Subobject.cokernelOfLEIsoOfEq (by rw [show (i : ℤ) + 1 - 1 = (i : ℤ) by lia]) rfl _ _) ≪≫
    C.gradedHomologyIso i q

/-- Outside the active filtration columns `1 ≤ p ≤ N`, the `E¹` page of the action-filtered
Floer spectral sequence vanishes. -/
theorem isZero_firstPage_of_not_mem {p q : ℤ} (hp : p ≤ 0 ∨ (N : ℤ) < p) :
    IsZero ((C.spectralSequence.page 1 le_rfl).X (p, q)) := by
  have heq : C.filtration (p - 1) = C.filtration p := by
    rcases hp with hp0 | hpN
    · have h1 : C.filtration (p - 1) = ⊥ :=
        le_bot_iff.mp (C.filtration_zero ▸ C.monotone_filtration (by lia : p - 1 ≤ 0))
      have h2 : C.filtration p = ⊥ :=
        le_bot_iff.mp (C.filtration_zero ▸ C.monotone_filtration hp0)
      exact h1.trans h2.symm
    · have h1 : C.filtration (p - 1) = ⊤ :=
        top_le_iff.mp (C.filtration_top ▸ C.monotone_filtration (by lia : (N : ℤ) ≤ p - 1))
      have h2 : C.filtration p = ⊤ :=
        top_le_iff.mp (C.filtration_top ▸ C.monotone_filtration (by lia : (N : ℤ) ≤ p))
      exact h1.trans h2.symm
  have : IsIso (Subobject.ofLE (C.filtration (p - 1)) (C.filtration p)
      (C.monotone_filtration (by lia))) :=
    ⟨Subobject.ofLE (C.filtration p) (C.filtration (p - 1)) (le_of_eq heq.symm),
      by rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl],
      by rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl]⟩
  have hck : IsZero (cokernel (Subobject.ofLE (C.filtration (p - 1)) (C.filtration p)
      (C.monotone_filtration (by lia)))) := Limits.isZero_cokernel_of_epi _
  have hzh := (HomologicalComplex.acyclic_of_isZero _ hck (-(p + q))).isZero_homology
  exact IsZero.of_iso hzh
    (CochainComplex.homologicalFiltrationSpectralSequenceFirstPageXIso
      C.filtration C.monotone_filtration p q)

end ActionFilteredFloerComplex

end FilteredFloerSpectralSequence

end TauCeti

namespace CochainComplex

/-- **Action-filtered Floer first page isomorphism**: the total `E¹` column sum along total
degree `n` (`p + q = n`) of an `ActionFilteredFloerComplex N` is isomorphic to the direct sum over
all fixed-point components `i : Fin N` of the shifted Borel–Moore homology
`H^{\mathrm{BM}}_{n - \mathrm{shift}_i}(B_i; \mathbb{Z}/2\mathbb{Z})`. -/
def floerFirstPageBorelMooreIso {N : ℕ} (C : TauCeti.ActionFilteredFloerComplex N) (n : ℤ) :
    (⨁ fun i : Fin N ↦ (C.spectralSequence.page 1 le_rfl).X ((i : ℤ) + 1, n - ((i : ℤ) + 1))) ≅
      (⨁ fun i : Fin N ↦
        if 0 ≤ n - C.degreeShift i then
          TauCeti.LocalCoefficientSystem.borelMooreHomology
            ((TauCeti.LocalCoefficientSystem.constantFunctor (C.components i)).obj
              (ModuleCat.of (ZMod 2) (ZMod 2)))
            (n - C.degreeShift i).toNat
        else ModuleCat.of (ZMod 2) PUnit) :=
  Limits.biproduct.mapIso fun i ↦
    (C.firstPageIsoBorelMoore i (n - ((i : ℤ) + 1))).trans
      (eqToIso (by rw [show (i : ℤ) + 1 + (n - ((i : ℤ) + 1)) = n by lia]))

/-- **Single-component Floer abutment**: when an action-filtered Floer complex has a single
active fixed-point component (`N = 1`), its homology in degree `-n` is canonically isomorphic to
the shifted Borel–Moore homology of that component. -/
def floerSingleComponentAbutmentIso (C : TauCeti.ActionFilteredFloerComplex 1) (n : ℤ) :
    (if 0 ≤ n - C.degreeShift 0 then
      TauCeti.LocalCoefficientSystem.borelMooreHomology
        ((TauCeti.LocalCoefficientSystem.constantFunctor (C.components 0)).obj
          (ModuleCat.of (ZMod 2) (ZMod 2)))
        (n - C.degreeShift 0).toNat
    else ModuleCat.of (ZMod 2) PUnit) ≅ C.complex.homology (-n) := by
  have hcol : ∀ p q : ℤ, p ≠ 1 → IsZero ((C.spectralSequence.page 1 le_rfl).X (p, q)) :=
    fun p _ hp ↦ C.isZero_firstPage_of_not_mem (by omega)
  have e₁ := (C.firstPageIsoBorelMoore 0 (n - 1)).symm ≪≫
    CochainComplex.homologicalFiltrationSingleColumnAbutmentIso C.filtration C.monotone_filtration
      C.filtration_zero C.filtration_top (by lia : (0 : ℤ) < 1) le_rfl hcol (n - 1)
  have heq : -(1 + (n - 1)) = -n := by lia
  have heq_idx : ((0 : Fin 1) : ℤ) + 1 + (n - 1) = n := by simp
  exact eqToIso (by rw [heq_idx]) ≪≫ e₁ ≪≫
    eqToIso (congrArg (fun k : ℤ ↦ C.complex.homology k) heq)

/-- **Global Borel–Moore vanishing forces Floer acyclicity**: if the shifted Borel–Moore
homology over `ZMod 2` of every fixed-point component vanishes in every degree, then the
total Floer homology `C.complex.homology m` vanishes for all `m : ℤ`. -/
theorem floer_isZero_homology_of_borelMoore_isZero {N : ℕ}
    (C : TauCeti.ActionFilteredFloerComplex N)
    (hbm : ∀ (i : Fin N) (k : ℕ),
      IsZero (TauCeti.LocalCoefficientSystem.borelMooreHomology
        ((TauCeti.LocalCoefficientSystem.constantFunctor (C.components i)).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))) k))
    (m : ℤ) : IsZero (C.complex.homology m) := by
  refine CochainComplex.isZero_homology_of_homologicalFiltration_firstPage_isZero_all
    C.filtration C.monotone_filtration C.filtration_zero C.filtration_top ?_ m
  intro p q
  by_cases hp : p ≤ 0 ∨ (N : ℤ) < p
  · exact C.isZero_firstPage_of_not_mem hp
  · push Not at hp
    have hlt : (p - 1).toNat < N := by omega
    let i : Fin N := ⟨(p - 1).toNat, hlt⟩
    have hip : (i : ℤ) + 1 = p := by dsimp [i]; omega
    have hz : IsZero (if 0 ≤ (i : ℤ) + 1 + q - C.degreeShift i then
        TauCeti.LocalCoefficientSystem.borelMooreHomology
          ((TauCeti.LocalCoefficientSystem.constantFunctor (C.components i)).obj
            (ModuleCat.of (ZMod 2) (ZMod 2)))
          ((i : ℤ) + 1 + q - C.degreeShift i).toNat
      else ModuleCat.of (ZMod 2) PUnit) := by
      split_ifs
      · exact hbm i _
      · exact (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of (ZMod 2) PUnit)).mpr
          inferInstance
    exact IsZero.of_iso hz (eqToIso (congrArg (fun r ↦ (C.spectralSequence.page 1 le_rfl).X (r, q))
      hip.symm) ≪≫ C.firstPageIsoBorelMoore i q)

end CochainComplex

namespace TauCeti

/-! ### 3. Concrete `[Nontrivial]` Morse–CZ and Spectral Sequence Witnesses -/

section MorseSpectralWitnesses

/-- **Non-diagonal Morse–CZ `[Nontrivial]` witness**: on `ℝ × ℝ` with standard symplectic form,
the non-diagonal quadratic Morse function `f (q, p) = q ^ 2 + 2 * q * p - p ^ 2` has a
nondegenerate critical point at `0` with `manifoldMorseIndex = 1` (not diagonal!). -/
theorem nonDiagMorseCZ_witness :
    let f : ℝ × ℝ → ℝ := fun x ↦ x.1 ^ 2 + 2 * x.1 * x.2 - x.2 ^ 2
    ∃ (_ : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, ℝ × ℝ) f 0),
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) f 0 = 1 := by
  intro f
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by fun_prop
  let D₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let D₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hderiv : ∀ x : ℝ × ℝ, fderiv ℝ f x =
      (2 * x.1 + 2 * x.2) • D₁ + (2 * x.1 - 2 * x.2) • D₂ := fun x ↦ by
    have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 ^ 2) ((2 * x.1) • D₁) x := by
      have hp := (D₁.hasFDerivAt (x := x)).pow 2
      simpa [D₁, nsmul_eq_mul, mul_comm, mul_assoc] using hp
    have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ 2 * (y.1 * y.2))
        ((2 * x.2) • D₁ + (2 * x.1) • D₂) x := by
      have hmul := ((D₁.hasFDerivAt (x := x)).mul (D₂.hasFDerivAt (x := x))).const_mul 2
      have hadd : (2 * x.2) • D₁ + (2 * x.1) • D₂ = (2 : ℝ) • (D₁ x • D₂ + D₂ x • D₁) := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [D₁, D₂]; ring
      rw [hadd]
      exact hmul
    have h3 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2 ^ 2) ((2 * x.2) • D₂) x := by
      have hp := (D₂.hasFDerivAt (x := x)).pow 2
      simpa [D₂, nsmul_eq_mul, mul_comm, mul_assoc] using hp
    have hsum : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 ^ 2 + 2 * (y.1 * y.2) - y.2 ^ 2)
        (((2 * x.1) • D₁ + ((2 * x.2) • D₁ + (2 * x.1) • D₂)) - (2 * x.2) • D₂) x :=
      (h1.add h2).sub h3
    have hf_eq : f = fun y : ℝ × ℝ ↦ y.1 ^ 2 + 2 * (y.1 * y.2) - y.2 ^ 2 := by
      ext y; simp [f]; ring
    rw [hf_eq, hsum.fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [D₁, D₂]; ring
  have hcrit : mvfderiv 𝓘(ℝ, ℝ × ℝ) f 0 = 0 := by
    rw [mvfderiv_eq_fderiv, hderiv 0]
    simp
  have hhess : ∀ u v : ℝ × ℝ, fderiv ℝ (fderiv ℝ f) 0 u v =
      2 * u.1 * v.1 + 2 * u.1 * v.2 + 2 * u.2 * v.1 - 2 * u.2 * v.2 := by
    intro u v
    have hfd : fderiv ℝ f = fun x : ℝ × ℝ ↦
        (2 * x.1 + 2 * x.2) • D₁ + (2 * x.1 - 2 * x.2) • D₂ := funext hderiv
    rw [hfd]
    have hA : HasFDerivAt (fun x : ℝ × ℝ ↦ (2 * x.1 + 2 * x.2) • D₁)
        (((2 : ℝ) • D₁ + (2 : ℝ) • D₂).smulRight D₁) 0 := by
      have ha : HasFDerivAt (fun x : ℝ × ℝ ↦ 2 * x.1 + 2 * x.2) ((2 : ℝ) • D₁ + (2 : ℝ) • D₂) 0 :=
        ((D₁.hasFDerivAt (x := (0 : ℝ × ℝ))).const_mul 2).add
          ((D₂.hasFDerivAt (x := (0 : ℝ × ℝ))).const_mul 2)
      exact ha.smul_const D₁
    have hB : HasFDerivAt (fun x : ℝ × ℝ ↦ (2 * x.1 - 2 * x.2) • D₂)
        (((2 : ℝ) • D₁ - (2 : ℝ) • D₂).smulRight D₂) 0 := by
      have hb : HasFDerivAt (fun x : ℝ × ℝ ↦ 2 * x.1 - 2 * x.2) ((2 : ℝ) • D₁ - (2 : ℝ) • D₂) 0 :=
        ((D₁.hasFDerivAt (x := (0 : ℝ × ℝ))).const_mul 2).sub
          ((D₂.hasFDerivAt (x := (0 : ℝ × ℝ))).const_mul 2)
      exact hb.smul_const D₂
    have hAB := hA.add hB
    have heq_fn : (fun x : ℝ × ℝ ↦ (2 * x.1 + 2 * x.2) • D₁ + (2 * x.1 - 2 * x.2) • D₂) =
        ((fun x : ℝ × ℝ ↦ (2 * x.1 + 2 * x.2) • D₁) +
          fun x : ℝ × ℝ ↦ (2 * x.1 - 2 * x.2) • D₂) := rfl
    rw [heq_fn, hAB.fderiv]
    simp [D₁, D₂]
    ring
  have hhess_crit : ∀ u v : ℝ × ℝ, criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u v =
      fderiv ℝ (fderiv ℝ f) 0 u v := fun u v ↦ by
    rw [← fderiv_fderiv_comp_chartAt_symm (u := f) (y := (0 : ℝ × ℝ)) u v]
    have hch : chartAt (ℝ × ℝ) (0 : ℝ × ℝ) = OpenPartialHomeomorph.refl (ℝ × ℝ) := rfl
    have hext : (f ∘ (chartAt (ℝ × ℝ) (0 : ℝ × ℝ)).symm) = f := by rw [hch]; rfl
    have hpt : chartAt (ℝ × ℝ) (0 : ℝ × ℝ) (0 : ℝ × ℝ) = (0 : ℝ × ℝ) := rfl
    rw [hext, hpt]
  have hinv : (criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0).IsInvertible := by
    let invL : (StrongDual ℝ (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) :=
      (((4⁻¹ : ℝ) • ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) +
          (4⁻¹ : ℝ) • ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).prod
        ((4⁻¹ : ℝ) • ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) -
          (4⁻¹ : ℝ) • ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))))
    refine ContinuousLinearMap.IsInvertible.of_inverse
        (g := (invL : (StrongDual ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) (0 : ℝ × ℝ))) →L[ℝ]
          TangentSpace 𝓘(ℝ, ℝ × ℝ) (0 : ℝ × ℝ))) ?_ ?_
    · refine ContinuousLinearMap.ext fun φ ↦ ContinuousLinearMap.ext fun v ↦ ?_
      let φ₀ : StrongDual ℝ (ℝ × ℝ) := φ
      let v₀ : ℝ × ℝ := v
      change criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 (invL φ₀) v₀ = φ₀ v₀
      rw [hhess_crit (invL φ₀) v₀, hhess]
      have hv : v₀ = v₀.1 • ((1 : ℝ), (0 : ℝ)) + v₀.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hφ_eq : φ₀ v₀ = v₀.1 * φ₀ ((1 : ℝ), (0 : ℝ)) + v₀.2 * φ₀ ((0 : ℝ), (1 : ℝ)) := by
        conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hinv1 : (invL φ₀).1 = (φ₀ ((1 : ℝ), (0 : ℝ)) + φ₀ ((0 : ℝ), (1 : ℝ))) / 4 := by
        simp [invL]; ring
      have hinv2 : (invL φ₀).2 = (φ₀ ((1 : ℝ), (0 : ℝ)) - φ₀ ((0 : ℝ), (1 : ℝ))) / 4 := by
        simp [invL]; ring
      rw [hφ_eq, hinv1, hinv2]
      ring
    · refine ContinuousLinearMap.ext fun u ↦ ?_
      let u₀ : ℝ × ℝ := u
      change invL (criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀) = u₀
      have hu1 : (invL (criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀)).1 = u₀.1 := by
        have hinv1 : (invL (criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀)).1 =
            (criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀ ((1 : ℝ), (0 : ℝ)) +
              criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀ ((0 : ℝ), (1 : ℝ))) / 4 := by
          change (4⁻¹ : ℝ) * criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀ ((1 : ℝ), (0 : ℝ)) +
            (4⁻¹ : ℝ) * criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀ ((0 : ℝ), (1 : ℝ)) = _
          ring
        rw [hinv1, hhess_crit u₀ _, hhess_crit u₀ _, hhess, hhess]
        ring
      have hu2 : (invL (criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀)).2 = u₀.2 := by
        have hinv2 : (invL (criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀)).2 =
            (criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀ ((1 : ℝ), (0 : ℝ)) -
              criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀ ((0 : ℝ), (1 : ℝ))) / 4 := by
          change (4⁻¹ : ℝ) * criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀ ((1 : ℝ), (0 : ℝ)) -
            (4⁻¹ : ℝ) * criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u₀ ((0 : ℝ), (1 : ℝ)) = _
          ring
        rw [hinv2, hhess_crit u₀ _, hhess_crit u₀ _, hhess, hhess]
        ring
      exact Prod.ext hu1 hu2
  have hnd : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, ℝ × ℝ) f 0 :=
    (isManifoldNondegenerateCriticalPoint_iff_criticalHessian).2
      ⟨(hf_smooth.of_le (by simp)).contMDiff.contMDiffAt, hcrit, hinv⟩
  refine ⟨hnd, ?_⟩
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian]
  let Q := (criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0).toBilinForm.toQuadraticMap
  have hQ_eq (u : ℝ × ℝ) : Q u = 2 * (u.1 + u.2) ^ 2 - 4 * u.2 ^ 2 := by
    change criticalHessian 𝓘(ℝ, ℝ × ℝ) f 0 u u = _
    rw [hhess_crit u u, hhess u u]
    ring
  let e : TangentSpace 𝓘(ℝ, ℝ × ℝ) (0 : ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearEquiv.ofLinearMap
      ((LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ))
      ((LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ))
      (LinearMap.ext fun x ↦ Prod.ext (by change (x.1 - x.2) + x.2 = x.1; ring) rfl)
      (LinearMap.ext fun x ↦ by
        let x₀ : ℝ × ℝ := x
        exact Prod.ext (by change (x₀.1 + x₀.2) - x₀.2 = x₀.1; ring) rfl)
  let Q₁ : QuadraticForm ℝ ℝ := (2 : ℝ) • QuadraticMap.sq (R := ℝ)
  let Q₂ : QuadraticForm ℝ ℝ := (-4 : ℝ) • QuadraticMap.sq (R := ℝ)
  let Qdiag : QuadraticForm ℝ (ℝ × ℝ) := Q₁.prod Q₂
  have heqiv : Q.Equivalent Qdiag := ⟨⟨e, fun u ↦ by
    change Qdiag (e u) = Q u
    rw [hQ_eq u]
    have he1 : (e u).1 = u.1 + u.2 := rfl
    have he2 : (e u).2 = u.2 := rfl
    simp only [Qdiag, QuadraticMap.prod_apply, Q₁, Q₂, smul_apply, QuadraticMap.sq_apply,
      smul_eq_mul, he1, he2]
    ring⟩⟩
  rw [heqiv.sigNeg_eq]
  have hpos_neg : sigNeg Q₁ = 0 := by
    rw [show Q₁ = (2 : ℝ) • QuadraticMap.sq (R := ℝ) from rfl,
      QuadraticForm.sigNeg_smul_of_pos _ two_pos]
    exact (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).1 fun x ↦ by
      simp [QuadraticMap.sq_apply, mul_self_nonneg]
  have hneg_neg : sigNeg Q₂ = 1 := by
    have h4 : Q₂ = -((4 : ℝ) • QuadraticMap.sq (R := ℝ)) := by
      ext x; simp [Q₂]
    rw [h4, sigNeg_neg, QuadraticForm.sigPos_smul_of_pos _ (by norm_num)]
    have hle := sigPos_le_finrank (QuadraticMap.sq (R := ℝ))
    rw [Module.finrank_self] at hle
    have hge : 1 ≤ sigPos (QuadraticMap.sq (R := ℝ)) := by
      have hnd_sq : (QuadraticMap.sq (R := ℝ) : QuadraticForm ℝ ℝ).Nondegenerate := by
        let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
        change Qsq.Nondegenerate
        rw [← QuadraticMap.nondegenerate_polar_iff]
        have hsym_sq : Qsq.polarBilin.IsSymm :=
          ⟨fun x y ↦ QuadraticMap.polar_comm Qsq x y⟩
        refine hsym_sq.isRefl.nondegenerate_iff_separatingLeft.2 ?_
        refine LinearMap.separatingLeft_iff_ker_eq_bot.mpr (LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_)
        by_contra hx0
        have h2 : Qsq.polarBilin x x = 0 := by rw [hx]; rfl
        simp only [Qsq, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
          QuadraticMap.sq_apply] at h2
        exact hx0 (by nlinarith)
      have hsum_sq := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd_sq
      have h0 : sigNeg (QuadraticMap.sq (R := ℝ)) = 0 :=
        (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).1 fun x ↦ by
          simp [QuadraticMap.sq_apply, mul_self_nonneg]
      rw [Module.finrank_self, h0] at hsum_sq
      omega
    omega
  change sigNeg (Q₁.prod Q₂) = 1
  rw [QuadraticForm.sigNeg_prod, hpos_neg, hneg_neg]

/-- **Floer Borel–Moore spectral sequence `[Nontrivial]` witness**: on the single-point fixed
component `PUnit`, the one-term Floer complex concentrated in degree `0` over `ZMod 2` gives a
concrete `ActionFilteredFloerComplex 1` whose `E¹_{1, -1}` page and `0`-th total homology are
both nontrivial (isomorphic to `ZMod 2`). -/
theorem floerSpectralSequence_witness :
    ∃ (C : ActionFilteredFloerComplex 1),
      ¬ IsZero ((C.spectralSequence.page 1 le_rfl).X (1, -1)) ∧
      ¬ IsZero (C.complex.homology 0) := by
  let pt : TopCat.{0} := TopCat.of PUnit
  let N : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  let L := (LocalCoefficientSystem.constantFunctor pt).obj N
  let BM0 := LocalCoefficientSystem.borelMooreHomology L 0
  let e_bm : BM0 ≅ N :=
    (LocalCoefficientSystem.twistedHomologyIsoBorelMooreHomology L 0).symm ≪≫
      LocalCoefficientSystem.twistedHomologyConstantIso pt N 0 ≪≫
      (TopCat.singularHomology₀Iso pt N) ≪≫ ModuleCat.coprodIsoDirectSum _ ≪≫
      (by
        let huniq : Unique (ZerothHomotopy pt) := ⟨⟨.mk PUnit.unit⟩, fun c ↦ by
          obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
          rfl⟩
        exact (DirectSum.linearEquivFunOnFintype (ZMod 2) (ZerothHomotopy pt)
            (fun _ ↦ ModuleCat.of (ZMod 2) (ZMod 2)) ≪≫ₗ
          LinearEquiv.funUnique (ZerothHomotopy pt) (ZMod 2) (ZMod 2)).toModuleIso)
  let K : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ :=
    (HomologicalComplex.single (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ) 0).obj BM0
  let F : ℤ → Subobject K := fun p ↦ if p ≤ 0 then ⊥ else ⊤
  have hF : Monotone F := fun p₁ p₂ hp ↦ by
    dsimp [F]; split_ifs <;> first | exact le_rfl | exact bot_le | lia
  have hF0 : F 0 = ⊥ := ite_eq_left le_rfl
  have hF1 : F 1 = ⊤ := ite_eq_right (by lia)
  have hk_zero : K.homology 0 ≅ BM0 :=
    (K.isoHomologyπ (-1) 0 ((ComplexShape.up ℤ).prev_eq' (by rw [ComplexShape.up_Rel]; lia))
        (HomologicalComplex.single_obj_d _ _ _ _ _)).symm ≪≫
      K.iCyclesIso 0 1 ((ComplexShape.up ℤ).next_eq' (by rw [ComplexShape.up_Rel]; lia))
        (HomologicalComplex.single_obj_d _ _ _ _ _) ≪≫
      HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 BM0
  have hgrad : ∀ (i : Fin 1) (q : ℤ),
      (cokernel (Subobject.ofLE (F (i : ℤ)) (F ((i : ℤ) + 1)) (hF (by lia)))).homology
        (-(((i : ℤ) + 1) + q)) ≅
        (if 0 ≤ (i : ℤ) + 1 + q - 0 then
          LocalCoefficientSystem.borelMooreHomology L ((i : ℤ) + 1 + q - 0).toNat
        else ModuleCat.of (ZMod 2) PUnit) := fun i q ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    have hzero_bot : Subobject.ofLE (⊥ : Subobject K) (⊤ : Subobject K) bot_le = 0 :=
      (IsZero.of_iso (isZero_zero _) Subobject.botCoeIsoZero).eq_of_src _ _
    have hcok : cokernel (Subobject.ofLE (F ((0 : Fin 1) : ℤ)) (F (((0 : Fin 1) : ℤ) + 1))
        (hF (by lia))) ≅ K :=
      Subobject.cokernelOfLEIsoOfEq hF0 hF1 _ bot_le ≪≫
        cokernelIsoOfEq hzero_bot ≪≫ cokernelZeroIsoTarget ≪≫ asIso (⊤ : Subobject K).arrow
    refine (HomologicalComplex.homologyFunctor (ModuleCat.{0} (ZMod 2)) _ _).mapIso hcok ≪≫ ?_
    by_cases hq : q = -1
    · subst hq
      rw [show -(((0 : Fin 1) : ℤ) + 1 + (-1 : ℤ)) = 0 by simp,
        ite_eq_left (by simp : 0 ≤ ((0 : Fin 1) : ℤ) + 1 + (-1 : ℤ) - 0)]
      exact hk_zero ≪≫ eqToIso (by rw [show ((0 : Fin 1) : ℤ) + 1 + -1 - 0 = 0 by simp]; rfl)
    · have hne0 : -(((0 : Fin 1) : ℤ) + 1 + q) ≠ 0 := by simp; omega
      have hzK : IsZero (K.homology (-(((0 : Fin 1) : ℤ) + 1 + q))) :=
        (K.sc _).isZero_homology_of_isZero_X₂
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 BM0 _ hne0)
      by_cases hpos : 0 ≤ ((0 : Fin 1) : ℤ) + 1 + q - 0
      · rw [ite_eq_left hpos]
        have hkpos : 0 < (((0 : Fin 1) : ℤ) + 1 + q - 0).toNat := by simp at hpos ⊢; omega
        have hz_bm : IsZero (LocalCoefficientSystem.borelMooreHomology L
            (((0 : Fin 1) : ℤ) + 1 + q - 0).toNat) := by
          have e_tw := LocalCoefficientSystem.twistedHomologyIsoBorelMooreHomology L
            (((0 : Fin 1) : ℤ) + 1 + q - 0).toNat
          have e_c := LocalCoefficientSystem.twistedHomologyConstantIso pt N
            (((0 : Fin 1) : ℤ) + 1 + q - 0).toNat
          have hz_s : IsZero (((AlgebraicTopology.singularHomologyFunctor
              (ModuleCat.{0} (ZMod 2)) (((0 : Fin 1) : ℤ) + 1 + q - 0).toNat).obj N).obj pt) :=
            isZero_singularHomologyFunctor_of_contractibleSpace N pt hkpos.ne'
          exact IsZero.of_iso hz_s (e_tw.symm ≪≫ e_c)
        exact IsZero.iso hzK hz_bm
      · rw [ite_eq_right hpos]
        exact IsZero.iso hzK ((ModuleCat.isZero_iff_subsingleton
          (M := ModuleCat.of (ZMod 2) PUnit)).mpr inferInstance)
  let C : ActionFilteredFloerComplex 1 :=
    { components := fun _ ↦ pt
      degreeShift := fun _ ↦ 0
      complex := K
      filtration := F
      monotone_filtration := hF
      filtration_zero := hF0
      filtration_top := hF1
      gradedHomologyIso := hgrad }
  have hntN : ¬ IsZero N := fun hz ↦ by
    rw [ModuleCat.isZero_iff_subsingleton] at hz
    exact false_of_nontrivial_of_subsingleton (ZMod 2)
  have hntK0 : ¬ IsZero (C.complex.homology 0) := fun hz ↦
    hntN (IsZero.of_iso hz (hk_zero ≪≫ e_bm).symm)
  have he1 : (C.spectralSequence.page 1 le_rfl).X (1, -1) ≅ C.complex.homology 0 :=
    (C.firstPageIsoBorelMoore 0 (-1)) ≪≫
      eqToIso (by
        have hnn : 0 ≤ ((0 : Fin 1) : ℤ) + 1 + -1 - C.degreeShift 0 := by simp [C]
        rw [ite_eq_left hnn]
        simp [C]; rfl) ≪≫
      hk_zero.symm
  exact ⟨C, fun hz ↦ hntK0 (IsZero.of_iso hz he1.symm), hntK0⟩

end MorseSpectralWitnesses

end TauCeti
