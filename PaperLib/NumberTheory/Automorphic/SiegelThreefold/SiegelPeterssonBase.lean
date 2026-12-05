/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genus-$2$ Siegel Upper Half-Space, $\mathrm{GSp}_4^+(\mathbb{R})$ Action, and Symplectic Measure

Constructs the genuine analytic genus-$2$ Siegel upper half-space $\mathbb{H}_2$, the
positive-similitude symplectic group $\mathrm{GSp}_4^+(R)$ and its symplectic involution
$g^* = (-J) g^{\mathsf{T}} J$, the fractional linear action $g \cdot Z = (A Z + B)(C Z + D)^{-1}$
with invertibility of $C Z + D$, cocycle law, and imaginary-part transformation, and the
$\mathrm{GSp}_4^+(\mathbb{R})$-invariant symplectic volume measure
$d\mu(Z) = \det(\mathrm{Im}\, Z)^{-3}\, dX\, dY$ via the exact real Fréchet Jacobian.

## Main definitions

* `petRe`, `petIm`, `IsPetUpperHalf2`, `SiegelUpperHalf`: genus-$2$ Siegel upper half-space
  $\mathbb{H}_2 = \{Z = X + i Y \in M_2(\mathbb{C}) \mid Z^{\mathsf{T}} = Z,\; Y > 0\}$.
* `sym2OfVec`, `vecOfSym2`, `siegelDomain`, `siegelCoords`, `ofSiegelDomain`: open coordinate
  embedding $\mathbb{H}_2 \hookrightarrow \mathbb{C}^3$.
* `gspSimilitude`, `IsGSp4Pos`, `GSp4Pos`, `sympInvMat`, `sympInv`, `gspScalar`: positive-similitude
  symplectic group $\mathrm{GSp}_4^+(R)$ and symplectic involution.
* `petAutoFactor`, `gspSmul`: automorphy factor $j(g, Z) = C Z + D$ and action $g \cdot Z$.
* `siegelVolume`, `sym2CongruenceCLM`, `gspSmulFDerivC`: invariant symplectic measure and complex
  Fréchet derivative on $\mathbb{C}^3 \simeq \mathrm{Sym}_2(\mathbb{C})$.

## Main results

* `petPosDef2_iff`, `posDef_map_ofReal`: Sylvester's criterion and complexification of real
  positive-definite $2 \times 2$ matrices.
* `det_gsp4Pos_real`, `gsp4Pos_block_identities`, `isUnit_automorphyFactor`: determinant law
  $\det(g) = \mu(g)^2$, block symplectic identities, and invertibility of $C Z + D$.
* `imMat_gspSmul_eq`, `det_imMat_gspSmul`, `petAutoFactor_mul`: imaginary-part formula,
  determinant transformation $\det(\mathrm{Im}(g \cdot Z)) =
  \mu(g)^2 |\det(C Z + D)|^{-2} \det(\mathrm{Im}\, Z)$, and cocycle identity.
* `det_sym2CongruenceCLM`, `det_gspSmulFDerivR`, `hasFDerivAt_gspCoordsAct`,
  `measurePreserving_gspSmul`, `siegelVolume_pos_of_isOpen`: exact real Jacobian
  $\mu(g)^6 |\det(C Z + D)|^{-6}$ and $\mathrm{GSp}_4^+(\mathbb{R})$-invariance of `siegelVolume`.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983, Chapters I--II.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, Chapter 3.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory Measure Set ENNReal Filter Topology
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
open scoped MatrixGroups NNReal Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase

/-! ### 1. Genus-$2$ Siegel Upper Half-Space $\mathbb{H}_2$ and Coordinate Embedding -/

section SiegelHalfSpace

/-- Entrywise real part of a $2 \times 2$ complex matrix. -/
@[expose]
def petRe (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Z.map Complex.re

/-- Entrywise imaginary part of a $2 \times 2$ complex matrix. -/
@[expose]
def petIm (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Z.map Complex.im

@[simp]
theorem petRe_apply (Z : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : petRe Z i j = (Z i j).re := rfl

@[simp]
theorem petIm_apply (Z : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : petIm Z i j = (Z i j).im := rfl

@[simp] theorem matRe_transpose (Z : Matrix (Fin 2) (Fin 2) ℂ) : petRe Zᵀ = (petRe Z)ᵀ := rfl

@[simp] theorem matIm_transpose (Z : Matrix (Fin 2) (Fin 2) ℂ) : petIm Zᵀ = (petIm Z)ᵀ := rfl

private lemma map_ofReal_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_add {m n : Type*} (A B : Matrix m n ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by ext i j; simp

private lemma map_ofReal_sub {m n : Type*} (A B : Matrix m n ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by ext i j; simp

private lemma map_ofReal_smul {m n : Type*} (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by ext i j; simp

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_ofReal_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (A.map Complex.ofReal).det = (A.det : ℂ) := by
  change (A.map Complex.ofRealHom).det = _; exact (RingHom.map_det Complex.ofRealHom A).symm

/-- Decomposition $Z = \mathrm{Re}(Z) + i \mathrm{Im}(Z)$ for $2 \times 2$ complex matrices. -/
theorem eq_matRe_add_I_smul_matIm (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    Z = (petRe Z).map Complex.ofReal + Complex.I • (petIm Z).map Complex.ofReal := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, petRe_apply, petIm_apply,
    smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Imaginary-part extraction identity $Z - \bar{Z} = 2 i \mathrm{Im}(Z)$ for symmetric
$2 \times 2$ complex matrices. -/
theorem sub_conjTranspose_eq_two_I_smul_matIm {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsSymm) :
    Z - Zᴴ = (2 * Complex.I) • (petIm Z).map Complex.ofReal := by
  ext i j
  have hij : Z j i = Z i j := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hZ.eq
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
    petIm_apply, hij, smul_eq_mul, star_def]
  apply Complex.ext
  · simp
  · simp; ring

/-- Sylvester's criterion for real $2 \times 2$ positive-definite symmetric matrices. -/
theorem petPosDef2_iff (Y : Matrix (Fin 2) (Fin 2) ℝ) :
    Y.PosDef ↔ Y 0 1 = Y 1 0 ∧ 0 < Y 0 0 ∧ 0 < Y.det := by
  constructor
  · intro hY
    refine ⟨?_, hY.diag_pos (i := 0), hY.det_pos⟩
    have hH := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hY.isHermitian.eq
    simpa [Matrix.conjTranspose_apply] using hH
  · rintro ⟨hsym, h00, hdet⟩
    have hH : Y.IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hsym]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ Y *ᵥ x =
        Y 0 0 * (x 0 + (Y 0 1 / Y 0 0) * x 1) ^ 2 + (Y.det / Y 0 0) * x 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, Matrix.det_fin_two, hsym]
      field_simp [h00.ne']
      ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0; apply hx; ext i; fin_cases i <;> assumption
      simp only [hx1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · have h1 : 0 ≤ Y 0 0 * (x 0 + (Y 0 1 / Y 0 0) * x 1) ^ 2 := by positivity
      have h2 : 0 < (Y.det / Y 0 0) * x 1 ^ 2 := by positivity
      linarith

/-- Real positive-definite $2 \times 2$ matrices remain positive-definite over $\mathbb{C}$. -/
theorem posDef_map_ofReal {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef) :
    (Y.map Complex.ofReal).PosDef := by
  have hH : (Y.map Complex.ofReal).IsHermitian := by
    ext i j
    have hji := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) hY.isHermitian.eq
    simpa [Matrix.conjTranspose_apply] using congrArg Complex.ofReal hji
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  let xr : Fin 2 → ℝ := fun i ↦ (v i).re
  let xi : Fin 2 → ℝ := fun i ↦ (v i).im
  have hsym : Y 0 1 = Y 1 0 := ((petPosDef2_iff Y).mp hY).1
  have hval : star v ⬝ᵥ (Y.map Complex.ofReal) *ᵥ v =
      ((star xr ⬝ᵥ Y *ᵥ xr + star xi ⬝ᵥ Y *ᵥ xi : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.map_apply, Pi.star_apply,
        star_def, star_trivial, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, xr, xi]
      ring
    · simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.map_apply, Pi.star_apply,
        star_def, star_trivial, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, xr, xi, hsym]
      ring
  rw [hval]
  have hpos : (0 : ℝ) < star xr ⬝ᵥ Y *ᵥ xr + star xi ⬝ᵥ Y *ᵥ xi := by
    by_cases hxr : xr = 0
    · have hxi : xi ≠ 0 := by
        intro h0; apply hv; ext i
        exact Complex.ext (congrFun hxr i) (congrFun h0 i)
      have h1 : star xr ⬝ᵥ Y *ᵥ xr = 0 := by simp [hxr]
      have h2 : 0 < star xi ⬝ᵥ Y *ᵥ xi := hY.dotProduct_mulVec_pos hxi
      linarith
    · have h1 : 0 < star xr ⬝ᵥ Y *ᵥ xr := hY.dotProduct_mulVec_pos hxr
      have h2 : 0 ≤ star xi ⬝ᵥ Y *ᵥ xi := hY.posSemidef.dotProduct_mulVec_nonneg xi
      linarith
  exact Complex.zero_lt_real.mpr hpos

/-- Predicate characterizing points $Z = X + i Y$ of the genus-$2$ Siegel upper half-space
$\mathbb{H}_2$: $Z^{\mathsf{T}} = Z$ and $\mathrm{Im}(Z)$ is symmetric positive-definite. -/
@[expose]
def IsPetUpperHalf2 (Z : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Z.IsSymm ∧ (petIm Z).PosDef

/-- The genus-$2$ Siegel upper half-space $\mathbb{H}_2$. -/
abbrev SiegelUpperHalf : Type := { Z : Matrix (Fin 2) (Fin 2) ℂ // IsPetUpperHalf2 Z }

namespace SiegelUpperHalf

/-- Real part $X = \mathrm{Re}(Z) \in M_2(\mathbb{R})$. -/
@[expose] def reMat (Z : SiegelUpperHalf) : Matrix (Fin 2) (Fin 2) ℝ := petRe Z.1

/-- Imaginary part $Y = \mathrm{Im}(Z) \in M_2(\mathbb{R})$. -/
@[expose] def imMat (Z : SiegelUpperHalf) : Matrix (Fin 2) (Fin 2) ℝ := petIm Z.1

theorem imMat_apply (Z : SiegelUpperHalf) (i j : Fin 2) : Z.imMat i j = (Z.1 i j).im := rfl

theorem isSymm (Z : SiegelUpperHalf) : Z.1.IsSymm := Z.2.1

theorem imMat_posDef (Z : SiegelUpperHalf) : Z.imMat.PosDef := Z.2.2

theorem det_imMat_pos (Z : SiegelUpperHalf) : 0 < Z.imMat.det := Z.imMat_posDef.det_pos

/-- Canonical base point $i I_2 \in \mathbb{H}_2$. -/
@[expose]
def basePoint : SiegelUpperHalf :=
  ⟨Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, ?_⟩
    have h1 : petIm (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [petIm]
    rw [h1]; exact Matrix.PosDef.one⟩

@[simp] theorem basePoint_val : basePoint.1 = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

@[simp] theorem basePoint_imMat : basePoint.imMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [imMat, petIm, basePoint]

theorem basePoint_det_imMat : basePoint.imMat.det = 1 := by simp [basePoint_imMat]

end SiegelUpperHalf

/-- Symmetric $2 \times 2$ complex matrix from coordinates $(z_0, z_1, z_2) \in \mathbb{C}^3$. -/
@[expose] def sym2OfVec (z : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![z 0, z 1; z 1, z 2]

theorem sym2OfVec_zero_zero (z : Fin 3 → ℂ) : sym2OfVec z 0 0 = z 0 := rfl

theorem sym2OfVec_zero_one (z : Fin 3 → ℂ) : sym2OfVec z 0 1 = z 1 := rfl

theorem sym2OfVec_one_zero (z : Fin 3 → ℂ) : sym2OfVec z 1 0 = z 1 := rfl

theorem sym2OfVec_one_one (z : Fin 3 → ℂ) : sym2OfVec z 1 1 = z 2 := rfl

/-- Coordinate projection $(Z_{00}, Z_{01}, Z_{11}) \in \mathbb{C}^3$ of a $2 \times 2$ matrix. -/
@[expose] def vecOfSym2 (Z : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ := ![Z 0 0, Z 0 1, Z 1 1]

@[simp] theorem vecOfSym2_sym2OfVec (z : Fin 3 → ℂ) : vecOfSym2 (sym2OfVec z) = z := by
  ext i; fin_cases i <;> rfl

theorem sym2OfVec_vecOfSym2 {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsSymm) :
    sym2OfVec (vecOfSym2 Z) = Z := by
  have h10 : Z 1 0 = Z 0 1 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hZ.eq
    simpa [Matrix.transpose_apply] using this
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec, vecOfSym2, h10]

/-- Open Siegel domain $\Omega \subset \mathbb{C}^3$ corresponding to $\mathbb{H}_2$. -/
@[expose]
def siegelDomain : Set (Fin 3 → ℂ) :=
  { z | 0 < (z 0).im ∧ 0 < (z 0).im * (z 2).im - (z 1).im ^ 2 }

theorem isSiegelUpperHalf_sym2OfVec_iff (z : Fin 3 → ℂ) :
    IsPetUpperHalf2 (sym2OfVec z) ↔ z ∈ siegelDomain := by
  constructor
  · rintro ⟨_, hpos⟩
    have h := (petPosDef2_iff (petIm (sym2OfVec z))).mp hpos
    refine ⟨by simpa [sym2OfVec] using h.2.1, ?_⟩
    simpa [sym2OfVec, Matrix.det_fin_two, pow_two] using h.2.2
  · rintro ⟨h0, hdet⟩
    refine ⟨?_, (petPosDef2_iff _).mpr
      ⟨by simp [sym2OfVec], by simpa [sym2OfVec] using h0, ?_⟩⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec]
    · simpa [sym2OfVec, Matrix.det_fin_two, pow_two] using hdet

/-- Coordinate map `siegelCoords : ℍ₂ → (Fin 3 → ℂ)`. -/
@[expose]
def siegelCoords (Z : SiegelUpperHalf) : Fin 3 → ℂ :=
  vecOfSym2 Z.1

/-- Inverse constructor from `z ∈ siegelDomain` to `SiegelUpperHalf`. -/
@[expose]
def ofSiegelDomain (z : Fin 3 → ℂ) (hz : z ∈ siegelDomain) : SiegelUpperHalf :=
  ⟨sym2OfVec z, (isSiegelUpperHalf_sym2OfVec_iff z).mpr hz⟩

@[simp] theorem siegelCoords_ofSiegelDomain (z : Fin 3 → ℂ) (hz : z ∈ siegelDomain) :
    siegelCoords (ofSiegelDomain z hz) = z :=
  vecOfSym2_sym2OfVec z

theorem siegelCoords_mem_siegelDomain (Z : SiegelUpperHalf) :
    siegelCoords Z ∈ siegelDomain := by
  rw [← isSiegelUpperHalf_sym2OfVec_iff, siegelCoords, sym2OfVec_vecOfSym2 Z.isSymm]
  exact Z.2

@[simp] theorem ofSiegelDomain_siegelCoords (Z : SiegelUpperHalf) :
    ofSiegelDomain (siegelCoords Z) (siegelCoords_mem_siegelDomain Z) = Z :=
  Subtype.ext (sym2OfVec_vecOfSym2 Z.isSymm)

theorem sym2OfVec_siegelCoords (Z : SiegelUpperHalf) : sym2OfVec (siegelCoords Z) = Z.1 :=
  sym2OfVec_vecOfSym2 Z.isSymm

theorem isOpen_siegelDomain : IsOpen siegelDomain := by
  have h1 : IsOpen { z : Fin 3 → ℂ | 0 < (z 0).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 0))
  have h2 : IsOpen { z : Fin 3 → ℂ | 0 < (z 0).im * (z 2).im - (z 1).im ^ 2 } :=
    isOpen_lt continuous_const
      (((Complex.continuous_im.comp (continuous_apply 0)).mul
        (Complex.continuous_im.comp (continuous_apply 2))).sub
        ((Complex.continuous_im.comp (continuous_apply 1)).pow 2))
  exact h1.inter h2

theorem range_siegelCoords : Set.range siegelCoords = siegelDomain := by
  ext z
  exact ⟨fun ⟨Z, hZ⟩ ↦ hZ ▸ siegelCoords_mem_siegelDomain Z,
    fun hz ↦ ⟨ofSiegelDomain z hz, siegelCoords_ofSiegelDomain z hz⟩⟩

theorem continuous_sym2OfVec : Continuous sym2OfVec := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuous_apply (0 : Fin 3)
  · exact continuous_apply (1 : Fin 3)
  · exact continuous_apply (1 : Fin 3)
  · exact continuous_apply (2 : Fin 3)

theorem continuous_vecOfSym2 : Continuous vecOfSym2 := by
  refine continuous_pi fun k ↦ ?_
  fin_cases k
  · exact (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  · exact (continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  · exact (continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 2))

theorem isOpenEmbedding_siegelCoords : IsOpenEmbedding siegelCoords := by
  have hcont : Continuous siegelCoords :=
    continuous_vecOfSym2.comp continuous_subtype_val
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont ?_ ?_
  · intro Z₁ Z₂ h
    apply Subtype.ext
    rw [← sym2OfVec_vecOfSym2 Z₁.isSymm, ← sym2OfVec_vecOfSym2 Z₂.isSymm]
    exact congrArg sym2OfVec h
  · intro U hU
    obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hU
    have hpre : siegelCoords '' (Subtype.val ⁻¹' V) = siegelDomain ∩ sym2OfVec ⁻¹' V := by
      ext z
      constructor
      · rintro ⟨Z, hZV, rfl⟩
        refine ⟨siegelCoords_mem_siegelDomain Z, ?_⟩
        simpa [siegelCoords, sym2OfVec_vecOfSym2 Z.isSymm] using hZV
      · rintro ⟨hz, hzV⟩
        exact ⟨ofSiegelDomain z hz, hzV, siegelCoords_ofSiegelDomain z hz⟩
    rw [hpre]
    exact isOpen_siegelDomain.inter (hVopen.preimage continuous_sym2OfVec)

theorem measurableEmbedding_siegelCoords : MeasurableEmbedding siegelCoords :=
  isOpenEmbedding_siegelCoords.measurableEmbedding

end SiegelHalfSpace

/-! ### 2. Positive-Similitude Symplectic Group $\mathrm{GSp}_4^+$ and Action on $\mathbb{H}_2$ -/

section GSp4Group

/-- Computable similitude $\mu(g) = (g^{\mathsf{T}} J g)_{2, 0}$ for a $4 \times 4$ matrix. -/
@[expose]
def gspSimilitude {R : Type*} [CommRing R] (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) : R :=
  (gᵀ * Matrix.J (Fin 2) R * g) (Sum.inr 0) (Sum.inl 0)

/-- Predicate characterizing elements of $\mathrm{GSp}_4^+(R)$: $\mu(g) > 0$ and
$g^{\mathsf{T}} J g = \mu(g) J$. -/
@[expose]
def IsGSp4Pos {R : Type*} [CommRing R] [PartialOrder R]
    (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) : Prop :=
  0 < gspSimilitude g ∧ gᵀ * Matrix.J (Fin 2) R * g = gspSimilitude g • Matrix.J (Fin 2) R

/-- Positive-similitude symplectic group $\mathrm{GSp}_4^+(R)$. -/
abbrev GSp4Pos (R : Type*) [CommRing R] [PartialOrder R] : Type _ :=
  { g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R // IsGSp4Pos g }

/-- Characterization of `IsGSp4Pos` via an existential similitude multiplier $\mu > 0$. -/
theorem isGSp4Pos_iff_exists {R : Type*} [CommRing R] [PartialOrder R]
    (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    IsGSp4Pos g ↔ ∃ μ : R, 0 < μ ∧ gᵀ * Matrix.J (Fin 2) R * g = μ • Matrix.J (Fin 2) R := by
  constructor
  · intro h; exact ⟨gspSimilitude g, h.1, h.2⟩
  · rintro ⟨μ, hμ, hEq⟩
    have hsim : gspSimilitude g = μ := by
      unfold gspSimilitude
      rw [hEq]; simp [Matrix.J]
    exact ⟨hsim ▸ hμ, hsim ▸ hEq⟩

theorem gspSimilitude_eq_of_eq {R : Type*} [CommRing R]
    {g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} {μ : R}
    (h : gᵀ * Matrix.J (Fin 2) R * g = μ • Matrix.J (Fin 2) R) :
    gspSimilitude g = μ := by
  unfold gspSimilitude; rw [h]; simp [Matrix.J]

/-- Symplectic involution $g^* = (-J) g^{\mathsf{T}} J$ on $4 \times 4$ matrices. -/
@[expose]
def sympInvMat {R : Type*} [CommRing R] (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  (-Matrix.J (Fin 2) R) * gᵀ * Matrix.J (Fin 2) R

theorem sympInvMat_fromBlocks {R : Type*} [CommRing R] (A B C D : Matrix (Fin 2) (Fin 2) R) :
    sympInvMat (Matrix.fromBlocks A B C D) = Matrix.fromBlocks Dᵀ (-Bᵀ) (-Cᵀ) Aᵀ := by
  simp [sympInvMat, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg]

theorem sympInvMat_smul {R : Type*} [CommRing R] (c : R)
    (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    sympInvMat (c • g) = c • sympInvMat g := by simp [sympInvMat, Matrix.transpose_smul]

theorem sympInvMat_one {R : Type*} [CommRing R] :
    sympInvMat (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) = 1 := by
  simp [sympInvMat, Matrix.J_squared]

theorem sympInvMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    (sympInvMat g).map f = sympInvMat (g.map f) := by
  rw [← g.fromBlocks_toBlocks, sympInvMat_fromBlocks, Matrix.fromBlocks_map,
    Matrix.fromBlocks_map, sympInvMat_fromBlocks]
  congr 1 <;> (ext i j; simp)

theorem sympInvMat_sympInvMat {R : Type*} [CommRing R]
    (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    sympInvMat (sympInvMat g) = g := by
  rw [← g.fromBlocks_toBlocks, sympInvMat_fromBlocks, sympInvMat_fromBlocks]
  simp

theorem sympInvMat_mul {R : Type*} [CommRing R]
    (g₁ g₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    sympInvMat (g₁ * g₂) = sympInvMat g₂ * sympInvMat g₁ := by
  simp only [sympInvMat, Matrix.transpose_mul, Matrix.mul_assoc]
  have hJJ : Matrix.J (Fin 2) R * (-Matrix.J (Fin 2) R) = 1 := by
    rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
  calc
    (-Matrix.J (Fin 2) R) * (g₂ᵀ * (g₁ᵀ * Matrix.J (Fin 2) R))
        = (-Matrix.J (Fin 2) R) * (g₂ᵀ * (1 * (g₁ᵀ * Matrix.J (Fin 2) R))) := by simp
    _ = (-Matrix.J (Fin 2) R) * (g₂ᵀ * ((Matrix.J (Fin 2) R * (-Matrix.J (Fin 2) R)) *
          (g₁ᵀ * Matrix.J (Fin 2) R))) := by rw [hJJ]
    _ = (-Matrix.J (Fin 2) R) * (g₂ᵀ * (Matrix.J (Fin 2) R *
          ((-Matrix.J (Fin 2) R) * (g₁ᵀ * Matrix.J (Fin 2) R)))) := by
          simp only [Matrix.mul_assoc]

theorem sympInvMat_mul_self {R : Type*} [CommRing R] [PartialOrder R]
    {g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} (hg : IsGSp4Pos g) :
    sympInvMat g * g = gspSimilitude g • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := by
  calc
    sympInvMat g * g = (-Matrix.J (Fin 2) R) * (gᵀ * Matrix.J (Fin 2) R * g) := by
      simp [sympInvMat, Matrix.mul_assoc]
    _ = (-Matrix.J (Fin 2) R) * (gspSimilitude g • Matrix.J (Fin 2) R) := by rw [hg.2]
    _ = gspSimilitude g • ((-Matrix.J (Fin 2) R) * Matrix.J (Fin 2) R) := by
      rw [Matrix.mul_smul]
    _ = gspSimilitude g • 1 := by rw [Matrix.neg_mul, Matrix.J_squared, neg_neg]

theorem self_mul_sympInvMat_field {F : Type*} [Field F] [LinearOrder F]
    {g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F} (hg : IsGSp4Pos g) :
    g * sympInvMat g = gspSimilitude g • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) := by
  have hμ : gspSimilitude g ≠ 0 := hg.1.ne'
  have hleft : ((gspSimilitude g)⁻¹ • sympInvMat g) * g = 1 := by
    rw [Matrix.smul_mul, sympInvMat_mul_self hg, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hright : g * ((gspSimilitude g)⁻¹ • sympInvMat g) = 1 := mul_eq_one_comm.mp hleft
  calc
    g * sympInvMat g = gspSimilitude g • (g * ((gspSimilitude g)⁻¹ • sympInvMat g)) := by
      rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    _ = gspSimilitude g • 1 := by rw [hright]

theorem mul_J_mul_transpose_field {F : Type*} [Field F] [LinearOrder F]
    {g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F} (hg : IsGSp4Pos g) :
    g * Matrix.J (Fin 2) F * gᵀ = gspSimilitude g • Matrix.J (Fin 2) F := by
  have h := congrArg (fun M ↦ M * (-Matrix.J (Fin 2) F)) (self_mul_sympInvMat_field hg)
  have hJJ : Matrix.J (Fin 2) F * (-Matrix.J (Fin 2) F) = 1 := by
    rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
  have h1 : g * sympInvMat g * (-Matrix.J (Fin 2) F) = -(g * Matrix.J (Fin 2) F * gᵀ) := by
    calc
      g * sympInvMat g * (-Matrix.J (Fin 2) F)
          = g * ((-Matrix.J (Fin 2) F) * gᵀ * (Matrix.J (Fin 2) F * (-Matrix.J (Fin 2) F))) := by
            simp [sympInvMat, Matrix.mul_assoc]
      _ = g * ((-Matrix.J (Fin 2) F) * gᵀ) := by rw [hJJ, Matrix.mul_one]
      _ = -(g * Matrix.J (Fin 2) F * gᵀ) := by simp [Matrix.mul_assoc]
  rw [h1, Matrix.smul_mul, Matrix.one_mul, smul_neg] at h
  exact neg_inj.mp h

theorem isGSp4Pos_sympInvMat_field {F : Type*} [Field F] [LinearOrder F]
    {g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F} (hg : IsGSp4Pos g) :
    IsGSp4Pos (sympInvMat g) := by
  rw [isGSp4Pos_iff_exists]
  refine ⟨gspSimilitude g, hg.1, ?_⟩
  have hJ : (Matrix.J (Fin 2) F)ᵀ = -Matrix.J (Fin 2) F := Matrix.J_transpose _ _
  have hJJ : Matrix.J (Fin 2) F * Matrix.J (Fin 2) F = -1 := Matrix.J_squared _ _
  calc
    (sympInvMat g)ᵀ * Matrix.J (Fin 2) F * sympInvMat g
        = ((-Matrix.J (Fin 2) F) * g * Matrix.J (Fin 2) F) * Matrix.J (Fin 2) F *
            ((-Matrix.J (Fin 2) F) * gᵀ * Matrix.J (Fin 2) F) := by
          simp [sympInvMat, Matrix.transpose_mul, hJ, Matrix.mul_assoc]
    _ = (-Matrix.J (Fin 2) F) * (g * (Matrix.J (Fin 2) F * Matrix.J (Fin 2) F)) *
          ((-Matrix.J (Fin 2) F) * gᵀ * Matrix.J (Fin 2) F) := by simp [Matrix.mul_assoc]
    _ = (-Matrix.J (Fin 2) F) * (-g) * ((-Matrix.J (Fin 2) F) * gᵀ * Matrix.J (Fin 2) F) := by
          rw [hJJ]; simp
    _ = (-Matrix.J (Fin 2) F) * (g * Matrix.J (Fin 2) F * gᵀ) * Matrix.J (Fin 2) F := by
          simp [Matrix.mul_assoc]
    _ = (-Matrix.J (Fin 2) F) * (gspSimilitude g • Matrix.J (Fin 2) F) * Matrix.J (Fin 2) F := by
          rw [mul_J_mul_transpose_field hg]
    _ = gspSimilitude g • (((-Matrix.J (Fin 2) F) * Matrix.J (Fin 2) F) * Matrix.J (Fin 2) F) := by
          simp
    _ = gspSimilitude g • Matrix.J (Fin 2) F := by
          rw [Matrix.neg_mul, hJJ, neg_neg, Matrix.one_mul]

/-- Map a matrix in `GSp4Pos R` along a strictly monotone ring homomorphism `f : R →+* S`. -/
@[expose]
def mapGSp4Pos {R S : Type*} [CommRing R] [PartialOrder R] [CommRing S] [PartialOrder S]
    (f : R →+* S) (hf : ∀ {x : R}, 0 < x → 0 < f x) (g : GSp4Pos R) : GSp4Pos S :=
  ⟨g.1.map f, by
    rw [isGSp4Pos_iff_exists]
    refine ⟨f (gspSimilitude g.1), hf g.2.1, ?_⟩
    rw [← Matrix.transpose_map, ← Matrix.map_J (Fin 2) f, ← Matrix.map_mul, ← Matrix.map_mul,
      g.2.2]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]⟩

@[simp] theorem mapGSp4Pos_val {R S : Type*} [CommRing R] [PartialOrder R] [CommRing S]
    [PartialOrder S] (f : R →+* S) (hf : ∀ {x : R}, 0 < x → 0 < f x) (g : GSp4Pos R) :
    (mapGSp4Pos f hf g).1 = g.1.map f := rfl

theorem gspSimilitude_mapGSp4Pos {R S : Type*} [CommRing R] [PartialOrder R] [CommRing S]
    [PartialOrder S] (f : R →+* S) (hf : ∀ {x : R}, 0 < x → 0 < f x) (g : GSp4Pos R) :
    gspSimilitude (mapGSp4Pos f hf g).1 = f (gspSimilitude g.1) := by
  refine gspSimilitude_eq_of_eq ?_
  rw [mapGSp4Pos_val, ← Matrix.transpose_map, ← Matrix.map_J (Fin 2) f, ← Matrix.map_mul,
    ← Matrix.map_mul, g.2.2]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

instance instMonoidGSp4Pos {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] :
    Monoid (GSp4Pos R) where
  one := ⟨1, by
    rw [isGSp4Pos_iff_exists]
    exact ⟨1, zero_lt_one, by simp⟩⟩
  mul g₁ g₂ := ⟨g₁.1 * g₂.1, by
    rw [isGSp4Pos_iff_exists]
    refine ⟨gspSimilitude g₁.1 * gspSimilitude g₂.1, mul_pos g₁.2.1 g₂.2.1, ?_⟩
    calc
      (g₁.1 * g₂.1)ᵀ * Matrix.J (Fin 2) R * (g₁.1 * g₂.1)
          = g₂.1ᵀ * (g₁.1ᵀ * Matrix.J (Fin 2) R * g₁.1) * g₂.1 := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = g₂.1ᵀ * (gspSimilitude g₁.1 • Matrix.J (Fin 2) R) * g₂.1 := by rw [g₁.2.2]
      _ = gspSimilitude g₁.1 • (g₂.1ᵀ * Matrix.J (Fin 2) R * g₂.1) := by simp
      _ = (gspSimilitude g₁.1 * gspSimilitude g₂.1) • Matrix.J (Fin 2) R := by
            rw [g₂.2.2, smul_smul]⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)

@[simp] theorem gsp4Pos_one_val {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] :
    ((1 : GSp4Pos R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) = 1 := rfl

@[simp] theorem gsp4Pos_mul_val {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
    (g₁ g₂ : GSp4Pos R) : (g₁ * g₂).1 = g₁.1 * g₂.1 := rfl

theorem gspSimilitude_one {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] : gspSimilitude ((1 : GSp4Pos R).1) = 1 :=
  gspSimilitude_eq_of_eq (by simp)

theorem gspSimilitude_mul {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] (g₁ g₂ : GSp4Pos R) :
    gspSimilitude (g₁ * g₂).1 = gspSimilitude g₁.1 * gspSimilitude g₂.1 := by
  refine gspSimilitude_eq_of_eq ?_
  calc
    (g₁.1 * g₂.1)ᵀ * Matrix.J (Fin 2) R * (g₁.1 * g₂.1)
        = g₂.1ᵀ * (g₁.1ᵀ * Matrix.J (Fin 2) R * g₁.1) * g₂.1 := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = g₂.1ᵀ * (gspSimilitude g₁.1 • Matrix.J (Fin 2) R) * g₂.1 := by rw [g₁.2.2]
    _ = gspSimilitude g₁.1 • (g₂.1ᵀ * Matrix.J (Fin 2) R * g₂.1) := by simp
    _ = (gspSimilitude g₁.1 * gspSimilitude g₂.1) • Matrix.J (Fin 2) R := by
          rw [g₂.2.2, smul_smul]

/-- Symplectic involution $g^* = (-J) g^{\mathsf{T}} J$ on `GSp4Pos F`. -/
@[expose]
def sympInv {F : Type*} [Field F] [LinearOrder F]
    (g : GSp4Pos F) : GSp4Pos F := ⟨sympInvMat g.1, isGSp4Pos_sympInvMat_field g.2⟩

@[simp] theorem sympInv_val {F : Type*} [Field F] [LinearOrder F]
    (g : GSp4Pos F) : (sympInv g).1 = sympInvMat g.1 := rfl

@[simp] theorem sympInv_sympInv {F : Type*} [Field F] [LinearOrder F]
    (g : GSp4Pos F) : sympInv (sympInv g) = g := Subtype.ext (sympInvMat_sympInvMat g.1)

@[simp] theorem sympInv_mul {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (g₁ g₂ : GSp4Pos F) : sympInv (g₁ * g₂) = sympInv g₂ * sympInv g₁ :=
  Subtype.ext (sympInvMat_mul g₁.1 g₂.1)

@[simp] theorem sympInv_one {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    sympInv (1 : GSp4Pos F) = 1 := Subtype.ext (by simp [sympInv, sympInvMat, Matrix.J_squared])

theorem gspSimilitude_sympInv {F : Type*} [Field F] [LinearOrder F] (g : GSp4Pos F) :
    gspSimilitude (sympInv g).1 = gspSimilitude g.1 := by
  have hJ : (Matrix.J (Fin 2) F)ᵀ = -Matrix.J (Fin 2) F := Matrix.J_transpose _ _
  have hJJ : Matrix.J (Fin 2) F * Matrix.J (Fin 2) F = -1 := Matrix.J_squared _ _
  refine gspSimilitude_eq_of_eq ?_
  calc
    (sympInvMat g.1)ᵀ * Matrix.J (Fin 2) F * sympInvMat g.1
        = (-Matrix.J (Fin 2) F) * (g.1 * Matrix.J (Fin 2) F * g.1ᵀ) * Matrix.J (Fin 2) F := by
          simp [sympInvMat, Matrix.transpose_mul, hJ, Matrix.mul_assoc, hJJ]
    _ = gspSimilitude g.1 • Matrix.J (Fin 2) F := by
          rw [mul_J_mul_transpose_field g.2, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul,
            hJJ, neg_neg, Matrix.one_mul]

instance instGroupGSp4Pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    Group (GSp4Pos F) where
  inv g := ⟨(gspSimilitude g.1)⁻¹ • sympInvMat g.1, by
    rw [isGSp4Pos_iff_exists]
    refine ⟨(gspSimilitude g.1)⁻¹, inv_pos.mpr g.2.1, ?_⟩
    have hμ : gspSimilitude g.1 ≠ 0 := g.2.1.ne'
    have hsi : (sympInvMat g.1)ᵀ * Matrix.J (Fin 2) F * sympInvMat g.1 =
        gspSimilitude g.1 • Matrix.J (Fin 2) F := by
      have h := (sympInv g).2.2
      rwa [gspSimilitude_sympInv, sympInv_val] at h
    calc
      ((gspSimilitude g.1)⁻¹ • sympInvMat g.1)ᵀ * Matrix.J (Fin 2) F *
          ((gspSimilitude g.1)⁻¹ • sympInvMat g.1)
          = ((gspSimilitude g.1)⁻¹ * (gspSimilitude g.1)⁻¹) •
              ((sympInvMat g.1)ᵀ * Matrix.J (Fin 2) F * sympInvMat g.1) := by
            simp [Matrix.transpose_smul, smul_smul]
      _ = ((gspSimilitude g.1)⁻¹ * (gspSimilitude g.1)⁻¹) •
            (gspSimilitude g.1 • Matrix.J (Fin 2) F) := by rw [hsi]
      _ = (gspSimilitude g.1)⁻¹ • Matrix.J (Fin 2) F := by
            rw [smul_smul]; congr 1; field_simp [hμ]⟩
  inv_mul_cancel g := by
    apply Subtype.ext
    change ((gspSimilitude g.1)⁻¹ • sympInvMat g.1) * g.1 = 1
    rw [Matrix.smul_mul, sympInvMat_mul_self g.2, smul_smul, inv_mul_cancel₀ g.2.1.ne', one_smul]

@[simp] theorem gsp4Pos_inv_val {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (g : GSp4Pos F) : (g⁻¹).1 = (gspSimilitude g.1)⁻¹ • sympInvMat g.1 := rfl

theorem gspSimilitude_inv {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (g : GSp4Pos F) : gspSimilitude (g⁻¹).1 = (gspSimilitude g.1)⁻¹ := by
  have h : gspSimilitude (g⁻¹ * g).1 = 1 := by
    rw [inv_mul_cancel]; exact gspSimilitude_one
  rw [gspSimilitude_mul] at h
  exact eq_inv_of_mul_eq_one_left h

/-- Scalar central matrix $c I_4 \in \mathrm{GSp}_4^+(F)$ for any $c \ne 0$. -/
@[expose]
def gspScalar {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c : F) (hc : c ≠ 0) : GSp4Pos F :=
  ⟨c • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F), by
    rw [isGSp4Pos_iff_exists]
    exact ⟨c * c, mul_self_pos.mpr hc, by simp [Matrix.transpose_smul, smul_smul]⟩⟩

@[simp] theorem gspScalar_val {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c : F) (hc : c ≠ 0) : (gspScalar c hc).1 = c • (1 : Matrix _ _ F) := rfl

theorem gspSimilitude_gspScalar {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (c : F) (hc : c ≠ 0) :
    gspSimilitude (gspScalar c hc).1 = c * c :=
  gspSimilitude_eq_of_eq (by simp [Matrix.transpose_smul, smul_smul])

/-- Involution factorization $g^* = (\mu(g) I_4) \cdot g^{-1}$ in $\mathrm{GSp}_4^+(F)$. -/
theorem sympInv_eq_scalar_mul_inv {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (g : GSp4Pos F) :
    sympInv g = gspScalar (gspSimilitude g.1) g.2.1.ne' * g⁻¹ := by
  apply Subtype.ext
  change sympInvMat g.1 = (gspSimilitude g.1 • (1 : Matrix _ _ F)) *
    ((gspSimilitude g.1)⁻¹ • sympInvMat g.1)
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ g.2.1.ne',
    one_smul]

/-- Determinant identity $\det(g) = \mu(g)^2$ for $g \in \mathrm{GSp}_4^+(\mathbb{R})$. -/
theorem det_gsp4Pos_real (g : GSp4Pos ℝ) : g.1.det = (gspSimilitude g.1) ^ 2 := by
  set s : ℝ := Real.sqrt (gspSimilitude g.1)
  have hs : 0 < s := Real.sqrt_pos.mpr g.2.1
  have hs2 : s ^ 2 = gspSimilitude g.1 := Real.sq_sqrt g.2.1.le
  have hmem : (s⁻¹ • g.1) ∈ symplecticGroup (Fin 2) ℝ := by
    rw [SymplecticGroup.mem_iff']
    calc
      (s⁻¹ • g.1)ᵀ * Matrix.J (Fin 2) ℝ * (s⁻¹ • g.1)
          = (s⁻¹ * s⁻¹) • (g.1ᵀ * Matrix.J (Fin 2) ℝ * g.1) := by
            simp [Matrix.transpose_smul, smul_smul]
      _ = (s⁻¹ * s⁻¹ * gspSimilitude g.1) • Matrix.J (Fin 2) ℝ := by rw [g.2.2, smul_smul]
      _ = Matrix.J (Fin 2) ℝ := by
            have h1 : s⁻¹ * s⁻¹ * gspSimilitude g.1 = 1 := by
              rw [← hs2]; field_simp [hs.ne']
            rw [h1, one_smul]
  have hdet := SymplecticGroup.det_eq_one hmem
  rw [Matrix.det_smul, Fintype.card_sum, Fintype.card_fin] at hdet
  have h4 : (s⁻¹) ^ 4 * g.1.det = 1 := hdet
  calc
    g.1.det = s ^ 4 * ((s⁻¹) ^ 4 * g.1.det) := by field_simp [hs.ne']
    _ = s ^ 4 := by rw [h4, mul_one]
    _ = (s ^ 2) ^ 2 := by ring
    _ = (gspSimilitude g.1) ^ 2 := by rw [hs2]

/-- Block symplectic identities for `g = fromBlocks A B C D ∈ GSp4Pos F`. -/
theorem gsp4Pos_block_identities {F : Type*} [Field F] [LinearOrder F]
    (g : GSp4Pos F) :
    let A := g.1.toBlocks₁₁
    let B := g.1.toBlocks₁₂
    let C := g.1.toBlocks₂₁
    let D := g.1.toBlocks₂₂
    let μ := gspSimilitude g.1
    (Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = μ • 1 ∧ Dᵀ * A - Bᵀ * C = μ • 1) ∧
    (A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ ∧ A * Dᵀ - B * Cᵀ = μ • 1 ∧ D * Aᵀ - C * Bᵀ = μ • 1) := by
  intro A B C D μ
  have h1 : g.1ᵀ * Matrix.J (Fin 2) F * g.1 = μ • Matrix.J (Fin 2) F := g.2.2
  have h2 : g.1 * Matrix.J (Fin 2) F * g.1ᵀ = μ • Matrix.J (Fin 2) F :=
    mul_J_mul_transpose_field g.2
  rw [← g.1.fromBlocks_toBlocks] at h1 h2
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_smul, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul, zero_add, add_zero, smul_zero, smul_neg,
    ← sub_eq_add_neg, Matrix.fromBlocks_inj] at h1 h2
  obtain ⟨h11, h12, h21, h22⟩ := h1
  obtain ⟨k11, k12, k21, k22⟩ := h2
  refine ⟨⟨(sub_eq_zero.mp h11).symm, (sub_eq_zero.mp h22).symm, ?_, h21⟩,
    ⟨(sub_eq_zero.mp k11).symm, (sub_eq_zero.mp k22).symm, ?_, k21⟩⟩
  · simpa [neg_sub] using neg_eq_iff_eq_neg.mpr h12
  · simpa [neg_sub] using neg_eq_iff_eq_neg.mpr k12

/-- Complexified top-left $2 \times 2$ block $A(g)$ of $g \in \mathrm{GSp}_4^+(\mathbb{R})$. -/
@[expose] def gspBlockA (g : GSp4Pos ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  g.1.toBlocks₁₁.map Complex.ofReal

/-- Complexified top-right $2 \times 2$ block $B(g)$ of $g \in \mathrm{GSp}_4^+(\mathbb{R})$. -/
@[expose] def gspBlockB (g : GSp4Pos ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  g.1.toBlocks₁₂.map Complex.ofReal

/-- Complexified bottom-left $2 \times 2$ block $C(g)$ of $g \in \mathrm{GSp}_4^+(\mathbb{R})$. -/
@[expose] def gspBlockC (g : GSp4Pos ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  g.1.toBlocks₂₁.map Complex.ofReal

/-- Complexified bottom-right $2 \times 2$ block $D(g)$ of $g \in \mathrm{GSp}_4^+(\mathbb{R})$. -/
@[expose] def gspBlockD (g : GSp4Pos ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  g.1.toBlocks₂₂.map Complex.ofReal

/-- Complexified block symplectic identities for `g ∈ GSp4Pos ℝ`. -/
theorem gsp4Pos_block_identities_complex (g : GSp4Pos ℝ) :
    let A := gspBlockA g
    let B := gspBlockB g
    let C := gspBlockC g
    let D := gspBlockD g
    let μC : ℂ := Complex.ofReal (gspSimilitude g.1)
    Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧
      Aᵀ * D - Cᵀ * B = μC • 1 ∧ Dᵀ * A - Bᵀ * C = μC • 1 := by
  have hblk := gsp4Pos_block_identities g
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [gspBlockA, gspBlockC, ← Matrix.transpose_map, ← map_ofReal_mul] using
      congrArg (Matrix.map · Complex.ofReal) hblk.1.1
  · simpa only [gspBlockB, gspBlockD, ← Matrix.transpose_map, ← map_ofReal_mul] using
      congrArg (Matrix.map · Complex.ofReal) hblk.1.2.1
  · simpa only [gspBlockA, gspBlockB, gspBlockC, gspBlockD, ← Matrix.transpose_map,
      ← map_ofReal_mul, ← map_ofReal_sub, map_ofReal_smul, map_ofReal_one] using
      congrArg (Matrix.map · Complex.ofReal) hblk.1.2.2.1
  · simpa only [gspBlockA, gspBlockB, gspBlockC, gspBlockD, ← Matrix.transpose_map,
      ← map_ofReal_mul, ← map_ofReal_sub, map_ofReal_smul, map_ofReal_one] using
      congrArg (Matrix.map · Complex.ofReal) hblk.1.2.2.2

/-- Symplectic automorphy factor $j(g, Z) = C Z + D \in M_2(\mathbb{C})$. -/
@[expose]
def petAutoFactor (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) : Matrix (Fin 2) (Fin 2) ℂ :=
  gspBlockC g * Z.1 + gspBlockD g

/-- Invertibility of $j(g, Z) = C Z + D$ for all $g \in \mathrm{GSp}_4^+(\mathbb{R})$ and
$Z \in \mathbb{H}_2$. -/
theorem isUnit_automorphyFactor (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    IsUnit (petAutoFactor g Z) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp ?_
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hCD : (gspBlockC g * Z.1 + gspBlockD g) *ᵥ v = 0 := hv
  let w₁ : Fin 2 → ℂ := Z.1 *ᵥ v
  let w₂ : Fin 2 → ℂ := v
  let x : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim w₁ w₂
  let gC : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := g.1.map Complex.ofReal
  let μC : ℂ := Complex.ofReal (gspSimilitude g.1)
  have hgC_symp : gCᴴ * Matrix.J (Fin 2) ℂ * gC = μC • Matrix.J (Fin 2) ℂ := by
    have hH : gCᴴ = g.1ᵀ.map Complex.ofReal := by
      ext i j; simp [gC, Matrix.conjTranspose_apply]
    have hJ : (Matrix.J (Fin 2) ℝ).map Complex.ofReal = Matrix.J (Fin 2) ℂ :=
      Matrix.map_J (Fin 2) Complex.ofRealHom
    rw [hH, ← hJ, ← map_ofReal_mul, ← map_ofReal_mul, g.2.2, map_ofReal_smul]
  have hgx_snd : ∀ i : Fin 2, (gC *ᵥ x) (Sum.inr i) = 0 := by
    have hfb : gC =
        Matrix.fromBlocks (gspBlockA g) (gspBlockB g) (gspBlockC g) (gspBlockD g) := by
      have h1 : g.1.map Complex.ofReal =
          (Matrix.fromBlocks g.1.toBlocks₁₁ g.1.toBlocks₁₂ g.1.toBlocks₂₁ g.1.toBlocks₂₂).map
            Complex.ofReal := by rw [g.1.fromBlocks_toBlocks]
      rw [show gC = g.1.map Complex.ofReal from rfl, h1]
      exact Matrix.fromBlocks_map _ _ _ _ Complex.ofReal
    have hmul : gC *ᵥ x =
        Sum.elim (gspBlockA g *ᵥ w₁ + gspBlockB g *ᵥ w₂)
          (gspBlockC g *ᵥ w₁ + gspBlockD g *ᵥ w₂) := by
      rw [hfb]
      simpa [x] using Matrix.fromBlocks_mulVec
        (gspBlockA g) (gspBlockB g) (gspBlockC g) (gspBlockD g) x
    have h0 : gspBlockC g *ᵥ w₁ + gspBlockD g *ᵥ w₂ = 0 := by
      simpa [w₁, w₂, Matrix.add_mulVec, Matrix.mulVec_mulVec] using hCD
    intro i
    rw [hmul, h0]; rfl
  have hzero : star x ⬝ᵥ (μC • Matrix.J (Fin 2) ℂ) *ᵥ x = 0 := by
    rw [← hgC_symp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hstar : star x ᵥ* gCᴴ = star (gC *ᵥ x) := by rw [Matrix.star_mulVec]
    rw [hstar]
    set y := gC *ᵥ x
    have hy : ∀ i : Fin 2, y (Sum.inr i) = 0 := hgx_snd
    simp only [dotProduct, mulVec, Matrix.J, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, Pi.star_apply]
    simp [hy]
  have hJx : star x ⬝ᵥ Matrix.J (Fin 2) ℂ *ᵥ x =
      (2 * Complex.I) * (star v ⬝ᵥ (Z.imMat.map Complex.ofReal) *ᵥ v) := by
    have h1 : Matrix.J (Fin 2) ℂ *ᵥ x = Sum.elim (-w₂) w₁ := by
      rw [Matrix.J, Matrix.fromBlocks_mulVec]
      simp [x, Matrix.neg_mulVec]
    rw [h1]
    have hdot1 : star w₁ ⬝ᵥ (-w₂) = -(star v ⬝ᵥ Z.1ᴴ *ᵥ v) := by
      rw [dotProduct_neg, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    have hdot2 : star w₂ ⬝ᵥ w₁ = star v ⬝ᵥ Z.1 *ᵥ v := rfl
    calc
      star x ⬝ᵥ Sum.elim (-w₂) w₁
          = star w₁ ⬝ᵥ (-w₂) + star w₂ ⬝ᵥ w₁ := by
            simp [x, dotProduct, Fintype.sum_sum_type]
      _ = star v ⬝ᵥ (Z.1 - Z.1ᴴ) *ᵥ v := by
            rw [hdot1, hdot2, Matrix.sub_mulVec, dotProduct_sub]; ring
      _ = (2 * Complex.I) * (star v ⬝ᵥ (Z.imMat.map Complex.ofReal) *ᵥ v) := by
            rw [sub_conjTranspose_eq_two_I_smul_matIm Z.isSymm, Matrix.smul_mulVec,
              dotProduct_smul, smul_eq_mul]; rfl
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hJx] at hzero
  have hμc : μC ≠ 0 := Complex.ofReal_ne_zero.mpr g.2.1.ne'
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hq0 : star v ⬝ᵥ (Z.imMat.map Complex.ofReal) *ᵥ v = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact (hμc h).elim
    · exact (mul_eq_zero.mp h).resolve_left h2I
  by_contra hv0
  have hpos := (posDef_map_ofReal Z.imMat_posDef).dotProduct_mulVec_pos hv0
  exact hpos.ne' hq0

theorem det_automorphyFactor_ne_zero (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    (petAutoFactor g Z).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_automorphyFactor g Z)).ne_zero

/-- Raw matrix formula $(A Z + B)(C Z + D)^{-1}$ for the symplectic fractional linear action. -/
@[expose]
def gspActMat (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) : Matrix (Fin 2) (Fin 2) ℂ :=
  (gspBlockA g * Z.1 + gspBlockB g) * (petAutoFactor g Z)⁻¹

theorem gspActMat_isSymm (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    (gspActMat g Z).IsSymm := by
  obtain ⟨hAC, hBD, hAD, hDA⟩ := gsp4Pos_block_identities_complex g
  set A := gspBlockA g; set B := gspBlockB g; set C := gspBlockC g; set D := gspBlockD g
  set M := petAutoFactor g Z
  let μC : ℂ := Complex.ofReal (gspSimilitude g.1)
  have hM : IsUnit M := isUnit_automorphyFactor g Z
  have hMt : IsUnit Mᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hkey : Mᵀ * (A * Z.1 + B) = (A * Z.1 + B)ᵀ * M := by
    have hZ : Z.1ᵀ = Z.1 := Z.isSymm.eq
    have hdiff : Mᵀ * (A * Z.1 + B) - (A * Z.1 + B)ᵀ * M = 0 := by
      simp only [M, petAutoFactor, Matrix.transpose_add, Matrix.transpose_mul, hZ]
      calc
        (Z.1 * Cᵀ + Dᵀ) * (A * Z.1 + B) - (Z.1 * Aᵀ + Bᵀ) * (C * Z.1 + D)
            = Z.1 * (Cᵀ * A - Aᵀ * C) * Z.1 + Z.1 * (Cᵀ * B - Aᵀ * D) +
                (Dᵀ * A - Bᵀ * C) * Z.1 + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
        _ = Z.1 * (-(μC • 1)) + (μC • 1) * Z.1 := by
              rw [hAC, hBD, hDA, sub_self, sub_self, Matrix.mul_zero, Matrix.zero_mul, zero_add,
                add_zero, ← neg_sub, hAD]
        _ = 0 := by simp
    exact sub_eq_zero.mp hdiff
  have h1 : (gspActMat g Z)ᵀ = Mᵀ⁻¹ * (A * Z.1 + B)ᵀ := by
    rw [gspActMat, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  rw [Matrix.IsSymm, h1]
  have h2 := congrArg (fun X ↦ Mᵀ⁻¹ * X * M⁻¹) hkey
  simp only [Matrix.mul_assoc] at h2
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hMt),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.mul_one] at h2
  exact h2.symm

/-- Exact imaginary-part transformation formula
$\mathrm{Im}(g \cdot Z)_{\mathbb{C}} = \mu(g)\, (j(g, Z)^{-1})^{\mathsf{H}}
\mathrm{Im}(Z)_{\mathbb{C}}\, j(g, Z)^{-1}$. -/
theorem imMat_gspActMat_map_ofReal (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    (petIm (gspActMat g Z)).map Complex.ofReal =
      Complex.ofReal (gspSimilitude g.1) •
        (((petAutoFactor g Z)⁻¹)ᴴ * (Z.imMat.map Complex.ofReal) *
          (petAutoFactor g Z)⁻¹) := by
  obtain ⟨hAC, hBD, hAD, hDA⟩ := gsp4Pos_block_identities_complex g
  set A := gspBlockA g; set B := gspBlockB g; set C := gspBlockC g; set D := gspBlockD g
  set M := petAutoFactor g Z
  set W := gspActMat g Z
  let μC : ℂ := Complex.ofReal (gspSimilitude g.1)
  have hM : IsUnit M := isUnit_automorphyFactor g Z
  have hMh : IsUnit Mᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hM).map (starRingEnd ℂ)
  have hAH : Aᴴ = Aᵀ := by ext i j; simp [A, gspBlockA, Matrix.conjTranspose_apply]
  have hBH : Bᴴ = Bᵀ := by ext i j; simp [B, gspBlockB, Matrix.conjTranspose_apply]
  have hCH : Cᴴ = Cᵀ := by ext i j; simp [C, gspBlockC, Matrix.conjTranspose_apply]
  have hDH : Dᴴ = Dᵀ := by ext i j; simp [D, gspBlockD, Matrix.conjTranspose_apply]
  have hWM : W * M = A * Z.1 + B := by
    simp only [W, gspActMat, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.mul_one]
  have hMWh : Mᴴ * Wᴴ = (A * Z.1 + B)ᴴ := by rw [← Matrix.conjTranspose_mul, hWM]
  have hMdef : M = C * Z.1 + D := rfl
  have hkey : Mᴴ * (W - Wᴴ) * M = μC • (Z.1 - Z.1ᴴ) := by
    calc
      Mᴴ * (W - Wᴴ) * M = Mᴴ * (W * M) - (Mᴴ * Wᴴ) * M := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Mᴴ * (A * Z.1 + B) - (A * Z.1 + B)ᴴ * M := by rw [hWM, hMWh]
      _ = (Z.1ᴴ * Cᵀ + Dᵀ) * (A * Z.1 + B) - (Z.1ᴴ * Aᵀ + Bᵀ) * (C * Z.1 + D) := by
        rw [hMdef]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hAH, hBH, hCH, hDH]
      _ = Z.1ᴴ * (Cᵀ * A - Aᵀ * C) * Z.1 + Z.1ᴴ * (Cᵀ * B - Aᵀ * D) +
            (Dᵀ * A - Bᵀ * C) * Z.1 + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
      _ = Z.1ᴴ * (-(μC • 1)) + (μC • 1) * Z.1 := by
        rw [hAC, hBD, hDA, sub_self, sub_self, Matrix.mul_zero, Matrix.zero_mul, zero_add,
          add_zero, ← neg_sub, hAD]
      _ = μC • (Z.1 - Z.1ᴴ) := by simp [sub_eq_add_neg, add_comm]
  have hconj : W - Wᴴ = μC • (M⁻¹ᴴ * (Z.1 - Z.1ᴴ) * M⁻¹) := by
    have hMhi : M⁻¹ᴴ = Mᴴ⁻¹ := Matrix.conjTranspose_nonsing_inv M
    have h1 := congrArg (fun X ↦ Mᴴ⁻¹ * X * M⁻¹) hkey
    simp only [Matrix.mul_assoc] at h1
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hMh),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.mul_one] at h1
    rw [h1, hMhi, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [sub_conjTranspose_eq_two_I_smul_matIm (gspActMat_isSymm g Z),
    sub_conjTranspose_eq_two_I_smul_matIm Z.isSymm] at hconj
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) h2I ?_
  change (2 * Complex.I) • (petIm (gspActMat g Z)).map Complex.ofReal =
    (2 * Complex.I) • (μC • (M⁻¹ᴴ * (Z.imMat.map Complex.ofReal) * M⁻¹))
  rw [hconj]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
  rfl

theorem isSiegelUpperHalf_gspActMat (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    IsPetUpperHalf2 (gspActMat g Z) := by
  refine ⟨gspActMat_isSymm g Z, ?_⟩
  have hCpos : ((petIm (gspActMat g Z)).map Complex.ofReal).PosDef := by
    rw [imMat_gspActMat_map_ofReal]
    have hMi : IsUnit (petAutoFactor g Z)⁻¹ :=
      Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_automorphyFactor g Z)
    have h1 := (posDef_map_ofReal Z.imMat_posDef).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hMi)
    exact h1.smul (Complex.zero_lt_real.mpr g.2.1)
  have hH : (petIm (gspActMat g Z)).IsHermitian := by
    ext i j
    have hji := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i j).im)
      (gspActMat_isSymm g Z).eq
    simpa [Matrix.conjTranspose_apply, petIm] using hji
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hxC : (fun i ↦ (x i : ℂ)) ≠ 0 :=
    fun h ↦ hx (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h i))
  have hpos := hCpos.dotProduct_mulVec_pos hxC
  have hval : star (fun i ↦ (x i : ℂ)) ⬝ᵥ ((petIm (gspActMat g Z)).map Complex.ofReal) *ᵥ
      (fun i ↦ (x i : ℂ)) = ((star x ⬝ᵥ (petIm (gspActMat g Z)) *ᵥ x : ℝ) : ℂ) := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  rw [hval] at hpos
  exact Complex.zero_lt_real.mp hpos

/-- Fractional linear action $g \cdot Z = (A Z + B)(C Z + D)^{-1}$ of $\mathrm{GSp}_4^+(\mathbb{R})$
on $\mathbb{H}_2$. -/
@[expose]
def gspSmul (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) : SiegelUpperHalf :=
  ⟨gspActMat g Z, isSiegelUpperHalf_gspActMat g Z⟩

theorem gspSmul_val (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    (gspSmul g Z).1 = (gspBlockA g * Z.1 + gspBlockB g) * (petAutoFactor g Z)⁻¹ := rfl

private lemma gsp_mul_blocks (g₁ g₂ : GSp4Pos ℝ) :
    gspBlockA (g₁ * g₂) = gspBlockA g₁ * gspBlockA g₂ + gspBlockB g₁ * gspBlockC g₂ ∧
    gspBlockB (g₁ * g₂) = gspBlockA g₁ * gspBlockB g₂ + gspBlockB g₁ * gspBlockD g₂ ∧
    gspBlockC (g₁ * g₂) = gspBlockC g₁ * gspBlockA g₂ + gspBlockD g₁ * gspBlockC g₂ ∧
    gspBlockD (g₁ * g₂) = gspBlockC g₁ * gspBlockB g₂ + gspBlockD g₁ * gspBlockD g₂ := by
  have hmul : (g₁ * g₂).1 = Matrix.fromBlocks
      (g₁.1.toBlocks₁₁ * g₂.1.toBlocks₁₁ + g₁.1.toBlocks₁₂ * g₂.1.toBlocks₂₁)
      (g₁.1.toBlocks₁₁ * g₂.1.toBlocks₁₂ + g₁.1.toBlocks₁₂ * g₂.1.toBlocks₂₂)
      (g₁.1.toBlocks₂₁ * g₂.1.toBlocks₁₁ + g₁.1.toBlocks₂₂ * g₂.1.toBlocks₂₁)
      (g₁.1.toBlocks₂₁ * g₂.1.toBlocks₁₂ + g₁.1.toBlocks₂₂ * g₂.1.toBlocks₂₂) := by
    change g₁.1 * g₂.1 = _
    conv_lhs => rw [← g₁.1.fromBlocks_toBlocks, ← g₂.1.fromBlocks_toBlocks]
    exact Matrix.fromBlocks_multiply _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gspBlockA, gspBlockB, gspBlockC, hmul, Matrix.toBlocks_fromBlocks₁₁,
      map_ofReal_add, map_ofReal_mul]
  · simp only [gspBlockB, gspBlockA, gspBlockD, hmul, Matrix.toBlocks_fromBlocks₁₂,
      map_ofReal_add, map_ofReal_mul]
  · simp only [gspBlockC, gspBlockA, gspBlockD, hmul, Matrix.toBlocks_fromBlocks₂₁,
      map_ofReal_add, map_ofReal_mul]
  · simp only [gspBlockD, gspBlockC, gspBlockB, hmul, Matrix.toBlocks_fromBlocks₂₂,
      map_ofReal_add, map_ofReal_mul]

/-- Exact cocycle identity $j(g_1 g_2, Z) = j(g_1, g_2 \cdot Z) j(g_2, Z)$. -/
theorem petAutoFactor_mul (g₁ g₂ : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    petAutoFactor (g₁ * g₂) Z =
      petAutoFactor g₁ (gspSmul g₂ Z) * petAutoFactor g₂ Z := by
  have hM₂ : IsUnit (petAutoFactor g₂ Z) := isUnit_automorphyFactor g₂ Z
  obtain ⟨_, _, hC, hD⟩ := gsp_mul_blocks g₁ g₂
  calc
    petAutoFactor (g₁ * g₂) Z
        = gspBlockC g₁ * (gspBlockA g₂ * Z.1 + gspBlockB g₂) +
            gspBlockD g₁ * (gspBlockC g₂ * Z.1 + gspBlockD g₂) := by
          simp only [petAutoFactor, hC, hD]; noncomm_ring
    _ = (gspBlockC g₁ * ((gspBlockA g₂ * Z.1 + gspBlockB g₂) * (petAutoFactor g₂ Z)⁻¹) +
          gspBlockD g₁) * petAutoFactor g₂ Z := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM₂), Matrix.mul_one]
          rfl
    _ = petAutoFactor g₁ (gspSmul g₂ Z) * petAutoFactor g₂ Z := rfl

theorem gspSmul_mul (g₁ g₂ : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    gspSmul (g₁ * g₂) Z = gspSmul g₁ (gspSmul g₂ Z) := by
  apply Subtype.ext
  have hM₂ : IsUnit (petAutoFactor g₂ Z) := isUnit_automorphyFactor g₂ Z
  obtain ⟨hA, hB, _, _⟩ := gsp_mul_blocks g₁ g₂
  have hnum : gspBlockA (g₁ * g₂) * Z.1 + gspBlockB (g₁ * g₂) =
      (gspBlockA g₁ * (gspSmul g₂ Z).1 + gspBlockB g₁) * petAutoFactor g₂ Z := by
    calc
      gspBlockA (g₁ * g₂) * Z.1 + gspBlockB (g₁ * g₂)
          = gspBlockA g₁ * (gspBlockA g₂ * Z.1 + gspBlockB g₂) +
              gspBlockB g₁ * (gspBlockC g₂ * Z.1 + gspBlockD g₂) := by
            simp only [hA, hB]; noncomm_ring
      _ = (gspBlockA g₁ * (gspSmul g₂ Z).1 + gspBlockB g₁) * petAutoFactor g₂ Z := by
            rw [Matrix.add_mul, Matrix.mul_assoc, gspSmul_val, Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM₂), Matrix.mul_one]
            rfl
  rw [gspSmul_val, gspSmul_val, hnum, petAutoFactor_mul,
    Matrix.mul_inv_rev (petAutoFactor g₁ (gspSmul g₂ Z)) (petAutoFactor g₂ Z),
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (petAutoFactor g₂ Z),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM₂), Matrix.mul_one]

theorem gspSmul_one (Z : SiegelUpperHalf) : gspSmul 1 Z = Z := by
  apply Subtype.ext
  have hA : gspBlockA 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gspBlockA, Matrix.toBlocks₁₁]
  have hB : gspBlockB 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gspBlockB, Matrix.toBlocks₁₂]
  have hC : gspBlockC 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gspBlockC, Matrix.toBlocks₂₁]
  have hD : gspBlockD 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gspBlockD, Matrix.toBlocks₂₂]
  simp [gspSmul_val, petAutoFactor, hA, hB, hC, hD]

instance instMulActionGSp4Pos : MulAction (GSp4Pos ℝ) SiegelUpperHalf where
  smul := gspSmul
  one_smul := gspSmul_one
  mul_smul := gspSmul_mul

@[simp] theorem gspSmul_eq_smul (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    gspSmul g Z = g • Z := rfl

@[simp] theorem automorphyFactor_one (Z : SiegelUpperHalf) :
    petAutoFactor 1 Z = 1 := by
  have hC : gspBlockC 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gspBlockC, Matrix.toBlocks₂₁]
  have hD : gspBlockD 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gspBlockD, Matrix.toBlocks₂₂]
  simp [petAutoFactor, hC, hD]

@[simp] theorem automorphyFactor_gspScalar (c : ℝ) (hc : c ≠ 0) (Z : SiegelUpperHalf) :
    petAutoFactor (gspScalar c hc) Z = (c : ℂ) • 1 := by
  have hC : gspBlockC (gspScalar c hc) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gspBlockC, gspScalar, Matrix.toBlocks₂₁]
  have hD : gspBlockD (gspScalar c hc) = (c : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gspBlockD, gspScalar, Matrix.toBlocks₂₂]
  simp [petAutoFactor, hC, hD]

@[simp] theorem gspScalar_smul (c : ℝ) (hc : c ≠ 0) (Z : SiegelUpperHalf) :
    gspScalar c hc • Z = Z := by
  apply Subtype.ext
  have hA : gspBlockA (gspScalar c hc) = (c : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gspBlockA, gspScalar, Matrix.toBlocks₁₁]
  have hB : gspBlockB (gspScalar c hc) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gspBlockB, gspScalar, Matrix.toBlocks₁₂]
  change (gspBlockA (gspScalar c hc) * Z.1 + gspBlockB (gspScalar c hc)) *
    (petAutoFactor (gspScalar c hc) Z)⁻¹ = Z.1
  rw [hA, hB, automorphyFactor_gspScalar, add_zero, Matrix.smul_mul, Matrix.one_mul]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hinv : ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = (c : ℂ)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcC, one_smul, Matrix.one_mul]
  rw [hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcC, one_smul,
    Matrix.mul_one]

/-- Exact imaginary-part formula for $g \cdot Z$ in complexified form. -/
theorem imMat_gspSmul_eq (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    ((g • Z).imMat).map Complex.ofReal =
      Complex.ofReal (gspSimilitude g.1) •
        (((petAutoFactor g Z)⁻¹)ᴴ * (Z.imMat.map Complex.ofReal) *
          (petAutoFactor g Z)⁻¹) :=
  imMat_gspActMat_map_ofReal g Z

/-- Determinant transformation law
$\det(\mathrm{Im}(g \cdot Z)) = \mu(g)^2 |\det(C Z + D)|^{-2} \det(\mathrm{Im}\, Z)$. -/
theorem det_imMat_gspSmul (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    (g • Z).imMat.det =
      (gspSimilitude g.1) ^ 2 / ‖(petAutoFactor g Z).det‖ ^ 2 * Z.imMat.det := by
  have hdetC := congrArg Matrix.det (imMat_gspSmul_eq g Z)
  rw [map_ofReal_det, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_ofReal_det] at hdetC
  have hnorm : star (petAutoFactor g Z).det⁻¹ * (petAutoFactor g Z).det⁻¹ =
      (((‖(petAutoFactor g Z).det‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [star_def, map_inv₀, ← mul_inv, Complex.conj_mul', Complex.ofReal_inv, Complex.ofReal_pow]
  have hdetC' : (((g • Z).imMat.det : ℝ) : ℂ) =
      (((gspSimilitude g.1) ^ 2 / ‖(petAutoFactor g Z).det‖ ^ 2 * Z.imMat.det : ℝ) : ℂ) := by
    calc
      (((g • Z).imMat.det : ℝ) : ℂ)
          = Complex.ofReal (gspSimilitude g.1) ^ 2 *
              ((star (petAutoFactor g Z).det⁻¹ * (petAutoFactor g Z).det⁻¹) *
                (Z.imMat.det : ℂ)) := by rw [hdetC]; ring
      _ = (((gspSimilitude g.1) ^ 2 / ‖(petAutoFactor g Z).det‖ ^ 2 * Z.imMat.det : ℝ) : ℂ) := by
            rw [hnorm]; push_cast; ring
  exact Complex.ofReal_injective hdetC'

end GSp4Group

/-! ### 3. Symplectic Volume Measure $d\mu(Z) = \det(Y)^{-3}\, dX\, dY$ and Exact Invariance -/

section SymplecticMeasure

/-- Symplectic volume measure $d\mu(Z) = \det(\mathrm{Im}\, Z)^{-3}\, dX\, dY$ on $\mathbb{H}_2$. -/
@[expose] def siegelVolume : Measure SiegelUpperHalf :=
  (volume.comap siegelCoords).withDensity fun Z ↦ ENNReal.ofReal ((Z.imMat.det)⁻¹ ^ 3)

theorem siegelVolume_apply_eq_lintegral (s : Set SiegelUpperHalf) :
    siegelVolume s =
      ∫⁻ z : Fin 3 → ℂ in siegelCoords '' s,
        ENNReal.ofReal (((petIm (sym2OfVec z)).det)⁻¹ ^ 3) := by
  have _ : SigmaFinite (volume.comap siegelCoords) :=
    ⟨⟨{ set := fun n ↦ siegelCoords ⁻¹' (MeasureTheory.spanningSets volume n)
        set_mem := fun _ ↦ trivial
        finite := fun n ↦ by
          have hm : MeasurableSet (siegelCoords ⁻¹' MeasureTheory.spanningSets volume n) :=
            measurableEmbedding_siegelCoords.measurable
              (MeasureTheory.measurableSet_spanningSets volume n)
          rw [Measure.comap_apply siegelCoords isOpenEmbedding_siegelCoords.injective
            (fun t ht ↦ measurableEmbedding_siegelCoords.measurableSet_image.mpr ht) _ hm]
          exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _))
            (MeasureTheory.measure_spanningSets_lt_top volume n)
        spanning := by
          rw [← Set.preimage_iUnion, MeasureTheory.iUnion_spanningSets, Set.preimage_univ] }⟩⟩
  have hmp : MeasurePreserving siegelCoords (volume.comap siegelCoords)
      (volume.restrict (Set.range siegelCoords)) :=
    ⟨measurableEmbedding_siegelCoords.measurable,
      by rw [measurableEmbedding_siegelCoords.map_comap]⟩
  rw [siegelVolume, withDensity_apply',
    ← Set.inter_eq_self_of_subset_left (Set.image_subset_range siegelCoords s),
    ← Measure.restrict_restrict' measurableEmbedding_siegelCoords.measurableSet_range,
    ← hmp.setLIntegral_comp_emb measurableEmbedding_siegelCoords]
  refine MeasureTheory.lintegral_congr fun Z ↦ ?_
  simp [SiegelUpperHalf.imMat, siegelCoords, sym2OfVec_vecOfSym2 Z.isSymm]

/-- Congruence linear map $H \mapsto M^{\mathsf{T}} H M$ on $\mathbb{C}^3$. -/
@[expose]
def sym2CongruenceCLM (M : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ vecOfSym2 (Mᵀ * sym2OfVec h * M)
      map_add' := fun h₁ h₂ ↦ by
        have hadd : sym2OfVec (h₁ + h₂) = sym2OfVec h₁ + sym2OfVec h₂ := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec]
        rw [hadd, Matrix.mul_add, Matrix.add_mul]
        ext k; fin_cases k <;> simp [vecOfSym2]
      map_smul' := fun c h ↦ by
        have hsm : sym2OfVec (c • h) = c • sym2OfVec h := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec]
        rw [hsm, Matrix.mul_smul, Matrix.smul_mul]
        ext k; fin_cases k <;> simp [vecOfSym2] }

/-- Exact $3 \times 3$ determinant $\det_{\mathbb{C}}(H \mapsto M^{\mathsf{T}} H M) =
(\det M)^3$. -/
theorem det_sym2CongruenceCLM (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (sym2CongruenceCLM M).toLinearMap.det = M.det ^ 3 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin 3))]
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, sym2CongruenceCLM,
    vecOfSym2, sym2OfVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

/-- Symplectic derivative identity $A - (g \cdot Z) C = \mu(g) (C Z + D)^{-\mathsf{T}}$. -/
theorem blockA_sub_gspSmul_mul_blockC (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    gspBlockA g - (g • Z).1 * gspBlockC g =
      Complex.ofReal (gspSimilitude g.1) • (petAutoFactor g Z)ᵀ⁻¹ := by
  obtain ⟨hAC, _, _, hDA⟩ := gsp4Pos_block_identities_complex g
  set A := gspBlockA g; set B := gspBlockB g; set C := gspBlockC g; set D := gspBlockD g
  set M := petAutoFactor g Z
  let μC : ℂ := Complex.ofReal (gspSimilitude g.1)
  have hM : IsUnit M := isUnit_automorphyFactor g Z
  have hMt : IsUnit Mᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hW : Mᵀ * (g • Z).1 = (A * Z.1 + B)ᵀ := by
    have hsym : (g • Z).1 = (g • Z).1ᵀ := (g • Z).isSymm.eq.symm
    conv_lhs => rw [hsym, ← gspSmul_eq_smul, gspSmul_val, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMt),
      Matrix.one_mul]
  have hleft : Mᵀ * (A - (g • Z).1 * C) = μC • 1 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hW]
    have hZ : Z.1ᵀ = Z.1 := Z.isSymm.eq
    simp only [M, petAutoFactor, Matrix.transpose_add, Matrix.transpose_mul, hZ]
    calc
      (Z.1 * Cᵀ + Dᵀ) * A - (Z.1 * Aᵀ + Bᵀ) * C
          = Z.1 * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C) := by noncomm_ring
      _ = μC • 1 := by rw [hAC, sub_self, Matrix.mul_zero, zero_add, hDA]
  have hres := congrArg (fun X ↦ Mᵀ⁻¹ * X) hleft
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMt),
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hres
  exact hres

/-- Complex Fréchet derivative of $Z \mapsto g \cdot Z$ on $\mathbb{C}^3$. -/
@[expose]
def gspSmulFDerivC (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  Complex.ofReal (gspSimilitude g.1) • sym2CongruenceCLM (petAutoFactor g Z)⁻¹

/-- Real Jacobian determinant $|\det_{\mathbb{R}} df_g(Z)| = \mu(g)^6 |\det(C Z + D)|^{-6}$. -/
theorem det_gspSmulFDerivR (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    ((gspSmulFDerivC g Z).restrictScalars ℝ).det =
      (gspSimilitude g.1) ^ 6 / ‖(petAutoFactor g Z).det‖ ^ 6 := by
  have hdetC : (gspSmulFDerivC g Z).toLinearMap.det =
      Complex.ofReal (gspSimilitude g.1) ^ 3 * ((petAutoFactor g Z).det⁻¹) ^ 3 := by
    simp only [gspSmulFDerivC, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      Module.finrank_fin_fun, det_sym2CongruenceCLM, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars, hdetC, Algebra.norm_complex_eq]
  change Complex.normSq (Complex.ofReal (gspSimilitude g.1) ^ 3 *
      ((petAutoFactor g Z).det⁻¹) ^ 3) = _
  rw [Complex.normSq_eq_norm_sq]
  simp only [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg g.2.1.le]
  ring

/-- Raw coordinate expression of $Z \mapsto g \cdot Z$ on $\mathbb{C}^3$. -/
@[expose]
def gspCoordsAct (g : GSp4Pos ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  vecOfSym2
    ((gspBlockA g * sym2OfVec z + gspBlockB g) * (gspBlockC g * sym2OfVec z + gspBlockD g)⁻¹)

theorem gspCoordsAct_siegelCoords (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    gspCoordsAct g (siegelCoords Z) = siegelCoords (g • Z) := by
  simp only [gspCoordsAct, siegelCoords, sym2OfVec_vecOfSym2 Z.isSymm]; rfl

private def sym2OfVecCLM : (Fin 3 → ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := sym2OfVec
       map_add' := fun a b ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec]
       map_smul' := fun c a ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec] } :
      (Fin 3 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)

private def vecOfSym2CLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := vecOfSym2
       map_add' := fun a b ↦ by ext k; fin_cases k <;> simp [vecOfSym2]
       map_smul' := fun c a ↦ by ext k; fin_cases k <;> simp [vecOfSym2] } :
      Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (Fin 3 → ℂ))

/-- Complex differentiability of $2 \times 2$ matrix inversion at any nonsingular point. -/
theorem differentiableAt_matrix_inv_fin2 {M : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    {z : Fin 3 → ℂ} (hM : DifferentiableAt ℂ M z) (hdet : (M z).det ≠ 0) :
    DifferentiableAt ℂ (fun w ↦ (M w)⁻¹) z := by
  have hent : ∀ i j, DifferentiableAt ℂ (fun w ↦ M w i j) z := fun i j ↦
    differentiableAt_pi.mp (differentiableAt_pi.mp hM i) j
  have hdetDiff : DifferentiableAt ℂ (fun w ↦ (M w).det) z := by
    have heq : (fun w ↦ (M w).det) = fun w ↦ M w 0 0 * M w 1 1 - M w 0 1 * M w 1 0 :=
      funext fun w ↦ Matrix.det_fin_two (M w)
    rw [heq]; exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))
  have hinv_eq : (fun w ↦ (M w)⁻¹) =ᶠ[nhds z]
      fun w ↦ (M w).det⁻¹ • !![M w 1 1, -M w 0 1; -M w 1 0, M w 0 0] := by
    filter_upwards [hdetDiff.continuousAt.eventually_ne hdet] with w _
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hinv_eq
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  · exact (hdetDiff.inv hdet).mul (hent 1 1)
  · exact (hdetDiff.inv hdet).mul (hent 0 1).neg
  · exact (hdetDiff.inv hdet).mul (hent 1 0).neg
  · exact (hdetDiff.inv hdet).mul (hent 0 0)

/-- Holomorphic Fréchet derivative of $Z \mapsto g \cdot Z$ in $\mathbb{C}^3$-coordinates. -/
theorem hasFDerivAt_gspCoordsAct (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    HasFDerivAt (gspCoordsAct g) (gspSmulFDerivC g Z) (siegelCoords Z) := by
  set z := siegelCoords Z
  set A := gspBlockA g; set B := gspBlockB g; set C := gspBlockC g; set D := gspBlockD g
  have hsymZ : sym2OfVec z = Z.1 := sym2OfVec_vecOfSym2 Z.isSymm
  let LmulL (K : Matrix (Fin 2) (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun X ↦ K * X
         map_add' := Matrix.mul_add K
         map_smul' := Matrix.mul_smul K } :
        Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
  let P : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ A * sym2OfVec w + B
  let Q : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ C * sym2OfVec w + D
  let F : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ P w * (Q w)⁻¹
  have hP : HasFDerivAt P ((LmulL A).comp sym2OfVecCLM) z :=
    ((LmulL A).hasFDerivAt.comp z sym2OfVecCLM.hasFDerivAt).add_const B
  have hQ : HasFDerivAt Q ((LmulL C).comp sym2OfVecCLM) z :=
    ((LmulL C).hasFDerivAt.comp z sym2OfVecCLM.hasFDerivAt).add_const D
  have hQz : Q z = petAutoFactor g Z := by simp only [Q, hsymZ]; rfl
  have hQdet : (Q z).det ≠ 0 := hQz ▸ det_automorphyFactor_ne_zero g Z
  have hQinvDiff : DifferentiableAt ℂ (fun w ↦ (Q w)⁻¹) z :=
    differentiableAt_matrix_inv_fin2 hQ.differentiableAt hQdet
  have hFDiff : DifferentiableAt ℂ F z := by
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    have hFi : (fun w ↦ F w i j) = fun w ↦ ∑ k : Fin 2, P w i k * (Q w)⁻¹ k j :=
      funext fun w ↦ by change (P w * (Q w)⁻¹) i j = _; rw [Matrix.mul_apply]
    rw [hFi]
    refine DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_pi.mp (differentiableAt_pi.mp hP.differentiableAt i) k).mul
        (differentiableAt_pi.mp (differentiableAt_pi.mp hQinvDiff k) j)
  have hQdetCont : ContinuousAt (fun w ↦ (Q w).det) z := by
    have heq : (fun w ↦ (Q w).det) = fun w ↦ Q w 0 0 * Q w 1 1 - Q w 0 1 * Q w 1 0 :=
      funext fun w ↦ Matrix.det_fin_two (Q w)
    rw [heq]
    have hqc : ∀ i j, ContinuousAt (fun w ↦ Q w i j) z := fun i j ↦
      (differentiableAt_pi.mp (differentiableAt_pi.mp hQ.differentiableAt i) j).continuousAt
    exact ((hqc 0 0).mul (hqc 1 1)).sub ((hqc 0 1).mul (hqc 1 0))
  have hFQ_eq : (fun w ↦ F w * Q w) =ᶠ[nhds z] P := by
    filter_upwards [hQdetCont.eventually_ne hQdet] with w hw
    simp only [F, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hw),
      Matrix.mul_one]
  have hF_deriv : ∀ h : Fin 3 → ℂ,
      (fderiv ℂ F z h) * Q z + F z * (C * sym2OfVec h) = A * sym2OfVec h := by
    intro h; ext i j
    have h1 : HasFDerivAt (fun w ↦ (F w * Q w) i j)
        ((ContinuousLinearMap.proj (R := ℂ) j).comp
          ((ContinuousLinearMap.proj (R := ℂ) i).comp ((LmulL A).comp sym2OfVecCLM))) z :=
      ((ContinuousLinearMap.proj (R := ℂ) j).hasFDerivAt.comp z
        ((ContinuousLinearMap.proj (R := ℂ) i).hasFDerivAt.comp z hP)).congr_of_eventuallyEq
        (hFQ_eq.mono fun w hw ↦ congrFun (congrFun hw i) j)
    have h2 : HasFDerivAt (fun w ↦ ∑ k : Fin 2, F w i k * Q w k j)
        (∑ k : Fin 2,
          (F z i k • ((ContinuousLinearMap.proj (R := ℂ) j).comp
            ((ContinuousLinearMap.proj (R := ℂ) k).comp ((LmulL C).comp sym2OfVecCLM))) +
          Q z k j • ((ContinuousLinearMap.proj (R := ℂ) k).comp
            ((ContinuousLinearMap.proj (R := ℂ) i).comp (fderiv ℂ F z))))) z :=
      HasFDerivAt.fun_sum fun k _ ↦
        ((ContinuousLinearMap.proj (R := ℂ) k).hasFDerivAt.comp z
          ((ContinuousLinearMap.proj (R := ℂ) i).hasFDerivAt.comp z hFDiff.hasFDerivAt)).mul
        ((ContinuousLinearMap.proj (R := ℂ) j).hasFDerivAt.comp z
          ((ContinuousLinearMap.proj (R := ℂ) k).hasFDerivAt.comp z hQ))
    have hev := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] ℂ ↦ L h) (h1.unique h2)
    rw [FunLike.coe_sum, Finset.sum_apply] at hev
    change (A * sym2OfVec h) i j =
      ∑ k : Fin 2, (F z i k * (C * sym2OfVec h) k j + Q z k j * (fderiv ℂ F z h) i k) at hev
    rw [Finset.sum_add_distrib] at hev
    have hcomm : ∑ k : Fin 2, Q z k j * (fderiv ℂ F z h) i k =
        ∑ k : Fin 2, (fderiv ℂ F z h) i k * Q z k j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, add_comm] at hev
    simpa only [Matrix.add_apply, Matrix.mul_apply] using hev.symm
  have hF_exact : ∀ h : Fin 3 → ℂ,
      fderiv ℂ F z h =
        Complex.ofReal (gspSimilitude g.1) •
          ((petAutoFactor g Z)⁻¹ᵀ * sym2OfVec h * (petAutoFactor g Z)⁻¹) := by
    intro h
    have hFz : F z = (g • Z).1 := by simp only [F, P, Q, hsymZ]; rfl
    have hsub : fderiv ℂ F z h * petAutoFactor g Z =
        (A - (g • Z).1 * C) * sym2OfVec h := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, ← hFz, ← hQz]
      exact eq_sub_of_add_eq (hF_deriv h)
    have hM := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_automorphyFactor g Z)
    have hmulR := congrArg (fun X ↦ X * (petAutoFactor g Z)⁻¹) hsub
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM, Matrix.mul_one,
      blockA_sub_gspSmul_mul_blockC, Matrix.smul_mul, Matrix.smul_mul,
      ← Matrix.transpose_nonsing_inv] at hmulR
    exact hmulR
  have hcomp := vecOfSym2CLM.hasFDerivAt.comp z hFDiff.hasFDerivAt
  have hL : vecOfSym2CLM.comp (fderiv ℂ F z) = gspSmulFDerivC g Z := by
    ext h k
    simp [gspSmulFDerivC, sym2CongruenceCLM, vecOfSym2CLM, hF_exact h, vecOfSym2]
  exact hL ▸ hcomp

theorem continuous_gspSmul (g : GSp4Pos ℝ) : Continuous (fun Z : SiegelUpperHalf ↦ g • Z) := by
  rw [isOpenEmbedding_siegelCoords.continuous_iff]
  refine continuous_iff_continuousAt.mpr fun Z ↦ ?_
  have heq : (siegelCoords ∘ fun W : SiegelUpperHalf ↦ g • W) =
      gspCoordsAct g ∘ siegelCoords := funext fun W ↦ (gspCoordsAct_siegelCoords g W).symm
  rw [heq]
  exact (hasFDerivAt_gspCoordsAct g Z).continuousAt.comp
    isOpenEmbedding_siegelCoords.continuous.continuousAt

instance instMeasurableConstSMulGSp4Pos :
    MeasurableConstSMul (GSp4Pos ℝ) SiegelUpperHalf :=
  ⟨fun g ↦ (continuous_gspSmul g).measurable⟩

theorem measurableEmbedding_gspSmul (g : GSp4Pos ℝ) :
    MeasurableEmbedding (fun Z : SiegelUpperHalf ↦ g • Z) :=
  (Homeomorph.mk
    { toFun := (g • ·), invFun := (g⁻¹ • ·)
      left_inv := inv_smul_smul g, right_inv := smul_inv_smul g }
    (continuous_gspSmul g) (continuous_gspSmul g⁻¹)).measurableEmbedding

/-- Exact $\mathrm{GSp}_4^+(\mathbb{R})$-invariance of the symplectic volume measure
$d\mu(Z) = \det(\mathrm{Im}\, Z)^{-3}\, dX\, dY$ on $\mathbb{H}_2$. -/
instance instSMulInvariantMeasureGSp4Pos :
    SMulInvariantMeasure (GSp4Pos ℝ) SiegelUpperHalf siegelVolume := by
  classical
  refine ((smulInvariantMeasure_tfae (GSp4Pos ℝ) siegelVolume).out 3 1).mp fun g s hs ↦ ?_
  rw [siegelVolume_apply_eq_lintegral, siegelVolume_apply_eq_lintegral]
  have himg : siegelCoords '' (g • s) = gspCoordsAct g '' (siegelCoords '' s) := by
    ext w; constructor
    · rintro ⟨_, ⟨Z, hZs, rfl⟩, rfl⟩
      exact ⟨siegelCoords Z, ⟨Z, hZs, rfl⟩, gspCoordsAct_siegelCoords g Z⟩
    · rintro ⟨_, ⟨Z, hZs, rfl⟩, rfl⟩
      exact ⟨g • Z, ⟨Z, hZs, rfl⟩, (gspCoordsAct_siegelCoords g Z).symm⟩
  rw [himg]
  have hs' : MeasurableSet (siegelCoords '' s) :=
    measurableEmbedding_siegelCoords.measurableSet_image.mpr hs
  have hinj : Set.InjOn (gspCoordsAct g) (siegelCoords '' s) := by
    rintro _ ⟨Z₁, -, rfl⟩ _ ⟨Z₂, -, rfl⟩ h
    rw [gspCoordsAct_siegelCoords, gspCoordsAct_siegelCoords] at h
    exact congrArg siegelCoords
      (by simpa using congrArg (g⁻¹ • ·) (isOpenEmbedding_siegelCoords.injective h))
  let f' : (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) := fun z ↦
    if hz : z ∈ siegelDomain then (gspSmulFDerivC g (ofSiegelDomain z hz)).restrictScalars ℝ else 0
  have hfderiv : ∀ z ∈ siegelCoords '' s,
      HasFDerivWithinAt (gspCoordsAct g) (f' z) (siegelCoords '' s) z := by
    rintro _ ⟨Z, -, rfl⟩
    have hf'Z : f' (siegelCoords Z) = (gspSmulFDerivC g Z).restrictScalars ℝ := by
      simp [f', siegelCoords_mem_siegelDomain Z, ofSiegelDomain_siegelCoords]
    rw [hf'Z]
    exact ((hasFDerivAt_gspCoordsAct g Z).restrictScalars ℝ).hasFDerivWithinAt
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs' hfderiv hinj]
  refine setLIntegral_congr_fun hs' ?_
  rintro _ ⟨Z, -, rfl⟩
  have hf'Z : f' (siegelCoords Z) = (gspSmulFDerivC g Z).restrictScalars ℝ := by
    simp [f', siegelCoords_mem_siegelDomain Z, ofSiegelDomain_siegelCoords]
  dsimp only
  rw [hf'Z, det_gspSmulFDerivR g Z, gspCoordsAct_siegelCoords,
    show sym2OfVec (siegelCoords Z) = Z.1 from sym2OfVec_vecOfSym2 Z.isSymm,
    show sym2OfVec (siegelCoords (g • Z)) = (g • Z).1 from sym2OfVec_vecOfSym2 (g • Z).isSymm]
  have hdet_pos : 0 < Z.imMat.det := Z.det_imMat_pos
  have hμ_pos : 0 < gspSimilitude g.1 := g.2.1
  have hnorm_pos : 0 < ‖(petAutoFactor g Z).det‖ :=
    norm_pos_iff.mpr (det_automorphyFactor_ne_zero g Z)
  have hnn : 0 ≤ (gspSimilitude g.1) ^ 6 / ‖(petAutoFactor g Z).det‖ ^ 6 := by positivity
  rw [abs_of_nonneg hnn, ← ENNReal.ofReal_mul hnn]
  congr 1
  change (gspSimilitude g.1) ^ 6 / ‖(petAutoFactor g Z).det‖ ^ 6 *
    (((g • Z).imMat.det)⁻¹ ^ 3) = (Z.imMat.det)⁻¹ ^ 3
  rw [det_imMat_gspSmul g Z]
  field_simp [hdet_pos.ne', hμ_pos.ne', hnorm_pos.ne']

theorem measurePreserving_gspSmul (g : GSp4Pos ℝ) :
    MeasurePreserving (g • ·) siegelVolume siegelVolume :=
  MeasureTheory.measurePreserving_smul g siegelVolume

end SymplecticMeasure

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
