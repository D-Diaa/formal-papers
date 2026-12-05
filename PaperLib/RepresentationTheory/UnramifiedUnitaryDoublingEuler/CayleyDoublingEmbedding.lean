module

public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.QuasiSplitUnitary
public import PaperLib.RepresentationTheory.Rep.MatrixRepresentation
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.UnitsDecomposition

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.Norm.Quadratic
import TauCeti.NumberTheory.LocalField.Unramified.Quadratic

/-!
# General-Rank Cayley Doubling Embeddings and Unramified Local Involutive Rings

This module develops the general-rank Cayley transform, Garrett doubling embeddings, and split/inert
unramified local involutive ring structures over non-Archimedean local fields, proved
unconditionally from standard Lean axioms:

1. **General-$n$ Cayley doubling embedding**: for any invertible skew-Hermitian matrix $H$ over an
   involutive commutative ring $(E, \star)$ and any trace-one element $\delta \in E$
   ($\delta + \delta^\star = 1$, valid in all residue characteristics including $2$), constructs
   the Cayley transform $S(H, \delta) \in \mathrm{GL}_{2n}(E)$ and the injective doubling
   homomorphism `UnitaryDoubling.cayleyDoublingEmbed : U H × U H →* unitaryGroupNN n E`.
2. **Split and inert unramified local involutive rings**: connects `UnitarySimilitude.SwapProd F`
   (split place $E_v \simeq F_v \times F_v$, $\delta = (1, 0)$, unitary group
   $\simeq \mathrm{GL}_n$) and unramified quadratic local field extensions $E/F$ (inert place,
   $\delta \in \mathcal{O}_E$ from residue trace surjectivity).
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open UnitarySimilitude PaperLib.UnitarySiegelEisenstein

namespace UnitaryDoubling

/-! ### Section 1: General-Rank Cayley Transform and Doubling Embedding -/

section CayleyDoubling

variable {n : ℕ} {E : Type*} [CommRing E] [StarRing E]

/-- General $2n \times 2n$ Cayley doubling matrix
$\mathcal{S}(H, \delta) = \begin{pmatrix} I_n & -\delta H \\ -I_n & -\delta^\star H \end{pmatrix}$
parameterized by $\delta \in E$ with $\delta + \delta^\star = 1$. -/
def cayleyDoublingMatrix (H : Matrix (Fin n) (Fin n) E) (δ : E) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E :=
  Matrix.fromBlocks 1 (-(δ • H)) (-1) (-(star δ • H))

theorem cayleyDoublingMatrix_def (H : Matrix (Fin n) (Fin n) E) (δ : E) :
    cayleyDoublingMatrix H δ = Matrix.fromBlocks 1 (-(δ • H)) (-1) (-(star δ • H)) := by
  rw [cayleyDoublingMatrix]

/-- Inverse of the Cayley doubling matrix when $H \in \mathrm{GL}_n(E)$ and
$\delta + \delta^\star = 1$. -/
def cayleyDoublingGL (H : GL (Fin n) E) (δ : E) (hδ : δ + star δ = 1) :
    GL (Fin n ⊕ Fin n) E where
  val := cayleyDoublingMatrix H.val δ
  inv := Matrix.fromBlocks (star δ • (1 : Matrix (Fin n) (Fin n) E)) (-(δ • 1))
    (-(↑H⁻¹ : Matrix (Fin n) (Fin n) E)) (-(↑H⁻¹ : Matrix (Fin n) (Fin n) E))
  val_inv := by
    have hmul : H.val * (↑H⁻¹ : Matrix (Fin n) (Fin n) E) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [cayleyDoublingMatrix_def, fromBlocks_multiply, ← fromBlocks_one]
    simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      hmul, neg_neg]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul]
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one]; linear_combination hδ
      · simp [hij]
    · simp
    · simp
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one]; linear_combination hδ
      · simp [hij]
  inv_val := by
    have hmul : (↑H⁻¹ : Matrix (Fin n) (Fin n) E) * H.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [cayleyDoublingMatrix_def, fromBlocks_multiply, ← fromBlocks_one]
    simp only [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      hmul, neg_neg]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul]
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one]; linear_combination hδ
      · simp [hij]
    · ring
    · simp
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; linear_combination hδ
      · simp [hij]

@[simp] theorem coe_cayleyDoublingGL (H : GL (Fin n) E) (δ : E) (hδ : δ + star δ = 1) :
    (cayleyDoublingGL H δ hδ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) =
      cayleyDoublingMatrix H.val δ := by
  rw [cayleyDoublingGL]

theorem coe_cayleyDoublingGL_inv (H : GL (Fin n) E) (δ : E) (hδ : δ + star δ = 1) :
    ((cayleyDoublingGL H δ hδ)⁻¹ : GL (Fin n ⊕ Fin n) E).val =
      Matrix.fromBlocks (star δ • (1 : Matrix (Fin n) (Fin n) E)) (-(δ • 1))
        (-(↑H⁻¹ : Matrix (Fin n) (Fin n) E)) (-(↑H⁻¹ : Matrix (Fin n) (Fin n) E)) := by
  rw [cayleyDoublingGL]; rfl

/-- Exact Cayley doubling form identity:
$\mathcal{S}(H, \delta) \, J_n \, \mathcal{S}(H, \delta)^{\mathrm{H}} = \mathrm{diag}(H, -H)$. -/
theorem cayleyDoublingMatrix_mul_splitSkewForm_mul_conjTranspose
    {H : Matrix (Fin n) (Fin n) E} (hH : Hᴴ = -H) {δ : E} (hδ : δ + star δ = 1) :
    cayleyDoublingMatrix H δ * splitSkewForm n E * (cayleyDoublingMatrix H δ)ᴴ =
      Matrix.fromBlocks H 0 0 (-H) := by
  have h1 : (-(δ • H))ᴴ = star δ • H := by
    rw [conjTranspose_neg, conjTranspose_smul, hH, smul_neg, neg_neg]
  have h2 : (-(star δ • H))ᴴ = δ • H := by
    rw [conjTranspose_neg, conjTranspose_smul, star_star, hH, smul_neg, neg_neg]
  have hsum : δ • H + star δ • H = H := by rw [← add_smul, hδ, one_smul]
  rw [cayleyDoublingMatrix_def, splitSkewForm_def, fromBlocks_conjTranspose, conjTranspose_neg,
    h1, h2, fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_one, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, neg_neg, hsum]
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  · ring
  · ring
  · have hsum_ij : δ * H i j + star δ * H i j = H i j := by
      have := congrFun (congrFun hsum i) j
      simpa [Matrix.add_apply, Matrix.smul_apply] using this
    linear_combination -hsum_ij

omit [StarRing E] in
/-- Block-diagonal embedding `GL n E × GL n E → GL (n ⊕ n) E` used in Cayley doubling. -/
def blockDiagPairGL (g₁ g₂ : GL (Fin n) E) : GL (Fin n ⊕ Fin n) E where
  val := Matrix.fromBlocks g₁.val 0 0 g₂.val
  inv := Matrix.fromBlocks (g₁⁻¹ : GL (Fin n) E).val 0 0 (g₂⁻¹ : GL (Fin n) E).val
  val_inv := by rw [fromBlocks_multiply, ← fromBlocks_one]; simp
  inv_val := by rw [fromBlocks_multiply, ← fromBlocks_one]; simp

omit [StarRing E] in
@[simp] theorem coe_blockDiagPairGL (g₁ g₂ : GL (Fin n) E) :
    (blockDiagPairGL g₁ g₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) =
      Matrix.fromBlocks g₁.val 0 0 g₂.val := by
  rw [blockDiagPairGL]

omit [StarRing E] in
theorem blockDiagPairGL_mul (g₁ h₁ g₂ h₂ : GL (Fin n) E) :
    blockDiagPairGL (g₁ * h₁) (g₂ * h₂) = blockDiagPairGL g₁ g₂ * blockDiagPairGL h₁ h₂ := by
  apply Units.ext; simp [blockDiagPairGL, fromBlocks_multiply]

omit [StarRing E] in
private lemma blockDiagPairGL_inj (S : GL (Fin n ⊕ Fin n) E) {g₁ h₁ g₂ h₂ : GL (Fin n) E}
    (h : S⁻¹ * blockDiagPairGL g₁ g₂ * S = S⁻¹ * blockDiagPairGL h₁ h₂ * S) :
    g₁ = h₁ ∧ g₂ = h₂ := by
  have hbd : blockDiagPairGL g₁ g₂ = blockDiagPairGL h₁ h₂ := by
    calc blockDiagPairGL g₁ g₂ = S * (S⁻¹ * blockDiagPairGL g₁ g₂ * S) * S⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [h]; simp [mul_assoc]
  have hfb : Matrix.fromBlocks g₁.val 0 0 g₂.val = Matrix.fromBlocks h₁.val 0 0 h₂.val :=
    congrArg (fun g : GL (Fin n ⊕ Fin n) E ↦ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E)) hbd
  exact ⟨Units.ext (fromBlocks_inj.mp hfb).1, Units.ext (fromBlocks_inj.mp hfb).2.2.2⟩

/-- General-rank Garrett Cayley doubling embedding
$\iota_n : \mathrm{U}(H) \times \mathrm{U}(H) \hookrightarrow \mathrm{U}(n, n)(E)$. -/
def cayleyDoublingEmbed (H : GL (Fin n) E) (hH : H.valᴴ = -H.val) (δ : E) (hδ : δ + star δ = 1) :
    U H.val × U H.val →* unitaryGroupNN n E where
  toFun p :=
    ⟨(cayleyDoublingGL H δ hδ)⁻¹ * blockDiagPairGL p.1.1 p.2.1 * cayleyDoublingGL H δ hδ, by
      rw [mem_unitaryGroupNN_iff]
      set S := cayleyDoublingGL H δ hδ
      have hS : S.val * splitSkewForm n E * S.valᴴ = Matrix.fromBlocks H.val 0 0 (-H.val) :=
        cayleyDoublingMatrix_mul_splitSkewForm_mul_conjTranspose hH hδ
      have hSSH : S.valᴴ * (S⁻¹ : GL (Fin n ⊕ Fin n) E).valᴴ = 1 := by
        rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
      have hSin : (S⁻¹ : GL (Fin n ⊕ Fin n) E).val * Matrix.fromBlocks H.val 0 0 (-H.val) *
          (S⁻¹ : GL (Fin n ⊕ Fin n) E).valᴴ = splitSkewForm n E := by
        rw [← hS]
        calc (S⁻¹ : GL _ E).val * (S.val * splitSkewForm n E * S.valᴴ) * (S⁻¹ : GL _ E).valᴴ
            = ((S⁻¹ : GL _ E).val * S.val) * splitSkewForm n E *
                (S.valᴴ * (S⁻¹ : GL _ E).valᴴ) := by simp only [Matrix.mul_assoc]
          _ = splitSkewForm n E := by rw [Units.inv_mul, hSSH, Matrix.one_mul, Matrix.mul_one]
      have hp1 : p.1.1.val * H.val * p.1.1.valᴴ = H.val := mem_U_iff.mp p.1.2
      have hp2 : p.2.1.val * H.val * p.2.1.valᴴ = H.val := mem_U_iff.mp p.2.2
      have hmid : (blockDiagPairGL p.1.1 p.2.1).val * Matrix.fromBlocks H.val 0 0 (-H.val) *
          (blockDiagPairGL p.1.1 p.2.1).valᴴ = Matrix.fromBlocks H.val 0 0 (-H.val) := by
        change Matrix.fromBlocks p.1.1.val 0 0 p.2.1.val * Matrix.fromBlocks H.val 0 0 (-H.val) *
            (Matrix.fromBlocks p.1.1.val 0 0 p.2.1.val)ᴴ = _
        rw [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
          Matrix.neg_mul, neg_zero, hp1, hp2]
      calc ((S⁻¹ * blockDiagPairGL p.1.1 p.2.1 * S : GL _ E).val * splitSkewForm n E *
              (S⁻¹ * blockDiagPairGL p.1.1 p.2.1 * S : GL _ E).valᴴ)
          = (S⁻¹ : GL _ E).val * ((blockDiagPairGL p.1.1 p.2.1).val *
              (S.val * splitSkewForm n E * S.valᴴ) * (blockDiagPairGL p.1.1 p.2.1).valᴴ) *
              (S⁻¹ : GL _ E).valᴴ := by
              simp only [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
        _ = splitSkewForm n E := by rw [hS, hmid, hSin]⟩
  map_one' := Subtype.ext <| by
    have h1 : blockDiagPairGL (1 : GL (Fin n) E) 1 = 1 :=
      Units.ext (by simp [blockDiagPairGL, fromBlocks_one])
    change (cayleyDoublingGL H δ hδ)⁻¹ * blockDiagPairGL 1 1 * cayleyDoublingGL H δ hδ = 1
    rw [h1, mul_one, inv_mul_cancel]
  map_mul' p q := Subtype.ext <| by
    change (cayleyDoublingGL H δ hδ)⁻¹ *
        blockDiagPairGL (p.1.1 * q.1.1) (p.2.1 * q.2.1) * cayleyDoublingGL H δ hδ = _
    simp only [Subgroup.coe_mul, blockDiagPairGL_mul, mul_assoc, mul_inv_cancel_left]

@[simp] theorem cayleyDoublingEmbed_coe (H : GL (Fin n) E) (hH : H.valᴴ = -H.val)
    (δ : E) (hδ : δ + star δ = 1) (p : U H.val × U H.val) :
    ((cayleyDoublingEmbed H hH δ hδ p).1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) =
      ((cayleyDoublingGL H δ hδ)⁻¹ : GL (Fin n ⊕ Fin n) E).val *
        Matrix.fromBlocks p.1.1.val 0 0 p.2.1.val * cayleyDoublingMatrix H.val δ := by
  rw [cayleyDoublingEmbed]; rfl

theorem cayleyDoublingEmbed_injective (H : GL (Fin n) E) (hH : H.valᴴ = -H.val)
    (δ : E) (hδ : δ + star δ = 1) :
    Function.Injective (cayleyDoublingEmbed H hH δ hδ) := fun _ _ hpq ↦
  let ⟨h1, h2⟩ := blockDiagPairGL_inj (cayleyDoublingGL H δ hδ) (congrArg Subtype.val hpq)
  Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- Diagonal elements `(g, g)` lie in `PaperLib.UnitarySiegelEisenstein.siegelParabolic`
with Levi factor `g`. -/
theorem cayleyDoublingEmbed_diag_eq (H : GL (Fin n) E) (hH : H.valᴴ = -H.val)
    (δ : E) (hδ : δ + star δ = 1) (g : U H.val) :
    cayleyDoublingEmbed H hH δ hδ (g, g) = siegelLeviHom n E g.1 := by
  apply Subtype.ext; apply Units.ext
  rw [cayleyDoublingEmbed_coe, siegelLeviHom_coe, coe_cayleyDoublingGL_inv,
    cayleyDoublingMatrix_def]
  have hgH : (↑H⁻¹ : Matrix (Fin n) (Fin n) E) * g.1.val * H.val =
      (↑(g.1⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)ᴴ := by
    have hu : g.1.val * H.val * g.1.valᴴ = H.val := mem_U_iff.mp g.2
    have hmul : g.1.val * H.val * (g.1.valᴴ * (↑(g.1⁻¹ : GL (Fin n) E) :
        Matrix (Fin n) (Fin n) E)ᴴ) =
        H.val * (↑(g.1⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)ᴴ := by
      simpa only [Matrix.mul_assoc] using
        congrArg (· * (↑(g.1⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)ᴴ) hu
    have hgg : g.1.valᴴ * (↑(g.1⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)ᴴ = 1 := by
      rw [← conjTranspose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, conjTranspose_one]
    rw [hgg, Matrix.mul_one] at hmul
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, neg_neg]
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  · have h11 : star δ * g.1.val i j + δ * g.1.val i j = g.1.val i j := by
      have := congrArg (· * g.1.val i j) hδ; linear_combination this
    exact h11
  · ring
  · exact neg_add_cancel _
  · have hgH_ij : ((↑H⁻¹ : Matrix (Fin n) (Fin n) E) * g.1.val * H.val) i j =
        (↑(g.1⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)ᴴ i j := congrFun (congrFun hgH i) j
    have hm1 : (↑H⁻¹ : Matrix (Fin n) (Fin n) E) * g.1.val * H.val =
        (↑H⁻¹ : Matrix (Fin n) (Fin n) E) * (g.1.val * H.val) := Matrix.mul_assoc _ _ _
    have h22 : δ * ((↑H⁻¹ : Matrix (Fin n) (Fin n) E) * (g.1.val * H.val)) i j +
        star δ * ((↑H⁻¹ : Matrix (Fin n) (Fin n) E) * (g.1.val * H.val)) i j =
        (↑(g.1⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)ᴴ i j := by
      rw [← hm1, hgH_ij]
      have := congrArg (· * (↑(g.1⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)ᴴ i j) hδ
      linear_combination this
    simpa [Matrix.mul_assoc] using h22

theorem cayleyDoublingEmbed_diag_mem_siegelParabolic (H : GL (Fin n) E) (hH : H.valᴴ = -H.val)
    (δ : E) (hδ : δ + star δ = 1) (g : U H.val) :
    cayleyDoublingEmbed H hH δ hδ (g, g) ∈
      PaperLib.UnitarySiegelEisenstein.siegelParabolic n E := by
  rw [cayleyDoublingEmbed_diag_eq]
  exact siegelLeviHom_mem_siegelParabolic g.1

/-- Right-multiplying `cayleyDoublingEmbed (g, 1)` by `S⁻¹` exposes the bottom block
`(-H⁻¹ g, -H⁻¹)`. -/
theorem cayleyDoublingEmbed_one_mul_cayleyInv (H : GL (Fin n) E) (hH : H.valᴴ = -H.val)
    (δ : E) (hδ : δ + star δ = 1) (g : U H.val) :
    ((cayleyDoublingEmbed H hH δ hδ (g, 1)).1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) *
        ((cayleyDoublingGL H δ hδ)⁻¹ : GL (Fin n ⊕ Fin n) E).val =
      ((cayleyDoublingGL H δ hδ)⁻¹ : GL (Fin n ⊕ Fin n) E).val *
        Matrix.fromBlocks g.1.val 0 0 1 := by
  rw [cayleyDoublingEmbed_coe, Subgroup.coe_one, Units.val_one]
  calc (((cayleyDoublingGL H δ hδ)⁻¹ : GL _ E).val * Matrix.fromBlocks g.1.val 0 0 1 *
        cayleyDoublingMatrix H.val δ) * ((cayleyDoublingGL H δ hδ)⁻¹ : GL _ E).val
      = ((cayleyDoublingGL H δ hδ)⁻¹ : GL _ E).val * Matrix.fromBlocks g.1.val 0 0 1 *
          ((cayleyDoublingGL H δ hδ).val * ((cayleyDoublingGL H δ hδ)⁻¹ : GL _ E).val) := by
          simp only [Matrix.mul_assoc, coe_cayleyDoublingGL]
    _ = ((cayleyDoublingGL H δ hδ)⁻¹ : GL _ E).val * Matrix.fromBlocks g.1.val 0 0 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- Bottom-left and bottom-right blocks of `cayleyDoublingEmbed (g, 1) * S⁻¹`
are `-H⁻¹ g` and `-H⁻¹`. -/
theorem cayleyDoublingEmbed_one_mul_cayleyInv_bottom (H : GL (Fin n) E) (hH : H.valᴴ = -H.val)
    (δ : E) (hδ : δ + star δ = 1) (g : U H.val) :
    let M := ((cayleyDoublingEmbed H hH δ hδ (g, 1)).1 :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) *
      ((cayleyDoublingGL H δ hδ)⁻¹ : GL (Fin n ⊕ Fin n) E).val
    M.toBlocks₂₁ = -(↑H⁻¹ : Matrix (Fin n) (Fin n) E) * g.1.val ∧
      M.toBlocks₂₂ = -(↑H⁻¹ : Matrix (Fin n) (Fin n) E) := by
  intro M
  have hM : M = ((cayleyDoublingGL H δ hδ)⁻¹ : GL (Fin n ⊕ Fin n) E).val *
      Matrix.fromBlocks g.1.val 0 0 1 := cayleyDoublingEmbed_one_mul_cayleyInv H hH δ hδ g
  rw [hM, coe_cayleyDoublingGL_inv, fromBlocks_multiply]
  simp only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_one, Matrix.neg_mul, true_and]

end CayleyDoubling

/-! ### Section 2: Split and Inert Unramified Involutive Local Rings -/

section SplitLocalRing

/-- Trace-one idempotent `(1, 0)` in `UnitarySimilitude.SwapProd R` satisfying
`δ + star δ = 1`. -/
def splitTraceOne (R : Type*) [CommRing R] : SwapProd R := ⟨(1, 0)⟩

@[simp] theorem fst_splitTraceOne (R : Type*) [CommRing R] : (splitTraceOne R).fst = 1 := by
  rw [splitTraceOne]

@[simp] theorem snd_splitTraceOne (R : Type*) [CommRing R] : (splitTraceOne R).snd = 0 := by
  rw [splitTraceOne]

@[simp] theorem splitTraceOne_add_star (R : Type*) [CommRing R] :
    splitTraceOne R + star (splitTraceOne R) = 1 := by
  ext
  · change (splitTraceOne R).fst + (star (splitTraceOne R)).fst = (1 : SwapProd R).fst
    rw [SwapProd.fst_star, fst_splitTraceOne, snd_splitTraceOne, add_zero]; rfl
  · change (splitTraceOne R).snd + (star (splitTraceOne R)).snd = (1 : SwapProd R).snd
    rw [SwapProd.snd_star, fst_splitTraceOne, snd_splitTraceOne, zero_add]; rfl

/-- Integral subring `SwapProd 𝒪[F] ⊂ SwapProd F`, closed under coordinate-swapping `star`. -/
noncomputable def swapProdIntegerSubring (F : Type*) [Field F] [ValuativeRel F] :
    Subring (SwapProd F) where
  carrier := {x | x.fst ∈ 𝒪[F] ∧ x.snd ∈ 𝒪[F]}
  mul_mem' ha hb := ⟨(𝒪[F]).mul_mem ha.1 hb.1, (𝒪[F]).mul_mem ha.2 hb.2⟩
  one_mem' := ⟨(𝒪[F]).one_mem, (𝒪[F]).one_mem⟩
  add_mem' ha hb := ⟨(𝒪[F]).add_mem ha.1 hb.1, (𝒪[F]).add_mem ha.2 hb.2⟩
  zero_mem' := ⟨(𝒪[F]).zero_mem, (𝒪[F]).zero_mem⟩
  neg_mem' ha := ⟨(𝒪[F]).neg_mem ha.1, (𝒪[F]).neg_mem ha.2⟩

@[simp, grind =] theorem mem_swapProdIntegerSubring_iff {F : Type*} [Field F] [ValuativeRel F]
    {x : SwapProd F} : x ∈ swapProdIntegerSubring F ↔ x.fst ∈ 𝒪[F] ∧ x.snd ∈ 𝒪[F] := by
  rw [swapProdIntegerSubring]; rfl

theorem star_mem_swapProdIntegerSubring {F : Type*} [Field F] [ValuativeRel F]
    {x : SwapProd F} (hx : x ∈ swapProdIntegerSubring F) :
    star x ∈ swapProdIntegerSubring F := by
  rw [mem_swapProdIntegerSubring_iff] at hx ⊢
  exact ⟨hx.2, hx.1⟩

theorem splitTraceOne_mem_swapProdIntegerSubring (F : Type*) [Field F] [ValuativeRel F] :
    splitTraceOne F ∈ swapProdIntegerSubring F :=
  mem_swapProdIntegerSubring_iff.mpr
    ⟨by rw [fst_splitTraceOne]; exact (𝒪[F]).one_mem,
     by rw [snd_splitTraceOne]; exact (𝒪[F]).zero_mem⟩

/-- Canonical split skew-Hermitian form `SwapProd.skewForm (1 : GL (Fin n) F)` over
`SwapProd F`, satisfying `Hᴴ = -H` for all `n : ℕ`. -/
def splitUnitaryForm (n : ℕ) (F : Type*) [Field F] : GL (Fin n) (SwapProd F) :=
  ⟨SwapProd.skewForm (1 : Matrix (Fin n) (Fin n) F),
    SwapProd.skewForm (1 : Matrix (Fin n) (Fin n) F),
    by rw [SwapProd.skewForm_def, SwapProd.pairMatrix_mul, Matrix.mul_one,
         Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_one, Matrix.one_mul,
         SwapProd.pairMatrix_one],
    by rw [SwapProd.skewForm_def, SwapProd.pairMatrix_mul, Matrix.mul_one,
         Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_one, Matrix.one_mul,
         SwapProd.pairMatrix_one]⟩

@[simp] theorem coe_splitUnitaryForm (n : ℕ) (F : Type*) [Field F] :
    (splitUnitaryForm n F : Matrix (Fin n) (Fin n) (SwapProd F)) =
      SwapProd.skewForm (1 : Matrix (Fin n) (Fin n) F) := by
  rw [splitUnitaryForm]

theorem conjTranspose_splitUnitaryForm (n : ℕ) (F : Type*) [Field F] :
    (splitUnitaryForm n F).valᴴ = -(splitUnitaryForm n F).val := by
  rw [coe_splitUnitaryForm, SwapProd.conjTranspose_skewForm]

/-- Split-place isomorphism `U (splitUnitaryForm n F).val ≃* GL (Fin n) F`. -/
def splitUnitaryEquivGL (n : ℕ) (F : Type*) [Field F] :
    U (splitUnitaryForm n F).val ≃* GL (Fin n) F :=
  (MulEquiv.subgroupCongr (by rw [coe_splitUnitaryForm, ← Units.val_one])).trans
    (uSwapProdMulEquiv (1 : GL (Fin n) F))

@[simp] theorem splitUnitaryEquivGL_apply {n : ℕ} {F : Type*} [Field F]
    (g : U (splitUnitaryForm n F).val) :
    splitUnitaryEquivGL n F g = GeneralLinearGroup.map (SwapProd.fstRingHom (R := F)) g.1 := by
  rw [splitUnitaryEquivGL, MulEquiv.trans_apply, uSwapProdMulEquiv_apply]; rfl

@[simp] theorem splitUnitaryEquivGL_symm_coe {n : ℕ} {F : Type*} [Field F] (g : GL (Fin n) F) :
    ((splitUnitaryEquivGL n F).symm g).1 = SwapProd.pairGL g (splitCompanionGL 1 g 1) := by
  rw [splitUnitaryEquivGL, MulEquiv.symm_trans_apply]
  change ((uSwapProdMulEquiv (1 : GL (Fin n) F)).symm g).1 = _
  exact uSwapProdMulEquiv_symm_coe _ g

theorem splitUnitaryEquivGL_mem_integral_iff {n : ℕ} {F : Type*} [Field F] [ValuativeRel F]
    (g : U (splitUnitaryForm n F).val) :
    g.1 ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (swapProdIntegerSubring F) ↔
      splitUnitaryEquivGL n F g ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [splitUnitaryEquivGL_apply]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have := (h1 i j).1
      simpa [GeneralLinearGroup.map, Units.coe_map, RingHom.mapMatrix_apply,
        SwapProd.fstRingHom_apply] using this
    · rw [← map_inv]
      have := (h2 i j).1
      simpa [GeneralLinearGroup.map, Units.coe_map, RingHom.mapMatrix_apply,
        SwapProd.fstRingHom_apply] using this
  · set g₁ := splitUnitaryEquivGL n F g
    set g₂ := splitCompanionGL (1 : GL (Fin n) F) g₁ 1
    have hcomp : g₂ ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] := by
      have hsymm_mem := ((splitUnitaryEquivGL n F).symm g₁).2
      rw [mem_U_iff, splitUnitaryEquivGL_symm_coe] at hsymm_mem
      have hform : g₁.val * g₂.valᵀ = 1 := by
        have h1 := congrArg (Matrix.map · (SwapProd.fstRingHom (R := F))) hsymm_mem
        have hlhs : (SwapProd.pairGL g₁ g₂).val * (splitUnitaryForm n F).val *
            (SwapProd.pairGL g₁ g₂).valᴴ =
            SwapProd.pairMatrix (g₁.val * g₂.valᵀ) (g₂.val * (-g₁.valᵀ)) := by
          rw [coe_splitUnitaryForm, SwapProd.coe_pairGL, SwapProd.skewForm_def,
            SwapProd.conjTranspose_pairMatrix, SwapProd.pairMatrix_mul, SwapProd.pairMatrix_mul,
            Matrix.transpose_one, Matrix.mul_one]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one]
        have hrhs : (splitUnitaryForm n F).val =
            SwapProd.pairMatrix (1 : Matrix (Fin n) (Fin n) F) (-1) := by
          rw [coe_splitUnitaryForm, SwapProd.skewForm_def, Matrix.transpose_one]
        rw [hlhs, hrhs, SwapProd.map_fstRingHom_pairMatrix,
          SwapProd.map_fstRingHom_pairMatrix] at h1
        exact h1
      have hval : (g₂ : Matrix (Fin n) (Fin n) F) = ((↑g₁⁻¹ : Matrix (Fin n) (Fin n) F))ᵀ := by
        have hm := congrArg ((↑g₁⁻¹ : Matrix (Fin n) (Fin n) F) * ·) hform
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
          Matrix.mul_one] at hm
        have htr := congrArg Matrix.transpose hm
        simpa [Matrix.transpose_transpose] using htr
      have hinv_val : ((g₂⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
          (g₁ : Matrix (Fin n) (Fin n) F)ᵀ := by
        have hm2 : ((↑g₁⁻¹ : Matrix (Fin n) (Fin n) F))ᵀ * (g₁ : Matrix (Fin n) (Fin n) F)ᵀ =
            1 := by
          rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.transpose_one]
        have hin := congrArg (· * (g₁ : Matrix (Fin n) (Fin n) F)ᵀ) (Units.inv_mul g₂)
        rw [hval, Matrix.mul_assoc, hm2, Matrix.mul_one, Matrix.one_mul] at hin
        exact hin
      exact ⟨fun i j ↦ by rw [hval, Matrix.transpose_apply]; exact h.2 j i,
        fun i j ↦ by rw [hinv_val, Matrix.transpose_apply]; exact h.1 j i⟩
    have hg_eq : g = (splitUnitaryEquivGL n F).symm g₁ :=
      ((splitUnitaryEquivGL n F).symm_apply_apply g).symm
    have hpair : g.1 = SwapProd.pairGL g₁ g₂ := by
      conv_lhs => rw [hg_eq]
      exact splitUnitaryEquivGL_symm_coe g₁
    rw [hpair]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [SwapProd.coe_pairGL, mem_swapProdIntegerSubring_iff, SwapProd.fst_pairMatrix,
        SwapProd.snd_pairMatrix]
      exact ⟨h.1 i j, hcomp.1 i j⟩
    · have hpinv : ((SwapProd.pairGL g₁ g₂)⁻¹ : GL (Fin n) (SwapProd F)).val =
          SwapProd.pairMatrix (↑g₁⁻¹ : Matrix (Fin n) (Fin n) F)
            (↑g₂⁻¹ : Matrix (Fin n) (Fin n) F) := by
        have hm1 : SwapProd.pairMatrix g₁.val g₂.val *
            SwapProd.pairMatrix (↑g₁⁻¹ : Matrix (Fin n) (Fin n) F)
              (↑g₂⁻¹ : Matrix (Fin n) (Fin n) F) = 1 := by
          rw [SwapProd.pairMatrix_mul, ← Units.val_mul, mul_inv_cancel, ← Units.val_mul,
            mul_inv_cancel, Units.val_one, SwapProd.pairMatrix_one]
        have h1 := congrArg (fun M ↦
          ((SwapProd.pairGL g₁ g₂)⁻¹ : GL (Fin n) (SwapProd F)).val * M) hm1
        rw [← Matrix.mul_assoc, ← SwapProd.coe_pairGL, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.one_mul, Matrix.mul_one] at h1
        exact h1.symm
      rw [hpinv, mem_swapProdIntegerSubring_iff, SwapProd.fst_pairMatrix, SwapProd.snd_pairMatrix]
      exact ⟨h.2 i j, hcomp.2 i j⟩

/-- `GL (Fin n ⊕ Fin n) F` skew-form unit for identifying `unitaryGroupNN n (SwapProd F)`
with `GL (Fin n ⊕ Fin n) F`. -/
def splitSkewFormGL (n : ℕ) (F : Type*) [Field F] : GL (Fin n ⊕ Fin n) F where
  val := splitSkewForm n F
  inv := -splitSkewForm n F
  val_inv := by rw [Matrix.mul_neg, splitSkewForm_mul_self, neg_neg]
  inv_val := by rw [Matrix.neg_mul, splitSkewForm_mul_self, neg_neg]

@[simp] theorem coe_splitSkewFormGL (n : ℕ) (F : Type*) [Field F] :
    (splitSkewFormGL n F : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) = splitSkewForm n F := by
  rw [splitSkewFormGL]

theorem splitSkewForm_swapProd_eq (n : ℕ) (F : Type*) [Field F] :
    splitSkewForm n (SwapProd F) = SwapProd.skewForm (splitSkewForm n F) := by
  have h1fst (i j : Fin n) : ((1 : Matrix (Fin n) (Fin n) (SwapProd F)) i j).fst =
      (1 : Matrix (Fin n) (Fin n) F) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> rfl
  have h1snd (i j : Fin n) : ((1 : Matrix (Fin n) (Fin n) (SwapProd F)) i j).snd =
      (1 : Matrix (Fin n) (Fin n) F) j i := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, eq_comm] <;> rfl
  ext i j
  · rw [SwapProd.skewForm_def, SwapProd.fst_pairMatrix, splitSkewForm_def, splitSkewForm_def]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply] <;> try rfl
    · exact h1fst i j
    · change -((1 : Matrix (Fin n) (Fin n) (SwapProd F)) i j).fst = _
      rw [h1fst i j]; rfl
  · rw [SwapProd.skewForm_def, SwapProd.snd_pairMatrix, splitSkewForm_def, splitSkewForm_def,
      fromBlocks_transpose, fromBlocks_neg, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.transpose_neg, neg_zero, neg_neg]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply] <;> try rfl
    · exact h1snd i j
    · change -((1 : Matrix (Fin n) (Fin n) (SwapProd F)) i j).snd =
        -((1 : Matrix (Fin n) (Fin n) F) i j)
      have h1_symm : (1 : Matrix (Fin n) (Fin n) F) j i =
          (1 : Matrix (Fin n) (Fin n) F) i j := by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij, eq_comm]
      rw [h1snd i j, h1_symm]

/-- Split-place isomorphism `unitaryGroupNN n (SwapProd F) ≃* GL (Fin n ⊕ Fin n) F`. -/
def unitaryGroupNNSwapProdEquiv (n : ℕ) (F : Type*) [Field F] :
    unitaryGroupNN n (SwapProd F) ≃* GL (Fin n ⊕ Fin n) F :=
  (MulEquiv.subgroupCongr (by
    ext g
    rw [mem_unitaryGroupNN_iff, mem_U_iff, splitSkewForm_swapProd_eq,
      ← coe_splitSkewFormGL])).trans (uSwapProdMulEquiv (splitSkewFormGL n F))

@[simp] theorem unitaryGroupNNSwapProdEquiv_apply {n : ℕ} {F : Type*} [Field F]
    (g : unitaryGroupNN n (SwapProd F)) :
    unitaryGroupNNSwapProdEquiv n F g =
      GeneralLinearGroup.map (SwapProd.fstRingHom (R := F)) g.1 := by
  rw [unitaryGroupNNSwapProdEquiv, MulEquiv.trans_apply, uSwapProdMulEquiv_apply]; rfl

@[simp] theorem unitaryGroupNNSwapProdEquiv_symm_coe {n : ℕ} {F : Type*} [Field F]
    (g : GL (Fin n ⊕ Fin n) F) :
    ((unitaryGroupNNSwapProdEquiv n F).symm g).1 =
      SwapProd.pairGL g (splitCompanionGL (splitSkewFormGL n F) g 1) := by
  rw [unitaryGroupNNSwapProdEquiv, MulEquiv.symm_trans_apply]
  change ((uSwapProdMulEquiv (splitSkewFormGL n F)).symm g).1 = _
  exact uSwapProdMulEquiv_symm_coe _ g

end SplitLocalRing

section InertLocalRing

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Algebra.IsQuadraticExtension F E]

/-- Constructive `StarRing E` induced by an involutive `F`-algebra automorphism `σ : E ≃ₐ[F] E`
(`σ ≠ 1`). Exposed locally rather than registered as a global instance. -/
@[instance_reducible]
def involutiveStarRing (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) : StarRing E where
  star := σ
  star_involutive := by
    intro x
    have htr := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ x
    have h1 := congrArg σ htr; rw [σ.commutes, map_add] at h1
    linear_combination -(htr.symm.trans h1)
  star_mul x y := by rw [map_mul, mul_comm]
  star_add x y := map_add σ x y

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E] in
/-- Evaluating `star` for `involutiveStarRing` recovers the Galois automorphism `σ`. -/
@[simp] theorem involutiveStarRing_star (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (x : E) :
    @Star.star E (involutiveStarRing σ hσ).toStar x = σ x := by rfl

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- The valuation ring `𝒪[E]` is invariant under any `F`-algebra automorphism `σ`. -/
@[simp] theorem gal_mem_integerRing_iff (σ : E ≃ₐ[F] E) (x : E) :
    σ x ∈ 𝒪[E] ↔ x ∈ 𝒪[E] := by
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- The valuation ring `𝒪[E]` is closed under the Galois involution `σ`. -/
theorem star_mem_integerRing (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) {x : E} (hx : x ∈ 𝒪[E]) :
    @Star.star E (involutiveStarRing σ hσ).toStar x ∈ 𝒪[E] :=
  (gal_mem_integerRing_iff σ x).mpr hx

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- Membership of `star x` in `𝒪[E]` under `involutiveStarRing` is equivalent to `x ∈ 𝒪[E]`. -/
theorem star_mem_integerRing_iff (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (x : E) :
    @Star.star E (involutiveStarRing σ hσ).toStar x ∈ 𝒪[E] ↔ x ∈ 𝒪[E] :=
  gal_mem_integerRing_iff σ x

/-- In any unramified quadratic extension `E / F` of non-Archimedean local fields, there exists
an integral element `δ ∈ 𝒪[E]` with `δ + σ δ = 1` (valid in all residue characteristics,
including `2`). -/
theorem exists_trace_one_mem_integerRing [TauCeti.IsUnramified F E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) :
    ∃ δ : 𝒪[E], (δ : E) + σ (δ : E) = 1 := by
  have hsep : Algebra.IsSeparable 𝓀[F] 𝓀[E] := inferInstance
  have htr_ne : Algebra.trace 𝓀[F] 𝓀[E] ≠ 0 :=
    ((_root_.traceForm_nondegenerate_tfae 𝓀[F] 𝓀[E]).out 1 2).mp hsep
  obtain ⟨rbar, hrbar⟩ : ∃ r : 𝓀[E], Algebra.trace 𝓀[F] 𝓀[E] r ≠ 0 := by
    by_contra h
    push Not at h
    exact htr_ne (LinearMap.ext fun r ↦ h r)
  let rbar1 : 𝓀[E] := (Algebra.trace 𝓀[F] 𝓀[E] rbar)⁻¹ • rbar
  have htr1 : Algebra.trace 𝓀[F] 𝓀[E] rbar1 = 1 := by
    simp [rbar1, map_smul, smul_eq_mul, inv_mul_cancel₀ hrbar]
  obtain ⟨δ₀, hδ₀⟩ := IsLocalRing.residue_surjective rbar1
  obtain ⟨b_res⟩ := Nonempty.intro (Module.finBasis 𝓀[F] 𝓀[E])
  obtain ⟨B, hB⟩ := TauCeti.IsUnramified.exists_basis_residue_eq (K := F) (L := E) b_res
  let B_res := TauCeti.IsUnramified.residueBasis B
  have hres_tr : IsLocalRing.residue 𝒪[F] (Algebra.trace 𝒪[F] 𝒪[E] δ₀) = 1 := by
    have htr_mat : Algebra.trace 𝒪[F] 𝒪[E] δ₀ = (Algebra.leftMulMatrix B δ₀).trace :=
      Algebra.trace_eq_matrix_trace B δ₀
    have htr_res_mat : Algebra.trace 𝓀[F] 𝓀[E] (IsLocalRing.residue 𝒪[E] δ₀) =
        (Algebra.leftMulMatrix B_res (IsLocalRing.residue 𝒪[E] δ₀)).trace :=
      Algebra.trace_eq_matrix_trace B_res _
    have hmat_map : ((Algebra.leftMulMatrix B δ₀).map (IsLocalRing.residue 𝒪[F])) =
        Algebra.leftMulMatrix B_res (IsLocalRing.residue 𝒪[E] δ₀) := by
      ext i j
      rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
      dsimp only [B_res]
      rw [← TauCeti.IsUnramified.residueBasis_repr B (δ₀ * B j) i, map_mul,
        TauCeti.IsUnramified.coe_residueBasis B, Function.comp_apply]
    have htr_res_map : ∀ M : Matrix (Fin (Module.finrank 𝓀[F] 𝓀[E]))
        (Fin (Module.finrank 𝓀[F] 𝓀[E])) 𝒪[F],
        IsLocalRing.residue 𝒪[F] M.trace = (M.map (IsLocalRing.residue 𝒪[F])).trace := fun M ↦ by
      simp [Matrix.trace, map_sum]
    rw [htr_mat, htr_res_map, hmat_map, ← htr_res_mat, hδ₀, htr1]
  have hu : IsUnit (Algebra.trace 𝒪[F] 𝒪[E] δ₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hm
    have h0 : IsLocalRing.residue 𝒪[F] (Algebra.trace 𝒪[F] 𝒪[E] δ₀) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hm
    rw [hres_tr] at h0
    exact one_ne_zero h0
  let uinv : 𝒪[F] := (hu.unit⁻¹ : 𝒪[F]ˣ)
  let δ : 𝒪[E] := algebraMap 𝒪[F] 𝒪[E] uinv * δ₀
  refine ⟨δ, ?_⟩
  rw [← Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ]
  have htrE : Algebra.trace F E (δ : E) =
      (uinv : F) * Algebra.trace F E (δ₀ : E) := by
    change Algebra.trace F E (algebraMap F E (uinv : F) * (δ₀ : E)) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hcoe : (Algebra.trace 𝒪[F] 𝒪[E] δ₀ : F) = Algebra.trace F E (δ₀ : E) :=
    TauCeti.coe_trace_integerRing δ₀
  have hmul : (uinv : F) * (Algebra.trace 𝒪[F] 𝒪[E] δ₀ : F) = 1 := by
    have h1 := congrArg ((↑) : 𝒪[F] → F) hu.unit.inv_mul
    push_cast at h1
    rw [hu.unit_spec] at h1
    exact h1
  rw [htrE, ← hcoe, hmul, map_one]

end InertLocalRing

end UnitaryDoubling
