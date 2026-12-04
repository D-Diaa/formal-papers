/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Klingen Parabolic Subgroup, Siegel Upper Half-Space $\mathbb{H}_2$, and Automorphy Cocycle

Constructs the Klingen parabolic subgroup $P_{2,1}(R) \le \mathrm{Sp}_4(R)$, its surjective Levi
homomorphism $\pi_L : P_{2,1}(R) \to \mathrm{SL}_2(R) \times R^\times$ with group section
$\iota_L$, the right-coset space $P_{2,1}(\mathbb{Z}) \backslash \mathrm{Sp}_4(\mathbb{Z})$ with
its injective canonical bottom-row embedding into $\mathbb{Z}^4 \setminus \{0\}$, the genus-2
Siegel upper half-space $\mathbb{H}_2$ with its fractional linear $\mathrm{Sp}_4(\mathbb{R})$
action, the automorphy factor $C Z + D$ and cocycle law, the imaginary-part transformation
identity, and the exact Klingen parabolic determinant and first-entry formulas, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Sp4`, `sp4A`, `sp4B`, `sp4C`, `sp4D`, `sp4Map`, `sp4IntToReal`: block projections and ring
  functoriality on $\mathrm{Sp}_4(R) = \mathrm{Matrix.symplecticGroup}\ (\mathrm{Fin}\ 2)\ R$.
* `klingenParabolic`, `klingenLeviProj`, `klingenLeviEmbed`: Klingen parabolic subgroup
  $P_{2,1}(R) \le \mathrm{Sp}_4(R)$, surjective Levi group homomorphism
  $P_{2,1}(R) \to \mathrm{SL}_2(R) \times R^\times$, and group section.
* `klingenCosetSetoid`, `KlingenCoset`, `sp4BottomRow`, `klingenCosetBottomRow`,
  `klingenCosetMulRight`: right cosets $P_{2,1}(\mathbb{Z}) \backslash \mathrm{Sp}_4(\mathbb{Z})$,
  injective bottom-row map, and right-multiplication permutation.
* `matRe`, `matIm`, `IsSiegelUpperHalf2`, `SiegelUpperHalf2`, `firstEntry`, `automorphyFactor`,
  `automorphyDet`, `sp4Act`: Siegel upper half-space $\mathbb{H}_2$ and symplectic action.

## Main results

* `sp4_block_identities`, `sp4_inv_blocks`, `sp4_mul_blocks`: block symplectic algebra.
* `klingenParabolic_entries`, `klingenLeviProj_comp_embed`, `klingenCosetSetoid_iff_bottomRow`,
  `klingenCosetBottomRow_injective`, `klingenCoset_eq_one_iff`: Klingen parabolic and coset
  structure.
* `posDef_fin2_iff`, `automorphyDet_ne_zero`, `sp4Act_im_eq`, `det_im_sp4Act`,
  `automorphyFactor_mul`, `automorphyDet_mul`, `sp4Act_mul`: Siegel action and cocycle identities.
* `klingenParabolic_det_and_firstEntry`: exact Klingen determinant identity
  $\det(C_p Z + D_p) = u(p)(c_1 z_1 + d_1)$ and $\mathrm{Im}((p \cdot Z)_{11}) =
  \mathrm{Im}(z_1) / |c_1 z_1 + d_1|^2$.

## References

* H. Klingen, *Über Eisensteinsche Reihen zur Siegelschen Modulgruppe*, Math. Ann. **168** (1967),
  157--170.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften
  **254**, Springer, Berlin, 1983.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Mathematics **1968**, Springer, Berlin, 2009.
-/

public section

noncomputable section

open Complex Matrix UpperHalfPlane
open Matrix.SpecialLinearGroup (mapGL)
open scoped BigOperators ComplexConjugate MatrixGroups

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenAnalyticBase

/-! ### 1. Symplectic Group $\mathrm{Sp}_4(R)$, Klingen Parabolic $P_{2,1}(R)$, and Levi Map -/

section KlingenParabolicGroup

/-- Genus-2 symplectic group $\mathrm{Sp}_4(R) = \mathrm{symplecticGroup}\ (\mathrm{Fin}\ 2)\ R$.
-/
abbrev Sp4 (R : Type*) [CommRing R] : Type _ :=
  Matrix.symplecticGroup (Fin 2) R

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Upper-left $2 \times 2$ block $A$ of $\gamma \in \mathrm{Sp}_4(R)$. -/
@[expose]
def sp4A (γ : Sp4 R) : Matrix (Fin 2) (Fin 2) R :=
  (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R).toBlocks₁₁

/-- Upper-right $2 \times 2$ block $B$ of $\gamma \in \mathrm{Sp}_4(R)$. -/
@[expose]
def sp4B (γ : Sp4 R) : Matrix (Fin 2) (Fin 2) R :=
  (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R).toBlocks₁₂

/-- Lower-left $2 \times 2$ block $C$ of $\gamma \in \mathrm{Sp}_4(R)$. -/
@[expose]
def sp4C (γ : Sp4 R) : Matrix (Fin 2) (Fin 2) R :=
  (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R).toBlocks₂₁

/-- Lower-right $2 \times 2$ block $D$ of $\gamma \in \mathrm{Sp}_4(R)$. -/
@[expose]
def sp4D (γ : Sp4 R) : Matrix (Fin 2) (Fin 2) R :=
  (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R).toBlocks₂₂

/-- Upper-left block of a `Matrix.fromBlocks` symplectic matrix. -/
theorem sp4A_fromBlocks (A B C D : Matrix (Fin 2) (Fin 2) R)
    (h : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin 2) R) :
    sp4A (⟨Matrix.fromBlocks A B C D, h⟩ : Sp4 R) = A := rfl

/-- Upper-right block of a `Matrix.fromBlocks` symplectic matrix. -/
theorem sp4B_fromBlocks (A B C D : Matrix (Fin 2) (Fin 2) R)
    (h : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin 2) R) :
    sp4B (⟨Matrix.fromBlocks A B C D, h⟩ : Sp4 R) = B := rfl

/-- Lower-left block of a `Matrix.fromBlocks` symplectic matrix. -/
theorem sp4C_fromBlocks (A B C D : Matrix (Fin 2) (Fin 2) R)
    (h : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin 2) R) :
    sp4C (⟨Matrix.fromBlocks A B C D, h⟩ : Sp4 R) = C := rfl

/-- Lower-right block of a `Matrix.fromBlocks` symplectic matrix. -/
theorem sp4D_fromBlocks (A B C D : Matrix (Fin 2) (Fin 2) R)
    (h : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin 2) R) :
    sp4D (⟨Matrix.fromBlocks A B C D, h⟩ : Sp4 R) = D := rfl

/-- Lower-left block of the standard symplectic form `Matrix.J (Fin 2) R` is the identity. -/
theorem sp4C_J (h : Matrix.J (Fin 2) R ∈ Matrix.symplecticGroup (Fin 2) R) :
    sp4C (⟨Matrix.J (Fin 2) R, h⟩ : Sp4 R) = 1 := by
  ext i j; simp [sp4C, Matrix.J]

/-- Block reconstruction of $\gamma \in \mathrm{Sp}_4(R)$ from `(sp4A, sp4B, sp4C, sp4D)`. -/
theorem sp4_fromBlocks_eq (γ : Sp4 R) :
    Matrix.fromBlocks (sp4A γ) (sp4B γ) (sp4C γ) (sp4D γ) =
      (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :=
  Matrix.fromBlocks_toBlocks _

/-- Fundamental symplectic block identities for $\gamma = \bigl(\begin{smallmatrix} A & B \\
C & D \end{smallmatrix}\bigr) \in \mathrm{Sp}_4(R)$. -/
theorem sp4_block_identities (γ : Sp4 R) :
    sp4A γ * (sp4B γ)ᵀ = sp4B γ * (sp4A γ)ᵀ ∧
    sp4C γ * (sp4D γ)ᵀ = sp4D γ * (sp4C γ)ᵀ ∧
    sp4A γ * (sp4D γ)ᵀ - sp4B γ * (sp4C γ)ᵀ = 1 ∧
    (sp4A γ)ᵀ * sp4C γ = (sp4C γ)ᵀ * sp4A γ ∧
    (sp4B γ)ᵀ * sp4D γ = (sp4D γ)ᵀ * sp4B γ ∧
    (sp4A γ)ᵀ * sp4D γ - (sp4C γ)ᵀ * sp4B γ = 1 := by
  have h1 : (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) *
      Matrix.J (Fin 2) R * (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)ᵀ =
      Matrix.J (Fin 2) R := SymplecticGroup.mem_iff.mp γ.2
  have h2 : (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)ᵀ *
      Matrix.J (Fin 2) R * (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) =
      Matrix.J (Fin 2) R := SymplecticGroup.mem_iff'.mp γ.2
  rw [← sp4_fromBlocks_eq γ, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at h1 h2
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    add_zero, zero_add] at h1 h2
  rw [Matrix.fromBlocks_inj] at h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1.1)).symm
  · exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1.2.2.2)).symm
  · have h12 := h1.2.1
    calc
      sp4A γ * (sp4D γ)ᵀ - sp4B γ * (sp4C γ)ᵀ =
          -(sp4B γ * (sp4C γ)ᵀ + -(sp4A γ * (sp4D γ)ᵀ)) := by abel
      _ = -(-1) := by rw [h12]
      _ = 1 := neg_neg 1
  · exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h2.1)).symm
  · exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h2.2.2.2)).symm
  · have h22 := h2.2.1
    calc
      (sp4A γ)ᵀ * sp4D γ - (sp4C γ)ᵀ * sp4B γ =
          -((sp4C γ)ᵀ * sp4B γ + -((sp4A γ)ᵀ * sp4D γ)) := by abel
      _ = -(-1) := by rw [h22]
      _ = 1 := neg_neg 1

/-- Explicit block decomposition of the inverse $\gamma^{-1} \in \mathrm{Sp}_4(R)$:
$\bigl(\begin{smallmatrix} D^\mathsf{T} & -B^\mathsf{T} \\ -C^\mathsf{T} & A^\mathsf{T}
\end{smallmatrix}\bigr)$. -/
theorem sp4_inv_blocks (γ : Sp4 R) :
    sp4A γ⁻¹ = (sp4D γ)ᵀ ∧ sp4B γ⁻¹ = -(sp4B γ)ᵀ ∧
    sp4C γ⁻¹ = -(sp4C γ)ᵀ ∧ sp4D γ⁻¹ = (sp4A γ)ᵀ := by
  have hinv : ((γ⁻¹ : Sp4 R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) =
      (-Matrix.J (Fin 2) R) * (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)ᵀ *
        Matrix.J (Fin 2) R := SymplecticGroup.coe_inv γ
  rw [← sp4_fromBlocks_eq γ⁻¹, ← sp4_fromBlocks_eq γ, Matrix.J, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hinv
  simp only [neg_zero, neg_neg, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add] at hinv
  exact ⟨(Matrix.fromBlocks_inj.mp hinv).1, (Matrix.fromBlocks_inj.mp hinv).2.1,
    (Matrix.fromBlocks_inj.mp hinv).2.2.1, (Matrix.fromBlocks_inj.mp hinv).2.2.2⟩

/-- Block formulas for multiplication in $\mathrm{Sp}_4(R)$. -/
theorem sp4_mul_blocks (γ₁ γ₂ : Sp4 R) :
    sp4A (γ₁ * γ₂) = sp4A γ₁ * sp4A γ₂ + sp4B γ₁ * sp4C γ₂ ∧
    sp4B (γ₁ * γ₂) = sp4A γ₁ * sp4B γ₂ + sp4B γ₁ * sp4D γ₂ ∧
    sp4C (γ₁ * γ₂) = sp4C γ₁ * sp4A γ₂ + sp4D γ₁ * sp4C γ₂ ∧
    sp4D (γ₁ * γ₂) = sp4C γ₁ * sp4B γ₂ + sp4D γ₁ * sp4D γ₂ := by
  have hmul : Matrix.fromBlocks (sp4A (γ₁ * γ₂)) (sp4B (γ₁ * γ₂))
      (sp4C (γ₁ * γ₂)) (sp4D (γ₁ * γ₂)) =
      Matrix.fromBlocks (sp4A γ₁) (sp4B γ₁) (sp4C γ₁) (sp4D γ₁) *
      Matrix.fromBlocks (sp4A γ₂) (sp4B γ₂) (sp4C γ₂) (sp4D γ₂) := by
    rw [sp4_fromBlocks_eq, sp4_fromBlocks_eq, sp4_fromBlocks_eq]
    rfl
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hmul
  exact ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2⟩

/-- Functorial group homomorphism $\mathrm{Sp}_4(R) \to \mathrm{Sp}_4(S)$ induced by a ring
homomorphism $f : R \to+* S$. -/
@[expose]
def sp4Map (f : R →+* S) : Sp4 R →* Sp4 S where
  toFun γ := ⟨(γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R).map f,
    SymplecticGroup.map_mem γ.2 f⟩
  map_one' := Subtype.ext (by simp)
  map_mul' γ₁ γ₂ := Subtype.ext (f.mapMatrix.map_mul γ₁.1 γ₂.1)

/-- Canonical inclusion $\mathrm{Sp}_4(\mathbb{Z}) \to \mathrm{Sp}_4(\mathbb{R})$. -/
@[expose]
def sp4IntToReal : Sp4 ℤ →* Sp4 ℝ :=
  sp4Map (Int.castRingHom ℝ)

/-- Semantic expansion of `sp4IntToReal` as `sp4Map (Int.castRingHom ℝ)`. -/
theorem sp4IntToReal_eq (γ : Sp4 ℤ) :
    sp4IntToReal γ = sp4Map (Int.castRingHom ℝ) γ :=
  rfl

@[simp]
theorem sp4A_sp4Map (f : R →+* S) (γ : Sp4 R) : sp4A (sp4Map f γ) = (sp4A γ).map f := rfl

@[simp]
theorem sp4B_sp4Map (f : R →+* S) (γ : Sp4 R) : sp4B (sp4Map f γ) = (sp4B γ).map f := rfl

@[simp]
theorem sp4C_sp4Map (f : R →+* S) (γ : Sp4 R) : sp4C (sp4Map f γ) = (sp4C γ).map f := rfl

@[simp]
theorem sp4D_sp4Map (f : R →+* S) (γ : Sp4 R) : sp4D (sp4Map f γ) = (sp4D γ).map f := rfl

/-- Symplectic consequences of the Klingen bottom-row zero condition
$c_{21} = c_{22} = d_{21} = 0$: automatically forces $a_{22} d_{22} = 1$, $a_{12} = c_{12} = 0$,
and $a_{11} d_{11} - b_{11} c_{11} = 1$. -/
theorem klingenParabolic_entries {γ : Sp4 R}
    (hc10 : sp4C γ 1 0 = 0) (hc11 : sp4C γ 1 1 = 0) (hd10 : sp4D γ 1 0 = 0) :
    sp4A γ 1 1 * sp4D γ 1 1 = 1 ∧
    sp4A γ 0 1 = 0 ∧
    sp4C γ 0 1 = 0 ∧
    sp4A γ 0 0 * sp4D γ 0 0 - sp4B γ 0 0 * sp4C γ 0 0 = 1 := by
  obtain ⟨_, hCD, hADBC, _, _, _⟩ := sp4_block_identities γ
  have h11 := congrFun (congrFun hADBC 1) 1
  have h01 := congrFun (congrFun hADBC 0) 1
  have h00 := congrFun (congrFun hADBC 0) 0
  have hCD01 := congrFun (congrFun hCD 0) 1
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    Fin.sum_univ_two, hc10, hc11, hd10, mul_zero, add_zero, zero_add, sub_zero,
    ↓reduceIte] at h11 h01 h00 hCD01
  have hu : sp4A γ 1 1 * sp4D γ 1 1 = 1 := h11
  have ha01 : sp4A γ 0 1 = 0 := by
    have hmul : sp4A γ 0 1 * sp4D γ 1 1 = 0 := by simpa using h01
    calc
      sp4A γ 0 1 = sp4A γ 0 1 * (sp4D γ 1 1 * sp4A γ 1 1) := by
        rw [mul_comm (sp4D γ 1 1), hu, mul_one]
      _ = (sp4A γ 0 1 * sp4D γ 1 1) * sp4A γ 1 1 := by ring
      _ = 0 := by rw [hmul, zero_mul]
  have hc01 : sp4C γ 0 1 = 0 := by
    have hmul : sp4C γ 0 1 * sp4D γ 1 1 = 0 := hCD01
    calc
      sp4C γ 0 1 = sp4C γ 0 1 * (sp4D γ 1 1 * sp4A γ 1 1) := by
        rw [mul_comm (sp4D γ 1 1), hu, mul_one]
      _ = (sp4C γ 0 1 * sp4D γ 1 1) * sp4A γ 1 1 := by ring
      _ = 0 := by rw [hmul, zero_mul]
  have hdet : sp4A γ 0 0 * sp4D γ 0 0 - sp4B γ 0 0 * sp4C γ 0 0 = 1 := by
    simp only [ha01, hc01, zero_mul, mul_zero, add_zero] at h00
    exact h00
  exact ⟨hu, ha01, hc01, hdet⟩

end KlingenParabolicGroup

section KlingenParabolicExplicitRing

/-- The Klingen parabolic subgroup $P_{2,1}(R) \le \mathrm{Sp}_4(R)$, consisting of symplectic
matrices whose fourth row has $c_{21} = c_{22} = d_{21} = 0$ (equivalently, stabilizing the
isotropic line $R e_2$). -/
@[expose]
def klingenParabolic (R : Type*) [CommRing R] : Subgroup (Sp4 R) where
  carrier := { γ | sp4C γ 1 0 = 0 ∧ sp4C γ 1 1 = 0 ∧ sp4D γ 1 0 = 0 }
  one_mem' := by
    change sp4C (1 : Sp4 R) 1 0 = 0 ∧ sp4C (1 : Sp4 R) 1 1 = 0 ∧ sp4D (1 : Sp4 R) 1 0 = 0
    simp [sp4C, sp4D, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  mul_mem' {a b} ha hb := by
    obtain ⟨_, _, hCmul, hDmul⟩ := sp4_mul_blocks a b
    refine ⟨?_, ?_, ?_⟩
    · rw [hCmul]; simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1]
    · rw [hCmul]; simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.2.1]
    · rw [hDmul]; simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.2.2]
  inv_mem' {a} ha := by
    obtain ⟨_, ha01, hc01, _⟩ := klingenParabolic_entries ha.1 ha.2.1 ha.2.2
    obtain ⟨_, _, hCinv, hDinv⟩ := sp4_inv_blocks a
    refine ⟨?_, ?_, ?_⟩
    · rw [hCinv]; simp [hc01]
    · rw [hCinv]; simp [ha.2.1]
    · rw [hDinv]; simp [ha01]

/-- Surjective Levi group homomorphism $\pi_L : P_{2,1}(R) \to \mathrm{SL}_2(R) \times R^\times$
sending $p$ to $\bigl(\bigl(\begin{smallmatrix} a_{11} & b_{11} \\ c_{11} & d_{11}
\end{smallmatrix}\bigr), d_{22}\bigr)$. -/
@[expose]
def klingenLeviProj (R : Type*) [CommRing R] :
    klingenParabolic R →* Matrix.SpecialLinearGroup (Fin 2) R × Rˣ where
  toFun p :=
    let h := klingenParabolic_entries p.2.1 p.2.2.1 p.2.2.2
    (⟨!![sp4A p.1 0 0, sp4B p.1 0 0; sp4C p.1 0 0, sp4D p.1 0 0], by
        rw [Matrix.det_fin_two_of]; exact h.2.2.2⟩,
     ⟨sp4D p.1 1 1, sp4A p.1 1 1, by rw [mul_comm]; exact h.1, h.1⟩)
  map_one' := by
    ext i j
    · fin_cases i <;> fin_cases j <;> simp [sp4A, sp4B, sp4C, sp4D,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    · simp [sp4D, Matrix.toBlocks₂₂]
  map_mul' p q := by
    obtain ⟨_, hp_a01, hp_c01, _⟩ := klingenParabolic_entries p.2.1 p.2.2.1 p.2.2.2
    obtain ⟨hAmul, hBmul, hCmul, hDmul⟩ := sp4_mul_blocks p.1 q.1
    apply Prod.ext
    · ext i j
      change (!![sp4A (p.1 * q.1) 0 0, sp4B (p.1 * q.1) 0 0;
          sp4C (p.1 * q.1) 0 0, sp4D (p.1 * q.1) 0 0] : Matrix (Fin 2) (Fin 2) R) i j =
        (!![sp4A p.1 0 0, sp4B p.1 0 0; sp4C p.1 0 0, sp4D p.1 0 0] *
          !![sp4A q.1 0 0, sp4B q.1 0 0; sp4C q.1 0 0, sp4D q.1 0 0] :
            Matrix (Fin 2) (Fin 2) R) i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hAmul, hBmul, hCmul, hDmul,
          hp_a01, hp_c01, q.2.1, q.2.2.2]
    · apply Units.ext
      change sp4D (p.1 * q.1) 1 1 = sp4D p.1 1 1 * sp4D q.1 1 1
      rw [hDmul]
      simp [Matrix.mul_apply, Fin.sum_univ_two, p.2.1, p.2.2.1, p.2.2.2]

/-- Matrix projection of the $\mathrm{SL}_2(R)$ component of `klingenLeviProj`. -/
theorem klingenLeviProj_fst_matrix (R : Type*) [CommRing R] (p : klingenParabolic R) :
    (klingenLeviProj R p).1.1 =
      !![sp4A p.1 0 0, sp4B p.1 0 0; sp4C p.1 0 0, sp4D p.1 0 0] :=
  rfl

/-- Scalar unit projection of the $R^\times$ component of `klingenLeviProj`. -/
theorem klingenLeviProj_snd_coe (R : Type*) [CommRing R] (p : klingenParabolic R) :
    ((klingenLeviProj R p).2 : R) = sp4D p.1 1 1 :=
  rfl

/-- Canonical Levi embedding $\iota_L : \mathrm{SL}_2(R) \times R^\times \to P_{2,1}(R)$ giving a
group-homomorphism section of `klingenLeviProj R`. -/
@[expose]
def klingenLeviEmbed (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R × Rˣ →* klingenParabolic R where
  toFun gu :=
    let g := gu.1.1
    let u := gu.2
    let A : Matrix (Fin 2) (Fin 2) R := !![g 0 0, 0; 0, (u⁻¹ : Rˣ)]
    let B : Matrix (Fin 2) (Fin 2) R := !![g 0 1, 0; 0, 0]
    let C : Matrix (Fin 2) (Fin 2) R := !![g 1 0, 0; 0, 0]
    let D : Matrix (Fin 2) (Fin 2) R := !![g 1 1, 0; 0, (u : R)]
    ⟨⟨Matrix.fromBlocks A B C D, by
      rw [SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
        add_zero, zero_add]
      have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h := gu.1.2
        rwa [Matrix.det_fin_two] at h
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_two, A, B, C, D, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.zero_ne_one, Fin.zero_ne_one.symm, ↓reduceIte, Units.mul_inv, Units.inv_mul];
         first | ring1 | linear_combination hdet | linear_combination -hdet)⟩,
      by simp [klingenParabolic, sp4C, sp4D, C, D]⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    change Matrix.fromBlocks _ _ _ _ = (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  map_mul' gu₁ gu₂ := by
    apply Subtype.ext; apply Subtype.ext
    change Matrix.fromBlocks _ _ _ _ = Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

end KlingenParabolicExplicitRing

section KlingenCosetSpace

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Surjectivity section identity: `klingenLeviProj R (klingenLeviEmbed R gu) = gu`. -/
theorem klingenLeviProj_comp_embed (gu : Matrix.SpecialLinearGroup (Fin 2) R × Rˣ) :
    klingenLeviProj R (klingenLeviEmbed R gu) = gu := by
  apply Prod.ext
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [klingenLeviProj, klingenLeviEmbed, sp4A, sp4B, sp4C, sp4D]
  · apply Units.ext
    simp [klingenLeviProj, klingenLeviEmbed, sp4D]

/-- Compatibility of `sp4Map` with `klingenParabolic`. -/
theorem sp4Map_mem_klingenParabolic (f : R →+* S) {p : Sp4 R} (hp : p ∈ klingenParabolic R) :
    sp4Map f p ∈ klingenParabolic S := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sp4C_sp4Map, hp.1]
  · simp [sp4C_sp4Map, hp.2.1]
  · simp [sp4D_sp4Map, hp.2.2]

/-- Fourth row `(c₂₀, c₂₁, d₂₀, d₂₁)` of a symplectic matrix $\gamma \in \mathrm{Sp}_4(R)$. -/
@[expose]
def sp4BottomRow (γ : Sp4 R) : Fin 4 → R :=
  ![sp4C γ 1 0, sp4C γ 1 1, sp4D γ 1 0, sp4D γ 1 1]

/-- Coordinate formula for `sp4BottomRow`. -/
theorem sp4BottomRow_eq (γ : Sp4 R) :
    sp4BottomRow γ = ![sp4C γ 1 0, sp4C γ 1 1, sp4D γ 1 0, sp4D γ 1 1] :=
  rfl

/-- The fourth row of any $\gamma \in \mathrm{Sp}_4(R)$ is nonzero over any nontrivial ring. -/
theorem sp4BottomRow_ne_zero [Nontrivial R] (γ : Sp4 R) : sp4BottomRow γ ≠ 0 := by
  intro h0
  have hc10 : sp4C γ 1 0 = 0 := congrFun h0 0
  have hc11 : sp4C γ 1 1 = 0 := congrFun h0 1
  have hd10 : sp4D γ 1 0 = 0 := congrFun h0 2
  have hd11 : sp4D γ 1 1 = 0 := congrFun h0 3
  have h1 := (klingenParabolic_entries hc10 hc11 hd10).1
  rw [hd11, mul_zero] at h1
  exact zero_ne_one h1

/-- Right-coset equivalence relation on $\mathrm{Sp}_4(\mathbb{Z})$ modulo $P_{2,1}(\mathbb{Z})$:
$\gamma_1 \sim \gamma_2 \iff \gamma_2 \gamma_1^{-1} \in P_{2,1}(\mathbb{Z})$. -/
@[expose]
def klingenCosetSetoid : Setoid (Sp4 ℤ) where
  r γ₁ γ₂ := γ₂ * γ₁⁻¹ ∈ klingenParabolic ℤ
  iseqv :=
    { refl := fun γ ↦ by rw [mul_inv_cancel]; exact (klingenParabolic ℤ).one_mem
      symm := fun {γ₁ γ₂} h ↦ by
        have hinv := (klingenParabolic ℤ).inv_mem h
        simpa [_root_.mul_inv_rev] using hinv
      trans := fun {γ₁ γ₂ γ₃} h12 h23 ↦ by
        have hmul := (klingenParabolic ℤ).mul_mem h23 h12
        simpa [mul_assoc] using hmul }

/-- Right-coset space $P_{2,1}(\mathbb{Z}) \backslash \mathrm{Sp}_4(\mathbb{Z})$. -/
abbrev KlingenCoset : Type :=
  Quotient klingenCosetSetoid

/-- Exact bottom-row characterization of Klingen right cosets:
$\gamma_2 \gamma_1^{-1} \in P_{2,1}(\mathbb{Z})$ iff their fourth rows agree up to sign $\pm 1$. -/
theorem klingenCosetSetoid_iff_bottomRow (γ₁ γ₂ : Sp4 ℤ) :
    klingenCosetSetoid.r γ₁ γ₂ ↔
      sp4BottomRow γ₂ = sp4BottomRow γ₁ ∨ sp4BottomRow γ₂ = -sp4BottomRow γ₁ := by
  constructor
  · intro hp
    set p : Sp4 ℤ := γ₂ * γ₁⁻¹
    have hγ₂ : γ₂ = p * γ₁ := by simp [p, mul_assoc]
    have hu : sp4A p 1 1 * sp4D p 1 1 = 1 :=
      (klingenParabolic_entries hp.1 hp.2.1 hp.2.2).1
    have hunit : IsUnit (sp4D p 1 1) := isUnit_iff_exists_inv'.mpr ⟨sp4A p 1 1, hu⟩
    have hsign : sp4D p 1 1 = 1 ∨ sp4D p 1 1 = -1 := Int.isUnit_iff.mp hunit
    obtain ⟨_, _, hCmul, hDmul⟩ := sp4_mul_blocks p γ₁
    have hp1 : sp4C p 1 0 = 0 := hp.1
    have hp2 : sp4C p 1 1 = 0 := hp.2.1
    have hp3 : sp4D p 1 0 = 0 := hp.2.2
    have hrow : ∀ i : Fin 4, sp4BottomRow γ₂ i = sp4D p 1 1 * sp4BottomRow γ₁ i := by
      intro i
      rw [hγ₂]
      fin_cases i
      · simp [sp4BottomRow, hCmul, Matrix.mul_apply, Fin.sum_univ_two, hp1, hp2, hp3]
      · simp [sp4BottomRow, hCmul, Matrix.mul_apply, Fin.sum_univ_two, hp1, hp2, hp3]
      · simp [sp4BottomRow, hDmul, Matrix.mul_apply, Fin.sum_univ_two, hp1, hp2, hp3]
      · simp [sp4BottomRow, hDmul, Matrix.mul_apply, Fin.sum_univ_two, hp1, hp2, hp3]
    rcases hsign with h1 | hm1
    · left; ext i; rw [hrow i, h1, one_mul]
    · right; ext i; rw [hrow i, hm1, neg_one_mul]; rfl
  · intro hpm
    have hex : ∃ u : ℤ, sp4BottomRow γ₂ = u • sp4BottomRow γ₁ := by
      rcases hpm with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
    obtain ⟨u, hu⟩ := hex
    have hc10 : sp4C γ₂ 1 0 = u * sp4C γ₁ 1 0 := by simpa [sp4BottomRow] using congrFun hu 0
    have hc11 : sp4C γ₂ 1 1 = u * sp4C γ₁ 1 1 := by simpa [sp4BottomRow] using congrFun hu 1
    have hd10 : sp4D γ₂ 1 0 = u * sp4D γ₁ 1 0 := by simpa [sp4BottomRow] using congrFun hu 2
    have hd11 : sp4D γ₂ 1 1 = u * sp4D γ₁ 1 1 := by simpa [sp4BottomRow] using congrFun hu 3
    obtain ⟨_, hCD₁, hADBC₁, _, _, _⟩ := sp4_block_identities γ₁
    obtain ⟨hAinv, hBinv, hCinv, hDinv⟩ := sp4_inv_blocks γ₁
    obtain ⟨_, _, hCmul, hDmul⟩ := sp4_mul_blocks γ₂ γ₁⁻¹
    have hCD10 : sp4C γ₁ 1 0 * sp4D γ₁ 0 0 + sp4C γ₁ 1 1 * sp4D γ₁ 0 1 -
        (sp4D γ₁ 1 0 * sp4C γ₁ 0 0 + sp4D γ₁ 1 1 * sp4C γ₁ 0 1) = 0 := by
      have h := congrFun (congrFun hCD₁ 1) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h
      linarith
    have hCD11 : sp4C γ₁ 1 0 * sp4D γ₁ 1 0 + sp4C γ₁ 1 1 * sp4D γ₁ 1 1 -
        (sp4D γ₁ 1 0 * sp4C γ₁ 1 0 + sp4D γ₁ 1 1 * sp4C γ₁ 1 1) = 0 := by ring
    have hAD01 : sp4A γ₁ 0 0 * sp4D γ₁ 1 0 + sp4A γ₁ 0 1 * sp4D γ₁ 1 1 -
        (sp4B γ₁ 0 0 * sp4C γ₁ 1 0 + sp4B γ₁ 0 1 * sp4C γ₁ 1 1) = 0 := by
      have h := congrFun (congrFun hADBC₁ 0) 1
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_two] at h
      have hne : (0 : Fin 2) ≠ 1 := by decide
      rw [ite_eq_right hne] at h
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hCmul, hAinv, hCinv]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Fin.sum_univ_two, hc10, hc11, hd10, hd11]
      linear_combination u * hCD10
    · rw [hCmul, hAinv, hCinv]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Fin.sum_univ_two, hc10, hc11, hd10, hd11]
      linear_combination u * hCD11
    · rw [hDmul, hBinv, hDinv]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Fin.sum_univ_two, hc10, hc11, hd10, hd11]
      linear_combination u * hAD01

private def firstNonzeroPos (v : Fin 4 → ℤ) : Prop :=
  0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ 0 < v 2) ∨
    (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ 0 < v 3)

private instance instDecidableFirstNonzeroPos (v : Fin 4 → ℤ) : Decidable (firstNonzeroPos v) := by
  unfold firstNonzeroPos
  infer_instance

private def canonSignVec (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  if firstNonzeroPos v then v else -v

private lemma canonSignVec_neg (v : Fin 4 → ℤ) : canonSignVec (-v) = canonSignVec v := by
  by_cases hv : v = 0
  · subst hv; simp [canonSignVec]
  · have hcases : firstNonzeroPos v ↔ ¬ firstNonzeroPos (-v) := by
      simp only [firstNonzeroPos, Pi.neg_apply]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv
        ext i
        fin_cases i
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2.1
        · exact hall.2.2.2
      omega
    unfold canonSignVec
    by_cases h1 : firstNonzeroPos v
    · have h2 : ¬ firstNonzeroPos (-v) := hcases.mp h1
      simp [h1, h2]
    · have h2 : firstNonzeroPos (-v) := by
        by_contra h2'
        exact h1 (hcases.mpr h2')
      simp [h1, h2]

private lemma canonSignVec_eq_self_or_neg (v : Fin 4 → ℤ) :
    canonSignVec v = v ∨ canonSignVec v = -v := by
  unfold canonSignVec; split_ifs <;> simp

/-- Canonical sign-normalized fourth row $P_{2,1}(\mathbb{Z}) \backslash \mathrm{Sp}_4(\mathbb{Z})
\hookrightarrow \mathbb{Z}^4 \setminus \{0\}$. -/
def klingenCosetBottomRow : KlingenCoset → Fin 4 → ℤ :=
  Quotient.lift (fun γ ↦ canonSignVec (sp4BottomRow γ)) fun γ₁ γ₂ h ↦ by
    rcases (klingenCosetSetoid_iff_bottomRow γ₁ γ₂).mp h with heq | hneg
    · rw [heq]
    · rw [hneg, canonSignVec_neg]

/-- Sign-normalized bottom row agrees with `sp4BottomRow γ` up to sign $\pm 1$. -/
theorem klingenCosetBottomRow_eq_self_or_neg (γ : Sp4 ℤ) :
    klingenCosetBottomRow (Quotient.mk klingenCosetSetoid γ) = sp4BottomRow γ ∨
      klingenCosetBottomRow (Quotient.mk klingenCosetSetoid γ) = -sp4BottomRow γ :=
  canonSignVec_eq_self_or_neg (sp4BottomRow γ)

/-- Injectivity of `klingenCosetBottomRow` on Klingen right cosets. -/
theorem klingenCosetBottomRow_injective : Function.Injective klingenCosetBottomRow := by
  intro c₁ c₂ heq
  induction c₁ using Quotient.inductionOn with
  | h γ₁ =>
    induction c₂ using Quotient.inductionOn with
    | h γ₂ =>
      apply Quotient.sound
      change klingenCosetSetoid.r γ₁ γ₂
      rw [klingenCosetSetoid_iff_bottomRow]
      change canonSignVec (sp4BottomRow γ₁) = canonSignVec (sp4BottomRow γ₂) at heq
      rcases canonSignVec_eq_self_or_neg (sp4BottomRow γ₁) with h1 | h1 <;>
        rcases canonSignVec_eq_self_or_neg (sp4BottomRow γ₂) with h2 | h2
      · left; rw [← h2, ← heq, h1]
      · right; rw [← neg_neg (sp4BottomRow γ₂), ← h2, ← heq, h1]
      · right; rw [← h2, ← heq, h1]
      · left; exact neg_injective (h2.symm.trans (heq.symm.trans h1))

/-- Every Klingen coset maps to a nonzero integer 4-tuple under `klingenCosetBottomRow`. -/
theorem klingenCosetBottomRow_ne_zero (c : KlingenCoset) : klingenCosetBottomRow c ≠ 0 := by
  induction c using Quotient.inductionOn with
  | h γ =>
    change canonSignVec (sp4BottomRow γ) ≠ 0
    rcases canonSignVec_eq_self_or_neg (sp4BottomRow γ) with h | h <;> rw [h]
    · exact sp4BottomRow_ne_zero γ
    · exact neg_ne_zero.mpr (sp4BottomRow_ne_zero γ)

/-- Trivial-coset characterization: $c = \llbracket 1 \rrbracket$ iff its first three bottom-row
coordinates vanish. -/
theorem klingenCoset_eq_one_iff (γ : Sp4 ℤ) :
    (Quotient.mk klingenCosetSetoid γ : KlingenCoset) = Quotient.mk klingenCosetSetoid 1 ↔
      sp4C γ 1 0 = 0 ∧ sp4C γ 1 1 = 0 ∧ sp4D γ 1 0 = 0 := by
  rw [Quotient.eq]
  change (1 : Sp4 ℤ) * γ⁻¹ ∈ klingenParabolic ℤ ↔ γ ∈ klingenParabolic ℤ
  rw [one_mul, Subgroup.inv_mem_iff]

/-- Right-multiplication bijection on $P_{2,1}(\mathbb{Z}) \backslash \mathrm{Sp}_4(\mathbb{Z})$
induced by $\sigma \in \mathrm{Sp}_4(\mathbb{Z})$. -/
@[expose]
def klingenCosetMulRight (σ : Sp4 ℤ) : Equiv.Perm KlingenCoset where
  toFun := Quotient.map' (fun γ ↦ γ * σ) fun γ₁ γ₂ h ↦ by
    change γ₂ * γ₁⁻¹ ∈ klingenParabolic ℤ at h
    change (γ₂ * σ) * (γ₁ * σ)⁻¹ ∈ klingenParabolic ℤ
    simpa [_root_.mul_inv_rev, mul_assoc] using h
  invFun := Quotient.map' (fun γ ↦ γ * σ⁻¹) fun γ₁ γ₂ h ↦ by
    change γ₂ * γ₁⁻¹ ∈ klingenParabolic ℤ at h
    change (γ₂ * σ⁻¹) * (γ₁ * σ⁻¹)⁻¹ ∈ klingenParabolic ℤ
    simpa [_root_.mul_inv_rev, mul_assoc] using h
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h γ =>
      change Quotient.mk klingenCosetSetoid (γ * σ * σ⁻¹) = Quotient.mk klingenCosetSetoid γ
      simp [mul_assoc]
  right_inv c := by
    induction c using Quotient.inductionOn with
    | h γ =>
      change Quotient.mk klingenCosetSetoid (γ * σ⁻¹ * σ) = Quotient.mk klingenCosetSetoid γ
      simp [mul_assoc]

end KlingenCosetSpace

/-! ### 2. Siegel Upper Half-Space $\mathbb{H}_2$, Symplectic Action, and Klingen Determinant -/

section SiegelUpperHalf2Action

/-- Real part of a $2 \times 2$ complex matrix. -/
@[expose]
def matRe (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Z.map Complex.re

/-- Entrywise real-part formula `matRe Z i j = (Z i j).re`. -/
theorem matRe_apply (Z : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    matRe Z i j = (Z i j).re :=
  rfl

/-- Imaginary part of a $2 \times 2$ complex matrix. -/
@[expose]
def matIm (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Z.map Complex.im

/-- Entrywise imaginary-part formula `matIm Z i j = (Z i j).im`. -/
theorem matIm_apply (Z : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    matIm Z i j = (Z i j).im :=
  rfl

private lemma isHermitian_of_transpose_eq {Y : Matrix (Fin 2) (Fin 2) ℝ} (hsym : Yᵀ = Y) :
    Y.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  exact congrFun (congrFun hsym i) j

private lemma matIm_transpose_eq {Z : Matrix (Fin 2) (Fin 2) ℂ} (hsym : Zᵀ = Z) :
    (matIm Z)ᵀ = matIm Z := by
  ext i j
  simp only [matIm, Matrix.transpose_apply, Matrix.map_apply]
  exact congrArg Complex.im (congrFun (congrFun hsym i) j)

/-- Explicit Sylvester criterion for $2 \times 2$ real symmetric positive-definite matrices. -/
theorem posDef_fin2_iff {Y : Matrix (Fin 2) (Fin 2) ℝ} (hsym : Yᵀ = Y) :
    Y.PosDef ↔ 0 < Y 0 0 ∧ 0 < Y.det := by
  have h10 : Y 1 0 = Y 0 1 := by simpa using congrFun (congrFun hsym 0) 1
  have hHerm : Y.IsHermitian := isHermitian_of_transpose_eq hsym
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have h00 : 0 < Y 0 0 := by
      have hv := hpos (x := ![1, 0]) (by intro h; have := congrFun h 0; norm_num at this)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hv
    have hdet : 0 < Y.det := by
      have hv := hpos (x := ![-Y 0 1, Y 0 0]) (by
        intro h; have := congrFun h 1; simp at this; linarith)
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_trivial, h10] at hv
      rw [Matrix.det_fin_two, h10]
      nlinarith
    exact ⟨h00, hdet⟩
  · rintro ⟨h00, hdet⟩
    refine ⟨hHerm, fun v hv ↦ ?_⟩
    rw [Matrix.det_fin_two, h10] at hdet
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, h10]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2]
    have hident :
        Y 0 0 * (v 0 * (Y 0 0 * v 0 + Y 0 1 * v 1) + v 1 * (Y 0 1 * v 0 + Y 1 1 * v 1)) =
          (Y 0 0 * v 0 + Y 0 1 * v 1) ^ 2 + (Y 0 0 * Y 1 1 - Y 0 1 * Y 0 1) * v 1 ^ 2 := by ring
    have hprod_pos : 0 < Y 0 0 *
        (v 0 * (Y 0 0 * v 0 + Y 0 1 * v 1) + v 1 * (Y 0 1 * v 0 + Y 1 1 * v 1)) := by
      rw [hident]
      rcases eq_or_ne (v 1) 0 with hv1 | hv1
      · have hv0 : v 0 ≠ 0 := hne.resolve_right (not_not.mpr hv1)
        have hsq : 0 < (Y 0 0 * v 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt h00) hv0)
        simpa [hv1] using hsq
      · have h2 : 0 < (Y 0 0 * Y 1 1 - Y 0 1 * Y 0 1) * v 1 ^ 2 := by positivity
        nlinarith [sq_nonneg (Y 0 0 * v 0 + Y 0 1 * v 1)]
    nlinarith

/-- Predicate characterizing matrices in the genus-2 Siegel upper half-space $\mathbb{H}_2$:
complex symmetric with positive-definite imaginary part. -/
@[expose]
def IsSiegelUpperHalf2 (Z : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Zᵀ = Z ∧ (matIm Z).PosDef

/-- The genus-2 Siegel upper half-space $\mathbb{H}_2$. -/
abbrev SiegelUpperHalf2 : Type :=
  { Z : Matrix (Fin 2) (Fin 2) ℂ // IsSiegelUpperHalf2 Z }

/-- Upper-left entry $z_1 = Z_{11} \in \mathbb{H}$ of $Z \in \mathbb{H}_2$. -/
def firstEntry (Z : SiegelUpperHalf2) : ℍ :=
  ⟨Z.1 0 0, ((posDef_fin2_iff (matIm_transpose_eq Z.2.1)).mp Z.2.2).1⟩

/-- Coercion of `firstEntry Z` to `ℂ` equals `Z.1 0 0`. -/
@[simp]
theorem firstEntry_coe (Z : SiegelUpperHalf2) : ((firstEntry Z : ℍ) : ℂ) = Z.1 0 0 := by rfl

/-- Positivity of $\det(\mathrm{Im} Z)$ for every $Z \in \mathbb{H}_2$. -/
theorem det_matIm_pos (Z : SiegelUpperHalf2) : 0 < (matIm Z.1).det :=
  ((posDef_fin2_iff (matIm_transpose_eq Z.2.1)).mp Z.2.2).2

/-- Decomposition $Z - Z^{\mathsf{H}} = 2 i\,\mathrm{Im}(Z)$ for $Z \in \mathbb{H}_2$. -/
theorem siegel_sub_conjTranspose (Z : SiegelUpperHalf2) :
    Z.1 - Z.1ᴴ = (2 * Complex.I) • (matIm Z.1).map Complex.ofRealHom := by
  ext i j
  have hsym : Z.1 j i = Z.1 i j := by simpa using congrFun (congrFun Z.2.1 i) j
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, hsym, Matrix.smul_apply,
    Matrix.map_apply, matIm, Complex.ofRealHom_eq_coe, smul_eq_mul]
  rw [Complex.star_def, Complex.sub_conj]
  push_cast
  ring

/-- Automorphy factor $C Z + D \in M_2(\mathbb{C})$ for $\gamma \in \mathrm{Sp}_4(\mathbb{R})$ and
$Z \in \mathbb{H}_2$. -/
@[expose]
def automorphyFactor (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (sp4C γ).map Complex.ofRealHom * Z.1 + (sp4D γ).map Complex.ofRealHom

/-- Semantic formula for `automorphyFactor`. -/
theorem automorphyFactor_eq (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    automorphyFactor γ Z =
      (sp4C γ).map Complex.ofRealHom * Z.1 + (sp4D γ).map Complex.ofRealHom :=
  rfl

/-- Automorphy determinant $\det(C Z + D) \in \mathbb{C}$. -/
@[expose]
def automorphyDet (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) : ℂ :=
  (automorphyFactor γ Z).det

/-- Semantic formula for `automorphyDet`. -/
theorem automorphyDet_eq (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    automorphyDet γ Z = (automorphyFactor γ Z).det :=
  rfl

private lemma map_ofRealHom_mul (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    (X * Y).map Complex.ofRealHom = X.map Complex.ofRealHom * Y.map Complex.ofRealHom :=
  (Complex.ofRealHom.mapMatrix (m := Fin 2)).map_mul X Y

private lemma map_ofRealHom_add (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    (X + Y).map Complex.ofRealHom = X.map Complex.ofRealHom + Y.map Complex.ofRealHom :=
  (Complex.ofRealHom.mapMatrix (m := Fin 2)).map_add X Y

private lemma map_ofRealHom_sub (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    (X - Y).map Complex.ofRealHom = X.map Complex.ofRealHom - Y.map Complex.ofRealHom :=
  (Complex.ofRealHom.mapMatrix (m := Fin 2)).map_sub X Y

private lemma map_ofRealHom_one :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom = 1 :=
  (Complex.ofRealHom.mapMatrix (m := Fin 2)).map_one

private lemma map_ofRealHom_det (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (X.map Complex.ofRealHom).det = (X.det : ℂ) := by
  simpa [Complex.ofRealHom_eq_coe] using (Complex.ofRealHom.map_det X).symm

private lemma map_ofRealHom_conjTranspose (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (X.map Complex.ofRealHom)ᴴ = (X.map Complex.ofRealHom)ᵀ := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma complex_quad_re_eq (Z : SiegelUpperHalf2) (w : Fin 2 → ℂ) :
    (star w ⬝ᵥ (((matIm Z.1).map Complex.ofRealHom).mulVec w)).re =
      (fun i ↦ (w i).re) ⬝ᵥ ((matIm Z.1).mulVec fun i ↦ (w i).re) +
        (fun i ↦ (w i).im) ⬝ᵥ ((matIm Z.1).mulVec fun i ↦ (w i).im) := by
  have hsym : matIm Z.1 1 0 = matIm Z.1 0 1 := by
    simpa [matIm] using congrArg Complex.im (congrFun (congrFun Z.2.1 0) 1)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re,
    Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, hsym]
  ring

/-- For every $\gamma \in \mathrm{Sp}_4(\mathbb{R})$ and $Z \in \mathbb{H}_2$, the automorphy
factor $C Z + D$ is invertible ($\det(C Z + D) \ne 0$). -/
theorem automorphyDet_ne_zero (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    automorphyDet γ Z ≠ 0 := by
  intro hdet0
  have hdetT : (automorphyFactor γ Z)ᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  set C : Matrix (Fin 2) (Fin 2) ℂ := (sp4C γ).map Complex.ofRealHom
  set D : Matrix (Fin 2) (Fin 2) ℂ := (sp4D γ).map Complex.ofRealHom
  set w : Fin 2 → ℂ := Cᵀ.mulVec v
  set u : Fin 2 → ℂ := Dᵀ.mulVec v
  have hZwu : Z.1.mulVec w + u = 0 := by
    have hT : (automorphyFactor γ Z)ᵀ = Z.1 * Cᵀ + Dᵀ := by
      simp [automorphyFactor, C, D, Matrix.transpose_add, Matrix.transpose_mul, Z.2.1]
    rw [hT, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hv_ker
    exact hv_ker
  have hZweq : Z.1.mulVec w = -u := eq_neg_of_add_eq_zero_left hZwu
  obtain ⟨_, hCD, hADBC, _, _, _⟩ := sp4_block_identities γ
  have hCDc : C * Dᵀ = D * Cᵀ := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hCD
    simpa only [C, D, map_ofRealHom_mul, Matrix.transpose_map] using h
  have hCH : Cᴴ = Cᵀ := map_ofRealHom_conjTranspose (sp4C γ)
  have hDH : Dᴴ = Dᵀ := map_ofRealHom_conjTranspose (sp4D γ)
  have hreal_skew : star w ⬝ᵥ u = star u ⬝ᵥ w := by
    calc
      star w ⬝ᵥ u = (star v ᵥ* C) ⬝ᵥ (Dᵀ.mulVec v) := by
        rw [show star w = star v ᵥ* C by
          dsimp only [w]; rw [Matrix.star_mulVec, ← hCH, Matrix.conjTranspose_conjTranspose]]
      _ = star v ⬝ᵥ ((C * Dᵀ).mulVec v) := by
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ ((D * Cᵀ).mulVec v) := by rw [hCDc]
      _ = (star v ᵥ* D) ⬝ᵥ (Cᵀ.mulVec v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = star u ⬝ᵥ w := by
        rw [show star u = star v ᵥ* D by
          dsimp only [u]; rw [Matrix.star_mulVec, ← hDH, Matrix.conjTranspose_conjTranspose]]
  have hdiff0 : star w ⬝ᵥ ((Z.1 - Z.1ᴴ).mulVec w) = 0 := by
    have h1 : star w ⬝ᵥ (Z.1.mulVec w) = -(star w ⬝ᵥ u) := by
      rw [hZweq, dotProduct_neg]
    have h2 : star w ⬝ᵥ (Z.1ᴴ.mulVec w) = -(star u ⬝ᵥ w) := by
      calc
        star w ⬝ᵥ (Z.1ᴴ.mulVec w) = (star w ᵥ* Z.1ᴴ) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
        _ = star (Z.1.mulVec w) ⬝ᵥ w := by rw [← Matrix.star_mulVec]
        _ = -(star u ⬝ᵥ w) := by rw [hZweq, star_neg, neg_dotProduct]
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, hreal_skew, sub_self]
  rw [siegel_sub_conjTranspose, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hdiff0
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hYw0 : star w ⬝ᵥ (((matIm Z.1).map Complex.ofRealHom).mulVec w) = 0 :=
    (mul_eq_zero.mp hdiff0).resolve_left h2I
  set wr : Fin 2 → ℝ := fun i ↦ (w i).re
  set wi : Fin 2 → ℝ := fun i ↦ (w i).im
  have hre_eq := complex_quad_re_eq Z w
  rw [hYw0, Complex.zero_re] at hre_eq
  have hwr_nn : 0 ≤ wr ⬝ᵥ ((matIm Z.1).mulVec wr) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp Z.2.2.posSemidef).2 wr
  have hwi_nn : 0 ≤ wi ⬝ᵥ ((matIm Z.1).mulVec wi) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp Z.2.2.posSemidef).2 wi
  have hwr0 : wr = 0 := by
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp Z.2.2).2 hne
    simp only [star_trivial] at hpos; linarith
  have hwi0 : wi = 0 := by
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp Z.2.2).2 hne
    simp only [star_trivial] at hpos; linarith
  have hw0 : w = 0 := by
    ext i; apply Complex.ext
    · exact congrFun hwr0 i
    · exact congrFun hwi0 i
  have hu0 : u = 0 := by rw [hw0, Matrix.mulVec_zero, zero_add] at hZwu; exact hZwu
  have hADBCc : (sp4A γ).map Complex.ofRealHom * Dᵀ - (sp4B γ).map Complex.ofRealHom * Cᵀ = 1 := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hADBC
    simpa only [C, D, map_ofRealHom_sub, map_ofRealHom_mul, map_ofRealHom_one,
      Matrix.transpose_map] using h
  have hv0 : v = 0 := by
    calc
      v = (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((sp4A γ).map Complex.ofRealHom * Dᵀ -
            (sp4B γ).map Complex.ofRealHom * Cᵀ).mulVec v := by rw [hADBCc]
      _ = (sp4A γ).map Complex.ofRealHom *ᵥ u - (sp4B γ).map Complex.ofRealHom *ᵥ w := by
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hu0, hw0, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self]
  exact hv_ne hv0

private lemma sp4Act_raw_symm (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    let A := (sp4A γ).map Complex.ofRealHom
    let B := (sp4B γ).map Complex.ofRealHom
    let M := automorphyFactor γ Z
    ((A * Z.1 + B) * M⁻¹)ᵀ = (A * Z.1 + B) * M⁻¹ := by
  intro A B M
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (automorphyDet_ne_zero γ Z)
  have hMT_unit : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  obtain ⟨_, _, _, hAC, hBD, hADCB⟩ := sp4_block_identities γ
  set C := (sp4C γ).map Complex.ofRealHom
  set D := (sp4D γ).map Complex.ofRealHom
  have hACc : Aᵀ * C = Cᵀ * A := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hAC
    simpa only [A, C, map_ofRealHom_mul, Matrix.transpose_map] using h
  have hBDc : Bᵀ * D = Dᵀ * B := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hBD
    simpa only [B, D, map_ofRealHom_mul, Matrix.transpose_map] using h
  have hADCBc : Aᵀ * D - Cᵀ * B = 1 := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hADCB
    simpa only [A, B, C, D, map_ofRealHom_sub, map_ofRealHom_mul, map_ofRealHom_one,
      Matrix.transpose_map] using h
  have hDACBc : Dᵀ * A - Bᵀ * C = 1 := by
    have h := congrArg Matrix.transpose hADCBc
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using h
  have hcross : Mᵀ * (A * Z.1 + B) = (A * Z.1 + B)ᵀ * M := by
    have hMT : Mᵀ = Z.1 * Cᵀ + Dᵀ := by
      simp [M, automorphyFactor, C, D, Matrix.transpose_add, Matrix.transpose_mul, Z.2.1]
    have hNT : (A * Z.1 + B)ᵀ = Z.1 * Aᵀ + Bᵀ := by
      simp [Matrix.transpose_add, Matrix.transpose_mul, Z.2.1]
    rw [hMT, hNT]
    change (Z.1 * Cᵀ + Dᵀ) * (A * Z.1 + B) = (Z.1 * Aᵀ + Bᵀ) * (C * Z.1 + D)
    have hsub : (Z.1 * Cᵀ + Dᵀ) * (A * Z.1 + B) - (Z.1 * Aᵀ + Bᵀ) * (C * Z.1 + D) =
        Z.1 * (Cᵀ * A - Aᵀ * C) * Z.1 + Z.1 * (Cᵀ * B - Aᵀ * D) +
          (Dᵀ * A - Bᵀ * C) * Z.1 + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    apply sub_eq_zero.mp
    rw [hsub, hACc, hBDc, sub_self, sub_self, hDACBc,
      show Cᵀ * B - Aᵀ * D = -(Aᵀ * D - Cᵀ * B) by abel, hADCBc]
    simp
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc
    (Mᵀ)⁻¹ * (A * Z.1 + B)ᵀ
        = (Mᵀ)⁻¹ * ((A * Z.1 + B)ᵀ * M) * M⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_unit, Matrix.mul_one]
    _ = (Mᵀ)⁻¹ * (Mᵀ * (A * Z.1 + B)) * M⁻¹ := by rw [hcross]
    _ = ((Mᵀ)⁻¹ * Mᵀ) * (A * Z.1 + B) * M⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (A * Z.1 + B) * M⁻¹ := by rw [Matrix.nonsing_inv_mul _ hMT_unit, Matrix.one_mul]

private lemma sp4Act_raw_im_identity (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    let A := (sp4A γ).map Complex.ofRealHom
    let B := (sp4B γ).map Complex.ofRealHom
    let M := automorphyFactor γ Z
    let W := (A * Z.1 + B) * M⁻¹
    Mᴴ * ((matIm W).map Complex.ofRealHom) * M = (matIm Z.1).map Complex.ofRealHom := by
  intro A B M W
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (automorphyDet_ne_zero γ Z)
  have hWsym : Wᵀ = W := sp4Act_raw_symm γ Z
  have hWsub : W - Wᴴ = (2 * Complex.I) • (matIm W).map Complex.ofRealHom := by
    ext i j
    have hsym : W j i = W i j := by simpa using congrFun (congrFun hWsym i) j
    simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, hsym, Matrix.smul_apply,
      Matrix.map_apply, matIm, Complex.ofRealHom_eq_coe, smul_eq_mul]
    rw [Complex.star_def, Complex.sub_conj]; push_cast; ring
  set C := (sp4C γ).map Complex.ofRealHom
  set D := (sp4D γ).map Complex.ofRealHom
  obtain ⟨_, _, _, hAC, hBD, hADCB⟩ := sp4_block_identities γ
  have hACc : Aᵀ * C = Cᵀ * A := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hAC
    simpa only [A, C, map_ofRealHom_mul, Matrix.transpose_map] using h
  have hBDc : Bᵀ * D = Dᵀ * B := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hBD
    simpa only [B, D, map_ofRealHom_mul, Matrix.transpose_map] using h
  have hADCBc : Aᵀ * D - Cᵀ * B = 1 := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hADCB
    simpa only [A, B, C, D, map_ofRealHom_sub, map_ofRealHom_mul, map_ofRealHom_one,
      Matrix.transpose_map] using h
  have hDACBc : Dᵀ * A - Bᵀ * C = 1 := by
    have h := congrArg Matrix.transpose hADCBc
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using h
  have hMH : Mᴴ = Z.1ᴴ * Cᵀ + Dᵀ := by
    simp [M, automorphyFactor, C, D, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      map_ofRealHom_conjTranspose]
  have hNH : (A * Z.1 + B)ᴴ = Z.1ᴴ * Aᵀ + Bᵀ := by
    simp [A, B, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, map_ofRealHom_conjTranspose]
  have hWM : W * M = A * Z.1 + B := by
    dsimp only [W]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM_unit, Matrix.mul_one]
  have hMWH : Mᴴ * Wᴴ = (A * Z.1 + B)ᴴ := by
    calc
      Mᴴ * Wᴴ = (W * M)ᴴ := (Matrix.conjTranspose_mul W M).symm
      _ = (A * Z.1 + B)ᴴ := by rw [hWM]
  have h2I_eq : (2 * Complex.I) • (Mᴴ * (matIm W).map Complex.ofRealHom * M) =
      (2 * Complex.I) • (matIm Z.1).map Complex.ofRealHom := by
    calc
      (2 * Complex.I) • (Mᴴ * (matIm W).map Complex.ofRealHom * M)
          = Mᴴ * ((2 * Complex.I) • (matIm W).map Complex.ofRealHom) * M := by simp
      _ = Mᴴ * (W - Wᴴ) * M := by rw [← hWsub]
      _ = Mᴴ * (W * M) - (Mᴴ * Wᴴ) * M := by noncomm_ring
      _ = (Z.1ᴴ * Cᵀ + Dᵀ) * (A * Z.1 + B) - (Z.1ᴴ * Aᵀ + Bᵀ) * (C * Z.1 + D) := by
            rw [hWM, hMWH, hMH, hNH]; rfl
      _ = Z.1ᴴ * (Cᵀ * A - Aᵀ * C) * Z.1 + Z.1ᴴ * (Cᵀ * B - Aᵀ * D) +
            (Dᵀ * A - Bᵀ * C) * Z.1 + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
      _ = Z.1 - Z.1ᴴ := by
            rw [hACc, hBDc, sub_self, sub_self, hDACBc,
              show Cᵀ * B - Aᵀ * D = -(Aᵀ * D - Cᵀ * B) by abel, hADCBc]
            simp [sub_eq_add_neg, add_comm]
      _ = (2 * Complex.I) • (matIm Z.1).map Complex.ofRealHom := siegel_sub_conjTranspose Z
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact smul_right_injective _ h2I h2I_eq

/-- Fractional linear action $\gamma \cdot Z = (A Z + B)(C Z + D)^{-1}$ of
$\mathrm{Sp}_4(\mathbb{R})$ on the Siegel upper half-space $\mathbb{H}_2$. -/
def sp4Act (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) : SiegelUpperHalf2 :=
  let A := (sp4A γ).map Complex.ofRealHom
  let B := (sp4B γ).map Complex.ofRealHom
  let M := automorphyFactor γ Z
  let W := (A * Z.1 + B) * M⁻¹
  ⟨W, sp4Act_raw_symm γ Z, by
    have hHerm : (matIm W).IsHermitian :=
      isHermitian_of_transpose_eq (matIm_transpose_eq (sp4Act_raw_symm γ Z))
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v hv ↦ ?_⟩
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (automorphyDet_ne_zero γ Z)
    set vc : Fin 2 → ℂ := fun i ↦ (v i : ℂ)
    set w : Fin 2 → ℂ := M⁻¹.mulVec vc
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv
      have hvc0 : vc = 0 := by
        calc
          vc = (M * M⁻¹).mulVec vc := by rw [Matrix.mul_nonsing_inv _ hM_unit, Matrix.one_mulVec]
          _ = M.mulVec w := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hw0, Matrix.mulVec_zero]
      ext i; exact Complex.ofReal_eq_zero.mp (congrFun hvc0 i)
    have hquad : ((v ⬝ᵥ (matIm W).mulVec v : ℝ) : ℂ) =
        star w ⬝ᵥ (((matIm Z.1).map Complex.ofRealHom).mulVec w) := by
      have hid := sp4Act_raw_im_identity γ Z
      have hW_eq : (matIm W).map Complex.ofRealHom =
          (M⁻¹)ᴴ * ((matIm Z.1).map Complex.ofRealHom) * M⁻¹ := by
        calc
          (matIm W).map Complex.ofRealHom
              = (M⁻¹)ᴴ * (Mᴴ * (matIm W).map Complex.ofRealHom * M) * M⁻¹ := by
                have hL : (M⁻¹)ᴴ * Mᴴ = 1 := by
                  rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hM_unit,
                    Matrix.conjTranspose_one]
                simp only [← Matrix.mul_assoc]
                rw [hL, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_unit,
                  Matrix.mul_one]
          _ = (M⁻¹)ᴴ * (matIm Z.1).map Complex.ofRealHom * M⁻¹ := by rw [hid]
      have hlhs : ((v ⬝ᵥ (matIm W).mulVec v : ℝ) : ℂ) =
          star vc ⬝ᵥ (((matIm W).map Complex.ofRealHom).mulVec vc) := by
        simp only [vc, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          Complex.star_def, Complex.conj_ofReal, Matrix.map_apply, Complex.ofRealHom_eq_coe]
        push_cast; ring
      rw [hlhs, hW_eq]
      calc
        star vc ⬝ᵥ (((M⁻¹)ᴴ * (matIm Z.1).map Complex.ofRealHom * M⁻¹).mulVec vc)
            = star vc ⬝ᵥ ((M⁻¹)ᴴ.mulVec (((matIm Z.1).map Complex.ofRealHom).mulVec w)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star vc ᵥ* (M⁻¹)ᴴ) ⬝ᵥ (((matIm Z.1).map Complex.ofRealHom).mulVec w) :=
              Matrix.dotProduct_mulVec _ _ _
        _ = star w ⬝ᵥ (((matIm Z.1).map Complex.ofRealHom).mulVec w) := by
              rw [← Matrix.star_mulVec]
    have hre := congrArg Complex.re hquad
    rw [Complex.ofReal_re, complex_quad_re_eq Z w] at hre
    set wr : Fin 2 → ℝ := fun i ↦ (w i).re
    set wi : Fin 2 → ℝ := fun i ↦ (w i).im
    have hwr_nn : 0 ≤ wr ⬝ᵥ ((matIm Z.1).mulVec wr) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp Z.2.2.posSemidef).2 wr
    have hwi_nn : 0 ≤ wi ⬝ᵥ ((matIm Z.1).mulVec wi) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp Z.2.2.posSemidef).2 wi
    simp only [star_trivial]
    rw [hre]
    by_cases hwr : wr = 0
    · have hwi : wi ≠ 0 := by
        intro hwi0; apply hw_ne; ext i; apply Complex.ext
        · exact congrFun hwr i
        · exact congrFun hwi0 i
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp Z.2.2).2 hwi
      simp only [star_trivial] at hpos; linarith
    · have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp Z.2.2).2 hwr
      simp only [star_trivial] at hpos; linarith⟩

/-- Matrix formula `(sp4Act γ Z).1 = (A Z + B)(C Z + D)⁻¹`. -/
theorem sp4Act_coe (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    (sp4Act γ Z).1 =
      ((sp4A γ).map Complex.ofRealHom * Z.1 + (sp4B γ).map Complex.ofRealHom) *
        (automorphyFactor γ Z)⁻¹ := by
  rfl

/-- Fundamental imaginary-part transformation law:
$(C Z + D)^{\mathsf{H}} \mathrm{Im}(\gamma \cdot Z) (C Z + D) = \mathrm{Im}(Z)$. -/
theorem sp4Act_im_eq (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    (automorphyFactor γ Z)ᴴ * (matIm (sp4Act γ Z).1).map Complex.ofRealHom *
        automorphyFactor γ Z =
      (matIm Z.1).map Complex.ofRealHom :=
  sp4Act_raw_im_identity γ Z

/-- Exact determinant transformation of the imaginary part under $\mathrm{Sp}_4(\mathbb{R})$:
$\det(\mathrm{Im}(\gamma \cdot Z)) = \det(\mathrm{Im} Z) / |\det(C Z + D)|^2$. -/
theorem det_im_sp4Act (γ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    (matIm (sp4Act γ Z).1).det = (matIm Z.1).det / ‖automorphyDet γ Z‖ ^ 2 := by
  have hdet := congrArg Matrix.det (sp4Act_im_eq γ Z)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, map_ofRealHom_det,
    map_ofRealHom_det] at hdet
  have hnorm : star (automorphyDet γ Z) * automorphyDet γ Z = (‖automorphyDet γ Z‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']
  have hcast : ((‖automorphyDet γ Z‖ ^ 2 * (matIm (sp4Act γ Z).1).det : ℝ) : ℂ) =
      ((matIm Z.1).det : ℂ) := by
    push_cast
    calc
      (‖automorphyDet γ Z‖ : ℂ) ^ 2 * ((matIm (sp4Act γ Z).1).det : ℂ)
          = (star (automorphyDet γ Z) * automorphyDet γ Z) * ((matIm (sp4Act γ Z).1).det : ℂ) := by
            rw [hnorm]
      _ = star (automorphyDet γ Z) * ((matIm (sp4Act γ Z).1).det : ℂ) * automorphyDet γ Z := by
            ring
      _ = ((matIm Z.1).det : ℂ) := hdet
  have hreal : ‖automorphyDet γ Z‖ ^ 2 * (matIm (sp4Act γ Z).1).det = (matIm Z.1).det :=
    Complex.ofReal_injective hcast
  have hpos : 0 < ‖automorphyDet γ Z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (automorphyDet_ne_zero γ Z))
  rw [eq_div_iff (ne_of_gt hpos), mul_comm]
  exact hreal

/-- Automorphy factor cocycle:
$C_{\gamma_1 \gamma_2} Z + D_{\gamma_1 \gamma_2} = (C_{\gamma_1}(\gamma_2 \cdot Z) + D_{\gamma_1})
(C_{\gamma_2} Z + D_{\gamma_2})$. -/
theorem automorphyFactor_mul (γ₁ γ₂ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    automorphyFactor (γ₁ * γ₂) Z =
      automorphyFactor γ₁ (sp4Act γ₂ Z) * automorphyFactor γ₂ Z := by
  have hM₂_unit : IsUnit (automorphyFactor γ₂ Z).det :=
    isUnit_iff_ne_zero.mpr (automorphyDet_ne_zero γ₂ Z)
  obtain ⟨_, _, hCmul, hDmul⟩ := sp4_mul_blocks γ₁ γ₂
  have hZ₂ : (sp4Act γ₂ Z).1 * automorphyFactor γ₂ Z =
      (sp4A γ₂).map Complex.ofRealHom * Z.1 + (sp4B γ₂).map Complex.ofRealHom := by
    rw [sp4Act_coe, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM₂_unit, Matrix.mul_one]
  unfold automorphyFactor
  have hCmap : (sp4C (γ₁ * γ₂)).map Complex.ofRealHom =
      (sp4C γ₁).map Complex.ofRealHom * (sp4A γ₂).map Complex.ofRealHom +
        (sp4D γ₁).map Complex.ofRealHom * (sp4C γ₂).map Complex.ofRealHom := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hCmul
    simpa only [map_ofRealHom_add, map_ofRealHom_mul] using h
  have hDmap : (sp4D (γ₁ * γ₂)).map Complex.ofRealHom =
      (sp4C γ₁).map Complex.ofRealHom * (sp4B γ₂).map Complex.ofRealHom +
        (sp4D γ₁).map Complex.ofRealHom * (sp4D γ₂).map Complex.ofRealHom := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hDmul
    simpa only [map_ofRealHom_add, map_ofRealHom_mul] using h
  rw [hCmap, hDmap]
  calc
    ((sp4C γ₁).map Complex.ofRealHom * (sp4A γ₂).map Complex.ofRealHom +
        (sp4D γ₁).map Complex.ofRealHom * (sp4C γ₂).map Complex.ofRealHom) * Z.1 +
      ((sp4C γ₁).map Complex.ofRealHom * (sp4B γ₂).map Complex.ofRealHom +
        (sp4D γ₁).map Complex.ofRealHom * (sp4D γ₂).map Complex.ofRealHom)
        = (sp4C γ₁).map Complex.ofRealHom *
            ((sp4A γ₂).map Complex.ofRealHom * Z.1 + (sp4B γ₂).map Complex.ofRealHom) +
          (sp4D γ₁).map Complex.ofRealHom * automorphyFactor γ₂ Z := by
            unfold automorphyFactor; noncomm_ring
    _ = (sp4C γ₁).map Complex.ofRealHom * ((sp4Act γ₂ Z).1 * automorphyFactor γ₂ Z) +
          (sp4D γ₁).map Complex.ofRealHom * automorphyFactor γ₂ Z := by rw [← hZ₂]
    _ = ((sp4C γ₁).map Complex.ofRealHom * (sp4Act γ₂ Z).1 +
          (sp4D γ₁).map Complex.ofRealHom) * automorphyFactor γ₂ Z := by noncomm_ring

/-- Automorphy determinant cocycle:
$\det(C_{\gamma_1 \gamma_2} Z + D_{\gamma_1 \gamma_2}) =
\det(C_{\gamma_1}(\gamma_2 \cdot Z) + D_{\gamma_1}) \cdot \det(C_{\gamma_2} Z + D_{\gamma_2})$. -/
theorem automorphyDet_mul (γ₁ γ₂ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    automorphyDet (γ₁ * γ₂) Z =
      automorphyDet γ₁ (sp4Act γ₂ Z) * automorphyDet γ₂ Z := by
  unfold automorphyDet
  rw [automorphyFactor_mul, Matrix.det_mul]

/-- Associativity of the $\mathrm{Sp}_4(\mathbb{R})$-action on $\mathbb{H}_2$. -/
theorem sp4Act_mul (γ₁ γ₂ : Sp4 ℝ) (Z : SiegelUpperHalf2) :
    sp4Act (γ₁ * γ₂) Z = sp4Act γ₁ (sp4Act γ₂ Z) := by
  apply Subtype.ext
  have hM₁_unit : IsUnit (automorphyFactor γ₁ (sp4Act γ₂ Z)).det :=
    isUnit_iff_ne_zero.mpr (automorphyDet_ne_zero γ₁ (sp4Act γ₂ Z))
  have hM₂_unit : IsUnit (automorphyFactor γ₂ Z).det :=
    isUnit_iff_ne_zero.mpr (automorphyDet_ne_zero γ₂ Z)
  have hM₁₂_unit : IsUnit (automorphyFactor (γ₁ * γ₂) Z).det :=
    isUnit_iff_ne_zero.mpr (automorphyDet_ne_zero (γ₁ * γ₂) Z)
  obtain ⟨hAmul, hBmul, _, _⟩ := sp4_mul_blocks γ₁ γ₂
  have hZ₂ : (sp4Act γ₂ Z).1 * automorphyFactor γ₂ Z =
      (sp4A γ₂).map Complex.ofRealHom * Z.1 + (sp4B γ₂).map Complex.ofRealHom := by
    rw [sp4Act_coe, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM₂_unit, Matrix.mul_one]
  have hAmap : (sp4A (γ₁ * γ₂)).map Complex.ofRealHom =
      (sp4A γ₁).map Complex.ofRealHom * (sp4A γ₂).map Complex.ofRealHom +
        (sp4B γ₁).map Complex.ofRealHom * (sp4C γ₂).map Complex.ofRealHom := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hAmul
    simpa only [map_ofRealHom_add, map_ofRealHom_mul] using h
  have hBmap : (sp4B (γ₁ * γ₂)).map Complex.ofRealHom =
      (sp4A γ₁).map Complex.ofRealHom * (sp4B γ₂).map Complex.ofRealHom +
        (sp4B γ₁).map Complex.ofRealHom * (sp4D γ₂).map Complex.ofRealHom := by
    have h := congrArg (Matrix.map · Complex.ofRealHom) hBmul
    simpa only [map_ofRealHom_add, map_ofRealHom_mul] using h
  have hnum : (sp4A (γ₁ * γ₂)).map Complex.ofRealHom * Z.1 +
        (sp4B (γ₁ * γ₂)).map Complex.ofRealHom =
      ((sp4A γ₁).map Complex.ofRealHom * (sp4Act γ₂ Z).1 +
        (sp4B γ₁).map Complex.ofRealHom) * automorphyFactor γ₂ Z := by
    rw [hAmap, hBmap]
    calc
      ((sp4A γ₁).map Complex.ofRealHom * (sp4A γ₂).map Complex.ofRealHom +
          (sp4B γ₁).map Complex.ofRealHom * (sp4C γ₂).map Complex.ofRealHom) * Z.1 +
        ((sp4A γ₁).map Complex.ofRealHom * (sp4B γ₂).map Complex.ofRealHom +
          (sp4B γ₁).map Complex.ofRealHom * (sp4D γ₂).map Complex.ofRealHom)
          = (sp4A γ₁).map Complex.ofRealHom *
              ((sp4A γ₂).map Complex.ofRealHom * Z.1 + (sp4B γ₂).map Complex.ofRealHom) +
            (sp4B γ₁).map Complex.ofRealHom * automorphyFactor γ₂ Z := by
              unfold automorphyFactor; noncomm_ring
      _ = (sp4A γ₁).map Complex.ofRealHom * ((sp4Act γ₂ Z).1 * automorphyFactor γ₂ Z) +
            (sp4B γ₁).map Complex.ofRealHom * automorphyFactor γ₂ Z := by rw [← hZ₂]
      _ = ((sp4A γ₁).map Complex.ofRealHom * (sp4Act γ₂ Z).1 +
            (sp4B γ₁).map Complex.ofRealHom) * automorphyFactor γ₂ Z := by noncomm_ring
  have hmul_eq : (sp4Act (γ₁ * γ₂) Z).1 * automorphyFactor (γ₁ * γ₂) Z =
      (sp4Act γ₁ (sp4Act γ₂ Z)).1 * automorphyFactor (γ₁ * γ₂) Z := by
    calc
      (sp4Act (γ₁ * γ₂) Z).1 * automorphyFactor (γ₁ * γ₂) Z
          = (sp4A (γ₁ * γ₂)).map Complex.ofRealHom * Z.1 +
              (sp4B (γ₁ * γ₂)).map Complex.ofRealHom := by
            rw [sp4Act_coe, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM₁₂_unit, Matrix.mul_one]
      _ = ((sp4A γ₁).map Complex.ofRealHom * (sp4Act γ₂ Z).1 +
            (sp4B γ₁).map Complex.ofRealHom) * automorphyFactor γ₂ Z := hnum
      _ = (sp4Act γ₁ (sp4Act γ₂ Z)).1 *
            (automorphyFactor γ₁ (sp4Act γ₂ Z) * automorphyFactor γ₂ Z) := by
            conv_rhs => rw [sp4Act_coe]
            rw [Matrix.mul_assoc,
              ← Matrix.mul_assoc _ (automorphyFactor γ₁ (sp4Act γ₂ Z)),
              Matrix.nonsing_inv_mul _ hM₁_unit, Matrix.one_mul]
      _ = (sp4Act γ₁ (sp4Act γ₂ Z)).1 * automorphyFactor (γ₁ * γ₂) Z := by
            rw [← automorphyFactor_mul]
  calc
    (sp4Act (γ₁ * γ₂) Z).1
        = ((sp4Act (γ₁ * γ₂) Z).1 * automorphyFactor (γ₁ * γ₂) Z) *
            (automorphyFactor (γ₁ * γ₂) Z)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM₁₂_unit, Matrix.mul_one]
    _ = ((sp4Act γ₁ (sp4Act γ₂ Z)).1 * automorphyFactor (γ₁ * γ₂) Z) *
          (automorphyFactor (γ₁ * γ₂) Z)⁻¹ := by rw [hmul_eq]
    _ = (sp4Act γ₁ (sp4Act γ₂ Z)).1 := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM₁₂_unit, Matrix.mul_one]

/-- Identity law for `sp4Act` and `automorphyDet`. -/
@[simp]
theorem sp4Act_one_and_det (Z : SiegelUpperHalf2) :
    sp4Act 1 Z = Z ∧ automorphyDet 1 Z = 1 := by
  have hA1 : sp4A (1 : Sp4 ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sp4A, Matrix.toBlocks₁₁]
  have hB1 : sp4B (1 : Sp4 ℝ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sp4B, Matrix.toBlocks₁₂]
  have hC1 : sp4C (1 : Sp4 ℝ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sp4C, Matrix.toBlocks₂₁]
  have hD1 : sp4D (1 : Sp4 ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sp4D, Matrix.toBlocks₂₂]
  have hF1 : automorphyFactor 1 Z = 1 := by
    simp [automorphyFactor, hC1, hD1]
  refine ⟨Subtype.ext ?_, by simp [automorphyDet, hF1]⟩
  rw [sp4Act_coe]
  simp [hA1, hB1, hF1]

/-- **Exact Klingen Parabolic Determinant Factor and First-Entry Identity**:
for every $p \in P_{2,1}(\mathbb{R})$ with Levi projection $(g, u) = \pi_L(p) \in
\mathrm{SL}_2(\mathbb{R}) \times \mathbb{R}^\times$ and every $Z \in \mathbb{H}_2$:
1. $\det(C_p Z + D_p) = u \cdot (c_1 z_1 + d_1)$,
2. $(p \cdot Z)_{11} = g \cdot z_1$ in $\mathbb{H}$,
3. $\mathrm{Im}((p \cdot Z)_{11}) = \mathrm{Im}(z_1) / |c_1 z_1 + d_1|^2$. -/
theorem klingenParabolic_det_and_firstEntry (p : klingenParabolic ℝ) (Z : SiegelUpperHalf2) :
    let gu := klingenLeviProj ℝ p
    automorphyDet p.1 Z =
        ((gu.2 : ℝ) : ℂ) * UpperHalfPlane.denom (mapGL ℝ gu.1) (firstEntry Z) ∧
      firstEntry (sp4Act p.1 Z) = gu.1 • firstEntry Z ∧
      (firstEntry (sp4Act p.1 Z)).im =
        (firstEntry Z).im / ‖UpperHalfPlane.denom (mapGL ℝ gu.1) (firstEntry Z)‖ ^ 2 := by
  intro gu
  obtain ⟨_, ha01, hc01, _⟩ := klingenParabolic_entries p.2.1 p.2.2.1 p.2.2.2
  have hM10 : automorphyFactor p.1 Z 1 0 = 0 := by
    simp [automorphyFactor, Matrix.mul_apply, Fin.sum_univ_two, p.2.1, p.2.2.1, p.2.2.2]
  have hM11 : automorphyFactor p.1 Z 1 1 = ((gu.2 : ℝ) : ℂ) := by
    simp [automorphyFactor, gu, klingenLeviProj, Matrix.mul_apply, Fin.sum_univ_two,
      p.2.1, p.2.2.1]
  have hgl : ((mapGL ℝ gu.1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = gu.1.1 := by
    ext i j; simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  have hM00 : automorphyFactor p.1 Z 0 0 =
      UpperHalfPlane.denom (mapGL ℝ gu.1) (firstEntry Z) := by
    rw [UpperHalfPlane.denom, hgl]
    simp [automorphyFactor, gu, klingenLeviProj, firstEntry_coe, Matrix.mul_apply,
      Fin.sum_univ_two, hc01]
  have hdet : automorphyDet p.1 Z =
      ((gu.2 : ℝ) : ℂ) * UpperHalfPlane.denom (mapGL ℝ gu.1) (firstEntry Z) := by
    rw [automorphyDet, Matrix.det_fin_two, hM00, hM10, hM11]; ring
  have hfirst : firstEntry (sp4Act p.1 Z) = gu.1 • firstEntry Z := by
    apply UpperHalfPlane.ext
    have hden_ne : UpperHalfPlane.denom (mapGL ℝ gu.1) (firstEntry Z) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (mapGL ℝ gu.1) (firstEntry Z)
    have hinv10 : (automorphyFactor p.1 Z)⁻¹ 1 0 = 0 := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simp [Matrix.adjugate_fin_two, hM10]
    have hinv00 : (automorphyFactor p.1 Z)⁻¹ 0 0 =
        (UpperHalfPlane.denom (mapGL ℝ gu.1) (firstEntry Z))⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      have hu_ne : ((gu.2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Units.ne_zero gu.2)
      simp only [Matrix.smul_apply, Matrix.adjugate_fin_two, hM11, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      change (automorphyDet p.1 Z)⁻¹ * ((gu.2 : ℝ) : ℂ) = _
      rw [hdet, mul_inv]
      field_simp [hu_ne, hden_ne]
    have hnum00 : ((sp4A p.1).map Complex.ofRealHom * Z.1 +
        (sp4B p.1).map Complex.ofRealHom) 0 0 =
        UpperHalfPlane.num (mapGL ℝ gu.1) (firstEntry Z) := by
      rw [UpperHalfPlane.num, hgl]
      simp [gu, klingenLeviProj, firstEntry_coe, Matrix.mul_apply, Fin.sum_univ_two, ha01]
    have hsl : ((gu.1 • firstEntry Z : ℍ) : ℂ) =
        UpperHalfPlane.num (mapGL ℝ gu.1) (firstEntry Z) /
          UpperHalfPlane.denom (mapGL ℝ gu.1) (firstEntry Z) := by
      change UpperHalfPlane.smulAux' (mapGL ℝ gu.1) (firstEntry Z) = _
      simp [UpperHalfPlane.smulAux', UpperHalfPlane.σ]
    rw [firstEntry_coe, sp4Act_coe, hsl]
    rw [Matrix.mul_apply, Fin.sum_univ_two, hnum00, hinv00, hinv10, mul_zero, add_zero,
      div_eq_mul_inv]
  have him : (firstEntry (sp4Act p.1 Z)).im =
      (firstEntry Z).im / ‖UpperHalfPlane.denom (mapGL ℝ gu.1) (firstEntry Z)‖ ^ 2 := by
    rw [hfirst]
    change (UpperHalfPlane.smulAux' (mapGL ℝ gu.1) (firstEntry Z)).im = _
    rw [UpperHalfPlane.smulAux'_im]
    simp only [Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul,
      Complex.normSq_eq_norm_sq]
    rfl
  exact ⟨hdet, hfirst, him⟩

end SiegelUpperHalf2Action

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenAnalyticBase
