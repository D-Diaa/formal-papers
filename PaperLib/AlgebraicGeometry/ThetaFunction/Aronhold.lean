module

public import PaperLib.AlgebraicGeometry.ThetaFunction.Characteristic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Genus-3 Aronhold Systems, Weber Bitangents, and Coble's Kummer Quartic

This module develops the genus-$3$ symplectic combinatorics of Aronhold systems and Coble's
quartic hypersurface in $\mathbb{P}^7$:

1. **Binary Indexing of Genus-$3$ Characteristics (`AlgebraicGeometry.thetaCharOfFin64`)**:
   Equivalence `thetaCharFin64Equiv : Fin 64 ≃ (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)` encoding
   $i = \sum_{j=0}^5 c_j 2^j$ with top characteristic $(c_3, c_4, c_5)$ and bottom characteristic
   $(c_0, c_1, c_2)$ (matching Weber–Riemann numbering).
2. **Aronhold Systems and Weber's $6 \times 7$ System (`AlgebraicGeometry.IsAronholdSystem`)**:
   A $7$-tuple of odd genus-$3$ theta characteristics whose pairwise sums are odd (equivalently
   pairwise symplectic pairing equals $1$) and whose total sum vanishes. We define Weber's
   canonical $7$-tuple `weberReducedCol`, prove `isAronholdSystem_weberReducedCol`, and
   establish the invertible $6 \times 6$ additive equivalence `aronholdBasisEquiv` recovering
   $(\delta_{\mathcal{D}}, E_1, \dots, E_6)$ from any $7$-tuple $(L_1, \dots, L_7)$ over a
   $2$-torsion abelian group.
3. **Coble's Genus-$3$ Kummer Quartic (`AlgebraicGeometry.cobleQuartic`)**:
   The $15$-term homogeneous degree-$4$ polynomial $F_\Omega(X_0, \dots, X_7)$ defining the
   genus-$3$ Kummer variety in $\mathbb{P}^7$, together with its $(\mathbb{Z}/2\mathbb{Z})^3$
   index-shift and sign-flip symmetries (`cobleQuartic_shift_inv`, `cobleQuartic_sign_inv`),
   explicit partial derivatives `cobleQuarticDeriv`, Euler's identity
   $\sum_a X_a \partial_a F_\Omega(X) = 4 F_\Omega(X)$, and equivariance of the gradient and
   singular locus under the $2$-torsion action (`cobleQuarticDeriv_twoTorsion_equiv`,
   `cobleQuarticDeriv_eq_zero_twoTorsion_iff`).

## Main declarations

- `AlgebraicGeometry.thetaCharOfFin64`, `AlgebraicGeometry.fin64OfThetaChar`,
  `AlgebraicGeometry.thetaCharFin64Equiv`.
- `AlgebraicGeometry.IsAronholdSystem`, `AlgebraicGeometry.weberReducedCol`,
  `AlgebraicGeometry.isAronholdSystem_weberReducedCol`, `AlgebraicGeometry.aronholdBasisEquiv`.
- `AlgebraicGeometry.cobleQuartic`, `AlgebraicGeometry.cobleQuartic_smul`,
  `AlgebraicGeometry.cobleQuartic_shift_inv`, `AlgebraicGeometry.cobleQuartic_sign_inv`,
  `AlgebraicGeometry.cobleQuarticDeriv`, `AlgebraicGeometry.cobleQuartic_euler`,
  `AlgebraicGeometry.cobleQuarticDeriv_twoTorsion_equiv`,
  `AlgebraicGeometry.cobleQuarticDeriv_eq_zero_twoTorsion_iff`.
-/

public section

namespace AlgebraicGeometry

open scoped BigOperators

/-! ### Binary Indexing of Genus-3 Theta Characteristics -/

section BinaryIndexing

/-- Convert a binary index `k : Fin 64` with bits `k = ∑ j, c_j 2^j` to the genus-$3$ theta
characteristic `((c_3, c_4, c_5), (c_0, c_1, c_2))`. -/
def thetaCharOfFin64 (k : Fin 64) : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
  (fun i : Fin 3 ↦ ((k.val / 2 ^ (i.val + 3) % 2 : ℕ) : ZMod 2),
   fun i : Fin 3 ↦ ((k.val / 2 ^ i.val % 2 : ℕ) : ZMod 2))

/-- Unfolding identity for `thetaCharOfFin64`. -/
theorem thetaCharOfFin64_def (k : Fin 64) :
    thetaCharOfFin64 k =
      (fun i : Fin 3 ↦ ((k.val / 2 ^ (i.val + 3) % 2 : ℕ) : ZMod 2),
       fun i : Fin 3 ↦ ((k.val / 2 ^ i.val % 2 : ℕ) : ZMod 2)) := (rfl)

/-- Convert a genus-$3$ theta characteristic `(a, b)` back to its binary index `Fin 64`. -/
def fin64OfThetaChar (c : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Fin 64 :=
  ⟨(c.2 0).val + 2 * (c.2 1).val + 4 * (c.2 2).val +
      8 * (c.1 0).val + 16 * (c.1 1).val + 32 * (c.1 2).val, by
    have h0 : (c.2 0).val < 2 := ZMod.val_lt _
    have h1 : (c.2 1).val < 2 := ZMod.val_lt _
    have h2 : (c.2 2).val < 2 := ZMod.val_lt _
    have h3 : (c.1 0).val < 2 := ZMod.val_lt _
    have h4 : (c.1 1).val < 2 := ZMod.val_lt _
    have h5 : (c.1 2).val < 2 := ZMod.val_lt _
    omega⟩

private lemma bit_extract_zmod2 (b₀ b₁ b₂ a₀ a₁ a₂ : ZMod 2) :
    let n := b₀.val + 2 * b₁.val + 4 * b₂.val + 8 * a₀.val + 16 * a₁.val + 32 * a₂.val
    (((n / 1 % 2 : ℕ) : ZMod 2) = b₀) ∧
    (((n / 2 % 2 : ℕ) : ZMod 2) = b₁) ∧
    (((n / 4 % 2 : ℕ) : ZMod 2) = b₂) ∧
    (((n / 8 % 2 : ℕ) : ZMod 2) = a₀) ∧
    (((n / 16 % 2 : ℕ) : ZMod 2) = a₁) ∧
    (((n / 32 % 2 : ℕ) : ZMod 2) = a₂) := by
  have hb0 := ZMod.val_lt b₀
  have hb1 := ZMod.val_lt b₁
  have hb2 := ZMod.val_lt b₂
  have ha0 := ZMod.val_lt a₀
  have ha1 := ZMod.val_lt a₁
  have ha2 := ZMod.val_lt a₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply ZMod.val_injective
      rw [ZMod.val_natCast]
      omega

/-- Equivalence `Fin 64 ≃ (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)` encoding Weber's binary
numbering. -/
def thetaCharFin64Equiv : Fin 64 ≃ (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) where
  toFun := thetaCharOfFin64
  invFun := fin64OfThetaChar
  left_inv k := by
    fin_cases k <;> decide
  right_inv c := by
    rcases c with ⟨a, b⟩
    have h := bit_extract_zmod2 (b 0) (b 1) (b 2) (a 0) (a 1) (a 2)
    ext i
    · fin_cases i
      · exact h.2.2.2.1
      · exact h.2.2.2.2.1
      · exact h.2.2.2.2.2
    · fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1

@[simp, grind =]
lemma thetaCharFin64Equiv_apply (k : Fin 64) :
    thetaCharFin64Equiv k = thetaCharOfFin64 k := (rfl)

@[simp, grind =]
lemma thetaCharFin64Equiv_symm_apply (c : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    thetaCharFin64Equiv.symm c = fin64OfThetaChar c := (rfl)

/-- Helper: build a vector in `Fin 3 → ZMod 2` from three entries. -/
def vec3 (x₀ x₁ x₂ : ZMod 2) : Fin 3 → ZMod 2 :=
  ![x₀, x₁, x₂]

/-- Unfolding identity for `vec3`. -/
theorem vec3_def (x₀ x₁ x₂ : ZMod 2) : vec3 x₀ x₁ x₂ = ![x₀, x₁, x₂] := (rfl)

@[simp, grind =]
lemma vec3_zero (x₀ x₁ x₂ : ZMod 2) : vec3 x₀ x₁ x₂ 0 = x₀ := (rfl)

@[simp, grind =]
lemma vec3_one (x₀ x₁ x₂ : ZMod 2) : vec3 x₀ x₁ x₂ 1 = x₁ := (rfl)

@[simp, grind =]
lemma vec3_two (x₀ x₁ x₂ : ZMod 2) : vec3 x₀ x₁ x₂ 2 = x₂ := (rfl)

end BinaryIndexing

/-! ### Aronhold Systems and Weber's 6 × 7 System -/

section AronholdSystems

/-- A $7$-tuple `L : Fin 7 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)` is an Aronhold system if
every `L i` is an odd theta characteristic, all pairwise sums `L i + L j` (`i ≠ j`) are odd
(i.e. `symplecticPairing2 3 (L i) (L j) = 1`), and `∑ i, L i = 0`. -/
def IsAronholdSystem (L : Fin 7 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Prop :=
  (∀ i : Fin 7, IsOddThetaChar 3 (L i)) ∧
  (∀ i j : Fin 7, i ≠ j → symplecticPairing2 3 (L i) (L j) = 1) ∧
  (∑ i : Fin 7, L i = 0)

/-- Unfolding identity for `IsAronholdSystem`. -/
theorem isAronholdSystem_def (L : Fin 7 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    IsAronholdSystem L =
      ((∀ i : Fin 7, IsOddThetaChar 3 (L i)) ∧
       (∀ i j : Fin 7, i ≠ j → symplecticPairing2 3 (L i) (L j) = 1) ∧
       (∑ i : Fin 7, L i = 0)) := (rfl)

@[simp, grind =]
lemma isAronholdSystem_iff (L : Fin 7 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    IsAronholdSystem L ↔
      (∀ i : Fin 7, IsOddThetaChar 3 (L i)) ∧
      (∀ i j : Fin 7, i ≠ j → symplecticPairing2 3 (L i) (L j) = 1) ∧
      (∑ i : Fin 7, L i = 0) := Iff.rfl

/-- Every triple sum `L i + L j + L k` of distinct elements of an Aronhold system is an even theta
characteristic (`Arf(L i + L j + L k) = 0`). -/
theorem IsAronholdSystem.isEvenThetaChar_add_add_add
    {L : Fin 7 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)} (hL : IsAronholdSystem L)
    {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsEvenThetaChar 3 (L i + L j + L k) := by
  rcases hL with ⟨hodd, hpair, _⟩
  rw [isEvenThetaChar_iff, arfInvariant_add, arfInvariant_add, symplecticPairing2_add_left,
    (isOddThetaChar_iff ..).mp (hodd i), (isOddThetaChar_iff ..).mp (hodd j),
    (isOddThetaChar_iff ..).mp (hodd k), hpair i j hij, hpair i k hik, hpair j k hjk]
  decide

/-- Weber's $6 \times 7$ $(0, 1)$-matrix whose columns are the reduced characteristics
`(L₁ - δ, ..., L₇ - δ)` in the symplectic basis `(E₁, ..., E₆)`:
`[1,0,0,1,1,1,0; 1,0,1,0,0,1,1; 1,1,1,1,0,0,0; 1,0,0,1,1,0,1; 1,1,0,0,0,1,1; 1,1,1,0,1,0,0]`. -/
def weberReducedCol : Fin 7 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)
  | 0 => (vec3 1 1 1, vec3 1 1 1)
  | 1 => (vec3 0 0 1, vec3 0 1 1)
  | 2 => (vec3 0 1 1, vec3 0 0 1)
  | 3 => (vec3 1 0 1, vec3 1 0 0)
  | 4 => (vec3 1 0 0, vec3 1 0 1)
  | 5 => (vec3 1 1 0, vec3 0 1 0)
  | 6 => (vec3 0 1 0, vec3 1 1 0)

/-- Weber's $7$-tuple `weberReducedCol` of reduced characteristics forms a canonical Aronhold
system of $7$ odd genus-$3$ theta characteristics (with base characteristic $\delta = 0$). -/
theorem isAronholdSystem_weberReducedCol : IsAronholdSystem weberReducedCol := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp only [isOddThetaChar_iff, arfInvariant_apply, Fin.sum_univ_three, weberReducedCol,
        vec3_zero, vec3_one, vec3_two] <;>
      decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | (simp only [symplecticPairing2_apply, Fin.sum_univ_three, weberReducedCol,
           vec3_zero, vec3_one, vec3_two]; decide)
  · ext k
    · fin_cases k <;> decide
    · fin_cases k <;> decide

end AronholdSystems

section AronholdBasis

variable {G : Type*} [AddCommGroup G]

/-- Explicit $2$-torsion basis reconstruction from an Aronhold system: given an additive group `G`
of exponent $2$ (`∀ x, x + x = 0`), a base point `δ` and $6$ basis elements `E : Fin 6 → G`
determine $7$ Aronhold elements `L₀, ..., L₆` via Weber's $6 \times 7$ matrix
`M = [1,0,0,1,1,1,0; 1,0,1,0,0,1,1; 1,1,1,1,0,0,0; 1,0,0,1,1,0,1; 1,1,0,0,0,1,1; 1,1,1,0,1,0,0]`,
and conversely `(δ, E)` is uniquely recovered by explicit $L$-combinations. -/
theorem aronhold_basis_recovery (h2 : ∀ x : G, x + x = 0)
    (δ : G) (E : Fin 6 → G) :
    let L₀ := δ + E 0 + E 1 + E 2 + E 3 + E 4 + E 5
    let L₁ := δ + E 2 + E 4 + E 5
    let L₂ := δ + E 1 + E 2 + E 5
    let L₃ := δ + E 0 + E 2 + E 3
    let L₄ := δ + E 0 + E 3 + E 5
    let L₅ := δ + E 0 + E 1 + E 4
    let L₆ := δ + E 1 + E 3 + E 4
    (δ = L₀ + L₁ + L₂ + L₃ + L₄ + L₅ + L₆) ∧
    (E 0 = L₀ + L₃ + L₄ + L₆) ∧
    (E 1 = L₀ + L₁ + L₅ + L₆) ∧
    (E 2 = L₀ + L₁ + L₂ + L₄) ∧
    (E 3 = L₀ + L₃ + L₄ + L₅) ∧
    (E 4 = L₀ + L₂ + L₅ + L₆) ∧
    (E 5 = L₀ + L₁ + L₂ + L₃) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum :
        (δ + E 0 + E 1 + E 2 + E 3 + E 4 + E 5) + (δ + E 2 + E 4 + E 5) + (δ + E 1 + E 2 + E 5) +
          (δ + E 0 + E 2 + E 3) + (δ + E 0 + E 3 + E 5) + (δ + E 0 + E 1 + E 4) +
          (δ + E 1 + E 3 + E 4) =
        δ + ((δ + δ) + (δ + δ) + (δ + δ)) +
          ((E 0 + E 0) + (E 0 + E 0)) + ((E 1 + E 1) + (E 1 + E 1)) +
          ((E 2 + E 2) + (E 2 + E 2)) + ((E 3 + E 3) + (E 3 + E 3)) +
          ((E 4 + E 4) + (E 4 + E 4)) + ((E 5 + E 5) + (E 5 + E 5)) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (δ + E 0 + E 1 + E 2 + E 3 + E 4 + E 5) + (δ + E 0 + E 2 + E 3) +
          (δ + E 0 + E 3 + E 5) + (δ + E 1 + E 3 + E 4) =
        E 0 + ((δ + δ) + (δ + δ)) + (E 0 + E 0) + (E 1 + E 1) + (E 2 + E 2) +
          ((E 3 + E 3) + (E 3 + E 3)) + (E 4 + E 4) + (E 5 + E 5) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (δ + E 0 + E 1 + E 2 + E 3 + E 4 + E 5) + (δ + E 2 + E 4 + E 5) +
          (δ + E 0 + E 1 + E 4) + (δ + E 1 + E 3 + E 4) =
        E 1 + ((δ + δ) + (δ + δ)) + (E 0 + E 0) + (E 1 + E 1) + (E 2 + E 2) +
          (E 3 + E 3) + ((E 4 + E 4) + (E 4 + E 4)) + (E 5 + E 5) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (δ + E 0 + E 1 + E 2 + E 3 + E 4 + E 5) + (δ + E 2 + E 4 + E 5) +
          (δ + E 1 + E 2 + E 5) + (δ + E 0 + E 3 + E 5) =
        E 2 + ((δ + δ) + (δ + δ)) + (E 0 + E 0) + (E 1 + E 1) + (E 2 + E 2) +
          (E 3 + E 3) + (E 4 + E 4) + ((E 5 + E 5) + (E 5 + E 5)) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (δ + E 0 + E 1 + E 2 + E 3 + E 4 + E 5) + (δ + E 0 + E 2 + E 3) +
          (δ + E 0 + E 3 + E 5) + (δ + E 0 + E 1 + E 4) =
        E 3 + ((δ + δ) + (δ + δ)) + ((E 0 + E 0) + (E 0 + E 0)) + (E 1 + E 1) +
          (E 2 + E 2) + (E 3 + E 3) + (E 4 + E 4) + (E 5 + E 5) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (δ + E 0 + E 1 + E 2 + E 3 + E 4 + E 5) + (δ + E 1 + E 2 + E 5) +
          (δ + E 0 + E 1 + E 4) + (δ + E 1 + E 3 + E 4) =
        E 4 + ((δ + δ) + (δ + δ)) + (E 0 + E 0) + ((E 1 + E 1) + (E 1 + E 1)) +
          (E 2 + E 2) + (E 3 + E 3) + (E 4 + E 4) + (E 5 + E 5) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (δ + E 0 + E 1 + E 2 + E 3 + E 4 + E 5) + (δ + E 2 + E 4 + E 5) +
          (δ + E 1 + E 2 + E 5) + (δ + E 0 + E 2 + E 3) =
        E 5 + ((δ + δ) + (δ + δ)) + (E 0 + E 0) + (E 1 + E 1) +
          ((E 2 + E 2) + (E 2 + E 2)) + (E 3 + E 3) + (E 4 + E 4) + (E 5 + E 5) := by abel
    rw [hsum]
    simp only [h2, add_zero]

/-- Converse $2$-torsion Aronhold reconstruction: any $7$ elements `L : Fin 7 → G` in a
$2$-torsion group reconstruct `L_i = δ + ∑ M_{ij} E_j` from the explicit formulas for
`(δ, E₀, ..., E₅)`. -/
theorem aronhold_basis_forward (h2 : ∀ x : G, x + x = 0)
    (L : Fin 7 → G) :
    let δ := L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6
    let E₀ := L 0 + L 3 + L 4 + L 6
    let E₁ := L 0 + L 1 + L 5 + L 6
    let E₂ := L 0 + L 1 + L 2 + L 4
    let E₃ := L 0 + L 3 + L 4 + L 5
    let E₄ := L 0 + L 2 + L 5 + L 6
    let E₅ := L 0 + L 1 + L 2 + L 3
    (L 0 = δ + E₀ + E₁ + E₂ + E₃ + E₄ + E₅) ∧
    (L 1 = δ + E₂ + E₄ + E₅) ∧
    (L 2 = δ + E₁ + E₂ + E₅) ∧
    (L 3 = δ + E₀ + E₂ + E₃) ∧
    (L 4 = δ + E₀ + E₃ + E₅) ∧
    (L 5 = δ + E₀ + E₁ + E₄) ∧
    (L 6 = δ + E₁ + E₃ + E₄) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum :
        (L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6) + (L 0 + L 3 + L 4 + L 6) +
          (L 0 + L 1 + L 5 + L 6) + (L 0 + L 1 + L 2 + L 4) + (L 0 + L 3 + L 4 + L 5) +
          (L 0 + L 2 + L 5 + L 6) + (L 0 + L 1 + L 2 + L 3) =
        L 0 + ((L 0 + L 0) + (L 0 + L 0) + (L 0 + L 0)) +
          ((L 1 + L 1) + (L 1 + L 1)) + ((L 2 + L 2) + (L 2 + L 2)) +
          ((L 3 + L 3) + (L 3 + L 3)) + ((L 4 + L 4) + (L 4 + L 4)) +
          ((L 5 + L 5) + (L 5 + L 5)) + ((L 6 + L 6) + (L 6 + L 6)) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6) + (L 0 + L 1 + L 2 + L 4) +
          (L 0 + L 2 + L 5 + L 6) + (L 0 + L 1 + L 2 + L 3) =
        L 1 + ((L 0 + L 0) + (L 0 + L 0)) + (L 1 + L 1) + ((L 2 + L 2) + (L 2 + L 2)) +
          (L 3 + L 3) + (L 4 + L 4) + (L 5 + L 5) + (L 6 + L 6) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6) + (L 0 + L 1 + L 5 + L 6) +
          (L 0 + L 1 + L 2 + L 4) + (L 0 + L 1 + L 2 + L 3) =
        L 2 + ((L 0 + L 0) + (L 0 + L 0)) + ((L 1 + L 1) + (L 1 + L 1)) + (L 2 + L 2) +
          (L 3 + L 3) + (L 4 + L 4) + (L 5 + L 5) + (L 6 + L 6) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6) + (L 0 + L 3 + L 4 + L 6) +
          (L 0 + L 1 + L 2 + L 4) + (L 0 + L 3 + L 4 + L 5) =
        L 3 + ((L 0 + L 0) + (L 0 + L 0)) + (L 1 + L 1) + (L 2 + L 2) +
          (L 3 + L 3) + ((L 4 + L 4) + (L 4 + L 4)) + (L 5 + L 5) + (L 6 + L 6) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6) + (L 0 + L 3 + L 4 + L 6) +
          (L 0 + L 3 + L 4 + L 5) + (L 0 + L 1 + L 2 + L 3) =
        L 4 + ((L 0 + L 0) + (L 0 + L 0)) + (L 1 + L 1) + (L 2 + L 2) +
          ((L 3 + L 3) + (L 3 + L 3)) + (L 4 + L 4) + (L 5 + L 5) + (L 6 + L 6) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6) + (L 0 + L 3 + L 4 + L 6) +
          (L 0 + L 1 + L 5 + L 6) + (L 0 + L 2 + L 5 + L 6) =
        L 5 + ((L 0 + L 0) + (L 0 + L 0)) + (L 1 + L 1) + (L 2 + L 2) + (L 3 + L 3) +
          (L 4 + L 4) + (L 5 + L 5) + ((L 6 + L 6) + (L 6 + L 6)) := by abel
    rw [hsum]
    simp only [h2, add_zero]
  · have hsum :
        (L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6) + (L 0 + L 1 + L 5 + L 6) +
          (L 0 + L 3 + L 4 + L 5) + (L 0 + L 2 + L 5 + L 6) =
        L 6 + ((L 0 + L 0) + (L 0 + L 0)) + (L 1 + L 1) + (L 2 + L 2) + (L 3 + L 3) +
          (L 4 + L 4) + ((L 5 + L 5) + (L 5 + L 5)) + (L 6 + L 6) := by abel
    rw [hsum]
    simp only [h2, add_zero]

/-- The additive equivalence `(G × (Fin 6 → G)) ≃+ (Fin 7 → G)` associated to Weber's
$6 \times 7$ Aronhold matrix over any $2$-torsion additive commutative group `G`
(`∀ x : G, x + x = 0`), mapping `(δ, E)` to the $7$-tuple `L` and inverting via the explicit
$L$-combinations. -/
def aronholdBasisEquiv (h2 : ∀ x : G, x + x = 0) :
    (G × (Fin 6 → G)) ≃+ (Fin 7 → G) where
  toFun p := ![
    p.1 + p.2 0 + p.2 1 + p.2 2 + p.2 3 + p.2 4 + p.2 5,
    p.1 + p.2 2 + p.2 4 + p.2 5,
    p.1 + p.2 1 + p.2 2 + p.2 5,
    p.1 + p.2 0 + p.2 2 + p.2 3,
    p.1 + p.2 0 + p.2 3 + p.2 5,
    p.1 + p.2 0 + p.2 1 + p.2 4,
    p.1 + p.2 1 + p.2 3 + p.2 4]
  invFun L :=
    (L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6,
     ![L 0 + L 3 + L 4 + L 6,
       L 0 + L 1 + L 5 + L 6,
       L 0 + L 1 + L 2 + L 4,
       L 0 + L 3 + L 4 + L 5,
       L 0 + L 2 + L 5 + L 6,
       L 0 + L 1 + L 2 + L 3])
  left_inv p := by
    rcases p with ⟨δ, E⟩
    have h := aronhold_basis_recovery h2 δ E
    refine Prod.ext h.1.symm ?_
    ext i
    fin_cases i
    · exact h.2.1.symm
    · exact h.2.2.1.symm
    · exact h.2.2.2.1.symm
    · exact h.2.2.2.2.1.symm
    · exact h.2.2.2.2.2.1.symm
    · exact h.2.2.2.2.2.2.symm
  right_inv L := by
    have h := aronhold_basis_forward h2 L
    ext i
    fin_cases i
    · exact h.1.symm
    · exact h.2.1.symm
    · exact h.2.2.1.symm
    · exact h.2.2.2.1.symm
    · exact h.2.2.2.2.1.symm
    · exact h.2.2.2.2.2.1.symm
    · exact h.2.2.2.2.2.2.symm
  map_add' p q := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      abel

@[simp, grind =]
lemma aronholdBasisEquiv_apply (h2 : ∀ x : G, x + x = 0) (p : G × (Fin 6 → G)) :
    aronholdBasisEquiv h2 p = ![
      p.1 + p.2 0 + p.2 1 + p.2 2 + p.2 3 + p.2 4 + p.2 5,
      p.1 + p.2 2 + p.2 4 + p.2 5,
      p.1 + p.2 1 + p.2 2 + p.2 5,
      p.1 + p.2 0 + p.2 2 + p.2 3,
      p.1 + p.2 0 + p.2 3 + p.2 5,
      p.1 + p.2 0 + p.2 1 + p.2 4,
      p.1 + p.2 1 + p.2 3 + p.2 4] := (rfl)

@[simp, grind =]
lemma aronholdBasisEquiv_symm_apply (h2 : ∀ x : G, x + x = 0) (L : Fin 7 → G) :
    (aronholdBasisEquiv h2).symm L =
      (L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6,
       ![L 0 + L 3 + L 4 + L 6,
         L 0 + L 1 + L 5 + L 6,
         L 0 + L 1 + L 2 + L 4,
         L 0 + L 3 + L 4 + L 5,
         L 0 + L 2 + L 5 + L 6,
         L 0 + L 1 + L 2 + L 3]) := (rfl)

end AronholdBasis

/-! ### Coble's Genus-3 Kummer Quartic -/

section CobleQuartic

variable {R : Type*} [CommRing R]

private lemma zmod2_add_self_local (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma vec3_add_self (a : Fin 3 → ZMod 2) : a + a = 0 := by
  ext i
  exact zmod2_add_self_local (a i)

/-- The fourth-power sum invariant `M₀(X) = ∑ a, X a ^ 4` on `8` homogeneous coordinates
`X : (Fin 3 → ZMod 2) → R`. -/
def cobleFourthPowerSum (X : (Fin 3 → ZMod 2) → R) : R :=
  ∑ a : Fin 3 → ZMod 2, (X a) ^ 4

/-- Unfolding identity for `cobleFourthPowerSum`. -/
theorem cobleFourthPowerSum_def (X : (Fin 3 → ZMod 2) → R) :
    cobleFourthPowerSum X = ∑ a : Fin 3 → ZMod 2, (X a) ^ 4 := (rfl)

/-- Quadratic-pair invariant `P_u(X) = ∑ a, X a ^ 2 * X (a + u) ^ 2` for
`u : Fin 3 → ZMod 2`. -/
def coblePairSum (u : Fin 3 → ZMod 2) (X : (Fin 3 → ZMod 2) → R) : R :=
  ∑ a : Fin 3 → ZMod 2, (X a) ^ 2 * (X (a + u)) ^ 2

/-- Unfolding identity for `coblePairSum`. -/
theorem coblePairSum_def (u : Fin 3 → ZMod 2) (X : (Fin 3 → ZMod 2) → R) :
    coblePairSum u X = ∑ a : Fin 3 → ZMod 2, (X a) ^ 2 * (X (a + u)) ^ 2 := (rfl)

/-- The 4-coordinate product associated to a rank-$2$ subgroup `H = {0, u, v, u + v}` of
`(Fin 3 → ZMod 2)`: `Q_{u, v}(X) = ∑ a, X a * X (a + u) * X (a + v) * X (a + u + v)`. -/
def cobleQuadSum (u v : Fin 3 → ZMod 2) (X : (Fin 3 → ZMod 2) → R) : R :=
  ∑ a : Fin 3 → ZMod 2, X a * X (a + u) * X (a + v) * X (a + u + v)

/-- Unfolding identity for `cobleQuadSum`. -/
theorem cobleQuadSum_def (u v : Fin 3 → ZMod 2) (X : (Fin 3 → ZMod 2) → R) :
    cobleQuadSum u v X =
      ∑ a : Fin 3 → ZMod 2, X a * X (a + u) * X (a + v) * X (a + u + v) := (rfl)

/-- General Coble genus-$3$ Kummer quartic polynomial built from coefficients `c₀ : R`,
`cPair : (Fin 3 → ZMod 2) → R`, and
`cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R`. -/
def cobleQuartic (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R) (X : (Fin 3 → ZMod 2) → R) : R :=
  c₀ * cobleFourthPowerSum X +
    (∑ u : Fin 3 → ZMod 2, cPair u * coblePairSum u X) +
    (∑ u : Fin 3 → ZMod 2, ∑ v : Fin 3 → ZMod 2, cQuad u v * cobleQuadSum u v X)

/-- Unfolding identity for `cobleQuartic`. -/
theorem cobleQuartic_def (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R) (X : (Fin 3 → ZMod 2) → R) :
    cobleQuartic c₀ cPair cQuad X =
      c₀ * cobleFourthPowerSum X +
        (∑ u : Fin 3 → ZMod 2, cPair u * coblePairSum u X) +
        (∑ u : Fin 3 → ZMod 2,
          ∑ v : Fin 3 → ZMod 2, cQuad u v * cobleQuadSum u v X) := (rfl)

/-- Homogeneity of degree `4` for `cobleQuartic`: `F(λ • X) = λ^4 * F(X)`. -/
theorem cobleQuartic_smul (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R)
    (lam : R) (X : (Fin 3 → ZMod 2) → R) :
    cobleQuartic c₀ cPair cQuad (fun a ↦ lam * X a) =
      lam ^ 4 * cobleQuartic c₀ cPair cQuad X := by
  have h1 : cobleFourthPowerSum (fun a ↦ lam * X a) = lam ^ 4 * cobleFourthPowerSum X := by
    simp only [cobleFourthPowerSum_def, mul_pow, Finset.mul_sum]
  have h2 : ∀ u, coblePairSum u (fun a ↦ lam * X a) = lam ^ 4 * coblePairSum u X := by
    intro u
    simp only [coblePairSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have h3 : ∀ u v, cobleQuadSum u v (fun a ↦ lam * X a) = lam ^ 4 * cobleQuadSum u v X := by
    intro u v
    simp only [cobleQuadSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  simp only [cobleQuartic_def, h1, h2, h3]
  simp only [mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · ring
    · refine Finset.sum_congr rfl fun u _ ↦ by ring
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Index-translation invariance of `cobleQuartic`: replacing `X a` by `X (a + s)` leaves
`cobleQuartic` unchanged for every `s ∈ (Fin 3 → ZMod 2)`. -/
theorem cobleQuartic_shift_inv (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R)
    (s : Fin 3 → ZMod 2) (X : (Fin 3 → ZMod 2) → R) :
    cobleQuartic c₀ cPair cQuad (fun a ↦ X (a + s)) = cobleQuartic c₀ cPair cQuad X := by
  have h1 : cobleFourthPowerSum (fun a ↦ X (a + s)) = cobleFourthPowerSum X :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ ↦ rfl)
  have h2 : ∀ u, coblePairSum u (fun a ↦ X (a + s)) = coblePairSum u X := by
    intro u
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun a ↦ ?_
    dsimp only
    have hadd : a + u + s = a + s + u := by ext i; simp only [Pi.add_apply]; ring
    rw [hadd]
    rfl
  have h3 : ∀ u v, cobleQuadSum u v (fun a ↦ X (a + s)) = cobleQuadSum u v X := by
    intro u v
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun a ↦ ?_
    dsimp only
    have hadd1 : a + u + s = a + s + u := by ext i; simp only [Pi.add_apply]; ring
    have hadd2 : a + v + s = a + s + v := by ext i; simp only [Pi.add_apply]; ring
    have hadd3 : a + u + v + s = a + s + u + v := by ext i; simp only [Pi.add_apply]; ring
    rw [hadd1, hadd2, hadd3]
    rfl
  simp only [cobleQuartic_def, h1, h2, h3]

/-- Sign-character invariance of `cobleQuartic`: replacing `X a` by `walshSign R 3 t a * X a`
leaves `cobleQuartic` unchanged for every `t ∈ (Fin 3 → ZMod 2)`. -/
theorem cobleQuartic_sign_inv (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R)
    (t : Fin 3 → ZMod 2) (X : (Fin 3 → ZMod 2) → R) :
    cobleQuartic c₀ cPair cQuad (fun a ↦ walshSign R 3 t a * X a) =
      cobleQuartic c₀ cPair cQuad X := by
  have hsq : ∀ a : Fin 3 → ZMod 2, (walshSign R 3 t a) ^ 2 = 1 := fun a ↦ by
    rw [sq, walshSign_mul_self]
  have hfour : ∀ a : Fin 3 → ZMod 2, (walshSign R 3 t a) ^ 4 = 1 := fun a ↦ by
    calc
      (walshSign R 3 t a) ^ 4 = ((walshSign R 3 t a) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hsq a, one_pow]
  have h1 : cobleFourthPowerSum (fun a ↦ walshSign R 3 t a * X a) = cobleFourthPowerSum X := by
    simp only [cobleFourthPowerSum_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_pow, hfour a, one_mul]
  have h2 : ∀ u, coblePairSum u (fun a ↦ walshSign R 3 t a * X a) = coblePairSum u X := by
    intro u
    simp only [coblePairSum_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_pow, mul_pow, hsq a, hsq (a + u), one_mul, one_mul]
  have h3 : ∀ u v, cobleQuadSum u v (fun a ↦ walshSign R 3 t a * X a) = cobleQuadSum u v X := by
    intro u v
    simp only [cobleQuadSum_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hprod :
        walshSign R 3 t a * walshSign R 3 t (a + u) *
          walshSign R 3 t (a + v) * walshSign R 3 t (a + u + v) = 1 := by
      rw [← walshSign_add_right, ← walshSign_add_right, ← walshSign_add_right]
      have hzero : a + (a + u) + (a + v) + (a + u + v) = 0 := by
        ext i
        simp only [Pi.add_apply, Pi.zero_apply]
        calc
          a i + (a i + u i) + (a i + v i) + (a i + u i + v i)
            = (a i + a i) + (a i + a i) + (u i + u i) + (v i + v i) := by ring
          _ = 0 := by simp only [zmod2_add_self_local]
      rw [hzero, walshSign_zero_right]
    calc
      walshSign R 3 t a * X a * (walshSign R 3 t (a + u) * X (a + u)) *
          (walshSign R 3 t (a + v) * X (a + v)) *
          (walshSign R 3 t (a + u + v) * X (a + u + v))
        = (walshSign R 3 t a * walshSign R 3 t (a + u) *
            walshSign R 3 t (a + v) * walshSign R 3 t (a + u + v)) *
          (X a * X (a + u) * X (a + v) * X (a + u + v)) := by ring
      _ = X a * X (a + u) * X (a + v) * X (a + u + v) := by rw [hprod, one_mul]
  simp only [cobleQuartic_def, h1, h2, h3]

/-- Combined $2$-torsion theta-group invariance of Coble's quartic:
`F((s, t) · X) = F(X)` where `((s, t) · X)_a = (-1)^{t · a} X_{a + s}`. -/
theorem cobleQuartic_twoTorsion_inv (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R)
    (s t : Fin 3 → ZMod 2) (X : (Fin 3 → ZMod 2) → R) :
    cobleQuartic c₀ cPair cQuad (fun a ↦ walshSign R 3 t a * X (a + s)) =
      cobleQuartic c₀ cPair cQuad X := by
  rw [cobleQuartic_sign_inv c₀ cPair cQuad t (fun a ↦ X (a + s)),
    cobleQuartic_shift_inv c₀ cPair cQuad s X]

/-- Explicit formal partial derivative `∂F/∂X_b` of Coble's quartic `cobleQuartic` with respect
to coordinate `b : Fin 3 → ZMod 2`. -/
def cobleQuarticDeriv (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R)
    (X : (Fin 3 → ZMod 2) → R) (b : Fin 3 → ZMod 2) : R :=
  c₀ * (4 * (X b) ^ 3) +
    (∑ u : Fin 3 → ZMod 2, cPair u * (4 * X b * (X (b + u)) ^ 2)) +
    (∑ u : Fin 3 → ZMod 2, ∑ v : Fin 3 → ZMod 2,
      cQuad u v * (4 * X (b + u) * X (b + v) * X (b + u + v)))

/-- Unfolding identity for `cobleQuarticDeriv`. -/
theorem cobleQuarticDeriv_def (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R)
    (X : (Fin 3 → ZMod 2) → R) (b : Fin 3 → ZMod 2) :
    cobleQuarticDeriv c₀ cPair cQuad X b =
      c₀ * (4 * (X b) ^ 3) +
        (∑ u : Fin 3 → ZMod 2, cPair u * (4 * X b * (X (b + u)) ^ 2)) +
        (∑ u : Fin 3 → ZMod 2, ∑ v : Fin 3 → ZMod 2,
          cQuad u v * (4 * X (b + u) * X (b + v) * X (b + u + v))) := (rfl)

/-- Homogeneity of degree `3` for `cobleQuarticDeriv`: `∂_b F(λ • X) = λ^3 * ∂_b F(X)`. -/
theorem cobleQuarticDeriv_smul (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R)
    (lam : R) (X : (Fin 3 → ZMod 2) → R) (b : Fin 3 → ZMod 2) :
    cobleQuarticDeriv c₀ cPair cQuad (fun a ↦ lam * X a) b =
      lam ^ 3 * cobleQuarticDeriv c₀ cPair cQuad X b := by
  simp only [cobleQuarticDeriv_def, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · ring
    · refine Finset.sum_congr rfl fun u _ ↦ by ring
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Euler's homogeneous function identity for Coble's quartic:
`∑ b, X b * ∂_b F(X) = 4 * F(X)`. -/
theorem cobleQuartic_euler (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R)
    (X : (Fin 3 → ZMod 2) → R) :
    (∑ b : Fin 3 → ZMod 2, X b * cobleQuarticDeriv c₀ cPair cQuad X b) =
      4 * cobleQuartic c₀ cPair cQuad X := by
  simp only [cobleQuarticDeriv_def, cobleQuartic_def, cobleFourthPowerSum_def,
    coblePairSum_def, cobleQuadSum_def, mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ by ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Equivariance of the gradient `cobleQuarticDeriv` under the $2$-torsion theta-group action
`((s, t) · X)_a = (-1)^{t · a} X_{a + s}`:
`∂_b F((s, t) · X) = (-1)^{t · b} ∂_{b + s} F(X)`. -/
theorem cobleQuarticDeriv_twoTorsion_equiv (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R)
    (s t : Fin 3 → ZMod 2) (X : (Fin 3 → ZMod 2) → R) (b : Fin 3 → ZMod 2) :
    cobleQuarticDeriv c₀ cPair cQuad (fun a ↦ walshSign R 3 t a * X (a + s)) b =
      walshSign R 3 t b * cobleQuarticDeriv c₀ cPair cQuad X (b + s) := by
  have hsq : ∀ a : Fin 3 → ZMod 2, (walshSign R 3 t a) ^ 2 = 1 := fun a ↦ by
    rw [sq, walshSign_mul_self]
  have hcube : (walshSign R 3 t b) ^ 3 = walshSign R 3 t b := by
    calc
      (walshSign R 3 t b) ^ 3 = (walshSign R 3 t b) ^ 2 * walshSign R 3 t b := by ring
      _ = walshSign R 3 t b := by rw [hsq b, one_mul]
  simp only [cobleQuarticDeriv_def, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · calc
        c₀ * (4 * (walshSign R 3 t b * X (b + s)) ^ 3)
          = c₀ * (4 * ((walshSign R 3 t b) ^ 3 * (X (b + s)) ^ 3)) := by rw [mul_pow]
        _ = walshSign R 3 t b * (c₀ * (4 * (X (b + s)) ^ 3)) := by rw [hcube]; ring
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hadd : b + u + s = b + s + u := by ext i; simp only [Pi.add_apply]; ring
      rw [hadd, mul_pow, hsq (b + u), one_mul]
      ring
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hadd1 : b + u + s = b + s + u := by ext i; simp only [Pi.add_apply]; ring
    have hadd2 : b + v + s = b + s + v := by ext i; simp only [Pi.add_apply]; ring
    have hadd3 : b + u + v + s = b + s + u + v := by ext i; simp only [Pi.add_apply]; ring
    have hsign :
        walshSign R 3 t (b + u) * walshSign R 3 t (b + v) *
          walshSign R 3 t (b + u + v) = walshSign R 3 t b := by
      rw [← walshSign_add_right, ← walshSign_add_right]
      congr 1
      ext i
      simp only [Pi.add_apply]
      calc
        b i + u i + (b i + v i) + (b i + u i + v i)
          = b i + ((b i + b i) + (u i + u i) + (v i + v i)) := by ring
        _ = b i := by simp only [zmod2_add_self_local, add_zero]
    rw [hadd1, hadd2, hadd3]
    calc
      cQuad u v *
          (4 * (walshSign R 3 t (b + u) * X (b + s + u)) *
            (walshSign R 3 t (b + v) * X (b + s + v)) *
            (walshSign R 3 t (b + u + v) * X (b + s + u + v)))
        = (walshSign R 3 t (b + u) * walshSign R 3 t (b + v) *
            walshSign R 3 t (b + u + v)) *
          (cQuad u v * (4 * X (b + s + u) * X (b + s + v) * X (b + s + u + v))) := by ring
      _ = walshSign R 3 t b *
          (cQuad u v * (4 * X (b + s + u) * X (b + s + v) * X (b + s + u + v))) := by
            rw [hsign]

/-- Singular locus invariance of Coble's quartic under the $2$-torsion theta-group action
`((s, t) · X)_a = (-1)^{t · a} X_{a + s}`. -/
theorem cobleQuarticDeriv_eq_zero_twoTorsion_iff (c₀ : R) (cPair : (Fin 3 → ZMod 2) → R)
    (cQuad : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → R)
    (s t : Fin 3 → ZMod 2) (X : (Fin 3 → ZMod 2) → R) :
    (∀ b, cobleQuarticDeriv c₀ cPair cQuad (fun a ↦ walshSign R 3 t a * X (a + s)) b = 0) ↔
      ∀ b, cobleQuarticDeriv c₀ cPair cQuad X b = 0 := by
  constructor
  · intro h b
    have hbs := h (b + s)
    rw [cobleQuarticDeriv_twoTorsion_equiv] at hbs
    have hmul := congrArg (walshSign R 3 t (b + s) * ·) hbs
    have hss : b + s + s = b := by
      rw [add_assoc, vec3_add_self, add_zero]
    simpa only [← mul_assoc, walshSign_mul_self, one_mul, mul_zero, hss] using hmul
  · intro h b
    rw [cobleQuarticDeriv_twoTorsion_equiv, h (b + s), mul_zero]

end CobleQuartic

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Negative witness for `IsAronholdSystem`: the constant odd characteristic fails pairwise
orthogonality (`symplecticPairing2 3 c c = 0 ≠ 1`). -/
theorem exists_not_isAronholdSystem :
    ∃ L : Fin 7 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2), ¬ IsAronholdSystem L := by
  refine ⟨fun _ ↦ weberReducedCol 0, ?_⟩
  intro h
  have h01 := h.2.1 0 1 (by decide)
  rw [symplecticPairing2_self] at h01
  exact zero_ne_one h01

end Witnesses

end AlgebraicGeometry
