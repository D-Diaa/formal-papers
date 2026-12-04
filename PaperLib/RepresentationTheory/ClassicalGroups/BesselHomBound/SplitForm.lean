/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Split Hermitian Forms, Unitary Bessel Subgroups, and Generic Bessel Characters

Odd-codimension split Hermitian forms `besselForm J₀ c₀ r`, form-preserving unitary groups
`formUnitaryGroup`, Bessel unipotent radicals `besselRad`, faithful semidirect embeddings
`besselEmbed`, and generic `AddChar` / `Circle`-valued Bessel characters.

## Main definitions & results

* `formUnitaryGroup`, `unitaryGroupEquivFormUnitary`, `besselGrade`, `besselForm`, `sesqPairing`,
  `besselForm_isHermitian`, `det_besselForm`, `det_besselForm_ne_zero`,
  `besselForm_isotropic_pairing`.
* `parabolicUnip`, `besselRad`, `besselRad_det_one`, `besselRad_zero_eq_one`, `coreMat`,
  `coreMat_one_and_mul`, `coreLift`, `coreLift_injective`, `besselConj`, `besselEmbed`,
  `besselEmbed_injective`, `flagUnip`, `anchorUnip`.
* `rootRow`, `rootCol`, `rootSum`, `rootSum_mul`, `rootSum_conj`, `rootSum_flagUnip`,
  `rootSum_anchorUnip`, `besselPsi`, `besselChi`, `besselPsi_ne_one_of_nontrivial`,
  `complexBesselAddChar`, `unitaryBesselPsi`, `unitaryBesselChi`, `norm_unitaryBesselPsi`,
  `norm_unitaryBesselChi`, `unitaryBesselPsi_ne_one`.

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* P. Garrett, *Buildings and Classical Groups*, Chapman & Hall (1997).
* D. Ginzburg, S. Rallis, S. Soudry, *The Descent Map from Automorphic Representations of GL(n) to
  Classical Groups*, World Scientific (2011).
* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical $L$-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), 1–109.
-/

public section

namespace PaperLib.RepresentationTheory.ClassicalGroups.BesselHomBound

open scoped Matrix

/-! ### Section 1: Indefinite Unitary Groups, Split Hermitian Forms, and Bessel Subgroups -/

/-- Subgroup `U(J) ≤ GL_ι(E)` of invertible matrices preserving `J` via `gᴴ * J * g = J`. -/
@[expose] def formUnitaryGroup {E : Type*} [CommRing E] [StarRing E] {ι : Type*} [DecidableEq ι]
    [Fintype ι] (J : Matrix ι ι E) : Subgroup (Matrix.GeneralLinearGroup ι E) :=
  Subgroup.mk (Submonoid.mk (Subsemigroup.mk {g | g.valᴴ * J * g.val = J} fun {g₁ g₂} h₁ h₂ ↦ by
    change (g₁.val * g₂.val)ᴴ * J * (g₁.val * g₂.val) = J; rw [Matrix.conjTranspose_mul]
    calc g₂.valᴴ * g₁.valᴴ * J * (g₁.val * g₂.val)
        = g₂.valᴴ * (g₁.valᴴ * J * g₁.val) * g₂.val := by simp only [Matrix.mul_assoc]
      _ = J := by rw [h₁, h₂]) (by simp))
    fun {g} hg ↦ by
      change g⁻¹.valᴴ * J * g⁻¹.val = J
      calc g⁻¹.valᴴ * J * g⁻¹.val = g⁻¹.valᴴ * (g.valᴴ * J * g.val) * g⁻¹.val := by rw [hg]
        _ = (g⁻¹.valᴴ * g.valᴴ) * J * (g.val * g⁻¹.val) := by simp only [Matrix.mul_assoc]
        _ = J := by
          rw [← Matrix.conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Membership criterion for `formUnitaryGroup J`. -/
theorem mem_formUnitaryGroup {E : Type*} [CommRing E] [StarRing E] {ι : Type*} [DecidableEq ι]
    [Fintype ι] (J : Matrix ι ι E) (g : Matrix.GeneralLinearGroup ι E) :
    g ∈ formUnitaryGroup J ↔ g.valᴴ * J * g.val = J := Iff.rfl

/-- Identification of Mathlib's `Matrix.unitaryGroup ι E` with `formUnitaryGroup 1`. -/
@[expose] def unitaryGroupEquivFormUnitary (E : Type*) [CommRing E] [StarRing E] (ι : Type*)
    [DecidableEq ι] [Fintype ι] :
    Matrix.unitaryGroup ι E ≃* formUnitaryGroup (1 : Matrix ι ι E) where
  toFun U := ⟨⟨U.1, star U.1, Matrix.mem_unitaryGroup_iff.mp U.2,
    Matrix.mem_unitaryGroup_iff'.mp U.2⟩, by
    rw [mem_formUnitaryGroup, Matrix.mul_one]; exact Matrix.mem_unitaryGroup_iff'.mp U.2⟩
  invFun g := ⟨g.1.val, Matrix.mem_unitaryGroup_iff'.mpr (by
    have hg := (mem_formUnitaryGroup (1 : Matrix ι ι E) g.1).mp g.2
    rwa [Matrix.mul_one, ← Matrix.star_eq_conjTranspose] at hg)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

/-- Parabolic filtration grade on `Fin (n + 2 * r + 1)` with Levi core at grade `r`. -/
@[expose] def besselGrade (n r : ℕ) (i : Fin (n + 2 * r + 1)) : ℕ :=
  if (i : ℕ) < r then (i : ℕ) else if (i : ℕ) ≤ r + n then r else r + ((i : ℕ) - (r + n))

private theorem besselGrade_lt {n r : ℕ} {i : Fin (n + 2 * r + 1)} (hi : (i : ℕ) < r) :
    besselGrade n r i = (i : ℕ) := by rw [besselGrade, ite_eq_left hi]

private theorem besselGrade_core {n r : ℕ} {i : Fin (n + 2 * r + 1)}
    (hi : r ≤ (i : ℕ) ∧ (i : ℕ) ≤ r + n) : besselGrade n r i = r := by
  rw [besselGrade, ite_eq_right (not_lt.mpr hi.1), ite_eq_left hi.2]

private theorem besselGrade_gt {n r : ℕ} {i : Fin (n + 2 * r + 1)} (hi : r + n < (i : ℕ)) :
    besselGrade n r i = r + ((i : ℕ) - (r + n)) := by
  rw [besselGrade, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Filtration grades are weakly monotone along `Fin (n + 2 * r + 1)` and bounded above by `2 * r`.
-/
theorem besselGrade_mono (n r : ℕ) {i j : Fin (n + 2 * r + 1)} (hij : i ≤ j) :
    besselGrade n r i ≤ besselGrade n r j ∧ besselGrade n r j ≤ 2 * r := by
  have : (i : ℕ) ≤ (j : ℕ) := hij; have := j.isLt; dsimp [besselGrade]; split_ifs <;> omega

/-- Odd-codimension split Hermitian form of Witt index `≥ r` extending `(J₀, c₀)`. -/
@[expose] def besselForm {E : Type*} [Zero E] [One E] {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) E)
    (c₀ : E) (r : ℕ) : Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E := fun i j ↦
  if hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n then
    if hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n then
      J₀ ⟨(i : ℕ) - r, by omega⟩ ⟨(j : ℕ) - r, by omega⟩ else 0
  else if (i : ℕ) = r + n ∧ (j : ℕ) = r + n then c₀
  else if ((i : ℕ) < r ∧ r + n < (j : ℕ) ∧ (i : ℕ) + (j : ℕ) = n + 2 * r) ∨
      (r + n < (i : ℕ) ∧ (j : ℕ) < r ∧ (i : ℕ) + (j : ℕ) = n + 2 * r) then 1 else 0

section BesselFormHelpers
variable {E : Type*} [Zero E] [One E] {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ)

private theorem besselForm_core {i j : Fin (n + 2 * r + 1)}
    (hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n) (hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n) :
    besselForm J₀ c₀ r i j =
      J₀ ⟨(i : ℕ) - r, by omega⟩ ⟨(j : ℕ) - r, by omega⟩ := by simp [besselForm, hi, hj]

private theorem besselForm_core_out {i j : Fin (n + 2 * r + 1)}
    (h1 : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n) (h2 : ¬ (r ≤ (j : ℕ) ∧ (j : ℕ) < r + n)) :
    besselForm J₀ c₀ r i j = 0 ∧ besselForm J₀ c₀ r j i = 0 :=
  ⟨by simp [besselForm, h1, h2], by dsimp [besselForm]; split_ifs <;> first | rfl | omega⟩

private theorem besselForm_aniso_row {i : Fin (n + 2 * r + 1)} (hi : (i : ℕ) = r + n)
    (j : Fin (n + 2 * r + 1)) : besselForm J₀ c₀ r i j = if (j : ℕ) = r + n then c₀ else 0 := by
  dsimp [besselForm]; split_ifs <;> first | rfl | omega

private theorem besselForm_aniso_col (i : Fin (n + 2 * r + 1)) {j : Fin (n + 2 * r + 1)}
    (hj : (j : ℕ) = r + n) : besselForm J₀ c₀ r i j = if (i : ℕ) = r + n then c₀ else 0 := by
  dsimp [besselForm]; split_ifs <;> first | rfl | omega

private theorem besselForm_hyp_row {i : Fin (n + 2 * r + 1)} (hi : (i : ℕ) < r ∨ r + n < (i : ℕ))
    (j : Fin (n + 2 * r + 1)) : besselForm J₀ c₀ r i j =
      if (i : ℕ) + (j : ℕ) = n + 2 * r then 1 else 0 := by
  have := i.isLt; have := j.isLt; dsimp [besselForm]; split_ifs <;> first | rfl | omega

private theorem besselForm_hyp_col (i : Fin (n + 2 * r + 1)) {j : Fin (n + 2 * r + 1)}
    (hj : (j : ℕ) < r ∨ r + n < (j : ℕ)) : besselForm J₀ c₀ r i j =
      if (i : ℕ) + (j : ℕ) = n + 2 * r then 1 else 0 := by
  have := i.isLt; have := j.isLt; dsimp [besselForm]; split_ifs <;> first | rfl | omega

end BesselFormHelpers

/-- `besselForm J₀ c₀ r` is Hermitian whenever `J₀` is Hermitian and `star c₀ = c₀`. -/
theorem besselForm_isHermitian {E : Type*} [Ring E] [StarRing E] {n : ℕ}
    {J₀ : Matrix (Fin n) (Fin n) E} {c₀ : E} (r : ℕ)
    (hJ₀ : J₀.IsHermitian) (hc₀ : star c₀ = c₀) : (besselForm J₀ c₀ r).IsHermitian := by
  ext i j; change star (besselForm J₀ c₀ r j i) = besselForm J₀ c₀ r i j
  by_cases hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n <;> by_cases hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n
  · rw [besselForm_core J₀ c₀ r hj hi, besselForm_core J₀ c₀ r hi hj]; exact hJ₀.apply _ _
  · rw [(besselForm_core_out J₀ c₀ r hi hj).2, (besselForm_core_out J₀ c₀ r hi hj).1, star_zero]
  · rw [(besselForm_core_out J₀ c₀ r hj hi).1, (besselForm_core_out J₀ c₀ r hj hi).2, star_zero]
  · by_cases hia : (i : ℕ) = r + n
    · rw [besselForm_aniso_col J₀ c₀ r j hia, besselForm_aniso_row J₀ c₀ r hia j]
      by_cases hja : (j : ℕ) = r + n <;> simp [hja, hc₀]
    · have hh : (i : ℕ) < r ∨ r + n < (i : ℕ) := by omega
      rw [besselForm_hyp_col J₀ c₀ r j hh, besselForm_hyp_row J₀ c₀ r hh j]
      by_cases hs : (i : ℕ) + (j : ℕ) = n + 2 * r <;> simp [hs, add_comm]

private def besselFormEquiv (n r : ℕ) :
    Fin (n + 2 * r + 1) ≃ (Fin r ⊕ Fin r) ⊕ (Fin n ⊕ Fin 1) where
  toFun i := if hi : (i : ℕ) < r then Sum.inl (Sum.inl ⟨i, hi⟩)
    else if hn : (i : ℕ) < r + n then Sum.inr (Sum.inl ⟨i - r, by omega⟩)
    else if heq : (i : ℕ) = r + n then Sum.inr (Sum.inr (0 : Fin 1))
    else Sum.inl (Sum.inr ⟨n + 2 * r - i, by omega⟩)
  invFun
    | Sum.inl (Sum.inl a) => ⟨a, by omega⟩ | Sum.inl (Sum.inr a) => ⟨n + 2 * r - a, by omega⟩
    | Sum.inr (Sum.inl m) => ⟨r + m, by omega⟩ | Sum.inr (Sum.inr _) => ⟨r + n, by omega⟩
  left_inv i := by dsimp; split_ifs <;> first | rfl | exact Fin.ext (by dsimp; omega)
  right_inv
    | Sum.inl (Sum.inl a) => by simp [a.isLt]
    | Sum.inl (Sum.inr a) => by have := a.isLt; dsimp; split_ifs <;> first
        | exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega)) | omega
    | Sum.inr (Sum.inl m) => by have := m.isLt; dsimp; split_ifs <;> first
        | exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega)) | omega
    | Sum.inr (Sum.inr z) => by dsimp; split_ifs <;> first
        | exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by simp [Fin.eq_zero z])) | omega

private theorem besselForm_reindex {E : Type*} [Zero E] [One E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) :
    Matrix.reindex (besselFormEquiv n r) (besselFormEquiv n r) (besselForm J₀ c₀ r) =
      Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) E)
        (1 : Matrix (Fin r) (Fin r) E) (1 : Matrix (Fin r) (Fin r) E) 0) 0 0
        (Matrix.fromBlocks J₀ 0 0 (Matrix.diagonal fun _ : Fin 1 ↦ c₀)) := by
  ext p q; rcases p with (p | p) | (p | p)
  · have hp := p.isLt; rcases q with (q | q) | (q | q) <;>
      dsimp [Matrix.reindex_apply, Matrix.submatrix_apply, besselFormEquiv, Matrix.fromBlocks] <;>
      rw [besselForm_hyp_row J₀ c₀ r (Or.inl hp)]
    · simp [show (p : ℕ) + (q : ℕ) ≠ n + 2 * r by have := q.isLt; omega]
    · have := q.isLt; simp [Matrix.one_apply, show (p : ℕ) + (n + 2 * r - (q : ℕ)) = n + 2 * r ↔
        p = q by rw [Fin.ext_iff]; omega]
    · simp [show (p : ℕ) + (r + (q : ℕ)) ≠ n + 2 * r by have := q.isLt; omega]
    · simp [show (p : ℕ) + (r + n) ≠ n + 2 * r by omega]
  · have hp := p.isLt; rcases q with (q | q) | (q | q) <;>
      dsimp [Matrix.reindex_apply, Matrix.submatrix_apply, besselFormEquiv, Matrix.fromBlocks] <;>
      rw [besselForm_hyp_row J₀ c₀ r (Or.inr (by dsimp; omega))]
    · have := q.isLt; simp [Matrix.one_apply, show n + 2 * r - (p : ℕ) + (q : ℕ) = n + 2 * r ↔
        p = q by rw [Fin.ext_iff]; omega]
    · simp [show n + 2 * r - (p : ℕ) + (n + 2 * r - (q : ℕ)) ≠ n + 2 * r by have := q.isLt; omega]
    · simp [show n + 2 * r - (p : ℕ) + (r + (q : ℕ)) ≠ n + 2 * r by have := q.isLt; omega]
    · simp [show n + 2 * r - (p : ℕ) + (r + n) ≠ n + 2 * r by omega]
  · have hp := p.isLt; rcases q with (q | q) | (q | q) <;>
      dsimp [Matrix.reindex_apply, Matrix.submatrix_apply, besselFormEquiv, Matrix.fromBlocks]
    all_goals try solve | (have := q.isLt; exact (besselForm_core_out J₀ c₀ r
      (by dsimp; omega) (by dsimp; omega)).1)
    have := q.isLt; rw [besselForm_core J₀ c₀ r (by dsimp; omega) (by dsimp; omega)]
    congr 1 <;> exact Fin.ext (by dsimp; omega)
  · rcases q with (q | q) | (q | q) <;>
      dsimp [Matrix.reindex_apply, Matrix.submatrix_apply, besselFormEquiv, Matrix.fromBlocks] <;>
      rw [besselForm_aniso_row J₀ c₀ r rfl]
    · simp [show (q : ℕ) ≠ r + n by have := q.isLt; omega]
    · simp [show n + 2 * r - (q : ℕ) ≠ r + n by have := q.isLt; omega]
    · have := q.isLt; rw [ite_eq_right (by dsimp; omega)]
    · simp [Subsingleton.elim p q]

private theorem det_hyperbolic_swap {E : Type*} [CommRing E] : ∀ r : ℕ,
    (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) E)
      (1 : Matrix (Fin r) (Fin r) E) (1 : Matrix (Fin r) (Fin r) E) 0).det = (-1 : E) ^ r
  | 0 => by simp [Matrix.det_eq_one_of_card_eq_zero]
  | r + 1 => by
      let e : Fin (r + 1) ⊕ Fin (r + 1) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin r ⊕ Fin r) :=
        { toFun := Sum.elim (Fin.cases (Sum.inl (Sum.inl 0)) fun i ↦ Sum.inr (Sum.inl i))
            (Fin.cases (Sum.inl (Sum.inr 0)) fun j ↦ Sum.inr (Sum.inr j))
          invFun := Sum.elim (Sum.elim (fun _ ↦ Sum.inl 0) (fun _ ↦ Sum.inr 0))
            (Sum.elim (fun i ↦ Sum.inl i.succ) (fun j ↦ Sum.inr j.succ))
          left_inv := Sum.rec (Fin.cases rfl fun _ ↦ rfl) (Fin.cases rfl fun _ ↦ rfl)
          right_inv := Sum.rec (Sum.rec (fun z ↦ by simp [Fin.eq_zero z])
            (fun z ↦ by simp [Fin.eq_zero z])) (Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl)) }
      let sw := Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))
      have hre : Matrix.reindex e e (Matrix.fromBlocks
            (0 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) 1 1 0) =
          Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) E) 1 1 0) 0 0
            (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) E) 1 1 0) := by
        have h0s : ∀ a : Fin r, (0 : Fin (r + 1)) ≠ a.succ := fun a ↦ (Fin.succ_ne_zero a).symm
        ext p q; rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
          simp [e, Matrix.one_apply, Fin.eq_zero, Fin.succ_inj, Fin.succ_ne_zero, h0s]
      have hp := Matrix.det_permute sw (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) E) 1 1 0)
      rw [show (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) E) 1 1 0).submatrix sw id =
          (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) E) from by
          ext a b; rcases a with a | a <;> rcases b with b | b <;>
            simp [sw, Fin.eq_zero a, Fin.eq_zero b, Matrix.one_apply],
        Matrix.det_one, Equiv.Perm.sign_swap (by simp)] at hp
      rw [← Matrix.det_reindex_self e, hre, Matrix.det_fromBlocks_zero₁₂,
        show (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) E) 1 1 0).det = -1 by
          simpa [neg_eq_iff_eq_neg] using hp.symm, det_hyperbolic_swap r, pow_succ']

/-- Exact determinant formula `det (besselForm J₀ c₀ r) = (-1)^r * (c₀ * det J₀)`. -/
theorem det_besselForm {E : Type*} [CommRing E] {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) E)
    (c₀ : E) (r : ℕ) : (besselForm J₀ c₀ r).det = (-1 : E) ^ r * (c₀ * J₀.det) := by
  rw [← Matrix.det_reindex_self (besselFormEquiv n r), besselForm_reindex,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, det_hyperbolic_swap r,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_fin, pow_one]; ring

/-- Nondegeneracy of `besselForm J₀ c₀ r` over a field when `det J₀ ≠ 0` and `c₀ ≠ 0`. -/
theorem det_besselForm_ne_zero {E : Type*} [Field E] {n : ℕ} {J₀ : Matrix (Fin n) (Fin n) E}
    {c₀ : E} (r : ℕ) (hJ₀ : J₀.det ≠ 0) (hc₀ : c₀ ≠ 0) : (besselForm J₀ c₀ r).det ≠ 0 := by
  rw [det_besselForm]
  exact mul_ne_zero (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero hc₀ hJ₀)

/-- Sesquilinear Hermitian pairing `⟨x, y⟩_J = ∑ᵢ ∑ⱼ star (x i) * J i j * y j`. -/
@[expose] def sesqPairing {E : Type*} [CommRing E] [StarRing E] {ι : Type*} [Fintype ι]
    (J : Matrix ι ι E) (x y : ι → E) : E := dotProduct (star x) (J *ᵥ y)

private theorem sesqPairing_single {E : Type*} [CommRing E] [StarRing E] {ι : Type*}
    [DecidableEq ι] [Fintype ι] (J : Matrix ι ι E) (p q : ι) :
    sesqPairing J (Pi.single p 1) (Pi.single q 1) = J p q := by
  simp only [sesqPairing, Matrix.mulVec_single, dotProduct, Pi.star_apply, Pi.single_apply]
  rw [Finset.sum_eq_single p] <;> simp +contextual

/-- Isotropic flag duality, orthogonality, and anisotropic line norm for `besselForm J₀ c₀ r`. -/
theorem besselForm_isotropic_pairing {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (a b : Fin r) :
    let ea : Fin (n + 2 * r + 1) → E := Pi.single ⟨a, by omega⟩ 1
    let eb : Fin (n + 2 * r + 1) → E := Pi.single ⟨b, by omega⟩ 1
    let fa : Fin (n + 2 * r + 1) → E := Pi.single ⟨n + 2 * r - a, by omega⟩ 1
    let fb : Fin (n + 2 * r + 1) → E := Pi.single ⟨n + 2 * r - b, by omega⟩ 1
    let v₀ : Fin (n + 2 * r + 1) → E := Pi.single ⟨r + n, by omega⟩ 1
    sesqPairing (besselForm J₀ c₀ r) ea eb = 0 ∧
      sesqPairing (besselForm J₀ c₀ r) fa fb = 0 ∧
      sesqPairing (besselForm J₀ c₀ r) ea fb = (if a = b then 1 else 0) ∧
      sesqPairing (besselForm J₀ c₀ r) v₀ v₀ = c₀ ∧
      sesqPairing (besselForm J₀ c₀ r) ea v₀ = 0 := by
  have ha := a.isLt; have hb := b.isLt; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [sesqPairing_single]
  · rw [besselForm_hyp_row J₀ c₀ r (Or.inl ha)]; simp [show (a : ℕ) + (b : ℕ) ≠ n + 2 * r by omega]
  · rw [besselForm_hyp_row J₀ c₀ r (Or.inr (by dsimp; omega))]
    simp [show n + 2 * r - (a : ℕ) + (n + 2 * r - (b : ℕ)) ≠ n + 2 * r by omega]
  · rw [besselForm_hyp_row J₀ c₀ r (Or.inl ha)]
    simp [show (a : ℕ) + (n + 2 * r - (b : ℕ)) = n + 2 * r ↔ a = b by rw [Fin.ext_iff]; omega]
  · rw [besselForm_aniso_row J₀ c₀ r rfl]; simp
  · rw [besselForm_hyp_row J₀ c₀ r (Or.inl ha)]; simp [show (a : ℕ) + (r + n) ≠ n + 2 * r by omega]

section GradeUnip
variable {E : Type*} [CommRing E] {n r : ℕ}

private theorem besselGrade_mul_closed {A B : Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E}
    (hA : ∀ i j, besselGrade n r j ≤ besselGrade n r i → A i j = (1 : Matrix _ _ E) i j)
    (hB : ∀ i j, besselGrade n r j ≤ besselGrade n r i → B i j = (1 : Matrix _ _ E) i j) :
    ∀ i j, besselGrade n r j ≤ besselGrade n r i → (A * B) i j = (1 : Matrix _ _ E) i j := by
  intro i j hij; rw [Matrix.mul_apply, Finset.sum_eq_single i
    (fun k _ hki ↦ by
      by_cases hgk : besselGrade n r k ≤ besselGrade n r i
      · rw [hA i k hgk, Matrix.one_apply_ne hki.symm, zero_mul]
      · have hlt := lt_of_le_of_lt hij (lt_of_not_ge hgk)
        rw [hB k j hlt.le,
          Matrix.one_apply_ne (fun h ↦ hlt.ne (congrArg (besselGrade n r) h.symm)), mul_zero])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
    hA i i le_rfl, Matrix.one_apply_eq, one_mul, hB i j hij]

private theorem besselGrade_inv_step (u : Matrix.GeneralLinearGroup (Fin (n + 2 * r + 1)) E)
    (hu : ∀ i j, besselGrade n r j ≤ besselGrade n r i → u.val i j = (1 : Matrix _ _ E) i j)
    {i j : Fin (n + 2 * r + 1)}
    (hrec : ∀ k, besselGrade n r i < besselGrade n r k → (u⁻¹).val k j = 0) :
    (u⁻¹).val i j = (1 : Matrix _ _ E) i j := by
  have hp : (u * u⁻¹).val i j = (1 : Matrix _ _ E) i j := by rw [mul_inv_cancel]; rfl
  rwa [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i
    (fun k _ hki ↦ by
      by_cases hgk : besselGrade n r k ≤ besselGrade n r i
      · rw [hu i k hgk, Matrix.one_apply_ne hki.symm, zero_mul]
      · rw [hrec k (lt_of_not_ge hgk), mul_zero])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
    hu i i le_rfl, Matrix.one_apply_eq, one_mul] at hp

private theorem besselGrade_inv_aux (u : Matrix.GeneralLinearGroup (Fin (n + 2 * r + 1)) E)
    (hu : ∀ i j, besselGrade n r j ≤ besselGrade n r i → u.val i j = (1 : Matrix _ _ E) i j) :
    ∀ m : ℕ, ∀ i j : Fin (n + 2 * r + 1), 2 * r - besselGrade n r i ≤ m →
      besselGrade n r j ≤ besselGrade n r i → (u⁻¹).val i j = (1 : Matrix _ _ E) i j
  | 0, i, j, _, _ => besselGrade_inv_step u hu fun k _ ↦ by
      have := (besselGrade_mono n r (le_refl k)).2; omega
  | m + 1, i, j, _, hij => by
      by_cases hle : 2 * r - besselGrade n r i ≤ m
      · exact besselGrade_inv_aux u hu m i j hle hij
      · refine besselGrade_inv_step u hu fun k hlt ↦ ?_
        have := (besselGrade_mono n r (le_refl k)).2; have hk := lt_of_le_of_lt hij hlt
        rw [besselGrade_inv_aux u hu m k j (by omega) hk.le,
          Matrix.one_apply_ne (fun h ↦ hk.ne (congrArg (besselGrade n r) h.symm))]

end GradeUnip

/-- Graded parabolic unipotent radical `U_{n, r}(E) ≤ GL_{n + 2r + 1}(E)` wrt `besselGrade`. -/
def parabolicUnip (E : Type*) [CommRing E] (n r : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 2 * r + 1)) E) :=
  Subgroup.mk (Submonoid.mk (Subsemigroup.mk {u | ∀ i j, besselGrade n r j ≤ besselGrade n r i →
    u.val i j = (1 : Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E) i j}
    fun {_ _} hu hv ↦ besselGrade_mul_closed hu hv) (fun _ _ _ ↦ rfl))
    fun {u} hu i j hij ↦ besselGrade_inv_aux u hu (2 * r - besselGrade n r i) i j le_rfl hij

/-- Unitary Bessel unipotent radical `N_r(J₀, c₀) = U_{n, r}(E) ∩ U(besselForm J₀ c₀ r)`. -/
def besselRad {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) :
    Subgroup (formUnitaryGroup (besselForm J₀ c₀ r)) :=
  (parabolicUnip E n r).comap (formUnitaryGroup (besselForm J₀ c₀ r)).subtype

/-- Membership in `besselRad J₀ c₀ r` holds iff non-increasing filtration-grade entries match `I`.
-/
theorem mem_besselRad_iff {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ)
    (u : formUnitaryGroup (besselForm J₀ c₀ r)) :
    u ∈ besselRad J₀ c₀ r ↔ ∀ i j, besselGrade n r j ≤ besselGrade n r i →
      u.1.val i j = (1 : Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E) i j := Iff.rfl

/-- Every element of `besselRad J₀ c₀ r` is upper-unitriangular and has determinant `1`. -/
theorem besselRad_det_one {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (u : besselRad J₀ c₀ r) :
    Matrix.det u.1.1.val = 1 := by
  have htri : Matrix.IsUpperTriangular u.1.1.val := fun i j hij ↦ by
    have hj : j < i := hij
    exact (u.2 i j (besselGrade_mono n r hj.le).1).trans (Matrix.one_apply_ne hj.ne')
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ (u.2 i i le_rfl).trans (Matrix.one_apply_eq i)

/-- At Witt step `r = 0`, `besselRad J₀ c₀ 0` reduces to the trivial subgroup `{1}`. -/
theorem besselRad_zero_eq_one {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (u : besselRad J₀ c₀ 0) : u = 1 :=
  Subtype.ext <| Subtype.ext <| Matrix.GeneralLinearGroup.ext fun i j ↦ by
    have := (besselGrade_mono n 0 (le_refl i)).2; have := (besselGrade_mono n 0 (le_refl j)).2
    exact u.2 i j (by omega)

/-- Block-diagonal matrix extension placing `A` on `[r, r + n)` and the identity elsewhere. -/
@[expose] def coreMat {E : Type*} [Zero E] [One E] (n r : ℕ) (A : Matrix (Fin n) (Fin n) E) :
    Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E := fun i j ↦
  if hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n then
    if hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n then
      A ⟨(i : ℕ) - r, by omega⟩ ⟨(j : ℕ) - r, by omega⟩ else 0
  else if i = j then 1 else 0

private def liftCoreIdx (n r : ℕ) (m : Fin n) : Fin (n + 2 * r + 1) :=
  ⟨r + (m : ℕ), by have := m.isLt; omega⟩

private theorem liftCoreIdx_mem {n r : ℕ} (m : Fin n) :
    r ≤ (liftCoreIdx n r m : ℕ) ∧ (liftCoreIdx n r m : ℕ) < r + n := by
  have := m.isLt; change r ≤ r + (m : ℕ) ∧ r + (m : ℕ) < r + n; omega

private theorem liftCoreIdx_sub {n r : ℕ} (m : Fin n) :
    (⟨(liftCoreIdx n r m : ℕ) - r, by have := m.isLt; change r + (m : ℕ) - r < n; omega⟩ :
      Fin n) = m := Fin.ext (Nat.add_sub_cancel_left r m)

section CoreMatHelpers
variable {E : Type*} [Zero E] [One E] {n r : ℕ} (A : Matrix (Fin n) (Fin n) E)

private theorem coreMat_out_row {i j : Fin (n + 2 * r + 1)}
    (hi : ¬ (r ≤ (i : ℕ) ∧ (i : ℕ) < r + n)) : coreMat n r A i j = (1 : Matrix _ _ E) i j := by
  simp [coreMat, hi, Matrix.one_apply]

private theorem coreMat_out_col {i j : Fin (n + 2 * r + 1)}
    (hj : ¬ (r ≤ (j : ℕ) ∧ (j : ℕ) < r + n)) : coreMat n r A i j = (1 : Matrix _ _ E) i j := by
  by_cases hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n
  · simp [coreMat, hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
  · exact coreMat_out_row A hi

private theorem coreMat_in_raw {i j : Fin (n + 2 * r + 1)}
    (hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n) (hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n) :
    coreMat n r A i j = A ⟨(i : ℕ) - r, by omega⟩ ⟨(j : ℕ) - r, by omega⟩ := by
  simp [coreMat, hi, hj]

end CoreMatHelpers

section CoreMatMul
variable {E : Type*} [Semiring E] {n r : ℕ}

private theorem sum_core_eq (f : Fin (n + 2 * r + 1) → E)
    (hf : ∀ x : Fin (n + 2 * r + 1), ¬ (r ≤ (x : ℕ) ∧ (x : ℕ) < r + n) → f x = 0) :
    (∑ x, f x) = ∑ m : Fin n, f (liftCoreIdx n r m) := by
  let emb : Fin n ↪ Fin (n + 2 * r + 1) := ⟨liftCoreIdx n r, fun m₁ m₂ hfm ↦
    Fin.ext (by have := congrArg Fin.val hfm; change r + (m₁ : ℕ) = r + (m₂ : ℕ) at this; omega)⟩
  have hsub : (∑ x, f x) = ∑ x ∈ Finset.univ.map emb, f x :=
    (Finset.sum_subset (Finset.subset_univ _) fun x _ hnot ↦ by
      by_cases hx : r ≤ (x : ℕ) ∧ (x : ℕ) < r + n
      · exact False.elim (hnot (Finset.mem_map.mpr ⟨⟨(x : ℕ) - r, by omega⟩, Finset.mem_univ _,
          Fin.ext (by change r + ((x : ℕ) - r) = (x : ℕ); omega)⟩))
      · exact hf x hx).symm
  rw [hsub, Finset.sum_map]
  rfl

private theorem coreMat_mul_out_row (A : Matrix (Fin n) (Fin n) E)
    (M : Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E) {i j : Fin (n + 2 * r + 1)}
    (hi : ¬ (r ≤ (i : ℕ) ∧ (i : ℕ) < r + n)) : (coreMat n r A * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i
    (fun _ _ hki ↦ by rw [coreMat_out_row A hi, Matrix.one_apply_ne hki.symm, zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ i))),
    coreMat_out_row A hi, Matrix.one_apply_eq, one_mul]

private theorem mul_coreMat_out_col (M : Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E)
    (A : Matrix (Fin n) (Fin n) E) {i j : Fin (n + 2 * r + 1)}
    (hj : ¬ (r ≤ (j : ℕ) ∧ (j : ℕ) < r + n)) : (M * coreMat n r A) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j
    (fun _ _ hkj ↦ by rw [coreMat_out_col A hj, Matrix.one_apply_ne hkj, mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ j))),
    coreMat_out_col A hj, Matrix.one_apply_eq, mul_one]

private theorem coreMat_mul_in_row (A : Matrix (Fin n) (Fin n) E)
    (M : Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E) {i j : Fin (n + 2 * r + 1)}
    (hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n) : (coreMat n r A * M) i j =
      ∑ m : Fin n, A ⟨(i : ℕ) - r, by omega⟩ m * M (liftCoreIdx n r m) j := by
  rw [Matrix.mul_apply, sum_core_eq _ fun x hx ↦ by
    rw [coreMat_out_col A hx, Matrix.one_apply_ne (fun h ↦ by rw [h] at hi; exact hx hi),
      zero_mul]]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [coreMat_in_raw A hi (liftCoreIdx_mem m), liftCoreIdx_sub]

private theorem mul_coreMat_in_col (M : Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E)
    (A : Matrix (Fin n) (Fin n) E) {i j : Fin (n + 2 * r + 1)}
    (hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n) : (M * coreMat n r A) i j =
      ∑ m : Fin n, M i (liftCoreIdx n r m) * A m ⟨(j : ℕ) - r, by omega⟩ := by
  rw [Matrix.mul_apply, sum_core_eq _ fun x hx ↦ by
    rw [coreMat_out_row A hx, Matrix.one_apply_ne (fun h ↦ by rw [← h] at hj; exact hx hj),
      mul_zero]]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [coreMat_in_raw A (liftCoreIdx_mem m) hj, liftCoreIdx_sub]

end CoreMatMul

/-- Identity preservation and multiplicativity of `coreMat`. -/
theorem coreMat_one_and_mul {E : Type*} [Semiring E] (n r : ℕ)
    (A B : Matrix (Fin n) (Fin n) E) :
    coreMat n r (1 : Matrix (Fin n) (Fin n) E) = 1 ∧
      coreMat n r (A * B) = coreMat n r A * coreMat n r B := by
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · by_cases hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n
    · by_cases hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n
      · rw [coreMat_in_raw 1 hi hj]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨(i : ℕ) - r, by omega⟩ : Fin n) ≠ ⟨(j : ℕ) - r, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; exact hij (Fin.ext (by omega))
          rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hij]
      · exact coreMat_out_col 1 hj
    · exact coreMat_out_row 1 hi
  · by_cases hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n
    · by_cases hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n
      · rw [coreMat_mul_in_row A _ hi, coreMat_in_raw (A * B) hi hj, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [coreMat_in_raw B (liftCoreIdx_mem m) hj, liftCoreIdx_sub]
      · rw [coreMat_out_col (A * B) hj, mul_coreMat_out_col _ B hj, coreMat_out_col A hj]
    · rw [coreMat_out_row (A * B) hi, coreMat_mul_out_row A _ hi, coreMat_out_row B hi]

private theorem coreMat_conjTranspose {E : Type*} [Ring E] [StarRing E] (n r : ℕ)
    (A : Matrix (Fin n) (Fin n) E) : (coreMat n r A)ᴴ = coreMat n r Aᴴ := by
  ext i j; dsimp [coreMat, Matrix.conjTranspose_apply]
  by_cases hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n <;> by_cases hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n
  · simp [hi, hj]
  · simp [hi, hj, show j ≠ i from fun h ↦ hj (h ▸ hi)]
  · simp [hi, hj, show i ≠ j from fun h ↦ hi (h ▸ hj)]
  · by_cases hij : i = j <;> [ (subst hij; simp [hi]); simp [hi, hij, Ne.symm hij] ]

private theorem coreMat_preserves_besselForm {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) {A : Matrix (Fin n) (Fin n) E}
    (hA : Aᴴ * J₀ * A = J₀) :
    (coreMat n r A)ᴴ * besselForm J₀ c₀ r * coreMat n r A = besselForm J₀ c₀ r := by
  rw [coreMat_conjTranspose]; ext i j
  by_cases hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n <;> by_cases hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n
  · rw [mul_coreMat_in_col _ A hj]; simp_rw [coreMat_mul_in_row Aᴴ _ hi,
      besselForm_core J₀ c₀ r (liftCoreIdx_mem _) (liftCoreIdx_mem _), liftCoreIdx_sub,
      ← Matrix.mul_apply]; rw [hA, besselForm_core J₀ c₀ r hi hj]
  · rw [mul_coreMat_out_col _ A hj, (besselForm_core_out J₀ c₀ r hi hj).1,
      coreMat_mul_in_row Aᴴ _ hi]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [(besselForm_core_out J₀ c₀ r (liftCoreIdx_mem m) hj).1, mul_zero]
  · rw [(besselForm_core_out J₀ c₀ r hj hi).2, mul_coreMat_in_col _ A hj]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [coreMat_mul_out_row Aᴴ _ hi, (besselForm_core_out J₀ c₀ r (liftCoreIdx_mem m) hi).2,
        zero_mul]
  · rw [mul_coreMat_out_col _ A hj, coreMat_mul_out_row Aᴴ _ hi]

private theorem coreMat_grade_eq {E : Type*} [Zero E] [One E] {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) E} {i k : Fin (n + 2 * r + 1)} (hne : coreMat n r A i k ≠ 0) :
    besselGrade n r i = besselGrade n r k := by
  by_cases hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n
  · by_cases hk : r ≤ (k : ℕ) ∧ (k : ℕ) < r + n
    · rw [besselGrade_core ⟨hi.1, le_of_lt hi.2⟩, besselGrade_core ⟨hk.1, le_of_lt hk.2⟩]
    · exact False.elim <| hne <| by
        rw [coreMat_out_col A hk, Matrix.one_apply_ne (fun h ↦ by rw [h] at hi; exact hk hi)]
  · by_cases hik : i = k <;> [ (subst hik; rfl);
      exact False.elim <| hne <| by rw [coreMat_out_row A hi, Matrix.one_apply_ne hik] ]

section BesselCoreOps
variable {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
  (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ)

/-- Block-diagonal unitary embedding `U(J₀) →* U(besselForm J₀ c₀ r)`. -/
def coreLift : formUnitaryGroup J₀ →* formUnitaryGroup (besselForm J₀ c₀ r) where
  toFun h := ⟨⟨coreMat n r h.1.val, coreMat n r h.1⁻¹.val,
    by rw [← (coreMat_one_and_mul n r h.1.val h.1⁻¹.val).2, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, (coreMat_one_and_mul n r 1 1).1],
    by rw [← (coreMat_one_and_mul n r h.1⁻¹.val h.1.val).2, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, (coreMat_one_and_mul n r 1 1).1]⟩,
    coreMat_preserves_besselForm J₀ c₀ r h.2⟩
  map_one' := Subtype.ext <| Matrix.GeneralLinearGroup.ext fun i j ↦ by
    change coreMat n r (1 : Matrix (Fin n) (Fin n) E) i j = _
    rw [(coreMat_one_and_mul n r 1 1).1]; rfl
  map_mul' h₁ h₂ := Subtype.ext <| Matrix.GeneralLinearGroup.ext fun i j ↦ by
    change coreMat n r (h₁.1.val * h₂.1.val) i j = (coreMat n r h₁.1.val * coreMat n r h₂.1.val) i j
    rw [(coreMat_one_and_mul n r h₁.1.val h₂.1.val).2]

/-- The block-diagonal embedding `coreLift J₀ c₀ r` is injective. -/
theorem coreLift_injective : Function.Injective (coreLift J₀ c₀ r) := fun h₁ h₂ heq ↦
  Subtype.ext <| Matrix.GeneralLinearGroup.ext fun a b ↦ by
    have hm : coreMat n r h₁.1.val (liftCoreIdx n r a) (liftCoreIdx n r b) =
        coreMat n r h₂.1.val (liftCoreIdx n r a) (liftCoreIdx n r b) :=
      congrArg (fun x : formUnitaryGroup (besselForm J₀ c₀ r) ↦
        x.1.val (liftCoreIdx n r a) (liftCoreIdx n r b)) heq
    rwa [coreMat_in_raw _ (liftCoreIdx_mem a) (liftCoreIdx_mem b),
      coreMat_in_raw _ (liftCoreIdx_mem a) (liftCoreIdx_mem b),
      liftCoreIdx_sub, liftCoreIdx_sub] at hm

private theorem conj_mem_besselRad_aux (h : formUnitaryGroup J₀) (u : besselRad J₀ c₀ r) :
    coreLift J₀ c₀ r h * u.1 * (coreLift J₀ c₀ r h)⁻¹ ∈ besselRad J₀ c₀ r := by
  rw [mem_besselRad_iff]; intro i j hij
  have hinv : (coreLift J₀ c₀ r h)⁻¹ = coreLift J₀ c₀ r h⁻¹ := (map_inv (coreLift J₀ c₀ r) h).symm
  rw [hinv]
  change (coreMat n r h.1.val * u.1.1.val * coreMat n r h⁻¹.1.val) i j =
    (1 : Matrix _ _ E) i j
  have h1 : (coreMat n r h.1.val * u.1.1.val * coreMat n r h⁻¹.1.val) i j =
      (coreMat n r h.1.val * (1 : Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E) *
        coreMat n r h⁻¹.1.val) i j := by
    simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb0 : coreMat n r h⁻¹.1.val b j = 0; · rw [hb0, mul_zero, mul_zero]
    · have := coreMat_grade_eq hb0; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha0 : coreMat n r h.1.val i a = 0; · rw [ha0, zero_mul, zero_mul]
      · have := coreMat_grade_eq ha0
        rw [show u.1.1.val a b = (1 : Matrix _ _ E) a b from u.2 a b (by omega)]
  have hprod : coreMat n r h.1.val * coreMat n r h⁻¹.1.val = 1 := by
    rw [Subgroup.coe_inv, ← (coreMat_one_and_mul n r h.1.val h.1⁻¹.val).2, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, (coreMat_one_and_mul n r 1 1).1]
  rw [h1, Matrix.mul_one, hprod]

/-- Conjugation action of `U(J₀)` by automorphisms on `besselRad J₀ c₀ r`. -/
def besselConj : formUnitaryGroup J₀ →* MulAut (besselRad J₀ c₀ r) where
  toFun h :=
    { toFun := fun u ↦ ⟨coreLift J₀ c₀ r h * u.1 * (coreLift J₀ c₀ r h)⁻¹,
        conj_mem_besselRad_aux J₀ c₀ r h u⟩
      invFun := fun u ↦ ⟨coreLift J₀ c₀ r h⁻¹ * u.1 * (coreLift J₀ c₀ r h⁻¹)⁻¹,
        conj_mem_besselRad_aux J₀ c₀ r h⁻¹ u⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [map_inv, mul_assoc])
      right_inv := fun _ ↦ Subtype.ext (by simp [map_inv, mul_assoc])
      map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Subtype.ext (by simp [map_mul, mul_assoc])

/-- Faithful semidirect embedding `N_r(J₀, c₀) ⋊ U(J₀) →* U(besselForm J₀ c₀ r)`. -/
def besselEmbed : besselRad J₀ c₀ r ⋊[besselConj J₀ c₀ r] formUnitaryGroup J₀ →*
    formUnitaryGroup (besselForm J₀ c₀ r) :=
  SemidirectProduct.lift (besselRad J₀ c₀ r).subtype (coreLift J₀ c₀ r)
    (fun _ ↦ MonoidHom.ext fun _ ↦ rfl)

/-- The unitary Bessel realization `besselEmbed J₀ c₀ r` is injective. -/
theorem besselEmbed_injective : Function.Injective (besselEmbed J₀ c₀ r) := by
  rw [injective_iff_map_eq_one]; rintro ⟨u, h⟩ hg
  have hm : u.1 * coreLift J₀ c₀ r h = 1 := hg
  have hinv : coreLift J₀ c₀ r h = (u⁻¹).1 := eq_inv_of_mul_eq_one_right hm
  have hh1 : h = 1 := by
    apply coreLift_injective J₀ c₀ r; rw [map_one]
    refine Subtype.ext <| Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
    change coreMat n r h.1.val i j = (1 : Matrix _ _ E) i j
    by_cases hi : r ≤ (i : ℕ) ∧ (i : ℕ) < r + n
    · by_cases hj : r ≤ (j : ℕ) ∧ (j : ℕ) < r + n
      · exact (show coreMat n r h.1.val i j = (u⁻¹).1.1.val i j from by rw [← hinv]; rfl).trans
          ((u⁻¹).2 i j (by
            rw [besselGrade_core ⟨hj.1, le_of_lt hj.2⟩, besselGrade_core ⟨hi.1, le_of_lt hi.2⟩]))
      · exact coreMat_out_col h.1.val hj
    · exact coreMat_out_row h.1.val hi
  subst hh1; rw [map_one, mul_one] at hm; exact SemidirectProduct.ext (Subtype.ext hm) rfl

end BesselCoreOps

private theorem single_mul_apply {E ι : Type*} [NonAssocSemiring E] [DecidableEq ι] [Fintype ι]
    (u v : ι) (c : E) (M : Matrix ι ι E) (x y : ι) :
    (Matrix.single u v c * M) x y = if x = u then c * M v y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single v
    (fun _ _ hkv ↦ by rw [Matrix.single_apply, ite_eq_right (fun h ↦ hkv h.2.symm), zero_mul])
    (fun hm ↦ False.elim (hm (Finset.mem_univ v)))]
  by_cases hxu : x = u <;> [ (subst hxu; simp); simp [hxu, Ne.symm hxu] ]

private theorem mul_single_apply {E ι : Type*} [NonAssocSemiring E] [DecidableEq ι] [Fintype ι]
    (M : Matrix ι ι E) (u v : ι) (c : E) (x y : ι) :
    (M * Matrix.single u v c) x y = if y = v then M x u * c else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single u
    (fun _ _ hku ↦ by rw [Matrix.single_apply, ite_eq_right (fun h ↦ hku h.1.symm), mul_zero])
    (fun hm ↦ False.elim (hm (Finset.mem_univ u)))]
  by_cases hyv : y = v <;> [ (subst hyv; simp); simp [hyv, Ne.symm hyv] ]

section SingleBesselForm
variable {E : Type*} [NonAssocSemiring E] {n r : ℕ} (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E)

private theorem single_mul_besselForm_hyp (p i i' : Fin (n + 2 * r + 1))
    (hi : (i : ℕ) < r ∨ r + n < (i : ℕ)) (hsum : (i : ℕ) + (i' : ℕ) = n + 2 * r) (t : E) :
    Matrix.single p i t * besselForm J₀ c₀ r = Matrix.single p i' t := by
  ext x y; rw [single_mul_apply, Matrix.single_apply, besselForm_hyp_row J₀ c₀ r hi]
  by_cases hxp : x = p <;> [ (subst hxp; simp [show (i : ℕ) + (y : ℕ) = n + 2 * r ↔ i' = y by
    rw [Fin.ext_iff]; omega]); simp [hxp, Ne.symm hxp] ]

private theorem single_mul_besselForm_aniso (p : Fin (n + 2 * r + 1)) (t : E) :
    Matrix.single p ⟨r + n, by omega⟩ t * besselForm J₀ c₀ r =
      Matrix.single p ⟨r + n, by omega⟩ (t * c₀) := by
  ext x y; rw [single_mul_apply, Matrix.single_apply, besselForm_aniso_row J₀ c₀ r rfl]
  by_cases hxp : x = p <;> [ (subst hxp; simp [show (y : ℕ) = r + n ↔
    (⟨r + n, by omega⟩ : Fin (n + 2 * r + 1)) = y by simp [Fin.ext_iff, eq_comm]]);
    simp [hxp, Ne.symm hxp] ]

private theorem besselForm_mul_single_hyp (i i' q : Fin (n + 2 * r + 1))
    (hi : (i : ℕ) < r ∨ r + n < (i : ℕ)) (hsum : (i : ℕ) + (i' : ℕ) = n + 2 * r) (t : E) :
    besselForm J₀ c₀ r * Matrix.single i q t = Matrix.single i' q t := by
  ext x y; rw [mul_single_apply, Matrix.single_apply, besselForm_hyp_col J₀ c₀ r x hi]
  by_cases hyq : y = q <;> [ (subst hyq; simp [show (x : ℕ) + (i : ℕ) = n + 2 * r ↔ i' = x by
    rw [Fin.ext_iff]; omega]); simp [hyq, Ne.symm hyq] ]

private theorem besselForm_mul_single_aniso (q : Fin (n + 2 * r + 1)) (t : E) :
    besselForm J₀ c₀ r * Matrix.single ⟨r + n, by omega⟩ q t =
      Matrix.single ⟨r + n, by omega⟩ q (c₀ * t) := by
  ext x y; rw [mul_single_apply, Matrix.single_apply, besselForm_aniso_col J₀ c₀ r x rfl]
  by_cases hyq : y = q <;> [ (subst hyq; simp [show (x : ℕ) = r + n ↔
    (⟨r + n, by omega⟩ : Fin (n + 2 * r + 1)) = x by simp [Fin.ext_iff, eq_comm]]);
    simp [hyq, Ne.symm hyq] ]

end SingleBesselForm

private theorem one_add_preserves_form {E ι : Type*} [Ring E] [StarRing E] [Fintype ι]
    [DecidableEq ι] (J X : Matrix ι ι E) (h : Xᴴ * J * X + Xᴴ * J + J * X = 0) :
    (1 + X)ᴴ * J * (1 + X) = J := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
    show J + Xᴴ * J + (J * X + Xᴴ * J * X) = J + (Xᴴ * J * X + Xᴴ * J + J * X) by abel, h,
    add_zero]

private theorem single_mul_ne {E ι : Type*} [NonUnitalNonAssocSemiring E] [DecidableEq ι]
    [Fintype ι] {i j k l : ι} (h : j ≠ k) (c d : E) :
    Matrix.single i j c * Matrix.single k l d = 0 := Matrix.single_mul_single_of_ne c i j k h d

/-- Flag-step elementary unitary unipotent `I + t e_{a, b} - t* e_{b', a'} ∈ besselRad J₀ c₀ r`. -/
def flagUnip {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (a b : Fin r) (hab : a < b) (t : E) :
    besselRad J₀ c₀ r :=
  let ia : Fin (n + 2 * r + 1) := ⟨a, by omega⟩; let ib : Fin (n + 2 * r + 1) := ⟨b, by omega⟩
  let ia' : Fin (n + 2 * r + 1) := ⟨n + 2 * r - a, by omega⟩
  let ib' : Fin (n + 2 * r + 1) := ⟨n + 2 * r - b, by omega⟩
  let X : Matrix _ _ E := Matrix.single ia ib t - Matrix.single ib' ia' (star t)
  have ha := a.isLt; have hb := b.isLt; have hab' : (a : ℕ) < (b : ℕ) := hab
  have hne : ib ≠ ia ∧ ib ≠ ib' ∧ ia' ≠ ia ∧ ia' ≠ ib' := by
    simp [ia, ib, ia', ib', Fin.ext_iff]; omega
  have hsq : X * X = 0 := by dsimp [X]; simp only [Matrix.sub_mul, Matrix.mul_sub,
    single_mul_ne hne.1, single_mul_ne hne.2.1, single_mul_ne hne.2.2.1, single_mul_ne hne.2.2.2,
    sub_self]
  ⟨⟨⟨1 + X, 1 - X,
    by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hsq]; abel,
    by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hsq]; abel⟩, by
    rw [mem_formUnitaryGroup]; refine one_add_preserves_form (besselForm J₀ c₀ r) X ?_
    have hXJ : Xᴴ * besselForm J₀ c₀ r =
        Matrix.single ib ia' (star t) - Matrix.single ia' ib t := by
      dsimp [X]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_single,
        Matrix.conjTranspose_single, star_star, Matrix.sub_mul,
        single_mul_besselForm_hyp J₀ c₀ ib ia ia' (Or.inl ha) (by dsimp [ia, ia']; omega),
        single_mul_besselForm_hyp J₀ c₀ ia' ib' ib (Or.inr (by dsimp [ib']; omega))
          (by dsimp [ib', ib]; omega)]
    have hJX : besselForm J₀ c₀ r * X = Matrix.single ia' ib t - Matrix.single ib ia' (star t) := by
      dsimp [X]; rw [Matrix.mul_sub,
        besselForm_mul_single_hyp J₀ c₀ ia ia' ib (Or.inl ha) (by dsimp [ia, ia']; omega),
        besselForm_mul_single_hyp J₀ c₀ ib' ib ia' (Or.inr (by dsimp [ib']; omega))
          (by dsimp [ib', ib]; omega)]
    rw [show Xᴴ * besselForm J₀ c₀ r * X = 0 from by rw [hXJ]; dsimp [X]; simp only [Matrix.sub_mul,
      Matrix.mul_sub, single_mul_ne hne.2.2.1, single_mul_ne hne.2.2.2, single_mul_ne hne.1,
      single_mul_ne hne.2.1, sub_self], hXJ, hJX]; abel⟩, by
    intro p q hpq; change (1 + X) p q = (1 : Matrix _ _ E) p q
    have hg1 : besselGrade n r ia < besselGrade n r ib := by
      rw [besselGrade_lt ha, besselGrade_lt hb]; exact hab'
    have hg2 : besselGrade n r ib' < besselGrade n r ia' := by
      rw [besselGrade_gt (by dsimp [ib']; omega), besselGrade_gt (by dsimp [ia']; omega)]
      dsimp [ia', ib']; omega
    have h0 : X p q = 0 := by
      change (Matrix.single ia ib t - Matrix.single ib' ia' (star t)) p q = 0
      rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply,
        ite_eq_right (by rintro ⟨rfl, rfl⟩; omega),
        ite_eq_right (by rintro ⟨rfl, rfl⟩; omega), sub_zero]
    rw [Matrix.add_apply, h0, add_zero]⟩

/-- Core-anchor elementary unitary unipotent `E^{anc}_k(t) ∈ besselRad J₀ c₀ r`. -/
def anchorUnip {E : Type*} [Field E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (hc₀ : star c₀ = c₀)
    (hc₀_ne : c₀ ≠ 0) (h2 : (2 : E) ≠ 0) (k : Fin r) (t : E) : besselRad J₀ c₀ r :=
  let ik : Fin (n + 2 * r + 1) := ⟨k, by omega⟩; let irn : Fin (n + 2 * r + 1) := ⟨r + n, by omega⟩
  let ik' : Fin (n + 2 * r + 1) := ⟨n + 2 * r - k, by omega⟩
  let Y : E → Matrix _ _ E := fun s ↦ Matrix.single ik irn s +
    Matrix.single irn ik' (-c₀⁻¹ * star s) + Matrix.single ik ik' (-(2 * c₀)⁻¹ * (s * star s))
  have hk := k.isLt; have h2c : 2 * c₀ ≠ 0 := mul_ne_zero h2 hc₀_ne
  have hhalf : ∀ x : E, -(2 * c₀)⁻¹ * x + -(2 * c₀)⁻¹ * x + c₀⁻¹ * x = 0 := fun x ↦ by
    rw [← add_mul, ← add_mul, show -(2 * c₀)⁻¹ + -(2 * c₀)⁻¹ + c₀⁻¹ = 0 from by
      field_simp [h2, hc₀_ne, h2c]; ring, zero_mul]
  have hne : ik ≠ irn ∧ ik ≠ ik' ∧ irn ≠ ik' := by simp [ik, irn, ik', Fin.ext_iff]; omega
  have hmul : ∀ s : E, (1 + Y s) * (1 + Y (-s)) = 1 := fun s ↦ by
    have hYmul : Y s * Y (-s) = Matrix.single ik ik' (c₀⁻¹ * (s * star s)) := by
      dsimp [Y]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
        single_mul_ne hne.1.symm, single_mul_ne hne.2.1.symm, single_mul_ne hne.2.2.symm,
        add_zero, zero_add, star_neg]; congr 1; ring
    have hYsum : Y s + Y (-s) = Matrix.single ik ik' (-(c₀⁻¹ * (s * star s))) := by
      rw [show -(c₀⁻¹ * (s * star s)) = -(2 * c₀)⁻¹ * (s * star s) +
          -(2 * c₀)⁻¹ * (-s * star (-s)) from by
        rw [star_neg, neg_mul_neg]; exact (eq_neg_of_add_eq_zero_left (hhalf _)).symm,
        Matrix.single_add]; dsimp [Y]; ext a b
      simp only [Matrix.add_apply, Matrix.single_apply, star_neg, mul_neg, neg_mul, neg_neg]
      split_ifs <;> abel
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, ← add_assoc,
      add_assoc (1 : Matrix (Fin (n + 2 * r + 1)) _ E) (Y (-s)) (Y s), add_comm (Y (-s)) (Y s),
      hYsum, hYmul, add_assoc (1 : Matrix (Fin (n + 2 * r + 1)) _ E), ← Matrix.single_add,
      neg_add_cancel, Matrix.single_zero, add_zero]
  ⟨⟨⟨1 + Y t, 1 + Y (-t), hmul t, by simpa [neg_neg] using hmul (-t)⟩, by
    rw [mem_formUnitaryGroup]; refine one_add_preserves_form (besselForm J₀ c₀ r) (Y t) ?_
    have hYJ : (Y t)ᴴ * besselForm J₀ c₀ r = Matrix.single irn ik' (star t) +
        Matrix.single ik' irn (-t) + Matrix.single ik' ik' (-(2 * c₀)⁻¹ * (t * star t)) := by
      rw [show (Y t)ᴴ = Matrix.single irn ik (star t) + Matrix.single ik' irn (-c₀⁻¹ * t) +
          Matrix.single ik' ik (-(2 * c₀)⁻¹ * (t * star t)) from by
        dsimp [Y]; simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_single, star_mul,
          star_neg, star_inv₀, star_star, hc₀, show star (2 : E) = 2 by simp, mul_comm c₀ 2]
        rw [mul_comm t (-c₀⁻¹), mul_comm (t * star t) (-(2 * c₀)⁻¹)],
        Matrix.add_mul, Matrix.add_mul,
        single_mul_besselForm_hyp J₀ c₀ ik' ik ik' (Or.inl hk) (by dsimp [ik, ik']; omega),
        single_mul_besselForm_hyp J₀ c₀ irn ik ik' (Or.inl hk) (by dsimp [ik, ik']; omega),
        single_mul_besselForm_aniso J₀ c₀ ik', show (-c₀⁻¹ * t) * c₀ = -t from by
          field_simp [hc₀_ne]]
    have hJY : besselForm J₀ c₀ r * Y t = Matrix.single ik' irn t +
        Matrix.single irn ik' (-star t) + Matrix.single ik' ik' (-(2 * c₀)⁻¹ * (t * star t)) := by
      dsimp [Y]; rw [Matrix.mul_add, Matrix.mul_add,
        besselForm_mul_single_hyp J₀ c₀ ik ik' irn (Or.inl hk) (by dsimp [ik, ik']; omega),
        besselForm_mul_single_aniso J₀ c₀ ik',
        besselForm_mul_single_hyp J₀ c₀ ik ik' ik' (Or.inl hk) (by dsimp [ik, ik']; omega),
        show c₀ * (-c₀⁻¹ * star t) = -star t from by field_simp [hc₀_ne]]
    rw [show (Y t)ᴴ * besselForm J₀ c₀ r * Y t = Matrix.single ik' ik' (c₀⁻¹ * (t * star t)) from by
      rw [hYJ]; dsimp [Y]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
        single_mul_ne hne.2.1.symm, single_mul_ne hne.2.2.symm, single_mul_ne hne.1.symm, add_zero,
        zero_add]; congr 1; ring, hYJ, hJY, eq_neg_of_add_eq_zero_right (hhalf (t * star t))]
    ext a b; simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.single_apply]
    split_ifs <;> abel⟩, by
    intro p q hpq; change (1 + Y t) p q = (1 : Matrix _ _ E) p q
    have hg_k : besselGrade n r ik = (k : ℕ) := besselGrade_lt hk
    have hg_rn : besselGrade n r irn = r := besselGrade_core ⟨Nat.le_add_right r n, le_rfl⟩
    have hg_k' : besselGrade n r ik' = 2 * r - (k : ℕ) := by
      rw [besselGrade_gt (by dsimp [ik']; omega)]; dsimp [ik']; omega
    have h0 : Y t p q = 0 := by
      change (Matrix.single ik irn t + Matrix.single irn ik' (-c₀⁻¹ * star t) +
        Matrix.single ik ik' (-(2 * c₀)⁻¹ * (t * star t))) p q = 0
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply,
        Matrix.single_apply, ite_eq_right (by rintro ⟨rfl, rfl⟩; omega),
        ite_eq_right (by rintro ⟨rfl, rfl⟩; omega),
        ite_eq_right (by rintro ⟨rfl, rfl⟩; omega), add_zero, add_zero]
    rw [Matrix.add_apply, h0, add_zero]⟩

/-! ### Section 2: Additive Root Functional, Generic Characters, and Unitarity -/

/-- Row index in `Fin (n + 2 * r + 1)` of the `k`-th simple Bessel root coordinate. -/
@[expose] def rootRow (n r : ℕ) (k : Fin r) : Fin (n + 2 * r + 1) :=
  ⟨(k : ℕ), by have := k.isLt; omega⟩

/-- Column index in `Fin (n + 2 * r + 1)` of the `k`-th simple Bessel root coordinate. -/
@[expose] def rootCol (n r : ℕ) (k : Fin r) : Fin (n + 2 * r + 1) :=
  if (k : ℕ) + 1 < r then ⟨(k : ℕ) + 1, by omega⟩ else ⟨r + n, by omega⟩

/-- Simple Bessel root pair `(rootRow n r k, rootCol n r k)` steps from grade `k` to `k + 1`. -/
theorem rootGrade_step (n r : ℕ) (k : Fin r) :
    besselGrade n r (rootRow n r k) = (k : ℕ) ∧ besselGrade n r (rootCol n r k) = (k : ℕ) + 1 := by
  have hk : (k : ℕ) < r := k.isLt; refine ⟨besselGrade_lt hk, ?_⟩; dsimp [rootCol]
  by_cases hk1 : (k : ℕ) + 1 < r <;>
    [ (rw [ite_eq_left hk1, besselGrade_lt hk1]);
      (rw [ite_eq_right hk1, besselGrade_core ⟨Nat.le_add_right r n, le_rfl⟩]; omega) ]

private theorem rootRow_ne_rootCol (n r : ℕ) (k : Fin r) : rootRow n r k ≠ rootCol n r k :=
  fun heq ↦ by have := rootGrade_step n r k; have := congrArg (besselGrade n r) heq; omega

/-- Additive Bessel root functional summing the `r` simple flag and core-anchor root entries. -/
@[expose] def rootSum {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    {J₀ : Matrix (Fin n) (Fin n) E} {c₀ : E} {r : ℕ} (u : besselRad J₀ c₀ r) : E :=
  ∑ k : Fin r, u.1.1.val (rootRow n r k) (rootCol n r k)

/-- At the identity element of `besselRad J₀ c₀ r`, `rootSum` vanishes. -/
@[scoped simp] theorem rootSum_one {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) : rootSum (1 : besselRad J₀ c₀ r) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ Matrix.one_apply_ne (rootRow_ne_rootCol n r k)

/-- The additive Bessel root functional `rootSum` is a homomorphism into `(E, +)`. -/
theorem rootSum_mul {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    {J₀ : Matrix (Fin n) (Fin n) E} {c₀ : E} {r : ℕ} (u v : besselRad J₀ c₀ r) :
    rootSum (u * v) = rootSum u + rootSum v := by
  dsimp [rootSum]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have := rootGrade_step n r k; change (u.1.1 * v.1.1).val (rootRow n r k) (rootCol n r k) = _
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (rootRow n r k)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(rootRow_ne_rootCol n r k).symm,
      Finset.mem_univ _⟩), Finset.sum_eq_zero (fun m hm ↦ by
      by_cases hgm : besselGrade n r m ≤ (k : ℕ)
      · rw [show u.1.1.val (rootRow n r k) m = 0 from (u.2 (rootRow n r k) m (by omega)).trans
          (Matrix.one_apply_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm), zero_mul]
      · rw [show v.1.1.val m (rootCol n r k) = 0 from (v.2 m (rootCol n r k) (by omega)).trans
          (Matrix.one_apply_ne (Finset.mem_erase.mp hm).1), mul_zero]),
    add_zero, show u.1.1.val (rootRow n r k) (rootRow n r k) = 1 from
      (u.2 (rootRow n r k) (rootRow n r k) le_rfl).trans (Matrix.one_apply_eq _),
    show v.1.1.val (rootCol n r k) (rootCol n r k) = 1 from
      (v.2 (rootCol n r k) (rootCol n r k) le_rfl).trans (Matrix.one_apply_eq _),
    one_mul, mul_one, add_comm]

/-- Conjugation by any element `h ∈ U(J₀)` preserves `rootSum`. -/
theorem rootSum_conj {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (h : formUnitaryGroup J₀)
    (u : besselRad J₀ c₀ r) : rootSum (besselConj J₀ c₀ r h u) = rootSum u := by
  dsimp [rootSum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; have hk := k.isLt
  change ((coreLift J₀ c₀ r h).1 * u.1.1 * ((coreLift J₀ c₀ r h).1)⁻¹).val
    (rootRow n r k) (rootCol n r k) = _
  rw [show ((coreLift J₀ c₀ r h).1)⁻¹ = (coreLift J₀ c₀ r h⁻¹).1 from by
    rw [← Subgroup.coe_inv, ← map_inv], Units.val_mul, Units.val_mul]
  change (coreMat n r h.1.val * u.1.1.val * coreMat n r h⁻¹.1.val)
    (rootRow n r k) (rootCol n r k) = _
  exact (mul_coreMat_out_col _ h⁻¹.1.val (by dsimp [rootCol]; split_ifs <;> dsimp <;> omega)).trans
    (coreMat_mul_out_row h.1.val _ (by dsimp [rootRow]; omega))

/-- Evaluating `rootSum` on `flagUnip` at step `k, k + 1` recovers `t`. -/
theorem rootSum_flagUnip {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (k : Fin r) (hk1 : (k : ℕ) + 1 < r)
    (t : E) :
    rootSum (flagUnip J₀ c₀ r k ⟨(k : ℕ) + 1, hk1⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)) t) =
      t := by
  dsimp [rootSum, flagUnip]; refine (Finset.sum_eq_single k (fun m _ hmk ↦ ?_)
    (fun hm ↦ False.elim (hm (Finset.mem_univ k)))).trans ?_
  · have := m.isLt; have hmk' : (k : ℕ) ≠ (m : ℕ) := fun h ↦ hmk (Fin.ext h.symm)
    simp [Matrix.one_apply_ne (rootRow_ne_rootCol n r m), Fin.ext_iff, rootRow, hmk',
      show n + 2 * r - ((k : ℕ) + 1) ≠ (m : ℕ) by omega]
  · simp [Matrix.one_apply_ne (rootRow_ne_rootCol n r k), Fin.ext_iff, rootRow,
      show rootCol n r k = ⟨(k : ℕ) + 1, by omega⟩ from ite_eq_left hk1,
      show n + 2 * r - ((k : ℕ) + 1) ≠ (k : ℕ) by omega]

/-- Evaluating `rootSum` on `anchorUnip` at `k = r - 1` recovers `t`. -/
theorem rootSum_anchorUnip {E : Type*} [Field E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (hr : 1 ≤ r)
    (hc₀ : star c₀ = c₀) (hc₀_ne : c₀ ≠ 0) (h2 : (2 : E) ≠ 0) (t : E) :
    let k : Fin r := ⟨r - 1, by omega⟩
    rootSum (anchorUnip J₀ c₀ r hc₀ hc₀_ne h2 k t) = t := by
  intro k; dsimp [rootSum, anchorUnip]; refine (Finset.sum_eq_single k (fun m _ hmk ↦ ?_)
    (fun hm ↦ False.elim (hm (Finset.mem_univ k)))).trans ?_
  · have := m.isLt; have hmk' : r - 1 ≠ (m : ℕ) := fun h ↦ hmk (Fin.ext (by dsimp [k]; omega))
    simp [Matrix.one_apply_ne (rootRow_ne_rootCol n r m), Fin.ext_iff, rootRow, k, hmk',
      show r + n ≠ (m : ℕ) by omega]
  · simp [Matrix.one_apply_ne (rootRow_ne_rootCol n r k), Fin.ext_iff, rootRow, k,
      show rootCol n r k = ⟨r + n, by omega⟩ from by
        dsimp [rootCol, k]; rw [ite_eq_right (by omega)],
      show n + 2 * r - (r - 1) ≠ r + n by omega]

section BesselChars
variable {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
  (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) {M : Type*} [CommMonoid M] (ψ₀ : AddChar E M)

/-- Multiplicative Bessel character `ψ_{N_r, ψ₀}(u) = ψ₀ (rootSum u)` for `ψ₀ : AddChar E M`. -/
@[expose] def besselPsi : besselRad J₀ c₀ r →* M where
  toFun u := ψ₀ (rootSum u)
  map_one' := by simp [rootSum_one, ψ₀.map_zero_eq_one]
  map_mul' u v := by rw [rootSum_mul, ψ₀.map_add_eq_mul]

/-- Evaluating `besselPsi` applies `ψ₀` to `rootSum`. -/
@[scoped simp] theorem besselPsi_apply (u : besselRad J₀ c₀ r) :
    besselPsi J₀ c₀ r ψ₀ u = ψ₀ (rootSum u) := rfl

/-- The character `besselPsi J₀ c₀ r ψ₀` is invariant under `U(J₀)`-conjugation. -/
theorem besselPsi_conj (h : formUnitaryGroup J₀) (u : besselRad J₀ c₀ r) :
    besselPsi J₀ c₀ r ψ₀ (besselConj J₀ c₀ r h u) = besselPsi J₀ c₀ r ψ₀ u := by
  simp [rootSum_conj]

/-- Semidirect Bessel character extending `besselPsi` trivially on `U(J₀)`. -/
@[expose] def besselChi : besselRad J₀ c₀ r ⋊[besselConj J₀ c₀ r] formUnitaryGroup J₀ →* M where
  toFun x := besselPsi J₀ c₀ r ψ₀ x.left
  map_one' := by simp
  map_mul' x y := by rw [besselPsi_apply, besselPsi_apply, besselPsi_apply,
    SemidirectProduct.mul_left, rootSum_mul, rootSum_conj, ψ₀.map_add_eq_mul]

/-- `besselChi` restricts trivially to `U(J₀)`. -/
@[scoped simp] theorem besselChi_inr (h : formUnitaryGroup J₀) :
    besselChi J₀ c₀ r ψ₀ (SemidirectProduct.inr h) = 1 := by simp [besselChi]

/-- On `⟨u, h⟩`, `besselChi` evaluates to `besselPsi J₀ c₀ r ψ₀ u`. -/
theorem besselChi_mk (u : besselRad J₀ c₀ r) (h : formUnitaryGroup J₀) :
    besselChi J₀ c₀ r ψ₀ ⟨u, h⟩ = besselPsi J₀ c₀ r ψ₀ u := rfl

end BesselChars

/-- Nontriviality of `besselPsi` whenever `1 ≤ r`, `c₀* = c₀ ≠ 0`, `2 ≠ 0`, and `ψ₀ ≠ 1`. -/
theorem besselPsi_ne_one_of_nontrivial {E : Type*} [Field E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (hr : 1 ≤ r) (hc₀ : star c₀ = c₀)
    (hc₀_ne : c₀ ≠ 0) (h2 : (2 : E) ≠ 0) {M : Type*} [CommMonoid M] {ψ₀ : AddChar E M}
    (hψ : ∃ x : E, ψ₀ x ≠ 1) : besselPsi J₀ c₀ r ψ₀ ≠ 1 := by
  rcases hψ with ⟨x, hx⟩; intro heq
  have h1 := congrArg (fun f : besselRad J₀ c₀ r →* M ↦
    f (anchorUnip J₀ c₀ r hc₀ hc₀_ne h2 ⟨r - 1, by omega⟩ x)) heq
  rw [besselPsi_apply, rootSum_anchorUnip J₀ c₀ r hr hc₀ hc₀_ne h2 x, MonoidHom.one_apply] at h1
  exact hx h1

/-- Unitary additive character `z ↦ Circle.exp ((α * z).re)` on `(ℂ, +)`. -/
@[expose] noncomputable def complexBesselAddChar (α : ℂ) : AddChar ℂ Circle where
  toFun z := Circle.exp (α * z).re
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [mul_add, Complex.add_re, Circle.exp_add]

section ComplexBessel
variable {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) (r : ℕ)

/-- Unitary `Circle`-valued Bessel character on `besselRad J₀ c₀ r`. -/
@[expose] noncomputable def unitaryBesselPsi (α : ℂ) : besselRad J₀ c₀ r →* Circle :=
  besselPsi J₀ c₀ r (complexBesselAddChar α)

/-- Unitary `Circle`-valued semidirect Bessel character extending `unitaryBesselPsi`. -/
@[expose] noncomputable def unitaryBesselChi (α : ℂ) :
    besselRad J₀ c₀ r ⋊[besselConj J₀ c₀ r] formUnitaryGroup J₀ →* Circle :=
  besselChi J₀ c₀ r (complexBesselAddChar α)

/-- Unitarity: every value of `unitaryBesselPsi` has complex modulus `1`. -/
theorem norm_unitaryBesselPsi (α : ℂ) (u : besselRad J₀ c₀ r) :
    ‖(unitaryBesselPsi J₀ c₀ r α u : ℂ)‖ = 1 := Circle.norm_coe _

/-- Unitarity: every value of `unitaryBesselChi` has complex modulus `1`. -/
theorem norm_unitaryBesselChi (α : ℂ)
    (g : besselRad J₀ c₀ r ⋊[besselConj J₀ c₀ r] formUnitaryGroup J₀) :
    ‖(unitaryBesselChi J₀ c₀ r α g : ℂ)‖ = 1 := Circle.norm_coe _

/-- Genericity: `unitaryBesselPsi` is nontrivial whenever `α ≠ 0`, `1 ≤ r`, and `c₀* = c₀ ≠ 0`. -/
theorem unitaryBesselPsi_ne_one {α : ℂ} (hα : α ≠ 0) (hr : 1 ≤ r) (hc₀ : star c₀ = c₀)
    (hc₀_ne : c₀ ≠ 0) : unitaryBesselPsi J₀ c₀ r α ≠ 1 := by
  refine besselPsi_ne_one_of_nontrivial J₀ c₀ r hr hc₀ hc₀_ne two_ne_zero ⟨(Real.pi : ℂ) / α, ?_⟩
  intro heq; have hval := congrArg Subtype.val heq
  change (Circle.exp (α * ((Real.pi : ℂ) / α)).re : ℂ) = 1 at hval
  rw [mul_div_cancel₀ _ hα, Complex.ofReal_re, Circle.coe_exp, Complex.exp_pi_mul_I] at hval
  norm_num at hval

end ComplexBessel

end PaperLib.RepresentationTheory.ClassicalGroups.BesselHomBound

end
