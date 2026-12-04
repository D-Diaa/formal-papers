module

public import PaperLib.NumberTheory.BinaryForm.ValueSet.Automorphisms
public import PaperLib.NumberTheory.IntegralLattice.LatticeCovering.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Diagonal Preimage Lattices, Isomorphism Coset Coverings, and Degree-Two Sharpness

This module develops canonical diagonal matrices in $\mathrm{GL}_2(K)$, exact preimage lattice
identifications and index formulas $[\mathbb{Z}^2 : L(\mathrm{diag}(a, b))] =
\mathrm{den}(a)\,\mathrm{den}(b)$ for $a, b \in \mathbb{Q}$, unconditional coset-covering and
automorphism-group conjugacy lemmas for binary forms, and degree-$2$ sharpness witnesses under
standard Lean axioms:

* Exact preimage lattice $L(\mathrm{diag}(a, b)) = \mathrm{spanCols}(\mathrm{den}(a), 0, 0,
  \mathrm{den}(b))$ and index formula $[\mathbb{Z}^2 : L(\mathrm{diag}(a, b))] =
  \mathrm{den}(a)\,\mathrm{den}(b)$ for arbitrary $a, b \in \mathbb{Q}$, specializing to
  $L(\mathrm{diag}(m, k^{-1})) = \{(x_1, x_2) \in \mathbb{Z}^2 : x_2 \equiv 0 \pmod{k}\}$ of
  index $k$ for $m \in \mathbb{Z}$ and $k \ge 1$.
* Unconditional coset-covering equalities relating unions of preimage lattices over
  $\mathrm{Isom}(F_1 \to F_2, \mathbb{Q})$ to cosets of $\mathrm{Aut}(F_1, \mathbb{Q})$ and
  $\mathrm{Aut}(F_2, \mathbb{Q})$, together with $\mathrm{GL}_2(\mathbb{Q})$-conjugacy of
  automorphism groups and $\mathrm{GL}_2(\mathbb{Z})$-invariance of preimage lattices and indices.
* Degree-$2$ sharpness counterexamples demonstrating that `3 ≤ d` cannot be relaxed to `d = 2` in
  $\mathbf{D}_4$-rigidity or extraordinary-pair classification.

## Main declarations

* `PaperLib.NumberTheory.BinaryForm.ValueSet.diagGL`: the diagonal matrix
  $\mathrm{diag}(a, b) \in \mathrm{GL}_2(K)$ for nonzero $a, b \in K$.
* `PaperLib.NumberTheory.BinaryForm.ValueSet.preimageLattice_diagonal`,
  `PaperLib.NumberTheory.BinaryForm.ValueSet.index_preimageLattice_diagonal`: exact identification
  and index formula $[\mathbb{Z}^2 : L(\mathrm{diag}(a, b))] = \mathrm{den}(a)\,\mathrm{den}(b)$.
* `PaperLib.NumberTheory.BinaryForm.ValueSet.iUnion_preimageLattice_isomSet_symm_eq_left_coset`,
  `PaperLib.NumberTheory.BinaryForm.ValueSet.isGL2Conjugate_autGroup_pair`: unconditional
  coset-covering and automorphism-conjugacy lemmas.
* `PaperLib.NumberTheory.BinaryForm.ValueSet.pythagoreanRotGL`,
  `PaperLib.NumberTheory.BinaryForm.ValueSet.eisensteinNormForm`,
  `PaperLib.NumberTheory.BinaryForm.ValueSet.subringNormForm`,
  `PaperLib.NumberTheory.BinaryForm.ValueSet.autGroup_sumPowForm_two_ne_dihedralD4`,
  `PaperLib.NumberTheory.BinaryForm.ValueSet.exists_extraordinaryPair_deg_two`: degree-$2$
  sharpness witnesses and counterexamples under standard Lean axioms.
-/

public section

namespace PaperLib.NumberTheory.BinaryForm.ValueSet

open Matrix MvPolynomial NumberTheory.BinaryFormValueSet NumberTheory.LatticeCovering

/-! ### Canonical diagonal matrices and preimage lattices -/

section DiagonalMatrices

/-- The diagonal matrix $\mathrm{diag}(a, b) \in \mathrm{GL}_2(K)$ for nonzero elements
$a, b \in K$ of a field $K$. -/
@[expose]
def diagGL {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : GL (Fin 2) K :=
  ⟨Matrix.diagonal ![a, b], Matrix.diagonal ![a⁻¹, b⁻¹],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb]⟩

@[simp]
theorem coe_diagGL {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((diagGL ha hb : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = Matrix.diagonal ![a, b] :=
  rfl

@[simp]
theorem coe_diagGL_inv {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (((diagGL ha hb)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.diagonal ![a⁻¹, b⁻¹] :=
  rfl

/-- Explicit $2 \times 2$ matrix representation of `Matrix.diagonal ![a, b]`. -/
theorem diagonal_fin_two {R : Type*} [Zero R] (a b : R) :
    Matrix.diagonal ![a, b] = !![a, 0; 0, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma exists_int_rat_mul_iff (q : ℚ) (z : ℤ) :
    (∃ w : ℤ, q * (z : ℚ) = w) ↔ (q.den : ℤ) ∣ z := by
  have hmul_den : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  constructor
  · rintro ⟨w, hw⟩
    have hmul : q.num * z = (q.den : ℤ) * w := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      calc
        (q.num : ℚ) * (z : ℚ) = (q * (q.den : ℚ)) * (z : ℚ) := by rw [hmul_den]
        _ = (q.den : ℚ) * (q * (z : ℚ)) := by ring
        _ = (q.den : ℚ) * (w : ℚ) := by rw [hw]
    have hdvd_nat : q.den ∣ q.num.natAbs * z.natAbs := by
      rw [← Int.natAbs_mul, hmul, Int.natAbs_mul]
      exact dvd_mul_right _ _
    exact Int.natCast_dvd.mpr (q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat)
  · rintro ⟨k, rfl⟩
    refine ⟨q.num * k, ?_⟩
    push_cast
    calc
      q * ((q.den : ℚ) * (k : ℚ)) = (q * (q.den : ℚ)) * (k : ℚ) := by ring
      _ = (q.num : ℚ) * (k : ℚ) := by rw [hmul_den]

/-- For any rational numbers $a, b \in \mathbb{Q}$, the preimage lattice
$L(\mathrm{diag}(a, b))$ equals $\mathrm{spanCols}(\mathrm{den}(a), 0, 0, \mathrm{den}(b)) =
\{(x_1, x_2) \in \mathbb{Z}^2 : \mathrm{den}(a) \mid x_1 \land \mathrm{den}(b) \mid x_2\}$. -/
theorem preimageLattice_diagonal (a b : ℚ) :
    preimageLattice (Matrix.diagonal ![a, b]) = spanCols (a.den : ℤ) 0 0 (b.den : ℤ) := by
  ext x
  rw [mem_preimageLattice_iff, mem_spanCols_iff]
  simp only [Fin.forall_fin_two, diagonal_fin_two, mulVec, dotProduct, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Function.comp_apply, zero_mul, add_zero, zero_add]
  rw [exists_int_rat_mul_iff, exists_int_rat_mul_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨u, v, ?_⟩
    ext i
    fin_cases i <;> simp [hu, hv, mul_comm]
  · rintro ⟨u, v, huv⟩
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one,
      mul_zero, add_zero, zero_add] at h0 h1
    exact ⟨⟨u, by linarith⟩, ⟨v, by linarith⟩⟩

/-- For any rational numbers $a, b \in \mathbb{Q}$, the preimage lattice of
$\mathrm{diag}(a, b)$ has index $[\mathbb{Z}^2 : L(\mathrm{diag}(a, b))] =
\mathrm{den}(a)\,\mathrm{den}(b)$. -/
theorem index_preimageLattice_diagonal (a b : ℚ) :
    (preimageLattice (Matrix.diagonal ![a, b])).index = a.den * b.den := by
  rw [preimageLattice_diagonal]
  have ha0 : (a.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr a.den_nz
  have hb0 : (b.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr b.den_nz
  have hdet : (a.den : ℤ) * (b.den : ℤ) - 0 * 0 ≠ 0 := by simp [mul_ne_zero ha0 hb0]
  rw [index_spanCols hdet]
  simp [Int.natAbs_mul]

/-- Preimage lattice of `diagGL ha hb` for nonzero rational entries $a, b \in \mathbb{Q}$. -/
theorem preimageLattice_diagGL {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    preimageLattice ((diagGL ha hb : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      spanCols (a.den : ℤ) 0 0 (b.den : ℤ) := by
  rw [coe_diagGL, preimageLattice_diagonal]

/-- Index formula $[\mathbb{Z}^2 : L(\mathrm{diag}(a, b))] = \mathrm{den}(a)\,\mathrm{den}(b)$
for `diagGL ha hb`. -/
theorem index_preimageLattice_diagGL {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (preimageLattice ((diagGL ha hb : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)).index =
      a.den * b.den := by
  rw [coe_diagGL, index_preimageLattice_diagonal]

/-- When $m \in \mathbb{Z}$ and $k \in \mathbb{N}$ with $k \neq 0$, the preimage lattice
$L(\mathrm{diag}(m, k^{-1}))$ equals $\{(x_1, x_2) \in \mathbb{Z}^2 :
x_2 \equiv 0 \pmod{k}\}$. -/
theorem preimageLattice_diagonal_int_invNat (m : ℤ) {k : ℕ} (hk : k ≠ 0) :
    preimageLattice (Matrix.diagonal ![(m : ℚ), (k : ℚ)⁻¹]) = modLattice 0 1 k := by
  ext x
  rw [mem_preimageLattice_iff, mem_modLattice_iff_dvd]
  simp only [Fin.forall_fin_two, diagonal_fin_two, mulVec, dotProduct, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Function.comp_apply, zero_mul, add_zero, zero_add, one_mul]
  rw [exists_int_rat_mul_iff, exists_int_rat_mul_iff]
  have hm : ((m : ℚ)).den = 1 := Rat.den_intCast m
  have hinv : ((k : ℚ)⁻¹).den = k := Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero hk)
  simp [hm, hinv]

/-- When $m \in \mathbb{Z}$ and $k \in \mathbb{N}$ with $k \neq 0$, the preimage lattice of
$\mathrm{diag}(m, k^{-1})$ has index $[\mathbb{Z}^2 : L(\mathrm{diag}(m, k^{-1}))] = k$. -/
theorem index_preimageLattice_diagonal_int_invNat (m : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (preimageLattice (Matrix.diagonal ![(m : ℚ), (k : ℚ)⁻¹])).index = k := by
  rw [preimageLattice_diagonal_int_invNat m hk]
  exact index_modLattice_one_right 0 hk

end DiagonalMatrices

/-! ### Unconditional coset coverings, conjugacy, and $\mathrm{GL}_2(\mathbb{Z})$-invariance -/

section CosetCoveringsAndConjugacy

/-- Conjugacy of automorphism groups across `isomSet` and `IsGL2ZEquiv`: if
$\rho \in \mathrm{Isom}(F_2 \to F_1, K)$ and $G \sim_{\mathrm{GL}_2(\mathbb{Z})} F_2$, then
$\mathrm{Aut}(G, K)$ and $\mathrm{Aut}(F_1, K)$ are $\mathrm{GL}_2(K)$-conjugate. -/
theorem isGL2Conjugate_autGroup_of_isGL2ZEquiv_of_isomSet {K : Type*} [Field K] {d : ℕ}
    {F₁ F₂ G : homogeneousSubmodule (Fin 2) K d} {ρ : GL (Fin 2) K}
    (hρ : ρ ∈ isomSet F₂ F₁) (hG : IsGL2ZEquiv G F₂) :
    IsGL2Conjugate (autGroup G) (autGroup F₁) :=
  isGL2Conjugate_trans (isGL2Conjugate_autGroup_of_isGL2ZEquiv hG)
    (isGL2Conjugate_symm (isGL2Conjugate_autGroup_of_isomSet hρ))

/-- Transporting `IsGL2Conjugate` along `isomSet`: if $\gamma \in \mathrm{Isom}(G_2 \to G_1, K)$
and $\mathrm{Aut}(G_1, K)$ is conjugate to $H$, then $\mathrm{Aut}(G_2, K)$ is conjugate to
$H$. -/
theorem isGL2Conjugate_autGroup_of_isomSet_trans {K : Type*} [Field K] {d : ℕ}
    {G₁ G₂ : homogeneousSubmodule (Fin 2) K d} {H : Subgroup (GL (Fin 2) K)}
    {γ : GL (Fin 2) K} (hγ : γ ∈ isomSet G₂ G₁) (hconj : IsGL2Conjugate (autGroup G₁) H) :
    IsGL2Conjugate (autGroup G₂) H :=
  isGL2Conjugate_trans (isGL2Conjugate_symm (isGL2Conjugate_autGroup_of_isomSet hγ)) hconj

/-- If $F_1 = F_2 \circ \rho$, $G_1 = G_2 \circ \gamma$, and $(G_1, G_2)$ is
$\mathrm{GL}_2(\mathbb{Z})$-equivalent to $(F_1, F_2)$ or $(F_2, F_1)$, then both
$\mathrm{Aut}(G_1, K)$ and $\mathrm{Aut}(G_2, K)$ are $\mathrm{GL}_2(K)$-conjugate to
$\mathrm{Aut}(F_1, K)$. -/
theorem isGL2Conjugate_autGroup_pair {K : Type*} [Field K] {d : ℕ}
    {F₁ F₂ G₁ G₂ : homogeneousSubmodule (Fin 2) K d} {ρ γ : GL (Fin 2) K}
    (hρ : ρ ∈ isomSet F₂ F₁) (hγ : γ ∈ isomSet G₂ G₁)
    (heq : (IsGL2ZEquiv G₁ F₁ ∧ IsGL2ZEquiv G₂ F₂) ∨
      (IsGL2ZEquiv G₁ F₂ ∧ IsGL2ZEquiv G₂ F₁)) :
    IsGL2Conjugate (autGroup G₁) (autGroup F₁) ∧
      IsGL2Conjugate (autGroup G₂) (autGroup F₁) := by
  have hconjG1 : IsGL2Conjugate (autGroup G₁) (autGroup F₁) := by
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact isGL2Conjugate_autGroup_of_isGL2ZEquiv h1
    · exact isGL2Conjugate_autGroup_of_isGL2ZEquiv_of_isomSet hρ h1
  exact ⟨hconjG1, isGL2Conjugate_autGroup_of_isomSet_trans hγ hconjG1⟩

/-- Left-coset union identity for `isomSet` in the reverse direction: if
$\gamma \in \mathrm{Isom}(F_2 \to F_1, \mathbb{Q})$, then
$\bigcup_{\tau \in \mathrm{Isom}(F_1 \to F_2, \mathbb{Q})} L(\tau) =
\bigcup_{\sigma \in \mathrm{Aut}(F_2, \mathbb{Q})} L(\gamma^{-1} \sigma)$. -/
theorem iUnion_preimageLattice_isomSet_symm_eq_left_coset {d : ℕ}
    {F₁ F₂ : homogeneousSubmodule (Fin 2) ℚ d} {γ : GL (Fin 2) ℚ}
    (hγ : γ ∈ isomSet F₂ F₁) :
    (⋃ τ ∈ isomSet F₁ F₂,
      (preimageLattice (τ : Matrix (Fin 2) (Fin 2) ℚ) : Set (Fin 2 → ℤ))) =
    ⋃ σ ∈ autGroup F₂,
      (preimageLattice (((γ⁻¹ * σ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) :
        Set (Fin 2 → ℤ)) := by
  rw [isomSet_symm_eq_left_coset hγ]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, exists_prop,
    exists_exists_and_eq_and]

/-- Right-coset union identity for `isomSet` in the reverse direction: if
$\gamma \in \mathrm{Isom}(F_2 \to F_1, \mathbb{Q})$, then
$\bigcup_{\tau \in \mathrm{Isom}(F_1 \to F_2, \mathbb{Q})} L(\tau) =
\bigcup_{\sigma \in \mathrm{Aut}(F_1, \mathbb{Q})} L(\sigma \gamma^{-1})$. -/
theorem iUnion_preimageLattice_isomSet_symm_eq_right_coset {d : ℕ}
    {F₁ F₂ : homogeneousSubmodule (Fin 2) ℚ d} {γ : GL (Fin 2) ℚ}
    (hγ : γ ∈ isomSet F₂ F₁) :
    (⋃ τ ∈ isomSet F₁ F₂,
      (preimageLattice (τ : Matrix (Fin 2) (Fin 2) ℚ) : Set (Fin 2 → ℤ))) =
    ⋃ σ ∈ autGroup F₁,
      (preimageLattice (((σ * γ⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) :
        Set (Fin 2 → ℤ)) := by
  rw [isomSet_symm_eq_right_coset hγ]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, exists_prop,
    exists_exists_and_eq_and]

/-- Left-coset union identity for `isomSet`: if $\gamma \in \mathrm{Isom}(F_1 \to F_2, \mathbb{Q})$,
then $\bigcup_{\tau \in \mathrm{Isom}(F_1 \to F_2, \mathbb{Q})} L(\tau) =
\bigcup_{\sigma \in \mathrm{Aut}(F_2, \mathbb{Q})} L(\gamma \sigma)$. -/
theorem iUnion_preimageLattice_isomSet_eq_left_coset {d : ℕ}
    {F₁ F₂ : homogeneousSubmodule (Fin 2) ℚ d} {γ : GL (Fin 2) ℚ}
    (hγ : γ ∈ isomSet F₁ F₂) :
    (⋃ τ ∈ isomSet F₁ F₂,
      (preimageLattice (τ : Matrix (Fin 2) (Fin 2) ℚ) : Set (Fin 2 → ℤ))) =
    ⋃ σ ∈ autGroup F₂,
      (preimageLattice (((γ * σ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) :
        Set (Fin 2 → ℤ)) := by
  rw [isomSet_eq_left_coset hγ]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, exists_prop,
    exists_exists_and_eq_and]

/-- Right-coset union identity for `isomSet`: if $\gamma \in \mathrm{Isom}(F_1 \to F_2,
\mathbb{Q})$, then $\bigcup_{\tau \in \mathrm{Isom}(F_1 \to F_2, \mathbb{Q})} L(\tau) =
\bigcup_{\sigma \in \mathrm{Aut}(F_1, \mathbb{Q})} L(\sigma \gamma)$. -/
theorem iUnion_preimageLattice_isomSet_eq_right_coset {d : ℕ}
    {F₁ F₂ : homogeneousSubmodule (Fin 2) ℚ d} {γ : GL (Fin 2) ℚ}
    (hγ : γ ∈ isomSet F₁ F₂) :
    (⋃ τ ∈ isomSet F₁ F₂,
      (preimageLattice (τ : Matrix (Fin 2) (Fin 2) ℚ) : Set (Fin 2 → ℤ))) =
    ⋃ σ ∈ autGroup F₁,
      (preimageLattice (((σ * γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) :
        Set (Fin 2 → ℤ)) := by
  rw [isomSet_eq_right_coset hγ]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, exists_prop,
    exists_exists_and_eq_and]

/-- Equivalence of $\mathbb{Z}^2$-covering between `isomSet F₁ F₂` and the left coset
$\gamma^{-1} \mathrm{Aut}(F_2, \mathbb{Q})$ when $\gamma \in \mathrm{Isom}(F_2 \to F_1,
\mathbb{Q})$. -/
theorem iUnion_preimageLattice_isomSet_symm_eq_univ_iff {d : ℕ}
    {F₁ F₂ : homogeneousSubmodule (Fin 2) ℚ d} {γ : GL (Fin 2) ℚ}
    (hγ : γ ∈ isomSet F₂ F₁) :
    (⋃ τ ∈ isomSet F₁ F₂,
      (preimageLattice (τ : Matrix (Fin 2) (Fin 2) ℚ) : Set (Fin 2 → ℤ))) = Set.univ ↔
    (⋃ σ ∈ autGroup F₂,
      (preimageLattice (((γ⁻¹ * σ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) :
        Set (Fin 2 → ℤ))) = Set.univ := by
  rw [iUnion_preimageLattice_isomSet_symm_eq_left_coset hγ]

/-- Left multiplication by $\sigma \in \mathrm{GL}_2(\mathbb{Z})$ preserves the preimage
lattice $L(\gamma)$. -/
theorem preimageLattice_GL2Z_mul (σ : GL (Fin 2) ℤ) (γ : Matrix (Fin 2) (Fin 2) ℚ) :
    preimageLattice (((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) * γ) =
      preimageLattice γ := by
  ext x
  rw [mem_preimageLattice_iff_exists_vec, mem_preimageLattice_iff_exists_vec]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨((σ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ y, ?_⟩
    have hmul : (((σ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) *
        ((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    calc
      γ *ᵥ (Int.cast ∘ x)
          = 1 *ᵥ (γ *ᵥ (Int.cast ∘ x)) := by simp
      _ = ((((σ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) *
            ((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ))) *ᵥ
            (γ *ᵥ (Int.cast ∘ x)) := by rw [hmul]
      _ = (((σ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) *ᵥ
            ((((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) * γ) *ᵥ
              (Int.cast ∘ x)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (((σ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) *ᵥ
            (Int.cast ∘ y) := by rw [hy]
      _ = Int.cast ∘ (((σ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ y) := by
            ext i
            simp [Matrix.mulVec, dotProduct]
  · rintro ⟨y, hy⟩
    refine ⟨(σ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ y, ?_⟩
    calc
      (((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) * γ) *ᵥ (Int.cast ∘ x)
          = ((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) *ᵥ
              (γ *ᵥ (Int.cast ∘ x)) := by rw [← Matrix.mulVec_mulVec]
      _ = ((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) *ᵥ (Int.cast ∘ y) := by
            rw [hy]
      _ = Int.cast ∘ ((σ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ y) := by
            ext i
            simp [Matrix.mulVec, dotProduct]

/-- Right multiplication by $\sigma \in \mathrm{GL}_2(\mathbb{Z})$ preserves the index of the
preimage lattice $L(\gamma)$. -/
theorem index_preimageLattice_mul_GL2Z (γ : Matrix (Fin 2) (Fin 2) ℚ) (σ : GL (Fin 2) ℤ) :
    (preimageLattice (γ * ((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)))).index =
      (preimageLattice γ).index := by
  let e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) :=
    { toFun := fun x ↦ (σ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x
      invFun := fun y ↦ ((σ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ y
      left_inv := fun x ↦ by
        dsimp
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
      right_inv := fun y ↦ by
        dsimp
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
      map_add' := fun x y ↦ Matrix.mulVec_add _ x y }
  have hcomap :
      preimageLattice (γ * ((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ))) =
        (preimageLattice γ).comap e.toAddMonoidHom := by
    ext x
    simp only [AddSubgroup.mem_comap, mem_preimageLattice_iff_exists_vec, e,
      AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    have hmul :
        (γ * ((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ))) *ᵥ (Int.cast ∘ x) =
          γ *ᵥ (Int.cast ∘ ((σ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec]
      congr 1
      ext i
      simp [Matrix.mulVec, dotProduct]
    rw [hmul]
  rw [hcomap]
  exact AddSubgroup.index_comap_of_surjective (preimageLattice γ) e.surjective

end CosetCoveringsAndConjugacy

/-! ### Degree-two sharpness witnesses and counterexamples -/

section DegreeTwoSharpness

/-- The Pythagorean orthogonal matrix $\frac{1}{5} \begin{pmatrix} 3 & 4 \\ -4 & 3
\end{pmatrix} \in \mathrm{GL}_2(\mathbb{Q})$, witnessing that $\mathrm{Aut}(X^2 + Y^2,
\mathbb{Q})$ strictly contains $\mathbf{D}_4(\mathbb{Q})$. -/
@[expose]
def pythagoreanRotGL : GL (Fin 2) ℚ :=
  ⟨!![3 / 5, 4 / 5; -4 / 5, 3 / 5],
    !![3 / 5, -4 / 5; 4 / 5, 3 / 5],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num⟩

@[simp]
theorem coe_pythagoreanRotGL :
    ((pythagoreanRotGL : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![3 / 5, 4 / 5; -4 / 5, 3 / 5] :=
  rfl

/-- The Pythagorean rotation `pythagoreanRotGL` lies in $\mathrm{Aut}(X^2 + Y^2, \mathbb{Q})$. -/
theorem pythagoreanRotGL_mem_autGroup_sumPowForm_two :
    pythagoreanRotGL ∈ autGroup (sumPowForm ℚ 2) := by
  rw [mem_autGroup_iff]
  apply Subtype.ext
  simp only [coe_actMatrix, coe_sumPowForm, coe_pythagoreanRotGL, Fin.isValue, map_add, map_pow,
    linearSubst_X, Fin.sum_univ_two]
  have h00 : (!![3 / 5, 4 / 5; -4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 3 / 5 := rfl
  have h01 : (!![3 / 5, 4 / 5; -4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 4 / 5 := rfl
  have h10 : (!![3 / 5, 4 / 5; -4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = -4 / 5 := rfl
  have h11 : (!![3 / 5, 4 / 5; -4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 3 / 5 := rfl
  rw [h00, h01, h10, h11]
  trans C ((3 / 5 : ℚ) ^ 2 + (-4 / 5 : ℚ) ^ 2) * X 0 ^ 2 +
      C (2 * (3 / 5 : ℚ) * (4 / 5 : ℚ) + 2 * (-4 / 5 : ℚ) * (3 / 5 : ℚ)) * (X 0 * X 1) +
      C ((4 / 5 : ℚ) ^ 2 + (3 / 5 : ℚ) ^ 2) * X 1 ^ 2
  · simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  · norm_num

/-- The Pythagorean rotation `pythagoreanRotGL` does not belong to $\mathbf{D}_4(\mathbb{Q})$. -/
theorem pythagoreanRotGL_not_mem_dihedralD4 :
    pythagoreanRotGL ∉ dihedralD4 ℚ := by
  intro hmem
  have hpow := pow_four_eq_one_of_mem_dihedralD4 hmem
  have hpowM : ((pythagoreanRotGL : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) ^ 4 = 1 := by
    simpa using congrArg Units.val hpow
  have h00 := congrFun (congrFun hpowM 0) 0
  simp [pythagoreanRotGL, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

/-- In degree $d = 2$, $\mathbf{D}_4(\mathbb{Q}) \le \mathrm{Aut}(X^2 + Y^2, \mathbb{Q})$. -/
theorem dihedralD4_le_autGroup_sumPowForm_two :
    dihedralD4 ℚ ≤ autGroup (sumPowForm ℚ 2) := by
  have hA1 : d4A1 ℚ ∈ autGroup (sumPowForm ℚ 2) := by
    rw [mem_autGroup_iff]
    apply Subtype.ext
    simp only [coe_actMatrix, coe_sumPowForm, coe_d4A1, map_add, map_pow, linearSubst_X,
      Fin.sum_univ_two, Fin.isValue]
    have h00 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 := rfl
    have h01 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 1 := rfl
    have h10 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = -1 := rfl
    have h11 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 := rfl
    rw [h00, h01, h10, h11]
    simp only [map_zero, map_one, map_neg, zero_mul, one_mul, neg_mul, zero_add, add_zero]
    ring
  have hA2 : d4A2 ℚ ∈ autGroup (sumPowForm ℚ 2) := by
    rw [mem_autGroup_iff]
    apply Subtype.ext
    simp only [coe_actMatrix, coe_sumPowForm, coe_d4A2, map_add, map_pow, linearSubst_X,
      Fin.sum_univ_two, Fin.isValue]
    have h00 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 := rfl
    have h01 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 1 := rfl
    have h10 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 1 := rfl
    have h11 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 := rfl
    rw [h00, h01, h10, h11]
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
    ring
  have hA3 : d4A3 ℚ ∈ autGroup (sumPowForm ℚ 2) := by
    rw [← d4A1_mul_d4A2 ℚ]
    exact (autGroup (sumPowForm ℚ 2)).mul_mem hA1 hA2
  have hneg1 : (-1 : GL (Fin 2) ℚ) ∈ autGroup (sumPowForm ℚ 2) := by
    rw [← d4A1_sq ℚ]
    exact (autGroup (sumPowForm ℚ 2)).pow_mem hA1 2
  intro γ hγ
  rw [mem_dihedralD4_iff] at hγ
  rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (autGroup (sumPowForm ℚ 2)).one_mem
  · exact hA1
  · exact hA2
  · exact hA3
  · exact hneg1
  · simpa using (autGroup (sumPowForm ℚ 2)).mul_mem hneg1 hA1
  · simpa using (autGroup (sumPowForm ℚ 2)).mul_mem hneg1 hA2
  · simpa using (autGroup (sumPowForm ℚ 2)).mul_mem hneg1 hA3

/-- **Sharpness of `3 ≤ d` for $\mathbf{D}_4$-rigidity**: in degree $d = 2$, $X^2 + Y^2$ has
nonzero discriminant and $\mathbf{D}_4(\mathbb{Q}) \le \mathrm{Aut}(X^2 + Y^2, \mathbb{Q})$, yet
`pythagoreanRotGL` lies in $\mathrm{Aut}(X^2 + Y^2, \mathbb{Q}) \setminus
\mathbf{D}_4(\mathbb{Q})$, so $\mathrm{Aut}(X^2 + Y^2, \mathbb{Q}) \neq
\mathbf{D}_4(\mathbb{Q})$. -/
theorem autGroup_sumPowForm_two_ne_dihedralD4 :
    NonzeroDiscriminant (sumPowForm ℚ 2) ∧
    dihedralD4 ℚ ≤ autGroup (sumPowForm ℚ 2) ∧
    autGroup (sumPowForm ℚ 2) ≠ dihedralD4 ℚ := by
  refine ⟨nonzeroDiscriminant_sumPowForm (K := ℚ) (d := 2) (by omega),
    dihedralD4_le_autGroup_sumPowForm_two, ?_⟩
  intro heq
  exact pythagoreanRotGL_not_mem_dihedralD4
    (heq ▸ pythagoreanRotGL_mem_autGroup_sumPowForm_two)

/-- The degree-$2$ Eisenstein norm form
$X_0^2 + X_0 X_1 + X_1^2 \in \mathrm{Bin}(2, \mathbb{Q})$. -/
@[expose]
noncomputable def eisensteinNormForm : homogeneousSubmodule (Fin 2) ℚ 2 :=
  ⟨X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2, by
    refine ((isHomogeneous_X_pow (0 : Fin 2) 2).add ?_).add
      (isHomogeneous_X_pow (1 : Fin 2) 2)
    simpa [pow_two] using
      (isHomogeneous_X (R := ℚ) (0 : Fin 2)).mul (isHomogeneous_X (R := ℚ) (1 : Fin 2))⟩

@[simp]
theorem coe_eisensteinNormForm :
    (eisensteinNormForm : MvPolynomial (Fin 2) ℚ) = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 :=
  rfl

/-- The degree-$2$ index-$2$ subring norm form $X_0^2 + 3 X_1^2 \in \mathrm{Bin}(2, \mathbb{Q})$. -/
@[expose]
noncomputable def subringNormForm : homogeneousSubmodule (Fin 2) ℚ 2 :=
  ⟨X 0 ^ 2 + C (3 : ℚ) * X 1 ^ 2,
    (isHomogeneous_X_pow (0 : Fin 2) 2).add
      ((isHomogeneous_C (σ := Fin 2) (3 : ℚ)).mul (isHomogeneous_X_pow (1 : Fin 2) 2))⟩

@[simp]
theorem coe_subringNormForm :
    (subringNormForm : MvPolynomial (Fin 2) ℚ) = X 0 ^ 2 + C (3 : ℚ) * X 1 ^ 2 :=
  rfl

/-- Equality of integral value sets for $X_0^2 + X_0 X_1 + X_1^2$ and $X_0^2 + 3 X_1^2$. -/
theorem valueSet_eisensteinNormForm_eq_subringNormForm :
    valueSet eisensteinNormForm = valueSet subringNormForm := by
  ext r
  simp only [mem_valueSet_iff, evalForm_apply, coe_eisensteinNormForm, coe_subringNormForm]
  simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨x, y, rfl⟩
    rcases Int.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨x + k, k, ?_⟩
      push_cast
      ring
    · rcases Int.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨2 * k + 1 + m, m, ?_⟩
        push_cast
        ring
      · refine ⟨m - k, m + k + 1, ?_⟩
        push_cast
        ring
  · rintro ⟨u, v, rfl⟩
    refine ⟨u + v, -2 * v, ?_⟩
    push_cast
    ring

/-- The explicit pair $(X_0^2 + X_0 X_1 + X_1^2,\ X_0^2 + 3 X_1^2)$ is an extraordinary pair in
$\mathrm{Bin}(2, \mathbb{Q})$. -/
theorem isExtraordinaryPair_eisensteinNormForm_subringNormForm :
    IsExtraordinaryPair eisensteinNormForm subringNormForm := by
  refine ⟨?_, ?_, valueSet_eisensteinNormForm_eq_subringNormForm, ?_⟩
  · rw [nonzeroDiscriminant_iff_not_X_one_sq_dvd_and_separable]
    refine ⟨?_, ?_⟩
    · rintro ⟨Q, hQ⟩
      have h0 := congrArg (MvPolynomial.eval ![(1 : ℚ), (0 : ℚ)]) hQ
      simp at h0
    · have hp : aeval ![(Polynomial.X : Polynomial ℚ), (1 : Polynomial ℚ)]
          (eisensteinNormForm : MvPolynomial (Fin 2) ℚ) =
          Polynomial.X ^ 2 + Polynomial.X + 1 := by
        simp
      rw [hp]
      refine ⟨Polynomial.C (4 / 3 : ℚ),
        Polynomial.C (-2 / 3 : ℚ) * Polynomial.X + Polynomial.C (-1 / 3 : ℚ), ?_⟩
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_one]
      norm_num
      trans Polynomial.C ((4 / 3 : ℚ) + (-2 / 3 : ℚ) * 2) * Polynomial.X ^ 2 +
          Polynomial.C ((4 / 3 : ℚ) + (-2 / 3 : ℚ) + (-1 / 3 : ℚ) * 2) * Polynomial.X +
          Polynomial.C ((4 / 3 : ℚ) + (-1 / 3 : ℚ))
      · simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_div,
          Polynomial.C_ofNat, map_one, neg_div]
        ring
      · norm_num
  · rw [nonzeroDiscriminant_iff_not_X_one_sq_dvd_and_separable]
    refine ⟨?_, ?_⟩
    · rintro ⟨Q, hQ⟩
      have h0 := congrArg (MvPolynomial.eval ![(1 : ℚ), (0 : ℚ)]) hQ
      simp at h0
    · have hp : aeval ![(Polynomial.X : Polynomial ℚ), (1 : Polynomial ℚ)]
          (subringNormForm : MvPolynomial (Fin 2) ℚ) =
          Polynomial.X ^ 2 + Polynomial.C (3 : ℚ) := by
        simp
      rw [hp]
      refine ⟨Polynomial.C (1 / 3 : ℚ), Polynomial.C (-1 / 6 : ℚ) * Polynomial.X, ?_⟩
      rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C]
      norm_num
      trans Polynomial.C ((1 / 3 : ℚ) + (-1 / 6 : ℚ) * 2) * Polynomial.X ^ 2 +
          Polynomial.C ((1 / 3 : ℚ) * 3)
      · simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_div,
          Polynomial.C_ofNat, map_one, neg_div]
        ring
      · norm_num
  · rintro ⟨γ, hγ⟩
    let M : Matrix (Fin 2) (Fin 2) ℤ := γ
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 ∨
        M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 := by
      rw [← Matrix.det_fin_two]
      exact Int.isUnit_iff.mp (Matrix.GeneralLinearGroup.det γ).isUnit
    have h00 : evalForm (actMatrix eisensteinNormForm
        ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ))) 1 0 =
        evalForm subringNormForm 1 0 := by
      rw [hγ]
    have h01 : evalForm (actMatrix eisensteinNormForm
        ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ))) 0 1 =
        evalForm subringNormForm 0 1 := by
      rw [hγ]
    have h11 : evalForm (actMatrix eisensteinNormForm
        ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ))) 1 1 =
        evalForm subringNormForm 1 1 := by
      rw [hγ]
    simp only [evalForm_apply, coe_actMatrix, eval_linearSubst, coe_eisensteinNormForm,
      coe_subringNormForm, eval_add, eval_pow, eval_mul, eval_C, eval_X, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.map_apply, eq_intCast, cons_val_zero, cons_val_one]
      at h00 h01 h11
    norm_num at h00 h01 h11
    have h00z : M 0 0 ^ 2 + M 0 0 * M 1 0 + M 1 0 ^ 2 = 1 := by
      exact_mod_cast h00
    have h01z : M 0 1 ^ 2 + M 0 1 * M 1 1 + M 1 1 ^ 2 = 3 := by
      exact_mod_cast h01
    have h11z : (M 0 0 + M 0 1) ^ 2 + (M 0 0 + M 0 1) * (M 1 0 + M 1 1) +
        (M 1 0 + M 1 1) ^ 2 = 4 := by
      exact_mod_cast h11
    have hcross : 2 * M 0 0 * M 0 1 + M 0 0 * M 1 1 + M 0 1 * M 1 0 + 2 * M 1 0 * M 1 1 = 0 := by
      linear_combination h11z - h00z - h01z
    have hid : (2 * M 0 0 * M 0 1 + M 0 0 * M 1 1 + M 0 1 * M 1 0 + 2 * M 1 0 * M 1 1) ^ 2 +
        3 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 =
        4 * (M 0 0 ^ 2 + M 0 0 * M 1 0 + M 1 0 ^ 2) *
          (M 0 1 ^ 2 + M 0 1 * M 1 1 + M 1 1 ^ 2) := by
      ring
    rw [hcross, h00z, h01z] at hid
    rcases hdet with hd | hd <;> rw [hd] at hid <;> omega

/-- **Sharpness of `3 ≤ d` for extraordinary pairs**: in degree $d = 2$, there exists an
extraordinary pair in $\mathrm{Bin}(2, \mathbb{Q})$. -/
theorem exists_extraordinaryPair_deg_two :
    ∃ F₁ F₂ : homogeneousSubmodule (Fin 2) ℚ 2, IsExtraordinaryPair F₁ F₂ :=
  ⟨eisensteinNormForm, subringNormForm, isExtraordinaryPair_eisensteinNormForm_subringNormForm⟩

end DegreeTwoSharpness

end PaperLib.NumberTheory.BinaryForm.ValueSet
