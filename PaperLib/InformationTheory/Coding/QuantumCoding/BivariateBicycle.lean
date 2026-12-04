module

public import PaperLib.InformationTheory.Coding.QuantumCoding.CSSCode

import Mathlib.Tactic.Abel

/-!
# Bivariate Bicycle Quantum LDPC Codes over Finite Abelian Groups

This module develops the algebraic and Tanner-graph theory of Bivariate Bicycle (BB) quantum
low-density parity-check (qLDPC) codes over arbitrary finite abelian groups $G$ (such as cyclic
toric grids $\mathrm{ZMod}\,\ell \times \mathrm{ZMod}\,m$), following Bravyi, Cross, Gambetta,
Maslov, Rall, and Yoder (2024):

1. **Group-Algebra Circulant Blocks (`PaperLib.QuantumCoding.bbBlock`)**: for
   $A : G \to \mathrm{ZMod}\,2$, the $G \times G$ matrix
   $(\mathrm{bbBlock}\,A)_{g, h} = A(h - g)$, its transpose
   $(\mathrm{bbBlock}\,A)^{\mathsf{T}}_{g, h} = A(g - h)$, convolution multiplication, and
   commutativity $\mathrm{bbBlock}\,A \cdot \mathrm{bbBlock}\,B = \mathrm{bbBlock}\,B \cdot
   \mathrm{bbBlock}\,A$ over any finite abelian group $G$.
2. **Bivariate Bicycle Parity-Check Matrices (`PaperLib.QuantumCoding.bbMatrixX`,
   `PaperLib.QuantumCoding.bbMatrixZ`)**: the block matrices
   $H_X = [\mathrm{bbBlock}\,A \mid \mathrm{bbBlock}\,B]$ and
   $H_Z = [(\mathrm{bbBlock}\,B)^{\mathsf{T}} \mid (\mathrm{bbBlock}\,A)^{\mathsf{T}}]$ on
   qubit set $G \oplus G$, entry evaluation lemmas, and the universal CSS theorem
   `PaperLib.QuantumCoding.isCSSPair_bbMatrix` proving
   `IsCSSPair (bbMatrixX A B) (bbMatrixZ A B)` for all $A, B : G \to \mathrm{ZMod}\,2$.
3. **LDPC Qubit & Check Degrees (`PaperLib.QuantumCoding.card_xChecks_bbMatrix_inl`,
   `PaperLib.QuantumCoding.card_xChecks_bbMatrix_inr`)**: exact vertex-degree counts showing every
   left qubit participates in `hammingNorm A` $X$-checks and `hammingNorm B` $Z$-checks, every right
   qubit participates in `hammingNorm B` $X$-checks and `hammingNorm A` $Z$-checks, and every check
   row has weight `hammingNorm A + hammingNorm B`.
4. **4-Cycle-Free / Pairwise Check Overlap Characterization
   (`PaperLib.QuantumCoding.bbPairwiseCheckOverlap_le_one_iff`)**: exact necessary and sufficient
   conditions for no two distinct qubits $v_1 \ne v_2$ to share two distinct checks $c_1 \ne c_2$
   in `bbMatrixX A B` (and equivalently in `bbMatrixZ A B`), via autocorrelation/cross-correlation
   shift bounds and Sidon difference-collision equations.
5. **Concrete Witnesses on $\mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$ and
   $\mathrm{ZMod}\,2 \times \mathrm{ZMod}\,2$**: a 4-cycle-free $(w_A = 3, w_B = 2)$ BB code on
   $\mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$ ($n = 18$ qubits, check weight $5$) alongside
   4-cycle-containing witnesses on $\mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$ and
   $\mathrm{ZMod}\,2 \times \mathrm{ZMod}\,2$.

## Main declarations

* `PaperLib.QuantumCoding.bbBlock`, `PaperLib.QuantumCoding.bbBlock_def`,
  `PaperLib.QuantumCoding.bbBlock_apply`, `PaperLib.QuantumCoding.bbBlock_transpose`,
  `PaperLib.QuantumCoding.bbBlock_transpose_apply`, `PaperLib.QuantumCoding.bbBlock_mul`,
  `PaperLib.QuantumCoding.bbBlock_mul_eq_bbBlock`, `PaperLib.QuantumCoding.bbBlock_comm`.
* `PaperLib.QuantumCoding.bbMatrixX`, `PaperLib.QuantumCoding.bbMatrixX_def`,
  `PaperLib.QuantumCoding.bbMatrixX_apply`, `PaperLib.QuantumCoding.bbMatrixX_apply_inl`,
  `PaperLib.QuantumCoding.bbMatrixX_apply_inr`, `PaperLib.QuantumCoding.bbMatrixZ`,
  `PaperLib.QuantumCoding.bbMatrixZ_def`, `PaperLib.QuantumCoding.bbMatrixZ_apply`,
  `PaperLib.QuantumCoding.bbMatrixZ_apply_inl`, `PaperLib.QuantumCoding.bbMatrixZ_apply_inr`,
  `PaperLib.QuantumCoding.isCSSPair_bbMatrix`.
* `PaperLib.QuantumCoding.card_xChecks_bbMatrix_inl`,
  `PaperLib.QuantumCoding.card_xChecks_bbMatrix_inr`,
  `PaperLib.QuantumCoding.card_zChecks_bbMatrix_inl`,
  `PaperLib.QuantumCoding.card_zChecks_bbMatrix_inr`,
  `PaperLib.QuantumCoding.hammingNorm_row_bbMatrixX`,
  `PaperLib.QuantumCoding.hammingNorm_row_bbMatrixZ`.
* `PaperLib.QuantumCoding.bbCheckOverlap`, `PaperLib.QuantumCoding.bbCheckOverlap_def`,
  `PaperLib.QuantumCoding.bbCheckOverlap_comm`,
  `PaperLib.QuantumCoding.bbCheckOverlap_le_one_iff`,
  `PaperLib.QuantumCoding.bbCheckOverlap_inl_inl`, `PaperLib.QuantumCoding.bbCheckOverlap_inr_inr`,
  `PaperLib.QuantumCoding.bbCheckOverlap_inl_inr`,
  `PaperLib.QuantumCoding.bbPairwiseCheckOverlap_le_one_iff`,
  `PaperLib.QuantumCoding.bbPairwiseCheckOverlap_le_one_iff_no_fourCycle`,
  `PaperLib.QuantumCoding.bbPairwiseCheckOverlap_le_one_iff_add_eq`.
* `PaperLib.QuantumCoding.bbThreeByThreeA`, `PaperLib.QuantumCoding.bbThreeByThreeB`,
  `PaperLib.QuantumCoding.hammingNorm_bbThreeByThreeA`,
  `PaperLib.QuantumCoding.hammingNorm_bbThreeByThreeB`,
  `PaperLib.QuantumCoding.isCSSPair_bbThreeByThree`,
  `PaperLib.QuantumCoding.bbPairwiseCheckOverlap_bbThreeByThree`,
  `PaperLib.QuantumCoding.bbThreeByThreeBadB`,
  `PaperLib.QuantumCoding.not_bbPairwiseCheckOverlap_bbThreeByThreeBad`,
  `PaperLib.QuantumCoding.bbTwoByTwoA`, `PaperLib.QuantumCoding.bbTwoByTwoB`,
  `PaperLib.QuantumCoding.isCSSPair_bbTwoByTwo`,
  `PaperLib.QuantumCoding.not_bbPairwiseCheckOverlap_bbTwoByTwo`.
-/

public section

open Matrix
open scoped BigOperators

namespace PaperLib.QuantumCoding

/-! ### 1. Group-Algebra Circulant Blocks (`bbBlock`) -/

section BBBlock

variable {G : Type*} [AddCommGroup G]

/-- The $G \times G$ group-algebra matrix associated with $A : G \to \mathrm{ZMod}\,2$, whose
$(g, h)$ entry is $A(h - g)$. -/
def bbBlock (A : G → ZMod 2) : Matrix G G (ZMod 2) :=
  Matrix.of fun g h ↦ A (h - g)

/-- Definitional formula for `bbBlock`. -/
theorem bbBlock_def (A : G → ZMod 2) :
    bbBlock A = Matrix.of fun g h ↦ A (h - g) := by
  rfl

/-- Entry evaluation of `bbBlock A`. -/
@[simp, grind =]
theorem bbBlock_apply (A : G → ZMod 2) (g h : G) :
    bbBlock A g h = A (h - g) := by
  rfl

/-- The transpose of `bbBlock A` is the group-algebra matrix of the reflected map
$g \mapsto A(-g)$. -/
theorem bbBlock_transpose (A : G → ZMod 2) :
    (bbBlock A)ᵀ = bbBlock (fun g ↦ A (-g)) := by
  ext g h
  simp [neg_sub]

/-- Entry evaluation of `(bbBlock A)ᵀ`. -/
theorem bbBlock_transpose_apply (A : G → ZMod 2) (g h : G) :
    (bbBlock A)ᵀ g h = A (g - h) := by
  rfl

/-- Entrywise product formula for two group-algebra blocks `bbBlock A` and `bbBlock B`. -/
theorem bbBlock_mul [Fintype G] (A B : G → ZMod 2) (g h : G) :
    (bbBlock A * bbBlock B) g h = ∑ k : G, A (k - g) * B (h - k) := by
  simp [Matrix.mul_apply]

/-- The product `bbBlock A * bbBlock B` is the group-algebra block of the convolution
$d \mapsto \sum_{k \in G} A(k) B(d - k)$. -/
theorem bbBlock_mul_eq_bbBlock [Fintype G] (A B : G → ZMod 2) :
    bbBlock A * bbBlock B = bbBlock (fun d ↦ ∑ k : G, A k * B (d - k)) := by
  ext g h
  rw [bbBlock_mul, bbBlock_apply]
  refine Fintype.sum_equiv (Equiv.subRight g) _ _ fun k ↦ ?_
  simp only [Equiv.subRight_apply]
  congr 2
  abel

/-- Commutativity of group-algebra blocks over any finite abelian group $G$:
`bbBlock A * bbBlock B = bbBlock B * bbBlock A`. -/
theorem bbBlock_comm [Fintype G] (A B : G → ZMod 2) :
    bbBlock A * bbBlock B = bbBlock B * bbBlock A := by
  ext g h
  rw [bbBlock_mul, bbBlock_mul]
  let e : G ≃ G :=
    { toFun := fun k ↦ g + h - k
      invFun := fun k ↦ g + h - k
      left_inv := fun k ↦ by dsimp only; abel
      right_inv := fun k ↦ by dsimp only; abel }
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  have h1 : e k - g = h - k := by dsimp [e]; abel
  have h2 : h - e k = k - g := by dsimp [e]; abel
  rw [h1, h2, mul_comm]

end BBBlock

/-! ### 2. Bivariate Bicycle Parity-Check Matrices and CSS Property -/

section BBMatrices

variable {G : Type*} [AddCommGroup G]

/-- The $X$-parity-check matrix $H_X = [\mathrm{bbBlock}\,A \mid \mathrm{bbBlock}\,B]$ of the
Bivariate Bicycle code defined by $A, B : G \to \mathrm{ZMod}\,2$ on qubit set $G \oplus G$. -/
def bbMatrixX (A B : G → ZMod 2) : Matrix G (G ⊕ G) (ZMod 2) :=
  Matrix.fromCols (bbBlock A) (bbBlock B)

/-- Definitional formula for `bbMatrixX`. -/
theorem bbMatrixX_def (A B : G → ZMod 2) :
    bbMatrixX A B = Matrix.fromCols (bbBlock A) (bbBlock B) := by
  rfl

/-- Evaluation of `bbMatrixX A B` at check `c` and qubit `v : G ⊕ G`. -/
theorem bbMatrixX_apply (A B : G → ZMod 2) (c : G) (v : G ⊕ G) :
    bbMatrixX A B c v = Sum.elim (fun g ↦ A (g - c)) (fun g ↦ B (g - c)) v := by
  cases v <;> rfl

/-- Left-block entry evaluation of `bbMatrixX A B`: `bbMatrixX A B c (Sum.inl g) = A (g - c)`. -/
@[simp]
theorem bbMatrixX_apply_inl (A B : G → ZMod 2) (c g : G) :
    bbMatrixX A B c (Sum.inl g) = A (g - c) := by
  rfl

/-- Right-block entry evaluation of `bbMatrixX A B`: `bbMatrixX A B c (Sum.inr g) = B (g - c)`. -/
@[simp]
theorem bbMatrixX_apply_inr (A B : G → ZMod 2) (c g : G) :
    bbMatrixX A B c (Sum.inr g) = B (g - c) := by
  rfl

/-- The $Z$-parity-check matrix
$H_Z = [(\mathrm{bbBlock}\,B)^{\mathsf{T}} \mid (\mathrm{bbBlock}\,A)^{\mathsf{T}}]$ of the
Bivariate Bicycle code defined by $A, B : G \to \mathrm{ZMod}\,2$ on qubit set $G \oplus G$. -/
def bbMatrixZ (A B : G → ZMod 2) : Matrix G (G ⊕ G) (ZMod 2) :=
  Matrix.fromCols (bbBlock B)ᵀ (bbBlock A)ᵀ

/-- Definitional formula for `bbMatrixZ`. -/
theorem bbMatrixZ_def (A B : G → ZMod 2) :
    bbMatrixZ A B = Matrix.fromCols (bbBlock B)ᵀ (bbBlock A)ᵀ := by
  rfl

/-- Evaluation of `bbMatrixZ A B` at check `c` and qubit `v : G ⊕ G`. -/
theorem bbMatrixZ_apply (A B : G → ZMod 2) (c : G) (v : G ⊕ G) :
    bbMatrixZ A B c v = Sum.elim (fun g ↦ B (c - g)) (fun g ↦ A (c - g)) v := by
  cases v <;> rfl

/-- Left-block entry evaluation of `bbMatrixZ A B`: `bbMatrixZ A B c (Sum.inl g) = B (c - g)`. -/
@[simp]
theorem bbMatrixZ_apply_inl (A B : G → ZMod 2) (c g : G) :
    bbMatrixZ A B c (Sum.inl g) = B (c - g) := by
  rfl

/-- Right-block entry evaluation of `bbMatrixZ A B`: `bbMatrixZ A B c (Sum.inr g) = A (c - g)`. -/
@[simp]
theorem bbMatrixZ_apply_inr (A B : G → ZMod 2) (c g : G) :
    bbMatrixZ A B c (Sum.inr g) = A (c - g) := by
  rfl

/-- **Universal Bivariate Bicycle CSS Theorem**: for every finite abelian group $G$ and all
$A, B : G \to \mathrm{ZMod}\,2$, the matrices `(bbMatrixX A B, bbMatrixZ A B)` form a valid
CSS pair. -/
theorem isCSSPair_bbMatrix [Fintype G] (A B : G → ZMod 2) :
    IsCSSPair (bbMatrixX A B) (bbMatrixZ A B) := by
  rw [isCSSPair_iff]
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    bbMatrixX_apply_inl, bbMatrixX_apply_inr, bbMatrixZ_apply_inl, bbMatrixZ_apply_inr]
  have hcomm := congr_fun (congr_fun (bbBlock_comm A B) c₁) c₂
  rw [bbBlock_mul, bbBlock_mul] at hcomm
  rw [hcomm]
  exact CharTwo.add_self_eq_zero _

end BBMatrices

/-! ### 3. Qubit and Check Degrees (`hammingNorm` Formulas) -/

section Degrees

variable {G : Type*} [Fintype G] [AddCommGroup G]

private lemma zmod_two_eq_one_iff_ne_zero : ∀ x : ZMod 2, x = 1 ↔ x ≠ 0 := by decide

/-- The number of $X$-checks `c : G` incident to a left-block qubit `Sum.inl g` equals
`hammingNorm A`. -/
theorem card_xChecks_bbMatrix_inl (A B : G → ZMod 2) (g : G) :
    (Finset.univ.filter fun c : G ↦ bbMatrixX A B c (Sum.inl g) = 1).card = hammingNorm A := by
  rw [hammingNorm]
  refine Finset.card_bij (fun c _ ↦ g - c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [bbMatrixX_apply_inl] at hc
    exact (zmod_two_eq_one_iff_ne_zero _).mp hc
  · intro c₁ _ c₂ _ h
    exact sub_right_inj.mp h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    refine ⟨g - d, ?_, sub_sub_cancel g d⟩
    rw [bbMatrixX_apply_inl, sub_sub_cancel]
    exact (zmod_two_eq_one_iff_ne_zero _).mpr hd

/-- The number of $X$-checks `c : G` incident to a right-block qubit `Sum.inr g` equals
`hammingNorm B`. -/
theorem card_xChecks_bbMatrix_inr (A B : G → ZMod 2) (g : G) :
    (Finset.univ.filter fun c : G ↦ bbMatrixX A B c (Sum.inr g) = 1).card = hammingNorm B := by
  rw [hammingNorm]
  refine Finset.card_bij (fun c _ ↦ g - c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [bbMatrixX_apply_inr] at hc
    exact (zmod_two_eq_one_iff_ne_zero _).mp hc
  · intro c₁ _ c₂ _ h
    exact sub_right_inj.mp h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    refine ⟨g - d, ?_, sub_sub_cancel g d⟩
    rw [bbMatrixX_apply_inr, sub_sub_cancel]
    exact (zmod_two_eq_one_iff_ne_zero _).mpr hd

/-- The number of $Z$-checks `c : G` incident to a left-block qubit `Sum.inl g` equals
`hammingNorm B`. -/
theorem card_zChecks_bbMatrix_inl (A B : G → ZMod 2) (g : G) :
    (Finset.univ.filter fun c : G ↦ bbMatrixZ A B c (Sum.inl g) = 1).card = hammingNorm B := by
  rw [hammingNorm]
  refine Finset.card_bij (fun c _ ↦ c - g) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [bbMatrixZ_apply_inl] at hc
    exact (zmod_two_eq_one_iff_ne_zero _).mp hc
  · intro c₁ _ c₂ _ h
    exact sub_left_inj.mp h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    refine ⟨d + g, ?_, add_sub_cancel_right d g⟩
    rw [bbMatrixZ_apply_inl, add_sub_cancel_right]
    exact (zmod_two_eq_one_iff_ne_zero _).mpr hd

/-- The number of $Z$-checks `c : G` incident to a right-block qubit `Sum.inr g` equals
`hammingNorm A`. -/
theorem card_zChecks_bbMatrix_inr (A B : G → ZMod 2) (g : G) :
    (Finset.univ.filter fun c : G ↦ bbMatrixZ A B c (Sum.inr g) = 1).card = hammingNorm A := by
  rw [hammingNorm]
  refine Finset.card_bij (fun c _ ↦ c - g) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [bbMatrixZ_apply_inr] at hc
    exact (zmod_two_eq_one_iff_ne_zero _).mp hc
  · intro c₁ _ c₂ _ h
    exact sub_left_inj.mp h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    refine ⟨d + g, ?_, add_sub_cancel_right d g⟩
    rw [bbMatrixZ_apply_inr, add_sub_cancel_right]
    exact (zmod_two_eq_one_iff_ne_zero _).mpr hd

/-- Every row of `bbMatrixX A B` has Hamming weight `hammingNorm A + hammingNorm B`. -/
theorem hammingNorm_row_bbMatrixX (A B : G → ZMod 2) (c : G) :
    hammingNorm ((bbMatrixX A B).row c) = hammingNorm A + hammingNorm B := by
  have hrow : (bbMatrixX A B).row c =
      Sum.elim (A ∘ Equiv.subRight c) (B ∘ Equiv.subRight c) := by
    ext (g | g) <;> rfl
  rw [hrow, TauCeti.hammingNorm_sumElim, Equiv.hammingNorm_comp, Equiv.hammingNorm_comp]

/-- Every row of `bbMatrixZ A B` has Hamming weight `hammingNorm B + hammingNorm A`. -/
theorem hammingNorm_row_bbMatrixZ (A B : G → ZMod 2) (c : G) :
    hammingNorm ((bbMatrixZ A B).row c) = hammingNorm B + hammingNorm A := by
  have hrow : (bbMatrixZ A B).row c =
      Sum.elim (B ∘ Equiv.subLeft c) (A ∘ Equiv.subLeft c) := by
    ext (g | g) <;> rfl
  rw [hrow, TauCeti.hammingNorm_sumElim, Equiv.hammingNorm_comp, Equiv.hammingNorm_comp]

end Degrees

/-! ### 4. Pairwise Check Overlap and 4-Cycle Characterization -/

section CheckOverlap

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Number of $X$-checks `c : G` incident to both qubits `v₁` and `v₂` in `bbMatrixX A B`. -/
def bbCheckOverlap (A B : G → ZMod 2) (v₁ v₂ : G ⊕ G) : ℕ :=
  (Finset.univ.filter fun c : G ↦ bbMatrixX A B c v₁ = 1 ∧ bbMatrixX A B c v₂ = 1).card

/-- Definitional formula for `bbCheckOverlap`. -/
theorem bbCheckOverlap_def (A B : G → ZMod 2) (v₁ v₂ : G ⊕ G) :
    bbCheckOverlap A B v₁ v₂ =
      (Finset.univ.filter fun c : G ↦ bbMatrixX A B c v₁ = 1 ∧ bbMatrixX A B c v₂ = 1).card := by
  rfl

/-- Symmetry of `bbCheckOverlap` in the two qubit arguments. -/
theorem bbCheckOverlap_comm (A B : G → ZMod 2) (v₁ v₂ : G ⊕ G) :
    bbCheckOverlap A B v₁ v₂ = bbCheckOverlap A B v₂ v₁ := by
  simp only [bbCheckOverlap_def, and_comm]

/-- Two qubits `v₁, v₂` have `bbCheckOverlap A B v₁ v₂ ≤ 1` if and only if they share at most one
check `c`. -/
theorem bbCheckOverlap_le_one_iff (A B : G → ZMod 2) (v₁ v₂ : G ⊕ G) :
    bbCheckOverlap A B v₁ v₂ ≤ 1 ↔
      ∀ c₁ c₂ : G, bbMatrixX A B c₁ v₁ = 1 → bbMatrixX A B c₁ v₂ = 1 →
        bbMatrixX A B c₂ v₁ = 1 → bbMatrixX A B c₂ v₂ = 1 → c₁ = c₂ := by
  rw [bbCheckOverlap_def, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
  exact ⟨fun h c₁ c₂ h1 h2 h3 h4 ↦ h c₁ h1 h2 c₂ h3 h4,
    fun h a ha1 ha2 b hb1 hb2 ↦ h a b ha1 ha2 hb1 hb2⟩

/-- Check-overlap formula for two left-block qubits `Sum.inl g₁` and `Sum.inl g₂`. -/
theorem bbCheckOverlap_inl_inl (A B : G → ZMod 2) (g₁ g₂ : G) :
    bbCheckOverlap A B (Sum.inl g₁) (Sum.inl g₂) =
      (Finset.univ.filter fun a : G ↦ A a = 1 ∧ A (a - (g₁ - g₂)) = 1).card := by
  rw [bbCheckOverlap_def]
  refine Finset.card_bij (fun c _ ↦ g₁ - c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [bbMatrixX_apply_inl, bbMatrixX_apply_inl] at hc
    have hsub : g₁ - c - (g₁ - g₂) = g₂ - c := by abel
    rw [hsub]
    exact hc
  · intro c₁ _ c₂ _ h
    exact sub_right_inj.mp h
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨g₁ - a, ?_, sub_sub_cancel g₁ a⟩
    rw [bbMatrixX_apply_inl, bbMatrixX_apply_inl, sub_sub_cancel]
    have hsub : g₂ - (g₁ - a) = a - (g₁ - g₂) := by abel
    rw [hsub]
    exact ha

/-- Check-overlap formula for two right-block qubits `Sum.inr g₁` and `Sum.inr g₂`. -/
theorem bbCheckOverlap_inr_inr (A B : G → ZMod 2) (g₁ g₂ : G) :
    bbCheckOverlap A B (Sum.inr g₁) (Sum.inr g₂) =
      (Finset.univ.filter fun b : G ↦ B b = 1 ∧ B (b - (g₁ - g₂)) = 1).card := by
  rw [bbCheckOverlap_def]
  refine Finset.card_bij (fun c _ ↦ g₁ - c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [bbMatrixX_apply_inr, bbMatrixX_apply_inr] at hc
    have hsub : g₁ - c - (g₁ - g₂) = g₂ - c := by abel
    rw [hsub]
    exact hc
  · intro c₁ _ c₂ _ h
    exact sub_right_inj.mp h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨g₁ - b, ?_, sub_sub_cancel g₁ b⟩
    rw [bbMatrixX_apply_inr, bbMatrixX_apply_inr, sub_sub_cancel]
    have hsub : g₂ - (g₁ - b) = b - (g₁ - g₂) := by abel
    rw [hsub]
    exact hb

/-- Check-overlap formula for a left-block qubit `Sum.inl g₁` and a right-block qubit
`Sum.inr g₂`. -/
theorem bbCheckOverlap_inl_inr (A B : G → ZMod 2) (g₁ g₂ : G) :
    bbCheckOverlap A B (Sum.inl g₁) (Sum.inr g₂) =
      (Finset.univ.filter fun a : G ↦ A a = 1 ∧ B (a - (g₁ - g₂)) = 1).card := by
  rw [bbCheckOverlap_def]
  refine Finset.card_bij (fun c _ ↦ g₁ - c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [bbMatrixX_apply_inl, bbMatrixX_apply_inr] at hc
    have hsub : g₁ - c - (g₁ - g₂) = g₂ - c := by abel
    rw [hsub]
    exact hc
  · intro c₁ _ c₂ _ h
    exact sub_right_inj.mp h
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨g₁ - a, ?_, sub_sub_cancel g₁ a⟩
    rw [bbMatrixX_apply_inl, bbMatrixX_apply_inr, sub_sub_cancel]
    have hsub : g₂ - (g₁ - a) = a - (g₁ - g₂) := by abel
    rw [hsub]
    exact ha

/-- **4-Cycle-Free Characterization (Correlation Form)**: no two distinct qubits `v₁ ≠ v₂` share
two distinct checks in `bbMatrixX A B` if and only if:
(1) for every `d ≠ 0`, `A` has at most one `a` with `A a = 1 ∧ A (a - d) = 1`;
(2) for every `d ≠ 0`, `B` has at most one `b` with `B b = 1 ∧ B (b - d) = 1`; and
(3) for every `d : G`, `(A, B)` has at most one `a` with `A a = 1 ∧ B (a - d) = 1`. -/
theorem bbPairwiseCheckOverlap_le_one_iff (A B : G → ZMod 2) :
    (∀ v₁ v₂ : G ⊕ G, v₁ ≠ v₂ → bbCheckOverlap A B v₁ v₂ ≤ 1) ↔
      (∀ d : G, d ≠ 0 →
        (Finset.univ.filter fun a : G ↦ A a = 1 ∧ A (a - d) = 1).card ≤ 1) ∧
      (∀ d : G, d ≠ 0 →
        (Finset.univ.filter fun b : G ↦ B b = 1 ∧ B (b - d) = 1).card ≤ 1) ∧
      (∀ d : G,
        (Finset.univ.filter fun a : G ↦ A a = 1 ∧ B (a - d) = 1).card ≤ 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      have hne : (Sum.inl d : G ⊕ G) ≠ Sum.inl 0 := by simp [hd]
      have hle := h (Sum.inl d) (Sum.inl 0) hne
      simpa [bbCheckOverlap_inl_inl] using hle
    · intro d hd
      have hne : (Sum.inr d : G ⊕ G) ≠ Sum.inr 0 := by simp [hd]
      have hle := h (Sum.inr d) (Sum.inr 0) hne
      simpa [bbCheckOverlap_inr_inr] using hle
    · intro d
      have hne : (Sum.inl d : G ⊕ G) ≠ Sum.inr 0 := Sum.inl_ne_inr
      have hle := h (Sum.inl d) (Sum.inr 0) hne
      simpa [bbCheckOverlap_inl_inr] using hle
  · rintro ⟨hAA, hBB, hAB⟩ v₁ v₂ hne
    rcases v₁ with g₁ | g₁ <;> rcases v₂ with g₂ | g₂
    · have hg : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (congrArg Sum.inl h))
      rw [bbCheckOverlap_inl_inl]
      exact hAA (g₁ - g₂) hg
    · rw [bbCheckOverlap_inl_inr]
      exact hAB (g₁ - g₂)
    · rw [bbCheckOverlap_comm, bbCheckOverlap_inl_inr]
      exact hAB (g₂ - g₁)
    · have hg : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (congrArg Sum.inr h))
      rw [bbCheckOverlap_inr_inr]
      exact hBB (g₁ - g₂) hg

/-- **4-Cycle-Free Characterization (Bipartite 4-Cycle Form)**: `bbPairwiseCheckOverlap_le_one`
holds if and only if no two distinct qubits `v₁ ≠ v₂` share two distinct checks `c₁ ≠ c₂` in
`bbMatrixX A B`. -/
theorem bbPairwiseCheckOverlap_le_one_iff_no_fourCycle (A B : G → ZMod 2) :
    (∀ v₁ v₂ : G ⊕ G, v₁ ≠ v₂ → bbCheckOverlap A B v₁ v₂ ≤ 1) ↔
      ∀ v₁ v₂ : G ⊕ G, v₁ ≠ v₂ → ∀ c₁ c₂ : G, c₁ ≠ c₂ →
        ¬(bbMatrixX A B c₁ v₁ = 1 ∧ bbMatrixX A B c₁ v₂ = 1 ∧
          bbMatrixX A B c₂ v₁ = 1 ∧ bbMatrixX A B c₂ v₂ = 1) := by
  refine forall₂_congr fun v₁ v₂ ↦ forall_congr' fun _ ↦ ?_
  rw [bbCheckOverlap_le_one_iff]
  constructor
  · intro h c₁ c₂ hc ⟨h11, h12, h21, h22⟩
    exact hc (h c₁ c₂ h11 h12 h21 h22)
  · intro h c₁ c₂ h11 h12 h21 h22
    by_contra hc
    exact h c₁ c₂ hc ⟨h11, h12, h21, h22⟩

/-- **4-Cycle-Free Characterization (Sidon Difference-Collision Form)**: no two distinct qubits
share two distinct checks in `bbMatrixX A B` if and only if `supp(A)` and `supp(B)` have no
nontrivial additive parallelograms `a₁ + a₂' = a₁' + a₂` and `(a, b) ↦ a - b` is injective on
`supp(A) × supp(B)`. -/
theorem bbPairwiseCheckOverlap_le_one_iff_add_eq (A B : G → ZMod 2) :
    (∀ v₁ v₂ : G ⊕ G, v₁ ≠ v₂ → bbCheckOverlap A B v₁ v₂ ≤ 1) ↔
      (∀ a₁ a₂ a₁' a₂' : G, A a₁ = 1 → A a₂ = 1 → A a₁' = 1 → A a₂' = 1 →
        a₁ + a₂' = a₁' + a₂ → a₁ = a₂ ∨ a₁ = a₁') ∧
      (∀ b₁ b₂ b₁' b₂' : G, B b₁ = 1 → B b₂ = 1 → B b₁' = 1 → B b₂' = 1 →
        b₁ + b₂' = b₁' + b₂ → b₁ = b₂ ∨ b₁ = b₁') ∧
      (∀ a₁ a₂ b₁ b₂ : G, A a₁ = 1 → A a₂ = 1 → B b₁ = 1 → B b₂ = 1 →
        a₁ + b₂ = a₂ + b₁ → a₁ = a₂) := by
  rw [bbPairwiseCheckOverlap_le_one_iff]
  have hiff_self : ∀ F : G → ZMod 2,
      (∀ d : G, d ≠ 0 → (Finset.univ.filter fun a : G ↦ F a = 1 ∧ F (a - d) = 1).card ≤ 1) ↔
      (∀ a₁ a₂ a₁' a₂' : G, F a₁ = 1 → F a₂ = 1 → F a₁' = 1 → F a₂' = 1 →
        a₁ + a₂' = a₁' + a₂ → a₁ = a₂ ∨ a₁ = a₁') := by
    intro F
    constructor
    · intro h a₁ a₂ a₁' a₂' ha₁ ha₂ ha₁' ha₂' heq
      by_cases h12 : a₁ = a₂
      · exact Or.inl h12
      · right
        have hd : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr h12
        have hcard := (Finset.card_le_one.mp (h (a₁ - a₂) hd))
        have ha2_eq : a₁ - (a₁ - a₂) = a₂ := by abel
        have ha2'_eq : a₁' - (a₁ - a₂) = a₂' := by
          have : a₁' + a₂ = a₁ + a₂' := heq.symm
          calc
            a₁' - (a₁ - a₂) = (a₁' + a₂) - a₁ := by abel
            _ = (a₁ + a₂') - a₁ := by rw [this]
            _ = a₂' := by abel
        refine hcard a₁ ?_ a₁' ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, ha2_eq, true_and]
          exact ⟨ha₁, ha₂⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, ha2'_eq, true_and]
          exact ⟨ha₁', ha₂'⟩
    · intro h d hd
      rw [Finset.card_le_one]
      intro a₁ ha₁ a₁' ha₁'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₁'
      have heq : a₁ + (a₁' - d) = a₁' + (a₁ - d) := by abel
      rcases h a₁ (a₁ - d) a₁' (a₁' - d) ha₁.1 ha₁.2 ha₁'.1 ha₁'.2 heq with h12 | h11'
      · have hd0 : d = 0 := by
          calc d = a₁ - (a₁ - d) := by abel
            _ = a₁ - a₁ := by rw [← h12]
            _ = 0 := sub_self a₁
        exact absurd hd0 hd
      · exact h11'
  have hiff_cross :
      (∀ d : G, (Finset.univ.filter fun a : G ↦ A a = 1 ∧ B (a - d) = 1).card ≤ 1) ↔
      (∀ a₁ a₂ b₁ b₂ : G, A a₁ = 1 → A a₂ = 1 → B b₁ = 1 → B b₂ = 1 →
        a₁ + b₂ = a₂ + b₁ → a₁ = a₂) := by
    constructor
    · intro h a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ heq
      have hcard := Finset.card_le_one.mp (h (a₁ - b₁))
      have hb1_eq : a₁ - (a₁ - b₁) = b₁ := by abel
      have hb2_eq : a₂ - (a₁ - b₁) = b₂ := by
        calc
          a₂ - (a₁ - b₁) = (a₂ + b₁) - a₁ := by abel
          _ = (a₁ + b₂) - a₁ := by rw [← heq]
          _ = b₂ := by abel
      refine hcard a₁ ?_ a₂ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hb1_eq]
        exact ⟨ha₁, hb₁⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hb2_eq]
        exact ⟨ha₂, hb₂⟩
    · intro h d
      rw [Finset.card_le_one]
      intro a₁ ha₁ a₂ ha₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact h a₁ a₂ (a₁ - d) (a₂ - d) ha₁.1 ha₂.1 ha₁.2 ha₂.2 (by abel)
  rw [hiff_self A, hiff_self B, hiff_cross]

end CheckOverlap

end PaperLib.QuantumCoding

end

public section

namespace PaperLib.QuantumCoding

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `ZMod 3 × ZMod 3` and `ZMod 2 × ZMod 2` -/

section Witnesses

private def zmodProdEquivFinProd (m n : ℕ) [NeZero m] [NeZero n] :
    (ZMod m × ZMod n) ≃+ (Fin m × Fin n) :=
  (ZMod.finEquiv m).symm.toAddEquiv.prodCongr (ZMod.finEquiv n).symm.toAddEquiv

private lemma zmodTwo_finEquiv_symm_eq_one_iff (x : ZMod 2) :
    x = 1 ↔ (ZMod.finEquiv 2).symm x = 1 :=
  (ZMod.finEquiv 2).symm.injective.eq_iff.symm

private lemma hammingNorm_comp_zmodEquiv {m n : ℕ} [NeZero m] [NeZero n]
    (f : Fin m × Fin n → Fin 2) :
    hammingNorm (fun x : ZMod m × ZMod n ↦ ZMod.finEquiv 2 (f (zmodProdEquivFinProd m n x))) =
      hammingNorm f := by
  have h1 : hammingNorm (fun x : ZMod m × ZMod n ↦
      ZMod.finEquiv 2 (f (zmodProdEquivFinProd m n x))) =
      hammingNorm (fun x : ZMod m × ZMod n ↦ f (zmodProdEquivFinProd m n x)) := by
    refine TauCeti.hammingNorm_eq_hammingNorm_of_support_eq ?_
    ext x
    simp only [Function.mem_support, ne_eq]
    exact not_congr (ZMod.finEquiv 2).map_eq_zero_iff
  rw [h1]
  exact Equiv.hammingNorm_comp (zmodProdEquivFinProd m n).toEquiv f

private lemma card_self_overlap_zmodEquiv {m n : ℕ} [NeZero m] [NeZero n]
    (A : ZMod m × ZMod n → ZMod 2) (f : Fin m × Fin n → Fin 2)
    (hA : ∀ x, A x = ZMod.finEquiv 2 (f (zmodProdEquivFinProd m n x)))
    (d : ZMod m × ZMod n) :
    (Finset.univ.filter fun a : ZMod m × ZMod n ↦ A a = 1 ∧ A (a - d) = 1).card =
    (Finset.univ.filter fun a : Fin m × Fin n ↦
      f a = 1 ∧ f (a - zmodProdEquivFinProd m n d) = 1).card := by
  refine Finset.card_bij (fun a _ ↦ zmodProdEquivFinProd m n a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [hA, hA, map_sub, zmodTwo_finEquiv_symm_eq_one_iff, zmodTwo_finEquiv_symm_eq_one_iff,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at ha
    exact ha
  · intro a₁ _ a₂ _ h
    exact (zmodProdEquivFinProd m n).injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨(zmodProdEquivFinProd m n).symm b, ?_,
      (zmodProdEquivFinProd m n).apply_symm_apply b⟩
    rw [hA, hA, map_sub, (zmodProdEquivFinProd m n).apply_symm_apply,
      zmodTwo_finEquiv_symm_eq_one_iff, zmodTwo_finEquiv_symm_eq_one_iff,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    exact hb

private lemma card_cross_overlap_zmodEquiv {m n : ℕ} [NeZero m] [NeZero n]
    (A B : ZMod m × ZMod n → ZMod 2) (f g : Fin m × Fin n → Fin 2)
    (hA : ∀ x, A x = ZMod.finEquiv 2 (f (zmodProdEquivFinProd m n x)))
    (hB : ∀ x, B x = ZMod.finEquiv 2 (g (zmodProdEquivFinProd m n x)))
    (d : ZMod m × ZMod n) :
    (Finset.univ.filter fun a : ZMod m × ZMod n ↦ A a = 1 ∧ B (a - d) = 1).card =
    (Finset.univ.filter fun a : Fin m × Fin n ↦
      f a = 1 ∧ g (a - zmodProdEquivFinProd m n d) = 1).card := by
  refine Finset.card_bij (fun a _ ↦ zmodProdEquivFinProd m n a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [hA, hB, map_sub, zmodTwo_finEquiv_symm_eq_one_iff, zmodTwo_finEquiv_symm_eq_one_iff,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at ha
    exact ha
  · intro a₁ _ a₂ _ h
    exact (zmodProdEquivFinProd m n).injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨(zmodProdEquivFinProd m n).symm b, ?_,
      (zmodProdEquivFinProd m n).apply_symm_apply b⟩
    rw [hA, hB, map_sub, (zmodProdEquivFinProd m n).apply_symm_apply,
      zmodTwo_finEquiv_symm_eq_one_iff, zmodTwo_finEquiv_symm_eq_one_iff,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    exact hb

private def bb33AFun : Fin 3 × Fin 3 → Fin 2
  | (0, 0) => 1
  | (1, 0) => 1
  | (0, 1) => 1
  | _ => 0

private def bb33BFun : Fin 3 × Fin 3 → Fin 2
  | (0, 0) => 1
  | (1, 1) => 1
  | _ => 0

private def bb33BadBFun : Fin 3 × Fin 3 → Fin 2
  | (0, 0) => 1
  | (1, 1) => 1
  | (2, 2) => 1
  | _ => 0

private def bb22AFun : Fin 2 × Fin 2 → Fin 2
  | (0, 0) => 1
  | (1, 0) => 1
  | _ => 0

private def bb22BFun : Fin 2 × Fin 2 → Fin 2
  | (0, 0) => 1
  | (0, 1) => 1
  | _ => 0

/-- Weight-3 polynomial $A = 1 + x + y$ over $G = \mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$,
supported on $\{(0, 0), (1, 0), (0, 1)\}$. -/
def bbThreeByThreeA (x : ZMod 3 × ZMod 3) : ZMod 2 :=
  ZMod.finEquiv 2 (bb33AFun (zmodProdEquivFinProd 3 3 x))

/-- Weight-2 polynomial $B = 1 + xy$ over $G = \mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$,
supported on $\{(0, 0), (1, 1)\}$. -/
def bbThreeByThreeB (x : ZMod 3 × ZMod 3) : ZMod 2 :=
  ZMod.finEquiv 2 (bb33BFun (zmodProdEquivFinProd 3 3 x))

/-- `bbThreeByThreeA` has Hamming weight 3. -/
theorem hammingNorm_bbThreeByThreeA : hammingNorm bbThreeByThreeA = 3 := by
  have hdef : bbThreeByThreeA =
      fun x ↦ ZMod.finEquiv 2 (bb33AFun (zmodProdEquivFinProd 3 3 x)) := by
    ext x
    rw [bbThreeByThreeA]
  rw [hdef, hammingNorm_comp_zmodEquiv]
  decide

/-- `bbThreeByThreeB` has Hamming weight 2. -/
theorem hammingNorm_bbThreeByThreeB : hammingNorm bbThreeByThreeB = 2 := by
  have hdef : bbThreeByThreeB =
      fun x ↦ ZMod.finEquiv 2 (bb33BFun (zmodProdEquivFinProd 3 3 x)) := by
    ext x
    rw [bbThreeByThreeB]
  rw [hdef, hammingNorm_comp_zmodEquiv]
  decide

/-- The $(w_A = 3, w_B = 2)$ Bivariate Bicycle matrices on
$\mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$ form a valid 18-qubit CSS pair. -/
theorem isCSSPair_bbThreeByThree :
    IsCSSPair (bbMatrixX bbThreeByThreeA bbThreeByThreeB)
      (bbMatrixZ bbThreeByThreeA bbThreeByThreeB) :=
  isCSSPair_bbMatrix bbThreeByThreeA bbThreeByThreeB

/-- Positive 4-cycle-free witness: no two distinct qubits share two distinct checks in the
18-qubit Bivariate Bicycle code `(bbThreeByThreeA, bbThreeByThreeB)` on
$\mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$. -/
theorem bbPairwiseCheckOverlap_bbThreeByThree :
    ∀ v₁ v₂ : (ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3), v₁ ≠ v₂ →
      bbCheckOverlap bbThreeByThreeA bbThreeByThreeB v₁ v₂ ≤ 1 := by
  rw [bbPairwiseCheckOverlap_le_one_iff]
  have hAA : ∀ d : Fin 3 × Fin 3, d ≠ 0 →
      (Finset.univ.filter fun a : Fin 3 × Fin 3 ↦
        bb33AFun a = 1 ∧ bb33AFun (a - d) = 1).card ≤ 1 := by decide
  have hBB : ∀ d : Fin 3 × Fin 3, d ≠ 0 →
      (Finset.univ.filter fun b : Fin 3 × Fin 3 ↦
        bb33BFun b = 1 ∧ bb33BFun (b - d) = 1).card ≤ 1 := by decide
  have hAB : ∀ d : Fin 3 × Fin 3,
      (Finset.univ.filter fun a : Fin 3 × Fin 3 ↦
        bb33AFun a = 1 ∧ bb33BFun (a - d) = 1).card ≤ 1 := by decide
  refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_, fun d ↦ ?_⟩
  · rw [card_self_overlap_zmodEquiv bbThreeByThreeA bb33AFun
      (fun x ↦ by rw [bbThreeByThreeA]) d]
    exact hAA _ (fun h ↦ hd ((zmodProdEquivFinProd 3 3).map_eq_zero_iff.mp h))
  · rw [card_self_overlap_zmodEquiv bbThreeByThreeB bb33BFun
      (fun x ↦ by rw [bbThreeByThreeB]) d]
    exact hBB _ (fun h ↦ hd ((zmodProdEquivFinProd 3 3).map_eq_zero_iff.mp h))
  · rw [card_cross_overlap_zmodEquiv bbThreeByThreeA bbThreeByThreeB bb33AFun bb33BFun
      (fun x ↦ by rw [bbThreeByThreeA]) (fun x ↦ by rw [bbThreeByThreeB]) d]
    exact hAB _

/-- Collinear weight-3 polynomial $B_{\mathrm{bad}} = 1 + xy + x^2 y^2$ over
$\mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$, supported on $\{(0, 0), (1, 1), (2, 2)\}$. -/
def bbThreeByThreeBadB (x : ZMod 3 × ZMod 3) : ZMod 2 :=
  ZMod.finEquiv 2 (bb33BadBFun (zmodProdEquivFinProd 3 3 x))

/-- Negative 4-cycle witness on $\mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3$: pairing
`bbThreeByThreeA` with the arithmetic-progression polynomial `bbThreeByThreeBadB` creates
4-cycles. -/
theorem not_bbPairwiseCheckOverlap_bbThreeByThreeBad :
    ¬ (∀ v₁ v₂ : (ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3), v₁ ≠ v₂ →
      bbCheckOverlap bbThreeByThreeA bbThreeByThreeBadB v₁ v₂ ≤ 1) := by
  rw [bbPairwiseCheckOverlap_le_one_iff]
  rintro ⟨_, hBB, _⟩
  have hd : ((1, 1) : ZMod 3 × ZMod 3) ≠ 0 := by
    intro h
    have h' := congrArg (zmodProdEquivFinProd 3 3) h
    have h0 : zmodProdEquivFinProd 3 3 (1, 1) = (1, 1) := by ext <;> rfl
    rw [h0, map_zero] at h'
    exact absurd h' (by decide)
  have hcard := hBB (1, 1) hd
  rw [card_self_overlap_zmodEquiv bbThreeByThreeBadB bb33BadBFun
    (fun x ↦ by rw [bbThreeByThreeBadB]) (1, 1)] at hcard
  have h0 : zmodProdEquivFinProd 3 3 (1, 1) = (1, 1) := by ext <;> rfl
  rw [h0] at hcard
  have hfalse : ¬ (Finset.univ.filter fun b : Fin 3 × Fin 3 ↦
      bb33BadBFun b = 1 ∧ bb33BadBFun (b - (1, 1)) = 1).card ≤ 1 := by
    decide
  exact hfalse hcard

/-- Weight-2 polynomial $A = 1 + x$ over $G = \mathrm{ZMod}\,2 \times \mathrm{ZMod}\,2$. -/
def bbTwoByTwoA (x : ZMod 2 × ZMod 2) : ZMod 2 :=
  ZMod.finEquiv 2 (bb22AFun (zmodProdEquivFinProd 2 2 x))

/-- Weight-2 polynomial $B = 1 + y$ over $G = \mathrm{ZMod}\,2 \times \mathrm{ZMod}\,2$. -/
def bbTwoByTwoB (x : ZMod 2 × ZMod 2) : ZMod 2 :=
  ZMod.finEquiv 2 (bb22BFun (zmodProdEquivFinProd 2 2 x))

/-- The Bivariate Bicycle matrices `(bbTwoByTwoA, bbTwoByTwoB)` on
$\mathrm{ZMod}\,2 \times \mathrm{ZMod}\,2$ form a valid 8-qubit CSS pair. -/
theorem isCSSPair_bbTwoByTwo :
    IsCSSPair (bbMatrixX bbTwoByTwoA bbTwoByTwoB) (bbMatrixZ bbTwoByTwoA bbTwoByTwoB) :=
  isCSSPair_bbMatrix bbTwoByTwoA bbTwoByTwoB

/-- Negative 4-cycle witness on $\mathrm{ZMod}\,2 \times \mathrm{ZMod}\,2$: because every element
has order 2, `(bbTwoByTwoA, bbTwoByTwoB)` necessarily exhibits 4-cycles. -/
theorem not_bbPairwiseCheckOverlap_bbTwoByTwo :
    ¬ (∀ v₁ v₂ : (ZMod 2 × ZMod 2) ⊕ (ZMod 2 × ZMod 2), v₁ ≠ v₂ →
      bbCheckOverlap bbTwoByTwoA bbTwoByTwoB v₁ v₂ ≤ 1) := by
  rw [bbPairwiseCheckOverlap_le_one_iff]
  rintro ⟨hAA, _, _⟩
  have hd : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0 := by
    intro h
    have h' := congrArg (zmodProdEquivFinProd 2 2) h
    have h0 : zmodProdEquivFinProd 2 2 (1, 0) = (1, 0) := by ext <;> rfl
    rw [h0, map_zero] at h'
    exact absurd h' (by decide)
  have hcard := hAA (1, 0) hd
  rw [card_self_overlap_zmodEquiv bbTwoByTwoA bb22AFun
    (fun x ↦ by rw [bbTwoByTwoA]) (1, 0)] at hcard
  have h0 : zmodProdEquivFinProd 2 2 (1, 0) = (1, 0) := by ext <;> rfl
  rw [h0] at hcard
  have hfalse : ¬ (Finset.univ.filter fun a : Fin 2 × Fin 2 ↦
      bb22AFun a = 1 ∧ bb22AFun (a - (1, 0)) = 1).card ≤ 1 := by
    decide
  exact hfalse hcard

end Witnesses

end PaperLib.QuantumCoding

end
