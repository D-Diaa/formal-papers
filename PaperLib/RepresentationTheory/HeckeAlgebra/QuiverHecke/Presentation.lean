module

public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.NilHeckeAlgebra
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.Parameter
public import Mathlib.RingTheory.Idempotents

/-!
# Quiver Hecke (Khovanov–Lauda–Rouquier) Algebras, Block Idempotents, and Flip Duality

This module constructs the quiver Hecke (Khovanov–Lauda–Rouquier) algebra
`PaperLib.QuiverHeckeAlgebra R Q n` of degree `n` over an arbitrary commutative ring `R`, finite
vertex set `I`, and polynomial matrix `Q : Matrix I I (MvPolynomial (Fin 2) R)`, and develops its
foundational presentation, central weight-orbit block idempotents, diagram-flip anti-involution,
and single-vertex nil-Hecke isomorphism. All results are proved under standard Lean axioms:

1. **Residue words, place permutations, and content weights (`PaperLib.QuiverHecke.permAct`,
   `PaperLib.QuiverHecke.wordWeight`, `PaperLib.QuiverHecke.weightFiber`)**: left place-permutation
   action of `Equiv.Perm (Fin n)` on `Fin n → I`, braid window helpers, and content-weight fibers.
2. **Presentation and universal property (`PaperLib.QuiverHeckeAlgebra.Gen`,
   `PaperLib.QuiverHeckeAlgebra.Rel`, `PaperLib.QuiverHeckeAlgebra`,
   `PaperLib.QuiverHeckeAlgebra.lift`)**: free-algebra quotient presentation on `e i`, `y k`, and
   `psi r`, all seven KLR relation families, complete orthogonal weight idempotents, universal
   `lift`, and `hom_ext`.
3. **Central weight-orbit block idempotents and diagram-flip anti-involution
   (`PaperLib.QuiverHeckeAlgebra.blockIdemp`, `PaperLib.QuiverHeckeAlgebra.flip`)**: idempotency,
   orthogonality, completeness, and centrality of `blockIdemp R Q n β`, and the unique involutive
   `R`-algebra isomorphism
   `PaperLib.QuiverHeckeAlgebra R Q n ≃ₐ[R] (PaperLib.QuiverHeckeAlgebra R Q n)ᵐᵒᵖ` fixing `e`,
   `y`, and `psi`.
4. **Single-vertex nil-Hecke isomorphism (`PaperLib.QuiverHeckeAlgebra.nilHeckeAlgEquiv`)**:
   explicit `R`-algebra isomorphism
   `PaperLib.NilHeckeAlgebra R n ≃ₐ[R] PaperLib.QuiverHeckeAlgebra R 0 n` when `[Unique I]` sending
   `x_k ↦ -y_k` and `t_r ↦ ψ_r`, with inverse sending `e(i_⋆) ↦ 1`, `y_k ↦ -x_k`, and `ψ_r ↦ t_r`.

## Main definitions

* `PaperLib.QuiverHecke.permAct`, `PaperLib.QuiverHecke.wordWeight`,
  `PaperLib.QuiverHecke.weightFiber`, `PaperLib.QuiverHecke.braidLeftIdx`,
  `PaperLib.QuiverHecke.braidRightIdx`, `PaperLib.QuiverHecke.braidStrand0`,
  `PaperLib.QuiverHecke.braidStrand1`, `PaperLib.QuiverHecke.braidStrand2`
* `PaperLib.QuiverHeckeAlgebra.Gen`, `PaperLib.QuiverHeckeAlgebra.Rel`,
  `PaperLib.QuiverHeckeAlgebra`, `PaperLib.QuiverHeckeAlgebra.mkAlgHom`,
  `PaperLib.QuiverHeckeAlgebra.e`, `PaperLib.QuiverHeckeAlgebra.y`,
  `PaperLib.QuiverHeckeAlgebra.psi`, `PaperLib.QuiverHeckeAlgebra.lift`
* `PaperLib.QuiverHeckeAlgebra.blockIdemp`, `PaperLib.QuiverHeckeAlgebra.flipHom`,
  `PaperLib.QuiverHeckeAlgebra.flip`, `PaperLib.QuiverHeckeAlgebra.nilHeckeAlgEquiv`

## Main results

* `PaperLib.QuiverHecke.wordWeight_permAct`, `PaperLib.QuiverHecke.mem_weightFiber_permAct_iff`
* `PaperLib.QuiverHeckeAlgebra.sum_e`, `PaperLib.QuiverHeckeAlgebra.e_mul_e`,
  `PaperLib.QuiverHeckeAlgebra.completeOrthogonalIdempotents_e`,
  `PaperLib.QuiverHeckeAlgebra.psi_mul_e`, `PaperLib.QuiverHeckeAlgebra.psi_y_sub_mul_e`,
  `PaperLib.QuiverHeckeAlgebra.psi_sq_mul_e`, `PaperLib.QuiverHeckeAlgebra.psi_mul_psi_of_distant`,
  `PaperLib.QuiverHeckeAlgebra.psi_braid_mul_e`, `PaperLib.QuiverHeckeAlgebra.hom_ext`
* `PaperLib.QuiverHeckeAlgebra.isIdempotentElem_blockIdemp`,
  `PaperLib.QuiverHeckeAlgebra.blockIdemp_mul_blockIdemp_of_ne`,
  `PaperLib.QuiverHeckeAlgebra.sum_blockIdemp`, `PaperLib.QuiverHeckeAlgebra.commute_blockIdemp`,
  `PaperLib.QuiverHeckeAlgebra.blockIdemp_mem_center`
* `PaperLib.QuiverHeckeAlgebra.flip_e`, `PaperLib.QuiverHeckeAlgebra.flip_y`,
  `PaperLib.QuiverHeckeAlgebra.flip_psi`, `PaperLib.QuiverHeckeAlgebra.flip_unique`,
  `PaperLib.QuiverHeckeAlgebra.unop_flip_op_flip`
* `PaperLib.QuiverHeckeAlgebra.nilHeckeAlgEquiv_x`,
  `PaperLib.QuiverHeckeAlgebra.nilHeckeAlgEquiv_t`,
  `PaperLib.QuiverHeckeAlgebra.nilHeckeAlgEquiv_symm_e`,
  `PaperLib.QuiverHeckeAlgebra.nilHeckeAlgEquiv_symm_y`,
  `PaperLib.QuiverHeckeAlgebra.nilHeckeAlgEquiv_symm_psi`,
  `PaperLib.QuiverHeckeAlgebra.nontrivial_singleVertex`,
  `PaperLib.QuiverHeckeAlgebra.psi_singleVertex_ne_zero`

## References

* Mikhail Khovanov and Aaron D. Lauda, *A diagrammatic approach to categorification of quantum
  groups I*, Represent. Theory 13 (2009), 309–347, `doi:10.1090/s1088-4165-09-00346-x`.
* Mikhail Khovanov and Aaron D. Lauda, *A diagrammatic approach to categorification of quantum
  groups II*, Trans. Amer. Math. Soc. 363 (2011), no. 5, 2685–2700,
  `doi:10.1090/s0002-9947-2010-05210-9` (`arXiv:0804.2080`).
* Raphaël Rouquier, *2-Kac–Moody algebras*, 2008, `doi:10.48550/arxiv.0812.5023`.
* Raphaël Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, Algebra Colloq. 19 (2012),
  no. 2, 359–410, `doi:10.1142/s1005386712000247`.

## Tags

quiver Hecke algebra, Khovanov–Lauda–Rouquier algebra, block idempotent, flip anti-involution,
nil-Hecke algebra
-/

public section

namespace PaperLib

namespace QuiverHecke

section WordsAndWeights

/-- Left place-permutation action `(w · i)_k = i (w⁻¹ k)` of `Equiv.Perm (Fin n)` on `Fin n → I`. -/
@[expose] def permAct {I : Type*} {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n → I) : Fin n → I :=
  fun k ↦ i (w⁻¹ k)

/-- Definitional unfolding of `permAct w i`. -/
lemma permAct_def {I : Type*} {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n → I) :
    permAct w i = fun k ↦ i (w⁻¹ k) := rfl

/-- Evaluation of `permAct w i` at position `k : Fin n`. -/
@[simp, grind =] lemma permAct_apply {I : Type*} {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n → I)
    (k : Fin n) : permAct w i k = i (w⁻¹ k) := rfl

/-- The identity permutation fixes every residue word under `permAct`. -/
@[simp, grind =] lemma permAct_one {I : Type*} {n : ℕ} (i : Fin n → I) : permAct 1 i = i := rfl

/-- Left action multiplicativity `permAct (w₁ * w₂) i = permAct w₁ (permAct w₂ i)`. -/
lemma permAct_mul {I : Type*} {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) (i : Fin n → I) :
    permAct (w₁ * w₂) i = permAct w₁ (permAct w₂ i) := by ext k; simp [permAct_apply]

/-- Evaluation of the adjacent transposition action on a residue word at position `k`. -/
@[grind =] lemma permAct_transposition_apply {I : Type*} {n : ℕ} (r : Fin (n - 1))
    (i : Fin n → I) (k : Fin n) : permAct (TauCeti.BraidGroup.transposition r) i k =
      i (TauCeti.BraidGroup.transposition r k) := by
  rw [permAct_apply, inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self r)]

/-- Adjacent transpositions act involutively on residue words under `permAct`. -/
@[simp, grind =] lemma permAct_transposition_self {I : Type*} {n : ℕ} (r : Fin (n - 1))
    (i : Fin n → I) : permAct (TauCeti.BraidGroup.transposition r)
      (permAct (TauCeti.BraidGroup.transposition r) i) = i := by
  rw [← permAct_mul, TauCeti.BraidGroup.transposition_mul_self, permAct_one]

/-- Left crossing index `r : Fin (n - 1)` attached to `r : Fin (n - 2)`. -/
@[expose] def braidLeftIdx {n : ℕ} (r : Fin (n - 2)) : Fin (n - 1) := ⟨r.1, by omega⟩

/-- Definitional unfolding of `braidLeftIdx r`. -/
lemma braidLeftIdx_def {n : ℕ} (r : Fin (n - 2)) : braidLeftIdx r = ⟨r.1, by omega⟩ := rfl

/-- Right crossing index `r + 1 : Fin (n - 1)` attached to `r : Fin (n - 2)`. -/
@[expose] def braidRightIdx {n : ℕ} (r : Fin (n - 2)) : Fin (n - 1) := ⟨r.1 + 1, by omega⟩

/-- Definitional unfolding of `braidRightIdx r`. -/
lemma braidRightIdx_def {n : ℕ} (r : Fin (n - 2)) : braidRightIdx r = ⟨r.1 + 1, by omega⟩ := rfl

/-- First strand `r : Fin n` of a three-strand braid window `r : Fin (n - 2)`. -/
@[expose] def braidStrand0 {n : ℕ} (r : Fin (n - 2)) : Fin n := ⟨r.1, by omega⟩

/-- Definitional unfolding of `braidStrand0 r`. -/
lemma braidStrand0_def {n : ℕ} (r : Fin (n - 2)) : braidStrand0 r = ⟨r.1, by omega⟩ := rfl

/-- Middle strand `r + 1 : Fin n` of a three-strand braid window `r : Fin (n - 2)`. -/
@[expose] def braidStrand1 {n : ℕ} (r : Fin (n - 2)) : Fin n := ⟨r.1 + 1, by omega⟩

/-- Definitional unfolding of `braidStrand1 r`. -/
lemma braidStrand1_def {n : ℕ} (r : Fin (n - 2)) : braidStrand1 r = ⟨r.1 + 1, by omega⟩ := rfl

/-- Third strand `r + 2 : Fin n` of a three-strand braid window `r : Fin (n - 2)`. -/
@[expose] def braidStrand2 {n : ℕ} (r : Fin (n - 2)) : Fin n := ⟨r.1 + 2, by omega⟩

/-- Definitional unfolding of `braidStrand2 r`. -/
lemma braidStrand2_def {n : ℕ} (r : Fin (n - 2)) : braidStrand2 r = ⟨r.1 + 2, by omega⟩ := rfl

/-- Underlying natural number of `braidLeftIdx r` is `r`. -/
@[simp, grind =] lemma val_braidLeftIdx {n : ℕ} (r : Fin (n - 2)) : (braidLeftIdx r : ℕ) = r := rfl

/-- Underlying natural number of `braidRightIdx r` is `r + 1`. -/
@[simp, grind =] lemma val_braidRightIdx {n : ℕ} (r : Fin (n - 2)) :
    (braidRightIdx r : ℕ) = r + 1 := rfl

/-- Underlying natural number of `braidStrand0 r` is `r`. -/
@[simp, grind =] lemma val_braidStrand0 {n : ℕ} (r : Fin (n - 2)) : (braidStrand0 r : ℕ) = r := rfl

/-- Underlying natural number of `braidStrand1 r` is `r + 1`. -/
@[simp, grind =] lemma val_braidStrand1 {n : ℕ} (r : Fin (n - 2)) :
    (braidStrand1 r : ℕ) = r + 1 := rfl

/-- Underlying natural number of `braidStrand2 r` is `r + 2`. -/
@[simp, grind =] lemma val_braidStrand2 {n : ℕ} (r : Fin (n - 2)) :
    (braidStrand2 r : ℕ) = r + 2 := rfl

/-- The left strand of `braidLeftIdx r` is `braidStrand0 r`. -/
@[simp, grind =] lemma strand_braidLeftIdx {n : ℕ} (r : Fin (n - 2)) :
    TauCeti.BraidGroup.strand (braidLeftIdx r) = braidStrand0 r := Fin.ext (by simp)

/-- The right strand of `braidLeftIdx r` is `braidStrand1 r`. -/
@[simp, grind =] lemma strandSucc_braidLeftIdx {n : ℕ} (r : Fin (n - 2)) :
    TauCeti.BraidGroup.strandSucc (braidLeftIdx r) = braidStrand1 r := Fin.ext (by simp)

/-- The left strand of `braidRightIdx r` is `braidStrand1 r`. -/
@[simp, grind =] lemma strand_braidRightIdx {n : ℕ} (r : Fin (n - 2)) :
    TauCeti.BraidGroup.strand (braidRightIdx r) = braidStrand1 r := Fin.ext (by simp)

/-- The right strand of `braidRightIdx r` is `braidStrand2 r`. -/
@[simp, grind =] lemma strandSucc_braidRightIdx {n : ℕ} (r : Fin (n - 2)) :
    TauCeti.BraidGroup.strandSucc (braidRightIdx r) = braidStrand2 r := Fin.ext (by simp)

/-- Product `s_{r+1} s_r s_{r+1}` equals the outer swap of `braidStrand0 r` and
`braidStrand2 r`. -/
lemma transposition_braidRight_braidLeft_braidRight {n : ℕ} (r : Fin (n - 2)) :
    TauCeti.BraidGroup.transposition (braidRightIdx r) *
      TauCeti.BraidGroup.transposition (braidLeftIdx r) *
      TauCeti.BraidGroup.transposition (braidRightIdx r) =
      Equiv.swap (braidStrand0 r) (braidStrand2 r) := by
  have hne01 : braidStrand0 r ≠ braidStrand1 r := by simp [Fin.ext_iff]
  have hne12 : braidStrand1 r ≠ braidStrand2 r := by simp [Fin.ext_iff]
  have hne02 : braidStrand0 r ≠ braidStrand2 r := by simp [Fin.ext_iff]
  rw [TauCeti.BraidGroup.transposition_eq_swap, TauCeti.BraidGroup.transposition_eq_swap,
    strand_braidLeftIdx, strandSucc_braidLeftIdx, strand_braidRightIdx, strandSucc_braidRightIdx]
  apply Equiv.ext; intro k; simp only [Equiv.Perm.mul_apply]
  by_cases hk0 : k = braidStrand0 r
  · subst hk0; rw [Equiv.swap_apply_of_ne_of_ne hne01 hne02, Equiv.swap_apply_left,
      Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hk1 : k = braidStrand1 r
    · subst hk1; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne02.symm hne12.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne01.symm hne12]
    · by_cases hk2 : k = braidStrand2 r
      · subst hk2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hne01 hne02, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
          Equiv.swap_apply_of_ne_of_ne hk1 hk2, Equiv.swap_apply_of_ne_of_ne hk0 hk2]

/-- Product `s_r s_{r+1} s_r` equals the outer swap of `braidStrand0 r` and `braidStrand2 r`. -/
lemma transposition_braidLeft_braidRight_braidLeft {n : ℕ} (r : Fin (n - 2)) :
    TauCeti.BraidGroup.transposition (braidLeftIdx r) *
      TauCeti.BraidGroup.transposition (braidRightIdx r) *
      TauCeti.BraidGroup.transposition (braidLeftIdx r) =
      Equiv.swap (braidStrand0 r) (braidStrand2 r) := by
  rw [TauCeti.BraidGroup.transposition_braid (Or.inl (by simp)),
    transposition_braidRight_braidLeft_braidRight]

/-- Swapping two positions with equal residues leaves a residue word unchanged under `permAct`. -/
lemma permAct_swap_eq_self {I : Type*} {n : ℕ} {a b : Fin n} {i : Fin n → I} (h : i a = i b) :
    permAct (Equiv.swap a b) i = i := by
  ext k; rw [permAct_apply, Equiv.swap_inv, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · rfl

/-- Content weight `wt(i) : I → ℕ` of a residue word `i : Fin n → I`. -/
@[expose] def wordWeight {I : Type*} [DecidableEq I] {n : ℕ} (i : Fin n → I) (c : I) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ i k = c).card

/-- Definitional unfolding of `wordWeight i`. -/
lemma wordWeight_def {I : Type*} [DecidableEq I] {n : ℕ} (i : Fin n → I) :
    wordWeight i = fun c ↦ (Finset.univ.filter fun k : Fin n ↦ i k = c).card := rfl

/-- Evaluation of `wordWeight i` at vertex `c : I`. -/
@[simp, grind =] lemma wordWeight_apply {I : Type*} [DecidableEq I] {n : ℕ} (i : Fin n → I)
    (c : I) : wordWeight i c = (Finset.univ.filter fun k : Fin n ↦ i k = c).card := rfl

/-- `Equiv.Perm (Fin n)` preserves content weights of residue words. -/
@[simp, grind =] theorem wordWeight_permAct {I : Type*} [DecidableEq I] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (i : Fin n → I) : wordWeight (permAct w i) = wordWeight i := by
  ext c; simp only [wordWeight_apply, permAct_apply]
  exact Finset.card_bij (fun k _ ↦ w⁻¹ k)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ w⁻¹.injective h)
    (fun k hk ↦ ⟨w k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)

/-- Finite weight fiber `I^β = {i : Fin n → I | wordWeight i = β}`. -/
@[expose] def weightFiber {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ) (β : I → ℕ) :
    Finset (Fin n → I) :=
  Finset.univ.filter fun i ↦ wordWeight i = β

/-- Definitional unfolding of `weightFiber n β`. -/
lemma weightFiber_def {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ) (β : I → ℕ) :
    weightFiber n β = Finset.univ.filter fun i ↦ wordWeight i = β := rfl

/-- Membership characterization for the weight fiber `weightFiber n β`. -/
@[simp, grind =] lemma mem_weightFiber_iff {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {β : I → ℕ} {i : Fin n → I} : i ∈ weightFiber n β ↔ wordWeight i = β := by
  simp [weightFiber_def]

/-- `QuiverHecke.permAct w` stabilizes every weight fiber `QuiverHecke.weightFiber n β`. -/
@[grind =] theorem mem_weightFiber_permAct_iff {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (w : Equiv.Perm (Fin n)) {β : I → ℕ} {i : Fin n → I} :
    permAct w i ∈ weightFiber n β ↔ i ∈ weightFiber n β := by
  rw [mem_weightFiber_iff, mem_weightFiber_iff, wordWeight_permAct]

/-- On `I = Fin 2` and `n = 2`, the weight `(1, 1)` fiber has cardinality `2`. -/
theorem card_weightFiber_fin_two_ones : (weightFiber 2 (fun _ : Fin 2 ↦ 1)).card = 2 := by decide

end WordsAndWeights

end QuiverHecke

namespace QuiverHeckeAlgebra

/-- Generator alphabet of `QuiverHeckeAlgebra`: weight idempotents `e i`, dots `y k`, and crossings
`psi r`. -/
inductive Gen (I : Type*) (n : ℕ) : Type _
  /-- Weight idempotent generator `e(i)` indexed by a residue word `i : Fin n → I`. -/
  | e (i : Fin n → I)
  /-- Polynomial dot generator `y_k` on strand `k : Fin n`. -/
  | y (k : Fin n)
  /-- Crossing generator `ψ_r` between strands `r` and `r + 1`. -/
  | psi (r : Fin (n - 1))

/-- Explicit decidable equality on `QuiverHeckeAlgebra.Gen I n` when `[DecidableEq I]`. -/
instance instDecidableEqGen {I : Type*} [DecidableEq I] {n : ℕ} : DecidableEq (Gen I n)
  | .e i, .e j => if h : i = j then isTrue (congrArg Gen.e h) else isFalse fun c ↦ h (Gen.e.inj c)
  | .y k, .y l => if h : k = l then isTrue (congrArg Gen.y h) else isFalse fun c ↦ h (Gen.y.inj c)
  | .psi r, .psi t =>
      if h : r = t then isTrue (congrArg Gen.psi h) else isFalse fun c ↦ h (Gen.psi.inj c)
  | .e _, .y _ | .e _, .psi _ | .y _, .e _ | .y _, .psi _ | .psi _, .e _ | .psi _, .y _ =>
      isFalse nofun

/-- Defining Khovanov–Lauda–Rouquier relation families on `FreeAlgebra R (Gen I n)`. -/
inductive Rel (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) (n : ℕ) :
    FreeAlgebra R (Gen I n) → FreeAlgebra R (Gen I n) → Prop
  /-- Completeness of weight idempotents `∑ i, e(i) = 1`. -/
  | sum_e : Rel R Q n (∑ i : Fin n → I, FreeAlgebra.ι R (Gen.e i)) 1
  /-- Orthogonality and idempotency `e(i) e(j) = δ_{i, j} e(i)`. -/
  | e_mul_e (i j : Fin n → I) :
      Rel R Q n (FreeAlgebra.ι R (Gen.e i) * FreeAlgebra.ι R (Gen.e j))
        (if i = j then FreeAlgebra.ι R (Gen.e i) else 0)
  /-- Dot-idempotent commutation `y_k e(i) = e(i) y_k`. -/
  | y_e_comm (k : Fin n) (i : Fin n → I) :
      Rel R Q n (FreeAlgebra.ι R (Gen.y k) * FreeAlgebra.ι R (Gen.e i))
        (FreeAlgebra.ι R (Gen.e i) * FreeAlgebra.ι R (Gen.y k))
  /-- Dot-dot commutation `y_k y_l = y_l y_k`. -/
  | y_comm (k l : Fin n) :
      Rel R Q n (FreeAlgebra.ι R (Gen.y k) * FreeAlgebra.ι R (Gen.y l))
        (FreeAlgebra.ι R (Gen.y l) * FreeAlgebra.ι R (Gen.y k))
  /-- Crossing weight-shift relation `ψ_r e(i) = e(s_r · i) ψ_r`. -/
  | psi_e (r : Fin (n - 1)) (i : Fin n → I) :
      Rel R Q n (FreeAlgebra.ι R (Gen.psi r) * FreeAlgebra.ι R (Gen.e i))
        (FreeAlgebra.ι R (Gen.e (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) *
          FreeAlgebra.ι R (Gen.psi r))
  /-- Dot-crossing commutation relation `(ψ_r y_k - y_{s_r(k)} ψ_r) e(i)`. -/
  | psi_y_e (r : Fin (n - 1)) (k : Fin n) (i : Fin n → I) :
      Rel R Q n ((FreeAlgebra.ι R (Gen.psi r) * FreeAlgebra.ι R (Gen.y k) -
          FreeAlgebra.ι R (Gen.y (TauCeti.BraidGroup.transposition r k)) *
            FreeAlgebra.ι R (Gen.psi r)) * FreeAlgebra.ι R (Gen.e i))
        (if i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r) then
          (if k = TauCeti.BraidGroup.strand r then -FreeAlgebra.ι R (Gen.e i)
            else if k = TauCeti.BraidGroup.strandSucc r then FreeAlgebra.ι R (Gen.e i) else 0)
        else 0)
  /-- Quadratic crossing relation `ψ_r^2 e(i) = Q_{i_r, i_{r+1}}(y_r, y_{r+1}) e(i)`. -/
  | psi_sq_e (r : Fin (n - 1)) (i : Fin n → I) :
      Rel R Q n (FreeAlgebra.ι R (Gen.psi r) * FreeAlgebra.ι R (Gen.psi r) *
          FreeAlgebra.ι R (Gen.e i))
        (QuiverHecke.evalPair (FreeAlgebra.ι R (Gen.y (TauCeti.BraidGroup.strand r)))
          (FreeAlgebra.ι R (Gen.y (TauCeti.BraidGroup.strandSucc r)))
          (Q (i (TauCeti.BraidGroup.strand r)) (i (TauCeti.BraidGroup.strandSucc r))) *
          FreeAlgebra.ι R (Gen.e i))
  /-- Distant crossing commutation `ψ_r ψ_t = ψ_t ψ_r` for `|r - t| ≥ 2`. -/
  | psi_comm (r t : Fin (n - 1)) (h : (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r) :
      Rel R Q n (FreeAlgebra.ι R (Gen.psi r) * FreeAlgebra.ι R (Gen.psi t))
        (FreeAlgebra.ι R (Gen.psi t) * FreeAlgebra.ι R (Gen.psi r))
  /-- Deformed KLR braid relation on `(ψ_{r+1} ψ_r ψ_{r+1} - ψ_r ψ_{r+1} ψ_r) e(i)`. -/
  | psi_braid_e (r : Fin (n - 2)) (i : Fin n → I) :
      Rel R Q n ((FreeAlgebra.ι R (Gen.psi (QuiverHecke.braidRightIdx r)) *
            FreeAlgebra.ι R (Gen.psi (QuiverHecke.braidLeftIdx r)) *
            FreeAlgebra.ι R (Gen.psi (QuiverHecke.braidRightIdx r)) -
          FreeAlgebra.ι R (Gen.psi (QuiverHecke.braidLeftIdx r)) *
            FreeAlgebra.ι R (Gen.psi (QuiverHecke.braidRightIdx r)) *
            FreeAlgebra.ι R (Gen.psi (QuiverHecke.braidLeftIdx r))) * FreeAlgebra.ι R (Gen.e i))
        (if i (QuiverHecke.braidStrand0 r) = i (QuiverHecke.braidStrand2 r) then
          QuiverHecke.evalTriple (FreeAlgebra.ι R (Gen.y (QuiverHecke.braidStrand0 r)))
            (FreeAlgebra.ι R (Gen.y (QuiverHecke.braidStrand1 r)))
            (FreeAlgebra.ι R (Gen.y (QuiverHecke.braidStrand2 r)))
            (QuiverHecke.braidDiffMatrix Q (i (QuiverHecke.braidStrand0 r))
              (i (QuiverHecke.braidStrand1 r))) * FreeAlgebra.ι R (Gen.e i) else 0)

end QuiverHeckeAlgebra

/-- The quiver Hecke (Khovanov–Lauda–Rouquier) algebra `H_n(R, Q)` of degree `n` over `R` attached
to `Q : Matrix I I (MvPolynomial (Fin 2) R)`. -/
@[expose] def QuiverHeckeAlgebra (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) (n : ℕ) : Type _ :=
  RingQuot (QuiverHeckeAlgebra.Rel R Q n)

namespace QuiverHeckeAlgebra

section Instances

variable (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
  (Q : Matrix I I (MvPolynomial (Fin 2) R)) (n : ℕ)

/-- Unital associative ring structure on `QuiverHeckeAlgebra R Q n`. -/
instance instRing : Ring (QuiverHeckeAlgebra R Q n) :=
  inferInstanceAs (Ring (RingQuot (Rel R Q n)))

/-- Inhabited instance on `QuiverHeckeAlgebra R Q n` with default `0`. -/
instance instInhabited : Inhabited (QuiverHeckeAlgebra R Q n) :=
  inferInstanceAs (Inhabited (RingQuot (Rel R Q n)))

/-- Algebra structure on `QuiverHeckeAlgebra R Q n` over any commutative semiring `S` with
`[Algebra S R]`, registered at priority `900` so the canonical `R`-algebra instance
`QuiverHeckeAlgebra.instAlgebra` is preferred without typeclass diamonds. -/
instance (priority := 900) instAlgebra' {S : Type*} [CommSemiring S] [Algebra S R] :
    Algebra S (QuiverHeckeAlgebra R Q n) := inferInstanceAs (Algebra S (RingQuot (Rel R Q n)))

/-- Canonical `R`-algebra structure on `QuiverHeckeAlgebra R Q n`. -/
instance instAlgebra : Algebra R (QuiverHeckeAlgebra R Q n) := inferInstance

/-- Scalar-tower compatibility on `QuiverHeckeAlgebra R Q n`. -/
instance instIsScalarTower {S T : Type*} [CommSemiring S] [CommSemiring T] [SMul S T]
    [Algebra S R] [Algebra T R] [IsScalarTower S T R] :
    IsScalarTower S T (QuiverHeckeAlgebra R Q n) :=
  inferInstanceAs (IsScalarTower S T (RingQuot (Rel R Q n)))

/-- Commuting scalar-action compatibility on `QuiverHeckeAlgebra R Q n`. -/
instance instSMulCommClass {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra S R] [Algebra T R] :
    SMulCommClass S T (QuiverHeckeAlgebra R Q n) :=
  inferInstanceAs (SMulCommClass S T (RingQuot (Rel R Q n)))

end Instances

section Presentation

variable (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
  (Q : Matrix I I (MvPolynomial (Fin 2) R))

/-- Canonical quotient `R`-algebra map `FreeAlgebra R (Gen I n) →ₐ[R] QuiverHeckeAlgebra R Q n`. -/
def mkAlgHom (n : ℕ) : FreeAlgebra R (Gen I n) →ₐ[R] QuiverHeckeAlgebra R Q n :=
  RingQuot.mkAlgHom R (Rel R Q n)

/-- Definitional unfolding of `mkAlgHom R Q n`. -/
lemma mkAlgHom_def (n : ℕ) : mkAlgHom R Q n = RingQuot.mkAlgHom R (Rel R Q n) := (rfl)

/-- Weight idempotent generator `e(i) ∈ QuiverHeckeAlgebra R Q n`. -/
def e {n : ℕ} (i : Fin n → I) : QuiverHeckeAlgebra R Q n :=
  mkAlgHom R Q n (FreeAlgebra.ι R (Gen.e i))

/-- Definitional unfolding of `e R Q i`. -/
lemma e_def {n : ℕ} (i : Fin n → I) : e R Q i = mkAlgHom R Q n (FreeAlgebra.ι R (Gen.e i)) := (rfl)

/-- Polynomial dot generator `y_k ∈ QuiverHeckeAlgebra R Q n`. -/
def y {n : ℕ} (k : Fin n) : QuiverHeckeAlgebra R Q n :=
  mkAlgHom R Q n (FreeAlgebra.ι R (Gen.y k))

/-- Definitional unfolding of `y R Q k`. -/
lemma y_def {n : ℕ} (k : Fin n) : y R Q k = mkAlgHom R Q n (FreeAlgebra.ι R (Gen.y k)) := (rfl)

/-- Crossing generator `ψ_r ∈ QuiverHeckeAlgebra R Q n`. -/
def psi {n : ℕ} (r : Fin (n - 1)) : QuiverHeckeAlgebra R Q n :=
  mkAlgHom R Q n (FreeAlgebra.ι R (Gen.psi r))

/-- Definitional unfolding of `psi R Q r`. -/
lemma psi_def {n : ℕ} (r : Fin (n - 1)) :
    psi R Q r = mkAlgHom R Q n (FreeAlgebra.ι R (Gen.psi r)) := (rfl)

variable {R Q}

/-- Image of the free weight-idempotent generator under `mkAlgHom R Q n`. -/
@[simp, grind =] lemma mkAlgHom_ι_e {n : ℕ} (i : Fin n → I) :
    mkAlgHom R Q n (FreeAlgebra.ι R (Gen.e i)) = e R Q i := (rfl)

/-- Image of the free dot generator under `mkAlgHom R Q n`. -/
@[simp, grind =] lemma mkAlgHom_ι_y {n : ℕ} (k : Fin n) :
    mkAlgHom R Q n (FreeAlgebra.ι R (Gen.y k)) = y R Q k := (rfl)

/-- Image of the free crossing generator under `mkAlgHom R Q n`. -/
@[simp, grind =] lemma mkAlgHom_ι_psi {n : ℕ} (r : Fin (n - 1)) :
    mkAlgHom R Q n (FreeAlgebra.ι R (Gen.psi r)) = psi R Q r := (rfl)

/-- Surjectivity of the quotient map `mkAlgHom R Q n`. -/
lemma mkAlgHom_surjective (n : ℕ) : Function.Surjective (mkAlgHom R Q n) :=
  RingQuot.mkAlgHom_surjective R (Rel R Q n)

/-- `mkAlgHom R Q n` identifies any pair related by `QuiverHeckeAlgebra.Rel R Q n`. -/
lemma mkAlgHom_rel {n : ℕ} {a b : FreeAlgebra R (Gen I n)} (h : Rel R Q n a b) :
    mkAlgHom R Q n a = mkAlgHom R Q n b := RingQuot.mkAlgHom_rel R h

variable (R Q)
/-- Completeness of weight idempotents `∑ i, e(i) = 1` in `QuiverHeckeAlgebra R Q n`. -/
@[simp, grind =] theorem sum_e (n : ℕ) : (∑ i : Fin n → I, e R Q i) = 1 := by
  simpa only [map_sum, map_one, mkAlgHom_ι_e] using
    mkAlgHom_rel (Rel.sum_e (R := R) (Q := Q) (n := n))

/-- Orthogonality and idempotency relation `e(i) * e(j) = δ_{i, j} e(i)`. -/
@[simp, grind =] theorem e_mul_e {n : ℕ} (i j : Fin n → I) :
    e R Q i * e R Q j = if i = j then e R Q i else 0 := by
  have h := mkAlgHom_rel (Rel.e_mul_e (R := R) (Q := Q) i j)
  rw [map_mul, mkAlgHom_ι_e, mkAlgHom_ι_e] at h; refine h.trans ?_; split_ifs <;> simp

/-- Self-multiplication idempotency `e(i) * e(i) = e(i)`. -/
lemma e_mul_self {n : ℕ} (i : Fin n → I) : e R Q i * e R Q i = e R Q i := by simp

/-- Each weight generator `e R Q i` is an idempotent element. -/
lemma isIdempotentElem_e {n : ℕ} (i : Fin n → I) : IsIdempotentElem (e R Q i) := e_mul_self R Q i

/-- Distinct residue words have orthogonal weight idempotents `e(i) * e(j) = 0`. -/
lemma e_mul_e_of_ne {n : ℕ} {i j : Fin n → I} (hij : i ≠ j) : e R Q i * e R Q j = 0 := by
  simp [hij]

/-- The weight idempotents `e R Q` form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_e (n : ℕ) :
    CompleteOrthogonalIdempotents (e R Q (I := I) (n := n)) :=
  CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨fun _ _ hij ↦ e_mul_e_of_ne R Q hij, sum_e R Q n⟩

/-- Dot-idempotent commutation `y_k * e(i) = e(i) * y_k`. -/
theorem y_mul_e {n : ℕ} (k : Fin n) (i : Fin n → I) : y R Q k * e R Q i = e R Q i * y R Q k := by
  simpa only [map_mul, mkAlgHom_ι_y, mkAlgHom_ι_e] using
    mkAlgHom_rel (Rel.y_e_comm (R := R) (Q := Q) k i)

/-- Commutativity of `y R Q k` and `e R Q i` in `Commute` form. -/
lemma commute_y_e {n : ℕ} (k : Fin n) (i : Fin n → I) : Commute (y R Q k) (e R Q i) :=
  y_mul_e R Q k i

/-- Dot-dot commutation `y_k * y_l = y_l * y_k`. -/
theorem y_mul_y {n : ℕ} (k l : Fin n) : y R Q k * y R Q l = y R Q l * y R Q k := by
  simpa only [map_mul, mkAlgHom_ι_y] using mkAlgHom_rel (Rel.y_comm (R := R) (Q := Q) k l)

/-- Commutativity of `y R Q k` and `y R Q l` in `Commute` form. -/
lemma commute_y_y {n : ℕ} (k l : Fin n) : Commute (y R Q k) (y R Q l) := y_mul_y R Q k l

/-- Crossing weight-shift relation `ψ_r * e(i) = e(s_r · i) * ψ_r`. -/
theorem psi_mul_e {n : ℕ} (r : Fin (n - 1)) (i : Fin n → I) : psi R Q r * e R Q i =
      e R Q (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i) * psi R Q r := by
  simpa only [map_mul, mkAlgHom_ι_psi, mkAlgHom_ι_e] using
    mkAlgHom_rel (Rel.psi_e (R := R) (Q := Q) r i)

/-- Left weight-shift form `e(i) * ψ_r = ψ_r * e(s_r · i)`. -/
lemma e_mul_psi {n : ℕ} (r : Fin (n - 1)) (i : Fin n → I) : e R Q i * psi R Q r =
      psi R Q r * e R Q (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i) := by
  have h := psi_mul_e R Q r (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)
  rwa [QuiverHecke.permAct_transposition_self, eq_comm] at h

/-- Dot-crossing commutation relation `(ψ_r y_k - y_{s_r(k)} ψ_r) e(i)`. -/
theorem psi_y_sub_mul_e {n : ℕ} (r : Fin (n - 1)) (k : Fin n) (i : Fin n → I) :
    (psi R Q r * y R Q k - y R Q (TauCeti.BraidGroup.transposition r k) * psi R Q r) * e R Q i =
      if i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r) then
        (if k = TauCeti.BraidGroup.strand r then -e R Q i
          else if k = TauCeti.BraidGroup.strandSucc r then e R Q i else 0) else 0 := by
  have h := mkAlgHom_rel (Rel.psi_y_e (R := R) (Q := Q) r k i)
  rw [map_mul, map_sub, map_mul, map_mul, mkAlgHom_ι_psi, mkAlgHom_ι_y, mkAlgHom_ι_e] at h
  refine h.trans ?_; split_ifs <;> simp

/-- Quadratic crossing relation `ψ_r^2 e(i) = evalPair (y_r) (y_{r+1}) (Q_{i_r, i_{r+1}}) e(i)`. -/
theorem psi_sq_mul_e {n : ℕ} (r : Fin (n - 1)) (i : Fin n → I) :
    psi R Q r * psi R Q r * e R Q i =
      QuiverHecke.evalPair (y R Q (TauCeti.BraidGroup.strand r))
        (y R Q (TauCeti.BraidGroup.strandSucc r))
        (Q (i (TauCeti.BraidGroup.strand r)) (i (TauCeti.BraidGroup.strandSucc r))) * e R Q i := by
  simpa only [map_mul, QuiverHecke.map_evalPair, mkAlgHom_ι_psi, mkAlgHom_ι_y, mkAlgHom_ι_e] using
    mkAlgHom_rel (Rel.psi_sq_e (R := R) (Q := Q) r i)

/-- Distant crossing commutation `ψ_r * ψ_t = ψ_t * ψ_r` when `r + 2 ≤ t` or `t + 2 ≤ r`. -/
theorem psi_mul_psi_of_distant {n : ℕ} {r t : Fin (n - 1)}
    (h : (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r) : psi R Q r * psi R Q t = psi R Q t * psi R Q r := by
  simpa only [map_mul, mkAlgHom_ι_psi] using mkAlgHom_rel (Rel.psi_comm (R := R) (Q := Q) r t h)

/-- Deformed KLR braid relation on `(ψ_{r+1} ψ_r ψ_{r+1} - ψ_r ψ_{r+1} ψ_r) e(i)`. -/
theorem psi_braid_mul_e {n : ℕ} (r : Fin (n - 2)) (i : Fin n → I) :
    (psi R Q (QuiverHecke.braidRightIdx r) * psi R Q (QuiverHecke.braidLeftIdx r) *
          psi R Q (QuiverHecke.braidRightIdx r) -
        psi R Q (QuiverHecke.braidLeftIdx r) * psi R Q (QuiverHecke.braidRightIdx r) *
          psi R Q (QuiverHecke.braidLeftIdx r)) * e R Q i =
      if i (QuiverHecke.braidStrand0 r) = i (QuiverHecke.braidStrand2 r) then
        QuiverHecke.evalTriple (y R Q (QuiverHecke.braidStrand0 r))
          (y R Q (QuiverHecke.braidStrand1 r)) (y R Q (QuiverHecke.braidStrand2 r))
          (QuiverHecke.braidDiffMatrix Q (i (QuiverHecke.braidStrand0 r))
            (i (QuiverHecke.braidStrand1 r))) * e R Q i else 0 := by
  have h := mkAlgHom_rel (Rel.psi_braid_e (R := R) (Q := Q) r i)
  rw [map_mul, map_sub, map_mul, map_mul, map_mul, map_mul, mkAlgHom_ι_psi, mkAlgHom_ι_e] at h
  refine h.trans ?_; split_ifs <;> simp

end Presentation

section UniversalProperty

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
  {Q : Matrix I I (MvPolynomial (Fin 2) R)} {n : ℕ} {B : Type*} [Ring B] [Algebra R B]

/-- Universal mapping property of `QuiverHeckeAlgebra R Q n`: any family `(fe, fy, fpsi)` in `B`
satisfying the seven KLR relation families extends to `QuiverHeckeAlgebra R Q n →ₐ[R] B`. -/
def lift (fe : (Fin n → I) → B) (fy : Fin n → B) (fpsi : Fin (n - 1) → B)
    (hsum_e : ∑ i : Fin n → I, fe i = 1)
    (he_mul : ∀ i j : Fin n → I, fe i * fe j = if i = j then fe i else 0)
    (hy_e : ∀ (k : Fin n) (i : Fin n → I), fy k * fe i = fe i * fy k)
    (hy_comm : ∀ k l : Fin n, fy k * fy l = fy l * fy k)
    (hpsi_e : ∀ (r : Fin (n - 1)) (i : Fin n → I),
      fpsi r * fe i = fe (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i) * fpsi r)
    (hpsi_y_e : ∀ (r : Fin (n - 1)) (k : Fin n) (i : Fin n → I),
      (fpsi r * fy k - fy (TauCeti.BraidGroup.transposition r k) * fpsi r) * fe i =
        if i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r) then
          (if k = TauCeti.BraidGroup.strand r then -fe i
            else if k = TauCeti.BraidGroup.strandSucc r then fe i else 0) else 0)
    (hpsi_sq_e : ∀ (r : Fin (n - 1)) (i : Fin n → I),
      fpsi r * fpsi r * fe i =
        QuiverHecke.evalPair (fy (TauCeti.BraidGroup.strand r))
          (fy (TauCeti.BraidGroup.strandSucc r))
          (Q (i (TauCeti.BraidGroup.strand r)) (i (TauCeti.BraidGroup.strandSucc r))) * fe i)
    (hpsi_comm : ∀ r t : Fin (n - 1), (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r →
      fpsi r * fpsi t = fpsi t * fpsi r)
    (hpsi_braid_e : ∀ (r : Fin (n - 2)) (i : Fin n → I),
      (fpsi (QuiverHecke.braidRightIdx r) * fpsi (QuiverHecke.braidLeftIdx r) *
            fpsi (QuiverHecke.braidRightIdx r) -
          fpsi (QuiverHecke.braidLeftIdx r) * fpsi (QuiverHecke.braidRightIdx r) *
            fpsi (QuiverHecke.braidLeftIdx r)) * fe i =
        if i (QuiverHecke.braidStrand0 r) = i (QuiverHecke.braidStrand2 r) then
          QuiverHecke.evalTriple (fy (QuiverHecke.braidStrand0 r))
            (fy (QuiverHecke.braidStrand1 r)) (fy (QuiverHecke.braidStrand2 r))
            (QuiverHecke.braidDiffMatrix Q (i (QuiverHecke.braidStrand0 r))
              (i (QuiverHecke.braidStrand1 r))) * fe i else 0) :
    QuiverHeckeAlgebra R Q n →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (fun | .e i => fe i | .y k => fy k | .psi r => fpsi r),
    by
      rintro a b (_ | ⟨i, j⟩ | ⟨k, i⟩ | ⟨k, l⟩ | ⟨r, i⟩ | ⟨r, k, i⟩ | ⟨r, i⟩ | ⟨r, t, hrt⟩ | ⟨r, i⟩)
      · simpa only [map_sum, map_one, FreeAlgebra.lift_ι_apply] using hsum_e
      · simp only [map_mul, FreeAlgebra.lift_ι_apply]; rw [he_mul]; split_ifs <;> simp
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hy_e k i
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hy_comm k l
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hpsi_e r i
      · simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply]; rw [hpsi_y_e]; split_ifs <;> simp
      · simpa only [map_mul, QuiverHecke.map_evalPair, FreeAlgebra.lift_ι_apply] using hpsi_sq_e r i
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hpsi_comm r t hrt
      · simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply]; rw [hpsi_braid_e]
        split_ifs <;> simp⟩

/-- Evaluation of `QuiverHeckeAlgebra.lift` on a weight idempotent generator `e R Q i`. -/
@[simp, grind =] theorem lift_e (fe : (Fin n → I) → B) (fy : Fin n → B) (fpsi : Fin (n - 1) → B)
    (hsum_e) (he_mul) (hy_e) (hy_comm) (hpsi_e) (hpsi_y_e) (hpsi_sq_e) (hpsi_comm) (hpsi_braid_e)
    (i : Fin n → I) :
    lift fe fy fpsi hsum_e he_mul hy_e hy_comm hpsi_e hpsi_y_e hpsi_sq_e hpsi_comm hpsi_braid_e
      (e R Q i) = fe i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Evaluation of `QuiverHeckeAlgebra.lift` on a dot generator `y R Q k`. -/
@[simp, grind =] theorem lift_y (fe : (Fin n → I) → B) (fy : Fin n → B) (fpsi : Fin (n - 1) → B)
    (hsum_e) (he_mul) (hy_e) (hy_comm) (hpsi_e) (hpsi_y_e) (hpsi_sq_e) (hpsi_comm) (hpsi_braid_e)
    (k : Fin n) :
    lift fe fy fpsi hsum_e he_mul hy_e hy_comm hpsi_e hpsi_y_e hpsi_sq_e hpsi_comm hpsi_braid_e
      (y R Q k) = fy k :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Evaluation of `QuiverHeckeAlgebra.lift` on a crossing generator `psi R Q r`. -/
@[simp, grind =] theorem lift_psi (fe : (Fin n → I) → B) (fy : Fin n → B) (fpsi : Fin (n - 1) → B)
    (hsum_e) (he_mul) (hy_e) (hy_comm) (hpsi_e) (hpsi_y_e) (hpsi_sq_e) (hpsi_comm) (hpsi_braid_e)
    (r : Fin (n - 1)) :
    lift fe fy fpsi hsum_e he_mul hy_e hy_comm hpsi_e hpsi_y_e hpsi_sq_e hpsi_comm hpsi_braid_e
      (psi R Q r) = fpsi r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Extensionality for `R`-algebra homomorphisms out of `QuiverHeckeAlgebra R Q n`. -/
@[ext high]
theorem hom_ext {F G : QuiverHeckeAlgebra R Q n →ₐ[R] B}
    (he : ∀ i : Fin n → I, F (e R Q i) = G (e R Q i))
    (hy : ∀ k : Fin n, F (y R Q k) = G (y R Q k))
    (hpsi : ∀ r : Fin (n - 1), F (psi R Q r) = G (psi R Q r)) : F = G :=
  RingQuot.ringQuot_ext' R F G <| FreeAlgebra.hom_ext <| funext fun
    | .e i => he i | .y k => hy k | .psi r => hpsi r

/-- Structural induction principle for `QuiverHeckeAlgebra R Q n` over scalars, `e`, `y`, `psi`,
addition, and multiplication. -/
@[elab_as_elim]
lemma induction_on {motive : QuiverHeckeAlgebra R Q n → Prop} (x : QuiverHeckeAlgebra R Q n)
    (algebraMap : ∀ r : R, motive (algebraMap R (QuiverHeckeAlgebra R Q n) r))
    (e : ∀ i : Fin n → I, motive (QuiverHeckeAlgebra.e R Q i))
    (y : ∀ k : Fin n, motive (QuiverHeckeAlgebra.y R Q k))
    (psi : ∀ r : Fin (n - 1), motive (QuiverHeckeAlgebra.psi R Q r))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) : motive x := by
  obtain ⟨z, rfl⟩ := mkAlgHom_surjective (R := R) (Q := Q) n x
  induction z using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap r
  | grade1 g => cases g with | e i => exact e i | y k => exact y k | psi r => exact psi r
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

end UniversalProperty

section BlockAndFlip

variable (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
  (Q : Matrix I I (MvPolynomial (Fin 2) R))

/-- Weight-orbit block idempotent `e_β = ∑_{i ∈ I^β} e(i) ∈ QuiverHeckeAlgebra R Q n`. -/
def blockIdemp (n : ℕ) (β : I → ℕ) : QuiverHeckeAlgebra R Q n :=
  ∑ i ∈ QuiverHecke.weightFiber n β, e R Q i

/-- Definitional unfolding of `blockIdemp R Q n β`. -/
lemma blockIdemp_def (n : ℕ) (β : I → ℕ) :
    blockIdemp R Q n β = ∑ i ∈ QuiverHecke.weightFiber n β, e R Q i := (rfl)

/-- Every block idempotent `blockIdemp R Q n β` is idempotent in `QuiverHeckeAlgebra R Q n`. -/
theorem isIdempotentElem_blockIdemp (n : ℕ) (β : I → ℕ) :
    IsIdempotentElem (blockIdemp R Q n β) := by
  change blockIdemp R Q n β * blockIdemp R Q n β = blockIdemp R Q n β
  rw [blockIdemp_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun _ _ hji ↦ e_mul_e_of_ne R Q hji.symm)
    (fun hni ↦ absurd hi hni)]
  exact e_mul_self R Q i

/-- Self-multiplication idempotency of block idempotents `blockIdemp R Q n β`. -/
@[simp, grind =] lemma blockIdemp_mul_self (n : ℕ) (β : I → ℕ) :
    blockIdemp R Q n β * blockIdemp R Q n β = blockIdemp R Q n β :=
  isIdempotentElem_blockIdemp R Q n β

/-- Distinct content weights yield orthogonal block idempotents (`β ≠ γ → e_β * e_γ = 0`). -/
theorem blockIdemp_mul_blockIdemp_of_ne (n : ℕ) {β γ : I → ℕ} (hβγ : β ≠ γ) :
    blockIdemp R Q n β * blockIdemp R Q n γ = 0 := by
  rw [blockIdemp_def, blockIdemp_def, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj ↦ e_mul_e_of_ne R Q fun h ↦ hβγ ?_
  rw [← QuiverHecke.mem_weightFiber_iff.mp hi, h, QuiverHecke.mem_weightFiber_iff.mp hj]

/-- The block idempotents indexed by the image of `QuiverHecke.wordWeight` sum to `1`. -/
@[simp, grind =] theorem sum_blockIdemp (n : ℕ) :
    ∑ β ∈ Finset.univ.image (QuiverHecke.wordWeight (I := I) (n := n)),
      blockIdemp R Q n β = 1 := by
  simpa only [blockIdemp_def, QuiverHecke.weightFiber_def, sum_e R Q n] using
    Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → I)))
      (t := Finset.univ.image (QuiverHecke.wordWeight (I := I) (n := n)))
      (g := QuiverHecke.wordWeight) (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (e R Q)

/-- Every element of `QuiverHeckeAlgebra R Q n` commutes with `blockIdemp R Q n β`. -/
theorem commute_blockIdemp {n : ℕ} (h : QuiverHeckeAlgebra R Q n) (β : I → ℕ) :
    Commute h (blockIdemp R Q n β) := by
  induction h using induction_on with
  | algebraMap r => exact Algebra.commutes r _
  | e j =>
    rw [blockIdemp_def]; refine Commute.sum_right _ _ _ fun i _ ↦ ?_
    change e R Q j * e R Q i = e R Q i * e R Q j; rw [e_mul_e, e_mul_e]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  | y k => rw [blockIdemp_def]; exact Commute.sum_right _ _ _ fun i _ ↦ commute_y_e R Q k i
  | psi r =>
    change psi R Q r * blockIdemp R Q n β = blockIdemp R Q n β * psi R Q r
    rw [blockIdemp_def, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun i _ ↦ psi_mul_e R Q r i).trans ?_
    exact Finset.sum_bij (fun i _ ↦ QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)
      (fun _ hi ↦ (QuiverHecke.mem_weightFiber_permAct_iff _).mpr hi)
      (fun _ _ _ _ h ↦ by
        simpa using congrArg (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r)) h)
      (fun j hj ↦ ⟨QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) j,
        (QuiverHecke.mem_weightFiber_permAct_iff _).mpr hj,
        QuiverHecke.permAct_transposition_self r j⟩) (fun _ _ ↦ rfl)
  | add _ _ ha hb => exact ha.add_left hb
  | mul _ _ ha hb => exact ha.mul_left hb

/-- Every block idempotent `blockIdemp R Q n β` lies in the center of `QuiverHeckeAlgebra R Q n`. -/
theorem blockIdemp_mem_center (n : ℕ) (β : I → ℕ) :
    blockIdemp R Q n β ∈ Subalgebra.center R (QuiverHeckeAlgebra R Q n) :=
  Subalgebra.mem_center_iff.mpr fun h ↦ commute_blockIdemp R Q h β

section Flip

private lemma e_mul_psi_y_flip {n : ℕ} (r : Fin (n - 1)) (k : Fin n) (i : Fin n → I) :
    e R Q i * (y R Q k * psi R Q r - psi R Q r * y R Q (TauCeti.BraidGroup.transposition r k)) =
      if i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r) then
        (if k = TauCeti.BraidGroup.strand r then -e R Q i
          else if k = TauCeti.BraidGroup.strandSucc r then e R Q i else 0) else 0 := by
  let sr := TauCeti.BraidGroup.transposition r
  have hsr_inv (x : Fin n) : sr (sr x) = x := by
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
      congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ x) (TauCeti.BraidGroup.transposition_mul_self r)
  have hrel := psi_y_sub_mul_e R Q r (sr k) (QuiverHecke.permAct sr i)
  rw [hsr_inv k] at hrel
  have hlhs : e R Q i * (y R Q k * psi R Q r - psi R Q r * y R Q (sr k)) =
      -(psi R Q r * y R Q (sr k) - y R Q k * psi R Q r) * e R Q (QuiverHecke.permAct sr i) := by
    calc e R Q i * (y R Q k * psi R Q r - psi R Q r * y R Q (sr k))
      _ = y R Q k * (e R Q i * psi R Q r) - (e R Q i * psi R Q r) * y R Q (sr k) := by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← y_mul_e R Q k i, mul_assoc]
      _ = y R Q k * psi R Q r * e R Q (QuiverHecke.permAct sr i) -
            psi R Q r * y R Q (sr k) * e R Q (QuiverHecke.permAct sr i) := by
          rw [e_mul_psi R Q r i]; simp only [sr, mul_assoc, ← y_mul_e R Q _]
      _ = _ := by rw [neg_sub, sub_mul]
  rw [hlhs, neg_mul, hrel]
  have hstrand_eq : (QuiverHecke.permAct sr i (TauCeti.BraidGroup.strand r) =
      QuiverHecke.permAct sr i (TauCeti.BraidGroup.strandSucc r)) ↔
      i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r) := by
    simp only [sr, QuiverHecke.permAct_transposition_apply,
      TauCeti.BraidGroup.transposition_apply_strand,
      TauCeti.BraidGroup.transposition_apply_strandSucc, eq_comm]
  rw [if_congr hstrand_eq rfl rfl]
  by_cases hiseq : i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r)
  · simp only [hiseq, ↓reduceIte]
    have hfix : QuiverHecke.permAct sr i = i := by
      dsimp only [sr]; rw [TauCeti.BraidGroup.transposition_eq_swap]
      exact QuiverHecke.permAct_swap_eq_self hiseq
    rw [hfix]
    have hne_str := TauCeti.BraidGroup.strand_ne_strandSucc r
    by_cases hk0 : k = TauCeti.BraidGroup.strand r
    · subst hk0; simp [sr, hne_str.symm]
    · by_cases hk1 : k = TauCeti.BraidGroup.strandSucc r
      · subst hk1; simp [sr, hne_str.symm]
      · have hsr0 : sr k ≠ TauCeti.BraidGroup.strand r := fun h ↦
          hk1 (by simpa [hsr_inv, sr] using congrArg sr h)
        have hsr1 : sr k ≠ TauCeti.BraidGroup.strandSucc r := fun h ↦
          hk0 (by simpa [hsr_inv, sr] using congrArg sr h)
        simp [hk0, hk1, hsr0, hsr1]
  · simp [hiseq]

private lemma e_mul_psi_sq_flip {n : ℕ} (r : Fin (n - 1)) (i : Fin n → I) :
    e R Q i * (psi R Q r * psi R Q r) =
      e R Q i * QuiverHecke.evalPair (y R Q (TauCeti.BraidGroup.strand r))
        (y R Q (TauCeti.BraidGroup.strandSucc r))
        (Q (i (TauCeti.BraidGroup.strand r)) (i (TauCeti.BraidGroup.strandSucc r))) := by
  have hshift : e R Q i * (psi R Q r * psi R Q r) = psi R Q r * psi R Q r * e R Q i := by
    rw [← mul_assoc, e_mul_psi, mul_assoc, e_mul_psi, QuiverHecke.permAct_transposition_self,
      ← mul_assoc]
  rw [hshift, psi_sq_mul_e, (QuiverHecke.commute_evalPair_right (commute_y_e R Q _ i).symm
    (commute_y_e R Q _ i).symm _).symm.eq]

private lemma e_mul_psi_braid_flip {n : ℕ} (r : Fin (n - 2)) (i : Fin n → I) :
    e R Q i * (psi R Q (QuiverHecke.braidRightIdx r) * psi R Q (QuiverHecke.braidLeftIdx r) *
          psi R Q (QuiverHecke.braidRightIdx r) -
        psi R Q (QuiverHecke.braidLeftIdx r) * psi R Q (QuiverHecke.braidRightIdx r) *
          psi R Q (QuiverHecke.braidLeftIdx r)) =
      if i (QuiverHecke.braidStrand0 r) = i (QuiverHecke.braidStrand2 r) then
        e R Q i * QuiverHecke.evalTriple (y R Q (QuiverHecke.braidStrand0 r))
          (y R Q (QuiverHecke.braidStrand1 r)) (y R Q (QuiverHecke.braidStrand2 r))
          (QuiverHecke.braidDiffMatrix Q (i (QuiverHecke.braidStrand0 r))
            (i (QuiverHecke.braidStrand1 r))) else 0 := by
  let r₀ := QuiverHecke.braidLeftIdx r; let r₁ := QuiverHecke.braidRightIdx r
  let i' := QuiverHecke.permAct
    (Equiv.swap (QuiverHecke.braidStrand0 r) (QuiverHecke.braidStrand2 r)) i
  have hact1 : QuiverHecke.permAct (TauCeti.BraidGroup.transposition r₁)
      (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r₀)
        (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r₁) i)) = i' := by
    rw [← QuiverHecke.permAct_mul, ← QuiverHecke.permAct_mul,
      QuiverHecke.transposition_braidRight_braidLeft_braidRight]
  have hact2 : QuiverHecke.permAct (TauCeti.BraidGroup.transposition r₀)
      (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r₁)
        (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r₀) i)) = i' := by
    rw [← QuiverHecke.permAct_mul, ← QuiverHecke.permAct_mul,
      QuiverHecke.transposition_braidLeft_braidRight_braidLeft]
  have hshift3 (a b c : Fin (n - 1)) : e R Q i * (psi R Q a * psi R Q b * psi R Q c) =
      (psi R Q a * psi R Q b * psi R Q c) * e R Q (QuiverHecke.permAct
        (TauCeti.BraidGroup.transposition c) (QuiverHecke.permAct
          (TauCeti.BraidGroup.transposition b)
          (QuiverHecke.permAct (TauCeti.BraidGroup.transposition a) i))) := by
    calc e R Q i * (psi R Q a * psi R Q b * psi R Q c)
      _ = ((e R Q i * psi R Q a) * psi R Q b) * psi R Q c := by simp only [mul_assoc]
      _ = (psi R Q a * (e R Q (QuiverHecke.permAct (TauCeti.BraidGroup.transposition a) i) *
            psi R Q b)) * psi R Q c := by rw [e_mul_psi]; simp only [mul_assoc]
      _ = psi R Q a * psi R Q b * (e R Q (QuiverHecke.permAct (TauCeti.BraidGroup.transposition b)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition a) i)) * psi R Q c) := by
          rw [e_mul_psi]; simp only [mul_assoc]
      _ = _ := by rw [e_mul_psi]; simp only [mul_assoc]
  rw [mul_sub, hshift3 r₁ r₀ r₁, hshift3 r₀ r₁ r₀, hact1, hact2, ← sub_mul, psi_braid_mul_e]
  by_cases hi02 : i (QuiverHecke.braidStrand0 r) = i (QuiverHecke.braidStrand2 r)
  · have hi' : i' = i := QuiverHecke.permAct_swap_eq_self hi02
    simp only [hi', hi02, ↓reduceIte]
    simpa only [hi02] using (QuiverHecke.commute_evalTriple_right (commute_y_e R Q _ i).symm
      (commute_y_e R Q _ i).symm (commute_y_e R Q _ i).symm _).symm.eq
  · have hi'02 : i' (QuiverHecke.braidStrand0 r) ≠ i' (QuiverHecke.braidStrand2 r) := by
      simp only [i', QuiverHecke.permAct_apply, Equiv.swap_inv, Equiv.swap_apply_left,
        Equiv.swap_apply_right]; exact Ne.symm hi02
    simp only [hi'02, hi02, ↓reduceIte]

/-- Diagram-flip `R`-algebra map `QuiverHeckeAlgebra R Q n →ₐ[R] (QuiverHeckeAlgebra R Q n)ᵐᵒᵖ`. -/
def flipHom (n : ℕ) : QuiverHeckeAlgebra R Q n →ₐ[R] (QuiverHeckeAlgebra R Q n)ᵐᵒᵖ :=
  lift (fun i ↦ MulOpposite.op (e R Q i)) (fun k ↦ MulOpposite.op (y R Q k))
    (fun r ↦ MulOpposite.op (psi R Q r)) (MulOpposite.unop_injective (by simp [sum_e]))
    (fun i j ↦ by
      rw [← MulOpposite.op_mul, e_mul_e]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij])
    (fun k i ↦ by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, y_mul_e])
    (fun k l ↦ by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, y_mul_y])
    (fun r i ↦ by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, e_mul_psi])
    (fun r k i ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_mul,
        e_mul_psi_y_flip]; split_ifs <;> simp)
    (fun r i ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, e_mul_psi_sq_flip, MulOpposite.op_mul,
        QuiverHecke.op_evalPair_of_commute (commute_y_y R Q _ _)])
    (fun r t hrt ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, psi_mul_psi_of_distant R Q hrt.symm])
    (fun r i ↦ by
      have hm (a b : Fin (n - 1)) : MulOpposite.op (psi R Q a) * MulOpposite.op (psi R Q b) *
          MulOpposite.op (psi R Q a) = MulOpposite.op (psi R Q a * psi R Q b * psi R Q a) := by
        simp only [MulOpposite.op_mul, mul_assoc]
      rw [hm, hm, ← MulOpposite.op_sub, ← MulOpposite.op_mul, e_mul_psi_braid_flip]
      split_ifs
      · rw [MulOpposite.op_mul, QuiverHecke.op_evalTriple_of_commute
          (commute_y_y R Q _ _) (commute_y_y R Q _ _) (commute_y_y R Q _ _)]
      · simp)

/-- Action of `flipHom R Q n` on a weight idempotent `e R Q i`. -/
@[simp, grind =] lemma flipHom_e {n : ℕ} (i : Fin n → I) :
    flipHom R Q n (e R Q i) = MulOpposite.op (e R Q i) := by simp [flipHom]

/-- Action of `flipHom R Q n` on a dot generator `y R Q k`. -/
@[simp, grind =] lemma flipHom_y {n : ℕ} (k : Fin n) :
    flipHom R Q n (y R Q k) = MulOpposite.op (y R Q k) := by simp [flipHom]

/-- Action of `flipHom R Q n` on a crossing generator `psi R Q r`. -/
@[simp, grind =] lemma flipHom_psi {n : ℕ} (r : Fin (n - 1)) :
    flipHom R Q n (psi R Q r) = MulOpposite.op (psi R Q r) := by simp [flipHom]

/-- Left-inverse composition identity `(opComm (flipHom R Q n)).comp (flipHom R Q n) = id`. -/
lemma opComm_flipHom_comp_flipHom (n : ℕ) :
    (AlgHom.opComm (flipHom R Q n)).comp (flipHom R Q n) = AlgHom.id R (QuiverHeckeAlgebra R Q n) :=
  hom_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Right-inverse composition identity `(flipHom R Q n).comp (opComm (flipHom R Q n)) = id`. -/
lemma flipHom_comp_opComm_flipHom (n : ℕ) :
    (flipHom R Q n).comp (AlgHom.opComm (flipHom R Q n)) =
      AlgHom.id R (QuiverHeckeAlgebra R Q n)ᵐᵒᵖ := by
  ext ⟨x⟩; apply MulOpposite.unop_injective
  exact AlgHom.congr_fun (opComm_flipHom_comp_flipHom R Q n) x

/-- Diagram-flip `R`-algebra anti-involution
`flip R Q n : QuiverHeckeAlgebra R Q n ≃ₐ[R] (QuiverHeckeAlgebra R Q n)ᵐᵒᵖ` fixing `e`, `y`, and
`psi`. -/
def flip (n : ℕ) : QuiverHeckeAlgebra R Q n ≃ₐ[R] (QuiverHeckeAlgebra R Q n)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (flipHom R Q n) (AlgHom.opComm (flipHom R Q n))
    (flipHom_comp_opComm_flipHom R Q n) (opComm_flipHom_comp_flipHom R Q n)

section FlipAPI

/-- Definitional unfolding of `flip R Q n` via `AlgEquiv.ofAlgHom`. -/
lemma flip_def (n : ℕ) : flip R Q n = AlgEquiv.ofAlgHom (flipHom R Q n)
    (AlgHom.opComm (flipHom R Q n)) (flipHom_comp_opComm_flipHom R Q n)
    (opComm_flipHom_comp_flipHom R Q n) := (rfl)

/-- `QuiverHeckeAlgebra.flip` fixes every weight idempotent `e R Q i`. -/
@[simp, grind =] theorem flip_e {n : ℕ} (i : Fin n → I) :
    flip R Q n (e R Q i) = MulOpposite.op (e R Q i) := flipHom_e R Q i

/-- `QuiverHeckeAlgebra.flip` fixes every polynomial dot generator `y R Q k`. -/
@[simp, grind =] theorem flip_y {n : ℕ} (k : Fin n) :
    flip R Q n (y R Q k) = MulOpposite.op (y R Q k) := flipHom_y R Q k

/-- `QuiverHeckeAlgebra.flip` fixes every crossing generator `psi R Q r`. -/
@[simp, grind =] theorem flip_psi {n : ℕ} (r : Fin (n - 1)) :
    flip R Q n (psi R Q r) = MulOpposite.op (psi R Q r) := flipHom_psi R Q r

/-- Inverse evaluation formula `(flip R Q n).symm (op x) = unop (flip R Q n x)`. -/
@[simp, grind =] lemma flip_symm_apply {n : ℕ} (x : QuiverHeckeAlgebra R Q n) :
    (flip R Q n).symm (MulOpposite.op x) = MulOpposite.unop (flip R Q n x) := (rfl)

/-- Uniqueness of the diagram-flip anti-involution on `QuiverHeckeAlgebra R Q n`. -/
theorem flip_unique {n : ℕ} (τ : QuiverHeckeAlgebra R Q n →ₐ[R] (QuiverHeckeAlgebra R Q n)ᵐᵒᵖ)
    (he : ∀ i : Fin n → I, τ (e R Q i) = MulOpposite.op (e R Q i))
    (hy : ∀ k : Fin n, τ (y R Q k) = MulOpposite.op (y R Q k))
    (hpsi : ∀ r : Fin (n - 1), τ (psi R Q r) = MulOpposite.op (psi R Q r)) :
    τ = (flip R Q n).toAlgHom :=
  hom_ext (fun i ↦ (he i).trans (flip_e R Q i).symm)
    (fun k ↦ (hy k).trans (flip_y R Q k).symm)
    (fun r ↦ (hpsi r).trans (flip_psi R Q r).symm)

/-- Involutivity of `QuiverHeckeAlgebra.flip`. -/
@[simp, grind =] theorem unop_flip_op_flip {n : ℕ} (x : QuiverHeckeAlgebra R Q n) :
    MulOpposite.unop (flip R Q n (MulOpposite.unop (flip R Q n x))) = x :=
  (flip R Q n).symm_apply_apply x

end FlipAPI

end Flip

end BlockAndFlip

section SingleVertexNilHecke

open CoxeterSystem TauCeti

variable (R I : Type*) [CommRing R] [Fintype I] [DecidableEq I] [Unique I]
private lemma singleVertex_e_eq_one {n : ℕ} (i : Fin n → I) :
    e R (0 : Matrix I I (MvPolynomial (Fin 2) R)) i = 1 := by
  have hsum := sum_e R (0 : Matrix I I (MvPolynomial (Fin 2) R)) n
  rwa [Finset.sum_eq_single i (fun j _ hji ↦ absurd (Subsingleton.elim j i) hji)
    (fun hni ↦ absurd (Finset.mem_univ i) hni)] at hsum

private lemma singleVertex_psi_sq {n : ℕ} (r : Fin (n - 1)) :
    psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r *
      psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r = 0 := by
  have h := psi_sq_mul_e R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r (fun _ ↦ default)
  rwa [singleVertex_e_eq_one R I, mul_one, Matrix.zero_apply, map_zero, zero_mul] at h

private lemma singleVertex_psi_braid_adj {n : ℕ} {r s : Fin (n - 1)}
    (h : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r) :
    psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r *
        psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) s *
        psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r =
      psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) s *
        psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r *
        psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) s := by
  have hb (u : Fin (n - 2)) :
      psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) (QuiverHecke.braidRightIdx u) *
          psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) (QuiverHecke.braidLeftIdx u) *
          psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) (QuiverHecke.braidRightIdx u) =
        psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) (QuiverHecke.braidLeftIdx u) *
          psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) (QuiverHecke.braidRightIdx u) *
          psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) (QuiverHecke.braidLeftIdx u) := by
    have hrel := psi_braid_mul_e R (0 : Matrix I I (MvPolynomial (Fin 2) R)) u (fun _ ↦ default)
    rw [singleVertex_e_eq_one R I, mul_one, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      QuiverHecke.braidDiffMatrix_apply, Matrix.zero_apply, map_zero, map_zero, zero_mul] at hrel
    exact sub_eq_zero.mp hrel
  rcases h with hrs | hsr
  · let u : Fin (n - 2) := ⟨r.1, by have := s.isLt; omega⟩
    have hr : r = QuiverHecke.braidLeftIdx u := Fin.ext rfl
    have hs : s = QuiverHecke.braidRightIdx u := Fin.ext hrs.symm
    rw [hr, hs]; exact (hb u).symm
  · let u : Fin (n - 2) := ⟨s.1, by have := r.isLt; omega⟩
    have hs : s = QuiverHecke.braidLeftIdx u := Fin.ext rfl
    have hr : r = QuiverHecke.braidRightIdx u := Fin.ext hsr.symm
    rw [hr, hs]; exact hb u

private lemma singleVertex_psi_braidWord {n : ℕ} (r s : Fin (n - 1)) :
    ((braidWord (CoxeterMatrix.A (n - 1)) r s).map
        (psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)))).prod =
      ((braidWord (CoxeterMatrix.A (n - 1)) s r).map
        (psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)))).prod := by
  by_cases hrs : r = s
  · subst hrs; rfl
  · by_cases hadj : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r
    · rw [braidWord, coxeterMatrixA_eq_three hadj, braidWord, coxeterMatrixA_eq_three hadj.symm,
        prod_map_alternatingWord_three, prod_map_alternatingWord_three]
      exact singleVertex_psi_braid_adj R I hadj.symm
    · have hdist : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r := by
        have hne : (r : ℕ) ≠ s := fun h ↦ hrs (Fin.ext h)
        omega
      rw [braidWord, coxeterMatrixA_eq_two hdist, braidWord, coxeterMatrixA_eq_two hdist.symm,
        prod_map_alternatingWord_two, prod_map_alternatingWord_two]
      exact psi_mul_psi_of_distant R (0 : Matrix I I (MvPolynomial (Fin 2) R)) hdist

private noncomputable def nilHeckeToSingleVertexHom (n : ℕ) :
    NilHeckeAlgebra R n →ₐ[R] QuiverHeckeAlgebra R (0 : Matrix I I (MvPolynomial (Fin 2) R)) n :=
  NilHeckeAlgebra.lift
    (fun k ↦ -y R (0 : Matrix I I (MvPolynomial (Fin 2) R)) k)
    (fun r ↦ psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r)
    (fun k l ↦ by rw [neg_mul_neg, neg_mul_neg, y_mul_y])
    (fun r ↦ singleVertex_psi_sq R I r)
    (fun r s ↦ singleVertex_psi_braidWord R I r s)
    (fun r ↦ by
      have h := psi_y_sub_mul_e R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r
        (TauCeti.BraidGroup.strand r) (fun _ ↦ default)
      rw [singleVertex_e_eq_one R I, mul_one, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        TauCeti.BraidGroup.transposition_apply_strand] at h
      have hneg := congrArg Neg.neg h
      rw [neg_sub, neg_neg] at hneg
      rw [mul_neg, neg_mul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
      exact hneg)
    (fun r ↦ by
      have h := psi_y_sub_mul_e R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r
        (TauCeti.BraidGroup.strandSucc r) (fun _ ↦ default)
      rw [singleVertex_e_eq_one R I, mul_one, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc.symm (TauCeti.BraidGroup.strand_ne_strandSucc r),
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        TauCeti.BraidGroup.transposition_apply_strandSucc] at h
      rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
      exact h)
    (fun r k hk₁ hk₂ ↦ by
      have h := psi_y_sub_mul_e R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r k (fun _ ↦ default)
      have hfix : TauCeti.BraidGroup.transposition r k = k := by
        rw [TauCeti.BraidGroup.transposition_eq_swap]
        exact Equiv.swap_apply_of_ne_of_ne hk₁ hk₂
      rw [singleVertex_e_eq_one R I, mul_one, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hk₁,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hk₂, hfix] at h
      rw [mul_neg, neg_mul, sub_eq_zero.mp h])

private noncomputable def singleVertexToNilHeckeHom (n : ℕ) :
    QuiverHeckeAlgebra R (0 : Matrix I I (MvPolynomial (Fin 2) R)) n →ₐ[R] NilHeckeAlgebra R n :=
  lift (fun _ ↦ 1) (fun k ↦ -NilHeckeAlgebra.x R k) (fun r ↦ NilHeckeAlgebra.t R r)
    (by simp)
    (fun i j ↦ by simp [Subsingleton.elim i j])
    (fun _ _ ↦ by simp)
    (fun k l ↦ by rw [neg_mul_neg, neg_mul_neg, NilHeckeAlgebra.x_mul_x])
    (fun _ _ ↦ by simp)
    (fun r k i ↦ by
      have hi : i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r) :=
        Subsingleton.elim _ _
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hi hc, mul_one]
      by_cases hk₁ : k = TauCeti.BraidGroup.strand r
      · subst hk₁
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
          TauCeti.BraidGroup.transposition_apply_strand, mul_neg, neg_mul,
          sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub]
        exact congrArg Neg.neg (NilHeckeAlgebra.t_mul_x_strand_sub (R := R) r)
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hk₁]
        by_cases hk₂ : k = TauCeti.BraidGroup.strandSucc r
        · subst hk₂
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
            TauCeti.BraidGroup.transposition_apply_strandSucc, mul_neg, neg_mul,
            sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
          exact NilHeckeAlgebra.x_strand_mul_t_sub (R := R) r
        · have hfix : TauCeti.BraidGroup.transposition r k = k := by
            rw [TauCeti.BraidGroup.transposition_eq_swap]
            exact Equiv.swap_apply_of_ne_of_ne hk₁ hk₂
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hk₂, hfix, mul_neg, neg_mul, sub_neg_eq_add,
            NilHeckeAlgebra.t_mul_x_of_ne r hk₁ hk₂, neg_add_cancel])
    (fun r _ ↦ by simp)
    (fun _ _ hrt ↦ NilHeckeAlgebra.t_comm hrt)
    (fun r i ↦ by
      have hi : i (QuiverHecke.braidStrand0 r) = i (QuiverHecke.braidStrand2 r) :=
        Subsingleton.elim _ _
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hi hc, mul_one, QuiverHecke.braidDiffMatrix_apply,
        Matrix.zero_apply, map_zero, map_zero, zero_mul, sub_eq_zero]
      exact NilHeckeAlgebra.t_braid (Or.inr (by simp)))

/-- Single-vertex `R`-algebra isomorphism `NilHeckeAlgebra R n ≃ₐ[R] QuiverHeckeAlgebra R 0 n`
under `[Unique I]`, matching `x_k ↔ -y_k` and `t_r ↔ ψ_r`. -/
noncomputable def nilHeckeAlgEquiv (n : ℕ) :
    NilHeckeAlgebra R n ≃ₐ[R] QuiverHeckeAlgebra R (0 : Matrix I I (MvPolynomial (Fin 2) R)) n :=
  AlgEquiv.ofAlgHom (nilHeckeToSingleVertexHom R I n) (singleVertexToNilHeckeHom R I n)
    (hom_ext
      (fun i ↦ by
        simp [singleVertexToNilHeckeHom, singleVertex_e_eq_one R I i])
      (fun k ↦ by simp [nilHeckeToSingleVertexHom, singleVertexToNilHeckeHom])
      (fun r ↦ by simp [nilHeckeToSingleVertexHom, singleVertexToNilHeckeHom]))
    (NilHeckeAlgebra.hom_ext
      (fun k ↦ by simp [nilHeckeToSingleVertexHom, singleVertexToNilHeckeHom])
      (fun r ↦ by simp [nilHeckeToSingleVertexHom, singleVertexToNilHeckeHom]))

/-- `nilHeckeAlgEquiv R I n` sends each nil-Hecke dot generator `x R k` to `-y R 0 k`. -/
@[simp, grind =] theorem nilHeckeAlgEquiv_x {n : ℕ} (k : Fin n) :
    nilHeckeAlgEquiv R I n (NilHeckeAlgebra.x R k) =
      -y R (0 : Matrix I I (MvPolynomial (Fin 2) R)) k := by
  simp [nilHeckeAlgEquiv, nilHeckeToSingleVertexHom]

/-- `nilHeckeAlgEquiv R I n` sends each nil-Hecke crossing generator `t R r` to `psi R 0 r`. -/
@[simp, grind =] theorem nilHeckeAlgEquiv_t {n : ℕ} (r : Fin (n - 1)) :
    nilHeckeAlgEquiv R I n (NilHeckeAlgebra.t R r) =
      psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r := by
  simp [nilHeckeAlgEquiv, nilHeckeToSingleVertexHom]

/-- The inverse `(nilHeckeAlgEquiv R I n).symm` sends every single-vertex idempotent `e R 0 i`
to `1`. -/
@[simp, grind =] theorem nilHeckeAlgEquiv_symm_e {n : ℕ} (i : Fin n → I) :
    (nilHeckeAlgEquiv R I n).symm (e R (0 : Matrix I I (MvPolynomial (Fin 2) R)) i) = 1 := by
  simp [nilHeckeAlgEquiv, singleVertexToNilHeckeHom]

/-- The inverse `(nilHeckeAlgEquiv R I n).symm` sends each dot generator `y R 0 k` to
`-NilHeckeAlgebra.x R k`. -/
@[simp, grind =] theorem nilHeckeAlgEquiv_symm_y {n : ℕ} (k : Fin n) :
    (nilHeckeAlgEquiv R I n).symm (y R (0 : Matrix I I (MvPolynomial (Fin 2) R)) k) =
      -NilHeckeAlgebra.x R k := by
  simp [nilHeckeAlgEquiv, singleVertexToNilHeckeHom]

/-- The inverse `(nilHeckeAlgEquiv R I n).symm` sends each crossing generator `psi R 0 r` to
`NilHeckeAlgebra.t R r`. -/
@[simp, grind =] theorem nilHeckeAlgEquiv_symm_psi {n : ℕ} (r : Fin (n - 1)) :
    (nilHeckeAlgEquiv R I n).symm (psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r) =
      NilHeckeAlgebra.t R r := by
  simp [nilHeckeAlgEquiv, singleVertexToNilHeckeHom]

/-- Over `[Nontrivial R]` and `[Unique I]`, the single-vertex quiver Hecke algebra
`QuiverHeckeAlgebra R 0 n` is nontrivial for every `n : ℕ`. -/
theorem nontrivial_singleVertex [Nontrivial R] (n : ℕ) :
    Nontrivial (QuiverHeckeAlgebra R (0 : Matrix I I (MvPolynomial (Fin 2) R)) n) := by
  refine ⟨⟨1, 0, fun h ↦ one_ne_zero (α := MvPolynomial (Fin n) R) ?_⟩⟩
  have h' := congrArg
    (fun x ↦ NilHeckeAlgebra.polyRep R n ((nilHeckeAlgEquiv R I n).symm x) 1) h
  simp at h'

/-- Over `[Nontrivial R]` and `[Unique I]`, every crossing generator `psi R 0 r` is nonzero in
`QuiverHeckeAlgebra R 0 n`. -/
theorem psi_singleVertex_ne_zero [Nontrivial R] {n : ℕ} (r : Fin (n - 1)) :
    psi R (0 : Matrix I I (MvPolynomial (Fin 2) R)) r ≠ 0 := by
  rw [← nilHeckeAlgEquiv_t R I r]
  exact fun h ↦ NilHeckeAlgebra.t_ne_zero r
    ((nilHeckeAlgEquiv R I n).injective (h.trans (map_zero _).symm))

end SingleVertexNilHecke

end QuiverHeckeAlgebra

end PaperLib

end
