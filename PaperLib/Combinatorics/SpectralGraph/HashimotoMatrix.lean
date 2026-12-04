module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Units
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hashimoto Non-Backtracking Matrix, Bass's Determinant Identity, and Cycle Counting

This module develops the combinatorics and linear algebra of the Hashimoto (non-backtracking)
edge adjacency matrix of a finite simple graph `G`:

1. **Dart adjacency, dart involution, and Hashimoto non-backtracking matrices**:
   `SimpleGraph.dartAdjMatrix`, `SimpleGraph.dartInvMatrix`, `SimpleGraph.hashimotoMatrix`, and
   the Hadamard identity `SimpleGraph.dartInvMatrix_eq_hadamard`.
2. **Bass's determinant identity**:
   the polynomial/ring identity `SimpleGraph.bass_det_identity`, its unit specialization
   `SimpleGraph.bass_det_identity_of_isUnit`, and the division-free specialization
   `SimpleGraph.bass_det_identity_of_card_le` when `Fintype.card V ≤ #G.edgeFinset`.
3. **Closed non-backtracking (reduced) dart cycles, primitivity, and Möbius inversion**:
   `SimpleGraph.ClosedReducedDartWalk`, `SimpleGraph.ClosedReducedDartWalk.IsPrimitive`,
   `SimpleGraph.PrimitiveReducedDartWalk`, cyclic equivalence classes
   `SimpleGraph.PrimeReducedCycleClass`, the trace formula
   `SimpleGraph.trace_hashimotoMatrix_pow_eq_card`, the divisor-sum decomposition
   `SimpleGraph.trace_hashimotoMatrix_pow_eq_sum_divisors`, and Möbius inversion
   `SimpleGraph.mul_primeReducedCycleCount_eq_sum_moebius`.

## Main declarations

- `SimpleGraph.dartAdjMatrix`, `SimpleGraph.dartInvMatrix`, `SimpleGraph.hashimotoMatrix`,
  `SimpleGraph.dartInvMatrix_eq_hadamard`: dart transition matrices and Hadamard identity.
- `SimpleGraph.bass_det_identity`, `SimpleGraph.bass_det_identity_of_isUnit`,
  `SimpleGraph.bass_det_identity_of_card_le`: Bass's determinant identity over commutative rings.
- `SimpleGraph.ClosedReducedDartWalk`, `SimpleGraph.ClosedReducedDartWalk.IsPrimitive`,
  `SimpleGraph.PrimitiveReducedDartWalk`, `SimpleGraph.PrimeReducedCycleClass`,
  `SimpleGraph.primeReducedCycleCount`: closed reduced dart cycles and primitive cycle classes.
- `SimpleGraph.trace_hashimotoMatrix_pow_eq_card`,
  `SimpleGraph.trace_hashimotoMatrix_pow_eq_sum_divisors`,
  `SimpleGraph.mul_primeReducedCycleCount_eq_sum_moebius`: trace and Möbius inversion formulas.
-/

@[expose] public section

open scoped Matrix Finset Polynomial

namespace SimpleGraph

/-! ### 1. Dart Adjacency, Dart Involution, and Hashimoto Matrices -/

section HashimotoMatrices

variable {V : Type*} (G : SimpleGraph V) [DecidableEq V]

/-- The dart adjacency matrix `B` on `G.Dart`, with `(e, f)` entry `1` if `e.snd = f.fst` and `0`
otherwise. -/
def dartAdjMatrix (R : Type*) [Zero R] [One R] : Matrix G.Dart G.Dart R :=
  Matrix.of fun e f ↦ if e.snd = f.fst then 1 else 0

/-- Definitional equation for `SimpleGraph.dartAdjMatrix`. -/
theorem dartAdjMatrix_def (R : Type*) [Zero R] [One R] :
    G.dartAdjMatrix R = Matrix.of fun e f ↦ if e.snd = f.fst then 1 else 0 := rfl

/-- Entrywise formula for `SimpleGraph.dartAdjMatrix`. -/
@[simp, grind =]
theorem dartAdjMatrix_apply (R : Type*) [Zero R] [One R] (e f : G.Dart) :
    G.dartAdjMatrix R e f = if e.snd = f.fst then 1 else 0 := rfl

/-- The dart involution (reversal) matrix `J₀` on `G.Dart`, with `(e, f)` entry `1` if
`f = e.symm` and `0` otherwise. -/
def dartInvMatrix (R : Type*) [Zero R] [One R] : Matrix G.Dart G.Dart R :=
  Matrix.of fun e f ↦ if f = e.symm then 1 else 0

/-- Definitional equation for `SimpleGraph.dartInvMatrix`. -/
theorem dartInvMatrix_def (R : Type*) [Zero R] [One R] :
    G.dartInvMatrix R = Matrix.of fun e f ↦ if f = e.symm then 1 else 0 := rfl

/-- Entrywise formula for `SimpleGraph.dartInvMatrix`. -/
@[simp, grind =]
theorem dartInvMatrix_apply (R : Type*) [Zero R] [One R] (e f : G.Dart) :
    G.dartInvMatrix R e f = if f = e.symm then 1 else 0 := rfl

/-- The Hashimoto (non-backtracking) edge adjacency matrix `T = B - J₀` on `G.Dart`. -/
def hashimotoMatrix (R : Type*) [Ring R] : Matrix G.Dart G.Dart R :=
  G.dartAdjMatrix R - G.dartInvMatrix R

/-- Definitional equation for `SimpleGraph.hashimotoMatrix`. -/
theorem hashimotoMatrix_def (R : Type*) [Ring R] :
    G.hashimotoMatrix R = G.dartAdjMatrix R - G.dartInvMatrix R := rfl

/-- Entrywise formula for `SimpleGraph.hashimotoMatrix`: `(e, f)` entry is `1` iff `e.snd = f.fst`
and `f ≠ e.symm`, and `0` otherwise. -/
@[simp, grind =]
theorem hashimotoMatrix_apply (R : Type*) [Ring R] (e f : G.Dart) :
    G.hashimotoMatrix R e f = if e.snd = f.fst ∧ f ≠ e.symm then 1 else 0 := by
  simp only [hashimotoMatrix, Matrix.sub_apply, dartAdjMatrix_apply, dartInvMatrix_apply]
  by_cases hfe : f = e.symm
  · subst hfe; simp
  · simp [hfe]

/-- Hadamard product identity `J₀ = B ⊙ Bᵀ` expressing the dart involution matrix as the
Hadamard product of the dart adjacency matrix and its transpose. -/
theorem dartInvMatrix_eq_hadamard (R : Type*) [MulZeroOneClass R] :
    G.dartInvMatrix R = (G.dartAdjMatrix R).hadamard (G.dartAdjMatrix R)ᵀ := by
  ext e f
  simp only [dartInvMatrix_apply, Matrix.hadamard_apply, Matrix.transpose_apply,
    dartAdjMatrix_apply]
  have hiff : f = e.symm ↔ e.snd = f.fst ∧ f.snd = e.fst := by
    rw [Dart.ext_iff, Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
  by_cases h : f = e.symm
  · subst h; simp
  · simp only [h, ↓reduceIte]
    by_cases h1 : e.snd = f.fst
    · simp [h1, show f.snd ≠ e.fst from fun h2 ↦ h (hiff.mpr ⟨h1, h2⟩)]
    · simp [h1]

/-- The dart involution matrix `J₀` is symmetric. -/
theorem isSymm_dartInvMatrix (R : Type*) [Zero R] [One R] : (G.dartInvMatrix R).IsSymm := by
  ext e f; simp only [Matrix.transpose_apply, dartInvMatrix_apply]
  have hiff : e = f.symm ↔ f = e.symm := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  by_cases h : f = e.symm <;> simp [hiff, h]

/-- The dart involution matrix `J₀` squares to the identity matrix on finite graphs. -/
theorem dartInvMatrix_sq [Fintype V] [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    G.dartInvMatrix R * G.dartInvMatrix R = 1 := by
  ext e f; simp only [Matrix.mul_apply, dartInvMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single e.symm]
  · simp [eq_comm]
  · intro g _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Ring homomorphisms commute with `SimpleGraph.dartAdjMatrix`. -/
theorem RingHom.map_dartAdjMatrix {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) : (G.dartAdjMatrix R).map φ = G.dartAdjMatrix S := by
  ext e f; simp [dartAdjMatrix_apply, apply_ite φ]

/-- Ring homomorphisms commute with `SimpleGraph.dartInvMatrix`. -/
theorem RingHom.map_dartInvMatrix {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) : (G.dartInvMatrix R).map φ = G.dartInvMatrix S := by
  ext e f; simp [dartInvMatrix_apply, apply_ite φ]

/-- Ring homomorphisms commute with `SimpleGraph.hashimotoMatrix`. -/
theorem RingHom.map_hashimotoMatrix {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) :
    (G.hashimotoMatrix R).map φ = G.hashimotoMatrix S := by
  ext e f; simp [hashimotoMatrix_apply, apply_ite φ]

end HashimotoMatrices

/-! ### 2. Bass's Determinant Identity -/

section BassDeterminant

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private def dartInMatrix (R : Type*) [Zero R] [One R] : Matrix V G.Dart R :=
  Matrix.of fun v e ↦ if e.fst = v then 1 else 0

private def dartOutMatrix (R : Type*) [Zero R] [One R] : Matrix V G.Dart R :=
  Matrix.of fun v e ↦ if e.snd = v then 1 else 0

omit [DecidableRel G.Adj] in
private lemma dartOutMatrix_transpose_mul_dartInMatrix (R : Type*) [Semiring R] :
    (dartOutMatrix G R)ᵀ * dartInMatrix G R = G.dartAdjMatrix R := by
  ext e f; simp only [Matrix.mul_apply, Matrix.transpose_apply, dartOutMatrix, dartInMatrix,
    Matrix.of_apply, dartAdjMatrix_apply]
  rw [Finset.sum_eq_single e.snd]
  · simp [eq_comm]
  · intro v _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma dartInMatrix_mul_dartOutMatrix_transpose (R : Type*) [Semiring R] :
    dartInMatrix G R * (dartOutMatrix G R)ᵀ = G.adjMatrix R := by
  ext v w; simp only [Matrix.mul_apply, Matrix.transpose_apply, dartInMatrix, dartOutMatrix,
    Matrix.of_apply, adjMatrix_apply, mul_ite, mul_one, mul_zero]
  by_cases hadj : G.Adj v w
  · simp only [hadj, ↓reduceIte]; let d₀ : G.Dart := ⟨(v, w), hadj⟩
    rw [Finset.sum_eq_single d₀]
    · simp [d₀]
    · intro d _ hd
      have hne : ¬ (d.fst = v ∧ d.snd = w) := fun ⟨h1, h2⟩ ↦ hd (Dart.ext _ _ (Prod.ext h1 h2))
      by_cases h1 : d.fst = v
      · simp [show d.snd ≠ w from fun h2 ↦ hne ⟨h1, h2⟩]
      · simp [h1]
    · intro hmem; exact absurd (Finset.mem_univ d₀) hmem
  · simp only [hadj, ↓reduceIte]; refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases h1 : d.fst = v
    · simp [show d.snd ≠ w from fun h2 ↦ hadj (h1 ▸ h2 ▸ d.adj)]
    · simp [h1]

private lemma dartInMatrix_mul_dartInMatrix_transpose (R : Type*) [Semiring R] :
    dartInMatrix G R * (dartInMatrix G R)ᵀ = Matrix.diagonal (fun v ↦ (G.degree v : R)) := by
  ext v w; simp only [Matrix.mul_apply, Matrix.transpose_apply, dartInMatrix, Matrix.of_apply,
    Matrix.diagonal_apply, mul_ite, mul_one, mul_zero]
  by_cases hvw : v = w
  · subst hvw; simp only [↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; rw [← G.card_neighborSet_eq_degree]
    refine Finset.card_bij
      (fun d hd ↦ (⟨d.snd, (Finset.mem_filter.mp hd).2 ▸ d.adj⟩ : G.neighborSet v))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun d₁ hd₁ d₂ hd₂ hsnd ↦ by
        rw [Finset.mem_filter] at hd₁ hd₂
        exact Dart.ext _ _ (Prod.ext (hd₁.2.trans hd₂.2.symm) (congrArg Subtype.val hsnd)))
      (fun u _ ↦ ⟨⟨(v, u.1), u.2⟩, by simp, Subtype.ext rfl⟩)
  · simp only [hvw, ↓reduceIte]; refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases h1 : d.fst = v
    · simp [show d.fst ≠ w from fun h2 ↦ hvw (h1.symm.trans h2)]
    · simp [h1]

private lemma dartInMatrix_mul_dartInvMatrix (R : Type*) [Semiring R] :
    dartInMatrix G R * G.dartInvMatrix R = dartOutMatrix G R := by
  ext v e; simp only [Matrix.mul_apply, dartInMatrix, dartInvMatrix_apply, dartOutMatrix,
    Matrix.of_apply]
  rw [Finset.sum_eq_single e.symm]
  · simp [Dart.symm_symm]
  · intro d _ hne; simp [show e ≠ d.symm from fun h ↦ hne (by subst h; simp)]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma dartOutMatrix_mul_dartOutMatrix_transpose (R : Type*) [Semiring R] :
    dartOutMatrix G R * (dartOutMatrix G R)ᵀ = Matrix.diagonal (fun v ↦ (G.degree v : R)) := by
  have htr : (dartInMatrix G R * G.dartInvMatrix R)ᵀ =
      (G.dartInvMatrix R)ᵀ * (dartInMatrix G R)ᵀ := by
    ext e v; simp only [Matrix.transpose_apply, Matrix.mul_apply, dartInMatrix, dartInvMatrix_apply,
      Matrix.of_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h1 : d.fst = v <;> by_cases h2 : d = e.symm <;> simp [h1, h2]
  calc
    dartOutMatrix G R * (dartOutMatrix G R)ᵀ
        = (dartInMatrix G R * G.dartInvMatrix R) * (dartInMatrix G R * G.dartInvMatrix R)ᵀ := by
          rw [dartInMatrix_mul_dartInvMatrix]
    _ = dartInMatrix G R * (G.dartInvMatrix R * (G.dartInvMatrix R)ᵀ) * (dartInMatrix G R)ᵀ := by
          rw [htr]; simp [Matrix.mul_assoc]
    _ = dartInMatrix G R * (dartInMatrix G R)ᵀ := by
          rw [(G.isSymm_dartInvMatrix R).eq, G.dartInvMatrix_sq R, Matrix.mul_one]
    _ = Matrix.diagonal (fun v ↦ (G.degree v : R)) := dartInMatrix_mul_dartInMatrix_transpose G R

omit [DecidableEq V] in
private lemma exists_edge_pair (e : G.edgeFinset) :
    ∃ p : V × V, p.1 ≠ p.2 ∧ G.Adj p.1 p.2 ∧ s(p.1, p.2) = e := by
  induction e using Subtype.rec with
  | mk s hs =>
    induction s using Sym2.ind with
    | _ a b => rw [mem_edgeFinset, mem_edgeSet] at hs; exact ⟨(a, b), hs.ne, hs, rfl⟩

private noncomputable def edgeSumEquivDart : G.edgeFinset ⊕ G.edgeFinset ≃ G.Dart where
  toFun
    | Sum.inl e => ⟨Classical.choose (exists_edge_pair G e),
        (Classical.choose_spec (exists_edge_pair G e)).2.1⟩
    | Sum.inr e => (⟨Classical.choose (exists_edge_pair G e),
        (Classical.choose_spec (exists_edge_pair G e)).2.1⟩ : G.Dart).symm
  invFun d :=
    let e : G.edgeFinset := ⟨d.edge, G.mem_edgeFinset.mpr d.edge_mem⟩
    if d.toProd = Classical.choose (exists_edge_pair G e) then Sum.inl e else Sum.inr e
  left_inv x := by
    have hchoose_eq : ∀ {e₁ e₂ : G.edgeFinset}, e₁ = e₂ →
        Classical.choose (exists_edge_pair G e₁) = Classical.choose (exists_edge_pair G e₂) := by
      rintro e₁ _ rfl; rfl
    cases x with
    | inl e =>
      have hp := Classical.choose_spec (exists_edge_pair G e)
      have hesub : (⟨(⟨Classical.choose (exists_edge_pair G e), hp.2.1⟩ : G.Dart).edge,
          G.mem_edgeFinset.mpr
            (⟨Classical.choose (exists_edge_pair G e), hp.2.1⟩ : G.Dart).edge_mem⟩ :
          G.edgeFinset) = e := Subtype.ext hp.2.2
      dsimp only
      split_ifs with h
      · exact congrArg Sum.inl hesub
      · exact False.elim (h (hchoose_eq hesub.symm))
    | inr e =>
      have hp := Classical.choose_spec (exists_edge_pair G e)
      set d₀ : G.Dart := ⟨Classical.choose (exists_edge_pair G e), hp.2.1⟩
      have hesub : (⟨d₀.symm.edge, G.mem_edgeFinset.mpr d₀.symm.edge_mem⟩ : G.edgeFinset) = e :=
        Subtype.ext ((Dart.edge_symm d₀).trans hp.2.2)
      have hne : d₀.symm.toProd ≠ Classical.choose (exists_edge_pair G e) :=
        fun h ↦ hp.1 (congrArg Prod.fst h).symm
      dsimp only [d₀]
      split_ifs with h
      · exact False.elim (hne (h.trans (hchoose_eq hesub)))
      · exact congrArg Sum.inr hesub
  right_inv d := by
    dsimp only; set e : G.edgeFinset := ⟨d.edge, G.mem_edgeFinset.mpr d.edge_mem⟩
    have hp := Classical.choose_spec (exists_edge_pair G e)
    by_cases h : d.toProd = Classical.choose (exists_edge_pair G e)
    · simp only [h, ↓reduceIte]; exact Dart.ext _ _ h.symm
    · simp only [h, ↓reduceIte]
      have hedge : s(d.fst, d.snd) =
          s((Classical.choose (exists_edge_pair G e)).1,
            (Classical.choose (exists_edge_pair G e)).2) := hp.2.2.symm
      rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (Prod.ext h1 h2) h
      · apply Dart.ext; ext <;> simp [h1, h2]

private lemma det_one_add_smul_dartInvMatrix {R : Type*} [CommRing R] (u : R) :
    (1 + u • G.dartInvMatrix R).det = (1 - u ^ 2) ^ #G.edgeFinset := by
  let φ := edgeSumEquivDart G
  have hdet_re :
      (Matrix.reindex φ.symm φ.symm
        ((1 : Matrix G.Dart G.Dart R) + u • G.dartInvMatrix R)).det =
        (1 + u • G.dartInvMatrix R).det :=
    Matrix.det_reindex_self φ.symm ((1 : Matrix G.Dart G.Dart R) + u • G.dartInvMatrix R)
  rw [← hdet_re]
  have hre : Matrix.reindex φ.symm φ.symm (1 + u • G.dartInvMatrix R) =
      Matrix.fromBlocks (1 : Matrix G.edgeFinset G.edgeFinset R)
        (u • (1 : Matrix G.edgeFinset G.edgeFinset R))
        (u • (1 : Matrix G.edgeFinset G.edgeFinset R))
        (1 : Matrix G.edgeFinset G.edgeFinset R) := by
    have hφ_symm_inl : ∀ e : G.edgeFinset, (φ (Sum.inl e)).symm = φ (Sum.inr e) := fun _ ↦
      Dart.ext _ _ rfl
    have hφ_symm_inr : ∀ e : G.edgeFinset, (φ (Sum.inr e)).symm = φ (Sum.inl e) := fun _ ↦
      Dart.ext _ _ (Prod.swap_swap _)
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, dartInvMatrix_apply, smul_eq_mul]
    cases i with
    | inl e₁ => cases j with
      | inl e₂ =>
        simp only [hφ_symm_inl, φ.injective.eq_iff]
        by_cases he : e₁ = e₂ <;> simp [he]
      | inr e₂ =>
        simp only [hφ_symm_inl, φ.injective.eq_iff]
        by_cases he : e₁ = e₂ <;> simp [he, eq_comm]
    | inr e₁ => cases j with
      | inl e₂ =>
        simp only [hφ_symm_inr, φ.injective.eq_iff]
        by_cases he : e₁ = e₂ <;> simp [he, eq_comm]
      | inr e₂ =>
        simp only [hφ_symm_inr, φ.injective.eq_iff]
        by_cases he : e₁ = e₂ <;> simp [he]
  rw [hre, Matrix.det_fromBlocks_one₁₁]
  have hsub : (1 : Matrix G.edgeFinset G.edgeFinset R) -
      (u • (1 : Matrix G.edgeFinset G.edgeFinset R)) * (u • 1) =
      (1 - u ^ 2) • (1 : Matrix G.edgeFinset G.edgeFinset R) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j <;> simp [hij, sq]
  rw [hsub, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_coe]

private lemma bass_det_identity_of_isUnit_aux {R : Type*} [CommRing R] {u : R}
    (hu : IsUnit (1 - u ^ 2)) :
    (1 - u ^ 2) ^ Fintype.card V * Matrix.det (1 - u • G.hashimotoMatrix R) =
      (1 - u ^ 2) ^ #G.edgeFinset *
        Matrix.det (1 - u • G.adjMatrix R +
          u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1)) := by
  let S_in := dartInMatrix G R; let S_out := dartOutMatrix G R; let J₀ := G.dartInvMatrix R
  let M₀ : Matrix G.Dart G.Dart R := 1 + u • J₀
  let N : Matrix (V ⊕ G.Dart) (V ⊕ G.Dart) R := Matrix.fromBlocks 1 (u • S_in) S_outᵀ M₀
  have hN1 : N.det = Matrix.det (1 - u • G.hashimotoMatrix R) := by
    rw [Matrix.det_fromBlocks_one₁₁]; congr 1; ext e f
    simp only [M₀, hashimotoMatrix_def, dartOutMatrix_transpose_mul_dartInMatrix,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul, smul_eq_mul, S_in,
      S_out]; ring
  obtain ⟨c, hc⟩ := hu
  have hM₀_inv : M₀ * ((c⁻¹ : Rˣ) • (1 - u • J₀)) = 1 := by
    have h1 : (1 + u • J₀) * (1 - u • J₀) = (1 - u ^ 2) • (1 : Matrix G.Dart G.Dart R) := by
      calc
        (1 + u • J₀) * (1 - u • J₀)
            = 1 - u • J₀ + (u • J₀ - (u • J₀) * (u • J₀)) := by
              rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one]
        _ = 1 - (u * u) • (J₀ * J₀) := by
              simp [smul_smul]
        _ = (1 - u ^ 2) • 1 := by rw [G.dartInvMatrix_sq R, ← sq, sub_smul, one_smul]
    calc
      M₀ * ((c⁻¹ : Rˣ) • (1 - u • J₀)) = (c⁻¹ : Rˣ) • ((1 + u • J₀) * (1 - u • J₀)) := by
        simp [M₀, Matrix.mul_smul]
      _ = ((c⁻¹ : Rˣ) * c) • (1 : Matrix G.Dart G.Dart R) := by
        rw [h1, ← hc, ← Units.smul_def, smul_smul]
      _ = 1 := by simp
  have hM₀_det : M₀.det = (1 - u ^ 2) ^ #G.edgeFinset := det_one_add_smul_dartInvMatrix G u
  have hM₀_inv_def : Invertible M₀ := invertibleOfRightInverse M₀ _ hM₀_inv
  have hM₀_nonsing : ⅟M₀ = (c⁻¹ : Rˣ) • (1 - u • J₀) := invOf_eq_right_inv hM₀_inv
  have hN2 : N.det = M₀.det * Matrix.det (1 - (u • S_in) * ⅟M₀ * S_outᵀ) :=
    Matrix.det_fromBlocks₂₂ 1 (u • S_in) S_outᵀ M₀
  have hschur : (1 - u ^ 2) • (1 - (u • S_in) * ⅟M₀ * S_outᵀ) =
      1 - u • G.adjMatrix R + u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1) := by
    rw [hM₀_nonsing]
    have h1 : (u • S_in) * ((c⁻¹ : Rˣ) • (1 - u • J₀)) * S_outᵀ =
        (c⁻¹ : Rˣ) • (u • (S_in * (1 - u • J₀) * S_outᵀ)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    have h2 : (u • S_in) * ((c⁻¹ : Rˣ) • (1 - u • J₀)) * S_outᵀ =
        (c⁻¹ : Rˣ) • (u • (S_in * S_outᵀ) - u ^ 2 • ((S_in * J₀) * S_outᵀ)) := by
      rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub, smul_smul, ← sq]
    rw [h2, smul_sub, Units.smul_def c⁻¹, smul_smul, ← hc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul, dartInMatrix_mul_dartOutMatrix_transpose G R,
      dartInMatrix_mul_dartInvMatrix G R, dartOutMatrix_mul_dartOutMatrix_transpose G R, hc]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; ring
  calc
    (1 - u ^ 2) ^ Fintype.card V * Matrix.det (1 - u • G.hashimotoMatrix R)
        = M₀.det * ((1 - u ^ 2) ^ Fintype.card V *
            Matrix.det (1 - (u • S_in) * ⅟M₀ * S_outᵀ)) := by
          rw [← hN1, hN2]; ring
    _ = M₀.det * Matrix.det ((1 - u ^ 2) • (1 - (u • S_in) * ⅟M₀ * S_outᵀ)) := by
          rw [Matrix.det_smul]
    _ = (1 - u ^ 2) ^ #G.edgeFinset *
          Matrix.det (1 - u • G.adjMatrix R +
            u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1)) := by
          rw [hM₀_det, hschur]

private lemma map_bass_lhs_rhs {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : R) :
    φ ((1 - u ^ 2) ^ Fintype.card V * Matrix.det (1 - u • G.hashimotoMatrix R)) =
      (1 - φ u ^ 2) ^ Fintype.card V * Matrix.det (1 - φ u • G.hashimotoMatrix S) ∧
    φ ((1 - u ^ 2) ^ #G.edgeFinset *
      Matrix.det (1 - u • G.adjMatrix R +
        u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1))) =
      (1 - φ u ^ 2) ^ #G.edgeFinset *
        Matrix.det (1 - φ u • G.adjMatrix S +
          φ u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : S)) - 1)) := by
  have hmapA : (G.adjMatrix R).map φ = G.adjMatrix S := by
    ext v w; simp [adjMatrix_apply, apply_ite φ]
  have hmapSub1 : (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1).map φ =
      Matrix.diagonal (fun v ↦ (G.degree v : S)) - 1 := by
    ext v w; by_cases hvw : v = w <;> simp [hvw]
  have hmap_smul_D : ∀ (c : R) (M : Matrix G.Dart G.Dart R), (c • M).map φ = φ c • M.map φ :=
    fun c M ↦ by ext i j; simp
  have hmap_smul_V : ∀ (c : R) (M : Matrix V V R), (c • M).map φ = φ c • M.map φ :=
    fun c M ↦ by ext i j; simp
  refine ⟨?_, ?_⟩ <;>
    simp only [map_mul, map_pow, map_sub, map_add, map_one, RingHom.map_det,
      RingHom.mapMatrix_apply, hmap_smul_D, hmap_smul_V,
      RingHom.map_hashimotoMatrix G φ, hmapA, hmapSub1]

private lemma bass_det_identity_intPoly :
    (1 - (Polynomial.X : ℤ[X]) ^ 2) ^ Fintype.card V *
        Matrix.det ((1 : Matrix G.Dart G.Dart ℤ[X]) -
          (Polynomial.X : ℤ[X]) • G.hashimotoMatrix ℤ[X]) =
      (1 - (Polynomial.X : ℤ[X]) ^ 2) ^ #G.edgeFinset *
        Matrix.det ((1 : Matrix V V ℤ[X]) - (Polynomial.X : ℤ[X]) • G.adjMatrix ℤ[X] +
          (Polynomial.X : ℤ[X]) ^ 2 •
            (Matrix.diagonal (fun v ↦ (G.degree v : ℤ[X])) - 1)) := by
  let ι : ℤ[X] →+* PowerSeries ℚ :=
    (PowerSeries.map (Int.castRingHom ℚ)).comp Polynomial.coeToPowerSeries.ringHom
  have hinj : Function.Injective ι := fun p q hpq ↦ by
    ext n; simpa [ι] using congrArg (PowerSeries.coeff n) hpq
  apply hinj
  have hunit : IsUnit (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  have hX : ι Polynomial.X = (PowerSeries.X : PowerSeries ℚ) := by
    ext n; rcases n with _ | _ | n <;> simp [ι, PowerSeries.coeff_X]
  obtain ⟨hl, hr⟩ := map_bass_lhs_rhs G ι Polynomial.X
  rw [hl, hr, hX]
  exact bass_det_identity_of_isUnit_aux G hunit

/-- **Bass's determinant identity** over any commutative ring `R` and scalar `u : R`:
`(1 - u ^ 2) ^ |V| * det(I - u T) = (1 - u ^ 2) ^ |E| * det(I - u A + u ^ 2 (D - I))`. -/
theorem bass_det_identity {R : Type*} [CommRing R] (u : R) :
    (1 - u ^ 2) ^ Fintype.card V * Matrix.det (1 - u • G.hashimotoMatrix R) =
      (1 - u ^ 2) ^ #G.edgeFinset *
        Matrix.det (1 - u • G.adjMatrix R +
          u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1)) := by
  let ev : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) u
  obtain ⟨hl, hr⟩ := map_bass_lhs_rhs G ev Polynomial.X
  have h := congrArg ev (bass_det_identity_intPoly G)
  rw [hl, hr, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h
  exact h

/-- **Bass's determinant identity (unit specialization)**: when `hu : IsUnit (1 - u ^ 2)`,
`det(I - u T) = (1 - u ^ 2) ^ (|E| - |V|) * det(I - u A + u ^ 2 (D - I))`. -/
theorem bass_det_identity_of_isUnit {R : Type*} [CommRing R] {u : R} (hu : IsUnit (1 - u ^ 2)) :
    Matrix.det (1 - u • G.hashimotoMatrix R) =
      ((hu.unit ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) : Rˣ) : R) *
        Matrix.det (1 - u • G.adjMatrix R +
          u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1)) := by
  have hbass := G.bass_det_identity u
  have hpow : ((hu.unit ^ Fintype.card V : Rˣ) : R) = (1 - u ^ 2) ^ Fintype.card V := by simp
  have hpowE : ((hu.unit ^ #G.edgeFinset : Rˣ) : R) = (1 - u ^ 2) ^ #G.edgeFinset := by simp
  rw [← hpow, ← hpowE] at hbass
  have hcancel := congrArg (fun x ↦ ((hu.unit ^ (-(Fintype.card V : ℤ)) : Rˣ) : R) * x) hbass
  simp only [← mul_assoc, ← Units.val_mul, ← zpow_natCast, ← zpow_add] at hcancel
  have hexp1 : -(Fintype.card V : ℤ) + (Fintype.card V : ℤ) = 0 := neg_add_cancel _
  have hexp2 : -(Fintype.card V : ℤ) + (#G.edgeFinset : ℤ) =
      (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ) := (sub_eq_neg_add _ _).symm
  rw [hexp1, zpow_zero, Units.val_one, one_mul, hexp2] at hcancel
  exact hcancel

/-- **Bass's determinant identity (division-free specialization when `|V| ≤ |E|`)**:
over any commutative ring `R`, without assuming `1 - u ^ 2` is invertible, if
`Fintype.card V ≤ #G.edgeFinset` then
`det(I - u T) = (1 - u ^ 2) ^ (|E| - |V|) * det(I - u A + u ^ 2 (D - I))`. -/
theorem bass_det_identity_of_card_le {R : Type*} [CommRing R] (u : R)
    (hcard : Fintype.card V ≤ #G.edgeFinset) :
    Matrix.det (1 - u • G.hashimotoMatrix R) =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
        Matrix.det (1 - u • G.adjMatrix R +
          u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1)) := by
  have hpoly := bass_det_identity_intPoly G
  rw [(Nat.add_sub_of_le hcard).symm, pow_add, mul_assoc] at hpoly
  have hne : (1 - (Polynomial.X : ℤ[X]) ^ 2) ^ Fintype.card V ≠ 0 :=
    pow_ne_zero _ fun h0 ↦ by simpa using congrArg (fun p : ℤ[X] ↦ p.coeff 0) h0
  have hpoly' := mul_left_cancel₀ hne hpoly
  let ev : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) u
  have hevX : ev Polynomial.X = u := Polynomial.eval₂_X _ _
  have h := congrArg ev hpoly'
  have hmap_smul_D : ∀ (c : ℤ[X]) (M : Matrix G.Dart G.Dart ℤ[X]),
      (c • M).map ev = ev c • M.map ev := fun c M ↦ by ext i j; simp
  have hmap_smul_V : ∀ (c : ℤ[X]) (M : Matrix V V ℤ[X]),
      (c • M).map ev = ev c • M.map ev := fun c M ↦ by ext i j; simp
  have hl' : ev (Matrix.det ((1 : Matrix G.Dart G.Dart ℤ[X]) -
      (Polynomial.X : ℤ[X]) • G.hashimotoMatrix ℤ[X])) =
      Matrix.det (1 - u • G.hashimotoMatrix R) := by
    have hmapT := RingHom.map_hashimotoMatrix G ev
    simp only [map_sub, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hmap_smul_D,
      hevX, hmapT]
  have hr' : ev ((1 - (Polynomial.X : ℤ[X]) ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
      Matrix.det ((1 : Matrix V V ℤ[X]) - (Polynomial.X : ℤ[X]) • G.adjMatrix ℤ[X] +
        (Polynomial.X : ℤ[X]) ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : ℤ[X])) - 1))) =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
        Matrix.det (1 - u • G.adjMatrix R +
          u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1)) := by
    have hmapA : (G.adjMatrix ℤ[X]).map ev = G.adjMatrix R := by
      ext v w; simp [adjMatrix_apply, apply_ite ev]
    have hmapSub1 : (Matrix.diagonal (fun v ↦ (G.degree v : ℤ[X])) - 1).map ev =
        Matrix.diagonal (fun v ↦ (G.degree v : R)) - 1 := by
      ext v w; by_cases hvw : v = w <;> simp [hvw]
    simp only [map_mul, map_pow, map_sub, map_add, map_one, RingHom.map_det,
      RingHom.mapMatrix_apply, hmap_smul_V, hevX, hmapA, hmapSub1]
  rw [hl', hr'] at h; exact h

end BassDeterminant

/-! ### 3. Closed Reduced Dart Cycles, Primitivity, and Trace–Möbius Decomposition -/

section ReducedCycles

/-- A closed non-backtracking (reduced) dart walk of length `n` (`[NeZero n]`) in `G`, indexed
cyclically by `Fin n`. -/
structure ClosedReducedDartWalk {V : Type*} (G : SimpleGraph V) (n : ℕ) [NeZero n] where
  /-- The sequence of `n` darts around the closed walk. -/
  dart : Fin n → G.Dart
  /-- Consecutive darts meet head-to-tail modulo `n`. -/
  adj : ∀ i : Fin n, (dart i).snd = (dart (i + 1)).fst
  /-- No backtracking: consecutive darts are never mutual reverses modulo `n`. -/
  nonbacktracking : ∀ i : Fin n, dart (i + 1) ≠ (dart i).symm

namespace ClosedReducedDartWalk

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n]

@[ext]
theorem ext {w₁ w₂ : G.ClosedReducedDartWalk n} (h : w₁.dart = w₂.dart) : w₁ = w₂ := by
  cases w₁; cases w₂; cases h; rfl

/-- Cyclic shift (rotation) of a closed reduced dart walk by `k : Fin n`. -/
def rotate (k : Fin n) (w : G.ClosedReducedDartWalk n) : G.ClosedReducedDartWalk n where
  dart i := w.dart (i + k)
  adj i := by have := w.adj (i + k); rwa [add_right_comm]
  nonbacktracking i := by have := w.nonbacktracking (i + k); rwa [add_right_comm]

@[simp]
theorem rotate_dart (k : Fin n) (w : G.ClosedReducedDartWalk n) (i : Fin n) :
    (w.rotate k).dart i = w.dart (i + k) := rfl

@[simp]
theorem rotate_zero (w : G.ClosedReducedDartWalk n) : w.rotate 0 = w := by
  apply ClosedReducedDartWalk.ext; funext i; simp

@[simp]
theorem rotate_rotate (k₁ k₂ : Fin n) (w : G.ClosedReducedDartWalk n) :
    (w.rotate k₁).rotate k₂ = w.rotate (k₁ + k₂) := by
  apply ClosedReducedDartWalk.ext; funext i; simp only [rotate_dart]
  rw [add_assoc, add_comm k₂ k₁]

/-- A closed reduced dart walk of length `n` is *primitive* (or *prime*) if it is not a nontrivial
power of a shorter closed walk, equivalently if its stabilizer under cyclic shifts of `Fin n` is
trivial. -/
def IsPrimitive (w : G.ClosedReducedDartWalk n) : Prop :=
  ∀ k : Fin n, (∀ i : Fin n, w.dart (i + k) = w.dart i) → k = 0

/-- Cyclic shift preserves primitivity of a closed reduced dart walk. -/
theorem IsPrimitive.rotate {w : G.ClosedReducedDartWalk n} (hw : w.IsPrimitive) (m : Fin n) :
    (w.rotate m).IsPrimitive := by
  intro k hk; refine hw k fun i ↦ ?_
  have h := hk (i - m)
  simp only [rotate_dart] at h
  have h1 : i - m + k + m = i + k := by abel
  have h2 : i - m + m = i := sub_add_cancel i m
  rwa [h1, h2] at h

/-- Any closed reduced dart walk in a simple graph has length at least `3`. -/
theorem three_le_length (w : G.ClosedReducedDartWalk n) : 3 ≤ n := by
  rcases n with _ | _ | _ | n
  · exact absurd rfl (NeZero.ne 0)
  · have hadj := w.adj 0
    rw [show (0 + 1 : Fin 1) = 0 from Subsingleton.elim _ _] at hadj
    exact absurd hadj (w.dart 0).snd_ne_fst
  · have ha0 := w.adj 0; have ha1 := w.adj 1
    have h01 : (0 + 1 : Fin 2) = 1 := rfl; have h11 : (1 + 1 : Fin 2) = 0 := rfl
    rw [h01] at ha0; rw [h11] at ha1
    exact absurd (h01 ▸ Dart.ext _ _ (Prod.ext ha0.symm ha1)) (w.nonbacktracking 0)
  · omega

end ClosedReducedDartWalk

/-- Finite type structure on closed reduced dart walks of length `n` (`[NeZero n]`). -/
instance instFintypeClosedReducedDartWalk {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (n : ℕ) [NeZero n] :
    Fintype (G.ClosedReducedDartWalk n) :=
  Fintype.ofEquiv
    { d : Fin n → G.Dart //
        (∀ i : Fin n, (d i).snd = (d (i + 1)).fst) ∧
          (∀ i : Fin n, d (i + 1) ≠ (d i).symm) }
    { toFun := fun ⟨d, ha, hnb⟩ ↦ ⟨d, ha, hnb⟩
      invFun := fun w ↦ ⟨w.dart, w.adj, w.nonbacktracking⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- A primitive (prime) closed reduced dart walk of length `n` (`[NeZero n]`) in `G`. -/
abbrev PrimitiveReducedDartWalk {V : Type*} (G : SimpleGraph V) (n : ℕ) [NeZero n] :=
  { w : G.ClosedReducedDartWalk n // w.IsPrimitive }

/-- Cyclic equivalence relation on primitive closed reduced dart walks of arbitrary positive
length. -/
def primeReducedCycleSetoid {V : Type*} (G : SimpleGraph V) :
    Setoid (Σ n : { n : ℕ // 0 < n },
      @PrimitiveReducedDartWalk V G n.1 ⟨Nat.ne_of_gt n.2⟩) where
  r p q := ∃ (h : p.1 = q.1) (k : Fin p.1.1),
    let : NeZero p.1.1 := ⟨Nat.ne_of_gt p.1.2⟩
    let : NeZero q.1.1 := ⟨Nat.ne_of_gt q.1.2⟩
    ∀ i : Fin p.1.1, p.2.1.dart (i + k) = q.2.1.dart (Fin.cast (congrArg Subtype.val h) i)
  iseqv :=
    { refl := fun p ↦ by
        dsimp only; have : NeZero p.1.1 := ⟨Nat.ne_of_gt p.1.2⟩
        refine ⟨rfl, 0, fun i ↦ ?_⟩
        simp
      symm := by
        rintro ⟨⟨n₁, hn₁⟩, w₁⟩ ⟨⟨n₂, hn₂⟩, w₂⟩ ⟨h, k, hk⟩
        cases h; dsimp only; have : NeZero n₁ := ⟨Nat.ne_of_gt hn₁⟩
        refine ⟨rfl, -k, fun i ↦ ?_⟩
        simpa [add_assoc] using (hk (i + -k)).symm
      trans := by
        rintro ⟨⟨n₁, hn₁⟩, w₁⟩ ⟨⟨n₂, hn₂⟩, w₂⟩ ⟨⟨n₃, hn₃⟩, w₃⟩ ⟨h₁, k₁, hk₁⟩ ⟨h₂, k₂, hk₂⟩
        cases h₁; cases h₂; dsimp only; have : NeZero n₁ := ⟨Nat.ne_of_gt hn₁⟩
        refine ⟨rfl, k₂ + k₁, fun i ↦ ?_⟩
        rw [← add_assoc]; exact (hk₁ (i + k₂)).trans (hk₂ i) }

/-- Equivalence classes of primitive closed reduced dart cycles under cyclic rotation. -/
abbrev PrimeReducedCycleClass {V : Type*} (G : SimpleGraph V) :=
  Quotient (primeReducedCycleSetoid G)

namespace PrimeReducedCycleClass

variable {V : Type*} {G : SimpleGraph V}

/-- Construct a prime reduced cycle class from a primitive closed reduced dart walk. -/
def mk {n : ℕ} [NeZero n] (w : G.PrimitiveReducedDartWalk n) : G.PrimeReducedCycleClass :=
  Quotient.mk (primeReducedCycleSetoid G) ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩, w⟩

/-- The length of a prime reduced cycle class. -/
def length (c : G.PrimeReducedCycleClass) : ℕ :=
  Quotient.liftOn c (fun p ↦ p.1.1) fun _ _ hrel ↦ by
    obtain ⟨h, _, _⟩ := hrel
    exact congrArg Subtype.val h

@[simp]
theorem length_mk {n : ℕ} [NeZero n] (w : G.PrimitiveReducedDartWalk n) : (mk w).length = n := rfl

/-- Every prime reduced cycle class has positive length. -/
theorem length_pos (c : G.PrimeReducedCycleClass) : 0 < c.length := by
  induction c using Quotient.ind with | _ p => exact p.1.2

/-- Every prime reduced cycle class in a simple graph has length at least `3`. -/
theorem three_le_length (c : G.PrimeReducedCycleClass) : 3 ≤ c.length := by
  induction c using Quotient.ind with
  | _ p => have : NeZero p.1.1 := ⟨Nat.ne_of_gt p.1.2⟩; exact p.2.1.three_le_length

end PrimeReducedCycleClass

/-- The number `π_G(n)` of prime reduced cycle classes of length `n` in `G`. -/
noncomputable def primeReducedCycleCount {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  Nat.card { c : G.PrimeReducedCycleClass // c.length = n }

/-- Definitional equation for `SimpleGraph.primeReducedCycleCount`. -/
theorem primeReducedCycleCount_def {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    G.primeReducedCycleCount n = Nat.card { c : G.PrimeReducedCycleClass // c.length = n } :=
  rfl

section CountingAndTrace

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private lemma hashimotoMatrix_pow_apply_eq_sum (R : Type*) [CommRing R] :
    ∀ (m : ℕ) (e f : G.Dart),
      (G.hashimotoMatrix R ^ (m + 1)) e f =
        ∑ w : { g : Fin (m + 1) → G.Dart // g 0 = e },
          (∏ i : Fin m, G.hashimotoMatrix R (w.1 i.castSucc) (w.1 i.succ)) *
            G.hashimotoMatrix R (w.1 (Fin.last m)) f
  | 0, e, f => by
    let w₀ : { g : Fin 1 → G.Dart // g 0 = e } := ⟨fun _ ↦ e, rfl⟩
    have huniv : (Finset.univ : Finset { g : Fin 1 → G.Dart // g 0 = e }) = {w₀} := by
      ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext; funext i; exact Subsingleton.elim i 0 ▸ g.2
    rw [pow_one, huniv, Finset.sum_singleton]; simp [w₀]
  | m + 1, e, f => by
    rw [pow_succ, Matrix.mul_apply]
    have ih := fun k ↦ hashimotoMatrix_pow_apply_eq_sum R m e k
    simp_rw [ih, Finset.sum_mul]
    rw [← Fintype.sum_prod_type_right
      (f := fun p : { g : Fin (m + 1) → G.Dart // g 0 = e } × G.Dart ↦
        (∏ i : Fin m, G.hashimotoMatrix R (p.1.1 i.castSucc) (p.1.1 i.succ)) *
          G.hashimotoMatrix R (p.1.1 (Fin.last m)) p.2 * G.hashimotoMatrix R p.2 f)]
    let equiv :
        ({ g : Fin (m + 1) → G.Dart // g 0 = e } × G.Dart) ≃
          { g : Fin (m + 2) → G.Dart // g 0 = e } :=
      { toFun := fun ⟨⟨g, hg⟩, d⟩ ↦ ⟨Fin.snoc g d, by simp [hg]⟩
        invFun := fun ⟨g, hg⟩ ↦
          ⟨⟨Fin.init g, by simpa [Fin.init_def] using hg⟩, g (Fin.last (m + 1))⟩
        left_inv := fun ⟨⟨g, hg⟩, d⟩ ↦
          Prod.ext (Subtype.ext (funext fun i ↦ by simp)) (by simp)
        right_inv := fun ⟨g, hg⟩ ↦ by
          apply Subtype.ext; funext i; exact congrFun (Fin.snoc_init_self g) i }
    refine Fintype.sum_equiv equiv _ _ fun ⟨⟨g, hg⟩, d⟩ ↦ ?_
    simp only [equiv, Equiv.coe_fn_mk, Fin.snoc_last, Fin.prod_univ_castSucc, ← Fin.castSucc_succ,
      Fin.snoc_castSucc, Fin.succ_last]

/-- For every `n ≥ 1` (`[NeZero n]`), the trace of `(G.hashimotoMatrix R) ^ n` counts closed
reduced dart walks of length `n`. -/
theorem trace_hashimotoMatrix_pow_eq_card (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    (G.hashimotoMatrix R ^ n).trace = (Fintype.card (G.ClosedReducedDartWalk n) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  simp only [Matrix.trace, Matrix.diag_apply, hashimotoMatrix_pow_apply_eq_sum G R m]
  let equiv :
      (Σ e : G.Dart, { g : Fin (m + 1) → G.Dart // g 0 = e }) ≃ (Fin (m + 1) → G.Dart) :=
    { toFun := fun ⟨_, g⟩ ↦ g.1
      invFun := fun g ↦ ⟨g 0, ⟨g, rfl⟩⟩
      left_inv := fun ⟨e, ⟨g, hg⟩⟩ ↦ by subst hg; rfl
      right_inv := fun _ ↦ rfl }
  have hsum :
      (∑ e : G.Dart, ∑ w : { g : Fin (m + 1) → G.Dart // g 0 = e },
          (∏ i : Fin m, G.hashimotoMatrix R (w.1 i.castSucc) (w.1 i.succ)) *
            G.hashimotoMatrix R (w.1 (Fin.last m)) e) =
        ∑ g : Fin (m + 1) → G.Dart,
          ∏ i : Fin (m + 1), G.hashimotoMatrix R (g i) (g (i + 1)) := by
    rw [← Fintype.sum_sigma']
    refine Fintype.sum_equiv equiv _ _ fun ⟨e, ⟨g, hg⟩⟩ ↦ ?_
    simp only [equiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show i.castSucc + 1 = i.succ from by
        ext; rcases m with _ | m
        · exact Fin.elim0 i
        · have := i.isLt
          simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ, Fin.val_one']
          rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2), Nat.mod_eq_of_lt (by omega)]]
    · rw [show Fin.last m + 1 = (0 : Fin (m + 1)) from by ext; simp, hg]
  rw [hsum]
  have hterm : ∀ g : Fin (m + 1) → G.Dart,
      (∏ i : Fin (m + 1), G.hashimotoMatrix R (g i) (g (i + 1))) =
        if (∀ i : Fin (m + 1), (g i).snd = (g (i + 1)).fst ∧ g (i + 1) ≠ (g i).symm) then
          (1 : R)
        else 0 := by
    intro g
    by_cases hcond : ∀ i : Fin (m + 1), (g i).snd = (g (i + 1)).fst ∧ g (i + 1) ≠ (g i).symm
    · split_ifs
      exact Finset.prod_eq_one fun i _ ↦ by simp [hashimotoMatrix_apply, hcond i]
    · simp only [hcond, ↓reduceIte]; push Not at hcond; obtain ⟨i₀, hi₀⟩ := hcond
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hashimotoMatrix_apply, show ¬ ((g i₀).snd = (g (i₀ + 1)).fst ∧ g (i₀ + 1) ≠ (g i₀).symm)
        from fun ⟨h1, h2⟩ ↦ h2 (hi₀ h1)]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
  refine Finset.card_bij (fun g hg ↦
    ⟨g, fun i ↦ ((Finset.mem_filter.mp hg).2 i).1, fun i ↦ ((Finset.mem_filter.mp hg).2 i).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg ClosedReducedDartWalk.dart h)
    (fun w _ ↦ ⟨w.dart, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i ↦ ⟨w.adj i, w.nonbacktracking i⟩⟩, rfl⟩)

private def repeatWalk {d n : ℕ} [NeZero d] [NeZero n] (hdn : d ∣ n)
    (v : G.ClosedReducedDartWalk d) : G.ClosedReducedDartWalk n where
  dart i := v.dart ⟨i.val % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩
  adj i := by
    have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hfin : (⟨(i + 1 : Fin n).val % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨i.val % d, Nat.mod_lt _ hd⟩ + 1 := by
      ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_mod_of_dvd _ hdn]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd 1 hdn, ← Nat.add_mod]
    rw [hfin]; exact v.adj _
  nonbacktracking i := by
    have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hfin : (⟨(i + 1 : Fin n).val % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨i.val % d, Nat.mod_lt _ hd⟩ + 1 := by
      ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_mod_of_dvd _ hdn]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd 1 hdn, ← Nat.add_mod]
    rw [hfin]; exact v.nonbacktracking _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma exists_unique_primitive_decomposition (n : ℕ) [NeZero n]
    (w : G.ClosedReducedDartWalk n) :
    ∃! p : Σ d : { d : ℕ // d ∈ n.divisors },
      @PrimitiveReducedDartWalk V G d.1 ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors d.2)⟩,
      let : NeZero p.1.1 := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors p.1.2)⟩
      repeatWalk G (Nat.dvd_of_mem_divisors p.1.2) p.2.1 = w := by
  classical
  have hn0 : n ≠ 0 := NeZero.ne n
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let IsPer (m : ℕ) : Prop :=
    ∀ i : Fin n, w.dart ⟨(i.val + m) % n, Nat.mod_lt _ hn_pos⟩ = w.dart i
  have hper_add : ∀ a b : ℕ, IsPer a → IsPer b → IsPer (a + b) := fun a b ha hb i ↦ by
    have hfin : (⟨(i.val + (a + b)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
        ⟨((i.val + a) % n + b) % n, Nat.mod_lt _ hn_pos⟩ := by
      ext; dsimp only; rw [← Nat.add_assoc, Nat.mod_add_mod]
    rw [hfin, hb ⟨(i.val + a) % n, Nat.mod_lt _ hn_pos⟩, ha i]
  have hper_sub : ∀ a b : ℕ, b ≤ a → IsPer a → IsPer b → IsPer (a - b) := fun a b hba ha hb i ↦ by
    have hfin : (⟨((i.val + (a - b)) % n + b) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
        ⟨(i.val + a) % n, Nat.mod_lt _ hn_pos⟩ := by
      ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hba]
    rw [← ha i, ← hfin, hb ⟨(i.val + (a - b)) % n, Nat.mod_lt _ hn_pos⟩]
  have hper_mul : ∀ m q : ℕ, IsPer m → IsPer (m * q) := by
    intro m q hm; induction q with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ q ih => rw [Nat.mul_succ]; exact hper_add _ _ ih hm
  have hn_per : IsPer n := fun i ↦ by
    have hfin : (⟨(i.val + n) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = i := by
      ext; simp [Nat.mod_eq_of_lt i.isLt]
    rw [hfin]
  have hex_per : ∃ m : ℕ, 0 < m ∧ IsPer m := ⟨n, hn_pos, hn_per⟩
  let d : ℕ := Nat.find hex_per
  have hd_pos : 0 < d := (Nat.find_spec hex_per).1
  have hd_per : IsPer d := (Nat.find_spec hex_per).2
  have hd_min : ∀ r : ℕ, 0 < r → IsPer r → d ≤ r := fun r hr hpr ↦ Nat.find_min' hex_per ⟨hr, hpr⟩
  have hd_divides : ∀ m : ℕ, IsPer m → d ∣ m := by
    intro m hm; apply Nat.dvd_of_mod_eq_zero; by_contra hrem0
    have hdiv_mod := Nat.div_add_mod m d
    have hrem_per : IsPer (m % d) := (show m - d * (m / d) = m % d by omega) ▸
      hper_sub m (d * (m / d)) (Nat.mul_div_le m d) hm (hper_mul d (m / d) hd_per)
    exact absurd (hd_min (m % d) (Nat.pos_of_ne_zero hrem0) hrem_per)
      (Nat.not_le_of_gt (Nat.mod_lt m hd_pos))
  have hd_dvd : d ∣ n := hd_divides n hn_per
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, hn0⟩
  have hstep_walk : ∀ j : Fin d,
      w.dart ⟨(j + 1).val, lt_of_lt_of_le (j + 1).isLt (Nat.le_of_dvd hn_pos hd_dvd)⟩ =
        w.dart (⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_dvd hn_pos hd_dvd)⟩ + 1) := by
    intro j
    by_cases hj1 : j.val + 1 < d
    · have hj1n : j.val + 1 < n := lt_of_lt_of_le hj1 (Nat.le_of_dvd hn_pos hd_dvd)
      congr 1; ext; simp [Fin.val_add, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj1n]
    · have hj_eq : j.val + 1 = d := by have := j.isLt; omega
      have hj0 : j + 1 = 0 := by ext; simp [Fin.val_add, hj_eq]
      rw [hj0]
      have hfin1 : (⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_dvd hn_pos hd_dvd)⟩ + 1 : Fin n) =
          ⟨(0 + d) % n, Nat.mod_lt _ hn_pos⟩ := by ext; simp [Fin.val_add, hj_eq]
      rw [hfin1]; exact (hd_per 0).symm
  let v : G.ClosedReducedDartWalk d :=
    { dart := fun j ↦ w.dart ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_dvd hn_pos hd_dvd)⟩
      adj := fun j ↦ by rw [hstep_walk j]; exact w.adj _
      nonbacktracking := fun j ↦ by rw [hstep_walk j]; exact w.nonbacktracking _ }
  have hrep : repeatWalk G hd_dvd v = w := by
    apply ClosedReducedDartWalk.ext; funext i; dsimp only [repeatWalk, v]
    let i₀ : Fin n :=
      ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd_pos) (Nat.le_of_dvd hn_pos hd_dvd)⟩
    have hfin : i = ⟨(i₀.val + d * (i.val / d)) % n, Nat.mod_lt _ hn_pos⟩ := by
      ext; dsimp only [i₀]; rw [Nat.mod_add_div, Nat.mod_eq_of_lt i.isLt]
    have hper := (hper_mul d (i.val / d) hd_per i₀).symm
    exact hper.trans (congrArg w.dart hfin.symm)
  have hv_prim : v.IsPrimitive := by
    intro k hk
    have hk_per : IsPer k.val := fun i ↦ by
      have hi1 := congrArg (fun x ↦ x.dart i) hrep
      have hi2 := congrArg (fun x ↦ x.dart ⟨(i.val + k.val) % n, Nat.mod_lt _ hn_pos⟩) hrep
      dsimp only [repeatWalk, v] at hi1 hi2
      have hfin : (⟨((i.val + k.val) % n) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) =
          ⟨i.val % d, Nat.mod_lt _ hd_pos⟩ + k := by
        ext; simp only [Fin.val_add, Nat.mod_mod_of_dvd _ hd_dvd, Nat.mod_add_mod]
      have hk' := hk ⟨i.val % d, Nat.mod_lt _ hd_pos⟩
      dsimp only [v] at hk'
      have hfin_val : ((i.val + k.val) % n) % d = (⟨i.val % d, Nat.mod_lt _ hd_pos⟩ + k).val :=
        congrArg Fin.val hfin
      have hidx : (⟨((i.val + k.val) % n) % d,
          lt_of_lt_of_le (Nat.mod_lt _ hd_pos) (Nat.le_of_dvd hn_pos hd_dvd)⟩ : Fin n) =
          ⟨(⟨i.val % d, Nat.mod_lt _ hd_pos⟩ + k).val,
            lt_of_lt_of_le (⟨i.val % d, Nat.mod_lt _ hd_pos⟩ + k).isLt
              (Nat.le_of_dvd hn_pos hd_dvd)⟩ := Fin.ext hfin_val
      rw [← hi2, hidx, hk', hi1]
    exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (hd_divides k.val hk_per) k.isLt)
  refine ⟨⟨⟨d, hd_mem⟩, ⟨v, hv_prim⟩⟩, hrep, ?_⟩
  rintro ⟨⟨d', hd'_mem⟩, ⟨v', hv'_prim⟩⟩ hrep'
  have hd'_dvd : d' ∣ n := Nat.dvd_of_mem_divisors hd'_mem
  have hd'_pos : 0 < d' := Nat.pos_of_mem_divisors hd'_mem
  have : NeZero d' := ⟨Nat.ne_of_gt hd'_pos⟩
  have hd'_per : IsPer d' := fun i ↦ by
    have hi1 := congrArg (fun x ↦ x.dart i) hrep'
    have hi2 := congrArg (fun x ↦ x.dart ⟨(i.val + d') % n, Nat.mod_lt _ hn_pos⟩) hrep'
    dsimp only [repeatWalk] at hi1 hi2
    have hfin : (⟨((i.val + d') % n) % d', Nat.mod_lt _ hd'_pos⟩ : Fin d') =
        ⟨i.val % d', Nat.mod_lt _ hd'_pos⟩ :=
      Fin.ext (by dsimp only; rw [Nat.mod_mod_of_dvd _ hd'_dvd, Nat.add_mod_right])
    rw [← hi2, congrArg v'.dart hfin, hi1]
  have hd_eq : d' = d := by
    apply Nat.dvd_antisymm _ (hd_divides d' hd'_per)
    apply Nat.dvd_of_mod_eq_zero; by_contra hrem0
    let kd' : Fin d' := ⟨d % d', Nat.mod_lt d hd'_pos⟩
    have hkd'0 : kd' = 0 := hv'_prim kd' fun j ↦ by
      have hj_lt : j.val < n := lt_of_lt_of_le j.isLt (Nat.le_of_dvd hn_pos hd'_dvd)
      have h1 := congrArg (fun x ↦ x.dart ⟨j.val, hj_lt⟩) hrep'
      have h2 := congrArg (fun x ↦ x.dart ⟨(j.val + d) % n, Nat.mod_lt _ hn_pos⟩) hrep'
      have hfin1 : (⟨j.val % d', Nat.mod_lt _ hd'_pos⟩ : Fin d') = j :=
        Fin.ext (Nat.mod_eq_of_lt j.isLt)
      have hfin2 : (⟨((j.val + d) % n) % d', Nat.mod_lt _ hd'_pos⟩ : Fin d') = j + kd' := by
        ext; simp only [Fin.val_add, kd', Nat.mod_mod_of_dvd _ hd'_dvd, Nat.add_mod_mod]
      dsimp only [repeatWalk] at h1 h2
      rw [congrArg v'.dart hfin1] at h1
      rw [congrArg v'.dart hfin2] at h2
      rw [h2, hd_per ⟨j.val, hj_lt⟩, ← h1]
    exact absurd (congrArg Fin.val hkd'0) hrem0
  rcases hd_eq with rfl
  have hv_eq : v' = v := by
    apply ClosedReducedDartWalk.ext; funext j
    have hj_lt : j.val < n := lt_of_lt_of_le j.isLt (Nat.le_of_dvd hn_pos hd_dvd)
    have h1 := congrArg (fun x ↦ x.dart ⟨j.val, hj_lt⟩) hrep'
    have h2 := congrArg (fun x ↦ x.dart ⟨j.val, hj_lt⟩) hrep
    have hfin : (⟨j.val % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    dsimp only [repeatWalk] at h1 h2
    rw [congrArg v'.dart hfin] at h1
    rw [congrArg v.dart hfin] at h2
    exact h1.trans h2.symm
  rcases hv_eq with rfl; rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma card_primitiveReducedDartWalk_eq_mul (n : ℕ) [NeZero n] :
    Nat.card (G.PrimitiveReducedDartWalk n) = n * G.primeReducedCycleCount n := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let S := primeReducedCycleSetoid G
  have hex : ∀ c : { c : G.PrimeReducedCycleClass // c.length = n },
      ∃ w : G.PrimitiveReducedDartWalk n, PrimeReducedCycleClass.mk w = c.1 := by
    rintro ⟨c, hc⟩; obtain ⟨⟨⟨m, hm⟩, w⟩, rfl⟩ := Quotient.exists_rep c
    change m = n at hc; subst hc; exact ⟨w, rfl⟩
  let rep (c : { c : G.PrimeReducedCycleClass // c.length = n }) :
      G.PrimitiveReducedDartWalk n := Classical.choose (hex c)
  have hrep : ∀ c, PrimeReducedCycleClass.mk (rep c) = c.1 := fun c ↦ Classical.choose_spec (hex c)
  let equiv :
      ({ c : G.PrimeReducedCycleClass // c.length = n } × Fin n) ≃
        G.PrimitiveReducedDartWalk n :=
    { toFun := fun ⟨c, k⟩ ↦ ⟨(rep c).1.rotate k, (rep c).2.rotate k⟩
      invFun := fun w ↦
        let c : { c : G.PrimeReducedCycleClass // c.length = n } :=
          ⟨PrimeReducedCycleClass.mk w, rfl⟩
        have hrel : S.r ⟨⟨n, hn_pos⟩, rep c⟩ ⟨⟨n, hn_pos⟩, w⟩ := Quotient.exact (hrep c)
        ⟨c, Classical.choose (Classical.choose_spec hrel)⟩
      left_inv := fun ⟨c, k⟩ ↦ by
        let w : G.PrimitiveReducedDartWalk n := ⟨(rep c).1.rotate k, (rep c).2.rotate k⟩
        have hmk : PrimeReducedCycleClass.mk w = c.1 := by
          refine (Quotient.sound ?_).trans (hrep c)
          refine ⟨rfl, -k, fun i ↦ ?_⟩
          simp [w, add_assoc]
        have hceq : (⟨PrimeReducedCycleClass.mk w, rfl⟩ :
            { c : G.PrimeReducedCycleClass // c.length = n }) = c := Subtype.ext hmk
        apply Prod.ext hceq; dsimp only
        let c' : { c : G.PrimeReducedCycleClass // c.length = n } :=
          ⟨PrimeReducedCycleClass.mk w, rfl⟩
        have hrel : S.r ⟨⟨n, hn_pos⟩, rep c'⟩ ⟨⟨n, hn_pos⟩, w⟩ := Quotient.exact (hrep c')
        let k' : Fin n := Classical.choose (Classical.choose_spec hrel)
        have hk' : ∀ i : Fin n, (rep c').1.dart (i + k') = w.1.dart i :=
          Classical.choose_spec (Classical.choose_spec hrel)
        have hrep_eq : rep c' = rep c := congrArg rep hceq
        have hzero : k' + -k = 0 := (rep c).2 (k' + -k) fun i ↦ by
          have hk'i : (rep c).1.dart (i + -k + k') = w.1.dart (i + -k) :=
            hrep_eq ▸ hk' (i + -k)
          have hidx : i + (k' + -k) = i + -k + k' := by abel
          rw [hidx, hk'i]; simp [w, add_assoc]
        exact eq_of_sub_eq_zero ((sub_eq_add_neg k' k).symm ▸ hzero)
      right_inv := fun w ↦ by
        let c : { c : G.PrimeReducedCycleClass // c.length = n } :=
          ⟨PrimeReducedCycleClass.mk w, rfl⟩
        have hrel : S.r ⟨⟨n, hn_pos⟩, rep c⟩ ⟨⟨n, hn_pos⟩, w⟩ := Quotient.exact (hrep c)
        apply Subtype.ext; apply ClosedReducedDartWalk.ext; funext i
        exact Classical.choose_spec (Classical.choose_spec hrel) i }
  rw [← Nat.card_congr equiv, Nat.card_prod, Nat.card_fin, mul_comm]; rfl

/-- Divisor-sum decomposition of closed reduced dart walks into primitive reduced cycle classes:
for every `n ≥ 1` (`[NeZero n]`),
`Fintype.card (G.ClosedReducedDartWalk n) = ∑ d ∈ n.divisors, d * G.primeReducedCycleCount d`. -/
theorem card_closedReducedDartWalk_eq_sum_divisors (n : ℕ) [NeZero n] :
    Fintype.card (G.ClosedReducedDartWalk n) =
      ∑ d ∈ n.divisors, d * G.primeReducedCycleCount d := by
  classical
  let equiv :
      (Σ d : { d : ℕ // d ∈ n.divisors },
        @PrimitiveReducedDartWalk V G d.1 ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors d.2)⟩) ≃
        G.ClosedReducedDartWalk n :=
    Equiv.ofBijective
      (fun p ↦
        let : NeZero p.1.1 := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors p.1.2)⟩
        repeatWalk G (Nat.dvd_of_mem_divisors p.1.2) p.2.1)
      ⟨fun _ _ h ↦ (exists_unique_primitive_decomposition G n _).unique h rfl,
       fun w ↦ by obtain ⟨p, hp, _⟩ := exists_unique_primitive_decomposition G n w; exact ⟨p, hp⟩⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr equiv, Nat.card_sigma,
    ← Finset.sum_coe_sort n.divisors]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have : NeZero d.1 := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors d.2)⟩
  exact card_primitiveReducedDartWalk_eq_mul G d.1

/-- Divisor-sum trace formula for powers of the Hashimoto matrix: for every `n ≥ 1` (`[NeZero n]`),
`(G.hashimotoMatrix R ^ n).trace = ∑ d ∈ n.divisors, (d : R) * (G.primeReducedCycleCount d : R)`. -/
theorem trace_hashimotoMatrix_pow_eq_sum_divisors (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    (G.hashimotoMatrix R ^ n).trace =
      ∑ d ∈ n.divisors, (d : R) * (G.primeReducedCycleCount d : R) := by
  rw [G.trace_hashimotoMatrix_pow_eq_card R n, G.card_closedReducedDartWalk_eq_sum_divisors n,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ by simp

/-- Möbius inversion formula recovering the number `π_G(n)` of prime reduced cycle classes of
length `n ≥ 1` from traces of powers of the Hashimoto matrix:
`n * π_G(n) = ∑ d ∈ n.divisors, μ(n / d) * Tr(T ^ d)`. -/
theorem mul_primeReducedCycleCount_eq_sum_moebius (n : ℕ) [NeZero n] :
    ((n * G.primeReducedCycleCount n : ℕ) : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * (G.hashimotoMatrix ℤ ^ d).trace := by
  let f : ℕ → ℤ := fun m ↦ ((m * G.primeReducedCycleCount m : ℕ) : ℤ)
  let g : ℕ → ℤ := fun m ↦ (G.hashimotoMatrix ℤ ^ m).trace
  have hfg : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := fun m hm ↦ by
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    simp only [f, g, G.trace_hashimotoMatrix_pow_eq_sum_divisors ℤ m, Nat.cast_mul]
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg n
    (Nat.pos_of_ne_zero (NeZero.ne n))).symm
  rw [← Nat.sum_divisorsAntidiagonal'
    (fun e d ↦ (ArithmeticFunction.moebius e : ℤ) * (G.hashimotoMatrix ℤ ^ d).trace)]
  exact h

end CountingAndTrace

end ReducedCycles

end SimpleGraph
