module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.ENat.Lattice

/-!
# Cartan-Matrix Lie Superalgebras and Root-String Structure

Foundational definitions and root-lattice grading calculus for Lie superalgebras with a Cartan
matrix `A` and parity assignment `I : ι → ZMod 2` over a commutative ring `K`.

Keeping the root-lattice grading inside `ι →₀ ℤ` (rather than in `Module.Dual K h`) prevents
`p • α_k = 0` from collapsing root spaces `g_{α_j + p α_k}` onto `g_{α_j}` in positive
characteristic.

## Main declarations

- `PaperLib.LieSuperalgebra.rootParity`: total `ZMod 2`-parity of an integral root weight
  `μ : ι →₀ ℤ`.
- `PaperLib.LieSuperalgebra.rootWeightEval`: Cartan matrix evaluation `∑ r, (μ r : K) * A i r`.
- `PaperLib.LieSuperalgebra.simpleRoot`: standard basis weight `Finsupp.single i 1` in `ι →₀ ℤ`.
- `PaperLib.LieSuperalgebra.CartanLieSuperalgebra`: Lie superalgebra realization of `(A, I)` over
  `K` with compatible `ZMod 2`- and `(ι →₀ ℤ)`-gradings and Chevalley generators.
- `PaperLib.LieSuperalgebra.CartanLieSuperalgebra.IsRoot`,
  `PaperLib.LieSuperalgebra.CartanLieSuperalgebra.rootStringSup`: roots and root-string supremum
  `B_{kj}` valued in `ℕ∞`.
- `PaperLib.LieSuperalgebra.CartanLieSuperalgebra.bracket_ePlus_bracket_eMinus_sub`: graded Jacobi
  Chevalley identity `[e_k^+, [e_k^-, v]] - (-1)^{I k} [e_k^-, [e_k^+, v]] =
  rootWeightEval A k μ • v`.

## References

- V. G. Kac, *Lie superalgebras*, Adv. Math. **26** (1977), 8–96,
  doi:10.1016/0001-8708(77)90017-2.
- M. Scheunert, *The Theory of Lie Superalgebras*, Lecture Notes in Math. 716, Springer, Berlin,
  1979, doi:10.1007/bfb0070929.
- V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge Univ. Press, 1990,
  doi:10.1017/cbo9780511626234.
- S. Bouarroudj, P. Grozman, and D. Leites, *Classification of finite dimensional modular Lie
  superalgebras with indecomposable Cartan matrix*, SIGMA **5** (2009), 060,
  doi:10.3842/sigma.2009.060.
- I. M. Musson, *Lie Superalgebras and Enveloping Algebras*, Grad. Stud. Math. 131, AMS, 2012,
  doi:10.1090/gsm/131.
-/

public section

namespace PaperLib.LieSuperalgebra

open _root_.Superalgebra

/-! ### Integral root weights, total parities, and Cartan evaluations -/

section RootWeights

/-- Total `ZMod 2`-parity of an integral root weight `μ : ι →₀ ℤ` relative to a simple-root
parity assignment `parity : ι → ZMod 2`. -/
def rootParity {ι : Type*} (parity : ι → ZMod 2) (μ : ι →₀ ℤ) : ZMod 2 :=
  μ.sum fun i c ↦ (c : ZMod 2) * parity i

/-- Definitional unfolding of `rootParity`. -/
theorem rootParity_def {ι : Type*} (parity : ι → ZMod 2) (μ : ι →₀ ℤ) :
    rootParity parity μ = μ.sum fun i c ↦ (c : ZMod 2) * parity i := by rfl

/-- Total parity of the zero root weight equals `0`. -/
@[simp, grind =]
theorem rootParity_zero {ι : Type*} (parity : ι → ZMod 2) : rootParity parity 0 = 0 := by
  simp [rootParity_def]

/-- Total parity of a singleton weight `Finsupp.single i c`. -/
@[simp, grind =]
theorem rootParity_single {ι : Type*} (parity : ι → ZMod 2) (i : ι) (c : ℤ) :
    rootParity parity (Finsupp.single i c) = (c : ZMod 2) * parity i := by
  rw [rootParity_def, Finsupp.sum_single_index (by simp)]

/-- Total parity is additive on `ι →₀ ℤ`. -/
@[simp, grind =]
theorem rootParity_add {ι : Type*} (parity : ι → ZMod 2) (μ ν : ι →₀ ℤ) :
    rootParity parity (μ + ν) = rootParity parity μ + rootParity parity ν := by
  rw [rootParity_def, rootParity_def, rootParity_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Total parity is invariant under negation in `ι →₀ ℤ`. -/
@[simp, grind =]
theorem rootParity_neg {ι : Type*} (parity : ι → ZMod 2) (μ : ι →₀ ℤ) :
    rootParity parity (-μ) = rootParity parity μ := by
  have h : rootParity parity μ + rootParity parity (-μ) = 0 := by
    rw [← rootParity_add, add_neg_cancel, rootParity_zero]
  have hz : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  exact hz _ _ h

/-- Total parity of an integer scalar multiple `(n : ℕ) • μ`. -/
@[simp, grind =]
theorem rootParity_nsmul {ι : Type*} (parity : ι → ZMod 2) (n : ℕ) (μ : ι →₀ ℤ) :
    rootParity parity (n • μ) = (n : ZMod 2) * rootParity parity μ := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, rootParity_add, ih]; push_cast; ring

/-- Eigenvalue `∑ r, (μ r : K) * A i r` of the Cartan generator `h i` on a weight `μ : ι →₀ ℤ`. -/
def rootWeightEval {K ι : Type*} [CommRing K] (A : Matrix ι ι K) (i : ι) (μ : ι →₀ ℤ) : K :=
  μ.sum fun r c ↦ (c : K) * A i r

/-- Definitional unfolding of `rootWeightEval`. -/
theorem rootWeightEval_def {K ι : Type*} [CommRing K] (A : Matrix ι ι K) (i : ι) (μ : ι →₀ ℤ) :
    rootWeightEval A i μ = μ.sum fun r c ↦ (c : K) * A i r := by rfl

/-- Cartan evaluation at the zero weight vanishes. -/
@[simp, grind =]
theorem rootWeightEval_zero {K ι : Type*} [CommRing K] (A : Matrix ι ι K) (i : ι) :
    rootWeightEval A i 0 = 0 := by
  simp [rootWeightEval_def]

/-- Cartan evaluation at a singleton weight `Finsupp.single r c` equals `(c : K) * A i r`. -/
@[simp, grind =]
theorem rootWeightEval_single {K ι : Type*} [CommRing K] (A : Matrix ι ι K) (i r : ι) (c : ℤ) :
    rootWeightEval A i (Finsupp.single r c) = (c : K) * A i r := by
  rw [rootWeightEval_def, Finsupp.sum_single_index (by simp)]

/-- Cartan evaluation is additive in the weight `μ`. -/
@[simp, grind =]
theorem rootWeightEval_add {K ι : Type*} [CommRing K] (A : Matrix ι ι K) (i : ι) (μ ν : ι →₀ ℤ) :
    rootWeightEval A i (μ + ν) = rootWeightEval A i μ + rootWeightEval A i ν := by
  rw [rootWeightEval_def, rootWeightEval_def, rootWeightEval_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Cartan evaluation negates when the weight is negated. -/
@[simp, grind =]
theorem rootWeightEval_neg {K ι : Type*} [CommRing K] (A : Matrix ι ι K) (i : ι) (μ : ι →₀ ℤ) :
    rootWeightEval A i (-μ) = -rootWeightEval A i μ :=
  eq_neg_of_add_eq_zero_left <| by rw [← rootWeightEval_add, neg_add_cancel, rootWeightEval_zero]

/-- Cartan evaluation of a natural scalar multiple `(n : ℕ) • μ`. -/
@[simp, grind =]
theorem rootWeightEval_nsmul {K ι : Type*} [CommRing K] (A : Matrix ι ι K) (i : ι) (n : ℕ)
    (μ : ι →₀ ℤ) :
    rootWeightEval A i (n • μ) = (n : K) * rootWeightEval A i μ := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, rootWeightEval_add, ih]; push_cast; ring

/-- The simple root `α_i = Finsupp.single i 1` in the root lattice `ι →₀ ℤ`. -/
noncomputable def simpleRoot {ι : Type*} (i : ι) : ι →₀ ℤ := Finsupp.single i 1

/-- Definitional unfolding of `simpleRoot`. -/
theorem simpleRoot_def {ι : Type*} (i : ι) : simpleRoot i = Finsupp.single i 1 := by rfl

/-- Coordinate evaluation of `simpleRoot i` at `j`. -/
@[simp, grind =]
theorem simpleRoot_apply {ι : Type*} [DecidableEq ι] (i j : ι) :
    simpleRoot i j = if i = j then 1 else 0 := Finsupp.single_apply

/-- Total parity of `simpleRoot i` equals `parity i`. -/
@[simp, grind =]
theorem rootParity_simpleRoot {ι : Type*} (parity : ι → ZMod 2) (i : ι) :
    rootParity parity (simpleRoot i) = parity i := by
  simp [simpleRoot_def]

/-- Cartan evaluation of `h i` on `simpleRoot r` equals `A i r`. -/
@[simp, grind =]
theorem rootWeightEval_simpleRoot {K ι : Type*} [CommRing K] (A : Matrix ι ι K) (i r : ι) :
    rootWeightEval A i (simpleRoot r) = A i r := by
  simp [simpleRoot_def]

/-- For distinct indices `j ≠ k`, `simpleRoot j + m • simpleRoot k` is never zero in `ι →₀ ℤ`. -/
theorem simpleRoot_add_nsmul_ne_zero {ι : Type*} {j k : ι} (hjk : j ≠ k) (m : ℕ) :
    simpleRoot j + m • simpleRoot k ≠ 0 := by
  classical
  intro h
  have hj := congrArg (fun μ : ι →₀ ℤ ↦ μ j) h
  simp [simpleRoot_apply, hjk.symm] at hj

end RootWeights

/-! ### Cartan-matrix Lie superalgebra realizations -/

/-- A Lie superalgebra realization `L` of a Cartan matrix `A` and Chevalley parity assignment
`parity : ι → ZMod 2` over a commutative ring `K` (`[CCLL]`), equipped with compatible
`ZMod 2`-supergrading and `(ι →₀ ℤ)`-root-lattice grading. -/
structure CartanLieSuperalgebra (K : Type*) (ι : Type*) (L : Type*)
    [CommRing K] [DecidableEq ι] [AddCommGroup L] [Module K L] where
  /-- The Cartan matrix `A : Matrix ι ι K`. -/
  cartanMatrix : Matrix ι ι K
  /-- The parity assignment `I : ι → ZMod 2` of the simple Chevalley generators. -/
  parity : ι → ZMod 2
  /-- The `ZMod 2`-supergrading `L = L₀ ⊕ L₁`. -/
  superGrading : ZMod 2 → Submodule K L
  /-- Internal direct-sum decomposition witnessing `superGrading`. -/
  [decompositionSuperGrading : DirectSum.Decomposition superGrading]
  /-- The Lie superalgebra structure on `(L, superGrading)`. -/
  [lieSuperalgebra : LieSuperalgebra K superGrading]
  /-- The integral root-lattice `(ι →₀ ℤ)`-grading `L = ⨁_μ L_μ`. -/
  rootSpace : (ι →₀ ℤ) → Submodule K L
  /-- Internal direct-sum decomposition witnessing `rootSpace`. -/
  [decompositionRootSpace : DirectSum.Decomposition rootSpace]
  /-- Positive Chevalley generators `eᵢ⁺ ∈ rootSpace (αᵢ)`. -/
  ePlus : ι → L
  /-- Negative Chevalley generators `eᵢ⁻ ∈ rootSpace (-αᵢ)`. -/
  eMinus : ι → L
  /-- Cartan generators `hᵢ ∈ rootSpace 0`. -/
  h : ι → L
  /-- Compatibility of root spaces with the `ZMod 2`-supergrading. -/
  rootSpace_le_superGrading : ∀ μ : ι →₀ ℤ, rootSpace μ ≤ superGrading (rootParity parity μ)
  /-- `ePlus i` has root weight `αᵢ = Finsupp.single i 1`. -/
  ePlus_mem : ∀ i : ι, ePlus i ∈ rootSpace (simpleRoot i)
  /-- `eMinus i` has root weight `-αᵢ = Finsupp.single i (-1)`. -/
  eMinus_mem : ∀ i : ι, eMinus i ∈ rootSpace (-simpleRoot i)
  /-- `h i` has root weight `0`. -/
  h_mem : ∀ i : ι, h i ∈ rootSpace 0
  /-- The superbracket preserves root-lattice addition: `[L_μ, L_ν] ⊆ L_{μ + ν}`. -/
  bracket_rootSpace_le :
    ∀ {μ ν : ι →₀ ℤ} {x y : L}, x ∈ rootSpace μ → y ∈ rootSpace ν →
      lieSuperalgebra.bracket x y ∈ rootSpace (μ + ν)
  /-- Defining Chevalley relation `[eᵢ⁺, eᵢ⁻] = hᵢ`. -/
  bracket_ePlus_eMinus_same : ∀ i : ι, lieSuperalgebra.bracket (ePlus i) (eMinus i) = h i
  /-- Defining Chevalley relation `[eᵢ⁺, eⱼ⁻] = 0` for `i ≠ j`. -/
  bracket_ePlus_eMinus_ne :
    ∀ {i j : ι}, i ≠ j → lieSuperalgebra.bracket (ePlus i) (eMinus j) = 0
  /-- Commutativity of Cartan generators `[hᵢ, hⱼ] = 0`. -/
  bracket_h_h : ∀ i j : ι, lieSuperalgebra.bracket (h i) (h j) = 0
  /-- Adjoint action of Cartan generators on root spaces:
  `[hᵢ, x] = rootWeightEval cartanMatrix i μ • x`. -/
  bracket_h_of_mem :
    ∀ (i : ι) {μ : ι →₀ ℤ} {x : L}, x ∈ rootSpace μ →
      lieSuperalgebra.bracket (h i) x = rootWeightEval cartanMatrix i μ • x
  /-- Triangular support condition: `rootSpace μ = ⊥` whenever `μ` has both a strictly positive
  and a strictly negative coordinate. -/
  rootSpace_eq_bot_of_mixed :
    ∀ μ : ι →₀ ℤ, (∃ i j : ι, 0 < μ i ∧ μ j < 0) → rootSpace μ = ⊥
  /-- Cartan span condition: `rootSpace 0` is spanned over `K` by `Set.range h`. -/
  rootSpace_zero_eq_span : rootSpace 0 = Submodule.span K (Set.range h)

namespace CartanLieSuperalgebra

attribute [instance] decompositionSuperGrading lieSuperalgebra decompositionRootSpace

section API

variable {K ι L : Type*} [CommRing K] [DecidableEq ι] [AddCommGroup L] [Module K L]
variable (g : CartanLieSuperalgebra K ι L)

/-- The superbracket of `g` as a `K`-bilinear map `L →ₗ[K] L →ₗ[K] L`. -/
abbrev bracket : L →ₗ[K] L →ₗ[K] L := g.lieSuperalgebra.bracket

/-- Definitional unfolding of `CartanLieSuperalgebra.bracket`. -/
theorem bracket_def : g.bracket = g.lieSuperalgebra.bracket := rfl

/-- Each `ePlus i` is homogeneous of parity `g.parity i` in `g.superGrading`. -/
theorem ePlus_mem_superGrading (i : ι) : g.ePlus i ∈ g.superGrading (g.parity i) := by
  have hle := g.rootSpace_le_superGrading (simpleRoot i)
  rw [rootParity_simpleRoot] at hle
  exact hle (g.ePlus_mem i)

/-- Each `eMinus i` is homogeneous of parity `g.parity i` in `g.superGrading`. -/
theorem eMinus_mem_superGrading (i : ι) : g.eMinus i ∈ g.superGrading (g.parity i) := by
  have hle := g.rootSpace_le_superGrading (-simpleRoot i)
  rw [rootParity_neg, rootParity_simpleRoot] at hle
  exact hle (g.eMinus_mem i)

/-- Each `h i` is even in `g.superGrading`. -/
theorem h_mem_superGrading (i : ι) : g.h i ∈ g.superGrading 0 := by
  have hle := g.rootSpace_le_superGrading 0
  rw [rootParity_zero] at hle
  exact hle (g.h_mem i)

/-- A weight `μ : ι →₀ ℤ` is a root of `g` if `μ ≠ 0` and `g.rootSpace μ ≠ ⊥`. -/
def IsRoot (μ : ι →₀ ℤ) : Prop := μ ≠ 0 ∧ g.rootSpace μ ≠ ⊥

/-- Definitional unfolding of `IsRoot`. -/
theorem isRoot_def (μ : ι →₀ ℤ) : g.IsRoot μ = (μ ≠ 0 ∧ g.rootSpace μ ≠ ⊥) := by rfl

/-- Characterization of `IsRoot`. -/
@[grind =]
theorem isRoot_iff {μ : ι →₀ ℤ} : g.IsRoot μ ↔ μ ≠ 0 ∧ g.rootSpace μ ≠ ⊥ := by exact Iff.rfl

/-- If `g.ePlus i ≠ 0`, then `simpleRoot i` is a root of `g`. -/
theorem isRoot_simpleRoot_of_ne_zero {i : ι} (hi : g.ePlus i ≠ 0) : g.IsRoot (simpleRoot i) := by
  refine ⟨?_, fun hbot ↦ hi ?_⟩
  · intro h0
    have h1 := congrArg (fun μ : ι →₀ ℤ ↦ μ i) h0
    simp [simpleRoot_apply] at h1
  · exact (Submodule.mem_bot K).mp (hbot ▸ g.ePlus_mem i)

/-- For distinct indices `j ≠ k`, the `α_k`-root-string bound `B_{kj}` through `α_j`, valued in
`ℕ∞ = WithTop ℕ`. -/
noncomputable def rootStringSup (k j : ι) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | g.IsRoot (simpleRoot j + m • simpleRoot k)})

/-- Definitional unfolding of `rootStringSup`. -/
theorem rootStringSup_def (k j : ι) :
    g.rootStringSup k j =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | g.IsRoot (simpleRoot j + m • simpleRoot k)}) := by
  rfl

/-- If `simpleRoot j + m • simpleRoot k` is a root, then `(m : ℕ∞) ≤ g.rootStringSup k j`. -/
theorem le_rootStringSup_of_isRoot {k j : ι} {m : ℕ}
    (hm : g.IsRoot (simpleRoot j + m • simpleRoot k)) :
    (m : ℕ∞) ≤ g.rootStringSup k j :=
  le_sSup ⟨m, hm, rfl⟩

/-- If `g.rootStringSup k j < (m : ℕ∞)`, then `simpleRoot j + m • simpleRoot k` is not a root. -/
theorem not_isRoot_of_rootStringSup_lt {k j : ι} {m : ℕ}
    (hm : g.rootStringSup k j < (m : ℕ∞)) :
    ¬ g.IsRoot (simpleRoot j + m • simpleRoot k) := fun hroot ↦
  (not_lt_of_ge (g.le_rootStringSup_of_isRoot hroot)) hm

/-- If `g.rootStringSup k j = (N : ℕ∞)`, then `simpleRoot j + (N + 1) • simpleRoot k` is not a
root. -/
theorem not_isRoot_succ_of_rootStringSup_eq {k j : ι} {N : ℕ}
    (hN : g.rootStringSup k j = (N : ℕ∞)) :
    ¬ g.IsRoot (simpleRoot j + (N + 1) • simpleRoot k) :=
  g.not_isRoot_of_rootStringSup_lt (by rw [hN]; exact_mod_cast Nat.lt_succ_self N)

/-- If `g.rootStringSup k j = (N : ℕ∞)` and `j ≠ k`, the root space
`g.rootSpace (simpleRoot j + (N + 1) • simpleRoot k)` vanishes. -/
theorem rootSpace_succ_eq_bot_of_rootStringSup_eq {k j : ι} (hkj : j ≠ k) {N : ℕ}
    (hN : g.rootStringSup k j = (N : ℕ∞)) :
    g.rootSpace (simpleRoot j + (N + 1) • simpleRoot k) = ⊥ := by
  have hnot := g.not_isRoot_succ_of_rootStringSup_eq hN
  rw [isRoot_iff, not_and_or] at hnot
  rcases hnot with hzero | hbot
  · exact absurd (simpleRoot_add_nsmul_ne_zero hkj (N + 1)) hzero
  · simpa using hbot

/-- If `g.rootStringSup k j = (N : ℕ∞)` and `j ≠ k`, then `g.bracket (g.ePlus k) v = 0` for
every `v ∈ g.rootSpace (simpleRoot j + N • simpleRoot k)`. -/
theorem bracket_ePlus_eq_zero_of_rootStringSup_eq {k j : ι} (hkj : j ≠ k) {N : ℕ}
    (hN : g.rootStringSup k j = (N : ℕ∞))
    {v : L} (hv : v ∈ g.rootSpace (simpleRoot j + N • simpleRoot k)) :
    g.bracket (g.ePlus k) v = 0 := by
  have hmem := g.bracket_rootSpace_le (g.ePlus_mem k) hv
  have hwt : simpleRoot k + (simpleRoot j + N • simpleRoot k) =
      simpleRoot j + (N + 1) • simpleRoot k := by
    rw [succ_nsmul]; abel
  rw [hwt, g.rootSpace_succ_eq_bot_of_rootStringSup_eq hkj hN] at hmem
  exact (Submodule.mem_bot K).mp hmem

/-- For `j ≠ k`, the root space `g.rootSpace (simpleRoot j - simpleRoot k)` is trivial. -/
theorem rootSpace_simpleRoot_sub_eq_bot {k j : ι} (hkj : j ≠ k) :
    g.rootSpace (simpleRoot j - simpleRoot k) = ⊥ := by
  refine g.rootSpace_eq_bot_of_mixed (simpleRoot j - simpleRoot k) ⟨j, k, ?_, ?_⟩
  · simp [simpleRoot_apply, hkj.symm]
  · simp [simpleRoot_apply, hkj]

/-- For `j ≠ k` and `v ∈ g.rootSpace (simpleRoot j)`, `[e_k^-, v] = 0`. -/
theorem bracket_eMinus_eq_zero_of_mem_simpleRoot {k j : ι} (hkj : j ≠ k) {v : L}
    (hv : v ∈ g.rootSpace (simpleRoot j)) :
    g.bracket (g.eMinus k) v = 0 := by
  have hmem := g.bracket_rootSpace_le (g.eMinus_mem k) hv
  rw [neg_add_eq_sub, g.rootSpace_simpleRoot_sub_eq_bot hkj] at hmem
  exact (Submodule.mem_bot K).mp hmem

/-- Applying `ePlus k` moves a weight-`μ` element into `g.rootSpace (μ + simpleRoot k)`. -/
theorem bracket_ePlus_mem {k : ι} {μ : ι →₀ ℤ} {v : L} (hv : v ∈ g.rootSpace μ) :
    g.bracket (g.ePlus k) v ∈ g.rootSpace (μ + simpleRoot k) := by
  rw [add_comm μ (simpleRoot k)]
  exact g.bracket_rootSpace_le (g.ePlus_mem k) hv

/-- Applying `eMinus k` moves a weight-`(μ + simpleRoot k)` element into `g.rootSpace μ`. -/
theorem bracket_eMinus_mem {k : ι} {μ : ι →₀ ℤ} {v : L}
    (hv : v ∈ g.rootSpace (μ + simpleRoot k)) :
    g.bracket (g.eMinus k) v ∈ g.rootSpace μ := by
  have hmem := g.bracket_rootSpace_le (g.eMinus_mem k) hv
  rwa [show -simpleRoot k + (μ + simpleRoot k) = μ by abel] at hmem

/-- Graded Jacobi identity specialized to `(g.ePlus k, g.eMinus k, v)` for `v ∈ g.rootSpace μ`. -/
theorem bracket_ePlus_bracket_eMinus_sub (k : ι) {μ : ι →₀ ℤ} {v : L}
    (hv : v ∈ g.rootSpace μ) :
    g.bracket (g.ePlus k) (g.bracket (g.eMinus k) v) -
        koszulSign (g.parity k) (g.parity k) • g.bracket (g.eMinus k) (g.bracket (g.ePlus k) v) =
      rootWeightEval g.cartanMatrix k μ • v := by
  have hjac := g.lieSuperalgebra.bracket_jacobi v
    (g.ePlus_mem_superGrading k) (g.eMinus_mem_superGrading k)
  rw [g.bracket_ePlus_eMinus_same k, g.bracket_h_of_mem k hv] at hjac
  exact sub_eq_of_eq_add hjac

/-- Scalar version of the graded Jacobi Chevalley identity on `g.rootSpace (α_j + m α_k)`:
`[e_k^+, [e_k^-, v]] - (-1)^{i_k} [e_k^-, [e_k^+, v]] = (A_{kj} + m A_{kk}) v`. -/
theorem bracket_ePlus_bracket_eMinus_rootString {k j : ι} (m : ℕ) {v : L}
    (hv : v ∈ g.rootSpace (simpleRoot j + m • simpleRoot k)) :
    g.bracket (g.ePlus k) (g.bracket (g.eMinus k) v) -
        koszulSign (g.parity k) (g.parity k) • g.bracket (g.eMinus k) (g.bracket (g.ePlus k) v) =
      (g.cartanMatrix k j + (m : K) * g.cartanMatrix k k) • v := by
  have h := g.bracket_ePlus_bracket_eMinus_sub k hv
  simpa only [rootWeightEval_add, rootWeightEval_nsmul, rootWeightEval_simpleRoot] using h

end API

end CartanLieSuperalgebra

end PaperLib.LieSuperalgebra
