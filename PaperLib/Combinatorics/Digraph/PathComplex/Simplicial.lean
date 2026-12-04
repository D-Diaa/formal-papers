/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.PathComplex.RegularPath

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Simplicial Face and Degeneracy Operators on Path Spaces

Unsigned Curtis simplicial face maps $\delta_i$ and degeneracy maps $s_j$ on real path spaces
$\Lambda_n(V)$ over an arbitrary vertex type `V`, their complete classical simplicial identities,
and their annihilation in the Grigor'yan--Lin--Muranov--Yau regular quotient $\mathcal{R}_*(V)$,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PathComplex.simplicialFaceSucc`: positive-degree unsigned $i$-th simplicial face operator
  $\delta_i \colon \Lambda_{m+1}(V) \to \Lambda_m(V)$.
- `PathComplex.simplicialFace`: $\mathbb{N}$-indexed unsigned $i$-th simplicial face operator
  $\delta_i \colon \Lambda_n(V) \to \Lambda_{n-1}(V)$, sending $0$-paths to `emptyPath`.
- `PathComplex.simplicialDegeneracy`: $j$-th simplicial degeneracy operator
  $s_j \colon \Lambda_n(V) \to \Lambda_{n+1}(V)$ duplicating vertex $j$.

## Main results

- `PathComplex.not_isRegularPath_degeneracy`,
  `PathComplex.simplicialDegeneracy_mem_irregularSubmodule`,
  `PathComplex.regularProj_comp_simplicialDegeneracy`: degeneracy images are irregular and vanish
  under `regularProj`.
- `PathComplex.simplicialFaceSucc_comp_simplicialFaceSucc`,
  `PathComplex.simplicialFace_comp_simplicialFace`: first simplicial identity
  $\delta_i \circ \delta_j = \delta_{j-1} \circ \delta_i$ for $i < j$.
- `PathComplex.simplicialFaceSucc_comp_simplicialDegeneracy_of_lt`,
  `PathComplex.simplicialFaceSucc_comp_simplicialDegeneracy_castSucc`,
  `PathComplex.simplicialFaceSucc_comp_simplicialDegeneracy_succ`,
  `PathComplex.simplicialFaceSucc_comp_simplicialDegeneracy_of_gt`,
  `PathComplex.simplicialFace_comp_simplicialDegeneracy_of_lt`,
  `PathComplex.simplicialFace_comp_simplicialDegeneracy_castSucc`,
  `PathComplex.simplicialFace_comp_simplicialDegeneracy_succ`,
  `PathComplex.simplicialFace_comp_simplicialDegeneracy_of_gt`: second simplicial identity for
  $\delta_i \circ s_j$ across all four index regimes.
- `PathComplex.simplicialDegeneracy_comp_simplicialDegeneracy`: third simplicial identity
  $s_i \circ s_j = s_{j+1} \circ s_i$ for $i \le j$.
- `PathComplex.simplicialDegeneracy_fin_three_ne_zero`,
  `PathComplex.regularProj_simplicialDegeneracy_fin_three`,
  `PathComplex.simplicialFaceSucc_fin_three_middle`: concrete three-vertex evaluation witnesses.

## References

- E. B. Curtis, *Simplicial homotopy theory*, Adv. Math. **6** (1971), 107–209,
  doi:10.1016/0001-8708(71)90015-6.
- A. Grigor'yan, Y. Lin, Yu. V. Muranov, and S.-T. Yau, *Cohomology of digraphs and
  (undirected) graphs*, Asian J. Math. **19** (2015), 887–932,
  doi:10.4310/ajm.2015.v19.n5.a5.
- A. Grigor'yan, Y. Lin, Yu. V. Muranov, and S.-T. Yau, *Path complexes and their homologies*,
  J. Math. Sci. **248** (2020), 564–599, doi:10.1007/s10958-020-04897-9.

## Tags

path complex, simplicial identities, face operator, degeneracy operator, regular path space
-/

public section

namespace PathComplex

/-! ### Unsigned simplicial face and degeneracy operators -/

/-- Unsigned $i$-th simplicial face operator $\delta_i \colon \Lambda_{m+1}(V) \to \Lambda_m(V)$
in positive degrees, sending $e_p \mapsto e_{p \circ \mathrm{succAbove}_i}$. -/
@[expose] noncomputable def simplicialFaceSucc (V : Type*) (m : ℕ) (i : Fin (m + 2)) :
    PathSpace V (m + 1) →ₗ[ℝ] PathSpace V m :=
  Finsupp.llift (PathSpace V m) ℝ ℝ (Fin (m + 2) → V) fun p ↦ elemPath (p ∘ i.succAbove)

/-- Definitional unfolding of `PathComplex.simplicialFaceSucc`. -/
theorem simplicialFaceSucc_def (V : Type*) (m : ℕ) (i : Fin (m + 2)) :
    simplicialFaceSucc V m i =
      Finsupp.llift (PathSpace V m) ℝ ℝ (Fin (m + 2) → V) fun p ↦ elemPath (p ∘ i.succAbove) := rfl

/-- Evaluation of `PathComplex.simplicialFaceSucc` on an elementary path `elemPath p`. -/
@[simp, grind =]
theorem simplicialFaceSucc_elemPath (V : Type*) (m : ℕ) (i : Fin (m + 2)) (p : Fin (m + 2) → V) :
    simplicialFaceSucc V m i (elemPath p) = elemPath (p ∘ i.succAbove) := by
  rw [simplicialFaceSucc_def, llift_elemPath]

/-- Unsigned $i$-th simplicial face operator $\delta_i \colon \Lambda_n(V) \to \Lambda_{n-1}(V)$,
sending $e_p \mapsto e_{p \circ \mathrm{succAbove}_i}$ for $n = m + 1$ and $e_p \mapsto e_\emptyset$
for $n = 0$. -/
@[expose] noncomputable def simplicialFace (V : Type*) :
    (n : ℕ) → Fin (n + 1) → PathSpace V n →ₗ[ℝ] PathSpaceAt V ((n : ℤ) - 1)
  | 0, _ =>
      (pathSpaceAtCast (by decide : Int.negSucc 0 = ((0 : ℕ) : ℤ) - 1)).toLinearMap.comp
        ((pathSpaceAtNegOne V).toLinearMap.comp
          (Finsupp.llift (EmptyPathSpace V) ℝ ℝ (Fin 1 → V) fun _ ↦ emptyPath V))
  | m + 1, i =>
      (pathSpaceAtSuccSubOne V m).toLinearMap.comp (simplicialFaceSucc V m i)

/-- Definitional unfolding of `PathComplex.simplicialFace` in degree `0`. -/
theorem simplicialFace_zero_def (V : Type*) (i : Fin 1) :
    simplicialFace V 0 i =
      (pathSpaceAtCast (by decide : Int.negSucc 0 = ((0 : ℕ) : ℤ) - 1)).toLinearMap.comp
        ((pathSpaceAtNegOne V).toLinearMap.comp
          (Finsupp.llift (EmptyPathSpace V) ℝ ℝ (Fin 1 → V) fun _ ↦ emptyPath V)) := rfl

/-- Definitional unfolding of `PathComplex.simplicialFace` in positive degrees `m + 1`. -/
theorem simplicialFace_succ_def (V : Type*) (m : ℕ) (i : Fin (m + 2)) :
    simplicialFace V (m + 1) i =
      (pathSpaceAtSuccSubOne V m).toLinearMap.comp (simplicialFaceSucc V m i) := rfl

/-- In degree `0`, every elementary `0`-path maps under `PathComplex.simplicialFace` to
`emptyPath V`. -/
@[grind =]
theorem simplicialFace_zero_elemPath (V : Type*) (i : Fin 1) (p : Fin 1 → V) :
    simplicialFace V 0 i (elemPath p) = emptyPath V := by
  rw [simplicialFace_zero_def, LinearMap.comp_apply, LinearMap.comp_apply, llift_elemPath]
  rfl

/-- Evaluation of `PathComplex.simplicialFace` in degree `m + 1` on `elemPath p`. -/
@[grind =]
theorem simplicialFace_succ_elemPath (V : Type*) (m : ℕ) (i : Fin (m + 2)) (p : Fin (m + 2) → V) :
    simplicialFace V (m + 1) i (elemPath p) =
      pathSpaceAtSuccSubOne V m (elemPath (p ∘ i.succAbove)) := by
  rw [simplicialFace_succ_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    simplicialFaceSucc_elemPath]

/-- Transporting `PathComplex.simplicialFace V (m + 1) i` back to `PathSpace V m` via
`pathSpaceAtSuccSubOne` recovers `PathComplex.simplicialFaceSucc V m i`. -/
@[simp↓, grind =]
theorem pathSpaceAtSuccSubOne_symm_comp_simplicialFace (V : Type*) (m : ℕ) (i : Fin (m + 2)) :
    (pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (simplicialFace V (m + 1) i) =
      simplicialFaceSucc V m i := by
  ext ξ; simp [simplicialFace_succ_def]

/-- The $j$-th simplicial degeneracy operator $s_j \colon \Lambda_n(V) \to \Lambda_{n+1}(V)$,
duplicating vertex $p_j$ via `j.castSucc.insertNth (p j) p`. -/
@[expose] noncomputable def simplicialDegeneracy (V : Type*) (n : ℕ) (j : Fin (n + 1)) :
    PathSpace V n →ₗ[ℝ] PathSpace V (n + 1) :=
  Finsupp.llift (PathSpace V (n + 1)) ℝ ℝ (Fin (n + 1) → V)
    fun p ↦ elemPath (j.castSucc.insertNth (p j) p)

/-- Definitional unfolding of `PathComplex.simplicialDegeneracy`. -/
theorem simplicialDegeneracy_def (V : Type*) (n : ℕ) (j : Fin (n + 1)) :
    simplicialDegeneracy V n j =
      Finsupp.llift (PathSpace V (n + 1)) ℝ ℝ (Fin (n + 1) → V)
        fun p ↦ elemPath (j.castSucc.insertNth (p j) p) := rfl

/-- Evaluation of `PathComplex.simplicialDegeneracy` on an elementary path `elemPath p`. -/
@[simp, grind =]
theorem simplicialDegeneracy_elemPath (V : Type*) (n : ℕ) (j : Fin (n + 1))
    (p : Fin (n + 1) → V) :
    simplicialDegeneracy V n j (elemPath p) = elemPath (j.castSucc.insertNth (p j) p) := by
  rw [simplicialDegeneracy_def, llift_elemPath]

/-! ### Irregularity and regular quotient annihilation -/

/-- Every degenerate path `j.castSucc.insertNth (p j) p` has equal vertices at $j$ and $j + 1$,
and hence is not regular. -/
theorem not_isRegularPath_degeneracy {V : Type*} {n : ℕ}
    (p : Fin (n + 1) → V) (j : Fin (n + 1)) :
    ¬ IsRegularPath (j.castSucc.insertNth (p j) p) := by
  intro hreg
  have h1 : Fin.insertNth (α := fun _ : Fin (n + 2) ↦ V) j.castSucc (p j) p j.castSucc = p j :=
    Fin.insertNth_apply_same (α := fun _ : Fin (n + 2) ↦ V) j.castSucc (p j) p
  have h2 : Fin.insertNth (α := fun _ : Fin (n + 2) ↦ V) j.castSucc (p j) p j.succ = p j := by
    rw [← Fin.succAbove_castSucc_self j]
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 2) ↦ V) j.castSucc (p j) p j
  exact hreg j (h1.trans h2.symm)

/-- The image of `simplicialDegeneracy V n j` is contained in `irregularSubmodule V (n + 1)`. -/
theorem simplicialDegeneracy_mem_irregularSubmodule (V : Type*) (n : ℕ) (j : Fin (n + 1))
    (ξ : PathSpace V n) :
    simplicialDegeneracy V n j ξ ∈ irregularSubmodule V (n + 1) := by
  induction ξ using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | single p a =>
    rw [single_eq_smul_elemPath p a, map_smul, simplicialDegeneracy_elemPath]
    exact Submodule.smul_mem _ _
      (elemPath_mem_irregularSubmodule_of_not (not_isRegularPath_degeneracy p j))

/-- Every simplicial degeneracy map induces the zero map $\pi_{n+1} \circ s_j = 0$ on the regular
quotient space $\mathcal{R}_{n+1}(V)$. -/
@[simp, grind =]
theorem regularProj_comp_simplicialDegeneracy (V : Type*) (n : ℕ) (j : Fin (n + 1)) :
    (regularProj V (n + 1)).comp (simplicialDegeneracy V n j) = 0 :=
  pathSpace_linearMap_ext fun p ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, simplicialDegeneracy_elemPath,
      regularProj_elemPath_of_not_isRegularPath (not_isRegularPath_degeneracy p j)]

/-! ### Tuple combinatorics and the three classical simplicial identities -/

private theorem succAbove_comp_succAbove_of_lt {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    j.succAbove ∘ (⟨i.val, by omega⟩ : Fin (m + 1)).succAbove =
      i.succAbove ∘ (⟨j.val - 1, by omega⟩ : Fin (m + 1)).succAbove := by
  ext k
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- First simplicial identity $\delta_i \circ \delta_j = \delta_{j-1} \circ \delta_i$ in positive
target degrees (`simplicialFaceSucc`). -/
theorem simplicialFaceSucc_comp_simplicialFaceSucc (V : Type*) (m : ℕ)
    {i j : Fin (m + 3)} (hij : i < j) :
    (simplicialFaceSucc V m ⟨i.val, by omega⟩).comp (simplicialFaceSucc V (m + 1) j) =
      (simplicialFaceSucc V m ⟨j.val - 1, by omega⟩).comp (simplicialFaceSucc V (m + 1) i) :=
  pathSpace_linearMap_ext fun p ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, simplicialFaceSucc_elemPath]
    congr 1
    rw [Function.comp_assoc, succAbove_comp_succAbove_of_lt hij, ← Function.comp_assoc]

/-- First simplicial identity $\delta_i \circ \delta_j = \delta_{j-1} \circ \delta_i$ for all
$m \ge 0$ and $0 \le i < j \le m + 1$. -/
theorem simplicialFace_comp_simplicialFace (V : Type*) (m : ℕ)
    {i j : Fin (m + 2)} (hij : i < j) :
    (simplicialFace V m ⟨i.val, by omega⟩).comp
        ((pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (simplicialFace V (m + 1) j)) =
      (simplicialFace V m ⟨j.val - 1, by omega⟩).comp
        ((pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (simplicialFace V (m + 1) i)) := by
  refine pathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    simplicialFace_succ_elemPath, pathSpaceAtSuccSubOne_symm_self]
  rcases m with _ | k
  · rw [simplicialFace_zero_elemPath, simplicialFace_zero_elemPath]
  · simp only [simplicialFace_succ_elemPath]
    congr 2
    rw [Function.comp_assoc, succAbove_comp_succAbove_of_lt hij, ← Function.comp_assoc]

private theorem insertNth_apply_succAbove_nondep {V : Type*} {n : ℕ}
    (i : Fin (n + 2)) (a : V) (p : Fin (n + 1) → V) (k : Fin (n + 1)) :
    Fin.insertNth (α := fun _ ↦ V) i a p (i.succAbove k) = p k :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ V) i a p k

private theorem insertNth_apply_same_nondep {V : Type*} {n : ℕ}
    (i : Fin (n + 2)) (a : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) i a p i = a :=
  Fin.insertNth_apply_same (α := fun _ ↦ V) i a p

private theorem insertNth_comp_succAbove_succ {V : Type*} {n : ℕ}
    (j : Fin (n + 1)) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) j.castSucc (p j) p ∘ j.succ.succAbove = p := by
  ext t
  simp only [Function.comp_apply]
  rcases lt_trichotomy t j with hlt | rfl | hgt
  · have hsucc : j.succ.succAbove t = j.castSucc.succAbove t := by
      rw [Fin.succAbove_succ_of_le _ _ hlt.le, Fin.succAbove_castSucc_of_lt _ _ hlt]
    rw [hsucc, insertNth_apply_succAbove_nondep]
  · rw [Fin.succAbove_succ_self, insertNth_apply_same_nondep]
  · have hsucc : j.succ.succAbove t = j.castSucc.succAbove t := by
      rw [Fin.succAbove_succ_of_lt _ _ hgt, Fin.succAbove_castSucc_of_le _ _ hgt.le]
    rw [hsucc, insertNth_apply_succAbove_nondep]

private theorem insertNth_comp_succAbove_gen {V : Type*} {m : ℕ}
    {j : Fin (m + 2)} {j' : Fin (m + 1)} {i : Fin (m + 3)} {i' : Fin (m + 2)}
    (hp : i'.succAbove j' = j)
    (hi : i.succAbove j'.castSucc = j.castSucc)
    (hcomm : ∀ s : Fin (m + 1), i.succAbove (j'.castSucc.succAbove s) =
      j.castSucc.succAbove (i'.succAbove s))
    (p : Fin (m + 2) → V) :
    Fin.insertNth (α := fun _ ↦ V) j.castSucc (p j) p ∘ i.succAbove =
      Fin.insertNth (α := fun _ ↦ V) j'.castSucc ((p ∘ i'.succAbove) j') (p ∘ i'.succAbove) := by
  have hpj : (p ∘ i'.succAbove) j' = p j := by rw [Function.comp_apply, hp]
  rw [hpj]
  ext t
  simp only [Function.comp_apply]
  rcases eq_or_ne t j'.castSucc with rfl | hne
  · rw [insertNth_apply_same_nondep, hi, insertNth_apply_same_nondep]
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [insertNth_apply_succAbove_nondep, hcomm s, insertNth_apply_succAbove_nondep,
      Function.comp_apply]

private theorem insertNth_comp_succAbove_of_lt {V : Type*} {m : ℕ}
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : i < j.castSucc) (p : Fin (m + 2) → V) :
    Fin.insertNth (α := fun _ ↦ V) j.castSucc (p j) p ∘ i.succAbove =
      Fin.insertNth (α := fun _ ↦ V)
        (⟨j.val - 1, by
          have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩ :
            Fin (m + 1)).castSucc
        ((p ∘ (⟨i.val, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩ :
            Fin (m + 2)).succAbove)
          ⟨j.val - 1, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩)
        (p ∘ (⟨i.val, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩ :
            Fin (m + 2)).succAbove) := by
  have : i.val < j.val := by
    have h := Fin.lt_def.mp hij; rwa [Fin.val_castSucc] at h
  let j' : Fin (m + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
  let i' : Fin (m + 2) := ⟨i.val, by have := j.isLt; omega⟩
  refine insertNth_comp_succAbove_gen (j' := j') (i' := i') ?_ ?_ (fun s ↦ ?_) p
  · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with hlt <;> simp only [Fin.ext_iff, Fin.val_succ, j', i'] at * <;> omega
  · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with hlt <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, j'] at * <;>
      omega
  · simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, j', i'] at * <;> omega

private theorem insertNth_comp_succAbove_of_gt {V : Type*} {m : ℕ}
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : j.succ < i) (p : Fin (m + 2) → V) :
    Fin.insertNth (α := fun _ ↦ V) j.castSucc (p j) p ∘ i.succAbove =
      Fin.insertNth (α := fun _ ↦ V)
        (⟨j.val, by
          have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩ :
            Fin (m + 1)).castSucc
        ((p ∘ (⟨i.val - 1, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩ :
            Fin (m + 2)).succAbove)
          ⟨j.val, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩)
        (p ∘ (⟨i.val - 1, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩ :
            Fin (m + 2)).succAbove) := by
  have : j.val + 1 < i.val := by
    have h := Fin.lt_def.mp hij; rwa [Fin.val_succ] at h
  let j' : Fin (m + 1) := ⟨j.val, by have := i.isLt; omega⟩
  let i' : Fin (m + 2) := ⟨i.val - 1, by have := i.isLt; omega⟩
  refine insertNth_comp_succAbove_gen (j' := j') (i' := i') ?_ ?_ (fun s ↦ ?_) p
  · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with hlt <;> simp only [Fin.ext_iff, j', i'] at * <;> first | rfl | omega
  · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with hlt <;> simp only [Fin.ext_iff, j'] at * <;> first | rfl | omega
  · simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, j', i'] at * <;> omega

/-- Second simplicial identity (`i < j` branch, `simplicialFaceSucc`):
$\delta_i \circ s_j = s_{j-1} \circ \delta_i$. -/
theorem simplicialFaceSucc_comp_simplicialDegeneracy_of_lt (V : Type*) (m : ℕ)
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : i < j.castSucc) :
    (simplicialFaceSucc V (m + 1) i).comp (simplicialDegeneracy V (m + 1) j) =
      (simplicialDegeneracy V m
          ⟨j.val - 1, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩).comp
        (simplicialFaceSucc V m
          ⟨i.val, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩) :=
  pathSpace_linearMap_ext fun p ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, simplicialDegeneracy_elemPath,
      simplicialFaceSucc_elemPath]
    exact congrArg elemPath (insertNth_comp_succAbove_of_lt hij p)

/-- Second simplicial identity (`i = j` branch, `simplicialFaceSucc`):
$\delta_j \circ s_j = \mathrm{id}$. -/
@[simp, grind =]
theorem simplicialFaceSucc_comp_simplicialDegeneracy_castSucc (V : Type*) (n : ℕ)
    (j : Fin (n + 1)) :
    (simplicialFaceSucc V n j.castSucc).comp (simplicialDegeneracy V n j) = LinearMap.id :=
  pathSpace_linearMap_ext fun p ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
      simplicialDegeneracy_elemPath, simplicialFaceSucc_elemPath, Fin.insertNth_comp_succAbove]

/-- Second simplicial identity (`i = j + 1` branch, `simplicialFaceSucc`):
$\delta_{j+1} \circ s_j = \mathrm{id}$. -/
@[simp, grind =]
theorem simplicialFaceSucc_comp_simplicialDegeneracy_succ (V : Type*) (n : ℕ)
    (j : Fin (n + 1)) :
    (simplicialFaceSucc V n j.succ).comp (simplicialDegeneracy V n j) = LinearMap.id :=
  pathSpace_linearMap_ext fun p ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
      simplicialDegeneracy_elemPath, simplicialFaceSucc_elemPath, insertNth_comp_succAbove_succ]

/-- Second simplicial identity (`i > j + 1` branch, `simplicialFaceSucc`):
$\delta_i \circ s_j = s_j \circ \delta_{i-1}$. -/
theorem simplicialFaceSucc_comp_simplicialDegeneracy_of_gt (V : Type*) (m : ℕ)
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : j.succ < i) :
    (simplicialFaceSucc V (m + 1) i).comp (simplicialDegeneracy V (m + 1) j) =
      (simplicialDegeneracy V m
          ⟨j.val, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩).comp
        (simplicialFaceSucc V m
          ⟨i.val - 1, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩) :=
  pathSpace_linearMap_ext fun p ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, simplicialDegeneracy_elemPath,
      simplicialFaceSucc_elemPath]
    exact congrArg elemPath (insertNth_comp_succAbove_of_gt hij p)

/-- Second simplicial identity (`i < j` branch, `simplicialFace` in positive degree $n = m + 1$):
$\delta_i \circ s_j = s_{j-1} \circ \delta_i$. -/
theorem simplicialFace_comp_simplicialDegeneracy_of_lt (V : Type*) (m : ℕ)
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : i < j.castSucc) :
    (pathSpaceAtSuccSubOne V (m + 1)).symm.toLinearMap.comp
        ((simplicialFace V (m + 2) i).comp (simplicialDegeneracy V (m + 1) j)) =
      (simplicialDegeneracy V m
          ⟨j.val - 1, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩).comp
        ((pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp
          (simplicialFace V (m + 1)
            ⟨i.val, by
              have := j.isLt; have h := Fin.lt_def.mp hij
              rw [Fin.val_castSucc] at h; omega⟩)) := by
  rw [← LinearMap.comp_assoc, pathSpaceAtSuccSubOne_symm_comp_simplicialFace,
    pathSpaceAtSuccSubOne_symm_comp_simplicialFace]
  exact simplicialFaceSucc_comp_simplicialDegeneracy_of_lt V m hij

/-- Second simplicial identity (`i = j` branch, `simplicialFace`):
$\delta_j \circ s_j = \mathrm{id}$. -/
theorem simplicialFace_comp_simplicialDegeneracy_castSucc (V : Type*) (n : ℕ)
    (j : Fin (n + 1)) :
    (pathSpaceAtSuccSubOne V n).symm.toLinearMap.comp
        ((simplicialFace V (n + 1) j.castSucc).comp (simplicialDegeneracy V n j)) =
      LinearMap.id := by
  rw [← LinearMap.comp_assoc, pathSpaceAtSuccSubOne_symm_comp_simplicialFace,
    simplicialFaceSucc_comp_simplicialDegeneracy_castSucc]

/-- Second simplicial identity (`i = j + 1` branch, `simplicialFace`):
$\delta_{j+1} \circ s_j = \mathrm{id}$. -/
theorem simplicialFace_comp_simplicialDegeneracy_succ (V : Type*) (n : ℕ)
    (j : Fin (n + 1)) :
    (pathSpaceAtSuccSubOne V n).symm.toLinearMap.comp
        ((simplicialFace V (n + 1) j.succ).comp (simplicialDegeneracy V n j)) =
      LinearMap.id := by
  rw [← LinearMap.comp_assoc, pathSpaceAtSuccSubOne_symm_comp_simplicialFace,
    simplicialFaceSucc_comp_simplicialDegeneracy_succ]

/-- Second simplicial identity (`i > j + 1` branch, `simplicialFace` in positive degree
$n = m + 1$): $\delta_i \circ s_j = s_j \circ \delta_{i-1}$. -/
theorem simplicialFace_comp_simplicialDegeneracy_of_gt (V : Type*) (m : ℕ)
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : j.succ < i) :
    (pathSpaceAtSuccSubOne V (m + 1)).symm.toLinearMap.comp
        ((simplicialFace V (m + 2) i).comp (simplicialDegeneracy V (m + 1) j)) =
      (simplicialDegeneracy V m
          ⟨j.val, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩).comp
        ((pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp
          (simplicialFace V (m + 1)
            ⟨i.val - 1, by
              have := i.isLt; have h := Fin.lt_def.mp hij
              rw [Fin.val_succ] at h; omega⟩)) := by
  rw [← LinearMap.comp_assoc, pathSpaceAtSuccSubOne_symm_comp_simplicialFace,
    pathSpaceAtSuccSubOne_symm_comp_simplicialFace]
  exact simplicialFaceSucc_comp_simplicialDegeneracy_of_gt V m hij

private theorem insertNth_apply_below_nondep {V : Type*} {n : ℕ}
    {i j : Fin (n + 1)} (h : i ≤ j) (a : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) i.castSucc a p j.succ = p j := by
  rw [← Fin.succAbove_castSucc_of_le i j h, insertNth_apply_succAbove_nondep]

private theorem insertNth_apply_above_nondep {V : Type*} {n : ℕ}
    {i j : Fin (n + 1)} (h : i < j) (a : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) j.castSucc a p i.castSucc = p i := by
  rw [← Fin.succAbove_castSucc_of_lt j i h, insertNth_apply_succAbove_nondep]

private theorem succAbove_comm_of_le {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (s : Fin (n + 1)) :
    j.succ.castSucc.succAbove (i.castSucc.succAbove s) =
      i.castSucc.castSucc.succAbove (j.castSucc.succAbove s) := by
  have : i.val ≤ j.val := hij
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private theorem insertNth_castSucc_comm {V : Type*} {n : ℕ}
    {i j : Fin (n + 1)} (hij : i ≤ j) (a b : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) i.castSucc.castSucc a
        (Fin.insertNth (α := fun _ ↦ V) j.castSucc b p) =
      Fin.insertNth (α := fun _ ↦ V) j.succ.castSucc b
        (Fin.insertNth (α := fun _ ↦ V) i.castSucc a p) := by
  ext x
  rcases eq_or_ne x i.castSucc.castSucc with rfl | hne
  · rw [insertNth_apply_same_nondep]
    have hsucc : j.succ.castSucc.succAbove i.castSucc = i.castSucc.castSucc :=
      Fin.succAbove_castSucc_of_lt j.succ i.castSucc (Fin.castSucc_lt_succ_iff.mpr hij)
    rw [← hsucc, insertNth_apply_succAbove_nondep, insertNth_apply_same_nondep]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [insertNth_apply_succAbove_nondep]
    rcases lt_trichotomy k j.castSucc with hkj | rfl | hjk
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hkj.ne
      rw [insertNth_apply_succAbove_nondep, ← succAbove_comm_of_le hij s,
        insertNth_apply_succAbove_nondep, insertNth_apply_succAbove_nondep]
    · have hj_eq : i.castSucc.castSucc.succAbove j.castSucc = j.succ.castSucc := by
        rw [Fin.succAbove_castSucc_of_le _ _ (Fin.castSucc_le_castSucc_iff.mpr hij),
          Fin.castSucc_succ]
      rw [hj_eq, insertNth_apply_same_nondep, insertNth_apply_same_nondep]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hjk.ne'
      rw [insertNth_apply_succAbove_nondep, ← succAbove_comm_of_le hij s,
        insertNth_apply_succAbove_nondep, insertNth_apply_succAbove_nondep]

/-- Third simplicial identity $s_i \circ s_j = s_{j+1} \circ s_i$ for $0 \le i \le j \le n$. -/
theorem simplicialDegeneracy_comp_simplicialDegeneracy (V : Type*) (n : ℕ)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    (simplicialDegeneracy V (n + 1) i.castSucc).comp (simplicialDegeneracy V n j) =
      (simplicialDegeneracy V (n + 1) j.succ).comp (simplicialDegeneracy V n i) := by
  refine pathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, simplicialDegeneracy_elemPath]
  congr 1
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · rw [insertNth_apply_same_nondep, Fin.castSucc_succ,
      insertNth_apply_below_nondep (le_refl i)]
    exact insertNth_castSucc_comm (le_refl i) (p i) (p i) p
  · rw [insertNth_apply_above_nondep hij_lt (p j) p,
      insertNth_apply_below_nondep hij (p i) p]
    exact insertNth_castSucc_comm hij (p i) (p j) p

/-! ### Separating witnesses on `Fin 3` -/

/-- Separating witness: $s_0(e_{01}) \neq 0$ in $\Lambda_2(\mathrm{Fin}\, 3)$. -/
theorem simplicialDegeneracy_fin_three_ne_zero :
    simplicialDegeneracy (Fin 3) 1 0 (elemPath ![0, 1]) ≠ 0 := by
  rw [simplicialDegeneracy_elemPath]; exact elemPath_ne_zero _

/-- Separating witness: $\pi_2(s_0(e_{01})) = 0$ in $\mathcal{R}_2(\mathrm{Fin}\, 3)$. -/
theorem regularProj_simplicialDegeneracy_fin_three :
    regularProj (Fin 3) 2 (simplicialDegeneracy (Fin 3) 1 0 (elemPath ![0, 1])) = 0 :=
  DFunLike.congr_fun (regularProj_comp_simplicialDegeneracy (Fin 3) 1 0) (elemPath ![0, 1])

/-- Evaluation witness: $\delta_1(e_{012}) = e_{02}$ in $\Lambda_1(\mathrm{Fin}\, 3)$. -/
theorem simplicialFaceSucc_fin_three_middle :
    simplicialFaceSucc (Fin 3) 1 1 (elemPath ![0, 1, 2]) = elemPath ![0, 2] := by
  rw [simplicialFaceSucc_elemPath]
  congr 1; ext i; fin_cases i <;> rfl

end PathComplex

end
