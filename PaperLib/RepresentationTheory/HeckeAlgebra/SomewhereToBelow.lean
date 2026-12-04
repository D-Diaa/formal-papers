/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.HeckeAlgebra.TwoParameter
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Contiguous Cycles and Somewhere-to-Below Elements in Type-$A$ Iwahori–Hecke Algebras

For $n \in \mathbb{N}$ and $1 \le \ell \le k \le n$, the contiguous cycle
$\mathrm{cyc}_{\ell, \ell+1, \dots, k} \in S_n$ (`PaperLib.Equiv.Perm.contiguousCycle n ℓ k`)
sends each index $m \in \{\ell, \dots, k - 1\}$ to $m + 1$, sends $k$ back to $\ell$, and fixes
all remaining indices. Over an arbitrary commutative ring $R$ and an arbitrary deformation
parameter $q \in R$ (requiring neither invertibility nor any square root of $q$), let
$$\mathcal{H}_n(R, q) := \mathcal{H}_R(A_{n-1};\, q - 1,\, q)$$
be the type-$A$ Iwahori–Hecke algebra in Mathas's asymmetric quadratic normalization
$T_i^2 = (q - 1)\,T_i + q$ (`TwoParamHeckeAlgebra (CoxeterMatrix.A (n - 1)) R (q - 1) q`), with
Matsumoto basis $\{T_w\}_{w \in S_n}$ attached to the standard Coxeter presentation of $S_n$
(`TauCeti.permCoxeterSystem n`).

The **$q$-deformed somewhere-to-below elements** (also called one-sided cycle shuffle elements in
the type-$A$ Iwahori–Hecke algebra) are defined for $1 \le \ell$ by
$$t_\ell^{\mathcal{H}} := \sum_{j = \ell}^{n} T_{\mathrm{cyc}_{\ell, \ell+1, \dots, j}}
\in \mathcal{H}_n(R, q),$$
and $t_0^{\mathcal{H}} := 0$. Under the group-algebra specialization at $q = 1$, each
$t_\ell^{\mathcal{H}}$ maps to the classical somewhere-to-below shuffle element
$t_\ell = \sum_{j = \ell}^{n} \mathrm{cyc}_{\ell, \ell+1, \dots, j} \in R[S_n]$. When $q = v^2$
for a unit $v \in R^\times$, the rescaling isomorphism `TwoParamHeckeAlgebra.rescaleEquivIwahori`
identifies $t_\ell^{\mathcal{H}}$ with
$\sum_{j = \ell}^{n} v^{j - \ell} \widetilde{T}_{\mathrm{cyc}_{\ell, \dots, j}}$ in the balanced
Iwahori–Hecke algebra $\mathcal{H}_R(A_{n-1}, v - v^{-1})$.

All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Equiv.Perm.contiguousCycle`: the $1$-based contiguous increasing cycle
  $\mathrm{cyc}_{\ell, \dots, k} \in S_n$ on `Fin n` (totalized to `1` outside
  `1 ≤ ℓ ∧ ℓ ≤ k ∧ k ≤ n`).
* `PaperLib.TwoParamHeckeAlgebra.somewhereToBelow`: the $q$-deformed somewhere-to-below element
  $t_\ell^{\mathcal{H}}$ in the Mathas-normalized type-$A$ Hecke algebra $\mathcal{H}_n(R, q)$.
* `PaperLib.TwoParamHeckeAlgebra.SomewhereToBelowTriangularConjecture`: the Grinberg–Lafrenière
  simultaneous upper-triangularizability conjecture for right multiplication by arbitrary linear
  combinations of $t_1^{\mathcal{H}}, \dots, t_n^{\mathcal{H}}$ over every commutative ring $R$
  and $q \in R$.

## Main results

* `PaperLib.Equiv.Perm.contiguousCycle_eq_one_of_not`, `PaperLib.Equiv.Perm.contiguousCycle_self`,
  `PaperLib.Equiv.Perm.contiguousCycle_apply_lt`,
  `PaperLib.Equiv.Perm.contiguousCycle_apply_last`,
  `PaperLib.Equiv.Perm.contiguousCycle_apply_of_not_mem`,
  `PaperLib.Equiv.Perm.contiguousCycle_succ_self`,
  `PaperLib.Equiv.Perm.permCoxeterSystem_length_contiguousCycle`: pointwise evaluation and Coxeter
  length formula $\ell(\mathrm{cyc}_{\ell, \dots, k}) = k - \ell$.
* `PaperLib.TwoParamHeckeAlgebra.somewhereToBelow_zero`,
  `PaperLib.TwoParamHeckeAlgebra.somewhereToBelow_self`,
  `PaperLib.TwoParamHeckeAlgebra.somewhereToBelow_eq_zero_of_lt`,
  `PaperLib.TwoParamHeckeAlgebra.somewhereToBelow_of_one_le`,
  `PaperLib.TwoParamHeckeAlgebra.equivGroupAlgebra_somewhereToBelow`,
  `PaperLib.TwoParamHeckeAlgebra.rescaleEquivIwahori_somewhereToBelow`: boundary values,
  $q = 1$ group-algebra specialization, and $q = v^2$ balanced-Hecke rescaling formula.
* `PaperLib.TwoParamHeckeAlgebra.exists_basis_upperTriangular_somewhereToBelow_zero`,
  `PaperLib.TwoParamHeckeAlgebra.exists_basis_upperTriangular_somewhereToBelow_one`,
  `PaperLib.TwoParamHeckeAlgebra.exists_basis_upperTriangular_somewhereToBelow_two`:
  unconditional triangularizability for $n = 0, 1, 2$ over arbitrary $R$ and $q \in R$.
* `PaperLib.TwoParamHeckeAlgebra.commutator_somewhereToBelow_three_sq`: unconditional $n = 3$
  commutator nilpotency identity $(t_1^{\mathcal{H}} t_2^{\mathcal{H}} -
  t_2^{\mathcal{H}} t_1^{\mathcal{H}})^2 = 0$.

## References

* P. Bidigare, P. Hanlon, and D. Rockmore, *A combinatorial description of the spectrum for the
  Tsetlin library and its generalization to hyperplane arrangements*, Duke Math. J. **99** (1999),
  135–174, `doi:10.1215/s0012-7094-99-09906-4`.
* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori–Hecke Algebras*,
  Oxford University Press, 2000, `ISBN 9780198502500`,
  `doi:10.1093/oso/9780198502500.001.0001`.
* D. Grinberg and N. Lafrenière, *The one-sided cycle shuffles in the symmetric group algebra*,
  Algebraic Combinatorics **7** (2024), no. 2, 275–326.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press, 1990,
  `doi:10.1017/cbo9780511623646`.
* A. Mathas, *Iwahori–Hecke Algebras and Schur Algebras of the Symmetric Group*, University
  Lecture Series **15**, American Mathematical Society, 1999, `ISBN 9781470421649`,
  `doi:10.1090/ulect/015`.

## Tags

Iwahori-Hecke algebra, symmetric group, contiguous cycle, somewhere-to-below, Coxeter length
-/

public section

namespace PaperLib

namespace Equiv.Perm

open _root_.Equiv.Perm

/-! ### 1. Contiguous Cycles in `_root_.Equiv.Perm (Fin n)` -/

section ContiguousCycle

private def contiguousList (n ℓ k : ℕ) : List (Fin n) :=
  ((List.finRange n).drop (ℓ - 1)).take (k + 1 - ℓ)

private lemma contiguousList_nodup (n ℓ k : ℕ) : (contiguousList n ℓ k).Nodup :=
  (List.nodup_finRange n).sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

private lemma contiguousList_length {n ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hk : k ≤ n) :
    (contiguousList n ℓ k).length = k + 1 - ℓ := by
  simp only [contiguousList, List.length_take, List.length_drop, List.length_finRange]
  omega

private lemma contiguousList_getElem {n ℓ k i : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hk : k ≤ n)
    (hi : i < k + 1 - ℓ) :
    (contiguousList n ℓ k)[i]'(by rw [contiguousList_length hℓ hℓk hk]; exact hi) =
      ⟨ℓ - 1 + i, by omega⟩ := by
  simp only [contiguousList, List.getElem_take, List.getElem_drop, List.getElem_finRange]
  exact Fin.ext rfl

private lemma mem_contiguousList_iff {n ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hk : k ≤ n)
    {x : Fin n} :
    x ∈ contiguousList n ℓ k ↔ x.1 + 1 ∈ Finset.Icc ℓ k := by
  rw [List.mem_iff_getElem]
  refine ⟨fun ⟨i, hi, hget⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hi' : i < k + 1 - ℓ := contiguousList_length hℓ hℓk hk ▸ hi
    have hval := congrArg Fin.val ((contiguousList_getElem hℓ hℓk hk hi').symm.trans hget)
    dsimp at hval
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · rcases Finset.mem_Icc.1 hx with ⟨hx1, hx2⟩
    refine ⟨x.1 + 1 - ℓ, by rw [contiguousList_length hℓ hℓk hk]; omega, ?_⟩
    rw [contiguousList_getElem hℓ hℓk hk (by omega)]
    exact Fin.ext (by dsimp; omega)

/-- The contiguous cycle permutation $\mathrm{cyc}_{\ell, \ell+1, \dots, k} \in S_n$ using
$1$-based indices `ℓ` and `k`, returning `1` outside the domain `1 ≤ ℓ ∧ ℓ ≤ k ∧ k ≤ n`. -/
def contiguousCycle (n ℓ k : ℕ) : _root_.Equiv.Perm (Fin n) :=
  if 1 ≤ ℓ ∧ ℓ ≤ k ∧ k ≤ n then
    List.formPerm (((List.finRange n).drop (ℓ - 1)).take (k + 1 - ℓ))
  else 1

/-- Unfolding equality for `PaperLib.Equiv.Perm.contiguousCycle`. -/
theorem contiguousCycle_def (n ℓ k : ℕ) :
    contiguousCycle n ℓ k =
      if 1 ≤ ℓ ∧ ℓ ≤ k ∧ k ≤ n then
        List.formPerm (((List.finRange n).drop (ℓ - 1)).take (k + 1 - ℓ))
      else 1 := by
  rfl

private lemma contiguousCycle_eq_formPerm {n ℓ k : ℕ} (h : 1 ≤ ℓ ∧ ℓ ≤ k ∧ k ≤ n) :
    contiguousCycle n ℓ k = List.formPerm (contiguousList n ℓ k) := by
  rw [contiguousCycle_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']
  rfl

/-- Outside `1 ≤ ℓ ∧ ℓ ≤ k ∧ k ≤ n`, `PaperLib.Equiv.Perm.contiguousCycle n ℓ k` is the identity
permutation. -/
theorem contiguousCycle_eq_one_of_not {n ℓ k : ℕ} (h : ¬ (1 ≤ ℓ ∧ ℓ ≤ k ∧ k ≤ n)) :
    contiguousCycle n ℓ k = 1 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- A singleton contiguous cycle `PaperLib.Equiv.Perm.contiguousCycle n ℓ ℓ` is always the identity
permutation. -/
@[simp, grind =]
theorem contiguousCycle_self (n ℓ : ℕ) : contiguousCycle n ℓ ℓ = 1 := by
  by_cases h : 1 ≤ ℓ ∧ ℓ ≤ ℓ ∧ ℓ ≤ n
  · rw [contiguousCycle_eq_formPerm h]
    have hlen : (contiguousList n ℓ ℓ).length = 1 := by
      rw [contiguousList_length h.1 h.2.1 h.2.2]
      omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
    rw [ha, List.formPerm_singleton]
  · exact contiguousCycle_eq_one_of_not h

/-- For `1 ≤ ℓ`, `k ≤ n`, and `ℓ ≤ x.1 + 1 < k`, `PaperLib.Equiv.Perm.contiguousCycle n ℓ k` maps
`x` to `⟨x.1 + 1, _⟩`. -/
theorem contiguousCycle_apply_lt {n ℓ k : ℕ} {x : Fin n}
    (hℓ : 1 ≤ ℓ) (hk : k ≤ n) (hx1 : ℓ ≤ x.1 + 1) (hx2 : x.1 + 1 < k) :
    contiguousCycle n ℓ k x = ⟨x.1 + 1, by omega⟩ := by
  have hℓk : ℓ ≤ k := by omega
  rw [contiguousCycle_eq_formPerm ⟨hℓ, hℓk, hk⟩]
  let i : ℕ := x.1 + 1 - ℓ
  have hlen : (contiguousList n ℓ k).length = k + 1 - ℓ := contiguousList_length hℓ hℓk hk
  have hi : i + 1 < (contiguousList n ℓ k).length := by
    rw [hlen]
    omega
  have hxi : (contiguousList n ℓ k)[i]'(Nat.lt_of_succ_lt hi) = x := by
    rw [contiguousList_getElem hℓ hℓk hk (by omega)]
    exact Fin.ext (by dsimp [i]; omega)
  have hsucc : (contiguousList n ℓ k)[i + 1]'hi = ⟨x.1 + 1, by omega⟩ := by
    rw [contiguousList_getElem hℓ hℓk hk (by omega)]
    exact Fin.ext (by dsimp [i]; omega)
  have hstep := List.formPerm_apply_lt_getElem (contiguousList n ℓ k)
    (contiguousList_nodup n ℓ k) i hi
  rwa [hxi, hsucc] at hstep

/-- For `1 ≤ ℓ ≤ k ≤ n`, `PaperLib.Equiv.Perm.contiguousCycle n ℓ k` sends the last index
`⟨k - 1, _⟩` back to `⟨ℓ - 1, _⟩`. -/
theorem contiguousCycle_apply_last {n ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hk : k ≤ n) :
    contiguousCycle n ℓ k ⟨k - 1, by omega⟩ = ⟨ℓ - 1, by omega⟩ := by
  rw [contiguousCycle_eq_formPerm ⟨hℓ, hℓk, hk⟩]
  have hlen : (contiguousList n ℓ k).length = k + 1 - ℓ := contiguousList_length hℓ hℓk hk
  have hne : contiguousList n ℓ k ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  have hlast : (contiguousList n ℓ k).getLast hne = ⟨k - 1, by omega⟩ := by
    rw [List.getLast_eq_getElem]
    have hidx : (contiguousList n ℓ k).length - 1 < k + 1 - ℓ := by omega
    convert contiguousList_getElem hℓ hℓk hk hidx using 1
    exact Fin.ext (by dsimp; omega)
  have hhead : (contiguousList n ℓ k)[0]'(List.length_pos_of_ne_nil hne) = ⟨ℓ - 1, by omega⟩ := by
    convert contiguousList_getElem hℓ hℓk hk (by omega : 0 < k + 1 - ℓ) using 1
  rcases hlist : contiguousList n ℓ k with _ | ⟨a, as⟩
  · exact absurd hlist hne
  · have hlast' : (a :: as).getLast (List.cons_ne_nil a as) = ⟨k - 1, by omega⟩ := by
      simpa [hlist] using hlast
    have hhead' : a = ⟨ℓ - 1, by omega⟩ := by
      simpa [hlist] using hhead
    rw [← hlast', List.formPerm_apply_getLast a as, hhead']

/-- `PaperLib.Equiv.Perm.contiguousCycle n ℓ k` fixes every `x : Fin n` whose $1$-based index
`x.1 + 1` lies outside `Finset.Icc ℓ k`. -/
theorem contiguousCycle_apply_of_not_mem {n ℓ k : ℕ} {x : Fin n} (hx : x.1 + 1 ∉ Finset.Icc ℓ k) :
    contiguousCycle n ℓ k x = x := by
  by_cases h : 1 ≤ ℓ ∧ ℓ ≤ k ∧ k ≤ n
  · rw [contiguousCycle_eq_formPerm h]
    apply List.formPerm_apply_of_notMem
    rwa [mem_contiguousList_iff h.1 h.2.1 h.2.2]
  · rw [contiguousCycle_eq_one_of_not h]; rfl

/-- A two-element contiguous cycle `PaperLib.Equiv.Perm.contiguousCycle n ℓ (ℓ + 1)` with `1 ≤ ℓ`
and `ℓ + 1 ≤ n` is the adjacent transposition swapping `⟨ℓ - 1, _⟩` and `⟨ℓ, _⟩`. -/
theorem contiguousCycle_succ_self {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ + 1 ≤ n) :
    contiguousCycle n ℓ (ℓ + 1) = Equiv.swap ⟨ℓ - 1, by omega⟩ ⟨ℓ, by omega⟩ := by
  refine _root_.Equiv.Perm.ext fun x ↦ ?_
  by_cases hx1 : x.1 + 1 = ℓ
  · have hxeq : x = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hxeq, contiguousCycle_apply_lt hℓ hℓn (by dsimp; omega) (by dsimp; omega),
      Equiv.swap_apply_left]
    exact Fin.ext (by dsimp; omega)
  · by_cases hx2 : x.1 + 1 = ℓ + 1
    · have hxeq : x = ⟨ℓ, by omega⟩ := Fin.ext (by dsimp; omega)
      have hlast := contiguousCycle_apply_last (n := n) (ℓ := ℓ) (k := ℓ + 1) hℓ (by omega) hℓn
      rw [hxeq, Equiv.swap_apply_right]
      simpa using hlast
    · rw [contiguousCycle_apply_of_not_mem (by rw [Finset.mem_Icc]; omega),
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega))]

private lemma permCoxeterSystem_simple_eq_swap {n : ℕ} (i : Fin (n - 1)) :
    (TauCeti.permCoxeterSystem n).simple i =
      Equiv.swap (⟨i.1, by omega⟩ : Fin n) ⟨i.1 + 1, by omega⟩ := by
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
  congr 1
  · exact Fin.ext (by simp)
  · exact Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc])

private lemma permCoxeterSystem_simple_eq_contiguousCycle {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ + 1 ≤ n) :
    (TauCeti.permCoxeterSystem n).simple ⟨ℓ - 1, by omega⟩ =
      contiguousCycle n ℓ (ℓ + 1) := by
  rw [permCoxeterSystem_simple_eq_swap, contiguousCycle_succ_self hℓ hℓn]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma contiguousCycle_succ {n ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k < n) :
    contiguousCycle n ℓ (k + 1) =
      contiguousCycle n ℓ k * (TauCeti.permCoxeterSystem n).simple ⟨k - 1, by omega⟩ := by
  have hsimple : (TauCeti.permCoxeterSystem n).simple ⟨k - 1, by omega⟩ =
      Equiv.swap (⟨k - 1, by omega⟩ : Fin n) ⟨k, hkn⟩ := by
    rw [permCoxeterSystem_simple_eq_swap]
    congr 1; exact Fin.ext (by dsimp; omega)
  rw [hsimple]
  refine _root_.Equiv.Perm.ext fun x ↦ ?_
  rw [mul_apply]
  by_cases hx1 : x.1 + 1 = k + 1
  · have hxeq : x = ⟨k, hkn⟩ := Fin.ext (by dsimp; omega)
    have hlast1 : contiguousCycle n ℓ (k + 1) ⟨k, hkn⟩ = ⟨ℓ - 1, by omega⟩ := by
      simpa using contiguousCycle_apply_last (n := n) (ℓ := ℓ) (k := k + 1) hℓ (by omega) hkn
    rw [hxeq, hlast1, Equiv.swap_apply_right, contiguousCycle_apply_last hℓ hℓk (by omega)]
  · by_cases hx2 : x.1 + 1 = k
    · have hxeq : x = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hxeq, contiguousCycle_apply_lt hℓ hkn (by dsimp; omega) (by dsimp; omega),
        Equiv.swap_apply_left,
        contiguousCycle_apply_of_not_mem (by rw [Finset.mem_Icc]; dsimp; omega)]
      exact Fin.ext (by dsimp; omega)
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by dsimp; omega))]
      by_cases hmem : ℓ ≤ x.1 + 1 ∧ x.1 + 1 < k
      · rw [contiguousCycle_apply_lt hℓ hkn hmem.1 (by omega),
          contiguousCycle_apply_lt hℓ (by omega) hmem.1 hmem.2]
      · rw [contiguousCycle_apply_of_not_mem (by rw [Finset.mem_Icc]; omega),
          contiguousCycle_apply_of_not_mem (by rw [Finset.mem_Icc]; omega)]

/-- The Coxeter length of a contiguous cycle `PaperLib.Equiv.Perm.contiguousCycle n ℓ k` in
`TauCeti.permCoxeterSystem n` equals `k - ℓ` whenever `1 ≤ ℓ ≤ k ≤ n`. -/
theorem permCoxeterSystem_length_contiguousCycle {n ℓ k : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hk : k ≤ n) :
    (TauCeti.permCoxeterSystem n).length (contiguousCycle n ℓ k) = k - ℓ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓk
  induction d with
  | zero => simp
  | succ d ih =>
    have hkn : ℓ + d < n := by omega
    rw [← Nat.add_assoc, contiguousCycle_succ hℓ (by omega) hkn]
    have hnot : ¬ (TauCeti.permCoxeterSystem n).IsRightDescent
        (contiguousCycle n ℓ (ℓ + d)) ⟨ℓ + d - 1, by omega⟩ := by
      rw [TauCeti.isRightDescent_permCoxeterSystem_iff]
      have h1 : TauCeti.BraidGroup.strand (n := n) ⟨ℓ + d - 1, by omega⟩ =
          ⟨ℓ + d - 1, by omega⟩ := Fin.ext (by simp)
      have h2 : TauCeti.BraidGroup.strandSucc (n := n) ⟨ℓ + d - 1, by omega⟩ =
          ⟨ℓ + d, hkn⟩ := Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc]; omega)
      rw [h1, h2, contiguousCycle_apply_last hℓ (by omega) (by omega),
        contiguousCycle_apply_of_not_mem (by rw [Finset.mem_Icc]; dsimp; omega)]
      simp only [Fin.lt_def]
      omega
    rw [(TauCeti.permCoxeterSystem n).not_isRightDescent_iff.mp hnot, ih (by omega) (by omega)]
    omega

end ContiguousCycle

end Equiv.Perm

namespace TwoParamHeckeAlgebra

open _root_.TwoParamHeckeAlgebra

/-! ### 2. Mathas-Normalized Somewhere-to-Below Elements and Specializations -/

section SomewhereToBelow

/-- The $q$-deformed somewhere-to-below element $t_\ell^{\mathcal{H}}$ in the Mathas-normalized
type-$A$ Iwahori–Hecke algebra `TwoParamHeckeAlgebra (CoxeterMatrix.A (n - 1)) R (q - 1) q`
($T_i^2 = (q - 1)\, T_i + q$ for arbitrary $q \in R$), defined as
$\sum_{j = \ell}^{n} T_{\mathrm{cyc}_{\ell, \dots, j}}$ for $1 \le \ell$ and $0$ for
$\ell = 0$. -/
noncomputable def somewhereToBelow (R : Type*) [CommRing R] (q : R) (n ℓ : ℕ) :
    _root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (n - 1)) R (q - 1) q :=
  if 1 ≤ ℓ then
    ∑ j ∈ Finset.Icc ℓ n,
      Tw (q - 1) q (TauCeti.permCoxeterSystem n) (Equiv.Perm.contiguousCycle n ℓ j)
  else 0

/-- Unfolding equality for `PaperLib.TwoParamHeckeAlgebra.somewhereToBelow`. -/
theorem somewhereToBelow_def (R : Type*) [CommRing R] (q : R) (n ℓ : ℕ) :
    somewhereToBelow R q n ℓ =
      if 1 ≤ ℓ then
        ∑ j ∈ Finset.Icc ℓ n,
          Tw (q - 1) q (TauCeti.permCoxeterSystem n) (Equiv.Perm.contiguousCycle n ℓ j)
      else 0 := by
  rfl

/-- For `1 ≤ ℓ`, `PaperLib.TwoParamHeckeAlgebra.somewhereToBelow R q n ℓ` expands as the sum over
`j ∈ Finset.Icc ℓ n` of `Tw (q - 1) q (TauCeti.permCoxeterSystem n) (contiguousCycle n ℓ j)`. -/
theorem somewhereToBelow_of_one_le (R : Type*) [CommRing R] (q : R) {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    somewhereToBelow R q n ℓ =
      ∑ j ∈ Finset.Icc ℓ n,
        Tw (q - 1) q (TauCeti.permCoxeterSystem n) (Equiv.Perm.contiguousCycle n ℓ j) := by
  rw [somewhereToBelow_def, ite_eq_left_iff.mpr fun h ↦ absurd hℓ h]

/-- At `ℓ = 0`, `PaperLib.TwoParamHeckeAlgebra.somewhereToBelow R q n 0 = 0`. -/
@[simp, grind =]
theorem somewhereToBelow_zero (R : Type*) [CommRing R] (q : R) (n : ℕ) :
    somewhereToBelow R q n 0 = 0 := by
  simp [somewhereToBelow_def]

/-- When `1 ≤ n`, the last somewhere-to-below element satisfies $t_n^{\mathcal{H}} = 1$. -/
theorem somewhereToBelow_self (R : Type*) [CommRing R] (q : R) {n : ℕ} (hn : 1 ≤ n) :
    somewhereToBelow R q n n = 1 := by
  rw [somewhereToBelow_of_one_le R q hn, Finset.Icc_self, Finset.sum_singleton,
    Equiv.Perm.contiguousCycle_self, Tw_one]

/-- For `n < ℓ`, `PaperLib.TwoParamHeckeAlgebra.somewhereToBelow R q n ℓ = 0`. -/
theorem somewhereToBelow_eq_zero_of_lt (R : Type*) [CommRing R] (q : R) {n ℓ : ℕ}
    (h : n < ℓ) : somewhereToBelow R q n ℓ = 0 := by
  rw [somewhereToBelow_def]
  split_ifs
  exacts [by rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty], rfl]

/-- Under the group-algebra specialization at `q = 1` (`q - 1 = 0`), `somewhereToBelow R 1 n ℓ`
maps to the symmetric-group-algebra somewhere-to-below sum
$\sum_{j = \ell}^{n} \mathrm{cyc}_{\ell, \dots, j}$ whenever `1 ≤ ℓ`. -/
theorem equivGroupAlgebra_somewhereToBelow (R : Type*) [CommRing R] {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    equivGroupAlgebraOfEq (TauCeti.permCoxeterSystem n) (sub_self (1 : R)) rfl
        (somewhereToBelow R (1 : R) n ℓ) =
      ∑ j ∈ Finset.Icc ℓ n, MonoidAlgebra.single (Equiv.Perm.contiguousCycle n ℓ j) 1 := by
  rw [somewhereToBelow_of_one_le R 1 hℓ, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦
    equivGroupAlgebraOfEq_Tw (TauCeti.permCoxeterSystem n) (sub_self (1 : R)) rfl _

/-- Under the rescaling isomorphism `rescaleEquivIwahori` at `q = v ^ 2` (`v : Rˣ`),
`somewhereToBelow R (v ^ 2) n ℓ` maps to the $v$-weighted sum
$\sum_{j = \ell}^{n} v^{j - \ell} \widetilde{T}_{\mathrm{cyc}_{\ell, \dots, j}}$ in the balanced
Iwahori–Hecke algebra `IwahoriHeckeAlgebra (CoxeterMatrix.A (n - 1)) R (v - v⁻¹)`. -/
theorem rescaleEquivIwahori_somewhereToBelow (R : Type*) [CommRing R] (v : Rˣ)
    {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    rescaleEquivIwahori (CoxeterMatrix.A (n - 1)) v
        (somewhereToBelow R ((v : R) ^ 2) n ℓ) =
      ∑ j ∈ Finset.Icc ℓ n,
        ((v : R) ^ (j - ℓ)) •
          IwahoriHeckeAlgebra.Tw ((v : R) - ↑v⁻¹) (TauCeti.permCoxeterSystem n)
            (Equiv.Perm.contiguousCycle n ℓ j) := by
  rw [somewhereToBelow_of_one_le R ((v : R) ^ 2) hℓ, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.1 hj with ⟨hℓj, hjn⟩
  rw [rescaleEquivIwahori_Tw,
    Equiv.Perm.permCoxeterSystem_length_contiguousCycle hℓ hℓj hjn]

end SomewhereToBelow

/-! ### 3. Triangularizability Conjecture, Low-Rank Base Cases & $n = 3$ Commutator Identity -/

section TriangularConjecture

/-- **Grinberg–Lafrenière Hecke Somewhere-to-Below Triangularizability Conjecture** (open for
$n \ge 3$ over general commutative rings): for every commutative ring `R`, every parameter `q : R`,
and every `n : ℕ`, the Mathas-normalized type-$A$ Iwahori–Hecke algebra
`TwoParamHeckeAlgebra (CoxeterMatrix.A (n - 1)) R (q - 1) q` admits an `R`-basis `b` (independent
of `lam`) in which right multiplication by every linear combination
`∑ ℓ : Fin n, lam ℓ • somewhereToBelow R q n (ℓ.1 + 1)` has an upper-triangular matrix. -/
@[expose]
def SomewhereToBelowTriangularConjecture.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] (q : R) (n : ℕ),
    ∃ b : Module.Basis (Fin (Fintype.card (_root_.Equiv.Perm (Fin n)))) R
        (_root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (n - 1)) R (q - 1) q),
      ∀ lam : Fin n → R,
        (LinearMap.toMatrix b b
          (LinearMap.mulRight R
            (∑ ℓ : Fin n, lam ℓ • somewhereToBelow R q n (ℓ.1 + 1)))).IsUpperTriangular

/-- Unfolding equality for `PaperLib.TwoParamHeckeAlgebra.SomewhereToBelowTriangularConjecture`. -/
theorem somewhereToBelowTriangularConjecture_def.{u} :
    SomewhereToBelowTriangularConjecture.{u} =
      (∀ (R : Type u) [CommRing R] (q : R) (n : ℕ),
        ∃ b : Module.Basis (Fin (Fintype.card (_root_.Equiv.Perm (Fin n)))) R
            (_root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (n - 1)) R (q - 1) q),
          ∀ lam : Fin n → R,
            (LinearMap.toMatrix b b
              (LinearMap.mulRight R
                (∑ ℓ : Fin n, lam ℓ • somewhereToBelow R q n (ℓ.1 + 1)))).IsUpperTriangular) := by
  rfl

/-- Characterization of `PaperLib.TwoParamHeckeAlgebra.SomewhereToBelowTriangularConjecture`. -/
theorem somewhereToBelowTriangularConjecture_iff.{u} :
    SomewhereToBelowTriangularConjecture.{u} ↔
      ∀ (R : Type u) [CommRing R] (q : R) (n : ℕ),
        ∃ b : Module.Basis (Fin (Fintype.card (_root_.Equiv.Perm (Fin n)))) R
            (_root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (n - 1)) R (q - 1) q),
          ∀ lam : Fin n → R,
            (LinearMap.toMatrix b b
              (LinearMap.mulRight R
                (∑ ℓ : Fin n, lam ℓ • somewhereToBelow R q n (ℓ.1 + 1)))).IsUpperTriangular := by
  rfl

/-- Conditional elimination of `PaperLib.TwoParamHeckeAlgebra.SomewhereToBelowTriangularConjecture`
at a fixed commutative ring `R`, parameter `q : R`, and rank parameter `n : ℕ`. -/
theorem exists_basis_upperTriangular_of_conjecture.{u}
    (h : SomewhereToBelowTriangularConjecture.{u})
    (R : Type u) [CommRing R] (q : R) (n : ℕ) :
    ∃ b : Module.Basis (Fin (Fintype.card (_root_.Equiv.Perm (Fin n)))) R
        (_root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (n - 1)) R (q - 1) q),
      ∀ lam : Fin n → R,
        (LinearMap.toMatrix b b
          (LinearMap.mulRight R
            (∑ ℓ : Fin n, lam ℓ • somewhereToBelow R q n (ℓ.1 + 1)))).IsUpperTriangular :=
  h R q n

private lemma exists_basis_upperTriangular_of_card_one.{u}
    (R : Type u) [CommRing R] (q : R) (n : ℕ)
    (hcard : Fintype.card (_root_.Equiv.Perm (Fin n)) = 1) :
    ∃ b : Module.Basis (Fin (Fintype.card (_root_.Equiv.Perm (Fin n)))) R
        (_root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (n - 1)) R (q - 1) q),
      ∀ lam : Fin n → R,
        (LinearMap.toMatrix b b
          (LinearMap.mulRight R
            (∑ ℓ : Fin n, lam ℓ • somewhereToBelow R q n (ℓ.1 + 1)))).IsUpperTriangular := by
  let b := (basisTw (q - 1) q (TauCeti.permCoxeterSystem n)).reindex
    (Fintype.equivFin (_root_.Equiv.Perm (Fin n)))
  refine ⟨b, fun _ i j hij ↦ ?_⟩
  have hi : i.1 = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq i.isLt hcard)
  have hj : j.1 = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq j.isLt hcard)
  exact absurd (Fin.ext (hj.trans hi.symm) : j = i) (ne_of_lt hij)

/-- Unconditional $n = 0$ base case: over any commutative ring `R` and any `q : R`, the rank-$1$
algebra $\mathcal{H}_0(R, q)$ admits an `R`-basis in which right multiplication by every linear
combination of the somewhere-to-below elements is upper-triangular. -/
theorem exists_basis_upperTriangular_somewhereToBelow_zero.{u} (R : Type u) [CommRing R] (q : R) :
    ∃ b : Module.Basis (Fin (Fintype.card (_root_.Equiv.Perm (Fin 0)))) R
        (_root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (0 - 1)) R (q - 1) q),
      ∀ lam : Fin 0 → R,
        (LinearMap.toMatrix b b
          (LinearMap.mulRight R
            (∑ ℓ : Fin 0, lam ℓ • somewhereToBelow R q 0 (ℓ.1 + 1)))).IsUpperTriangular :=
  exists_basis_upperTriangular_of_card_one R q 0 (by decide)

/-- Unconditional $n = 1$ base case: over any commutative ring `R` and any `q : R`, the rank-$1$
algebra $\mathcal{H}_1(R, q)$ admits an `R`-basis in which right multiplication by every linear
combination of the somewhere-to-below elements is upper-triangular. -/
theorem exists_basis_upperTriangular_somewhereToBelow_one.{u} (R : Type u) [CommRing R] (q : R) :
    ∃ b : Module.Basis (Fin (Fintype.card (_root_.Equiv.Perm (Fin 1)))) R
        (_root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (1 - 1)) R (q - 1) q),
      ∀ lam : Fin 1 → R,
        (LinearMap.toMatrix b b
          (LinearMap.mulRight R
            (∑ ℓ : Fin 1, lam ℓ • somewhereToBelow R q 1 (ℓ.1 + 1)))).IsUpperTriangular :=
  exists_basis_upperTriangular_of_card_one R q 1 (by decide)

/-- Unconditional $n = 2$ base case: over any commutative ring `R` and arbitrary `q : R` (including
`q = 0` and non-units), the rank-$2$ algebra $\mathcal{H}_2(R, q)$ admits the explicit `R`-basis
`![T_0 + 1, 1]` (independent of `lam`) in which right multiplication by every linear combination
$\lambda_1 t_1^{\mathcal{H}} + \lambda_2 t_2^{\mathcal{H}}$ is upper-triangular. -/
theorem exists_basis_upperTriangular_somewhereToBelow_two.{u} (R : Type u) [CommRing R] (q : R) :
    ∃ b : Module.Basis (Fin (Fintype.card (_root_.Equiv.Perm (Fin 2)))) R
        (_root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (2 - 1)) R (q - 1) q),
      ∀ lam : Fin 2 → R,
        (LinearMap.toMatrix b b
          (LinearMap.mulRight R
            (∑ ℓ : Fin 2, lam ℓ • somewhereToBelow R q 2 (ℓ.1 + 1)))).IsUpperTriangular := by
  -- Step 1: Identify `S_2 = {1, s_0}` and reindex the Matsumoto basis `(T_0, 1)`.
  set H := _root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (2 - 1)) R (q - 1) q
  set T0 : H := T (CoxeterMatrix.A 1) (q - 1) q 0
  let s0 : _root_.Equiv.Perm (Fin 2) := (TauCeti.permCoxeterSystem 2).simple 0
  have hs0_eq : s0 = Equiv.swap (0 : Fin 2) 1 :=
    Equiv.Perm.permCoxeterSystem_simple_eq_swap (n := 2) 0
  have hs0_ne : s0 ≠ 1 := by rw [hs0_eq]; decide
  have hperm_cases : ∀ w : _root_.Equiv.Perm (Fin 2), w = 1 ∨ w = s0 := by rw [hs0_eq]; decide
  let e : _root_.Equiv.Perm (Fin 2) ≃ Fin 2 :=
    { toFun := fun w ↦ if w = 1 then 1 else 0
      invFun := fun i ↦ if i = 0 then s0 else 1
      left_inv := fun w ↦ by rcases hperm_cases w with rfl | rfl <;> simp [hs0_ne]
      right_inv := fun i ↦ by fin_cases i <;> simp [hs0_ne] }
  let bTw : Module.Basis (Fin 2) R H :=
    (basisTw (q - 1) q (TauCeti.permCoxeterSystem 2)).reindex e
  have hbTw0 : bTw 0 = T0 := by
    rw [Module.Basis.reindex_apply, coe_basisTw]
    exact Tw_simple (TauCeti.permCoxeterSystem 2) 0
  have hbTw1 : bTw 1 = 1 := by
    rw [Module.Basis.reindex_apply, coe_basisTw]
    simp [e]
  -- Step 2: Construct the triangularizing `R`-basis `b = ![T_0 + 1, 1]` via explicit `f, g`.
  let f : H →ₗ[R] H := bTw.constr R ![bTw 0 + bTw 1, bTw 1]
  let g : H →ₗ[R] H := bTw.constr R ![bTw 0 - bTw 1, bTw 1]
  have hf0 : f (bTw 0) = bTw 0 + bTw 1 := by simp [f]
  have hf1 : f (bTw 1) = bTw 1 := by simp [f]
  have hg0 : g (bTw 0) = bTw 0 - bTw 1 := by simp [g]
  have hg1 : g (bTw 1) = bTw 1 := by simp [g]
  have hfg : f.comp g = LinearMap.id := bTw.ext fun i ↦ by
    match i with
    | ⟨0, _⟩ => change f (g (bTw 0)) = bTw 0; rw [hg0, map_sub, hf0, hf1]; abel
    | ⟨1, _⟩ => change f (g (bTw 1)) = bTw 1; rw [hg1, hf1]
  have hgf : g.comp f = LinearMap.id := bTw.ext fun i ↦ by
    match i with
    | ⟨0, _⟩ => change g (f (bTw 0)) = bTw 0; rw [hf0, map_add, hg0, hg1]; abel
    | ⟨1, _⟩ => change g (f (bTw 1)) = bTw 1; rw [hf1, hg1]
  let b2 : Module.Basis (Fin 2) R H := bTw.map (LinearEquiv.ofLinearMap f g hfg hgf)
  have hb2_0 : b2 0 = T0 + (1 : H) := by
    rw [Module.Basis.map_apply]; change f (bTw 0) = _; rw [hf0, hbTw0, hbTw1]
  have hcard : 2 = Fintype.card (_root_.Equiv.Perm (Fin 2)) := by decide
  let b : Module.Basis (Fin (Fintype.card (_root_.Equiv.Perm (Fin 2)))) R H :=
    b2.reindex (finCongr hcard)
  -- Step 3: Show `b2 0` is a right eigenvector for `∑ ℓ, lam ℓ • t_{ℓ+1}^ℋ`, zeroing `(1, 0)`.
  refine ⟨b, fun lam ↦ ?_⟩
  have hcyc12 : Equiv.Perm.contiguousCycle 2 1 2 = s0 :=
    (Equiv.Perm.permCoxeterSystem_simple_eq_contiguousCycle (n := 2) le_rfl (by omega)).symm
  have ht1 : somewhereToBelow R q 2 1 = (1 : H) + T0 := by
    rw [somewhereToBelow_of_one_le R q le_rfl,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), Equiv.Perm.contiguousCycle_self, Tw_one, hcyc12]
    exact congrArg ((1 : H) + ·) (Tw_simple (TauCeti.permCoxeterSystem 2) 0)
  have ht2 : somewhereToBelow R q 2 2 = (1 : H) := somewhereToBelow_self R q (by omega)
  have heig_T0 : b2 0 * T0 = q • b2 0 := by
    rw [hb2_0, add_mul, one_mul, T_mul_self, sub_smul, one_smul, smul_add]
    abel
  have heig : b2 0 * (∑ ℓ : Fin 2, lam ℓ • somewhereToBelow R q 2 (ℓ.1 + 1)) =
      (lam 0 + lam 0 * q + lam 1) • b2 0 := by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, ht1, ht2]
    rw [smul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one,
      heig_T0, smul_smul, add_smul, add_smul]
  intro i j hij
  rw [LinearMap.toMatrix_apply, LinearMap.mulRight_apply]
  have hi_lt : i.1 < 2 := lt_of_lt_of_eq i.isLt hcard.symm
  have hj0 : (finCongr hcard).symm j = 0 :=
    Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hij (Nat.le_pred_of_lt hi_lt)))
  have hbj : b j = b2 0 := by rw [Module.Basis.reindex_apply, hj0]
  have hne : j ≠ i := ne_of_lt hij
  rw [hbj, heig, ← hbj, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_of_ne hne.symm]

/-- Non-degenerate $n = 3$ commutator nilpotency identity: in the Mathas-normalized type-$A_2$
Iwahori–Hecke algebra `TwoParamHeckeAlgebra (CoxeterMatrix.A (3 - 1)) R (q - 1) q` over any
commutative ring `R` and arbitrary `q : R`, the commutator of the first two somewhere-to-below
elements squares to zero:
$(t_1^{\mathcal{H}} t_2^{\mathcal{H}} - t_2^{\mathcal{H}} t_1^{\mathcal{H}})^2 = 0$. -/
theorem commutator_somewhereToBelow_three_sq (R : Type*) [CommRing R] (q : R) :
    (somewhereToBelow R q 3 1 * somewhereToBelow R q 3 2 -
      somewhereToBelow R q 3 2 * somewhereToBelow R q 3 1) ^ 2 = 0 := by
  -- Step 1: Express `t_1^ℋ` and `t_2^ℋ` in terms of the Coxeter generators `T_0, T_1`.
  set H := _root_.TwoParamHeckeAlgebra (CoxeterMatrix.A (3 - 1)) R (q - 1) q
  set T0 : H := T (CoxeterMatrix.A 2) (q - 1) q 0
  set T1 : H := T (CoxeterMatrix.A 2) (q - 1) q 1
  set t1 : H := somewhereToBelow R q 3 1
  set t2 : H := somewhereToBelow R q 3 2
  have hs0 : (TauCeti.permCoxeterSystem 3).simple (0 : Fin 2) =
      Equiv.Perm.contiguousCycle 3 1 2 :=
    Equiv.Perm.permCoxeterSystem_simple_eq_contiguousCycle (n := 3) le_rfl (by omega)
  have hs1 : (TauCeti.permCoxeterSystem 3).simple (1 : Fin 2) =
      Equiv.Perm.contiguousCycle 3 2 3 :=
    Equiv.Perm.permCoxeterSystem_simple_eq_contiguousCycle (n := 3) (ℓ := 2) (by omega) (by omega)
  have hcyc13 : Equiv.Perm.contiguousCycle 3 1 3 =
      (TauCeti.permCoxeterSystem 3).simple (0 : Fin 2) *
        (TauCeti.permCoxeterSystem 3).simple (1 : Fin 2) := by
    rw [hs0]
    exact Equiv.Perm.contiguousCycle_succ (n := 3) (ℓ := 1) (k := 2) le_rfl (by omega) (by omega)
  have hT13 : Tw (q - 1) q (TauCeti.permCoxeterSystem 3) (Equiv.Perm.contiguousCycle 3 1 3) =
      T0 * T1 := by
    rw [hcyc13, ← Tw_mul_Tw (a := q - 1) (b := q) (TauCeti.permCoxeterSystem 3),
      Tw_simple, Tw_simple]
    rw [← hcyc13, Equiv.Perm.permCoxeterSystem_length_contiguousCycle le_rfl (by omega) le_rfl,
      CoxeterSystem.length_simple, CoxeterSystem.length_simple]
  have ht1 : t1 = (1 : H) + T0 + T0 * T1 := by
    dsimp only [t1]
    rw [somewhereToBelow_of_one_le R q (n := 3) (ℓ := 1) le_rfl,
      show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      Equiv.Perm.contiguousCycle_self, Tw_one, ← hs0, Tw_simple, hT13, add_assoc]
  have ht2 : t2 = (1 : H) + T1 := by
    dsimp only [t2]
    rw [somewhereToBelow_of_one_le R q (n := 3) (ℓ := 2) (by omega),
      show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide,
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      Equiv.Perm.contiguousCycle_self, Tw_one, ← hs1, Tw_simple]
  -- Step 2: Factor the commutator `[t_1^ℋ, t_2^ℋ] = (T_0 T_1 - T_1 T_0) t_2^ℋ`.
  have hT1sq : T1 * T1 = (q - 1) • T1 + q • (1 : H) := T_mul_self (CoxeterMatrix.A 2) (q - 1) q 1
  have hbraid : T0 * T1 * T0 = T1 * T0 * T1 :=
    T_braid_of_eq_three (TauCeti.coxeterMatrixA_eq_three (.inl rfl))
  have ht2T1 : t2 * T1 = q • t2 := by
    rw [ht2, add_mul, one_mul, hT1sq, sub_smul, one_smul, smul_add]
    abel
  have hT1t2 : T1 * t2 = q • t2 := by
    rw [ht2, mul_add, mul_one, hT1sq, sub_smul, one_smul, smul_add]
    abel
  have ht1_eq : t1 = (1 : H) + T0 * t2 := by rw [ht1, ht2, mul_add, mul_one, add_assoc]
  have hcomm : t1 * t2 - t2 * t1 = (T0 * T1 - T1 * T0) * t2 := by
    rw [ht1_eq]
    calc ((1 : H) + T0 * t2) * t2 - t2 * ((1 : H) + T0 * t2)
        = (T0 * t2 - t2 * T0) * t2 := by
          simp only [add_mul, mul_add, one_mul, mul_one, sub_mul, mul_assoc]; abel
      _ = (T0 * T1 - T1 * T0) * t2 := by
          congr 1; rw [ht2]; simp only [mul_add, add_mul, mul_one, one_mul]; abel
  -- Step 3: Prove `t_2^ℋ (T_0 T_1 - T_1 T_0) t_2^ℋ = 0`, implying `[t_1^ℋ, t_2^ℋ]^2 = 0`.
  have hmid : t2 * (T0 * T1 - T1 * T0) * t2 = 0 := by
    have h1 : t2 * (T0 * T1) = T0 * T1 + T0 * T1 * T0 := by
      rw [ht2, add_mul, one_mul, ← mul_assoc, ← hbraid]
    have h2 : t2 * (T1 * T0) = q • (t2 * T0) := by
      rw [← mul_assoc, ht2T1, smul_mul_assoc]
    have h3 : (T0 * T1) * t2 = q • (T0 * t2) := by
      rw [mul_assoc, hT1t2, mul_smul_comm]
    have h4 : (T0 * T1 * T0) * t2 = q • (T1 * T0 * t2) := by
      rw [hbraid, mul_assoc, mul_assoc, hT1t2, mul_smul_comm, mul_smul_comm, mul_assoc]
    calc t2 * (T0 * T1 - T1 * T0) * t2
        = (T0 * T1 + T0 * T1 * T0 - q • (t2 * T0)) * t2 := by rw [mul_sub, h1, h2]
      _ = q • (T0 * t2) + q • (T1 * T0 * t2) - q • (t2 * T0 * t2) := by
          rw [sub_mul, add_mul, smul_mul_assoc, h3, h4]
      _ = 0 := by
          have hexp : t2 * T0 * t2 = T0 * t2 + T1 * T0 * t2 := by
            rw [ht2, add_mul, one_mul, add_mul]
          rw [hexp, smul_add, sub_self]
  rw [hcomm, sq]
  calc (T0 * T1 - T1 * T0) * t2 * ((T0 * T1 - T1 * T0) * t2)
      = (T0 * T1 - T1 * T0) * (t2 * (T0 * T1 - T1 * T0) * t2) := by simp only [mul_assoc]
    _ = 0 := by rw [hmid, mul_zero]

end TriangularConjecture

end TwoParamHeckeAlgebra

end PaperLib
