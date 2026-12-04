module

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.RepresentationTheory.Symmetric.GelfandTsetlin
public import PaperLib.RepresentationTheory.Symmetric.JucysMurphy
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
public import TauCeti.RepresentationTheory.Symmetric.Partitions

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Jucys's Class-Sum Formula, Monotone Transposition Factorizations, and Center Surjectivity

This module develops stable symmetric-function evaluation at Jucys--Murphy elements, Jucys's
elementary symmetric class-sum theorem, the unique strictly-monotone transposition factorization
in $S_n$, and the converse to Jucys's centrality theorem over characteristic-zero fields:

1. **Stable symmetric-function evaluation** (`Equiv.Perm.jucysMurphySymEval`): composition of
   `TauCeti.SymmetricFunction.specialization` and `TauCeti.jucysMurphyEval` into $R[S_n]$,
   central over any commutative ring $R$, with `@[simp]` rules on $e_k$, $h_k$, $p_k$, and $e_\mu$.
2. **Monotone transposition factorization and Jucys's class-sum theorem**: unique factorization
   `Equiv.Perm.existsUnique_strictlyMonotone_swap_list` into $(a_r \; b_r)$ ($a_r < b_r$, strictly
   increasing $b_r$), `orbitCount σ + L.length = n`, cycle-merging without cutting, exact orbit
   equality with $\langle \sigma \rangle$, and `Equiv.Perm.jucysMurphyEval_esymm_eq_sum_orbitCount`
   (identifying $\mathrm{ev}_J(e_k)$ with the sum of permutations of cycle count $n - k$, and
   $\prod_{k=1}^{n-1} J_k$ with the sum of all full $n$-cycles).
3. **Content-multiset reconstruction and center surjectivity**:
   `YoungDiagram.eq_of_map_cellContent_eq` reconstructs a Young diagram from its cell-content
   multiset; via `TauCeti.spechtOrthogonalRep`, Vieta's formula, and Lagrange interpolation in
   $e_1, \dots, e_n$, symmetric evaluations realize the primitive central idempotents of
   $\mathbb{C}[S_n]$ and surject onto $Z(K[S_n])$ over every field $K$ of characteristic zero.
4. **Concrete witnesses on $S_3$**: positive/negative `IsStrictMonotoneSwapList` witnesses,
   explicit class-sum verification, and symmetric preimages spanning $Z(\mathbb{Q}[S_3])$.

## Main declarations

- `Equiv.Perm.jucysMurphySymEval`, `Equiv.Perm.jucysMurphySymEval_def`,
  `Equiv.Perm.jucysMurphySymEval_mem_center`, `Equiv.Perm.IsStrictMonotoneSwapList`,
  `Equiv.Perm.strictMonotoneSwapList`, `Equiv.Perm.existsUnique_strictlyMonotone_swap_list`,
  `Equiv.Perm.IsStrictMonotoneSwapList.orbitCount_prod_add_length`,
  `Equiv.Perm.IsStrictMonotoneSwapList.orbitRel_closure_eq_sameCycle`,
  `Equiv.Perm.jucysMurphyEval_esymm_eq_sum_orbitCount`,
  `Equiv.Perm.jucysMurphySymEval_stableEsymm_eq_sum_classSum`,
  `Equiv.Perm.jucysMurphyEval_esymm_sub_one_eq_noncommProd`,
  `Equiv.Perm.jucysMurphyEval_esymm_sub_one_eq_sum_orbitCount_one`,
  `YoungDiagram.eq_of_map_cellContent_eq`, `Nat.Partition.cellContent_esymm_injective`,
  `Equiv.Perm.jucysMurphyEval_surjective_center`,
  `Equiv.Perm.jucysMurphySymEval_surjective_center`.
-/

public section

open scoped BigOperators TensorProduct

/-! ### Part 1: Stable Symmetric-Function Evaluation at Jucys--Murphy Elements -/

namespace Equiv.Perm

open TauCeti

section SymEvalSemiring

variable (R : Type*) [CommSemiring R]

/-- **Stable symmetric-function evaluation at Jucys--Murphy elements**: the $R$-algebra
homomorphism $\Lambda_R \to R[S_n]$ specializing symmetric functions to $n$ variables and
evaluating at $(J_0, \dots, J_{n-1})$. -/
noncomputable def jucysMurphySymEval (n : ℕ) :
    SymmetricFunction R →ₐ[R] MonoidAlgebra R (Perm (Fin n)) :=
  (jucysMurphyEval R n).comp (SymmetricFunction.specialization R n)

/-- Definitional factorization of `Equiv.Perm.jucysMurphySymEval`. -/
theorem jucysMurphySymEval_def (n : ℕ) :
    jucysMurphySymEval R n = (jucysMurphyEval R n).comp (SymmetricFunction.specialization R n) :=
  (rfl)

/-- Pointwise evaluation formula for `Equiv.Perm.jucysMurphySymEval`. -/
theorem jucysMurphySymEval_apply (n : ℕ) (f : SymmetricFunction R) :
    jucysMurphySymEval R n f = jucysMurphyEval R n (SymmetricFunction.specialization R n f) :=
  (rfl)

/-- Evaluating `Equiv.Perm.jucysMurphySymEval R n` on `DirectSum.of _ k f`. -/
theorem jucysMurphySymEval_of (n k : ℕ) (f : stableSymmetricSubmodule R k) :
    jucysMurphySymEval R n (DirectSum.of _ k f) =
      jucysMurphyEval R n (stableSymmetricProj R k n f) := by
  rw [jucysMurphySymEval_apply, SymmetricFunction.specialization_of]

/-- Evaluating `Equiv.Perm.jucysMurphySymEval R n` on $e_k$ yields $\mathrm{ev}_J(e_k)$. -/
@[simp, grind =] theorem jucysMurphySymEval_of_stableEsymm (n k : ℕ) :
    jucysMurphySymEval R n (DirectSum.of _ k (stableEsymm R k)) =
      jucysMurphyEval R n (MvPolynomial.esymm (Fin n) R k) := by
  rw [jucysMurphySymEval_of, coe_stableSymmetricProj_stableEsymm]

/-- Evaluating `Equiv.Perm.jucysMurphySymEval R n` on $h_k$ yields $\mathrm{ev}_J(h_k)$. -/
@[simp, grind =] theorem jucysMurphySymEval_of_stableHsymm (n k : ℕ) :
    jucysMurphySymEval R n (DirectSum.of _ k (stableHsymm R k)) =
      jucysMurphyEval R n (MvPolynomial.hsymm (Fin n) R k) := by
  rw [jucysMurphySymEval_of, coe_stableSymmetricProj_stableHsymm]

/-- Evaluating `Equiv.Perm.jucysMurphySymEval R n` on $p_k$ ($k \ne 0$) yields
$\mathrm{ev}_J(p_k)$. -/
@[simp, grind =] theorem jucysMurphySymEval_of_stablePsum (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    jucysMurphySymEval R n (DirectSum.of _ k (stablePsum R hk)) =
      jucysMurphyEval R n (MvPolynomial.psum (Fin n) R k) := by
  rw [jucysMurphySymEval_of, coe_stableSymmetricProj_stablePsum]

/-- Evaluating `Equiv.Perm.jucysMurphySymEval R n` on $e_\mu$ yields $\mathrm{ev}_J(e_\mu)$. -/
@[simp, grind =] theorem jucysMurphySymEval_of_stableEsymmPart (n : ℕ) {k : ℕ}
    (μ : k.Partition) :
    jucysMurphySymEval R n (DirectSum.of _ k (stableEsymmPart R μ)) =
      jucysMurphyEval R n (MvPolynomial.esymmPart (Fin n) R μ) := by
  rw [jucysMurphySymEval_of, coe_stableSymmetricProj_stableEsymmPart]

/-- Every specialization of $f \in \Lambda_R$ to $n$ variables is a symmetric polynomial. -/
theorem isSymmetric_specialization (n : ℕ) (f : SymmetricFunction R) :
    (SymmetricFunction.specialization R n f).IsSymmetric := by
  induction f using DirectSum.induction_on with
  | zero => simp [MvPolynomial.IsSymmetric.zero]
  | of k g =>
    rw [SymmetricFunction.specialization_of]
    exact (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R k n g).2).1
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

end SymEvalSemiring

section SymEvalRing

variable (R : Type*) [CommRing R]

/-- Over any commutative ring $R$, every symmetric function $f \in \Lambda_R$ evaluates at the
Jucys--Murphy elements into the center $Z(R[S_n])$. -/
theorem jucysMurphySymEval_mem_center (n : ℕ) (f : SymmetricFunction R) :
    jucysMurphySymEval R n f ∈ Subalgebra.center R (MonoidAlgebra R (Perm (Fin n))) :=
  jucysMurphyEval_mem_center R (isSymmetric_specialization R n f)

end SymEvalRing

/-! ### Part 2: Unique Strictly-Monotone Transposition Factorization -/

/-- A list `L` of pairs in `Fin n × Fin n` is a *strictly-monotone swap list* if `p.1 < p.2`
for every `p ∈ L` and `L.map Prod.snd` is strictly increasing. -/
def IsStrictMonotoneSwapList {n : ℕ} (L : List (Fin n × Fin n)) : Prop :=
  (∀ p ∈ L, p.1 < p.2) ∧ (L.map Prod.snd).Pairwise (· < ·)

@[grind =] theorem isStrictMonotoneSwapList_iff {n : ℕ} {L : List (Fin n × Fin n)} :
    IsStrictMonotoneSwapList L ↔ (∀ p ∈ L, p.1 < p.2) ∧ (L.map Prod.snd).Pairwise (· < ·) :=
  Iff.rfl

@[simp] theorem isStrictMonotoneSwapList_nil {n : ℕ} :
    IsStrictMonotoneSwapList ([] : List (Fin n × Fin n)) :=
  ⟨fun _ h ↦ by simp at h, List.Pairwise.nil⟩

@[simp] theorem isStrictMonotoneSwapList_cons {n : ℕ} {p : Fin n × Fin n}
    {L : List (Fin n × Fin n)} :
    IsStrictMonotoneSwapList (p :: L) ↔
      p.1 < p.2 ∧ (∀ q ∈ L, p.2 < q.2) ∧ IsStrictMonotoneSwapList L := by
  rw [isStrictMonotoneSwapList_iff, isStrictMonotoneSwapList_iff, List.forall_mem_cons,
    List.map_cons, List.pairwise_cons]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; tauto

theorem isStrictMonotoneSwapList_concat {n : ℕ} {L : List (Fin n × Fin n)} {p : Fin n × Fin n} :
    IsStrictMonotoneSwapList (L ++ [p]) ↔
      IsStrictMonotoneSwapList L ∧ p.1 < p.2 ∧ ∀ q ∈ L, q.2 < p.2 := by
  rw [isStrictMonotoneSwapList_iff, isStrictMonotoneSwapList_iff, List.map_append,
    List.map_singleton, List.pairwise_append]
  simp only [List.mem_singleton, List.pairwise_singleton, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, true_and]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨fun q hq ↦ h1 q (by simp [hq]), h2⟩, h1 p (by simp),
      fun q hq ↦ h3 q hq p.2 rfl⟩,
    fun ⟨⟨h1, h2⟩, hp, h3⟩ ↦ ⟨fun q hq ↦ (List.mem_append.mp hq).elim (h1 q)
      (fun h ↦ (List.mem_singleton.mp h) ▸ hp), h2, fun q hq _ hb ↦ hb ▸ h3 q hq⟩⟩

private theorem isStrictMonotoneSwapList_drop {n : ℕ} {L : List (Fin n × Fin n)}
    (hL : IsStrictMonotoneSwapList L) (k : ℕ) : IsStrictMonotoneSwapList (L.drop k) :=
  ⟨fun p hp ↦ hL.1 p (List.mem_of_mem_drop hp), by rw [List.map_drop]; exact hL.2.drop⟩

private theorem prod_map_swap_apply_of_lt {n : ℕ} {L : List (Fin n × Fin n)} {b : Fin n}
    (h1 : ∀ p ∈ L, p.1 < p.2) (h2 : ∀ p ∈ L, p.2 < b) :
    (L.map fun p ↦ Equiv.swap p.1 p.2).prod b = b := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, Perm.mul_apply,
      ih (fun q hq ↦ h1 q (by simp [hq])) (fun q hq ↦ h2 q (by simp [hq])),
      Equiv.swap_apply_of_ne_of_ne ((h1 p (by simp)).trans (h2 p (by simp))).ne'
        (h2 p (by simp)).ne']

private theorem isStrictMonotoneSwapList_map_castSucc {n : ℕ} {L : List (Fin n × Fin n)}
    (hL : IsStrictMonotoneSwapList L) :
    IsStrictMonotoneSwapList (L.map (Prod.map Fin.castSucc Fin.castSucc)) :=
  ⟨fun _ hq ↦ let ⟨p, hp, h⟩ := List.mem_map.mp hq
      h ▸ Fin.castSucc_lt_castSucc_iff.mpr (hL.1 p hp),
    by rw [List.map_map, List.pairwise_map]
       exact (List.pairwise_map.mp hL.2).imp fun hab ↦ Fin.castSucc_lt_castSucc_iff.mpr hab⟩

private theorem prod_map_swap_map_castSucc {n : ℕ} (L : List (Fin n × Fin n)) :
    ((L.map (Prod.map Fin.castSucc Fin.castSucc)).map fun p ↦ Equiv.swap p.1 p.2).prod =
      finCastSuccHom n ((L.map fun p ↦ Equiv.swap p.1 p.2).prod) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, map_mul]
    congr 1; ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last p.1).symm
        (Fin.castSucc_ne_last p.2).symm]
    · simp only [finCastSuccHom_apply_castSucc]
      rcases eq_or_ne i p.1 with rfl | hi1; · simp
      rcases eq_or_ne i p.2 with rfl | hi2; · simp
      simp [Equiv.swap_apply_of_ne_of_ne hi1 hi2,
        Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective n).ne hi1)
          ((Fin.castSucc_injective n).ne hi2)]

private theorem exists_map_castSucc_of_lt_last {n : ℕ} {L : List (Fin (n + 1) × Fin (n + 1))}
    (h1 : ∀ p ∈ L, p.1 < p.2) (h2 : ∀ p ∈ L, p.2 < Fin.last n) :
    ∃ L' : List (Fin n × Fin n), L = L'.map (Prod.map Fin.castSucc Fin.castSucc) := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons p L ih =>
    obtain ⟨L', hL'⟩ := ih (fun q hq ↦ h1 q (by simp [hq])) (fun q hq ↦ h2 q (by simp [hq]))
    have hp2 : p.2 < Fin.last n := h2 p (by simp)
    refine ⟨(⟨p.1.val, (h1 p (by simp)).trans hp2⟩, ⟨p.2.val, hp2⟩) :: L', ?_⟩
    rw [List.map_cons, ← hL']; exact congrArg (· :: L) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))

private theorem isStrictMonotoneSwapList_of_map_castSucc {n : ℕ} {L' : List (Fin n × Fin n)}
    (hL : IsStrictMonotoneSwapList (L'.map (Prod.map Fin.castSucc Fin.castSucc))) :
    IsStrictMonotoneSwapList L' :=
  ⟨fun _ hp ↦ Fin.castSucc_lt_castSucc_iff.mp (hL.1 _ (List.mem_map_of_mem hp)), by
    have hpw := hL.2; rw [List.map_map, List.pairwise_map] at hpw
    exact List.pairwise_map.mpr (hpw.imp fun hab ↦ Fin.castSucc_lt_castSucc_iff.mp hab)⟩

private theorem mul_swap_inv_last_fix_last {n : ℕ} {σ : Perm (Fin (n + 1))}
    {j : Fin n} (hj : j.castSucc = σ⁻¹ (Fin.last n)) :
    (σ * Equiv.swap j.castSucc (Fin.last n)) (Fin.last n) = Fin.last n := by
  rw [Perm.mul_apply, Equiv.swap_apply_right, hj, Perm.inv_def, Equiv.apply_symm_apply]

/-- The canonical strictly-monotone swap list factoring a permutation `σ : Equiv.Perm (Fin n)`. -/
def strictMonotoneSwapList : ∀ {n : ℕ}, Perm (Fin n) → List (Fin n × Fin n)
  | 0, _ => []
  | n + 1, σ =>
    if h : σ (Fin.last n) = Fin.last n then
      ((strictMonotoneSwapList ((finCastSuccRangeEquiv n).symm
        ⟨σ, mem_finLastStabilizer_iff.mpr h⟩)).map (Prod.map Fin.castSucc Fin.castSucc))
    else
      have hinv : σ⁻¹ (Fin.last n) ≠ Fin.last n :=
        fun hi ↦ h (by simpa using (congrArg σ hi).symm)
      let j : Fin n := ⟨(σ⁻¹ (Fin.last n)).val, Fin.val_lt_last hinv⟩
      let σ' : Perm (Fin n) := (finCastSuccRangeEquiv n).symm
        ⟨σ * Equiv.swap j.castSucc (Fin.last n),
          mem_finLastStabilizer_iff.mpr (mul_swap_inv_last_fix_last (Fin.ext rfl))⟩
      (strictMonotoneSwapList σ').map (Prod.map Fin.castSucc Fin.castSucc) ++
        [(j.castSucc, Fin.last n)]

/-- `Equiv.Perm.strictMonotoneSwapList σ` is a strictly-monotone swap list. -/
theorem isStrictMonotoneSwapList_strictMonotoneSwapList :
    ∀ {n : ℕ} (σ : Perm (Fin n)), IsStrictMonotoneSwapList (strictMonotoneSwapList σ)
  | 0, _ => isStrictMonotoneSwapList_nil
  | n + 1, σ => by
    rw [strictMonotoneSwapList]; split_ifs
    · exact isStrictMonotoneSwapList_map_castSucc
        (isStrictMonotoneSwapList_strictMonotoneSwapList _)
    · rw [isStrictMonotoneSwapList_concat]
      exact ⟨isStrictMonotoneSwapList_map_castSucc
        (isStrictMonotoneSwapList_strictMonotoneSwapList _), Fin.castSucc_lt_last _,
        fun q hq ↦ let ⟨p, _, hp⟩ := List.mem_map.mp hq; hp ▸ Fin.castSucc_lt_last p.2⟩

/-- The product of transpositions in `Equiv.Perm.strictMonotoneSwapList σ` equals `σ`. -/
theorem prod_map_swap_strictMonotoneSwapList :
    ∀ {n : ℕ} (σ : Perm (Fin n)),
      ((strictMonotoneSwapList σ).map fun p ↦ Equiv.swap p.1 p.2).prod = σ
  | 0, σ => by rw [strictMonotoneSwapList, List.map_nil, List.prod_nil]; exact Subsingleton.elim _ _
  | n + 1, σ => by
    rw [strictMonotoneSwapList]; split_ifs with h
    · rw [prod_map_swap_map_castSucc, prod_map_swap_strictMonotoneSwapList]
      exact finCastSuccHom_finCastSuccRangeEquiv_symm ⟨σ, mem_finLastStabilizer_iff.mpr h⟩
    · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        prod_map_swap_map_castSucc, prod_map_swap_strictMonotoneSwapList,
        finCastSuccHom_finCastSuccRangeEquiv_symm]
      dsimp only; rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Uniqueness of the strictly-monotone transposition factorization. -/
theorem eq_strictMonotoneSwapList :
    ∀ {n : ℕ} {σ : Perm (Fin n)} {L : List (Fin n × Fin n)},
      IsStrictMonotoneSwapList L → (L.map fun p ↦ Equiv.swap p.1 p.2).prod = σ →
      L = strictMonotoneSwapList σ
  | 0, _, L, _, _ => by cases L with | nil => rfl | cons p _ => exact p.1.elim0
  | n + 1, σ, L, hL, hprod => by
    rw [strictMonotoneSwapList]
    induction L using List.reverseRecOn with
    | nil =>
      rw [List.map_nil, List.prod_nil] at hprod; subst hprod
      have h1last : (1 : Perm (Fin (n + 1))) (Fin.last n) = Fin.last n := rfl
      rw [dite_eq_left h1last,
        show (finCastSuccRangeEquiv n).symm ⟨1, mem_finLastStabilizer_iff.mpr rfl⟩ = 1 from
          map_one _,
        ← eq_strictMonotoneSwapList (n := n) isStrictMonotoneSwapList_nil (by simp), List.map_nil]
    | append_singleton M q =>
      obtain ⟨hM, hq12, hMlt⟩ := isStrictMonotoneSwapList_concat.mp hL
      rcases eq_or_lt_of_le (Fin.le_last q.2) with hq_last | hq_lt
      · have hfixM := prod_map_swap_apply_of_lt hM.1 fun p hp ↦ hq_last ▸ hMlt p hp
        have hσ_ne : σ (Fin.last n) ≠ Fin.last n := fun hfix ↦ by
          rw [← hprod, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
            Perm.mul_apply, hq_last, Equiv.swap_apply_right] at hfix
          have hinvM := congrArg (⇑((M.map fun p ↦ Equiv.swap p.1 p.2).prod⁻¹)) hfix
          rw [Perm.inv_eq_iff_eq.mpr hfixM.symm, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
            at hinvM
          exact (hq12.trans_eq hq_last).ne hinvM
        rw [dite_eq_right hσ_ne]
        have hq1_eq : q.1 = σ⁻¹ (Fin.last n) := by
          have happ := congrArg (fun π : Perm (Fin (n + 1)) ↦ π⁻¹ (Fin.last n)) hprod
          rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
            mul_inv_rev, Equiv.swap_inv, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr hfixM.symm,
            hq_last, Equiv.swap_apply_right] at happ
          exact happ
        obtain ⟨M', rfl⟩ := exists_map_castSucc_of_lt_last hM.1 fun p hp ↦ hq_last ▸ hMlt p hp
        have hinv : σ⁻¹ (Fin.last n) ≠ Fin.last n :=
          fun hi ↦ hσ_ne (by simpa using (congrArg σ hi).symm)
        let j : Fin n := ⟨(σ⁻¹ (Fin.last n)).val, Fin.val_lt_last hinv⟩
        have hj_eq : j.castSucc = q.1 := by rw [hq1_eq]; rfl
        have hq_swap : Equiv.swap q.1 q.2 = Equiv.swap j.castSucc (Fin.last n) := by
          rw [hj_eq, hq_last]
        have hM'_eq : (M'.map fun p ↦ Equiv.swap p.1 p.2).prod =
            (finCastSuccRangeEquiv n).symm ⟨σ * Equiv.swap j.castSucc (Fin.last n),
              mem_finLastStabilizer_iff.mpr (mul_swap_inv_last_fix_last (Fin.ext rfl))⟩ := by
          apply finCastSuccHom_injective n
          rw [finCastSuccHom_finCastSuccRangeEquiv_symm]
          calc
            finCastSuccHom n (M'.map fun p ↦ Equiv.swap p.1 p.2).prod
                = ((M'.map (Prod.map Fin.castSucc Fin.castSucc)).map
                    fun p ↦ Equiv.swap p.1 p.2).prod := (prod_map_swap_map_castSucc M').symm
            _ = (((M'.map (Prod.map Fin.castSucc Fin.castSucc)).map
                    fun p ↦ Equiv.swap p.1 p.2).prod * Equiv.swap q.1 q.2) *
                  Equiv.swap q.1 q.2 := by rw [mul_assoc, Equiv.swap_mul_self, mul_one]
            _ = σ * Equiv.swap j.castSucc (Fin.last n) := by
              have hq_prod : ((M'.map (Prod.map Fin.castSucc Fin.castSucc)).map
                    fun p ↦ Equiv.swap p.1 p.2).prod * Equiv.swap q.1 q.2 =
                  ((M'.map (Prod.map Fin.castSucc Fin.castSucc) ++ [q]).map
                    fun p ↦ Equiv.swap p.1 p.2).prod := by
                rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
              rw [hq_prod, hprod, hq_swap]
        rw [eq_strictMonotoneSwapList (isStrictMonotoneSwapList_of_map_castSucc hM) hM'_eq]
        congr 2; exact Prod.ext hj_eq.symm hq_last
      · have hL_lt : ∀ p ∈ M ++ [q], p.2 < Fin.last n := fun p hp ↦
          (List.mem_append.mp hp).elim (fun hp' ↦ (hMlt p hp').trans hq_lt)
            (fun hp' ↦ List.mem_singleton.mp hp' ▸ hq_lt)
        have hσ_fix : σ (Fin.last n) = Fin.last n := hprod ▸ prod_map_swap_apply_of_lt hL.1 hL_lt
        rw [dite_eq_left hσ_fix]
        obtain ⟨L', hL'⟩ := exists_map_castSucc_of_lt_last hL.1 hL_lt
        have hL'_eq : (L'.map fun p ↦ Equiv.swap p.1 p.2).prod =
            (finCastSuccRangeEquiv n).symm ⟨σ, mem_finLastStabilizer_iff.mpr hσ_fix⟩ := by
          apply finCastSuccHom_injective n
          rw [finCastSuccHom_finCastSuccRangeEquiv_symm, ← prod_map_swap_map_castSucc, ← hL', hprod]
        rw [hL', eq_strictMonotoneSwapList (isStrictMonotoneSwapList_of_map_castSucc (hL' ▸ hL))
          hL'_eq]

/-- **Unique strictly-monotone transposition factorization** in $S_n$. -/
theorem existsUnique_strictlyMonotone_swap_list {n : ℕ} (σ : Perm (Fin n)) :
    ∃! L : List (Fin n × Fin n),
      IsStrictMonotoneSwapList L ∧ (L.map fun p ↦ Equiv.swap p.1 p.2).prod = σ :=
  ⟨strictMonotoneSwapList σ,
    ⟨isStrictMonotoneSwapList_strictMonotoneSwapList σ, prod_map_swap_strictMonotoneSwapList σ⟩,
    fun _ ⟨hL, hprod⟩ ↦ eq_strictMonotoneSwapList hL hprod⟩

/-- Reversing a strictly-monotone swap list yields a `List.IsSwapForest`. -/
theorem IsStrictMonotoneSwapList.isSwapForest_reverse {n : ℕ} {L : List (Fin n × Fin n)}
    (hL : IsStrictMonotoneSwapList L) : L.reverse.IsSwapForest := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton M p ih =>
    obtain ⟨hM, hp12, hMlt⟩ := isStrictMonotoneSwapList_concat.mp hL
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.isSwapForest_cons]
    refine ⟨ih hM, ?_, hp12.ne⟩
    rw [List.reverse_reverse]
    simpa only [List.map_map, Function.comp_def, Function.uncurry_def] using
      prod_map_swap_apply_of_lt hM.1 hMlt

/-- `orbitCount (L.map fun p ↦ Equiv.swap p.1 p.2).prod + L.length = n`. -/
theorem IsStrictMonotoneSwapList.orbitCount_prod_add_length {n : ℕ} {L : List (Fin n × Fin n)}
    (hL : IsStrictMonotoneSwapList L) :
    orbitCount (L.map fun p ↦ Equiv.swap p.1 p.2).prod + L.length = n := by
  simpa only [List.reverse_reverse, List.length_reverse, Nat.card_eq_fintype_card, Fintype.card_fin,
    List.map_map, Function.comp_def, Function.uncurry_def] using
    hL.isSwapForest_reverse.orbitCount_add_length

/-- For every `σ : Equiv.Perm (Fin n)`, `orbitCount σ + (strictMonotoneSwapList σ).length = n`. -/
theorem orbitCount_add_length_strictMonotoneSwapList {n : ℕ} (σ : Perm (Fin n)) :
    orbitCount σ + (strictMonotoneSwapList σ).length = n := by
  have h := (isStrictMonotoneSwapList_strictMonotoneSwapList σ).orbitCount_prod_add_length
  rwa [prod_map_swap_strictMonotoneSwapList] at h

/-- Every swap in `L` connects two points in distinct cycles of the prefix product. -/
theorem IsStrictMonotoneSwapList.not_sameCycle_take_prod {n : ℕ} {L : List (Fin n × Fin n)}
    (hL : IsStrictMonotoneSwapList L) (i : Fin L.length) :
    ¬ ((L.take i).map fun p ↦ Equiv.swap p.1 p.2).prod.SameCycle (L.get i).1 (L.get i).2 := by
  have hpw := List.pairwise_iff_getElem.mp hL.2
  have hfix : ((L.take i).map fun p ↦ Equiv.swap p.1 p.2).prod (L.get i).2 = (L.get i).2 := by
    refine prod_map_swap_apply_of_lt (fun p hp ↦ hL.1 p (List.mem_of_mem_take hp)) fun p hp ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hji : j < i.val := by have := List.length_take_le i.val L; omega
    rw [List.getElem_take, List.get_eq_getElem]
    have hlt := hpw j i.val (by simp [hji.trans i.isLt]) (by simp) hji
    simp only [List.getElem_map] at hlt; exact hlt
  exact fun hsc ↦ (hL.1 (L.get i) (List.get_mem L i)).ne (hsc.eq_of_right hfix)

/-- Left-to-right cycle merging along a strictly-monotone swap list. -/
theorem IsStrictMonotoneSwapList.orbitCount_take_succ_add_one {n : ℕ} {L : List (Fin n × Fin n)}
    (hL : IsStrictMonotoneSwapList L) (i : Fin L.length) :
    orbitCount ((L.take (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod + 1 =
      orbitCount ((L.take i).map fun p ↦ Equiv.swap p.1 p.2).prod := by
  rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton]
  exact orbitCount_mul_swap_add_one_of_not_sameCycle (hL.not_sameCycle_take_prod i)

/-- Every swap in `L` merges two distinct cycles of the suffix product (never cuts a cycle). -/
theorem IsStrictMonotoneSwapList.not_sameCycle_drop_prod {n : ℕ} {L : List (Fin n × Fin n)}
    (hL : IsStrictMonotoneSwapList L) (i : Fin L.length) :
    ¬ ((L.drop (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod.SameCycle
        (L.get i).1 (L.get i).2 := by
  have h1 := (isStrictMonotoneSwapList_drop hL i).orbitCount_prod_add_length
  have h2 := (isStrictMonotoneSwapList_drop hL (i + 1)).orbitCount_prod_add_length
  have hdrop_eq : ((L.drop i).map fun p ↦ Equiv.swap p.1 p.2).prod =
      Equiv.swap (L.get i).1 (L.get i).2 *
        ((L.drop (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod := by
    rw [List.drop_eq_getElem_cons i.isLt, List.map_cons, List.prod_cons]; rfl
  have horb : orbitCount (Equiv.swap (L.get i).1 (L.get i).2 *
        ((L.drop (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod) + 1 =
      orbitCount ((L.drop (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod := by
    rw [← hdrop_eq]; simp only [List.length_drop] at h1 h2; have := i.isLt; omega
  intro hsc
  have hsplit_orb := orbitCount_swap_mul_of_sameCycle (hL.1 (L.get i) (List.get_mem L i)).ne hsc
  omega

/-- Right-to-left cycle merging along a strictly-monotone swap list. -/
theorem IsStrictMonotoneSwapList.orbitCount_drop_add_one {n : ℕ} {L : List (Fin n × Fin n)}
    (hL : IsStrictMonotoneSwapList L) (i : Fin L.length) :
    orbitCount ((L.drop i).map fun p ↦ Equiv.swap p.1 p.2).prod + 1 =
      orbitCount ((L.drop (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod := by
  rw [List.drop_eq_getElem_cons i.isLt, List.map_cons, List.prod_cons]
  exact orbitCount_swap_mul_add_one_of_not_sameCycle (hL.not_sameCycle_drop_prod i)

/-- **Exact orbit equality**: the subgroup generated by the transpositions of a strictly-monotone
swap list `L` has the exact same orbits on `Fin n` as its product. -/
theorem IsStrictMonotoneSwapList.exists_mem_closure_iff_sameCycle {n : ℕ}
    {L : List (Fin n × Fin n)} (hL : IsStrictMonotoneSwapList L) (x y : Fin n) :
    (∃ g ∈ Subgroup.closure {τ : Perm (Fin n) | ∃ p ∈ L, τ = Equiv.swap p.1 p.2}, g x = y) ↔
      (L.map fun p ↦ Equiv.swap p.1 p.2).prod.SameCycle x y := by
  induction L using List.reverseRecOn generalizing x y with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, Set.ofPred_false, Subgroup.closure_empty,
      Subgroup.mem_bot, exists_eq_left, List.map_nil, List.prod_nil, Perm.one_apply, sameCycle_one]
  | append_singleton M q ih =>
    obtain ⟨hM, _, hMlt⟩ := isStrictMonotoneSwapList_concat.mp hL
    let τ : Perm (Fin n) := (M.map fun p ↦ Equiv.swap p.1 p.2).prod
    let σ : Perm (Fin n) := ((M ++ [q]).map fun p ↦ Equiv.swap p.1 p.2).prod
    have hσ_eq : σ = τ * Equiv.swap q.1 q.2 := by simp [σ, τ]
    have hfixτ : τ q.2 = q.2 := prod_map_swap_apply_of_lt hM.1 hMlt
    constructor
    · rintro ⟨g, hg, rfl⟩
      let Hσ : Subgroup (Perm (Fin n)) :=
        { carrier := {f | ∀ z, σ.SameCycle z (f z)}
          one_mem' := fun z ↦ SameCycle.refl σ z
          mul_mem' := fun hf₁ hf₂ z ↦ (hf₂ z).trans (hf₁ _)
          inv_mem' := fun {f} hf z ↦ by
            have h := (hf (f⁻¹ z)).symm; rwa [Perm.inv_def, Equiv.apply_symm_apply] at h }
      have hle : Subgroup.closure {π : Perm (Fin n) | ∃ p ∈ M ++ [q], π = Equiv.swap p.1 p.2} ≤
          Hσ := Subgroup.closure_le Hσ |>.mpr <| by
        rintro f ⟨p, hp, rfl⟩ z
        rcases List.mem_append.mp hp with hpM | hpq
        · refine SameCycle.of_forall_sameCycle_apply (fun w ↦ ?_)
            ((ih hM z (Equiv.swap p.1 p.2 z)).mp
              ⟨Equiv.swap p.1 p.2, Subgroup.subset_closure ⟨p, hpM, rfl⟩, rfl⟩)
          rcases eq_or_ne w q.1 with rfl | hwa
          · have hσ1 : σ q.1 = q.2 := by
              rw [hσ_eq, Perm.mul_apply, Equiv.swap_apply_left, hfixτ]
            have hσ2 : σ q.2 = τ q.1 := by rw [hσ_eq, Perm.mul_apply, Equiv.swap_apply_right]
            exact ⟨2, by rw [zpow_two, Perm.mul_apply, hσ1, hσ2]⟩
          rcases eq_or_ne w q.2 with rfl | hwb
          · exact ⟨0, hfixτ.symm⟩
          · exact ⟨1, by rw [zpow_one, hσ_eq, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwa hwb]⟩
        · rw [List.mem_singleton] at hpq; rw [hpq]
          have hq12_sc : σ.SameCycle q.1 q.2 :=
            ⟨1, by rw [zpow_one, hσ_eq, Perm.mul_apply, Equiv.swap_apply_left, hfixτ]⟩
          rcases eq_or_ne z q.1 with rfl | hza; · simpa using hq12_sc
          rcases eq_or_ne z q.2 with rfl | hzb; · simpa using hq12_sc.symm
          · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
      exact hle hg x
    · rintro ⟨k, rfl⟩
      have hσ_mem : σ ∈
          Subgroup.closure {π : Perm (Fin n) | ∃ p ∈ M ++ [q], π = Equiv.swap p.1 p.2} :=
        Subgroup.list_prod_mem _ fun π hπ ↦
          let ⟨p, hp, h⟩ := List.mem_map.mp hπ; h ▸ Subgroup.subset_closure ⟨p, hp, rfl⟩
      exact ⟨σ ^ k, zpow_mem hσ_mem k, rfl⟩

/-- `Set.range`-indexed version of `exists_mem_closure_iff_sameCycle`. -/
theorem IsStrictMonotoneSwapList.exists_mem_closure_range_iff_sameCycle {n : ℕ}
    {L : List (Fin n × Fin n)} (hL : IsStrictMonotoneSwapList L) (x y : Fin n) :
    (∃ g ∈ Subgroup.closure (Set.range fun i : Fin L.length ↦
        Equiv.swap (L.get i).1 (L.get i).2), g x = y) ↔
      (L.map fun p ↦ Equiv.swap p.1 p.2).prod.SameCycle x y := by
  have hset : (Set.range fun i : Fin L.length ↦ Equiv.swap (L.get i).1 (L.get i).2) =
      {τ : Perm (Fin n) | ∃ p ∈ L, τ = Equiv.swap p.1 p.2} := by
    ext τ; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨L.get i, List.get_mem L i, hi.symm⟩, fun ⟨p, hp, hτ⟩ ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp; exact ⟨⟨i, hi⟩, hτ.symm⟩
  rw [hset]; exact hL.exists_mem_closure_iff_sameCycle x y

/-- Setoid equality: the orbit relation of the generated subgroup equals `SameCycle.setoid`. -/
theorem IsStrictMonotoneSwapList.orbitRel_closure_eq_sameCycle {n : ℕ}
    {L : List (Fin n × Fin n)} (hL : IsStrictMonotoneSwapList L) :
    MulAction.orbitRel (Subgroup.closure {τ : Perm (Fin n) | ∃ p ∈ L, τ = Equiv.swap p.1 p.2})
        (Fin n) =
      Equiv.Perm.SameCycle.setoid (L.map fun p ↦ Equiv.swap p.1 p.2).prod := by
  ext x y; rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨⟨g, hg⟩, h⟩ ↦ ((hL.exists_mem_closure_iff_sameCycle y x).mp ⟨g, hg, h⟩).symm,
    fun hxy ↦ let ⟨g, hg, hgx⟩ := (hL.exists_mem_closure_iff_sameCycle y x).mpr hxy.symm
      ⟨⟨g, hg⟩, hgx⟩⟩

/-! ### Part 3: Jucys's Elementary Symmetric Class-Sum Formula -/

section ClassSumSemiring

variable (R : Type*) [CommSemiring R]

/-- Restricting `TauCeti.jucysMurphyEval R (n + 1)` along `MvPolynomial.rename Fin.castSucc`. -/
theorem jucysMurphyEval_rename_castSucc {n : ℕ} (P : MvPolynomial (Fin n) R) :
    jucysMurphyEval R (n + 1) (MvPolynomial.rename Fin.castSucc P) =
      MonoidAlgebra.mapDomainAlgHom R R (finCastSuccHom n) (jucysMurphyEval R n P) := by
  have hcomp : (jucysMurphyEval R (n + 1)).comp (MvPolynomial.rename Fin.castSucc) =
      (MonoidAlgebra.mapDomainAlgHom R R (finCastSuccHom n)).comp (jucysMurphyEval R n) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, jucysMurphyEval_X]
    rw [finCastSuccHom_def, mapDomainAlgHom_finSumPerm_jucysMurphy]
  exact DFunLike.congr_fun hcomp P

private theorem esymm_fin_succ (n k : ℕ) :
    MvPolynomial.esymm (Fin (n + 1)) R (k + 1) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) R (k + 1)) +
        MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) R k) *
          MvPolynomial.X (Fin.last n) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
    ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp
  have hnot : Fin.last n ∉ Finset.univ.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and, not_exists]
    exact fun i ↦ Fin.castSucc_ne_last i
  have hval : (Finset.univ : Finset (Fin (n + 1))).val =
      Fin.last n ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.castSucc := by
    rw [huniv, Finset.insert_val_of_notMem hnot, Finset.map_val]; rfl
  rw [MvPolynomial.esymm_eq_multiset_esymm, hval, Multiset.map_cons, Multiset.esymm_cons,
    Multiset.map_map]
  have hsub (m : ℕ) : ((Finset.univ : Finset (Fin n)).val.map
        (MvPolynomial.X (R := R) ∘ Fin.castSucc)).esymm m =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) R m) := by
    have hren : (MvPolynomial.rename (Fin.castSucc : Fin n → Fin (n + 1)) :
          MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R) =
        MvPolynomial.aeval (MvPolynomial.X ∘ Fin.castSucc) :=
      MvPolynomial.algHom_ext fun _ ↦ by simp
    rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) R m (MvPolynomial.X ∘ Fin.castSucc)]
    exact DFunLike.congr_fun hren.symm _
  rw [hsub (k + 1), hsub k, mul_comm]

/-- **Jucys's Elementary Symmetric Class-Sum Formula**: over any commutative semiring `R`,
$\mathrm{ev}_J(e_k)$ equals the sum of all $\sigma \in S_n$ with `orbitCount σ + k = n`. -/
theorem jucysMurphyEval_esymm_eq_sum_orbitCount (n k : ℕ) :
    jucysMurphyEval R n (MvPolynomial.esymm (Fin n) R k) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ orbitCount σ + k = n),
        MonoidAlgebra.single σ (1 : R) := by
  classical
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have hfilt : Finset.univ.filter (fun σ : Perm (Fin 0) ↦ orbitCount σ + 0 = 0) = {1} := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [Subsingleton.elim σ 1, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]; simp
      rw [MvPolynomial.esymm_zero, map_one, MonoidAlgebra.one_def, hfilt, Finset.sum_singleton]
    | succ k =>
      rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty,
        map_zero, (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by simp :
          Finset.univ.filter (fun σ : Perm (Fin 0) ↦ orbitCount σ + (k + 1) = 0) = ∅),
        Finset.sum_empty]
  | succ n ih =>
    cases k with
    | zero =>
      have hfilt : Finset.univ.filter (fun σ : Perm (Fin (n + 1)) ↦ orbitCount σ + 0 = n + 1) =
          {1} := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by
          rw [h, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
        have hlt := orbitCount_lt_card_of_ne_one hne
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlt; omega
      rw [MvPolynomial.esymm_zero, map_one, MonoidAlgebra.one_def, hfilt, Finset.sum_singleton]
    | succ k =>
      have horb_cast (σ : Perm (Fin n)) : orbitCount (finCastSuccHom n σ) = orbitCount σ + 1 := by
        rw [finCastSuccHom_eq_finSumPerm, orbitCount_finSumPerm, orbitCount_one,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [esymm_fin_succ, map_add, map_mul, jucysMurphyEval_rename_castSucc,
        jucysMurphyEval_rename_castSucc, jucysMurphyEval_X, ih (k + 1), ih k, map_sum, map_sum]
      have hmap1 :
          ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ orbitCount σ + (k + 1) = n),
              MonoidAlgebra.mapDomainAlgHom R R (finCastSuccHom n)
                (MonoidAlgebra.single σ (1 : R)) =
            ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (n + 1)) ↦
                orbitCount σ + (k + 1) = n + 1 ∧ σ (Fin.last n) = Fin.last n),
              MonoidAlgebra.single σ (1 : R) := by
        refine Finset.sum_bij (fun σ _ ↦ finCastSuccHom n σ)
          (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [horb_cast]; have := (Finset.mem_filter.mp hσ).2; omega,
            finCastSuccHom_apply_last σ⟩)
          (fun _ _ _ _ h ↦ finCastSuccHom_injective n h) (fun τ hτ ↦ ?_) (fun _ _ ↦ by simp)
        rw [Finset.mem_filter] at hτ
        let σ := (finCastSuccRangeEquiv n).symm ⟨τ, mem_finLastStabilizer_iff.mpr hτ.2.2⟩
        have hστ : finCastSuccHom n σ = τ := finCastSuccHom_finCastSuccRangeEquiv_symm _
        have h1 := horb_cast σ; rw [hστ] at h1; have h2 := hτ.2.1
        exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hστ⟩
      have hlast : jucysMurphy R (Fin.last n) =
          ∑ j : Fin n, MonoidAlgebra.single (Equiv.swap j.castSucc (Fin.last n)) (1 : R) := by
        rw [jucysMurphy_def]
        exact Finset.sum_bij (fun i hi ↦ ⟨i.val, Fin.lt_def.mp (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨j.castSucc, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
      have hmap2 :
          (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ orbitCount σ + k = n),
              MonoidAlgebra.mapDomainAlgHom R R (finCastSuccHom n)
                (MonoidAlgebra.single σ (1 : R))) *
            jucysMurphy R (Fin.last n) =
            ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (n + 1)) ↦
                orbitCount σ + (k + 1) = n + 1 ∧ σ (Fin.last n) ≠ Fin.last n),
              MonoidAlgebra.single σ (1 : R) := by
        rw [hlast, Finset.sum_mul]
        simp_rw [Finset.mul_sum, MonoidAlgebra.mapDomainAlgHom_apply,
          MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul]
        rw [← Finset.sum_product']
        have happ (σ : Perm (Fin n)) (j : Fin n) :
            (finCastSuccHom n σ * Equiv.swap j.castSucc (Fin.last n))⁻¹ (Fin.last n) =
              j.castSucc := by
          rw [mul_inv_rev, Equiv.swap_inv, Perm.mul_apply,
            Perm.inv_eq_iff_eq.mpr (finCastSuccHom_apply_last σ).symm, Equiv.swap_apply_right]
        refine Finset.sum_bij
          (fun p _ ↦ finCastSuccHom n p.1 * Equiv.swap p.2.castSucc (Fin.last n))
          (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun τ hτ ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have hsp := orbitCount_mul_swap_add_one (τ := finCastSuccHom n p.1) (p := Fin.last n)
            (a := p.2.castSucc) (finCastSuccHom_apply_last p.1) (Fin.castSucc_ne_last p.2)
          have := horb_cast p.1
          refine ⟨by omega, fun hfix ↦ Fin.castSucc_ne_last p.2 ?_⟩
          have hinj := Perm.inv_eq_iff_eq.mpr hfix.symm; rwa [happ] at hinj
        · have hinv := congrArg (fun π : Perm (Fin (n + 1)) ↦ π⁻¹ (Fin.last n)) heq
          rw [happ, happ] at hinv; have hj : p₁.2 = p₂.2 := Fin.castSucc_injective n hinv
          exact Prod.ext (finCastSuccHom_injective n <| by
            simpa [hj, mul_assoc] using congrArg (· * Equiv.swap p₁.2.castSucc (Fin.last n)) heq) hj
        · rw [Finset.mem_filter] at hτ
          have hinv : τ⁻¹ (Fin.last n) ≠ Fin.last n :=
            fun hi ↦ hτ.2.2 (by simpa using (congrArg τ hi).symm)
          let j : Fin n := ⟨(τ⁻¹ (Fin.last n)).val, Fin.val_lt_last hinv⟩
          let π : Perm (Fin (n + 1)) := τ * Equiv.swap j.castSucc (Fin.last n)
          let σ := (finCastSuccRangeEquiv n).symm ⟨π, mem_finLastStabilizer_iff.mpr
            (by simp [π, show j.castSucc = τ⁻¹ (Fin.last n) from Fin.ext rfl])⟩
          have hστ : finCastSuccHom n σ * Equiv.swap j.castSucc (Fin.last n) = τ := by
            rw [finCastSuccHom_finCastSuccRangeEquiv_symm]; simp [π, mul_assoc]
          have hsp := orbitCount_mul_swap_add_one (τ := finCastSuccHom n σ) (p := Fin.last n)
            (a := j.castSucc) (finCastSuccHom_apply_last σ) (Fin.castSucc_ne_last j)
          have h1 := horb_cast σ; rw [hστ] at hsp; have h2 := hτ.2.1
          have horb_σ : orbitCount σ + k = n := by omega
          exact ⟨(σ, j), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, horb_σ⟩, Finset.mem_univ _⟩, hστ⟩
      rw [hmap1, hmap2, ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun σ : Perm (Fin (n + 1)) ↦ orbitCount σ + (k + 1) = n + 1))
        (fun σ ↦ σ (Fin.last n) = Fin.last n)]
      simp only [Finset.filter_filter]

/-- **Class-sum form of Jucys's theorem**:
`jucysMurphySymEval R n (DirectSum.of _ k (stableEsymm R k))` equals the sum of `classSum R C`
over conjugacy classes `C` of cycle count `n - k`. -/
theorem jucysMurphySymEval_stableEsymm_eq_sum_classSum (n k : ℕ) :
    jucysMurphySymEval R n (DirectSum.of _ k (stableEsymm R k)) =
      ∑ C ∈ Finset.univ.filter (fun C : ConjClasses (Perm (Fin n)) ↦
          (permConjClassPartition C).parts.card + k = n),
        classSum R C := by
  classical
  rw [jucysMurphySymEval_of_stableEsymm, jucysMurphyEval_esymm_eq_sum_orbitCount]
  refine MonoidAlgebra.ext (Finsupp.ext fun σ ↦ ?_)
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, classSum_coeff]
  have horb : (permConjClassPartition (ConjClasses.mk σ)).parts.card = orbitCount σ := by
    rw [permConjClassPartition_mk, orbitCount_eq_card_parts_partition]
  by_cases hσ : orbitCount σ + k = n
  · rw [Finset.sum_eq_single σ (fun x _ hx ↦ ite_eq_right fun h ↦ hx h)
        (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩) h),
      Finset.sum_eq_single (ConjClasses.mk σ) (fun C _ hC ↦ ite_eq_right fun h ↦ hC h.symm)
        (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [horb]⟩) h)]
    simp
  · rw [Finset.sum_eq_zero (fun x hx ↦ ite_eq_right fun h ↦ hσ (by
          rw [← h]; exact (Finset.mem_filter.mp hx).2)),
      Finset.sum_eq_zero (fun C hC ↦ ite_eq_right fun h ↦ hσ (by
          rw [← horb, h]; exact (Finset.mem_filter.mp hC).2))]

/-- **Partition-sum form of Jucys's theorem**. -/
theorem jucysMurphySymEval_stableEsymm_eq_sum_classSum_partition (n k : ℕ) :
    jucysMurphySymEval R n (DirectSum.of _ k (stableEsymm R k)) =
      ∑ lam ∈ Finset.univ.filter (fun lam : n.Partition ↦ lam.parts.card + k = n),
        classSum R (partitionEquivConjClasses n lam) := by
  classical
  rw [jucysMurphySymEval_stableEsymm_eq_sum_classSum]
  refine Finset.sum_bij (fun C _ ↦ (partitionEquivConjClasses n).symm C)
    (fun C hC ↦ ?_) (fun _ _ _ _ h ↦ (partitionEquivConjClasses n).symm.injective h)
    (fun lam hlam ↦ ⟨partitionEquivConjClasses n lam, ?_,
      (partitionEquivConjClasses n).symm_apply_apply lam⟩) (fun _ _ ↦ by simp)
  · obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [parts_partitionEquivConjClasses_symm_mk]
    simpa [permConjClassPartition_mk] using (Finset.mem_filter.mp hC).2
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [permConjClassPartition_partitionEquivConjClasses,
      parts_equivCast (Fintype.card_fin n).symm]
    exact (Finset.mem_filter.mp hlam).2

/-- Specialization to $k = n - 1$ ($n \ge 1$): $\mathrm{ev}_J(e_{n-1}) = \prod_{k=1}^{n-1} J_k$. -/
theorem jucysMurphyEval_esymm_sub_one_eq_noncommProd {n : ℕ} (hn : 1 ≤ n) :
    jucysMurphyEval R n (MvPolynomial.esymm (Fin n) R (n - 1)) =
      (Finset.univ.filter (0 < ·.val)).noncommProd (jucysMurphy R)
        (fun j _ k _ _ ↦ commute_jucysMurphy R j k) := by
  classical
  rw [MvPolynomial.esymm, map_sum]
  let z : Fin n := ⟨0, hn⟩
  let s₀ : Finset (Fin n) := Finset.univ.filter (0 < ·.val)
  have hs₀_eq : Finset.univ.erase z = s₀ := by
    ext x; simp [s₀, z, Fin.ext_iff, Nat.pos_iff_ne_zero]
  have hs₀_card : s₀.card = n - 1 := by
    rw [← hs₀_eq, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
  have hcomm : Pairwise (Function.onFun Commute (jucysMurphy R (n := n))) :=
    fun j k _ ↦ commute_jucysMurphy R j k
  have hprod_eq : ∀ t : Finset (Fin n), jucysMurphyEval R n (∏ i ∈ t, MvPolynomial.X i) =
      t.noncommProd (jucysMurphy R) (hcomm.set_pairwise t) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, map_mul, jucysMurphyEval_X, ih,
        Finset.noncommProd_insert_of_notMem s a (jucysMurphy R)
          (hcomm.set_pairwise (↑(insert a s))) ha]
  rw [Finset.sum_eq_single s₀]
  · exact hprod_eq s₀
  · intro t ht hne; rw [Finset.mem_powersetCard] at ht
    by_cases hz : z ∈ t
    · rw [← Finset.mul_prod_erase t _ hz, map_mul, jucysMurphyEval_X,
        jucysMurphy_eq_zero_of_val_eq_zero R rfl, zero_mul]
    · exact (hne (Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.pos_of_ne_zero fun h0 ↦
          hz ((show x = z from Fin.ext h0) ▸ hx)⟩)
        (by rw [hs₀_card, ht.2]))).elim
  · intro h; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs₀_card⟩) h

/-- List-product form of `Equiv.Perm.jucysMurphyEval_esymm_sub_one_eq_noncommProd`. -/
theorem jucysMurphyEval_esymm_sub_one_eq_list_prod {n : ℕ} (hn : 1 ≤ n) :
    jucysMurphyEval R n (MvPolynomial.esymm (Fin n) R (n - 1)) =
      (((List.finRange n).filter (0 < ·.val)).map (jucysMurphy R)).prod := by
  classical
  rw [jucysMurphyEval_esymm_sub_one_eq_noncommProd R hn]
  have htoFinset : ((List.finRange n).filter (0 < ·.val)).toFinset =
      Finset.univ.filter (0 < ·.val) := by ext x; simp
  rw [← htoFinset]
  exact Finset.noncommProd_toFinset ((List.finRange n).filter (0 < ·.val))
    (jucysMurphy R) (fun j _ k _ _ ↦ commute_jucysMurphy R j k) ((List.nodup_finRange n).filter _)

/-- For $n \ge 1$, $\mathrm{ev}_J(e_{n-1})$ equals the sum of all full $n$-cycles. -/
theorem jucysMurphyEval_esymm_sub_one_eq_sum_orbitCount_one {n : ℕ} (hn : 1 ≤ n) :
    jucysMurphyEval R n (MvPolynomial.esymm (Fin n) R (n - 1)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ orbitCount σ = 1),
        MonoidAlgebra.single σ (1 : R) := by
  rw [jucysMurphyEval_esymm_eq_sum_orbitCount]
  exact Finset.sum_congr (Finset.filter_congr fun _ _ ↦ by omega) fun _ _ ↦ rfl

/-- For $n \ge 1$, $\prod_{k=1}^{n-1} J_k$ equals the sum of all full $n$-cycles. -/
theorem noncommProd_jucysMurphy_eq_sum_orbitCount_one {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (0 < ·.val)).noncommProd (jucysMurphy R)
        (fun j _ k _ _ ↦ commute_jucysMurphy R j k) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ orbitCount σ = 1),
        MonoidAlgebra.single σ (1 : R) :=
  (jucysMurphyEval_esymm_sub_one_eq_noncommProd R hn).symm.trans
    (jucysMurphyEval_esymm_sub_one_eq_sum_orbitCount_one R hn)

end ClassSumSemiring

end Equiv.Perm

/-! ### Part 4: Content-Multiset Determination of Young Diagrams -/

namespace YoungDiagram

/-- A cell `(i, j)` belongs to `μ` iff `min i j` is strictly less than the multiplicity of
`(j : ℤ) - i` in `μ.cells.val.map cellContent`. -/
theorem mem_iff_lt_count_map_cellContent (μ : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ μ ↔ min i j < (μ.cells.val.map cellContent).count ((j : ℤ) - i) := by
  classical
  let m := min i j
  let d : ℕ → ℕ × ℕ := fun k ↦ (k + (i - m), k + (j - m))
  have hd_inj : Function.Injective d := fun a b h ↦ by
    have := congrArg Prod.fst h; dsimp only [d] at this; omega
  have hcount : (μ.cells.val.map cellContent).count ((j : ℤ) - i) =
      (μ.cells.filter fun c ↦ cellContent c = (j : ℤ) - i).card := by
    rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]; congr 1; ext c; simp [eq_comm]
  rw [hcount]
  refine ⟨fun hij ↦ ?_, fun hlt ↦ by_contra fun hnot ↦ ?_⟩
  · have hsub : (Finset.range (m + 1)).image d ⊆
        μ.cells.filter fun c ↦ cellContent c = (j : ℤ) - i := by
      intro _ hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_filter.mpr ⟨(mem_cells _).mpr
        (μ.up_left_mem (by dsimp only [d, m]; omega) (by dsimp only [d, m]; omega) hij),
        by rw [cellContent_mk]; dsimp only [d, m]; omega⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hd_inj, Finset.card_range] at hle; omega
  · have hsub : (μ.cells.filter fun c ↦ cellContent c = (j : ℤ) - i) ⊆
        (Finset.range m).image d := by
      rintro ⟨a, b⟩ hab; rw [Finset.mem_filter, mem_cells, cellContent_mk] at hab
      have hdk : d (min a b) = (a, b) := by ext <;> dsimp only [d, m] <;> omega
      refine Finset.mem_image.mpr ⟨min a b, Finset.mem_range.mpr (by_contra fun hge ↦
        hnot (μ.up_left_mem (by dsimp only [d, m]; omega) (by dsimp only [d, m]; omega)
          (hdk ▸ hab.1))), hdk⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hd_inj, Finset.card_range] at hle; omega

/-- **Content-multiset uniqueness**: two Young diagrams with equal cell-content multisets agree. -/
theorem eq_of_map_cellContent_eq {μ ν : YoungDiagram}
    (h : μ.cells.val.map cellContent = ν.cells.val.map cellContent) : μ = ν := by
  ext ⟨i, j⟩; simp only [mem_cells, mem_iff_lt_count_map_cellContent, h]

end YoungDiagram

/-! ### Part 5: Scalar Specht Action and Surjectivity onto the Center in Characteristic Zero -/

namespace Nat.Partition

open TauCeti

/-- Canonical enumeration of the rational cell contents of `YoungDiagram.ofPartition lam`. -/
noncomputable def cellContent {n : ℕ} (lam : n.Partition) (k : Fin n) : ℚ :=
  (YoungDiagram.cellContent
    ((YoungDiagram.ofPartition lam).cells.equivFin.symm
      (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℚ)

/-- Any two enumerations of `YoungDiagram.ofPartition lam` give the same symmetric evaluation. -/
theorem eval_cellContent_eq_eval_partitionCellContent {n : ℕ} (lam : n.Partition)
    (e : Fin n ≃ ↥(YoungDiagram.ofPartition lam).cells)
    {P : MvPolynomial (Fin n) ℚ} (hP : P.IsSymmetric) :
    MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P =
      MvPolynomial.eval (lam.cellContent) P := by
  let e₀ : Fin n ≃ ↥(YoungDiagram.ofPartition lam).cells :=
    (finCongr (YoungDiagram.card_ofPartition lam).symm).trans
      (YoungDiagram.ofPartition lam).cells.equivFin.symm
  have hcomp : (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) =
      lam.cellContent ∘ (e.trans e₀.symm) := by
    funext k; change _ = lam.cellContent (e₀.symm (e k)); simp [cellContent, e₀]
  rw [hcomp, ← MvPolynomial.eval_rename, hP (e.trans e₀.symm)]

/-- The multiset of values of `Nat.Partition.cellContent lam` equals the cell-content multiset
of `YoungDiagram.ofPartition lam` cast to `ℚ`. -/
theorem map_cellContent {n : ℕ} (lam : n.Partition) :
    (Finset.univ : Finset (Fin n)).val.map lam.cellContent =
      ((YoungDiagram.ofPartition lam).cells.val.map YoungDiagram.cellContent).map
        (Int.cast : ℤ → ℚ) := by
  let e₀ : Fin n ≃ ↥(YoungDiagram.ofPartition lam).cells :=
    (finCongr (YoungDiagram.card_ofPartition lam).symm).trans
      (YoungDiagram.ofPartition lam).cells.equivFin.symm
  have huniv : (Finset.univ : Finset (Fin n)).val.map e₀ =
      (Finset.univ : Finset ↥(YoungDiagram.ofPartition lam).cells).val := by
    have hfin : (Finset.univ : Finset (Fin n)).map e₀.toEmbedding = Finset.univ := by ext c; simp
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using congrArg Finset.val hfin
  rw [show lam.cellContent =
        (fun c : ↥(YoungDiagram.ofPartition lam).cells ↦ (YoungDiagram.cellContent c.1 : ℚ)) ∘ e₀
      from rfl, ← Multiset.map_map, huniv, Multiset.map_map, Finset.univ_eq_attach,
    Finset.attach_val]
  have h1 : (fun c : ↥(YoungDiagram.ofPartition lam).cells ↦ (YoungDiagram.cellContent c.1 : ℚ)) =
      (Int.cast : ℤ → ℚ) ∘ (YoungDiagram.cellContent ∘ Subtype.val) := rfl
  rw [h1, ← Multiset.map_map, ← Multiset.map_map, Multiset.attach_map_val, Multiset.map_map]

private theorem jucysMurphyEval_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (n : ℕ) (P : MvPolynomial (Fin n) R) :
    jucysMurphyEval S n (P.map (algebraMap R S)) =
      MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId R S)
        (jucysMurphyEval R n P) := by
  have h1 : ((jucysMurphyEval S n).restrictScalars R).comp
        (MvPolynomial.mapAlgHom (Algebra.ofId R S)) =
      (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId R S)).comp
        (jucysMurphyEval R n) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_X, jucysMurphyEval_X]
    rw [Equiv.Perm.jucysMurphy_def, Equiv.Perm.jucysMurphy_def, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [MonoidAlgebra.mapAlgHom_single, map_one]
  exact DFunLike.congr_fun h1 P

private theorem spechtOrthogonalRep_asAlgebraHom_jucysMurphyEval_basisFun {n : ℕ}
    (lam : n.Partition) (Q : MvPolynomial (Fin n) ℚ)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (spechtOrthogonalRep lam).asAlgebraHom (jucysMurphyEval ℝ n (Q.map (algebraMap ℚ ℝ)))
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T) =
      (algebraMap ℚ ℝ (MvPolynomial.eval (fun k : Fin n ↦
        (YoungDiagram.cellContent
          (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℚ)) Q)) •
        EuclideanSpace.basisFun
          (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T := by
  induction Q using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.eval_C,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply]; rfl
  | add Q₁ Q₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, add_smul, ih₁, ih₂]
  | mul_X Q k ih =>
    simp only [map_mul, MvPolynomial.map_X, mul_apply_eq_comp, jucysMurphyEval_X,
      spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun, map_smul, ih, MvPolynomial.eval_X,
      smul_smul, mul_comm]; simp

/-- For every partition `lam` of `n`, symmetric polynomial `P : MvPolynomial (Fin n) ℚ`, and
cell enumeration `e`, `jucysMurphyEval ℝ n (P.map (algebraMap ℚ ℝ))` acts on
`TauCeti.spechtOrthogonalRep lam` by scalar multiplication by
`algebraMap ℚ ℝ (MvPolynomial.eval (fun k ↦ cellContent (e k).1) P)`. -/
theorem spechtOrthogonalRep_asAlgebraHom_jucysMurphyEval {n : ℕ} (lam : n.Partition)
    {P : MvPolynomial (Fin n) ℚ} (hP : P.IsSymmetric)
    (e : Fin n ≃ ↥(YoungDiagram.ofPartition lam).cells) :
    (spechtOrthogonalRep lam).asAlgebraHom (jucysMurphyEval ℝ n (P.map (algebraMap ℚ ℝ))) =
      algebraMap ℚ ℝ
          (MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P) •
        LinearMap.id := by
  refine (EuclideanSpace.basisFun
    (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis.ext fun T ↦ ?_
  rw [OrthonormalBasis.coe_toBasis,
    spechtOrthogonalRep_asAlgebraHom_jucysMurphyEval_basisFun lam P T,
    LinearMap.smul_apply, LinearMap.id_apply]
  let eT : Fin n ≃ ↥(YoungDiagram.ofPartition lam).cells :=
    (finCongr (YoungDiagram.card_ofPartition lam).symm).trans T.toTableau.symm
  congr 2
  exact (eval_cellContent_eq_eval_partitionCellContent lam eT hP).trans
    (eval_cellContent_eq_eval_partitionCellContent lam e hP).symm

private theorem asAlgebraHom_equiv_eq_smul {K G V W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : _root_.Representation K G V} {σ : _root_.Representation K G W}
    (e : ρ.Equiv σ) (x : MonoidAlgebra K G) (c : K)
    (hx : ρ.asAlgebraHom x = c • LinearMap.id) :
    σ.asAlgebraHom x = c • LinearMap.id := by
  have hconj : ∀ (a : MonoidAlgebra K G) (v : V),
      e.toLinearEquiv (ρ.asAlgebraHom a v) = σ.asAlgebraHom a (e.toLinearEquiv v) := fun a ↦ by
    induction a using MonoidAlgebra.induction_linear with
    | zero => intro v; simp
    | add a b ha hb => intro v; simp [map_add, ha, hb]
    | single g r =>
      intro v; simp only [_root_.Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul]
      exact congrArg (r • ·) (LinearMap.congr_fun (e.isIntertwining' g) v)
  ext w; have hw := hconj x (e.toLinearEquiv.symm w)
  rw [e.toLinearEquiv.apply_symm_apply, hx, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    e.toLinearEquiv.apply_symm_apply] at hw
  simpa using hw.symm

private theorem asAlgebraHom_baseChange_mapAlgHom {K L : Type*} [Field K] [Field L]
    [Algebra K L] {G V : Type*} [Monoid G] [AddCommGroup V] [Module K V]
    (ρ : _root_.Representation K G V) (a : MonoidAlgebra K G) :
    (_root_.Representation.baseChange L ρ).asAlgebraHom
        (MonoidAlgebra.mapAlgHom G (Algebra.ofId K L) a) =
      (ρ.asAlgebraHom a).baseChange L := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, ← LinearMap.baseChange_add, ← map_add]
  | single g r =>
    rw [MonoidAlgebra.mapAlgHom_single, _root_.Representation.asAlgebraHom_single,
      _root_.Representation.asAlgebraHom_single, Algebra.ofId_apply,
      _root_.Representation.baseChange_apply, LinearMap.baseChange_smul,
      IsScalarTower.algebraMap_smul]

private theorem linearMap_eq_of_baseChange_eq {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (h : f.baseChange L = g.baseChange L) : f = g := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K L)))
  have hr1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  let ψ : L ⊗[K] V →ₗ[K] V := (TensorProduct.lid K V).toLinearMap.comp (LinearMap.rTensor V r)
  ext v; simpa [ψ, hr1] using congrArg ψ (LinearMap.congr_fun h ((1 : L) ⊗ₜ[K] v))

/-- For every partition `lam` of `n`, symmetric polynomial `P : MvPolynomial (Fin n) ℚ`, and
cell enumeration `e`, `jucysMurphyEval ℚ n P` acts on `TauCeti.spechtModule (R := ℚ) lam` by
scalar multiplication by `MvPolynomial.eval (fun k ↦ cellContent (e k).1) P`. -/
theorem asAlgebraHom_jucysMurphyEval_spechtModule {n : ℕ} (lam : n.Partition)
    {P : MvPolynomial (Fin n) ℚ} (hP : P.IsSymmetric)
    (e : Fin n ≃ ↥(YoungDiagram.ofPartition lam).cells) :
    _root_.Representation.asAlgebraHom (spechtModule (R := ℚ) lam).ρ (jucysMurphyEval ℚ n P) =
      MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P • LinearMap.id := by
  obtain ⟨eqv⟩ := nonempty_equiv_spechtOrthogonalRep lam
  have hreal : _root_.Representation.asAlgebraHom (spechtModuleℝ lam).ρ
      (jucysMurphyEval ℝ n (P.map (algebraMap ℚ ℝ))) =
      algebraMap ℚ ℝ (MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P) •
        LinearMap.id :=
    asAlgebraHom_equiv_eq_smul eqv _ _
      (spechtOrthogonalRep_asAlgebraHom_jucysMurphyEval lam hP e)
  have hbc : (_root_.Representation.asAlgebraHom (spechtModule (R := ℚ) lam).ρ
        (jucysMurphyEval ℚ n P)).baseChange ℝ =
      ((MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P : ℚ) •
        LinearMap.id).baseChange ℝ := by
    suffices ∀ X : FDRep ℝ (Equiv.Perm (Fin n)),
        X = FDRep.of (_root_.Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ) →
        _root_.Representation.asAlgebraHom X.ρ (jucysMurphyEval ℝ n (P.map (algebraMap ℚ ℝ))) =
          algebraMap ℚ ℝ (MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P) •
            LinearMap.id →
        (_root_.Representation.asAlgebraHom (spechtModule (R := ℚ) lam).ρ
            (jucysMurphyEval ℚ n P)).baseChange ℝ =
          ((MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P : ℚ) •
            LinearMap.id).baseChange ℝ from
      this (spechtModuleℝ lam) (spechtModuleℝ_def lam) hreal
    rintro _ rfl hX
    rw [jucysMurphyEval_map] at hX
    change (_root_.Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ).asAlgebraHom
      (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ ℝ)
        (jucysMurphyEval ℚ n P)) = _ at hX
    rw [asAlgebraHom_baseChange_mapAlgHom] at hX
    rw [hX, LinearMap.baseChange_smul, LinearMap.baseChange_id, IsScalarTower.algebraMap_smul]
  exact linearMap_eq_of_baseChange_eq hbc

/-- For every characteristic-zero field `K`, partition `lam` of `n`, symmetric polynomial
`P : MvPolynomial (Fin n) ℚ`, and cell enumeration `e`,
`jucysMurphyEval K n (P.map (algebraMap ℚ K))` acts on `TauCeti.spechtModuleBaseChange K lam`
by scalar multiplication by `algebraMap ℚ K (MvPolynomial.eval (fun k ↦ cellContent (e k).1) P)`. -/
theorem asAlgebraHom_jucysMurphyEval_spechtModuleBaseChange (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (lam : n.Partition) {P : MvPolynomial (Fin n) ℚ} (hP : P.IsSymmetric)
    (e : Fin n ≃ ↥(YoungDiagram.ofPartition lam).cells) :
    _root_.Representation.asAlgebraHom (spechtModuleBaseChange K lam).ρ
        (jucysMurphyEval K n (P.map (algebraMap ℚ K))) =
      algebraMap ℚ K (MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P) •
        LinearMap.id := by
  suffices ∀ X : FDRep K (Equiv.Perm (Fin n)),
      X = FDRep.of (_root_.Representation.baseChange K (spechtModule (R := ℚ) lam).ρ) →
      _root_.Representation.asAlgebraHom X.ρ (jucysMurphyEval K n (P.map (algebraMap ℚ K))) =
        algebraMap ℚ K (MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P) •
          LinearMap.id from
    this (spechtModuleBaseChange K lam) (spechtModuleBaseChange_def K lam)
  rintro _ rfl
  change (_root_.Representation.baseChange K (spechtModule (R := ℚ) lam).ρ).asAlgebraHom
    (jucysMurphyEval K n (P.map (algebraMap ℚ K))) = _
  rw [jucysMurphyEval_map, asAlgebraHom_baseChange_mapAlgHom,
    asAlgebraHom_jucysMurphyEval_spechtModule lam hP e, LinearMap.baseChange_smul,
    LinearMap.baseChange_id, IsScalarTower.algebraMap_smul]

/-- Complex Specht specialization of
`Nat.Partition.asAlgebraHom_jucysMurphyEval_spechtModuleBaseChange`. -/
theorem asAlgebraHom_jucysMurphyEval_spechtModuleℂ {n : ℕ} (lam : n.Partition)
    {P : MvPolynomial (Fin n) ℚ} (hP : P.IsSymmetric)
    (e : Fin n ≃ ↥(YoungDiagram.ofPartition lam).cells) :
    _root_.Representation.asAlgebraHom (spechtModuleℂ lam).ρ
        (jucysMurphyEval ℂ n (P.map (algebraMap ℚ ℂ))) =
      algebraMap ℚ ℂ (MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P) •
        LinearMap.id := by
  suffices ∀ X Y : FDRep ℂ (Equiv.Perm (Fin n)), X = Y →
      _root_.Representation.asAlgebraHom Y.ρ (jucysMurphyEval ℂ n (P.map (algebraMap ℚ ℂ))) =
        algebraMap ℚ ℂ (MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P) •
          LinearMap.id →
      _root_.Representation.asAlgebraHom X.ρ (jucysMurphyEval ℂ n (P.map (algebraMap ℚ ℂ))) =
        algebraMap ℚ ℂ (MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P) •
          LinearMap.id from
    this (spechtModuleℂ lam) (spechtModuleBaseChange ℂ lam)
      (by rw [spechtModuleℂ_def, spechtModuleBaseChange_def])
      (asAlgebraHom_jucysMurphyEval_spechtModuleBaseChange ℂ lam hP e)
  rintro _ _ rfl hY; exact hY

/-- On `TauCeti.spechtModuleℂ lam`, the central character of `jucysMurphyEval ℂ n (P.map ...)`
equals `algebraMap ℚ ℂ (MvPolynomial.eval (fun k ↦ cellContent (e k).1) P)`. -/
theorem centralCharacter_jucysMurphyEval_spechtModuleℂ {n : ℕ} (lam : n.Partition)
    {P : MvPolynomial (Fin n) ℚ} (hP : P.IsSymmetric)
    (e : Fin n ≃ ↥(YoungDiagram.ofPartition lam).cells) :
    have : _root_.Representation.IsIrreducible (spechtModuleℂ lam).ρ :=
      FDRep.isIrreducible_of_simple (spechtModuleℂ lam)
    TauCeti.Representation.centralCharacter (spechtModuleℂ lam).ρ
        ⟨jucysMurphyEval ℂ n (P.map (algebraMap ℚ ℂ)),
          jucysMurphyEval_mem_center ℂ (hP.map (algebraMap ℚ ℂ))⟩ =
      algebraMap ℚ ℂ (MvPolynomial.eval (fun k ↦ (YoungDiagram.cellContent (e k).1 : ℚ)) P) := by
  have : _root_.Representation.IsIrreducible (spechtModuleℂ lam).ρ :=
    FDRep.isIrreducible_of_simple (spechtModuleℂ lam)
  have : Nontrivial (spechtModuleℂ lam) := _root_.Representation.IsIrreducible.nontrivial ‹_›
  obtain ⟨v, hv⟩ := exists_ne (0 : spechtModuleℂ lam)
  refine TauCeti.Representation.centralCharacter_eq_of_ne_zero_of_asAlgebraHom_apply_eq
    (spechtModuleℂ lam).ρ hv ?_
  change _root_.Representation.asAlgebraHom (spechtModuleℂ lam).ρ
    (jucysMurphyEval ℂ n (P.map (algebraMap ℚ ℂ))) v = _
  rw [asAlgebraHom_jucysMurphyEval_spechtModuleℂ lam hP e, LinearMap.smul_apply, LinearMap.id_apply]

/-- Distinct partitions of `n` have distinct tuples of elementary symmetric polynomials
evaluated at their cell contents. -/
theorem cellContent_esymm_injective (n : ℕ) :
    Function.Injective (fun (lam : n.Partition) (i : Fin n) ↦
      MvPolynomial.eval lam.cellContent (MvPolynomial.esymm (Fin n) ℚ (i + 1))) := by
  intro lam μ heq
  let p : n.Partition → Polynomial ℚ := fun ξ ↦
    (((Finset.univ : Finset (Fin n)).val.map ξ.cellContent).map
      fun t ↦ Polynomial.X - Polynomial.C t).prod
  have hp_eq : ∀ ξ : n.Partition, p ξ =
      ∑ j ∈ Finset.range (n + 1), (-1) ^ j *
        (Polynomial.C (MvPolynomial.eval ξ.cellContent (MvPolynomial.esymm (Fin n) ℚ j)) *
          Polynomial.X ^ (n - j)) := fun ξ ↦ by
    have hv := Multiset.prod_X_sub_X_eq_sum_esymm
      ((Finset.univ : Finset (Fin n)).val.map ξ.cellContent)
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hv
    refine hv.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℚ j ξ.cellContent]; rfl
  have hp_lam_mu : p lam = p μ := by
    rw [hp_eq lam, hp_eq μ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    cases j with
    | zero => simp
    | succ i =>
      rw [show MvPolynomial.eval lam.cellContent (MvPolynomial.esymm (Fin n) ℚ (i + 1)) =
          MvPolynomial.eval μ.cellContent (MvPolynomial.esymm (Fin n) ℚ (i + 1)) from
        congrFun heq ⟨i, Nat.succ_lt_succ_iff.mp (Finset.mem_range.mp hj)⟩]
  have hroots : ((Finset.univ : Finset (Fin n)).val.map lam.cellContent) =
      ((Finset.univ : Finset (Fin n)).val.map μ.cellContent) := by
    rw [← Polynomial.roots_multiset_prod_X_sub_C
        ((Finset.univ : Finset (Fin n)).val.map lam.cellContent),
      ← Polynomial.roots_multiset_prod_X_sub_C
        ((Finset.univ : Finset (Fin n)).val.map μ.cellContent)]
    exact congrArg Polynomial.roots hp_lam_mu
  rw [map_cellContent, map_cellContent] at hroots
  exact YoungDiagram.ofPartition_injective
    (YoungDiagram.eq_of_map_cellContent_eq (Multiset.map_injective Int.cast_injective hroots))

end Nat.Partition

namespace Equiv.Perm

open TauCeti

private theorem jucysMurphyEval_map' {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (n : ℕ) (P : MvPolynomial (Fin n) R) :
    jucysMurphyEval S n (P.map (algebraMap R S)) =
      MonoidAlgebra.mapAlgHom (Perm (Fin n)) (Algebra.ofId R S) (jucysMurphyEval R n P) := by
  have h1 : ((jucysMurphyEval S n).restrictScalars R).comp
        (MvPolynomial.mapAlgHom (Algebra.ofId R S)) =
      (MonoidAlgebra.mapAlgHom (Perm (Fin n)) (Algebra.ofId R S)).comp (jucysMurphyEval R n) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_X, jucysMurphyEval_X]
    rw [jucysMurphy_def, jucysMurphy_def, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [MonoidAlgebra.mapAlgHom_single, map_one]
  exact DFunLike.congr_fun h1 P

private theorem exists_symmetric_eval_cellContent_eq_ite (n : ℕ) (lam : n.Partition) :
    ∃ P : MvPolynomial (Fin n) ℚ, P.IsSymmetric ∧
      ∀ μ : n.Partition, MvPolynomial.eval μ.cellContent P = if μ = lam then 1 else 0 := by
  classical
  let v : n.Partition → Fin n → ℚ := fun ξ i ↦
    MvPolynomial.eval ξ.cellContent (MvPolynomial.esymm (Fin n) ℚ (i + 1))
  let iOf : ↥(Finset.univ.erase lam) → Fin n := fun μ ↦
    Classical.choose (Function.ne_iff.mp
      ((Nat.Partition.cellContent_esymm_injective n).ne (Finset.ne_of_mem_erase μ.2)))
  have hiOf : ∀ μ : ↥(Finset.univ.erase lam), v μ.1 (iOf μ) ≠ v lam (iOf μ) := fun μ ↦
    Classical.choose_spec (Function.ne_iff.mp
      ((Nat.Partition.cellContent_esymm_injective n).ne (Finset.ne_of_mem_erase μ.2)))
  let Q : MvPolynomial (Fin n) ℚ :=
    ∏ μ ∈ (Finset.univ.erase lam).attach,
      MvPolynomial.C (v lam (iOf μ) - v μ.1 (iOf μ))⁻¹ *
        (MvPolynomial.X (iOf μ) - MvPolynomial.C (v μ.1 (iOf μ)))
  refine ⟨(MvPolynomial.esymmAlgHom (Fin n) ℚ n Q).1,
    (MvPolynomial.esymmAlgHom (Fin n) ℚ n Q).2, fun ξ ↦ ?_⟩
  have heval : MvPolynomial.eval ξ.cellContent
      (MvPolynomial.esymmAlgHom (Fin n) ℚ n Q).1 = MvPolynomial.eval (v ξ) Q := by
    rw [MvPolynomial.esymmAlgHom_apply]
    change MvPolynomial.aeval ξ.cellContent
      (MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℚ (i + 1)) Q) =
      MvPolynomial.aeval (v ξ) Q
    have hcomp : (MvPolynomial.aeval ξ.cellContent).comp
        (MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℚ (i + 1))) =
        MvPolynomial.aeval (v ξ) := MvPolynomial.algHom_ext fun i ↦ by simp [v]
    exact DFunLike.congr_fun hcomp Q
  rw [heval]
  by_cases hξ : ξ = lam
  · subst hξ; rw [ite_eq_left rfl, map_prod]
    exact Finset.prod_eq_one fun μ _ ↦ by simp [inv_mul_cancel₀ (sub_ne_zero.mpr (hiOf μ).symm)]
  · rw [ite_eq_right hξ, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_attach _
      ⟨ξ, Finset.mem_erase.mpr ⟨hξ, Finset.mem_univ _⟩⟩) (by simp)

private theorem spechtModuleℂ_pairwise_isEmpty_equiv (n : ℕ) :
    Pairwise fun μ ν : n.Partition ↦
      IsEmpty (_root_.Representation.Equiv (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ) :=
  fun _ _ hne ↦ ⟨fun e ↦ hne ((spechtModuleℂ_iso_iff _ _).mp
    ⟨e.toLinearEquiv.toFDRepIso fun g x ↦ LinearMap.congr_fun (e.isIntertwining' g) x⟩)⟩

private theorem jucysMurphyEval_eq_primitiveCentralIdempotent_complex (n : ℕ) (lam : n.Partition) :
    have : _root_.Representation.IsIrreducible (spechtModuleℂ lam).ρ :=
      FDRep.isIrreducible_of_simple (spechtModuleℂ lam)
    ∃ P : MvPolynomial (Fin n) ℚ, P.IsSymmetric ∧
      jucysMurphyEval ℂ n (P.map (algebraMap ℚ ℂ)) =
        TauCeti.Representation.primitiveCentralIdempotent (spechtModuleℂ lam).ρ := by
  have : ∀ μ : n.Partition, _root_.Representation.IsIrreducible (spechtModuleℂ μ).ρ :=
    fun μ ↦ FDRep.isIrreducible_of_simple (spechtModuleℂ μ)
  let _ : Invertible (Nat.card (Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨P, hP, heval⟩ := exists_symmetric_eval_cellContent_eq_ite n lam
  refine ⟨P, hP, ?_⟩
  let z : Subalgebra.center ℂ (MonoidAlgebra ℂ (Perm (Fin n))) :=
    ⟨jucysMurphyEval ℂ n (P.map (algebraMap ℚ ℂ)),
      jucysMurphyEval_mem_center ℂ (hP.map (algebraMap ℚ ℂ))⟩
  have hsum := TauCeti.Representation.sum_centralCharacter_smul_primitiveCentralIdempotentCenter
    (fun μ : n.Partition ↦ (spechtModuleℂ μ).ρ) (spechtModuleℂ_pairwise_isEmpty_equiv n)
    (Nat.card_congr (partitionEquivConjClasses n)) z
  have hcoord : ∀ μ : n.Partition,
      TauCeti.Representation.centralCharacter (spechtModuleℂ μ).ρ z =
        if μ = lam then (1 : ℂ) else 0 := fun μ ↦ by
    let eμ : Fin n ≃ ↥(YoungDiagram.ofPartition μ).cells :=
      (finCongr (YoungDiagram.card_ofPartition μ).symm).trans
        (YoungDiagram.ofPartition μ).cells.equivFin.symm
    have hcc := Nat.Partition.centralCharacter_jucysMurphyEval_spechtModuleℂ μ hP eμ
    change _ = algebraMap ℚ ℂ (MvPolynomial.eval μ.cellContent P) at hcc
    rw [hcc, heval μ]; split_ifs <;> simp
  have hz_eq :
      z = TauCeti.Representation.primitiveCentralIdempotentCenter (spechtModuleℂ lam).ρ := by
    rw [← hsum, Finset.sum_eq_single lam]
    · simp [hcoord lam]
    · intro μ _ hμ; simp [hcoord μ, hμ]
    · exact fun h ↦ absurd (Finset.mem_univ lam) h
  exact (congrArg Subtype.val hz_eq).trans
    (TauCeti.Representation.primitiveCentralIdempotentCenter_coe _)

private theorem jucysMurphyEval_surjective_center_rat (n : ℕ)
    {z : MonoidAlgebra ℚ (Perm (Fin n))}
    (hz : z ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ (Perm (Fin n)))) :
    ∃ P : MvPolynomial (Fin n) ℚ, P.IsSymmetric ∧ jucysMurphyEval ℚ n P = z := by
  classical
  have : ∀ μ : n.Partition, _root_.Representation.IsIrreducible (spechtModuleℂ μ).ρ :=
    fun μ ↦ FDRep.isIrreducible_of_simple (spechtModuleℂ μ)
  let _ : Invertible (Nat.card (Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hprim_ind := TauCeti.Representation.linearIndependent_primitiveCentralIdempotent
    (fun μ : n.Partition ↦ (spechtModuleℂ μ).ρ) (spechtModuleℂ_pairwise_isEmpty_equiv n)
  choose P_lam hP_symm hP_idem using jucysMurphyEval_eq_primitiveCentralIdempotent_complex n
  let y : n.Partition → Subalgebra.center ℚ (MonoidAlgebra ℚ (Perm (Fin n))) :=
    fun lam ↦ ⟨jucysMurphyEval ℚ n (P_lam lam), jucysMurphyEval_mem_center ℚ (hP_symm lam)⟩
  have hy_ind : LinearIndependent ℚ y := by
    rw [Fintype.linearIndependent_iff]; intro c hc lam
    have hmap := congrArg
      (fun w : Subalgebra.center ℚ (MonoidAlgebra ℚ (Perm (Fin n))) ↦
        MonoidAlgebra.mapAlgHom (Perm (Fin n)) (Algebra.ofId ℚ ℂ) w.1) hc
    simp only [ZeroMemClass.coe_zero, map_zero, AddSubmonoidClass.coe_finsetSum, map_sum] at hmap
    have hcomp :
        (∑ μ : n.Partition, algebraMap ℚ ℂ (c μ) •
          TauCeti.Representation.primitiveCentralIdempotent (spechtModuleℂ μ).ρ) = 0 := by
      rw [← hmap]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      change _ = MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ ℂ) (c μ • (y μ).1)
      rw [map_smul, IsScalarTower.algebraMap_smul ℂ (c μ), ← jucysMurphyEval_map' (S := ℂ) n,
        hP_idem μ]
    exact (algebraMap ℚ ℂ).injective ((Fintype.linearIndependent_iff.mp hprim_ind
      (fun μ ↦ algebraMap ℚ ℂ (c μ)) hcomp lam).trans (map_zero _).symm)
  have hcard : Fintype.card n.Partition =
      Module.finrank ℚ (Subalgebra.center ℚ (MonoidAlgebra ℚ (Perm (Fin n)))) := by
    rw [finrank_center_monoidAlgebra, Nat.card_eq_fintype_card, card_conjClasses_perm]
  let b := basisOfLinearIndependentOfCardEqFinrank' y hy_ind hcard
  have hcoe_b : ∀ lam, b lam = y lam := fun lam ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' y hy_ind hcard) lam
  refine ⟨∑ lam : n.Partition, MvPolynomial.C (b.repr ⟨z, hz⟩ lam) * P_lam lam,
    (MvPolynomial.symmetricSubalgebra (Fin n) ℚ).sum_mem fun lam _ ↦
      (MvPolynomial.symmetricSubalgebra (Fin n) ℚ).mul_mem
        (MvPolynomial.IsSymmetric.C _) (hP_symm lam), ?_⟩
  rw [map_sum]; simp_rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def]
  simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hcoe_b] using
    congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)

section Surjectivity

variable (K : Type*) [Field K] [CharZero K]

/-- **Converse to Jucys's Centrality Theorem**: over any field `K` of characteristic zero,
every `z ∈ Subalgebra.center K (MonoidAlgebra K (Perm (Fin n)))` equals
`TauCeti.jucysMurphyEval K n P` for some symmetric polynomial `P : MvPolynomial (Fin n) K`. -/
theorem jucysMurphyEval_surjective_center {n : ℕ} {z : MonoidAlgebra K (Perm (Fin n))}
    (hz : z ∈ Subalgebra.center K (MonoidAlgebra K (Perm (Fin n)))) :
    ∃ P : MvPolynomial (Fin n) K, P.IsSymmetric ∧ jucysMurphyEval K n P = z := by
  classical
  choose Q_cls hQ_symm hQ_eval using
    fun C : ConjClasses (Perm (Fin n)) ↦
      jucysMurphyEval_surjective_center_rat n (classSum_mem_center ℚ C)
  let b := classSumBasis (k := K) (G := Perm (Fin n))
  refine ⟨∑ C : ConjClasses (Perm (Fin n)),
      MvPolynomial.C (b.repr ⟨z, hz⟩ C) * (Q_cls C).map (algebraMap ℚ K),
    (MvPolynomial.symmetricSubalgebra (Fin n) K).sum_mem fun C _ ↦
      (MvPolynomial.symmetricSubalgebra (Fin n) K).mul_mem
        (MvPolynomial.IsSymmetric.C _) ((hQ_symm C).map (algebraMap ℚ K)), ?_⟩
  rw [map_sum]
  have hterm (C : ConjClasses (Perm (Fin n))) :
      jucysMurphyEval K n (MvPolynomial.C (b.repr ⟨z, hz⟩ C) * (Q_cls C).map (algebraMap ℚ K)) =
        b.repr ⟨z, hz⟩ C • classSum K C := by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def,
      jucysMurphyEval_map', hQ_eval C]
    congr 1; rw [classSum_eq_sum, classSum_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapAlgHom_single, map_one]
  simp_rw [hterm]
  simpa only [b, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, classSumBasis_apply,
    classSumCenter_coe] using congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)

/-- **Symmetric-function surjectivity onto the center**: over any field `K` of characteristic
zero, `Equiv.Perm.jucysMurphySymEval K n` maps `TauCeti.SymmetricFunction K` onto
`Subalgebra.center K (MonoidAlgebra K (Perm (Fin n)))`. -/
theorem jucysMurphySymEval_surjective_center {n : ℕ} {z : MonoidAlgebra K (Perm (Fin n))}
    (hz : z ∈ Subalgebra.center K (MonoidAlgebra K (Perm (Fin n)))) :
    ∃ f : SymmetricFunction K, jucysMurphySymEval K n f = z := by
  obtain ⟨P, hP, rfl⟩ := jucysMurphyEval_surjective_center K hz
  obtain ⟨Q, hQ⟩ := MvPolynomial.esymmAlgHom_surjective K (by simp : Fintype.card (Fin n) ≤ n)
    ⟨P, hP⟩
  refine ⟨SymmetricFunction.esymmAlgHom K (MvPolynomial.rename Fin.val Q), ?_⟩
  rw [jucysMurphySymEval_apply, SymmetricFunction.specialization_esymmAlgHom,
    MvPolynomial.aeval_rename]
  have hQP : MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) K (i + 1)) Q = P := by
    rw [← MvPolynomial.esymmAlgHom_apply, hQ]
  exact congrArg (jucysMurphyEval K n) hQP

end Surjectivity

/-! ### Part 6: Concrete Witnesses and Separation on $S_3$ -/

/-- Positive and negative witnesses for `Equiv.Perm.IsStrictMonotoneSwapList` on `Fin 3`,
together with the unique canonical factorization of the 3-cycle `(0 \; 1) * (1 \; 2)`. -/
theorem isStrictMonotoneSwapList_fin_three_witness :
    IsStrictMonotoneSwapList ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) ∧
      strictMonotoneSwapList (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = [(0, 1), (1, 2)] ∧
      orbitCount (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 ∧
      ¬ IsStrictMonotoneSwapList ([(1, 0)] : List (Fin 3 × Fin 3)) ∧
      (∀ p ∈ ([(0, 2), (1, 2)] : List (Fin 3 × Fin 3)), p.1 < p.2) ∧
      ¬ IsStrictMonotoneSwapList ([(0, 2), (1, 2)] : List (Fin 3 × Fin 3)) := by
  have hpos : IsStrictMonotoneSwapList ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) := by
    simp [IsStrictMonotoneSwapList]
  have huniq : strictMonotoneSwapList (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) =
      [(0, 1), (1, 2)] := (eq_strictMonotoneSwapList hpos (by simp)).symm
  have horb : orbitCount (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by
    have h := orbitCount_add_length_strictMonotoneSwapList
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
    rw [huniq] at h; simpa using h
  exact ⟨hpos, huniq, horb, by simp [IsStrictMonotoneSwapList], by decide,
    by simp [IsStrictMonotoneSwapList]⟩

/-- Concrete $S_3$ verification of Jucys's elementary symmetric class-sum formula over
$\mathbb{Z}$. -/
theorem jucysMurphyEval_esymm_fin_three_witness :
    jucysMurphyEval ℤ 3 (MvPolynomial.esymm (Fin 3) ℤ 1) = transpositionSum ℤ 3 ∧
      jucysMurphyEval ℤ 3 (MvPolynomial.esymm (Fin 3) ℤ 2) =
        jucysMurphy ℤ (1 : Fin 3) * jucysMurphy ℤ (2 : Fin 3) ∧
      jucysMurphyEval ℤ 3 (MvPolynomial.esymm (Fin 3) ℤ 2) =
        MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) 1 +
          MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) 1 := by
  have he2_prod : jucysMurphyEval ℤ 3 (MvPolynomial.esymm (Fin 3) ℤ 2) =
      jucysMurphy ℤ (1 : Fin 3) * jucysMurphy ℤ (2 : Fin 3) := by
    rw [jucysMurphyEval_esymm_sub_one_eq_list_prod ℤ (by decide : 1 ≤ 3)]
    have hl : (List.finRange 3).filter (0 < ·.val) = [1, 2] := by decide
    rw [hl]; simp
  have hj1 : jucysMurphy ℤ (1 : Fin 3) = MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 := by
    rw [jucysMurphy_def]
    have hf : (Finset.univ : Finset (Fin 3)).filter (· < 1) = {0} := by decide
    rw [hf, Finset.sum_singleton]
  have hj2 : jucysMurphy ℤ (2 : Fin 3) =
      MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 2) 1 +
        MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1 := by
    rw [jucysMurphy_def]
    have hf : (Finset.univ : Finset (Fin 3)).filter (· < 2) = {0, 1} := by decide
    rw [hf, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.sum_singleton]
  refine ⟨jucysMurphyEval_esymm_one ℤ 3, he2_prod, ?_⟩
  rw [he2_prod, hj1, hj2, mul_add, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul]

/-- Concrete surjectivity and separation witness on $Z(\mathbb{Q}[S_3])$. -/
theorem jucysMurphyEval_center_fin_three_witness :
    let σ₂ := Equiv.swap (0 : Fin 3) 1
    let σ₃ := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
    classSum ℚ (ConjClasses.mk (1 : Perm (Fin 3))) =
        jucysMurphyEval ℚ 3 (MvPolynomial.esymm (Fin 3) ℚ 0) ∧
      classSum ℚ (ConjClasses.mk σ₂) = jucysMurphyEval ℚ 3 (MvPolynomial.esymm (Fin 3) ℚ 1) ∧
      classSum ℚ (ConjClasses.mk σ₃) = jucysMurphyEval ℚ 3 (MvPolynomial.esymm (Fin 3) ℚ 2) ∧
      classSum ℚ (ConjClasses.mk σ₃) ≠ classSum ℚ (ConjClasses.mk σ₂) ∧
      (∀ z ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ (Perm (Fin 3))),
        ∃ P : MvPolynomial (Fin 3) ℚ, P.IsSymmetric ∧ jucysMurphyEval ℚ 3 P = z) := by
  classical
  dsimp only
  have h1 : classSum ℚ (ConjClasses.mk (1 : Perm (Fin 3))) =
      jucysMurphyEval ℚ 3 (MvPolynomial.esymm (Fin 3) ℚ 0) := by
    rw [classSum_mk_one, MvPolynomial.esymm_zero, map_one]
  have hclass_eq (π : Perm (Fin 3)) (k : ℕ) (hk : orbitCount π + k = 3)
      (huniq : ∀ C : ConjClasses (Perm (Fin 3)),
        (permConjClassPartition C).parts.card + k = 3 → C = ConjClasses.mk π) :
      classSum ℚ (ConjClasses.mk π) = jucysMurphyEval ℚ 3 (MvPolynomial.esymm (Fin 3) ℚ k) := by
    rw [← jucysMurphySymEval_of_stableEsymm, jucysMurphySymEval_stableEsymm_eq_sum_classSum,
      Finset.sum_eq_single (ConjClasses.mk π)]
    · intro C hC hne; exact (hne (huniq C (Finset.mem_filter.mp hC).2)).elim
    · intro hnot
      refine absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) hnot
      rw [permConjClassPartition_mk, ← orbitCount_eq_card_parts_partition]; exact hk
  have horb2 : orbitCount (Equiv.swap (0 : Fin 3) 1) + 1 = 3 := by
    rw [orbitCount_eq_card_parts_partition, parts_partition_swap (by decide : (0 : Fin 3) ≠ 1)]
    simp
  have horb3 : orbitCount (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) + 2 = 3 := by
    rw [isStrictMonotoneSwapList_fin_three_witness.2.2.1]
  have h2 := hclass_eq (Equiv.swap (0 : Fin 3) 1) 1 horb2 fun C hC ↦ by
    obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C; rw [permConjClassPartition_mk] at hC
    rw [ConjClasses.mk_eq_mk_iff_isConj, partition_eq_of_isConj, Nat.Partition.ext_iff,
      parts_partition_swap (by decide : (0 : Fin 3) ≠ 1)]
    have hc : σ.partition.parts.card = 2 := by omega
    have hsum := σ.partition.parts_sum
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
    have ha := σ.partition.parts_pos (hab ▸ by simp : a ∈ σ.partition.parts)
    have hb := σ.partition.parts_pos (hab ▸ by simp : b ∈ σ.partition.parts)
    rw [hab] at hsum ⊢
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Fintype.card_fin] at hsum ⊢
    rcases (by omega : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · exact Multiset.pair_comm 1 2
  have h3 := hclass_eq (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) 2 horb3 fun C hC ↦ by
    obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C; rw [permConjClassPartition_mk] at hC
    rw [ConjClasses.mk_eq_mk_iff_isConj, partition_eq_of_isConj, Nat.Partition.ext_iff]
    have hc : σ.partition.parts.card = 1 := by omega
    have hsum1 := σ.partition.parts_sum
    have hsum2 := (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).partition.parts_sum
    have hc2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).partition.parts.card = 1 := by
      rw [← orbitCount_eq_card_parts_partition, isStrictMonotoneSwapList_fin_three_witness.2.2.1]
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hc2
    rw [ha] at hsum1; rw [hb] at hsum2; simp only [Multiset.sum_singleton] at hsum1 hsum2
    rw [ha, hb, hsum1, hsum2]
  have hne : classSum ℚ (ConjClasses.mk (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)) ≠
      classSum ℚ (ConjClasses.mk (Equiv.swap (0 : Fin 3) 1)) := by
    intro h
    have hc := congrArg
      (fun x : MonoidAlgebra ℚ (Perm (Fin 3)) ↦ x.coeff (Equiv.swap (0 : Fin 3) 1)) h
    rw [classSum_coeff, classSum_coeff, ite_eq_left rfl, ite_eq_right] at hc
    · norm_num at hc
    · intro heq; rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at heq
      obtain ⟨g, hg⟩ := heq; have hsign := congrArg sign hg
      simp only [sign_mul, sign_inv, sign_swap (by decide : (0 : Fin 3) ≠ 1),
        sign_swap (by decide : (1 : Fin 3) ≠ 2)] at hsign
      rcases Int.units_eq_one_or (sign g) with hg1 | hg1 <;> rw [hg1] at hsign <;> simp at hsign
  exact ⟨h1, h2, h3, hne, fun z hz ↦ jucysMurphyEval_surjective_center ℚ hz⟩

end Equiv.Perm
