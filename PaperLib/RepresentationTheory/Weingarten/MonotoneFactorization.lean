module

public import PaperLib.RepresentationTheory.Symmetric.GelfandTsetlin
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Monotone Transposition Factorizations and Jucys–Murphy Evaluations

This module develops the combinatorics and representation theory of strictly monotone transposition
factorizations and Jucys–Murphy elements in the symmetric group $\mathfrak{S}_d$:

1. **Cycle count and transposition word norm**: `Equiv.Perm.transpositionWordNorm`
   ($|\pi| = d - c(\pi)$, defined from `TauCeti.orbitCount`), together with conjugacy invariance,
   transposition merge/split step laws (`Equiv.Perm.orbitCount_mul_swap_ite`), the lower bound
   $|\tau_1 \cdots \tau_r| \le r$, and the sign formula $(-1)^{|\pi|} = \mathrm{sgn}(\pi)$.
2. **Jucys's First Theorem**: `Equiv.Perm.IsStrictlyMonotoneTranspositionList` and
   `Equiv.Perm.existsUnique_strictlyMonotoneTranspositionList`, proving that every permutation
   $\pi \in \mathfrak{S}_d$ admits a unique factorization into transpositions $(i_1\, j_1) \cdots
   (i_r\, j_r)$ with $i_m < j_m$ and strictly increasing second coordinates $j_1 < \dots < j_r$,
   and that its length equals $|\pi|$.
3. **Cayley sphere sums and generating-product factorization**: `Weingarten.cayleySphereSum` and
   `Weingarten.qDistanceGroupAlgElem`, proving $\sum_{|\pi| = r} \pi = e_r(J_0, \dots, J_{d-1})$
   and $\sum_{\pi \in \mathfrak{S}_d} q^{|\pi|} \pi = \prod_{k=0}^{d-1} (1 + q J_k)$ over any
   commutative semiring $R$.
4. **Jucys's Second Theorem**: `Weingarten.partitionContentEval`,
   `Weingarten.asAlgebraHom_jucysMurphyEval_spechtModuleℂ`, and
   `Weingarten.asAlgebraHom_jucysMurphyEval_of_equiv_spechtModuleℂ`, extending the real
   Gelfand–Tsetlin eigenbasis from `PaperLib.RepresentationTheory.Symmetric.GelfandTsetlin` to
   $\mathbb{C}$ to show that every symmetric polynomial $f(J_0, \dots, J_{d-1})$ acts on the
   complex Specht module $S^\lambda$ by the scalar $f(\{c(u) : u \in \lambda\})$.

## Main declarations

- `Equiv.Perm.transpositionWordNorm`, `Equiv.Perm.orbitCount_fin_le`,
  `Equiv.Perm.transpositionWordNorm_one`, `Equiv.Perm.transpositionWordNorm_conj`,
  `Equiv.Perm.orbitCount_mul_swap_ite`,
  `Equiv.Perm.transpositionWordNorm_le_length_of_prod_swap`,
  `Equiv.Perm.neg_one_pow_transpositionWordNorm`.
- `Equiv.Perm.IsStrictlyMonotoneTranspositionList`,
  `Equiv.Perm.length_eq_transpositionWordNorm_of_isStrictlyMonotoneTranspositionList`,
  `Equiv.Perm.existsUnique_strictlyMonotoneTranspositionList`.
- `Weingarten.cayleySphereSum`, `Weingarten.cayleySphereSum_eq_jucysMurphyEval_esymm`,
  `Weingarten.qDistanceGroupAlgElem`, `Weingarten.qDistanceGroupAlgElem_eq_prod`.
- `Weingarten.partitionContentEval`, `Weingarten.asAlgebraHom_jucysMurphyEval_spechtModuleℂ`,
  `Weingarten.asAlgebraHom_jucysMurphyEval_of_equiv_spechtModuleℂ`.
-/

public section

open TauCeti
open scoped BigOperators MonoidAlgebra


/-! ### Cycle count and transposition word norm -/

namespace Equiv.Perm

/-- The **transposition word norm** $|\pi| = d - c(\pi)$ of a permutation `π : Equiv.Perm (Fin d)`,
measuring the minimum number of transpositions needed to factor `π`. -/
noncomputable def transpositionWordNorm {d : ℕ} (π : Equiv.Perm (Fin d)) : ℕ :=
  d - TauCeti.orbitCount π

/-- Definitional formula for `Equiv.Perm.transpositionWordNorm`. -/
theorem transpositionWordNorm_def {d : ℕ} (π : Equiv.Perm (Fin d)) :
    π.transpositionWordNorm = d - TauCeti.orbitCount π := (rfl)

/-- Every permutation on `Fin d` has at most `d` disjoint cycles (`TauCeti.orbitCount π ≤ d`). -/
theorem orbitCount_fin_le {d : ℕ} (π : Equiv.Perm (Fin d)) : TauCeti.orbitCount π ≤ d := by
  simpa using π.orbitCount_le_card

/-- Every permutation on `Fin d` has transposition word norm at most `d`. -/
theorem transpositionWordNorm_le {d : ℕ} (π : Equiv.Perm (Fin d)) :
    π.transpositionWordNorm ≤ d :=
  Nat.sub_le d (TauCeti.orbitCount π)

/-- Orbit count and transposition word norm sum to `d`. -/
@[simp, grind =]
theorem orbitCount_add_transpositionWordNorm {d : ℕ} (π : Equiv.Perm (Fin d)) :
    TauCeti.orbitCount π + π.transpositionWordNorm = d :=
  Nat.add_sub_of_le π.orbitCount_fin_le

/-- The identity permutation on `Fin d` has transposition word norm `0`. -/
@[simp, grind =]
theorem transpositionWordNorm_one (d : ℕ) :
    (1 : Equiv.Perm (Fin d)).transpositionWordNorm = 0 := by
  rw [transpositionWordNorm_def, TauCeti.orbitCount_one, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.sub_self]

/-- Conjugation preserves the transposition word norm of a permutation. -/
@[simp, grind =]
theorem transpositionWordNorm_conj {d : ℕ} (g π : Equiv.Perm (Fin d)) :
    (g * π * g⁻¹).transpositionWordNorm = π.transpositionWordNorm := by
  rw [transpositionWordNorm_def, transpositionWordNorm_def, TauCeti.orbitCount_conj]

/-- Inversion preserves the transposition word norm of a permutation. -/
@[simp, grind =]
theorem transpositionWordNorm_inv {d : ℕ} (π : Equiv.Perm (Fin d)) :
    π⁻¹.transpositionWordNorm = π.transpositionWordNorm := by
  rw [transpositionWordNorm_def, transpositionWordNorm_def, orbitCount_inv]

/-- Multiplying `π` on the right by `Equiv.swap a b` (`a ≠ b`) increases `TauCeti.orbitCount` by
`1` when `a` and `b` lie in the same cycle of `π`, and decreases it by `1` otherwise. -/
theorem orbitCount_mul_swap_ite {d : ℕ} (π : Equiv.Perm (Fin d)) {a b : Fin d} (hab : a ≠ b) :
    TauCeti.orbitCount (π * Equiv.swap a b) =
      if π.SameCycle a b then TauCeti.orbitCount π + 1 else TauCeti.orbitCount π - 1 := by
  split_ifs with hsc
  · exact TauCeti.orbitCount_mul_swap_of_sameCycle hab hsc
  · have hm := TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle hsc
    omega

/-- Multiplying `π` on the left by `Equiv.swap a b` (`a ≠ b`) increases `TauCeti.orbitCount` by
`1` when `a` and `b` lie in the same cycle of `π`, and decreases it by `1` otherwise. -/
theorem orbitCount_swap_mul_ite {d : ℕ} (π : Equiv.Perm (Fin d)) {a b : Fin d} (hab : a ≠ b) :
    TauCeti.orbitCount (Equiv.swap a b * π) =
      if π.SameCycle a b then TauCeti.orbitCount π + 1 else TauCeti.orbitCount π - 1 := by
  split_ifs with hsc
  · exact TauCeti.orbitCount_swap_mul_of_sameCycle hab hsc
  · have hm := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hsc
    omega

/-- Any product of `r` transpositions has transposition word norm at most `r`. -/
theorem transpositionWordNorm_le_length_of_prod_swap {d : ℕ} {L : List (Equiv.Perm (Fin d))}
    (hL : ∀ τ ∈ L, τ.IsSwap) : L.prod.transpositionWordNorm ≤ L.length := by
  have h := TauCeti.card_le_orbitCount_add_length hL
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [transpositionWordNorm_def]
  omega

/-- The sign of `π : Equiv.Perm (Fin d)` equals `(-1) ^ π.transpositionWordNorm`. -/
theorem neg_one_pow_transpositionWordNorm {d : ℕ} (π : Equiv.Perm (Fin d)) :
    (-1 : ℤ) ^ π.transpositionWordNorm = Equiv.Perm.sign π := by
  have hs := congrArg (Units.val : ℤˣ → ℤ) π.sign_eq_neg_one_pow_card_sub_orbitCount.symm
  simpa [Fintype.card_fin, ← transpositionWordNorm_def] using hs

/-! ### Strictly monotone transposition lists and Jucys's First Theorem -/

/-- A list of index pairs `L : List (Fin d × Fin d)` is **strictly monotone** if every `(i, j) ∈ L`
satisfies `i < j` and the second coordinates `L.map Prod.snd` are strictly increasing. -/
def IsStrictlyMonotoneTranspositionList {d : ℕ} (L : List (Fin d × Fin d)) : Prop :=
  (∀ p ∈ L, p.1 < p.2) ∧ (L.map Prod.snd).Pairwise (· < ·)

/-- Unfolding characterization of `Equiv.Perm.IsStrictlyMonotoneTranspositionList`. -/
@[simp, grind =]
theorem isStrictlyMonotoneTranspositionList_iff {d : ℕ} (L : List (Fin d × Fin d)) :
    IsStrictlyMonotoneTranspositionList L ↔
      (∀ p ∈ L, p.1 < p.2) ∧ (L.map Prod.snd).Pairwise (· < ·) := Iff.rfl

/-- The empty list is strictly monotone. -/
theorem isStrictlyMonotoneTranspositionList_nil (d : ℕ) :
    IsStrictlyMonotoneTranspositionList ([] : List (Fin d × Fin d)) :=
  ⟨by simp, List.Pairwise.nil⟩

private theorem isSwapForest_reverse_of_isStrictlyMonotone {d : ℕ}
    {L : List (Fin d × Fin d)} (hL : IsStrictlyMonotoneTranspositionList L) :
    L.reverse.IsSwapForest := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton M p ih =>
    rcases hL with ⟨hlt, hpair⟩
    rw [List.map_append, List.pairwise_append] at hpair
    have hM : IsStrictlyMonotoneTranspositionList M :=
      ⟨fun q hq ↦ hlt q (List.mem_append_left _ hq), hpair.1⟩
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.isSwapForest_cons, List.reverse_reverse]
    refine ⟨ih hM, ?_, (hlt p (by simp)).ne⟩
    have hfix : ∀ q ∈ M, Equiv.swap q.1 q.2 p.2 = p.2 := fun q hq ↦ by
      have hqp : q.2 < p.2 := hpair.2.2 q.2 (List.mem_map_of_mem hq) p.2 (by simp)
      exact Equiv.swap_apply_of_ne_of_ne ((hlt q (List.mem_append_left _ hq)).trans hqp).ne' hqp.ne'
    have hprod : ∀ (N : List (Fin d × Fin d)), (∀ q ∈ N, Equiv.swap q.1 q.2 p.2 = p.2) →
        (N.map (Function.uncurry Equiv.swap)).prod p.2 = p.2 := by
      intro N hN
      induction N with
      | nil => simp
      | cons q N ihN =>
        rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
          ihN (fun r hr ↦ hN r (List.mem_cons_of_mem _ hr)),
          Function.uncurry_apply_pair, hN q List.mem_cons_self]
    exact hprod M hfix

/-- Every strictly monotone transposition list `L` has length equal to the transposition word norm
of its product `(L.map fun p ↦ Equiv.swap p.1 p.2).prod`. -/
theorem length_eq_transpositionWordNorm_of_isStrictlyMonotoneTranspositionList {d : ℕ}
    {L : List (Fin d × Fin d)} (hL : IsStrictlyMonotoneTranspositionList L) :
    L.length = (L.map fun p ↦ Equiv.swap p.1 p.2).prod.transpositionWordNorm := by
  have hforest := (isSwapForest_reverse_of_isStrictlyMonotone hL).orbitCount_add_length
  rw [List.reverse_reverse, List.length_reverse, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hforest
  have hfun : (Function.uncurry (Equiv.swap : Fin d → Fin d → Equiv.Perm (Fin d))) =
      fun p : Fin d × Fin d ↦ Equiv.swap p.1 p.2 := funext fun ⟨_, _⟩ ↦ rfl
  rw [hfun] at hforest
  rw [transpositionWordNorm_def]
  omega

private def liftPair {d : ℕ} (p : Fin d × Fin d) : Fin (d + 1) × Fin (d + 1) :=
  (p.1.castSucc, p.2.castSucc)

private theorem liftPair_injective (d : ℕ) : Function.Injective (@liftPair d) := fun p q h ↦ by
  simp only [liftPair, Prod.mk.injEq, Fin.castSucc_inj] at h
  exact Prod.ext h.1 h.2

private def restrictPerm {d : ℕ} (π : Equiv.Perm (Fin (d + 1)))
    (hlast : π (Fin.last d) = Fin.last d) : Equiv.Perm (Fin d) where
  toFun i := ⟨(π i.castSucc).val, by
    have hne : π i.castSucc ≠ Fin.last d := fun h ↦
      Fin.castSucc_ne_last i (π.injective (h.trans hlast.symm))
    have hlt := (π i.castSucc).isLt
    have hne' : (π i.castSucc).val ≠ d := Fin.val_ne_of_ne hne
    omega⟩
  invFun i := ⟨(π.symm i.castSucc).val, by
    have hne : π.symm i.castSucc ≠ Fin.last d := fun h ↦
      Fin.castSucc_ne_last i (π.symm.injective (h.trans (π.symm_apply_eq.mpr hlast.symm).symm))
    have hlt := (π.symm i.castSucc).isLt
    have hne' : (π.symm i.castSucc).val ≠ d := Fin.val_ne_of_ne hne
    omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := Fin.ext (by simp)

private theorem castSucc_restrictPerm {d : ℕ} (π : Equiv.Perm (Fin (d + 1)))
    (hlast : π (Fin.last d) = Fin.last d) (i : Fin d) :
    (restrictPerm π hlast i).castSucc = π i.castSucc :=
  Fin.ext rfl

private theorem prod_liftPair {d : ℕ} (L : List (Fin d × Fin d)) :
    ((L.map liftPair).map fun p ↦ Equiv.swap p.1 p.2).prod =
      Equiv.Perm.finCastSuccHom d (L.map fun p ↦ Equiv.swap p.1 p.2).prod := by
  refine Equiv.Perm.ext fun x ↦ Fin.lastCases ?_ (fun i ↦ ?_) x
  · rw [Equiv.Perm.finCastSuccHom_apply_last]
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih]
      exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm
  · rw [Equiv.Perm.finCastSuccHom_apply_castSucc]
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih,
        List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      dsimp only [liftPair]
      rcases eq_or_ne ((L.map fun q ↦ Equiv.swap q.1 q.2).prod i) p.1 with h1 | h1
      · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · rcases eq_or_ne ((L.map fun q ↦ Equiv.swap q.1 q.2).prod i) p.2 with h2 | h2
        · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective d).ne h1)
              ((Fin.castSucc_injective d).ne h2)]

private theorem isStrictlyMonotone_map_liftPair_iff {d : ℕ} (L : List (Fin d × Fin d)) :
    IsStrictlyMonotoneTranspositionList (L.map liftPair) ↔
      IsStrictlyMonotoneTranspositionList L := by
  simp only [IsStrictlyMonotoneTranspositionList, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.map_map]
  refine and_congr (forall₂_congr fun p _ ↦ Fin.castSucc_lt_castSucc_iff) ?_
  have hcomp : L.map (Prod.snd ∘ liftPair) = (L.map Prod.snd).map Fin.castSucc := by
    rw [List.map_map]; rfl
  rw [hcomp, List.pairwise_map]
  simp only [List.pairwise_iff_getElem, Fin.castSucc_lt_castSucc_iff]

private theorem split_at_last_of_strictlyMonotone {d : ℕ} {L : List (Fin (d + 1) × Fin (d + 1))}
    (hL : IsStrictlyMonotoneTranspositionList L) :
    (∃ L₀ : List (Fin d × Fin d), L = L₀.map liftPair) ∨
      ∃ (L₀ : List (Fin d × Fin d)) (i : Fin d),
        L = L₀.map liftPair ++ [(i.castSucc, Fin.last d)] := by
  have hall_lt : ∀ (M : List (Fin (d + 1) × Fin (d + 1))),
      (∀ p ∈ M, p.1 < p.2) → (∀ p ∈ M, p.2 < Fin.last d) →
      ∃ M₀ : List (Fin d × Fin d), M = M₀.map liftPair := by
    intro M hlt hlast
    induction M with
    | nil => exact ⟨[], rfl⟩
    | cons p M ih =>
      obtain ⟨M₀, rfl⟩ := ih (fun q hq ↦ hlt q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hlast q (List.mem_cons_of_mem _ hq))
      have hp2 := hlast p List.mem_cons_self
      have hp1 := (hlt p List.mem_cons_self).trans hp2
      refine ⟨(⟨p.1.val, hp1⟩, ⟨p.2.val, hp2⟩) :: M₀, ?_⟩
      simp [liftPair]
  induction L using List.reverseRecOn with
  | nil => exact Or.inl ⟨[], rfl⟩
  | append_singleton M p _ =>
    rcases hL with ⟨hlt, hpair⟩
    rw [List.map_append, List.pairwise_append] at hpair
    have hMlt : ∀ q ∈ M, q.2 < Fin.last d := fun q hq ↦
      lt_of_lt_of_le (hpair.2.2 q.2 (List.mem_map_of_mem hq) p.2 (by simp)) (Fin.le_last p.2)
    obtain ⟨M₀, rfl⟩ := hall_lt M (fun q hq ↦ hlt q (List.mem_append_left _ hq)) hMlt
    by_cases hp : p.2 = Fin.last d
    · have hp1 : p.1 < Fin.last d := hp ▸ hlt p (by simp)
      refine Or.inr ⟨M₀, ⟨p.1.val, hp1⟩, ?_⟩
      congr 2; ext <;> simp [hp]
    · have hp2 : p.2 < Fin.last d := lt_of_le_of_ne (Fin.le_last p.2) hp
      have hp1 : p.1 < Fin.last d := (hlt p (by simp)).trans hp2
      refine Or.inl ⟨M₀ ++ [(⟨p.1.val, hp1⟩, ⟨p.2.val, hp2⟩)], ?_⟩
      simp [liftPair]

/-- **Jucys's First Theorem**: every permutation `π : Equiv.Perm (Fin d)` admits a unique
factorization into transpositions `Equiv.swap p.1 p.2` with `p.1 < p.2` and strictly increasing
second coordinates `p.2`. -/
theorem existsUnique_strictlyMonotoneTranspositionList {d : ℕ} (π : Equiv.Perm (Fin d)) :
    ∃! L : List (Fin d × Fin d),
      IsStrictlyMonotoneTranspositionList L ∧
        (L.map fun p ↦ Equiv.swap p.1 p.2).prod = π := by
  induction d with
  | zero =>
    refine ⟨[], ⟨isStrictlyMonotoneTranspositionList_nil 0, Subsingleton.elim _ _⟩, fun L _ ↦ ?_⟩
    cases L with
    | nil => rfl
    | cons p _ => exact p.1.elim0
  | succ d ih =>
    let last := Fin.last d
    by_cases hlast : π last = last
    · let π' := restrictPerm π hlast
      have hπ_eq : finCastSuccHom d π' = π := by
        refine Equiv.Perm.ext fun x ↦ Fin.lastCases ?_ (fun i ↦ ?_) x
        · rw [hlast, Equiv.Perm.finCastSuccHom_apply_last]
        · rw [Equiv.Perm.finCastSuccHom_apply_castSucc, castSucc_restrictPerm]
      obtain ⟨L', ⟨hL'm, hL'p⟩, hL'u⟩ := ih π'
      refine ⟨L'.map liftPair, ⟨(isStrictlyMonotone_map_liftPair_iff L').mpr hL'm, ?_⟩, ?_⟩
      · rw [prod_liftPair, hL'p, hπ_eq]
      · rintro L ⟨hLm, hLp⟩
        rcases split_at_last_of_strictlyMonotone hLm with ⟨M₀, rfl⟩ | ⟨M₀, i, rfl⟩
        · rw [isStrictlyMonotone_map_liftPair_iff] at hLm
          rw [prod_liftPair, ← hπ_eq] at hLp
          exact congrArg (List.map liftPair) (hL'u M₀ ⟨hLm, (finCastSuccHom_injective d) hLp⟩)
        · exfalso
          rw [List.map_append, List.prod_append, prod_liftPair] at hLp
          have happ := congrArg (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ (Fin.last d)) hLp
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.Perm.finCastSuccHom_apply_castSucc] at happ
          exact Fin.castSucc_ne_last _ (happ.trans hlast)
    · have hinv_ne : π.symm last ≠ last := fun h ↦ hlast (π.symm_apply_eq.mp h).symm
      let i₀ : Fin d := ⟨(π.symm last).val, by
        have hlt := (π.symm last).isLt
        by_contra hge
        apply hinv_ne
        ext
        simp only [Fin.val_last, last] at *; omega⟩
      have hi₀_eq : i₀.castSucc = π.symm last := Fin.ext rfl
      let π₁ : Equiv.Perm (Fin (d + 1)) := π * Equiv.swap i₀.castSucc last
      have hπ₁_last : π₁ last = last := by simp [π₁, Equiv.Perm.mul_apply, hi₀_eq]
      let π' := restrictPerm π₁ hπ₁_last
      have hπ₁_eq : finCastSuccHom d π' = π₁ := by
        refine Equiv.Perm.ext fun x ↦ Fin.lastCases ?_ (fun i ↦ ?_) x
        · rw [hπ₁_last, Equiv.Perm.finCastSuccHom_apply_last]
        · rw [Equiv.Perm.finCastSuccHom_apply_castSucc, castSucc_restrictPerm]
      obtain ⟨L', ⟨hL'm, hL'p⟩, hL'u⟩ := ih π'
      let L₀ := L'.map liftPair ++ [(i₀.castSucc, last)]
      have hL₀m : IsStrictlyMonotoneTranspositionList L₀ := by
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact Fin.castSucc_lt_castSucc_iff.mpr (hL'm.1 q hq)
          · rcases List.mem_singleton.mp hp with rfl
            exact Fin.castSucc_lt_last i₀
        · rw [List.map_append, List.pairwise_append]
          refine ⟨((isStrictlyMonotone_map_liftPair_iff L').mpr hL'm).2,
            List.pairwise_singleton _ _, ?_⟩
          intro y hy z hz
          rcases List.mem_singleton.mp hz with rfl
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
          exact Fin.castSucc_lt_last q.2
      have hL₀p : (L₀.map fun p ↦ Equiv.swap p.1 p.2).prod = π := by
        rw [List.map_append, List.prod_append, prod_liftPair, hL'p, hπ₁_eq]; simp [π₁, mul_assoc]
      refine ⟨L₀, ⟨hL₀m, hL₀p⟩, ?_⟩
      rintro L ⟨hLm, hLp⟩
      rcases split_at_last_of_strictlyMonotone hLm with ⟨M₀, rfl⟩ | ⟨M₀, i, rfl⟩
      · exfalso
        rw [prod_liftPair] at hLp
        have happ := congrArg (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ last) hLp
        rw [Equiv.Perm.finCastSuccHom_apply_last] at happ
        exact hlast happ.symm
      · rw [List.map_append, List.prod_append, prod_liftPair] at hLp
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hLp
        have happ := congrArg (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ i.castSucc) hLp
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.Perm.finCastSuccHom_apply_last] at happ
        have hi_eq : i = i₀ :=
          Fin.castSucc_injective d (hi₀_eq.trans (π.symm_apply_eq.mpr happ)).symm
        subst hi_eq
        have hM₀p : finCastSuccHom d (M₀.map fun p ↦ Equiv.swap p.1 p.2).prod =
            finCastSuccHom d π' := by
          rw [hπ₁_eq]
          have hLp' := congrArg (· * Equiv.swap i₀.castSucc (Fin.last d)) hLp
          rw [mul_assoc, Equiv.swap_mul_self, mul_one] at hLp'
          exact hLp'
        have hM₀m : IsStrictlyMonotoneTranspositionList M₀ := by
          rw [isStrictlyMonotoneTranspositionList_iff, List.map_append,
            List.pairwise_append] at hLm
          refine ⟨fun p hp ↦ Fin.castSucc_lt_castSucc_iff.mp
            (hLm.1 (liftPair p) (List.mem_append_left _ (List.mem_map_of_mem hp))), ?_⟩
          have hpw := hLm.2.1
          have hcomp : (M₀.map liftPair).map Prod.snd = (M₀.map Prod.snd).map Fin.castSucc := by
            rw [List.map_map, List.map_map]; rfl
          rw [hcomp, List.pairwise_map] at hpw
          simp only [List.pairwise_iff_getElem, Fin.castSucc_lt_castSucc_iff] at hpw ⊢
          exact hpw
        rw [hL'u M₀ ⟨hM₀m, finCastSuccHom_injective d hM₀p⟩]

private theorem transpositionWordNorm_finCastSuccHom {d : ℕ} (π : Equiv.Perm (Fin d)) :
    (finCastSuccHom d π).transpositionWordNorm = π.transpositionWordNorm := by
  rw [transpositionWordNorm_def, transpositionWordNorm_def,
    Equiv.Perm.orbitCount_eq_card_parts_partition,
    Equiv.Perm.orbitCount_eq_card_parts_partition, Equiv.Perm.parts_partition_finCastSuccHom,
    Multiset.card_cons]
  omega

end Equiv.Perm

/-! ### Cayley sphere sums and generating-product factorization -/

namespace Weingarten

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The **Cayley sphere sum** $\sum_{|\pi| = r} \pi \in R[\mathfrak{S}_d]$ over permutations of
transposition word norm `r`. -/
noncomputable def cayleySphereSum (d r : ℕ) : MonoidAlgebra R (Equiv.Perm (Fin d)) :=
  ∑ π : Equiv.Perm (Fin d) with π.transpositionWordNorm = r, MonoidAlgebra.single π 1

/-- Definitional formula for `Weingarten.cayleySphereSum`. -/
theorem cayleySphereSum_def (d r : ℕ) :
    cayleySphereSum R d r =
      ∑ π : Equiv.Perm (Fin d) with π.transpositionWordNorm = r, MonoidAlgebra.single π 1 :=
  (rfl)

private lemma cayleySphereSum_step (d r : ℕ) :
    cayleySphereSum R (d + 1) r =
      MonoidAlgebra.mapDomainAlgHom R R (Equiv.Perm.finCastSuccHom d) (cayleySphereSum R d r) +
        if r = 0 then 0 else
          MonoidAlgebra.mapDomainAlgHom R R (Equiv.Perm.finCastSuccHom d)
            (cayleySphereSum R d (r - 1)) * Equiv.Perm.jucysMurphy R (Fin.last d) := by
  classical
  let ι := Equiv.Perm.finCastSuccHom d
  let eSplit :
      Equiv.Perm (Fin d) ⊕ (Equiv.Perm (Fin d) × Fin d) ≃ Equiv.Perm (Fin (d + 1)) :=
    { toFun := Sum.elim ι (fun p ↦ ι p.1 * Equiv.swap p.2.castSucc (Fin.last d))
      invFun π :=
        if h : π (Fin.last d) = Fin.last d then Sum.inl (Equiv.Perm.restrictPerm π h)
        else
          let i₀ : Fin d := ⟨(π.symm (Fin.last d)).val, by
            have hne : π.symm (Fin.last d) ≠ Fin.last d := fun h' ↦
              h (π.symm_apply_eq.mp h').symm
            have hlt := (π.symm (Fin.last d)).isLt
            have hne' : (π.symm (Fin.last d)).val ≠ d := Fin.val_ne_of_ne hne
            omega⟩
          Sum.inr (Equiv.Perm.restrictPerm (π * Equiv.swap i₀.castSucc (Fin.last d)) (by
            have hi₀ : i₀.castSucc = π.symm (Fin.last d) := Fin.ext rfl
            rw [Equiv.Perm.mul_apply, hi₀, Equiv.swap_apply_right, Equiv.apply_symm_apply]), i₀)
      left_inv := by
        rintro (π' | ⟨π', i⟩) <;> dsimp only
        · have hfix : ι π' (Fin.last d) = Fin.last d :=
            Equiv.Perm.finCastSuccHom_apply_last π'
          rw [Sum.elim_inl, dite_eq_left hfix]
          refine congrArg Sum.inl (Equiv.Perm.ext fun j ↦ Fin.castSucc_injective d ?_)
          rw [Equiv.Perm.castSucc_restrictPerm, Equiv.Perm.finCastSuccHom_apply_castSucc]
        · have hne : (ι π' * Equiv.swap i.castSucc (Fin.last d)) (Fin.last d) ≠ Fin.last d := by
            simp [ι, Equiv.Perm.mul_apply, Fin.castSucc_ne_last]
          rw [Sum.elim_inr, dite_eq_right hne]
          have hsymm : (ι π' * Equiv.swap i.castSucc (Fin.last d)).symm (Fin.last d) =
              i.castSucc := by
            rw [Equiv.symm_apply_eq]; simp [ι, Equiv.Perm.mul_apply]
          have hi_eq : (⟨((ι π' * Equiv.swap i.castSucc (Fin.last d)).symm (Fin.last d)).val,
              by simp [hsymm]⟩ : Fin d) = i := Fin.ext (by simp [hsymm])
          refine congrArg Sum.inr (Prod.ext (Equiv.ext fun j ↦ ?_) hi_eq)
          have hcast : (⟨((ι π' * Equiv.swap i.castSucc (Fin.last d)).symm (Fin.last d)).val,
              by simp [hsymm]⟩ : Fin d).castSucc = i.castSucc := congrArg Fin.castSucc hi_eq
          apply Fin.castSucc_injective d
          simp [Equiv.Perm.castSucc_restrictPerm, hcast, mul_assoc, ι,
            Equiv.Perm.finCastSuccHom_apply_castSucc]
      right_inv π := by
        dsimp only
        by_cases h : π (Fin.last d) = Fin.last d
        · rw [dite_eq_left h]
          refine Equiv.Perm.ext fun x ↦ Fin.lastCases ?_ (fun j ↦ ?_) x
          · exact (Equiv.Perm.finCastSuccHom_apply_last _).trans h.symm
          · simp [ι, Equiv.Perm.castSucc_restrictPerm]
        · rw [dite_eq_right h]
          simp only [Sum.elim_inr]
          have hi₀_val : (⟨(π.symm (Fin.last d)).val, by
              have hne : π.symm (Fin.last d) ≠ Fin.last d := fun h' ↦
                h (π.symm_apply_eq.mp h').symm
              have hlt := (π.symm (Fin.last d)).isLt
              have hne' : (π.symm (Fin.last d)).val ≠ d := Fin.val_ne_of_ne hne
              omega⟩ : Fin d).castSucc =
              π.symm (Fin.last d) := Fin.ext rfl
          have hlast_swap : (π * Equiv.swap
              (⟨(π.symm (Fin.last d)).val, by
                have hne : π.symm (Fin.last d) ≠ Fin.last d := fun h' ↦
                  h (π.symm_apply_eq.mp h').symm
                have hlt := (π.symm (Fin.last d)).isLt
                have hne' : (π.symm (Fin.last d)).val ≠ d := Fin.val_ne_of_ne hne
                omega⟩ : Fin d).castSucc (Fin.last d)) (Fin.last d) = Fin.last d := by
            rw [Equiv.Perm.mul_apply, hi₀_val, Equiv.swap_apply_right, Equiv.apply_symm_apply]
          have hperm : ι (Equiv.Perm.restrictPerm
              (π * Equiv.swap _ (Fin.last d)) hlast_swap) =
              π * Equiv.swap (π.symm (Fin.last d)) (Fin.last d) := by
            refine Equiv.Perm.ext fun x ↦ Fin.lastCases ?_ (fun j ↦ ?_) x
            · rw [Equiv.Perm.finCastSuccHom_apply_last]; simp [Equiv.Perm.mul_apply]
            · simp [ι, Equiv.Perm.finCastSuccHom_apply_castSucc,
                Equiv.Perm.castSucc_restrictPerm, hi₀_val]
          rw [hperm, hi₀_val, mul_assoc, Equiv.swap_mul_self, mul_one] }
  have hnorm_inl (π' : Equiv.Perm (Fin d)) :
      (ι π').transpositionWordNorm = π'.transpositionWordNorm :=
    Equiv.Perm.transpositionWordNorm_finCastSuccHom π'
  have hnorm_inr (π' : Equiv.Perm (Fin d)) (i : Fin d) :
      (ι π' * Equiv.swap i.castSucc (Fin.last d)).transpositionWordNorm =
        π'.transpositionWordNorm + 1 := by
    have hstep := (ι π').orbitCount_mul_swap_ite (Fin.castSucc_ne_last i)
    have hnot : ¬ (ι π').SameCycle i.castSucc (Fin.last d) := fun hsc ↦
      Fin.castSucc_ne_last i (hsc.eq_of_right (Equiv.Perm.finCastSuccHom_apply_last π'))
    rw [ite_eq_right hnot] at hstep
    have h1 := hnorm_inl π'
    rw [Equiv.Perm.transpositionWordNorm_def, Equiv.Perm.transpositionWordNorm_def] at h1 ⊢
    have hle := (ι π').orbitCount_fin_le
    omega
  rw [cayleySphereSum_def, Finset.sum_filter, ← Equiv.sum_comp eSplit, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  congr 1
  · rw [cayleySphereSum_def, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π' _ ↦ ?_
    simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inl, hnorm_inl]
    split_ifs
    · rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    · simp
  · rcases r with _ | r
    · simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun π' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      simp [eSplit, hnorm_inr]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [cayleySphereSum_def, map_sum, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun π' _ ↦ ?_
      rw [Equiv.Perm.jucysMurphy_def, Finset.mul_sum]
      have hfilt : (Finset.univ.filter (· < Fin.last d)) =
          (Finset.univ : Finset (Fin d)).map ⟨Fin.castSucc, Fin.castSucc_injective d⟩ := by
        ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x
        · simp
        · simp [Fin.castSucc_lt_last]
      rw [hfilt, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inr, hnorm_inr, Nat.add_right_cancel_iff,
        Function.Embedding.coeFn_mk]
      split_ifs
      · rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
          MonoidAlgebra.single_mul_single, one_mul]
      · simp

/-- **Jucys's spherical factorization theorem**: over any commutative semiring `R`, the sum of
all permutations of transposition word norm `r` equals the `r`-th elementary symmetric polynomial
evaluated at the Jucys–Murphy elements. -/
theorem cayleySphereSum_eq_jucysMurphyEval_esymm (d r : ℕ) :
    cayleySphereSum R d r = jucysMurphyEval R d (MvPolynomial.esymm (Fin d) R r) := by
  induction d generalizing r with
  | zero =>
    rcases r with _ | r
    · rw [cayleySphereSum_def, MvPolynomial.esymm_zero, map_one]
      have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin 0) ↦ π.transpositionWordNorm = 0) =
          {1} := by
        ext π; simp [Subsingleton.elim π 1]
      rw [hfilt, Finset.sum_singleton]; rfl
    · have hesymm0 : MvPolynomial.esymm (Fin 0) R (r + 1) = 0 := by
        rw [MvPolynomial.esymm_eq_sum_subtype]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hcard := s.2
        have hle : s.1.card ≤ 0 := by simpa using s.1.card_le_univ
        omega
      rw [cayleySphereSum_def, hesymm0, map_zero]
      refine Finset.sum_eq_zero fun π hπ ↦ ?_
      have h0 : π.transpositionWordNorm ≤ 0 := π.transpositionWordNorm_le
      have hr := (Finset.mem_filter.mp hπ).2
      omega
  | succ d ih =>
    rw [cayleySphereSum_step, ih r]
    have hmap_esymm (m : ℕ) :
        MonoidAlgebra.mapDomainAlgHom R R (Equiv.Perm.finCastSuccHom d)
          (jucysMurphyEval R d (MvPolynomial.esymm (Fin d) R m)) =
        jucysMurphyEval R (d + 1)
          (MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin d) R m)) := by
      generalize MvPolynomial.esymm (Fin d) R m = p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p k ihp =>
        rw [map_mul, map_mul, ihp, map_mul, map_mul, MvPolynomial.rename_X,
          jucysMurphyEval_X, jucysMurphyEval_X]
        congr 1
        rw [Equiv.Perm.finCastSuccHom_def, mapDomainAlgHom_finSumPerm_jucysMurphy]
    rw [hmap_esymm r]
    rcases r with _ | r
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih r, hmap_esymm r, ← jucysMurphyEval_X, ← map_mul, ← map_add]
      congr 1
      rw [MvPolynomial.esymm, MvPolynomial.esymm, MvPolynomial.esymm, map_sum, map_sum,
        Finset.sum_mul]
      ext m
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
      let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.castSucc, Fin.castSucc_injective d⟩
      let u0 : Finset (Fin (d + 1)) := (Finset.univ : Finset (Fin d)).map emb
      have huniv : (Finset.univ : Finset (Fin (d + 1))) = insert (Fin.last d) u0 := by
        ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp [u0, emb, Fin.castSucc_ne_last]
      have hnot_mem : Fin.last d ∉ u0 := by simp [u0, emb, Fin.castSucc_ne_last]
      have hmap_emb : ∀ t : Finset (Fin d),
          (Finset.mapEmbedding emb).toEmbedding t = Finset.map emb t :=
        fun _ ↦ rfl
      have hdisj : Disjoint
          (((Finset.univ : Finset (Fin d)).powersetCard (r + 1)).map
            (Finset.mapEmbedding emb).toEmbedding)
          ((((Finset.univ : Finset (Fin d)).powersetCard r).map
            (Finset.mapEmbedding emb).toEmbedding).image (insert (Fin.last d))) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_map.mp hs1
        obtain ⟨t₂, _, h2⟩ := Finset.mem_image.mp hs2
        have hmem : Fin.last d ∈ (Finset.mapEmbedding emb).toEmbedding t₁ :=
          h2 ▸ Finset.mem_insert_self _ _
        simp [emb, Fin.castSucc_ne_last] at hmem
      have hinj : Set.InjOn (insert (Fin.last d))
          ((((Finset.univ : Finset (Fin d)).powersetCard r).map
            (Finset.mapEmbedding emb).toEmbedding) : Set (Finset (Fin (d + 1)))) := by
        intro s₁ hs1 s₂ hs2 h
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_map.mp hs1
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_map.mp hs2
        have h' := congrArg (fun t ↦ t.erase (Fin.last d)) h
        rw [hmap_emb, hmap_emb, Finset.erase_insert (by simp [emb, Fin.castSucc_ne_last]),
          Finset.erase_insert (by simp [emb, Fin.castSucc_ne_last])] at h'
        exact congrArg (Finset.map emb) (Finset.map_injective emb h')
      rw [huniv, Finset.powersetCard_succ_insert hnot_mem, Finset.powersetCard_map,
        Finset.powersetCard_map, Finset.sum_union hdisj, Finset.sum_image hinj,
        Finset.sum_map, Finset.sum_map]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hmap_emb, map_prod, Finset.prod_map]
        congr 1
        simp only [MvPolynomial.rename_X]
        rfl
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hmap_emb, Finset.prod_insert (by simp [emb, Fin.castSucc_ne_last]), Finset.prod_map,
          mul_comm, map_prod]
        congr 2
        simp only [MvPolynomial.rename_X]
        rfl

/-- The **$q$-distance group algebra element**
$\sum_{\pi \in \mathfrak{S}_d} q^{|\pi|} \pi \in R[\mathfrak{S}_d]$. -/
noncomputable def qDistanceGroupAlgElem (d : ℕ) (q : R) :
    MonoidAlgebra R (Equiv.Perm (Fin d)) :=
  ∑ π : Equiv.Perm (Fin d), q ^ π.transpositionWordNorm • MonoidAlgebra.single π 1

/-- Definitional formula for `Weingarten.qDistanceGroupAlgElem`. -/
theorem qDistanceGroupAlgElem_def (d : ℕ) (q : R) :
    qDistanceGroupAlgElem R d q =
      ∑ π : Equiv.Perm (Fin d), q ^ π.transpositionWordNorm • MonoidAlgebra.single π 1 :=
  (rfl)

/-- Decomposition of `Weingarten.qDistanceGroupAlgElem` by transposition word norm shells into
`Weingarten.cayleySphereSum`. -/
theorem qDistanceGroupAlgElem_eq_sum_cayleySphereSum (d : ℕ) (q : R) :
    qDistanceGroupAlgElem R d q =
      ∑ r ∈ Finset.range (d + 1), q ^ r • cayleySphereSum R d r := by
  rw [qDistanceGroupAlgElem_def, ← Finset.sum_fiberwise_of_maps_to
    (g := Equiv.Perm.transpositionWordNorm) (t := Finset.range (d + 1))
    (fun π _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le π.transpositionWordNorm_le))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [cayleySphereSum_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]

/-- **Jucys's generating-product factorization**: over any commutative semiring `R`,
$\sum_{\pi \in \mathfrak{S}_d} q^{|\pi|} \pi = \prod_{k=0}^{d-1} (1 + q J_k)$ in
$R[\mathfrak{S}_d]$. -/
theorem qDistanceGroupAlgElem_eq_prod (d : ℕ) (q : R) :
    qDistanceGroupAlgElem R d q =
      ((List.finRange d).map fun k ↦ 1 + q • Equiv.Perm.jucysMurphy R k).prod := by
  have hprod_smul : ∀ s : Finset (Fin d),
      (∏ x ∈ s, (q • MvPolynomial.X x : MvPolynomial (Fin d) R)) =
        q ^ s.card • ∏ x ∈ s, MvPolynomial.X x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, smul_mul_smul_comm,
        Finset.card_insert_of_notMem ha, pow_succ']
  have hpoly : (∏ k : Fin d, (1 + q • MvPolynomial.X k : MvPolynomial (Fin d) R)) =
      ∑ r ∈ Finset.range (d + 1), q ^ r • MvPolynomial.esymm (Fin d) R r := by
    rw [Finset.prod_one_add]
    have hpow : (Finset.univ : Finset (Fin d)).powerset =
        (Finset.range (d + 1)).biUnion (fun r ↦ (Finset.univ : Finset (Fin d)).powersetCard r) := by
      ext s
      simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, true_and]
      exact ⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ), rfl⟩
    rw [hpow, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [MvPolynomial.esymm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hprod_smul, (Finset.mem_powersetCard.mp hs).2]
    · intro r₁ _ r₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro s hs₁ hs₂
      exact hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  have heval := congrArg (jucysMurphyEval R d) hpoly
  rw [map_sum] at heval
  have hlist : jucysMurphyEval R d (∏ k : Fin d, (1 + q • MvPolynomial.X k)) =
      ((List.finRange d).map fun k ↦ 1 + q • Equiv.Perm.jucysMurphy R k).prod := by
    have hfin : (∏ k : Fin d, (1 + q • MvPolynomial.X k : MvPolynomial (Fin d) R)) =
        ((List.finRange d).map fun k ↦ 1 + q • MvPolynomial.X k).prod := by
      rw [← List.toFinset_finRange,
        List.prod_toFinset
          (f := fun k : Fin d ↦ (1 + q • MvPolynomial.X k : MvPolynomial (Fin d) R))
          (List.nodup_finRange d)]
    rw [hfin]
    induction List.finRange d with
    | nil => simp
    | cons k l ihl =>
      simp only [List.map_cons, List.prod_cons, map_mul, ihl, map_add, map_one, map_smul,
        jucysMurphyEval_X]
  rw [hlist] at heval
  rw [qDistanceGroupAlgElem_eq_sum_cayleySphereSum, heval]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, cayleySphereSum_eq_jucysMurphyEval_esymm]

/-- Equivalent form of `Weingarten.qDistanceGroupAlgElem_eq_prod` written with
`Equiv.Perm.jucysMurphyProd`. -/
theorem qDistanceGroupAlgElem_eq_jucysMurphyProd (d : ℕ) (q : R) :
    qDistanceGroupAlgElem R d q = Equiv.Perm.jucysMurphyProd R d q := by
  rw [Equiv.Perm.jucysMurphyProd_def]
  exact qDistanceGroupAlgElem_eq_prod R d q

end CommSemiring

/-! ### Content-multiset evaluation and Jucys's Second Theorem -/

/-- Evaluation of a polynomial `f : MvPolynomial (Fin d) R` on the multiset of cell contents
`YoungDiagram.cellContent u` (`u ∈ YoungDiagram.ofPartition lam`). When `f.IsSymmetric`, this value
is independent of the ordering of cells (`Weingarten.partitionContentEval_eq_aeval_of_equiv`). -/
noncomputable def partitionContentEval {R : Type*} [CommRing R] {d : ℕ}
    (lam : d.Partition) (f : MvPolynomial (Fin d) R) : R :=
  let e : Fin d ≃ ↥(YoungDiagram.ofPartition lam).cells :=
    (finCongr (YoungDiagram.card_ofPartition lam).symm).trans
      (YoungDiagram.ofPartition lam).cells.equivFin.symm
  MvPolynomial.aeval (fun k : Fin d ↦ (YoungDiagram.cellContent (e k).1 : R)) f

/-- Definitional formula for `Weingarten.partitionContentEval`. -/
theorem partitionContentEval_def {R : Type*} [CommRing R] {d : ℕ}
    (lam : d.Partition) (f : MvPolynomial (Fin d) R) :
    partitionContentEval lam f =
      let e : Fin d ≃ ↥(YoungDiagram.ofPartition lam).cells :=
        (finCongr (YoungDiagram.card_ofPartition lam).symm).trans
          (YoungDiagram.ofPartition lam).cells.equivFin.symm
      MvPolynomial.aeval (fun k : Fin d ↦ (YoungDiagram.cellContent (e k).1 : R)) f :=
  (rfl)

/-- For any symmetric polynomial `f : MvPolynomial (Fin d) R`, `partitionContentEval lam f` agrees
with evaluating `f` along any bijection `e : Fin d ≃ ↥(YoungDiagram.ofPartition lam).cells`. -/
theorem partitionContentEval_eq_aeval_of_equiv {R : Type*} [CommRing R] {d : ℕ}
    {lam : d.Partition} {f : MvPolynomial (Fin d) R} (hf : f.IsSymmetric)
    (e : Fin d ≃ ↥(YoungDiagram.ofPartition lam).cells) :
    partitionContentEval lam f =
      MvPolynomial.aeval (fun k : Fin d ↦ (YoungDiagram.cellContent (e k).1 : R)) f := by
  let e₀ : Fin d ≃ ↥(YoungDiagram.ofPartition lam).cells :=
    (finCongr (YoungDiagram.card_ofPartition lam).symm).trans
      (YoungDiagram.ofPartition lam).cells.equivFin.symm
  let σ : Equiv.Perm (Fin d) := e.trans e₀.symm
  have hcomp : (fun k : Fin d ↦ (YoungDiagram.cellContent (e k).1 : R)) =
      (fun k : Fin d ↦ (YoungDiagram.cellContent (e₀ k).1 : R)) ∘ σ := by
    ext k; simp [σ]
  rw [partitionContentEval_def]
  change MvPolynomial.aeval (fun k ↦ (YoungDiagram.cellContent (e₀ k).1 : R)) f = _
  rw [hcomp, ← MvPolynomial.aeval_rename, hf σ]

private theorem asAlgebraHom_equiv_apply_ring {K G V W : Type*} [CommRing K] [Monoid G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} {σ : Representation K G W}
    (e : V ≃ₗ[K] W) (he : ∀ g x, e (ρ g x) = σ g (e x)) (a : MonoidAlgebra K G) (x : V) :
    e (ρ.asAlgebraHom a x) = σ.asAlgebraHom a (e x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single g r => simp [Representation.asAlgebraHom_single, map_smul, he]

/-- On the real Specht module `Weingarten.spechtModuleℝ lam`, every symmetric polynomial
`g : MvPolynomial (Fin d) ℝ` evaluated at the Jucys–Murphy elements acts as scalar multiplication
by `Weingarten.partitionContentEval lam g`. -/
theorem asAlgebraHom_jucysMurphyEval_spechtModuleℝ {d : ℕ} (lam : d.Partition)
    {g : MvPolynomial (Fin d) ℝ} (hg : g.IsSymmetric) :
    Representation.asAlgebraHom (spechtModuleℝ lam).ρ (jucysMurphyEval ℝ d g) =
      partitionContentEval lam g • LinearMap.id := by
  obtain ⟨e⟩ := nonempty_equiv_spechtOrthogonalRep lam
  have he_inter : ∀ σ x, e.toLinearEquiv ((spechtOrthogonalRep lam) σ x) =
      (spechtModuleℝ lam).ρ σ (e.toLinearEquiv x) := fun σ x ↦
    LinearMap.congr_fun (e.isIntertwining' σ) x
  have horth : (spechtOrthogonalRep lam).asAlgebraHom (jucysMurphyEval ℝ d g) =
      partitionContentEval lam g • LinearMap.id := by
    let B := StandardYoungTableau (YoungDiagram.ofPartition lam)
    let b := EuclideanSpace.basisFun B ℝ
    have hb_eig : ∀ (T : B) (p : MvPolynomial (Fin d) ℝ),
        (spechtOrthogonalRep lam).asAlgebraHom (jucysMurphyEval ℝ d p) (b T) =
          (MvPolynomial.aeval (fun k : Fin d ↦
            (YoungDiagram.cellContent
              (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℝ)) p) •
            b T := by
      intro T p
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, map_add, LinearMap.add_apply, ih₁, ih₂, map_add, add_smul]
      | mul_X p k ih =>
        rw [map_mul, map_mul, mul_apply_eq_comp, jucysMurphyEval_X,
          spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun, map_smul, ih, smul_smul,
          map_mul]
        simp [mul_comm]
    refine (EuclideanSpace.basisFun B ℝ).toBasis.ext fun T ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis]
    rw [hb_eig T g, LinearMap.smul_apply, LinearMap.id_apply]
    congr 1
    let eT : Fin d ≃ ↥(YoungDiagram.ofPartition lam).cells :=
      (finCongr (YoungDiagram.card_ofPartition lam).symm).trans T.toTableau.symm
    exact (partitionContentEval_eq_aeval_of_equiv hg eT).symm
  refine LinearMap.ext fun y ↦ ?_
  have hy := asAlgebraHom_equiv_apply_ring e.toLinearEquiv he_inter
    (jucysMurphyEval ℝ d g) (e.toLinearEquiv.symm y)
  rw [e.toLinearEquiv.apply_symm_apply, horth, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, e.toLinearEquiv.apply_symm_apply] at hy
  simpa using hy.symm

private theorem mapAlgHom_jucysMurphyEval {d : ℕ} (g : MvPolynomial (Fin d) ℝ) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℝ ℂ) (jucysMurphyEval ℝ d g) =
      jucysMurphyEval ℂ d (MvPolynomial.map (algebraMap ℝ ℂ) g) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p k ih =>
    rw [map_mul, map_mul, ih, map_mul, map_mul, MvPolynomial.map_X,
      jucysMurphyEval_X, jucysMurphyEval_X]
    congr 1
    rw [Equiv.Perm.jucysMurphy_def, Equiv.Perm.jucysMurphy_def, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [MonoidAlgebra.mapAlgHom_single, map_one]

/-- **Jucys's Second Theorem**: on the complex Specht module `Weingarten.spechtModuleℂ lam`
($\lambda \vdash d$), every symmetric polynomial $f \in \mathbb{C}[x_0, \dots, x_{d-1}]^{S_d}$
evaluated at the Jucys–Murphy elements acts as scalar multiplication by
`Weingarten.partitionContentEval lam f`. -/
theorem asAlgebraHom_jucysMurphyEval_spechtModuleℂ {d : ℕ} (lam : d.Partition)
    {f : MvPolynomial (Fin d) ℂ} (hf : f.IsSymmetric) :
    Representation.asAlgebraHom (spechtModuleℂ lam).ρ (jucysMurphyEval ℂ d f) =
      partitionContentEval lam f • LinearMap.id := by
  have hreal : ∀ (g : MvPolynomial (Fin d) ℝ), g.IsSymmetric →
      Representation.asAlgebraHom (spechtModuleℂ lam).ρ
        (jucysMurphyEval ℂ d (MvPolynomial.map (algebraMap ℝ ℂ) g)) =
      partitionContentEval lam (MvPolynomial.map (algebraMap ℝ ℂ) g) • LinearMap.id := by
    intro g hg
    have hR := asAlgebraHom_jucysMurphyEval_spechtModuleℝ lam hg
    rw [spechtModuleℝ_def] at hR
    have hR' : (Representation.asAlgebraHom
        (FDRep.of (Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ)).ρ)
        (jucysMurphyEval ℝ d g) = partitionContentEval lam g • LinearMap.id := hR
    rw [spechtModuleℂ_def]
    let eCancel :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ (spechtModule (R := ℚ) lam)
    have heCancel_inter : ∀ σ x,
        eCancel (Representation.baseChange ℂ
          (FDRep.of (Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ)).ρ σ x) =
          (FDRep.of (Representation.baseChange ℂ (spechtModule (R := ℚ) lam).ρ)).ρ σ
            (eCancel x) := by
      intro σ x
      refine TensorProduct.inductionOn x (fun c y ↦ ?_) (fun u v ihu ihv ↦ ?_)
      · refine TensorProduct.inductionOn y (fun r v ↦ ?_) (fun u v ihu ihv ↦ ?_)
        · simp [eCancel, Representation.baseChange_apply,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
        · rw [TensorProduct.tmul_add, map_add, map_add, ihu, ihv, map_add eCancel, map_add]
      · rw [map_add, map_add, ihu, ihv, map_add eCancel, map_add]
    have hbc : (Representation.baseChange ℂ
          (FDRep.of (Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ)).ρ).asAlgebraHom
        (jucysMurphyEval ℂ d (MvPolynomial.map (algebraMap ℝ ℂ) g)) =
        (algebraMap ℝ ℂ (partitionContentEval lam g)) • LinearMap.id := by
      have hmap : ∀ x : MonoidAlgebra ℝ (Equiv.Perm (Fin d)),
          (Representation.baseChange ℂ
            (FDRep.of (Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ)).ρ).asAlgebraHom
            (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℝ ℂ) x) =
          (Representation.asAlgebraHom (FDRep.of (Representation.baseChange ℝ
            (spechtModule (R := ℚ) lam).ρ)).ρ x).baseChange ℂ := fun x ↦
        MonoidAlgebra.induction_linear x (by simp)
          (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb, ← LinearMap.baseChange_add, ← map_add])
          (fun σ r ↦ by
            rw [MonoidAlgebra.mapAlgHom_single, Representation.asAlgebraHom_single,
              Representation.asAlgebraHom_single, Algebra.ofId_apply,
              Representation.baseChange_apply, LinearMap.baseChange_smul,
              IsScalarTower.algebraMap_smul])
      rw [← mapAlgHom_jucysMurphyEval, hmap, hR',
        LinearMap.baseChange_smul, LinearMap.baseChange_id, IsScalarTower.algebraMap_smul]
    have heval : algebraMap ℝ ℂ (partitionContentEval lam g) =
        partitionContentEval lam (MvPolynomial.map (algebraMap ℝ ℂ) g) := by
      clear hg hR hR' hbc
      simp only [partitionContentEval_def]
      generalize (finCongr (YoungDiagram.card_ofPartition lam).symm).trans
        (YoungDiagram.ofPartition lam).cells.equivFin.symm = e₀
      induction g using MvPolynomial.induction_on with
      | C r => simp
      | add p q ihp ihq =>
        rw [map_add, map_add, ihp, ihq, map_add (MvPolynomial.map (algebraMap ℝ ℂ)), map_add]
      | mul_X p k ih =>
        rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, ih]
        simp [map_intCast]
    rw [← heval]
    refine LinearMap.ext fun y ↦ ?_
    have hy := asAlgebraHom_equiv_apply_ring eCancel heCancel_inter
      (jucysMurphyEval ℂ d (MvPolynomial.map (algebraMap ℝ ℂ) g)) (eCancel.symm y)
    rw [eCancel.apply_symm_apply, hbc, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      eCancel.apply_symm_apply] at hy
    exact hy.symm
  let gRe : MvPolynomial (Fin d) ℝ :=
    AddMonoidAlgebra.ofCoeff
      (Finsupp.mapRange Complex.reAddGroupHom Complex.reAddGroupHom.map_zero f.coeff)
  let gIm : MvPolynomial (Fin d) ℝ :=
    AddMonoidAlgebra.ofCoeff
      (Finsupp.mapRange Complex.imAddGroupHom Complex.imAddGroupHom.map_zero f.coeff)
  have hmap_rename : ∀ (φ : ℂ →+ ℝ) (p : MvPolynomial (Fin d) ℂ) (σ : Equiv.Perm (Fin d)),
      MvPolynomial.rename σ
          (AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero p.coeff)) =
        AddMonoidAlgebra.ofCoeff
          (Finsupp.mapRange φ φ.map_zero (MvPolynomial.rename σ p).coeff) := by
    intro φ p σ
    ext m
    have hm : m = Finsupp.embDomain σ.toEmbedding (Finsupp.embDomain σ.symm.toEmbedding m) := by
      ext i
      simp [Finsupp.embDomain_apply, ← Equiv.eq_symm_apply]
    change (MvPolynomial.rename σ.toEmbedding
        (AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero p.coeff))).coeff m =
      φ ((MvPolynomial.rename σ.toEmbedding p).coeff m)
    conv_lhs => rw [hm]
    conv_rhs => rw [hm]
    rw [MvPolynomial.coeff_rename_embDomain, MvPolynomial.coeff_rename_embDomain]
    rfl
  have hRe_symm : gRe.IsSymmetric := fun σ ↦ by
    dsimp only [gRe]; rw [hmap_rename, hf σ]
  have hIm_symm : gIm.IsSymmetric := fun σ ↦ by
    dsimp only [gIm]; rw [hmap_rename, hf σ]
  have hf_decomp : f = MvPolynomial.map (algebraMap ℝ ℂ) gRe +
      Complex.I • MvPolynomial.map (algebraMap ℝ ℂ) gIm := by
    ext m
    simp only [gRe, gIm, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_map, smul_eq_mul]
    change f.coeff m =
      algebraMap ℝ ℂ (Complex.reAddGroupHom (f.coeff m)) +
        Complex.I * algebraMap ℝ ℂ (Complex.imAddGroupHom (f.coeff m))
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (f.coeff m)).symm
  have heval_decomp : partitionContentEval lam f =
      partitionContentEval lam (MvPolynomial.map (algebraMap ℝ ℂ) gRe) +
        Complex.I * partitionContentEval lam (MvPolynomial.map (algebraMap ℝ ℂ) gIm) := by
    conv_lhs => rw [hf_decomp]
    simp only [partitionContentEval_def, map_add, map_smul, smul_eq_mul]
  conv_lhs => rw [hf_decomp]
  rw [map_add, map_smul, map_add, map_smul, hreal gRe hRe_symm, hreal gIm hIm_symm,
    heval_decomp, add_smul, mul_smul]

/-- **Jucys's Second Theorem on equivalent complex Specht representations**: any complex
representation `ρ` of `Equiv.Perm (Fin d)` equivalent to `Weingarten.spechtModuleℂ lam` has scalar
Jucys–Murphy symmetric action `Weingarten.partitionContentEval lam f`. -/
theorem asAlgebraHom_jucysMurphyEval_of_equiv_spechtModuleℂ {d : ℕ} (lam : d.Partition)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Equiv.Perm (Fin d)) V}
    (heq : Nonempty (ρ.Equiv (spechtModuleℂ lam).ρ))
    {f : MvPolynomial (Fin d) ℂ} (hf : f.IsSymmetric) :
    ρ.asAlgebraHom (jucysMurphyEval ℂ d f) = partitionContentEval lam f • LinearMap.id := by
  obtain ⟨e⟩ := heq
  have he_inter : ∀ σ x, e.toLinearEquiv (ρ σ x) = (spechtModuleℂ lam).ρ σ (e.toLinearEquiv x) :=
    fun σ x ↦ LinearMap.congr_fun (e.isIntertwining' σ) x
  refine LinearMap.ext fun v ↦ ?_
  apply e.toLinearEquiv.injective
  rw [asAlgebraHom_equiv_apply_ring e.toLinearEquiv he_inter (jucysMurphyEval ℂ d f) v,
    asAlgebraHom_jucysMurphyEval_spechtModuleℂ lam hf, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul]

end Weingarten

