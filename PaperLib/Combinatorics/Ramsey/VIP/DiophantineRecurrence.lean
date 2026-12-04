module

public import PaperLib.Combinatorics.Ramsey.VIP.Basic
public import PaperLib.NumberTheory.Equidistribution.MvPolynomialWeyl
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import PaperLib.Combinatorics.Ramsey.GrahamRothschild
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diophantine Recurrence along `VIP_0*` Sets and Jointly Intersective Polynomials

This module establishes multivariate polynomial Diophantine recurrence on $\mathrm{VIP}_0^*$ subsets
of $\mathbb{Z}^d$, proving the Bergelson--Leibman polynomial nearest-integer recurrence theorem and
its simultaneous, jointly intersective, and multidimensional torus corollaries unconditionally in
standard Lean axioms:

1. **Jointly intersective polynomial tuples (`PaperLib.Combinatorics.IsJointlyIntersective`)**:
   - Definition, unfolding API (`PaperLib.Combinatorics.isJointlyIntersective_def`,
     `PaperLib.Combinatorics.isJointlyIntersective_iff`), closure under sub-indexed families and
     range inclusions (`.comp`, `.mono`), common-root sufficiency (`.of_eval_eq_zero`,
     `.of_eval_zero`), and preservation of $\mathbb{Q}$-linear independence under constant-term
     subtraction at any integer point
     (`PaperLib.Combinatorics.IsJointlyIntersective.linearIndependent_sub_eval`).
2. **Product and polynomial degree bounds (`PaperLib.Combinatorics.IsVIPPolynomial`)**:
   - Discrete Leibniz product rule (`PaperLib.Combinatorics.IsVIPPolynomial.mul`), power and
     finite-product degree bounds (`PaperLib.Combinatorics.IsVIPPolynomial.pow`,
     `PaperLib.Combinatorics.IsVIPPolynomial.prod`), and the general multivariate polynomial
     composition theorem (`PaperLib.Combinatorics.IsVIPPolynomial.mvPolynomial_comp`).
3. **Bergelson--Leibman polynomial Diophantine recurrence on $\mathrm{VIP}_0^*$ (`PaperLib.Set`)**:
   - `PaperLib.Set.bergelsonLeibman_vip0Star_distInt_lt`: for every real multivariate polynomial
     $p \in \mathbb{R}[X_0, \dots, X_{d-1}]$ with $p(0) = 0$ and every $\varepsilon > 0$,
     $\{n \in \mathbb{Z}^d : \|p(n)\| < \varepsilon\}$ is a $\mathrm{VIP}_0^*$-set, proved directly
     via `PaperLib.Combinatorics.IsVIPPolynomial.mvPolynomial_comp` and the Graham--Rothschild
     theorem.
   - Simultaneous integer-polynomial multiplication corollaries
     (`PaperLib.Set.isVIP0Star_distInt_mvPolynomial_mul`,
     `PaperLib.Set.isVIP0Star_biInter_distInt_mvPolynomial_mul`), shifted simultaneous Diophantine
     approximation for arbitrary jointly intersective tuples
     (`PaperLib.Set.exists_vadd_isVIP0Star_biInter_distInt_mvPolynomial`,
     `PaperLib.Set.exists_sub_singleton_isVIP0Star_biInter_distInt_mvPolynomial`), and
     multidimensional torus neighborhood recurrence
     (`PaperLib.Set.exists_vadd_isVIP0Star_torus_nbhd_mvPolynomial`,
     `PaperLib.Set.exists_vadd_isVIP0Star_torus_prod_nbhd_mvPolynomial`,
     `PaperLib.Set.isVIP0Star_torus_nbhd_mvPolynomial_of_eval_zero`,
     `PaperLib.Set.exists_sub_singleton_isVIP0Star_torus_nbhd_mvPolynomial`).
4. **Base cases and hypothesis-sharpness witnesses**:
   - Unconditional verification for $p = 0$ (`PaperLib.Set.isVIP0Star_distInt_zero`) and rational
     rotations via congruence subgroups (`PaperLib.Set.isVIP0Star_distInt_intPoly_rat_mul`).
   - Sharpness counterexamples showing failure when dropping $p(0) = 0$
     (`PaperLib.Set.not_isVIP0Star_distInt_const_half`), $\varepsilon > 0$
     (`PaperLib.Set.not_isVIP0Star_distInt_zero_eps`), or joint intersectivity
     (`PaperLib.Set.not_exists_vadd_isVIP0Star_const_one`).

## Main declarations

- `PaperLib.Combinatorics.IsJointlyIntersective`,
  `PaperLib.Combinatorics.isJointlyIntersective_def`,
  `PaperLib.Combinatorics.isJointlyIntersective_iff`,
  `PaperLib.Combinatorics.IsJointlyIntersective.comp`,
  `PaperLib.Combinatorics.IsJointlyIntersective.mono`,
  `PaperLib.Combinatorics.IsJointlyIntersective.of_eval_eq_zero`,
  `PaperLib.Combinatorics.IsJointlyIntersective.of_eval_zero`,
  `PaperLib.Combinatorics.IsJointlyIntersective.linearIndependent_sub_eval`.
- `PaperLib.Combinatorics.IsVIPPolynomial.mul`, `PaperLib.Combinatorics.IsVIPPolynomial.pow`,
  `PaperLib.Combinatorics.IsVIPPolynomial.prod`,
  `PaperLib.Combinatorics.IsVIPPolynomial.mvPolynomial_comp`.
- `PaperLib.Set.bergelsonLeibman_vip0Star_distInt_lt`,
  `PaperLib.Set.isVIP0Star_distInt_mvPolynomial_mul`,
  `PaperLib.Set.isVIP0Star_biInter_distInt_mvPolynomial_mul`,
  `PaperLib.Set.exists_vadd_isVIP0Star_biInter_distInt_mvPolynomial`,
  `PaperLib.Set.exists_sub_singleton_isVIP0Star_biInter_distInt_mvPolynomial`,
  `PaperLib.Set.exists_vadd_isVIP0Star_torus_nbhd_mvPolynomial`,
  `PaperLib.Set.exists_vadd_isVIP0Star_torus_prod_nbhd_mvPolynomial`,
  `PaperLib.Set.isVIP0Star_torus_nbhd_mvPolynomial_of_eval_zero`,
  `PaperLib.Set.exists_sub_singleton_isVIP0Star_torus_nbhd_mvPolynomial`.
- `PaperLib.Set.isVIP0Star_distInt_zero`, `PaperLib.Set.smul_univ_subset_distInt_intPoly_rat_mul`,
  `PaperLib.Set.isVIP0Star_distInt_intPoly_rat_mul`,
  `PaperLib.Set.not_isVIP0Star_distInt_const_half`, `PaperLib.Set.not_isVIP0Star_distInt_zero_eps`,
  `PaperLib.Set.not_isJointlyIntersective_const_one`,
  `PaperLib.Set.not_exists_vadd_isVIP0Star_const_one`.
-/

public section

open scoped Finset Pointwise

private lemma exists_common_den_finite_rat {ι : Type*} [Finite ι] (r : ι → ℚ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ i : ι, ∃ b : ℤ, (D : ℚ) * r i = (b : ℚ) := by
  classical
  cases nonempty_fintype ι
  have hs : ∀ s : Finset ι, ∃ D : ℕ, 1 ≤ D ∧ ∀ i ∈ s, ∃ b : ℤ, (D : ℚ) * r i = (b : ℚ) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨1, le_rfl, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
    | @insert a s _ ih =>
      obtain ⟨D, hD, hDs⟩ := ih
      refine ⟨D * (r a).den, Nat.mul_pos hD (r a).pos, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · refine ⟨(D : ℤ) * (r i).num, ?_⟩
        push_cast
        rw [mul_assoc, Rat.den_mul_eq_num]
      · obtain ⟨b, hb⟩ := hDs i his
        refine ⟨b * ((r a).den : ℤ), ?_⟩
        push_cast
        calc ((D : ℚ) * ((r a).den : ℚ)) * r i = ((D : ℚ) * r i) * ((r a).den : ℚ) := by ring
          _ = (b : ℚ) * ((r a).den : ℚ) := by rw [hb]
  obtain ⟨D, hD, hDs⟩ := hs Finset.univ
  exact ⟨D, hD, fun i ↦ hDs i (Finset.mem_univ i)⟩

private lemma eval_map_intCast {d : ℕ} {R : Type*} [CommRing R]
    (n : Fin d → ℤ) (f : MvPolynomial (Fin d) ℤ) :
    MvPolynomial.eval (fun i ↦ (n i : R)) (MvPolynomial.map (Int.castRingHom R) f) =
      ((MvPolynomial.eval n f : ℤ) : R) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X f i hf => simp [hf]

namespace PaperLib.Combinatorics

/-! ### 1. Jointly Intersective Polynomial Tuples -/

section JointlyIntersective

/-- A finite tuple `p : Fin ℓ → MvPolynomial (Fin d) ℤ` is *jointly intersective* if for every
positive modulus `m > 0`, there exists `n : Fin d → ℤ` such that `m ∣ eval n (p j)` for all
`j : Fin ℓ`. -/
@[expose] def IsJointlyIntersective {d ℓ : ℕ} (p : Fin ℓ → MvPolynomial (Fin d) ℤ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : Fin d → ℤ, ∀ j : Fin ℓ, (m : ℤ) ∣ MvPolynomial.eval n (p j)

/-- Definitional equality for `PaperLib.Combinatorics.IsJointlyIntersective`. -/
theorem isJointlyIntersective_def {d ℓ : ℕ} (p : Fin ℓ → MvPolynomial (Fin d) ℤ) :
    IsJointlyIntersective p =
      (∀ m : ℕ, 0 < m → ∃ n : Fin d → ℤ, ∀ j : Fin ℓ, (m : ℤ) ∣ MvPolynomial.eval n (p j)) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsJointlyIntersective`. -/
@[grind =]
theorem isJointlyIntersective_iff {d ℓ : ℕ} {p : Fin ℓ → MvPolynomial (Fin d) ℤ} :
    IsJointlyIntersective p ↔
      ∀ m : ℕ, 0 < m → ∃ n : Fin d → ℤ, ∀ j : Fin ℓ, (m : ℤ) ∣ MvPolynomial.eval n (p j) :=
  Iff.rfl

/-- Reindexing along any map `f : Fin ℓ' → Fin ℓ` preserves
`PaperLib.Combinatorics.IsJointlyIntersective`. -/
theorem IsJointlyIntersective.comp {d ℓ ℓ' : ℕ} {p : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hp : IsJointlyIntersective p) (f : Fin ℓ' → Fin ℓ) :
    IsJointlyIntersective (p ∘ f) :=
  fun m hm ↦ let ⟨n, hn⟩ := hp m hm; ⟨n, fun j ↦ hn (f j)⟩

/-- Range monotonicity for `PaperLib.Combinatorics.IsJointlyIntersective`: any tuple whose
polynomials lie in the range of a jointly intersective tuple is itself jointly intersective. -/
theorem IsJointlyIntersective.mono {d ℓ₁ ℓ₂ : ℕ} {p₁ : Fin ℓ₁ → MvPolynomial (Fin d) ℤ}
    {p₂ : Fin ℓ₂ → MvPolynomial (Fin d) ℤ} (hp : IsJointlyIntersective p₂)
    (hsub : Set.range p₁ ⊆ Set.range p₂) :
    IsJointlyIntersective p₁ := fun m hm ↦ by
  obtain ⟨n, hn⟩ := hp m hm
  refine ⟨n, fun j ↦ ?_⟩
  obtain ⟨k, hk⟩ := hsub ⟨j, rfl⟩
  exact hk ▸ hn k

/-- The empty polynomial tuple is jointly intersective. -/
theorem isJointlyIntersective_empty (d : ℕ) :
    IsJointlyIntersective (Fin.elim0 : Fin 0 → MvPolynomial (Fin d) ℤ) :=
  fun _ _ ↦ ⟨0, fun j ↦ j.elim0⟩

/-- The zero polynomial tuple is jointly intersective. -/
theorem isJointlyIntersective_zero (d ℓ : ℕ) :
    IsJointlyIntersective (0 : Fin ℓ → MvPolynomial (Fin d) ℤ) :=
  fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩

/-- Any polynomial tuple vanishing simultaneously at an integer point `u : Fin d → ℤ` is jointly
intersective. -/
theorem IsJointlyIntersective.of_eval_eq_zero {d ℓ : ℕ} {p : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (u : Fin d → ℤ) (hu : ∀ j : Fin ℓ, MvPolynomial.eval u (p j) = 0) :
    IsJointlyIntersective p :=
  fun _ _ ↦ ⟨u, fun j ↦ (hu j).symm ▸ dvd_zero _⟩

/-- Any polynomial tuple vanishing simultaneously at `0 : Fin d → ℤ` is jointly intersective. -/
theorem IsJointlyIntersective.of_eval_zero {d ℓ : ℕ} {p : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hu : ∀ j : Fin ℓ, MvPolynomial.eval 0 (p j) = 0) :
    IsJointlyIntersective p :=
  IsJointlyIntersective.of_eval_eq_zero 0 hu

/-- Subtracting constant terms `MvPolynomial.eval u (p j)` preserves $\mathbb{Q}$-linear
independence whenever `p` is jointly intersective. -/
theorem IsJointlyIntersective.linearIndependent_sub_eval {d ℓ : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp : IsJointlyIntersective p)
    (hind : LinearIndependent ℚ fun j : Fin ℓ ↦ MvPolynomial.map (Int.castRingHom ℚ) (p j))
    (u : Fin d → ℤ) :
    LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (p j - MvPolynomial.C (MvPolynomial.eval u (p j))) := by
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc
  let r : ℚ := ∑ j : Fin ℓ, c j * (MvPolynomial.eval u (p j) : ℚ)
  have hpoly :
      ∑ j : Fin ℓ, c j • MvPolynomial.map (Int.castRingHom ℚ) (p j) = MvPolynomial.C r := by
    have hsplit :
        (∑ j : Fin ℓ,
          c j • MvPolynomial.map (Int.castRingHom ℚ)
            (p j - MvPolynomial.C (MvPolynomial.eval u (p j)))) =
          (∑ j : Fin ℓ, c j • MvPolynomial.map (Int.castRingHom ℚ) (p j)) -
            MvPolynomial.C r := by
      simp_rw [map_sub, MvPolynomial.map_C, Int.coe_castRingHom, smul_sub, Finset.sum_sub_distrib,
        Algebra.smul_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul, ← map_sum]
      rfl
    rw [hc] at hsplit
    exact sub_eq_zero.mp hsplit.symm
  obtain ⟨D, hD, hDb⟩ := exists_common_den_finite_rat c
  choose b hb using hDb
  let a : ℤ := ∑ j : Fin ℓ, b j * MvPolynomial.eval u (p j)
  have hDr : (D : ℚ) * r = (a : ℚ) := by
    dsimp only [r, a]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, hb j]
  have hpoly_D :
      ∑ j : Fin ℓ, (b j : ℚ) • MvPolynomial.map (Int.castRingHom ℚ) (p j) =
        MvPolynomial.C (a : ℚ) := by
    have hmul := congrArg ((D : ℚ) • ·) hpoly
    simp_rw [Finset.smul_sum, smul_smul, hb] at hmul
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul, hDr] at hmul
    exact hmul
  have heval_eq : ∀ n : Fin d → ℤ, ∑ j : Fin ℓ, b j * MvPolynomial.eval n (p j) = a := by
    intro n
    have hval := congrArg (MvPolynomial.eval fun i ↦ (n i : ℚ)) hpoly_D
    simp only [map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, eval_map_intCast] at hval
    have hcast : ((∑ j : Fin ℓ, b j * MvPolynomial.eval n (p j) : ℤ) : ℚ) = (a : ℚ) := by
      push_cast; exact hval
    exact Int.cast_injective hcast
  have ha0 : a = 0 := by
    by_contra hanz
    let m : ℕ := a.natAbs + 1
    obtain ⟨n, hn⟩ := hp m (Nat.succ_pos _)
    have hdvd : (m : ℤ) ∣ a := by
      rw [← heval_eq n]
      exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hn j) _
    have hdvd_nat : m ∣ a.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd
    have hle : m ≤ a.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hanz) hdvd_nat
    omega
  have hr0 : r = 0 := by
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ha0, Int.cast_zero] at hDr
    exact (mul_eq_zero.mp hDr).resolve_left hD0
  rw [hr0, map_zero] at hpoly
  exact hind c hpoly

end JointlyIntersective

/-! ### 2. Discrete Leibniz Product Rule and Polynomial `VIP`-Degree Bounds -/

section VIPProduct

private def iteratedDiscreteDerivList {α H : Type*} [DecidableEq α] [AddCommGroup H] :
    List (Finset α) → (Finset α → H) → Finset α → H
  | [], φ => φ
  | b :: bs, φ => discreteDeriv b (iteratedDiscreteDerivList bs φ)

private lemma iteratedDiscreteDeriv_eq_list {α H : Type*} [DecidableEq α] [AddCommGroup H]
    {m : ℕ} (β : Fin m → Finset α) (φ : Finset α → H) (γ : Finset α) :
    iteratedDiscreteDeriv β φ γ = iteratedDiscreteDerivList (List.ofFn β) φ γ := by
  induction m generalizing γ with
  | zero => simp [iteratedDiscreteDerivList]
  | succ m ih =>
    rw [iteratedDiscreteDeriv_succ, List.ofFn_succ, iteratedDiscreteDerivList, discreteDeriv_apply,
      discreteDeriv_apply, ih, ih]
    rfl

private def leibnizTerms {α : Type*} [DecidableEq α] :
    List (Finset α) → List (List (Finset α) × List (Finset α) × Finset α)
  | [] => [([], [], ∅)]
  | b :: bs =>
    (leibnizTerms bs).map (fun (l₁, l₂, δ) ↦ (b :: l₁, l₂, δ)) ++
      (leibnizTerms bs).map (fun (l₁, l₂, δ) ↦ (l₁, b :: l₂, δ ∪ b))

private lemma leibnizTerms_eval {α R : Type*} [DecidableEq α] [CommRing R]
    (l : List (Finset α)) (φ₁ φ₂ : Finset α → R) (γ : Finset α) :
    iteratedDiscreteDerivList l (φ₁ * φ₂) γ =
      ((leibnizTerms l).map fun (l₁, l₂, δ) ↦
        iteratedDiscreteDerivList l₁ φ₁ (γ ∪ δ) * iteratedDiscreteDerivList l₂ φ₂ γ).sum := by
  induction l generalizing γ with
  | nil => simp [leibnizTerms, iteratedDiscreteDerivList]
  | cons b bs ih =>
    rw [iteratedDiscreteDerivList, discreteDeriv_apply, ih (γ ∪ b), ih γ, leibnizTerms,
      List.map_append, List.sum_append, List.map_map, List.map_map]
    clear ih
    induction leibnizTerms bs with
    | nil => simp
    | cons t ts ihts =>
      rcases t with ⟨l₁, l₂, δ⟩
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, iteratedDiscreteDerivList,
        discreteDeriv_apply] at ihts ⊢
      have hcomm : γ ∪ b ∪ δ = (γ ∪ δ) ∪ b := by ext x; simp [or_comm, or_left_comm]
      have hassoc : γ ∪ (δ ∪ b) = (γ ∪ δ) ∪ b := by ext x; simp [or_comm, or_left_comm]
      rw [hcomm, hassoc]
      have hstep :
          iteratedDiscreteDerivList l₁ φ₁ ((γ ∪ δ) ∪ b) * iteratedDiscreteDerivList l₂ φ₂ (γ ∪ b) -
            iteratedDiscreteDerivList l₁ φ₁ (γ ∪ δ) * iteratedDiscreteDerivList l₂ φ₂ γ =
          (iteratedDiscreteDerivList l₁ φ₁ ((γ ∪ δ) ∪ b) -
              iteratedDiscreteDerivList l₁ φ₁ (γ ∪ δ)) *
            iteratedDiscreteDerivList l₂ φ₂ γ +
          iteratedDiscreteDerivList l₁ φ₁ ((γ ∪ δ) ∪ b) *
            (iteratedDiscreteDerivList l₂ φ₂ (γ ∪ b) - iteratedDiscreteDerivList l₂ φ₂ γ) := by
        ring
      have hsplit :
          ∀ A₁ B₁ A₂ B₂ : R, (A₁ + B₁) - (A₂ + B₂) = (A₁ - A₂) + (B₁ - B₂) :=
        fun _ _ _ _ ↦ by ring
      rw [hsplit, ihts, hstep]
      ring

private lemma leibnizTerms_disjoint_union {α : Type*} [DecidableEq α] (b : Finset α)
    (bs : List (Finset α)) (hbs : ∀ a ∈ bs, Disjoint b a)
    {l₁ l₂ : List (Finset α)} {δ : Finset α} (hmem : (l₁, l₂, δ) ∈ leibnizTerms bs) :
    Disjoint δ b := by
  induction bs generalizing l₁ l₂ δ with
  | nil =>
    simp only [leibnizTerms, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, _, rfl⟩
    exact Finset.disjoint_empty_left b
  | cons b' bs' ih =>
    simp only [leibnizTerms, List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
    have hbs' : ∀ a ∈ bs', Disjoint b a := fun a ha ↦ hbs a (List.mem_cons_of_mem b' ha)
    have hbb' : Disjoint b b' := hbs b' List.mem_cons_self
    rcases hmem with ⟨⟨l₁', l₂', δ'⟩, hmem', _, _, rfl⟩ |
        ⟨⟨l₁', l₂', δ'⟩, hmem', _, _, rfl⟩
    · exact ih hbs' hmem'
    · exact Finset.disjoint_union_left.mpr ⟨ih hbs' hmem', hbb'.symm⟩

private lemma leibnizTerms_invariants {α : Type*} [DecidableEq α] (l : List (Finset α))
    (hl : l.Pairwise Disjoint) {l₁ l₂ : List (Finset α)} {δ : Finset α}
    (hmem : (l₁, l₂, δ) ∈ leibnizTerms l) :
    l₁.length + l₂.length = l.length ∧
      l₁.Pairwise Disjoint ∧ l₂.Pairwise Disjoint ∧
      (∀ x ∈ l₁, Disjoint δ x) ∧
      (∀ x ∈ l₁, x ∈ l) ∧ (∀ x ∈ l₂, x ∈ l) := by
  induction l generalizing l₁ l₂ δ with
  | nil =>
    simp only [leibnizTerms, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    simp
  | cons b bs ih =>
    rw [List.pairwise_cons] at hl
    rcases hl with ⟨hb_bs, hbs⟩
    simp only [leibnizTerms, List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨l₁', l₂', δ'⟩, hmem', rfl, rfl, rfl⟩ |
        ⟨⟨l₁', l₂', δ'⟩, hmem', rfl, rfl, rfl⟩
    · obtain ⟨hlen, hp1, hp2, hδ, hsub1, hsub2⟩ := ih hbs hmem'
      refine ⟨by simp; omega, List.pairwise_cons.mpr ⟨fun x hx ↦ hb_bs x (hsub1 x hx), hp1⟩, hp2,
        fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ List.mem_cons_of_mem b (hsub2 x hx)⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact leibnizTerms_disjoint_union x bs hb_bs hmem'
        · exact hδ x hx'
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem b (hsub1 x hx')
    · obtain ⟨hlen, hp1, hp2, hδ, hsub1, hsub2⟩ := ih hbs hmem'
      refine ⟨by simp; omega, hp1,
        List.pairwise_cons.mpr ⟨fun x hx ↦ hb_bs x (hsub2 x hx), hp2⟩,
        fun x hx ↦ Finset.disjoint_union_left.mpr ⟨hδ x hx, hb_bs x (hsub1 x hx)⟩,
        fun x hx ↦ List.mem_cons_of_mem b (hsub1 x hx), fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (hsub2 x hx')

private lemma isVIPPolynomial_iteratedDiscreteDerivList_eq_zero {α H : Type*} [DecidableEq α]
    [AddCommGroup H] {k : ℕ} {φ : Finset α → H} (hφ : IsVIPPolynomial k φ)
    {l : List (Finset α)} (hlen : k + 1 ≤ l.length) (hl : l.Pairwise Disjoint) {γ : Finset α}
    (hγ : ∀ x ∈ l, Disjoint γ x) :
    iteratedDiscreteDerivList l φ γ = 0 := by
  let m : ℕ := l.length - 1
  have hm : m + 1 = l.length := Nat.sub_add_cancel (by omega)
  let β : Fin (m + 1) → Finset α := fun i ↦ l[i.1]
  have hlen' : (List.ofFn β).length = l.length := by simp [hm]
  have hβ_list : List.ofFn β = l :=
    List.ext_getElem hlen' fun i h1 h2 ↦ by rw [List.getElem_ofFn]
  have hβ_disj : Pairwise (fun i j ↦ Disjoint (β i) (β j)) := by
    intro i j hij
    rw [List.pairwise_iff_getElem] at hl
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hl i.1 j.1 (by omega) (by omega) hlt
    · exact (hl j.1 i.1 (by omega) (by omega) hgt).symm
  have hφm : IsVIPPolynomial m φ := hφ.mono (by omega)
  rw [← hβ_list, ← iteratedDiscreteDeriv_eq_list]
  exact hφm β hβ_disj γ fun i ↦ hγ (β i) (List.getElem_mem _)

/-- Discrete Leibniz product rule for `VIP`-polynomials: if `φ₁, φ₂ : Finset α → R` into a
commutative ring `R` have `VIP`-degree at most `k₁` and `k₂`, then `φ₁ * φ₂` has `VIP`-degree at
most `k₁ + k₂`. -/
theorem IsVIPPolynomial.mul {α R : Type*} [DecidableEq α] [CommRing R] {k₁ k₂ : ℕ}
    {φ₁ φ₂ : Finset α → R} (h₁ : IsVIPPolynomial k₁ φ₁) (h₂ : IsVIPPolynomial k₂ φ₂) :
    IsVIPPolynomial (k₁ + k₂) (φ₁ * φ₂) := by
  intro β hβ γ hγ
  rw [iteratedDiscreteDeriv_eq_list, leibnizTerms_eval]
  have hl_disj : (List.ofFn β).Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact hβ (Fin.ne_of_val_ne (Nat.ne_of_lt hij))
  have hl_γ : ∀ x ∈ List.ofFn β, Disjoint γ x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hγ i
  refine List.sum_eq_zero fun r hr ↦ ?_
  obtain ⟨⟨l₁, l₂, δ⟩, hmem, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hlen, hp1, hp2, hδ, hsub1, hsub2⟩ := leibnizTerms_invariants _ hl_disj hmem
  have hlen_tot : l₁.length + l₂.length = k₁ + k₂ + 1 := by simpa using hlen
  rcases le_or_gt (k₁ + 1) l₁.length with h1 | h1
  · have hz := isVIPPolynomial_iteratedDiscreteDerivList_eq_zero h₁ h1 hp1 fun x hx ↦
      Finset.disjoint_union_left.mpr ⟨hl_γ x (hsub1 x hx), hδ x hx⟩
    simp [hz]
  · have h2 : k₂ + 1 ≤ l₂.length := by omega
    have hz := isVIPPolynomial_iteratedDiscreteDerivList_eq_zero h₂ h2 hp2 fun x hx ↦
      hl_γ x (hsub2 x hx)
    simp [hz]

/-- Natural-number powers of a `VIP`-polynomial of degree at most `k` have `VIP`-degree at most
`e * k`. -/
theorem IsVIPPolynomial.pow {α R : Type*} [DecidableEq α] [CommRing R] {k : ℕ}
    {φ : Finset α → R} (hφ : IsVIPPolynomial k φ) (e : ℕ) :
    IsVIPPolynomial (e * k) (fun s ↦ φ s ^ e) := by
  induction e with
  | zero =>
    simpa only [Nat.zero_mul, pow_zero] using isVIPPolynomial_const (H := R) 0 1
  | succ e ih =>
    have hmul : (fun s ↦ φ s ^ (e + 1)) = (fun s ↦ φ s ^ e) * φ := by
      ext s; simp [pow_succ]
    rw [hmul, Nat.succ_mul]
    exact ih.mul hφ

/-- Finite products of `VIP`-polynomials over a `Finset` have `VIP`-degree at most the sum of
the component degree bounds. -/
theorem IsVIPPolynomial.prod {α R ι : Type*} [DecidableEq α] [CommRing R] (s : Finset ι)
    {k : ι → ℕ} {φ : ι → Finset α → R} (hφ : ∀ i ∈ s, IsVIPPolynomial (k i) (φ i)) :
    IsVIPPolynomial (∑ i ∈ s, k i) (fun a ↦ ∏ i ∈ s, φ i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Finset.prod_empty] using isVIPPolynomial_const (H := R) 0 1
  | @insert i s hi ih =>
    have htail := ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have hhead := hφ i (Finset.mem_insert_self i s)
    have hmul : (fun a ↦ ∏ j ∈ insert i s, φ j a) = φ i * fun a ↦ ∏ j ∈ s, φ j a := by
      ext a; simp [Finset.prod_insert hi]
    rw [Finset.sum_insert hi, hmul]
    exact hhead.mul htail

/-- Composition of any `VIP`-polynomial `φ : Finset α → σ → R` of degree at most `k` with a
multivariate polynomial `p : MvPolynomial σ R` yields a `VIP`-polynomial of degree at most
`p.totalDegree * k`. -/
theorem IsVIPPolynomial.mvPolynomial_comp {α σ R : Type*} [DecidableEq α] [CommRing R] {k : ℕ}
    (p : MvPolynomial σ R) {φ : Finset α → σ → R} (hφ : IsVIPPolynomial k φ) :
    IsVIPPolynomial (p.totalDegree * k) (fun s ↦ MvPolynomial.eval (φ s) p) := by
  have heval : (fun s : Finset α ↦ MvPolynomial.eval (φ s) p) =
      ∑ m ∈ p.support, fun s : Finset α ↦ p.coeff m • ∏ i ∈ m.support, φ s i ^ m i := by
    ext s
    rw [Finset.sum_apply, MvPolynomial.eval_eq]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [smul_eq_mul]
  rw [heval]
  refine isVIPPolynomial_sum p.support _ fun m hm ↦ ?_
  have hdeg : (∑ i ∈ m.support, m i * k) ≤ p.totalDegree * k := by
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right k (MvPolynomial.le_totalDegree hm)
  refine (IsVIPPolynomial.smul (p.coeff m) ?_).mono hdeg
  exact IsVIPPolynomial.prod m.support fun i _ ↦
    ((isVIPPolynomial_pi_iff.mp hφ) i).pow (m i)

end VIPProduct

end PaperLib.Combinatorics

/-! ### 3. Bergelson--Leibman Polynomial Diophantine Recurrence on `VIP_0*` Sets -/

namespace PaperLib.Set

open _root_.Set

section DiophantineRecurrence

private def paramWordUnitOneEquiv (N : ℕ) :
    _root_.Combinatorics.ParamWord Unit 1 N ≃ {α : Finset (Fin N) // α.Nonempty} where
  toFun w := ⟨Finset.univ.filter fun i : Fin N ↦ w.idxFun i = Sum.inr 0,
    let ⟨i, hi⟩ := w.surj 0; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  invFun α :=
    { idxFun := fun i ↦ if i ∈ α.1 then Sum.inr 0 else Sum.inl ()
      surj := fun j ↦ let ⟨i, hi⟩ := α.2; ⟨i, by rw [Fin.eq_zero j]; simp [hi]⟩
      asc := fun {_ _ _} hj _ ↦ absurd hj (by omega) }
  left_inv w := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases w.idxFun i with ⟨⟩ | j
    · simp
    · simp [Fin.eq_zero j]
  right_inv α := by ext i; simp

private lemma paramWord_disjoint_blocks {r₀ N : ℕ}
    (v : _root_.Combinatorics.ParamWord Unit r₀ N) :
    let B : Fin r₀ → Finset (Fin N) := fun j ↦ Finset.univ.filter fun i ↦ v.idxFun i = Sum.inr j
    (∀ j : Fin r₀, (B j).Nonempty) ∧ Pairwise (fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂)) ∧
      ∀ s : Finset (Fin r₀), ∀ hs : s.Nonempty,
        (paramWordUnitOneEquiv N (v.comp ((paramWordUnitOneEquiv r₀).symm ⟨s, hs⟩))).1 =
          s.biUnion B := by
  intro B
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨i, hi⟩ := v.surj j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  · exact hne (Sum.inr.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  · ext i
    simp only [paramWordUnitOneEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Finset.mem_filter,
      Finset.mem_univ, true_and, _root_.Combinatorics.ParamWord.comp_idxFun, Finset.mem_biUnion, B]
    rcases v.idxFun i with ⟨⟩ | j
    · simp
    · simp only [Sum.elim_inr, Sum.inr.injEq]
      split_ifs with hjs
      · exact ⟨fun _ ↦ ⟨j, hjs, rfl⟩, fun _ ↦ rfl⟩
      · exact ⟨fun h0 ↦ absurd h0 (by simp), fun ⟨j', hj', heq⟩ ↦ absurd (heq ▸ hj') hjs⟩

private lemma exists_highDim_blocks_fin (N r₀ : ℕ) (hN : 0 < N) (hr₀ : 0 < r₀) :
    ∃ R : ℕ, 0 < R ∧ ∀ col : Finset (Fin R) → Fin N,
      ∃ (c : Fin N) (B : Fin r₀ → Finset (Fin R)),
        (∀ j : Fin r₀, (B j).Nonempty) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂)) ∧
        ∀ I : Finset (Fin r₀), I.Nonempty → col (I.biUnion B) = c := by
  obtain ⟨R, hR⟩ := _root_.Combinatorics.ParamWord.exists_mono_in_high_dimension_fin Unit hN 1 r₀
  have hR_pos : 0 < R := by
    by_contra h0
    have hR0 : R = 0 := Nat.eq_zero_of_not_pos h0
    subst hR0
    obtain ⟨v, _⟩ := hR fun _ ↦ ⟨0, hN⟩
    obtain ⟨i, _⟩ := v.surj ⟨0, hr₀⟩
    exact Fin.elim0 i
  refine ⟨R, hR_pos, fun col ↦ ?_⟩
  obtain ⟨v, hv⟩ := hR fun w ↦ col (paramWordUnitOneEquiv R w).1
  rw [_root_.Combinatorics.ParamWord.isMono_iff] at hv
  obtain ⟨c, hv⟩ := hv
  let B : Fin r₀ → Finset (Fin R) := fun j ↦ Finset.univ.filter fun i ↦ v.idxFun i = Sum.inr j
  obtain ⟨hB_ne, hB_disj, hB_comp⟩ := paramWord_disjoint_blocks v
  refine ⟨c, B, hB_ne, hB_disj, fun I hI ↦ ?_⟩
  have heq := congrArg col (hB_comp I hI)
  exact heq.symm.trans (hv ((paramWordUnitOneEquiv r₀).symm ⟨I, hI⟩))

/-- **Bergelson--Leibman Polynomial Diophantine Recurrence Theorem**: for every $d \in \mathbb{N}$,
every real multivariate polynomial $p \in \mathbb{R}[X_0, \dots, X_{d-1}]$ satisfying $p(0) = 0$,
and every $\varepsilon > 0$, the recurrence set $\{n \in \mathbb{Z}^d : \|p(n)\| < \varepsilon\}$ is
a $\mathrm{VIP}_0^*$-set. Proved under standard Lean axioms via the discrete Leibniz product rule
and the Graham--Rothschild theorem. -/
theorem bergelsonLeibman_vip0Star_distInt_lt {d : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp0 : MvPolynomial.eval 0 p = 0) {ε : ℝ} (hε : 0 < ε) :
    IsVIP0Star {n : Fin d → ℤ | Real.distInt (MvPolynomial.eval (fun i ↦ (n i : ℝ)) p) < ε} := by
  intro k
  let K : ℕ := p.totalDegree * k
  let N : ℕ := Nat.ceil ((2 ^ (K + 1) : ℝ) / ε) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_lt : (2 ^ (K + 1) : ℝ) / (N : ℝ) < ε := by
    have hceil : (2 ^ (K + 1) : ℝ) / ε < (N : ℝ) := by
      have h1 : (2 ^ (K + 1) : ℝ) / ε ≤ (Nat.ceil ((2 ^ (K + 1) : ℝ) / ε) : ℝ) :=
        Nat.le_ceil _
      have h2 : (N : ℝ) = (Nat.ceil ((2 ^ (K + 1) : ℝ) / ε) : ℝ) + 1 := by push_cast [N]; ring
      linarith
    exact (div_lt_iff₀ hN_real).mpr ((div_lt_iff₀ hε).mp hceil |>.trans_eq (mul_comm _ _))
  obtain ⟨R, hR_pos, hGR⟩ := exists_highDim_blocks_fin N (K + 1) hN_pos (Nat.succ_pos K)
  refine ⟨R, hR_pos, fun D ⟨φ, hpoly, h0, hsub⟩ ↦ ?_⟩
  let ψ : Finset (Fin R) → ℝ := fun s ↦ MvPolynomial.eval (fun i ↦ (φ s i : ℝ)) p
  have hψ0 : ψ ∅ = 0 := by
    dsimp only [ψ]
    rw [h0]
    have hzero : (fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by ext; simp
    rw [hzero, hp0]
  have hψ_poly : PaperLib.Combinatorics.IsVIPPoly K R ψ := by
    rw [PaperLib.Combinatorics.isVIPPoly_iff_isVIPPolynomial] at hpoly ⊢
    have hφR : PaperLib.Combinatorics.IsVIPPolynomial k (fun s i ↦ (φ s i : ℝ)) := by
      rw [PaperLib.Combinatorics.isVIPPolynomial_pi_iff] at hpoly ⊢
      exact fun i ↦ (hpoly i).map (Int.castRingHom ℝ).toAddMonoidHom
    exact PaperLib.Combinatorics.IsVIPPolynomial.mvPolynomial_comp p hφR
  let col : Finset (Fin R) → Fin N := fun s ↦
    ⟨min (Nat.floor ((N : ℝ) * Int.fract (ψ s))) (N - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN_pos Nat.one_pos)⟩
  obtain ⟨c₀, B, hB_ne, hB_disj, hcol⟩ := hGR col
  let S_ne : Finset (Finset (Fin (K + 1))) := Finset.univ.filter Finset.Nonempty
  have h0_mem_S_ne : ({0} : Finset (Fin (K + 1))) ∈ S_ne :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty 0⟩
  have hS_ne_nonempty : S_ne.Nonempty := ⟨{0}, h0_mem_S_ne⟩
  have hS_ne_card : S_ne.card + 1 = 2 ^ (K + 1) := by
    have hpart :
        (Finset.univ : Finset (Finset (Fin (K + 1)))) = insert ∅ S_ne := by
      ext I; by_cases hI : I = ∅ <;> simp [S_ne, hI, Finset.nonempty_iff_ne_empty]
    have hnot : (∅ : Finset (Fin (K + 1))) ∉ S_ne := by simp [S_ne]
    have hc := congrArg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      Finset.card_insert_of_notMem hnot] at hc
    omega
  have hsum_zero :
      ∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card) * ψ (I.biUnion B) = 0 := by
    rw [PaperLib.Combinatorics.isVIPPoly_iff_isVIPPolynomial,
      PaperLib.Combinatorics.isVIPPolynomial_iff_sum_empty] at hψ_poly
    have htot := hψ_poly B hB_ne hB_disj
    have hpart :
        (Finset.univ : Finset (Finset (Fin (K + 1)))) = insert ∅ S_ne := by
      ext I; by_cases hI : I = ∅ <;> simp [S_ne, hI, Finset.nonempty_iff_ne_empty]
    have hnot : (∅ : Finset (Fin (K + 1))) ∉ S_ne := by simp [S_ne]
    rw [hpart, Finset.sum_insert hnot, Finset.biUnion_empty, hψ0, smul_zero, zero_add] at htot
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using htot
  let x₀ : ℝ := (c₀.1 : ℝ) / (N : ℝ)
  let m : Finset (Fin (K + 1)) → ℤ := fun I ↦ Int.floor (ψ (I.biUnion B))
  let η : Finset (Fin (K + 1)) → ℝ := fun I ↦ Int.fract (ψ (I.biUnion B)) - x₀
  have hI_bounds : ∀ I ∈ S_ne,
      ψ (I.biUnion B) = (m I : ℝ) + x₀ + η I ∧ 0 ≤ η I ∧ η I < 1 / (N : ℝ) := by
    intro I hI
    have hIne : I.Nonempty := (Finset.mem_filter.mp hI).2
    have hcolI : (col (I.biUnion B)).1 = c₀.1 := congrArg Fin.val (hcol I hIne)
    have hfloor_lt : Nat.floor ((N : ℝ) * Int.fract (ψ (I.biUnion B))) ≤ N - 1 := by
      have hlt : (N : ℝ) * Int.fract (ψ (I.biUnion B)) < (N : ℝ) := by
        calc (N : ℝ) * Int.fract (ψ (I.biUnion B)) < (N : ℝ) * 1 :=
              mul_lt_mul_of_pos_left (Int.fract_lt_one _) hN_real
          _ = (N : ℝ) := mul_one _
      have hnat_lt : Nat.floor ((N : ℝ) * Int.fract (ψ (I.biUnion B))) < N :=
        (Nat.floor_lt (mul_nonneg hN_real.le (Int.fract_nonneg _))).mpr hlt
      omega
    have hfloor_eq : Nat.floor ((N : ℝ) * Int.fract (ψ (I.biUnion B))) = c₀.1 := by
      simpa only [col, min_eq_left hfloor_lt] using hcolI
    have hc_le : (c₀.1 : ℝ) ≤ (N : ℝ) * Int.fract (ψ (I.biUnion B)) := by
      rw [← hfloor_eq]
      exact Nat.floor_le (mul_nonneg hN_real.le (Int.fract_nonneg _))
    have hlt_c : (N : ℝ) * Int.fract (ψ (I.biUnion B)) < (c₀.1 : ℝ) + 1 := by
      rw [← hfloor_eq]
      exact Nat.lt_floor_add_one _
    have hη_ge : 0 ≤ η I := by
      dsimp only [η, x₀]
      have : (c₀.1 : ℝ) / (N : ℝ) ≤ Int.fract (ψ (I.biUnion B)) :=
        (div_le_iff₀ hN_real).mpr (hc_le.trans_eq (mul_comm _ _))
      linarith
    have hη_lt : η I < 1 / (N : ℝ) := by
      dsimp only [η, x₀]
      have : Int.fract (ψ (I.biUnion B)) < ((c₀.1 : ℝ) + 1) / (N : ℝ) :=
        (lt_div_iff₀ hN_real).mpr (by linarith)
      have hadd : ((c₀.1 : ℝ) + 1) / (N : ℝ) = (c₀.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
      linarith
    have hdecomp : ψ (I.biUnion B) = (m I : ℝ) + x₀ + η I := by
      have hf := Int.floor_add_fract (ψ (I.biUnion B))
      dsimp only [m, η, x₀]
      linarith
    exact ⟨hdecomp, hη_ge, hη_lt⟩
  have hpow_sum :
      (∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card)) = -((-1 : ℝ) ^ (K + 1)) := by
    have hne_univ : (∅ : Finset (Fin (K + 1))) ≠ Finset.univ := fun h ↦
      Finset.notMem_empty 0 (h.symm ▸ Finset.mem_univ 0)
    have htot :=
      PaperLib.Combinatorics.sum_filter_subset_neg_one_pow (U := (∅ : Finset (Fin (K + 1))))
        hne_univ
    have hfilt : Finset.univ.filter (fun I : Finset (Fin (K + 1)) ↦ ∅ ⊆ I) = Finset.univ := by
      ext I; simp
    rw [hfilt] at htot
    have hcast := congrArg (fun z : ℤ ↦ (z : ℝ)) htot
    have hpart :
        (Finset.univ : Finset (Finset (Fin (K + 1)))) = insert ∅ S_ne := by
      ext I; by_cases hI : I = ∅ <;> simp [S_ne, hI, Finset.nonempty_iff_ne_empty]
    have hnot : (∅ : Finset (Fin (K + 1))) ∉ S_ne := by simp [S_ne]
    conv_lhs at hcast => rw [hpart]
    rw [Finset.sum_insert hnot, Finset.card_empty, pow_zero, Int.cast_add, Int.cast_one,
      Int.cast_sum, Int.cast_zero] at hcast
    have hsum_neg : (∑ I ∈ S_ne, (-1 : ℝ) ^ I.card) = -1 := by
      have h1 : (1 : ℝ) + ∑ I ∈ S_ne, (-1 : ℝ) ^ I.card = 0 := by
        simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using hcast
      linarith
    calc ∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card)
      _ = (-1 : ℝ) ^ (K + 1) * ∑ I ∈ S_ne, (-1 : ℝ) ^ I.card := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ ↦ pow_add _ _ _
      _ = (-1 : ℝ) ^ (K + 1) * (-1 : ℝ) := by rw [hsum_neg]
      _ = -((-1 : ℝ) ^ (K + 1)) := by ring
  let M₁ : ℤ := ∑ I ∈ S_ne, (-1 : ℤ) ^ (K + 1 + I.card) * m I
  let M₂ : ℤ := (-1 : ℤ) ^ (K + 1) * M₁
  have hsum_split :
      (M₁ : ℝ) + (-((-1 : ℝ) ^ (K + 1))) * x₀ +
        ∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card) * η I = 0 := by
    have hcongr :
        ∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card) * ψ (I.biUnion B) =
          ∑ I ∈ S_ne, ((-1 : ℝ) ^ (K + 1 + I.card) * (m I : ℝ) +
            (-1 : ℝ) ^ (K + 1 + I.card) * x₀ +
            (-1 : ℝ) ^ (K + 1 + I.card) * η I) :=
      Finset.sum_congr rfl fun I hI ↦ by
        rw [(hI_bounds I hI).1]; ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hpow_sum]
      at hsum_zero
    have hM₁ : (M₁ : ℝ) = ∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card) * (m I : ℝ) := by
      dsimp only [M₁]; push_cast; rfl
    linarith
  have hx₀_eq :
      x₀ - (M₂ : ℝ) = (-1 : ℝ) ^ (K + 1) * ∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card) * η I := by
    have hmul := congrArg ((-((-1 : ℝ) ^ (K + 1))) * ·) hsum_split
    have hsq : (-((-1 : ℝ) ^ (K + 1))) ^ 2 = (1 : ℝ) := by
      rw [neg_sq, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hM₂ : (M₂ : ℝ) = (-1 : ℝ) ^ (K + 1) * (M₁ : ℝ) := by
      dsimp only [M₂]; push_cast; rfl
    have hx_lhs :
        (-((-1 : ℝ) ^ (K + 1))) * ((M₁ : ℝ) + (-((-1 : ℝ) ^ (K + 1))) * x₀ +
          ∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card) * η I) =
        x₀ - (M₂ : ℝ) - (-1 : ℝ) ^ (K + 1) * ∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card) * η I := by
      calc _ = ((-((-1 : ℝ) ^ (K + 1))) ^ 2) * x₀ - ((-1 : ℝ) ^ (K + 1) * (M₁ : ℝ)) -
            (-1 : ℝ) ^ (K + 1) * ∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card) * η I := by ring
        _ = x₀ - (M₂ : ℝ) - (-1 : ℝ) ^ (K + 1) * ∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card) * η I := by
          rw [hsq, one_mul, hM₂]
    rw [hx_lhs, mul_zero] at hmul
    linarith
  have hx₀_abs : |x₀ - (M₂ : ℝ)| < (S_ne.card : ℝ) / (N : ℝ) := by
    rw [hx₀_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |∑ I ∈ S_ne, (-1 : ℝ) ^ (K + 1 + I.card) * η I|
      _ ≤ ∑ I ∈ S_ne, |(-1 : ℝ) ^ (K + 1 + I.card) * η I| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ I ∈ S_ne, η I := Finset.sum_congr rfl fun I hI ↦ by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (hI_bounds I hI).2.1]
      _ < ∑ _I ∈ S_ne, (1 / (N : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hS_ne_nonempty fun I hI ↦ (hI_bounds I hI).2.2
      _ = (S_ne.card : ℝ) / (N : ℝ) := by simp [div_eq_mul_inv]
  have hB0_eq : ({0} : Finset (Fin (K + 1))).biUnion B = B 0 := by simp
  have hB0_bounds := hI_bounds {0} h0_mem_S_ne
  rw [hB0_eq] at hB0_bounds
  have hdist : Real.distInt (ψ (B 0)) < ε := by
    have hle := Real.distInt_le_abs_sub_int (ψ (B 0)) (m {0} + M₂)
    have hdiff : ψ (B 0) - ((m {0} + M₂ : ℤ) : ℝ) = (x₀ - (M₂ : ℝ)) + η {0} := by
      push_cast
      linarith [hB0_bounds.1]
    have hsum_card : (S_ne.card : ℝ) / (N : ℝ) + 1 / (N : ℝ) = (2 ^ (K + 1) : ℝ) / (N : ℝ) := by
      have hcast : (S_ne.card : ℝ) + 1 = (2 ^ (K + 1) : ℝ) := by exact_mod_cast hS_ne_card
      rw [← add_div, hcast]
    calc Real.distInt (ψ (B 0))
      _ ≤ |ψ (B 0) - ((m {0} + M₂ : ℤ) : ℝ)| := hle
      _ = |(x₀ - (M₂ : ℝ)) + η {0}| := by rw [hdiff]
      _ ≤ |x₀ - (M₂ : ℝ)| + |η {0}| := abs_add_le _ _
      _ = |x₀ - (M₂ : ℝ)| + η {0} := by rw [abs_of_nonneg hB0_bounds.2.1]
      _ < (S_ne.card : ℝ) / (N : ℝ) + 1 / (N : ℝ) := add_lt_add hx₀_abs hB0_bounds.2.2
      _ = (2 ^ (K + 1) : ℝ) / (N : ℝ) := hsum_card
      _ < ε := hN_lt
  exact ⟨φ (B 0), hdist, hsub ⟨B 0, hB_ne 0, rfl⟩⟩

/-- Scaled integer-polynomial Diophantine recurrence: for every `p : MvPolynomial (Fin d) ℤ`
with `MvPolynomial.eval 0 p = 0`, every real `α : ℝ`, and every `ε > 0`,
`{n : Fin d → ℤ | Real.distInt ((MvPolynomial.eval n p : ℝ) * α) < ε}` is a `VIP_0*`-set. -/
theorem isVIP0Star_distInt_mvPolynomial_mul {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp0 : MvPolynomial.eval 0 p = 0) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsVIP0Star {n : Fin d → ℤ | Real.distInt ((MvPolynomial.eval n p : ℝ) * α) < ε} := by
  let pR : MvPolynomial (Fin d) ℝ := MvPolynomial.C α * MvPolynomial.map (Int.castRingHom ℝ) p
  have hpR0 : MvPolynomial.eval 0 pR = 0 := by
    have hzero : (0 : Fin d → ℝ) = fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ) := by ext; simp
    simp only [pR, MvPolynomial.eval_mul, MvPolynomial.eval_C, hzero, eval_map_intCast, hp0,
      Int.cast_zero, mul_zero]
  have hev : ∀ n : Fin d → ℤ,
      MvPolynomial.eval (fun i ↦ (n i : ℝ)) pR = (MvPolynomial.eval n p : ℝ) * α := by
    intro n
    simp only [pR, MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_map_intCast, mul_comm]
  simpa only [hev] using bergelsonLeibman_vip0Star_distInt_lt hpR0 hε

/-- Simultaneous integer-polynomial Diophantine recurrence with zero constant terms: for every
finite family `p : Fin ℓ → MvPolynomial (Fin d) ℤ` with `∀ j, MvPolynomial.eval 0 (p j) = 0`,
every `α : Fin t → ℝ`, and every `ε > 0`, the joint nearest-integer intersection is a `VIP_0*`-set.
-/
theorem isVIP0Star_biInter_distInt_mvPolynomial_mul {d ℓ t : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp0 : ∀ j : Fin ℓ, MvPolynomial.eval 0 (p j) = 0)
    (α : Fin t → ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsVIP0Star (⋂ j : Fin ℓ, ⋂ s : Fin t,
      {n : Fin d → ℤ | Real.distInt ((MvPolynomial.eval n (p j) : ℝ) * α s) < ε}) := by
  have hfin := IsVIP0Star.biInter_finset (H := Fin d → ℤ)
    (I := (Finset.univ : Finset (Fin ℓ × Fin t)))
    (F := fun k ↦ {n : Fin d → ℤ | Real.distInt ((MvPolynomial.eval n (p k.1) : ℝ) * α k.2) < ε})
    isVIP0Star_univ fun k _ ↦ isVIP0Star_distInt_mvPolynomial_mul (hp0 k.1) (α k.2) hε
  have heq :
      (_root_.Set.univ ∩ ⋂ k ∈ (Finset.univ : Finset (Fin ℓ × Fin t)),
        {n : Fin d → ℤ | Real.distInt ((MvPolynomial.eval n (p k.1) : ℝ) * α k.2) < ε}) =
      ⋂ j : Fin ℓ, ⋂ s : Fin t,
        {n : Fin d → ℤ | Real.distInt ((MvPolynomial.eval n (p j) : ℝ) * α s) < ε} := by
    ext n
    simp only [_root_.Set.mem_inter_iff, _root_.Set.mem_univ, true_and, _root_.Set.mem_iInter,
      Finset.mem_univ, forall_true_left, _root_.Set.mem_ofPred_eq, Prod.forall]
  rwa [← heq]

private noncomputable def affineSubst {d : ℕ} (a : Fin d → ℤ) (m : ℤ) :
    MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Fin d) ℤ :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.C (a i) + MvPolynomial.C m * MvPolynomial.X i)

private lemma eval_affineSubst {d : ℕ} (a : Fin d → ℤ) (m : ℤ) (n : Fin d → ℤ)
    (f : MvPolynomial (Fin d) ℤ) :
    MvPolynomial.eval n (affineSubst a m f) = MvPolynomial.eval (fun i ↦ a i + m * n i) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [affineSubst]
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X f i hf =>
    rw [map_mul, MvPolynomial.eval_mul, hf]
    simp [affineSubst]

private lemma eval_modEq_of_modEq {d : ℕ} (m : ℤ) {x y : Fin d → ℤ}
    (hxy : ∀ i : Fin d, x i ≡ y i [ZMOD m]) (f : MvPolynomial (Fin d) ℤ) :
    MvPolynomial.eval x f ≡ MvPolynomial.eval y f [ZMOD m] := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ h₁ h₂ =>
    rw [MvPolynomial.eval_add, MvPolynomial.eval_add]
    exact h₁.add h₂
  | mul_X f i hf =>
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    exact hf.mul (hxy i)

private lemma dvd_eval_affineSubst {d : ℕ} {a : Fin d → ℤ} {m : ℤ} {f : MvPolynomial (Fin d) ℤ}
    (hf : m ∣ MvPolynomial.eval a f) (n : Fin d → ℤ) :
    m ∣ MvPolynomial.eval n (affineSubst a m f) := by
  rw [eval_affineSubst]
  have hmod : MvPolynomial.eval (fun i ↦ a i + m * n i) f ≡ MvPolynomial.eval a f [ZMOD m] :=
    eval_modEq_of_modEq m (fun i ↦ by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(n i), ?_⟩
      ring) f
  simpa using dvd_sub hf (Int.modEq_iff_dvd.mp hmod)

private noncomputable def affineSubstQ {d : ℕ} (a : Fin d → ℚ) (m : ℚ) :
    MvPolynomial (Fin d) ℚ →ₐ[ℚ] MvPolynomial (Fin d) ℚ :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.C (a i) + MvPolynomial.C m * MvPolynomial.X i)

private lemma affineSubstQ_C {d : ℕ} (a : Fin d → ℚ) (m c : ℚ) :
    affineSubstQ a m (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [affineSubstQ]

private lemma affineSubstQ_X {d : ℕ} (a : Fin d → ℚ) (m : ℚ) (i : Fin d) :
    affineSubstQ a m (MvPolynomial.X i) =
      MvPolynomial.C (a i) + MvPolynomial.C m * MvPolynomial.X i := by
  simp [affineSubstQ]

private lemma affineSubstQ_injective {d : ℕ} (a : Fin d → ℚ) {m : ℚ} (hm : m ≠ 0) :
    Function.Injective (affineSubstQ a m) := by
  let inv : MvPolynomial (Fin d) ℚ →ₐ[ℚ] MvPolynomial (Fin d) ℚ :=
    affineSubstQ (fun i ↦ -(m⁻¹ * a i)) m⁻¹
  have hleft : inv.comp (affineSubstQ a m) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, affineSubstQ_X, map_add, map_mul]
    dsimp only [inv]
    rw [affineSubstQ_C, affineSubstQ_C, affineSubstQ_X]
    have hconst :
        (MvPolynomial.C (a i) + MvPolynomial.C m * MvPolynomial.C (-(m⁻¹ * a i)) :
          MvPolynomial (Fin d) ℚ) = 0 := by
      rw [← map_mul, ← map_add]
      have h0 : a i + m * (-(m⁻¹ * a i)) = 0 := by field_simp [hm]; ring
      rw [h0, map_zero]
    have hunit :
        (MvPolynomial.C m * MvPolynomial.C m⁻¹ : MvPolynomial (Fin d) ℚ) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hm, map_one]
    rw [mul_add, ← mul_assoc, hunit, one_mul, ← add_assoc, hconst, zero_add]
  intro x y hxy
  have h1 := congrArg inv hxy
  have hx : inv (affineSubstQ a m x) = x := AlgHom.congr_fun hleft x
  have hy : inv (affineSubstQ a m y) = y := AlgHom.congr_fun hleft y
  rw [hx, hy] at h1
  exact h1

private lemma map_affineSubst {d : ℕ} (a : Fin d → ℤ) (m : ℤ) (f : MvPolynomial (Fin d) ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (affineSubst a m f) =
      affineSubstQ (fun i ↦ (a i : ℚ)) (m : ℚ) (MvPolynomial.map (Int.castRingHom ℚ) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [affineSubst, affineSubstQ]
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf]
    simp [affineSubst, affineSubstQ]

private lemma distInt_intCast_mul_le (m : ℤ) (x : ℝ) :
    Real.distInt ((m : ℝ) * x) ≤ |(m : ℝ)| * Real.distInt x := by
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq x
  refine (Real.distInt_le_abs_sub_int ((m : ℝ) * x) (m * k)).trans_eq ?_
  push_cast; rw [← mul_sub, abs_mul, ← hk]

private lemma distInt_sum_intCast_mul_le {ι : Type*} (s : Finset ι) (c : ι → ℤ) (x : ι → ℝ) :
    Real.distInt (∑ i ∈ s, (c i : ℝ) * x i) ≤ ∑ i ∈ s, |(c i : ℝ)| * Real.distInt (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.distInt_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.distInt_add_le _ _).trans
      (add_le_add (distInt_intCast_mul_le (c i) (x i)) ih)

/-- **Shifted Simultaneous Polynomial Diophantine Recurrence for Jointly Intersective Tuples**:
for arbitrary $d, \ell, t \in \mathbb{N}$, any jointly intersective tuple
$p : \mathrm{Fin}\,\ell \to \mathbb{Z}[X_0, \dots, X_{d-1}]$, any $\alpha : \mathrm{Fin}\,t \to
\mathbb{R}$, and any $\varepsilon > 0$, there exists a shift $u \in \mathbb{Z}^d$ such that the
shifted recurrence set $(-u) + \bigcap_{j,s} \{n \in \mathbb{Z}^d : \|p_j(n) \alpha_s\| <
\varepsilon\}$ is a $\mathrm{VIP}_0^*$-set. -/
theorem exists_vadd_isVIP0Star_biInter_distInt_mvPolynomial {d ℓ t : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp : PaperLib.Combinatorics.IsJointlyIntersective p)
    (α : Fin t → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Fin d → ℤ,
      IsVIP0Star ((-u) +ᵥ ⋂ j : Fin ℓ, ⋂ s : Fin t,
        {n : Fin d → ℤ | Real.distInt ((MvPolynomial.eval n (p j) : ℝ) * α s) < ε}) := by
  classical
  let pℚ : Fin ℓ → MvPolynomial (Fin d) ℚ := fun j ↦ MvPolynomial.map (Int.castRingHom ℚ) (p j)
  obtain ⟨κ, a₀, ha₀_inj, hspan, hli⟩ := exists_linearIndependent' ℚ pℚ
  have hfinκ : Finite κ := Finite.of_injective a₀ ha₀_inj
  let ftκ : Fintype κ := Fintype.ofFinite κ
  let ℓ' : ℕ := Fintype.card κ
  let e : Fin ℓ' ≃ κ := (Fintype.equivFin κ).symm
  let idx : Fin ℓ' → Fin ℓ := a₀ ∘ e
  let p_sub : Fin ℓ' → MvPolynomial (Fin d) ℤ := p ∘ idx
  have hp_sub : PaperLib.Combinatorics.IsJointlyIntersective p_sub := hp.comp idx
  have hli_sub :
      LinearIndependent ℚ (fun k : Fin ℓ' ↦ MvPolynomial.map (Int.castRingHom ℚ) (p_sub k)) := by
    change LinearIndependent ℚ ((pℚ ∘ a₀) ∘ e)
    exact hli.comp e e.injective
  have hrange_eq : _root_.Set.range (pℚ ∘ idx) = _root_.Set.range (pℚ ∘ a₀) := by
    ext x; constructor
    · rintro ⟨k, rfl⟩; exact ⟨e k, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨e.symm y, by simp [idx]⟩
  have hmem_span : ∀ j : Fin ℓ,
      ∃ r : Fin ℓ' → ℚ, ∑ k : Fin ℓ', r k • pℚ (idx k) = pℚ j := by
    intro j
    have hj : pℚ j ∈ Submodule.span ℚ (_root_.Set.range (pℚ ∘ idx)) := by
      rw [hrange_eq, hspan]
      exact Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hj
    exact hj
  choose r hr using hmem_span
  obtain ⟨D, hD, hDb⟩ := exists_common_den_finite_rat fun jk : Fin ℓ × Fin ℓ' ↦ r jk.1 jk.2
  choose b' hb' using hDb
  let b : Fin ℓ → Fin ℓ' → ℤ := fun j k ↦ b' (j, k)
  have hb_eq : ∀ (j : Fin ℓ) (k : Fin ℓ'), (D : ℚ) * r j k = (b j k : ℚ) := fun j k ↦ hb' (j, k)
  have hrel : ∀ (j : Fin ℓ) (n : Fin d → ℤ),
      (D : ℤ) * MvPolynomial.eval n (p j) =
        ∑ k : Fin ℓ', b j k * MvPolynomial.eval n (p (idx k)) := by
    intro j n
    have hpoly :
        (D : ℚ) • pℚ j = ∑ k : Fin ℓ', (b j k : ℚ) • pℚ (idx k) := by
      rw [← hr j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, hb_eq j k]
    have hval := congrArg (MvPolynomial.eval fun i ↦ (n i : ℚ)) hpoly
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, map_sum, eval_map_intCast, pℚ] at hval
    have hcast :
        (((D : ℤ) * MvPolynomial.eval n (p j) : ℤ) : ℚ) =
          ((∑ k : Fin ℓ', b j k * MvPolynomial.eval n (p (idx k)) : ℤ) : ℚ) := by
      push_cast; exact hval
    exact Int.cast_injective hcast
  let C_b : ℝ := 1 + ∑ j : Fin ℓ, ∑ k : Fin ℓ', |(b j k : ℝ)|
  have hC_b_pos : 0 < C_b := by positivity
  let β : Fin t → ℝ := fun s ↦ α s / (D : ℝ)
  have hD_pos_R : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  obtain ⟨k₀, γ, M, c₀, c, hγ, hM, hrep⟩ := Real.exists_ratBasis_one_add β
  obtain ⟨v₀, hv₀⟩ := hp_sub M (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  let Q : Fin ℓ' → MvPolynomial (Fin d) ℤ := fun k ↦ affineSubst v₀ (M : ℤ) (p (idx k))
  have hdvd : ∀ (k : Fin ℓ') (n : Fin d → ℤ), (M : ℤ) ∣ MvPolynomial.eval n (Q k) := fun k n ↦
    dvd_eval_affineSubst (hv₀ k) n
  have hQ0 : ∀ k : Fin ℓ', MvPolynomial.eval 0 (Q k) = MvPolynomial.eval v₀ (p (idx k)) := by
    intro k
    dsimp only [Q]
    rw [eval_affineSubst]
    simp
  have hQ_li : LinearIndependent ℚ fun k : Fin ℓ' ↦
      MvPolynomial.map (Int.castRingHom ℚ) (Q k - MvPolynomial.C (MvPolynomial.eval 0 (Q k))) := by
    have hsub_li := hp_sub.linearIndependent_sub_eval hli_sub v₀
    have hM_ne : ((M : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have himg := hsub_li.map'
      (affineSubstQ (fun i ↦ (v₀ i : ℚ)) ((M : ℤ) : ℚ)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (affineSubstQ_injective _ hM_ne))
    have heq :
        ((affineSubstQ (fun i ↦ (v₀ i : ℚ)) ((M : ℤ) : ℚ)).toLinearMap ∘
          fun k : Fin ℓ' ↦
            MvPolynomial.map (Int.castRingHom ℚ)
              (p_sub k - MvPolynomial.C (MvPolynomial.eval v₀ (p_sub k)))) =
        fun k : Fin ℓ' ↦
          MvPolynomial.map (Int.castRingHom ℚ)
            (Q k - MvPolynomial.C (MvPolynomial.eval 0 (Q k))) := by
      ext k
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply, map_sub, MvPolynomial.map_C,
        Int.coe_castRingHom, affineSubstQ_C, hQ0 k, Q, p_sub, map_affineSubst]
    rwa [← heq]
  have hε₂ : 0 < (ε / C_b) / 2 := by positivity
  obtain ⟨w, hw⟩ :=
    Real.exists_mvPolynomial_distInt_lt_of_ratSpan_dvd hQ_li hγ hM c₀ c hrep hdvd hε₂
  let u : Fin d → ℤ := fun i ↦ v₀ i + (M : ℤ) * w i
  have hw_eq : ∀ k : Fin ℓ', MvPolynomial.eval w (Q k) = MvPolynomial.eval u (p (idx k)) := by
    intro k
    simp [Q, eval_affineSubst, u]
  let R : Fin ℓ' → MvPolynomial (Fin d) ℤ := fun k ↦
    affineSubst u 1 (p (idx k)) - MvPolynomial.C (MvPolynomial.eval u (p (idx k)))
  have hR0 : ∀ k : Fin ℓ', MvPolynomial.eval 0 (R k) = 0 := by
    intro k
    dsimp only [R]
    rw [MvPolynomial.eval_sub, eval_affineSubst, MvPolynomial.eval_C]
    simp
  have hVIP := isVIP0Star_biInter_distInt_mvPolynomial_mul hR0 β hε₂
  refine ⟨u, hVIP.mono fun n hn ↦ ?_⟩
  rw [_root_.Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg]
  simp only [_root_.Set.mem_iInter, _root_.Set.mem_ofPred_eq] at hn ⊢
  intro j s
  have hR_eval : ∀ k : Fin ℓ',
      MvPolynomial.eval (u +ᵥ n) (p (idx k)) =
        MvPolynomial.eval n (R k) + MvPolynomial.eval u (p (idx k)) := by
    intro k
    simp only [R, MvPolynomial.eval_sub, eval_affineSubst, MvPolynomial.eval_C, one_mul]
    have huv : (fun i ↦ u i + n i) = u +ᵥ n := rfl
    rw [huv]
    ring
  have hk_lt : ∀ k : Fin ℓ',
      Real.distInt ((MvPolynomial.eval (u +ᵥ n) (p (idx k)) : ℝ) * β s) < ε / C_b := by
    intro k
    have hmul :
        (MvPolynomial.eval (u +ᵥ n) (p (idx k)) : ℝ) * β s =
          (MvPolynomial.eval n (R k) : ℝ) * β s + (MvPolynomial.eval u (p (idx k)) : ℝ) * β s := by
      rw [hR_eval k]; push_cast; ring
    rw [hmul]
    have h1 := hn k s
    have h2 : Real.distInt ((MvPolynomial.eval u (p (idx k)) : ℝ) * β s) < (ε / C_b) / 2 := by
      rw [← hw_eq k]; exact hw k s
    calc Real.distInt ((MvPolynomial.eval n (R k) : ℝ) * β s +
          (MvPolynomial.eval u (p (idx k)) : ℝ) * β s)
      _ ≤ Real.distInt ((MvPolynomial.eval n (R k) : ℝ) * β s) +
            Real.distInt ((MvPolynomial.eval u (p (idx k)) : ℝ) * β s) := Real.distInt_add_le _ _
      _ < (ε / C_b) / 2 + (ε / C_b) / 2 := add_lt_add h1 h2
      _ = ε / C_b := add_halves _
  have hcomb :
      (MvPolynomial.eval (u +ᵥ n) (p j) : ℝ) * α s =
        ∑ k : Fin ℓ', (b j k : ℝ) * ((MvPolynomial.eval (u +ᵥ n) (p (idx k)) : ℝ) * β s) := by
    have hrel_un := congrArg (fun z : ℤ ↦ (z : ℝ)) (hrel j (u +ᵥ n))
    push_cast at hrel_un
    have hmul_D :
        ((D : ℝ) * (MvPolynomial.eval (u +ᵥ n) (p j) : ℝ)) * β s =
          (MvPolynomial.eval (u +ᵥ n) (p j) : ℝ) * α s := by
      dsimp only [β]
      field_simp [hD_pos_R.ne']
    rw [← hmul_D, hrel_un, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcomb]
  have hsum_le :
      ∑ k : Fin ℓ', |(b j k : ℝ)| *
          Real.distInt ((MvPolynomial.eval (u +ᵥ n) (p (idx k)) : ℝ) * β s) ≤
        (∑ k : Fin ℓ', |(b j k : ℝ)|) * (ε / C_b) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hk_lt k).le (abs_nonneg _)
  have hsum_lt_Cb : ∑ k : Fin ℓ', |(b j k : ℝ)| < C_b := by
    have hle : ∑ k : Fin ℓ', |(b j k : ℝ)| ≤ ∑ j' : Fin ℓ, ∑ k : Fin ℓ', |(b j' k : ℝ)| :=
      Finset.single_le_sum (f := fun j' : Fin ℓ ↦ ∑ k : Fin ℓ', |(b j' k : ℝ)|)
        (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    dsimp only [C_b]
    linarith
  calc Real.distInt
        (∑ k : Fin ℓ', (b j k : ℝ) * ((MvPolynomial.eval (u +ᵥ n) (p (idx k)) : ℝ) * β s))
    _ ≤ ∑ k : Fin ℓ', |(b j k : ℝ)| *
          Real.distInt ((MvPolynomial.eval (u +ᵥ n) (p (idx k)) : ℝ) * β s) :=
        distInt_sum_intCast_mul_le Finset.univ (b j) _
    _ ≤ (∑ k : Fin ℓ', |(b j k : ℝ)|) * (ε / C_b) := hsum_le
    _ < C_b * (ε / C_b) := mul_lt_mul_of_pos_right hsum_lt_Cb (div_pos hε hC_b_pos)
    _ = ε := by field_simp [hC_b_pos.ne']

/-- Pointwise-subtraction (`- {u}`) formulation of
`PaperLib.Set.exists_vadd_isVIP0Star_biInter_distInt_mvPolynomial`. -/
theorem exists_sub_singleton_isVIP0Star_biInter_distInt_mvPolynomial {d ℓ t : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp : PaperLib.Combinatorics.IsJointlyIntersective p)
    (α : Fin t → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Fin d → ℤ,
      IsVIP0Star ((⋂ j : Fin ℓ, ⋂ s : Fin t,
        {n : Fin d → ℤ | Real.distInt ((MvPolynomial.eval n (p j) : ℝ) * α s) < ε}) - {u}) := by
  obtain ⟨u, hu⟩ := exists_vadd_isVIP0Star_biInter_distInt_mvPolynomial hp α hε
  refine ⟨u, ?_⟩
  have heq :
      (⋂ j : Fin ℓ, ⋂ s : Fin t,
        {n : Fin d → ℤ | Real.distInt ((MvPolynomial.eval n (p j) : ℝ) * α s) < ε}) - {u} =
      (-u) +ᵥ ⋂ j : Fin ℓ, ⋂ s : Fin t,
        {n : Fin d → ℤ | Real.distInt ((MvPolynomial.eval n (p j) : ℝ) * α s) < ε} := by
    rw [_root_.Set.sub_singleton]
    ext n
    simp only [_root_.Set.mem_image, _root_.Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa [vadd_eq_add] using hy
    · intro hn; exact ⟨u +ᵥ n, hn, by simp [vadd_eq_add]⟩
  rwa [heq]

private lemma coe_zsmul_real_eq_coe_mul (m : ℤ) (a : ℝ) :
    m • (a : UnitAddCircle) = (((m : ℝ) * a : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]

private lemma norm_coe_unitAddCircle_eq_distInt (x : ℝ) :
    ‖(x : UnitAddCircle)‖ = Real.distInt x := by
  rw [UnitAddCircle.norm_eq, Real.distInt_def]

/-- Multidimensional torus product neighborhood recurrence for jointly intersective tuples: for
every neighborhood `U` of `0` in `UnitAddTorus (Fin ℓ × Fin t)` and any `α : UnitAddTorus (Fin t)`,
some translate `(-u) +ᵥ {n | (fun k ↦ eval n (p k.1) • α k.2) ∈ U}` is a `VIP_0*`-set. -/
theorem exists_vadd_isVIP0Star_torus_prod_nbhd_mvPolynomial {d ℓ t : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp : PaperLib.Combinatorics.IsJointlyIntersective p)
    (α : UnitAddTorus (Fin t)) {U : Set (UnitAddTorus (Fin ℓ × Fin t))}
    (hU : U ∈ nhds (0 : UnitAddTorus (Fin ℓ × Fin t))) :
    ∃ u : Fin d → ℤ,
      IsVIP0Star ((-u) +ᵥ {n : Fin d → ℤ |
        (fun k : Fin ℓ × Fin t ↦ MvPolynomial.eval n (p k.1) • α k.2) ∈ U}) := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hlift : ∀ s : Fin t, ∃ a : ℝ, (a : UnitAddCircle) = α s := fun s ↦
    let ⟨a, _, ha⟩ := AddCircle.eq_coe_Ico (α s); ⟨a, ha⟩
  choose a ha using hlift
  obtain ⟨u, hu⟩ := exists_vadd_isVIP0Star_biInter_distInt_mvPolynomial hp a hε
  refine ⟨u, hu.mono ?_⟩
  rintro x ⟨n, hn, rfl⟩
  refine ⟨n, hball ?_, rfl⟩
  simp only [_root_.Set.mem_iInter, _root_.Set.mem_ofPred_eq] at hn
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
  intro ⟨j, s⟩
  rw [← ha s, coe_zsmul_real_eq_coe_mul, norm_coe_unitAddCircle_eq_distInt]
  exact hn j s

/-- Multidimensional torus open neighborhood recurrence for jointly intersective polynomial tuples:
for every open neighborhood `U` of `0` in `UnitAddTorus (Fin t)` and every
`α : UnitAddTorus (Fin t)`, there exists `u : Fin d → ℤ` such that
`(-u) +ᵥ ⋂ j : Fin ℓ, {n : Fin d → ℤ | (fun s ↦ MvPolynomial.eval n (p j) • α s) ∈ U}` is a
`VIP_0*`-set. -/
theorem exists_vadd_isVIP0Star_torus_nbhd_mvPolynomial {d ℓ t : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp : PaperLib.Combinatorics.IsJointlyIntersective p)
    (α : UnitAddTorus (Fin t)) {U : Set (UnitAddTorus (Fin t))}
    (hU : IsOpen U) (h0 : (0 : UnitAddTorus (Fin t)) ∈ U) :
    ∃ u : Fin d → ℤ,
      IsVIP0Star ((-u) +ᵥ ⋂ j : Fin ℓ,
        {n : Fin d → ℤ | (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U}) := by
  let Uprod : Set (UnitAddTorus (Fin ℓ × Fin t)) :=
    {y | ∀ j : Fin ℓ, (fun s : Fin t ↦ y (j, s)) ∈ U}
  have hUprod_open : IsOpen Uprod := by
    have heq : Uprod =
        ⋂ j : Fin ℓ, (fun y : UnitAddTorus (Fin ℓ × Fin t) ↦ fun s ↦ y (j, s)) ⁻¹' U := by
      ext y; simp [Uprod]
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦
      hU.preimage (continuous_pi fun s ↦ continuous_apply (j, s))
  have hUprod_0 : (0 : UnitAddTorus (Fin ℓ × Fin t)) ∈ Uprod := fun _ ↦ h0
  obtain ⟨u, hu⟩ :=
    exists_vadd_isVIP0Star_torus_prod_nbhd_mvPolynomial hp α (hUprod_open.mem_nhds hUprod_0)
  refine ⟨u, hu.mono ?_⟩
  rintro x ⟨n, hn, rfl⟩
  exact ⟨n, by simpa [Uprod] using hn, rfl⟩

/-- Pointwise-subtraction (`- {u}`) formulation of
`PaperLib.Set.exists_vadd_isVIP0Star_torus_nbhd_mvPolynomial`. -/
theorem exists_sub_singleton_isVIP0Star_torus_nbhd_mvPolynomial {d ℓ t : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp : PaperLib.Combinatorics.IsJointlyIntersective p)
    (α : UnitAddTorus (Fin t)) {U : Set (UnitAddTorus (Fin t))}
    (hU : IsOpen U) (h0 : (0 : UnitAddTorus (Fin t)) ∈ U) :
    ∃ u : Fin d → ℤ,
      IsVIP0Star ((⋂ j : Fin ℓ,
        {n : Fin d → ℤ | (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U}) - {u}) := by
  obtain ⟨u, hu⟩ := exists_vadd_isVIP0Star_torus_nbhd_mvPolynomial hp α hU h0
  refine ⟨u, ?_⟩
  have heq :
      (⋂ j : Fin ℓ,
        {n : Fin d → ℤ | (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U}) - {u} =
      (-u) +ᵥ ⋂ j : Fin ℓ,
        {n : Fin d → ℤ | (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U} := by
    rw [_root_.Set.sub_singleton]
    ext n
    simp only [_root_.Set.mem_image, _root_.Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa [vadd_eq_add] using hy
    · intro hn; exact ⟨u +ᵥ n, hn, by simp [vadd_eq_add]⟩
  rwa [heq]

/-- Unshifted (`u = 0`) multidimensional torus neighborhood recurrence when every polynomial
vanishes at `0`. -/
theorem isVIP0Star_torus_nbhd_mvPolynomial_of_eval_zero {d ℓ t : ℕ}
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ} (hp0 : ∀ j : Fin ℓ, MvPolynomial.eval 0 (p j) = 0)
    (α : UnitAddTorus (Fin t)) {U : Set (UnitAddTorus (Fin t))}
    (hU : IsOpen U) (h0 : (0 : UnitAddTorus (Fin t)) ∈ U) :
    IsVIP0Star (⋂ j : Fin ℓ,
      {n : Fin d → ℤ | (fun s : Fin t ↦ MvPolynomial.eval n (p j) • α s) ∈ U}) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have hlift : ∀ s : Fin t, ∃ a : ℝ, (a : UnitAddCircle) = α s := fun s ↦
    let ⟨a, _, ha⟩ := AddCircle.eq_coe_Ico (α s); ⟨a, ha⟩
  choose a ha using hlift
  refine (isVIP0Star_biInter_distInt_mvPolynomial_mul hp0 a hε).mono fun n hn ↦ ?_
  simp only [_root_.Set.mem_iInter, _root_.Set.mem_ofPred_eq] at hn ⊢
  intro j
  refine hball ?_
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
  intro s
  rw [← ha s, coe_zsmul_real_eq_coe_mul, norm_coe_unitAddCircle_eq_distInt]
  exact hn j s

end DiophantineRecurrence

/-! ### 4. Base Cases and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Base case 1: for the zero polynomial $p = 0 \in \mathbb{R}[X_0, \dots, X_{d-1}]$ and any
$\varepsilon > 0$, the nearest-integer recurrence set is $\mathbb{Z}^d$, which is $\mathrm{VIP}_0^*$
under standard Lean axioms. -/
theorem isVIP0Star_distInt_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsVIP0Star {n : Fin d → ℤ |
      Real.distInt (MvPolynomial.eval (fun i ↦ (n i : ℝ)) (0 : MvPolynomial (Fin d) ℝ)) < ε} := by
  have heq :
      ({n : Fin d → ℤ |
        Real.distInt (MvPolynomial.eval (fun i ↦ (n i : ℝ)) (0 : MvPolynomial (Fin d) ℝ)) <
          ε} : Set (Fin d → ℤ)) = _root_.Set.univ := by
    ext n
    simp [Real.distInt_zero, hε]
  rw [heq]
  exact isVIP0Star_univ

/-- Every congruence subgroup $m \cdot \mathbb{Z}^d$ ($m \ge 1$) is contained in
$\{n \in \mathbb{Z}^d : \|p(n) \cdot (a/m)\| < \varepsilon\}$ whenever $p(0) = 0$. -/
theorem smul_univ_subset_distInt_intPoly_rat_mul {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp0 : MvPolynomial.eval 0 p = 0) (a : ℤ) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    _root_.Set.range (fun y : Fin d → ℤ ↦ (m : ℤ) • y) ⊆
      {n : Fin d → ℤ |
        Real.distInt ((MvPolynomial.eval n p : ℝ) * ((a : ℝ) / (m : ℝ))) < ε} := by
  rintro _ ⟨y, rfl⟩
  have hmod : MvPolynomial.eval ((m : ℤ) • y) p ≡ MvPolynomial.eval 0 p [ZMOD (m : ℤ)] :=
    eval_modEq_of_modEq (m : ℤ) (fun i ↦ by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(y i), by simp [Pi.smul_apply]⟩) p
  rw [hp0] at hmod
  have hdvd : (m : ℤ) ∣ MvPolynomial.eval ((m : ℤ) • y) p := by
    simpa using (Int.modEq_iff_dvd.mp hmod)
  obtain ⟨q, hq⟩ := hdvd
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmul :
      (MvPolynomial.eval ((m : ℤ) • y) p : ℝ) * ((a : ℝ) / (m : ℝ)) = ((q * a : ℤ) : ℝ) := by
    rw [hq]
    push_cast
    field_simp [hm0]
  rw [_root_.Set.mem_ofPred_eq, hmul, Real.distInt_intCast]
  exact hε

/-- Base case 2: for every $p \in \mathbb{Z}[X_0, \dots, X_{d-1}]$ with $p(0) = 0$, every rational
rotation $a / m$ ($m \ge 1$), and every $\varepsilon > 0$,
$\{n \in \mathbb{Z}^d : \|p(n) \cdot (a/m)\| < \varepsilon\}$ is $\mathrm{VIP}_0^*$ directly from
`PaperLib.Set.isVIP0Star_smul_univ`. -/
theorem isVIP0Star_distInt_intPoly_rat_mul {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp0 : MvPolynomial.eval 0 p = 0) (a : ℤ) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    IsVIP0Star {n : Fin d → ℤ |
      Real.distInt ((MvPolynomial.eval n p : ℝ) * ((a : ℝ) / (m : ℝ))) < ε} :=
  (isVIP0Star_smul_univ hm).mono (smul_univ_subset_distInt_intPoly_rat_mul hp0 a hm hε)

private lemma distInt_half_eq : Real.distInt (1 / 2 : ℝ) = 1 / 2 := by
  refine le_antisymm (Real.distInt_le_half _) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (1 / 2 : ℝ)
  rw [hm]
  rcases le_or_gt m 0 with hm0 | hm1
  · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
    exact (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 - (m : ℝ)).trans (le_abs_self _)
  · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    exact (by linarith : (1 / 2 : ℝ) ≤ -(1 / 2 - (m : ℝ))).trans (neg_le_abs _)

/-- Sharpness witness 1: dropping `MvPolynomial.eval 0 p = 0` fails for the constant polynomial
`MvPolynomial.C (1 / 2 : ℝ)` and `ε = 1 / 4`, yielding the empty set. -/
theorem not_isVIP0Star_distInt_const_half (d : ℕ) :
    ¬ IsVIP0Star {n : Fin d → ℤ |
      Real.distInt (MvPolynomial.eval (fun i ↦ (n i : ℝ)) (MvPolynomial.C (1 / 2 : ℝ))) <
        (1 / 4 : ℝ)} := by
  have hemp :
      ({n : Fin d → ℤ |
        Real.distInt (MvPolynomial.eval (fun i ↦ (n i : ℝ)) (MvPolynomial.C (1 / 2 : ℝ))) <
          (1 / 4 : ℝ)} : Set (Fin d → ℤ)) = ∅ := by
    ext n
    simp only [MvPolynomial.eval_C, _root_.Set.mem_ofPred_eq, _root_.Set.mem_empty_iff_false,
      iff_false, not_lt, distInt_half_eq]
    norm_num
  rw [hemp]
  exact not_isVIP0Star_empty

/-- Sharpness witness 2: dropping `0 < ε` fails at `ε = 0` for every polynomial `p` (even when
`MvPolynomial.eval 0 p = 0`), yielding the empty set. -/
theorem not_isVIP0Star_distInt_zero_eps {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ¬ IsVIP0Star {n : Fin d → ℤ | Real.distInt (MvPolynomial.eval (fun i ↦ (n i : ℝ)) p) < 0} := by
  have hemp :
      ({n : Fin d → ℤ | Real.distInt (MvPolynomial.eval (fun i ↦ (n i : ℝ)) p) < 0} :
        Set (Fin d → ℤ)) = ∅ := by
    ext n
    simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_empty_iff_false, iff_false, not_lt]
    exact Real.distInt_nonneg _
  rw [hemp]
  exact not_isVIP0Star_empty

/-- The constant-`1` polynomial tuple is not jointly intersective. -/
theorem not_isJointlyIntersective_const_one (d : ℕ) :
    ¬ PaperLib.Combinatorics.IsJointlyIntersective
      (fun _ : Fin 1 ↦ (MvPolynomial.C 1 : MvPolynomial (Fin d) ℤ)) := by
  intro h
  obtain ⟨_, hn⟩ := h 2 (by norm_num)
  have hd := hn 0
  simp only [MvPolynomial.eval_C] at hd
  omega

/-- Sharpness witness 3: dropping `PaperLib.Combinatorics.IsJointlyIntersective` fails for
`p = fun _ : Fin 1 ↦ MvPolynomial.C 1`, `α = fun _ : Fin 1 ↦ (1 / 2 : ℝ)`, and `ε = 1 / 4`,
because the intersection is empty and no translate `(-u) +ᵥ ∅ = ∅` is `VIP_0*`. -/
theorem not_exists_vadd_isVIP0Star_const_one (d : ℕ) :
    ¬ ∃ u : Fin d → ℤ,
      IsVIP0Star ((-u) +ᵥ ⋂ j : Fin 1, ⋂ s : Fin 1,
        {n : Fin d → ℤ |
          Real.distInt
            ((MvPolynomial.eval n ((fun _ : Fin 1 ↦ (MvPolynomial.C 1 : MvPolynomial (Fin d) ℤ))
              j) : ℝ) * (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) s) < (1 / 4 : ℝ)}) := by
  have hemp :
      (⋂ j : Fin 1, ⋂ s : Fin 1,
        {n : Fin d → ℤ |
          Real.distInt
            ((MvPolynomial.eval n ((fun _ : Fin 1 ↦ (MvPolynomial.C 1 : MvPolynomial (Fin d) ℤ))
              j) : ℝ) * (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) s) < (1 / 4 : ℝ)} :
        Set (Fin d → ℤ)) = ∅ := by
    ext n
    simp only [_root_.Set.mem_iInter, MvPolynomial.eval_C, Int.cast_one, one_mul,
      _root_.Set.mem_ofPred_eq, distInt_half_eq, _root_.Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := h 0 0
    norm_num at h0
  rw [hemp]
  rintro ⟨u, hu⟩
  rw [_root_.Set.vadd_set_empty] at hu
  exact not_isVIP0Star_empty hu

end Witnesses

end PaperLib.Set
