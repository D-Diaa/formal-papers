/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.SequenceHeight
import PaperLib.Meta.Megatheorem

/-!
# Ghioca–Tucker–Zieve Common-Iterate Rigidity for Univariate Polynomial Orbits

Formalization of the Ghioca–Tucker–Zieve single-map common-iterate theorem
(`PaperLib.Polynomial.ghiocaTuckerZieve_commonIterate`, Ghioca–Tucker–Zieve 2012, *Duke Math. J.*
**161**(7), 1379–1410, Theorem 1.1; equal-degree case in Ghioca–Tucker–Zieve 2008, *Invent. Math.*
**171**(2), 463–483, Theorem 1.1) over fields of characteristic zero, together with
under standard Lean axioms field-embedding descent, equal-degree and synchronized-orbit reductions,
and
positive base-case and degree-sharpness witnesses over $\mathbb{Q}$.

## Main declarations
- `PaperLib.Polynomial.GhiocaTuckerZieveCommonIterate`,
  `PaperLib.Polynomial.ghiocaTuckerZieveCommonIterate_def`,
  `PaperLib.Polynomial.ghiocaTuckerZieveCommonIterate_iff`: specification of the single-map
  Ghioca–Tucker–Zieve common-iterate property for a field $K$.
- `PaperLib.Polynomial.seqIter_const_map`,
  `PaperLib.Polynomial.GhiocaTuckerZieveCommonIterate.of_ringHom`,
  `PaperLib.Polynomial.GhiocaTuckerZieveCommonIterate.exists_seqIter_eq_of_natDegree_eq`,
  `PaperLib.Polynomial.GhiocaTuckerZieveCommonIterate.exists_seqIter_eq_of_infinite_sync`:
  functorial descent along field embeddings, equal-degree exponent matching, and synchronized-orbit
  reduction proved under standard Lean axioms.
- `PaperLib.Polynomial.ghiocaTuckerZieve_commonIterate`,
  `PaperLib.Polynomial.ghiocaTuckerZieveCommonIterate_rat`,
  `PaperLib.Polynomial.exists_seqIter_eq_of_infinite_inter_seqOrbit`,
  `PaperLib.Polynomial.exists_seqIter_eq_of_natDegree_eq_of_infinite_inter_seqOrbit`,
  `PaperLib.Polynomial.exists_seqIter_eq_of_infinite_sync`: canonical Ghioca–Tucker–Zieve
  common-iterate megatheorem over characteristic-zero fields and `@[megatheorem_corollary]`
  consequences.
- `PaperLib.Polynomial.infinite_inter_seqOrbit_X_sq_X_pow_four_rat`,
  `PaperLib.Polynomial.infinite_inter_seqOrbit_neg_X_cube_X_cube_rat`,
  `PaperLib.Polynomial.infinite_inter_seqOrbit_X_sq_add_one_rat`,
  `PaperLib.Polynomial.not_exists_seqIter_eq_two_mul_X_and_X_add_one_rat`,
  `PaperLib.Polynomial.not_exists_seqIter_eq_two_mul_X_and_X_sq_rat`: positive base-case witnesses
  (unequal-degree monomials, distinct equal-degree signed monomials, and quadratic polynomials) and
  degree-$1$ hypothesis-sharpness counterexamples over $\mathbb{Q}$ under standard Lean axioms.
-/

public section

universe u v

open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

section StandardAxiomReductions

/-- Specification of the Ghioca–Tucker–Zieve single-map common-iterate property for a
field $K$: whenever two nonlinear polynomials $f, g \in K[X]$ ($\deg f > 1$, $\deg g > 1$) and two
points $x_0, y_0 \in K$ have infinite forward-orbit intersection
$\mathcal{O}_f(x_0) \cap \mathcal{O}_g(y_0)$, $f$ and $g$ share a nontrivial common iterate
$f^{\circ r} = g^{\circ s}$ ($r, s \ge 1$). -/
@[expose] def GhiocaTuckerZieveCommonIterate (K : Type u) [Field K] : Prop :=
  ∀ (f g : K[X]), 1 < f.natDegree → 1 < g.natDegree →
    ∀ (x₀ y₀ : K), (seqOrbit (fun _ : ℕ ↦ f) x₀ ∩ seqOrbit (fun _ : ℕ ↦ g) y₀).Infinite →
      ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ seqIter (fun _ : ℕ ↦ f) r = seqIter (fun _ : ℕ ↦ g) s

/-- Definitional equality for `PaperLib.Polynomial.GhiocaTuckerZieveCommonIterate`. -/
lemma ghiocaTuckerZieveCommonIterate_def (K : Type u) [Field K] :
    GhiocaTuckerZieveCommonIterate K =
      (∀ (f g : K[X]), 1 < f.natDegree → 1 < g.natDegree →
        ∀ (x₀ y₀ : K), (seqOrbit (fun _ : ℕ ↦ f) x₀ ∩ seqOrbit (fun _ : ℕ ↦ g) y₀).Infinite →
          ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ seqIter (fun _ : ℕ ↦ f) r = seqIter (fun _ : ℕ ↦ g) s) :=
  rfl

/-- Characterization of `PaperLib.Polynomial.GhiocaTuckerZieveCommonIterate`. -/
@[grind =]
theorem ghiocaTuckerZieveCommonIterate_iff (K : Type u) [Field K] :
    GhiocaTuckerZieveCommonIterate K ↔
      ∀ (f g : K[X]), 1 < f.natDegree → 1 < g.natDegree →
        ∀ (x₀ y₀ : K), (seqOrbit (fun _ : ℕ ↦ f) x₀ ∩ seqOrbit (fun _ : ℕ ↦ g) y₀).Infinite →
          ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ seqIter (fun _ : ℕ ↦ f) r = seqIter (fun _ : ℕ ↦ g) s :=
  Iff.rfl

/-- Mapping coefficients along a semiring homomorphism $\sigma : R \to+* S$ commutes with
constant-sequence composition iterates `seqIter (fun _ ↦ f) n`. -/
theorem seqIter_const_map {R S : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    (f : R[X]) (n : ℕ) :
    (seqIter (fun _ : ℕ ↦ f) n).map σ = seqIter (fun _ : ℕ ↦ f.map σ) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [seqIter_succ, Polynomial.map_comp, ih, seqIter_succ]

/-- Subfield descent for `PaperLib.Polynomial.GhiocaTuckerZieveCommonIterate`: if $L$ satisfies the
common-iterate property and $\sigma : K \to+* L$ is any field homomorphism, then $K$ satisfies the
common-iterate property. -/
theorem GhiocaTuckerZieveCommonIterate.of_ringHom {K : Type u} {L : Type v}
    [Field K] [Field L] (σ : K →+* L) (hL : GhiocaTuckerZieveCommonIterate L) :
    GhiocaTuckerZieveCommonIterate K := by
  rw [ghiocaTuckerZieveCommonIterate_iff] at hL ⊢
  intro f g hf hg x₀ y₀ hInf
  have hinj : Function.Injective σ := σ.injective
  have hfL : 1 < (f.map σ).natDegree := by rwa [natDegree_map_eq_of_injective hinj]
  have hgL : 1 < (g.map σ).natDegree := by rwa [natDegree_map_eq_of_injective hinj]
  have hsub : σ '' (seqOrbit (fun _ : ℕ ↦ f) x₀ ∩ seqOrbit (fun _ : ℕ ↦ g) y₀) ⊆
      seqOrbit (fun _ : ℕ ↦ f.map σ) (σ x₀) ∩ seqOrbit (fun _ : ℕ ↦ g.map σ) (σ y₀) := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [Set.mem_inter_iff, mem_seqOrbit_iff, coe_aeval_eq_eval] at hz ⊢
    rcases hz with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨⟨m, by simpa [← seqIter_const_map σ f m, eval_map_apply] using congrArg σ hm⟩,
      ⟨n, by simpa [← seqIter_const_map σ g n, eval_map_apply] using congrArg σ hn⟩⟩
  obtain ⟨r, s, hr, hs, heq⟩ := hL (f.map σ) (g.map σ) hfL hgL (σ x₀) (σ y₀)
    ((hInf.image hinj.injOn).mono hsub)
  rw [← seqIter_const_map σ f r, ← seqIter_const_map σ g s] at heq
  exact ⟨r, s, hr, hs, Polynomial.map_injective σ hinj heq⟩

/-- Equal-degree specialization of `PaperLib.Polynomial.GhiocaTuckerZieveCommonIterate`: when
$\deg f = \deg g > 1$, any common iterate $f^{\circ r} = g^{\circ s}$ satisfies $r = s$, yielding a
synchronized common iterate $f^{\circ k} = g^{\circ k}$ ($k \ge 1$). -/
theorem GhiocaTuckerZieveCommonIterate.exists_seqIter_eq_of_natDegree_eq
    {K : Type u} [Field K] (hK : GhiocaTuckerZieveCommonIterate K)
    {f g : K[X]} (hf : 1 < f.natDegree) (hfg : f.natDegree = g.natDegree) {x₀ y₀ : K}
    (hInf : (seqOrbit (fun _ : ℕ ↦ f) x₀ ∩ seqOrbit (fun _ : ℕ ↦ g) y₀).Infinite) :
    ∃ k : ℕ, 1 ≤ k ∧ seqIter (fun _ : ℕ ↦ f) k = seqIter (fun _ : ℕ ↦ g) k := by
  obtain ⟨r, s, hr, _, heq⟩ := (ghiocaTuckerZieveCommonIterate_iff K).mp hK f g hf (hfg ▸ hf)
    x₀ y₀ hInf
  have hdeg_eq : f.natDegree ^ r = f.natDegree ^ s := by
    have h1 := congrArg natDegree heq
    simpa [natDegree_seqIter, hfg] using h1
  obtain rfl : r = s := Nat.pow_right_injective hf hdeg_eq
  exact ⟨r, hr, heq⟩

/-- Synchronized orbit-intersection reduction under
`PaperLib.Polynomial.GhiocaTuckerZieveCommonIterate`: if
$\{z \in K \mid \exists n \in \mathbb{N},\, f^{\circ n}(x_0) = z = g^{\circ n}(y_0)\}$ is infinite
and $\deg f > 1$, $\deg g > 1$, then $f^{\circ r} = g^{\circ s}$ for some $r, s \ge 1$. -/
theorem GhiocaTuckerZieveCommonIterate.exists_seqIter_eq_of_infinite_sync
    {K : Type u} [Field K] (hK : GhiocaTuckerZieveCommonIterate K)
    {f g : K[X]} (hf : 1 < f.natDegree) (hg : 1 < g.natDegree) {x₀ y₀ : K}
    (hInf : {z : K | ∃ n : ℕ, (seqIter (fun _ : ℕ ↦ f) n).eval x₀ = z ∧
      (seqIter (fun _ : ℕ ↦ g) n).eval y₀ = z}.Infinite) :
    ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ seqIter (fun _ : ℕ ↦ f) r = seqIter (fun _ : ℕ ↦ g) s := by
  refine (ghiocaTuckerZieveCommonIterate_iff K).mp hK f g hf hg x₀ y₀ (hInf.mono ?_)
  rintro z ⟨n, hfz, hgz⟩
  simp only [Set.mem_inter_iff, mem_seqOrbit_iff, coe_aeval_eq_eval]
  exact ⟨⟨n, hfz⟩, ⟨n, hgz⟩⟩

end StandardAxiomReductions

section MegatheoremAndCorollaries

/-- **Ghioca–Tucker–Zieve Common-Iterate Theorem** (Ghioca, Tucker, and Zieve 2012,
*Duke Math. J.* **161**(7), 1379–1410, Theorem 1.1; equal-degree case in Ghioca, Tucker, and Zieve
2008, *Invent. Math.* **171**(2), 463–483, Theorem 1.1): every field $K$ of characteristic zero
satisfies `PaperLib.Polynomial.GhiocaTuckerZieveCommonIterate K`. -/
public megatheorem ghiocaTuckerZieve_commonIterate (K : Type u) [Field K] [CharZero K] :
    GhiocaTuckerZieveCommonIterate K

/-- **Ghioca–Tucker–Zieve common-iterate property over $\mathbb{Q}$**. -/
@[megatheorem_corollary]
theorem ghiocaTuckerZieveCommonIterate_rat : GhiocaTuckerZieveCommonIterate ℚ :=
  ghiocaTuckerZieve_commonIterate ℚ

/-- **Ghioca–Tucker–Zieve Common-Iterate Theorem** (`[GTZ12, Theorem 1.1]`): over any field $K$ of
characteristic zero, if $f, g \in K[X]$ satisfy $\deg f > 1$ and $\deg g > 1$ and the forward
orbits $\mathcal{O}_f(x_0)$ and $\mathcal{O}_g(y_0)$ have infinite intersection, then
$f^{\circ r} = g^{\circ s}$ for some $r, s \ge 1$. -/
@[megatheorem_corollary]
theorem exists_seqIter_eq_of_infinite_inter_seqOrbit
    {K : Type u} [Field K] [CharZero K] {f g : K[X]}
    (hf : 1 < f.natDegree) (hg : 1 < g.natDegree) {x₀ y₀ : K}
    (hInf : (seqOrbit (fun _ : ℕ ↦ f) x₀ ∩ seqOrbit (fun _ : ℕ ↦ g) y₀).Infinite) :
    ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ seqIter (fun _ : ℕ ↦ f) r = seqIter (fun _ : ℕ ↦ g) s :=
  (ghiocaTuckerZieveCommonIterate_iff K).mp (ghiocaTuckerZieve_commonIterate K) f g hf hg x₀ y₀
    hInf

/-- **Equal-Degree Ghioca–Tucker–Zieve Common-Iterate Theorem** (`[GTZ08, Theorem 1.1]`): over any
field $K$ of characteristic zero, if $f, g \in K[X]$ satisfy $\deg f = \deg g > 1$ and the forward
orbits $\mathcal{O}_f(x_0)$ and $\mathcal{O}_g(y_0)$ have infinite intersection, then
$f^{\circ k} = g^{\circ k}$ for some $k \ge 1$. -/
@[megatheorem_corollary]
theorem exists_seqIter_eq_of_natDegree_eq_of_infinite_inter_seqOrbit
    {K : Type u} [Field K] [CharZero K] {f g : K[X]}
    (hf : 1 < f.natDegree) (hfg : f.natDegree = g.natDegree) {x₀ y₀ : K}
    (hInf : (seqOrbit (fun _ : ℕ ↦ f) x₀ ∩ seqOrbit (fun _ : ℕ ↦ g) y₀).Infinite) :
    ∃ k : ℕ, 1 ≤ k ∧ seqIter (fun _ : ℕ ↦ f) k = seqIter (fun _ : ℕ ↦ g) k :=
  (ghiocaTuckerZieve_commonIterate K).exists_seqIter_eq_of_natDegree_eq hf hfg hInf

/-- **Synchronized Ghioca–Tucker–Zieve Common-Iterate Theorem**: over any field $K$ of
characteristic zero, if $\deg f > 1$, $\deg g > 1$, and infinitely many $z \in K$ arise as
$f^{\circ n}(x_0) = z = g^{\circ n}(y_0)$ for a common index $n \in \mathbb{N}$, then
$f^{\circ r} = g^{\circ s}$ for some $r, s \ge 1$. -/
@[megatheorem_corollary]
theorem exists_seqIter_eq_of_infinite_sync
    {K : Type u} [Field K] [CharZero K] {f g : K[X]}
    (hf : 1 < f.natDegree) (hg : 1 < g.natDegree) {x₀ y₀ : K}
    (hInf : {z : K | ∃ n : ℕ, (seqIter (fun _ : ℕ ↦ f) n).eval x₀ = z ∧
      (seqIter (fun _ : ℕ ↦ g) n).eval y₀ = z}.Infinite) :
    ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ seqIter (fun _ : ℕ ↦ f) r = seqIter (fun _ : ℕ ↦ g) s :=
  (ghiocaTuckerZieve_commonIterate K).exists_seqIter_eq_of_infinite_sync hf hg hInf

end MegatheoremAndCorollaries

section StandardAxiomWitnesses

/-- Unequal-degree monomial base case over $\mathbb{Q}$ (proved under standard Lean axioms):
$f = X^2$ and $g = X^4$ satisfy $1 < \deg f < \deg g$, infinite orbit intersection
$\mathcal{O}_f(2) \cap \mathcal{O}_g(2)$, and $f^{\circ 2} = g^{\circ 1}$. -/
theorem infinite_inter_seqOrbit_X_sq_X_pow_four_rat :
    1 < (X ^ 2 : ℚ[X]).natDegree ∧
      1 < (X ^ 4 : ℚ[X]).natDegree ∧
      (X ^ 2 : ℚ[X]).natDegree ≠ (X ^ 4 : ℚ[X]).natDegree ∧
      (seqOrbit (fun _ : ℕ ↦ (X ^ 2 : ℚ[X])) (2 : ℚ) ∩
        seqOrbit (fun _ : ℕ ↦ (X ^ 4 : ℚ[X])) (2 : ℚ)).Infinite ∧
      seqIter (fun _ : ℕ ↦ (X ^ 2 : ℚ[X])) 2 = seqIter (fun _ : ℕ ↦ (X ^ 4 : ℚ[X])) 1 := by
  refine ⟨by simp, by simp, by simp, ?_, by simp [pow_comp]; ring⟩
  let u : ℕ → ℚ := fun n ↦ (2 : ℚ) ^ (4 ^ n)
  have hu_inj : Function.Injective u := fun m n hmn ↦ by
    have hnat : (2 ^ (4 ^ m) : ℕ) = 2 ^ (4 ^ n) := by exact_mod_cast (by simpa [u] using hmn)
    exact Nat.pow_right_injective (by decide : 1 < 4)
      (Nat.pow_right_injective (by decide : 1 < 2) hnat)
  refine (Set.infinite_range_of_injective hu_inj).mono ?_
  rintro _ ⟨n, rfl⟩
  have hpow : (2 : ℕ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; rfl
  simp only [Set.mem_inter_iff, mem_seqOrbit_iff, coe_aeval_eq_eval]
  exact ⟨⟨2 * n, by simp [u, hpow]⟩, ⟨n, by simp [u]⟩⟩

/-- Equal-degree signed monomial base case over $\mathbb{Q}$ (proved under standard Lean axioms):
the distinct degree-$3$ monomial polynomials $f = -X^3$ and $g = X^3$ satisfy
$\mathcal{O}_f(2) \cap \mathcal{O}_g(2)$ infinite and $f^{\circ 2} = g^{\circ 2}$ (with
$f^{\circ 1} \ne g^{\circ 1}$). -/
theorem infinite_inter_seqOrbit_neg_X_cube_X_cube_rat :
    1 < (-X ^ 3 : ℚ[X]).natDegree ∧
      (-X ^ 3 : ℚ[X]).natDegree = (X ^ 3 : ℚ[X]).natDegree ∧
      (-X ^ 3 : ℚ[X]) ≠ (X ^ 3 : ℚ[X]) ∧
      (seqOrbit (fun _ : ℕ ↦ (-X ^ 3 : ℚ[X])) (2 : ℚ) ∩
        seqOrbit (fun _ : ℕ ↦ (X ^ 3 : ℚ[X])) (2 : ℚ)).Infinite ∧
      seqIter (fun _ : ℕ ↦ (-X ^ 3 : ℚ[X])) 2 = seqIter (fun _ : ℕ ↦ (X ^ 3 : ℚ[X])) 2 := by
  have hneq : (-X ^ 3 : ℚ[X]) ≠ (X ^ 3 : ℚ[X]) := fun h ↦ by
    have h1 := congrArg (fun p : ℚ[X] ↦ p.eval 1) h
    norm_num at h1
  have heval2 : ∀ x : ℚ, ((-X ^ 3 : ℚ[X]).eval)^[2] x = x ^ 9 := fun x ↦ by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
      eval_neg, eval_pow, eval_X]
    ring
  have heval_even : ∀ n : ℕ, ((-X ^ 3 : ℚ[X]).eval)^[2 * n] (2 : ℚ) = (2 : ℚ) ^ (9 ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, heval2, ← pow_mul, pow_succ]
  refine ⟨by simp, by simp, hneq, ?_, by simp [pow_comp]; ring⟩
  let u : ℕ → ℚ := fun n ↦ (2 : ℚ) ^ (9 ^ n)
  have hu_inj : Function.Injective u := fun m n hmn ↦ by
    have hnat : (2 ^ (9 ^ m) : ℕ) = 2 ^ (9 ^ n) := by exact_mod_cast (by simpa [u] using hmn)
    exact Nat.pow_right_injective (by decide : 1 < 9)
      (Nat.pow_right_injective (by decide : 1 < 2) hnat)
  refine (Set.infinite_range_of_injective hu_inj).mono ?_
  rintro _ ⟨n, rfl⟩
  have hpow : (3 : ℕ) ^ (2 * n) = 9 ^ n := by rw [pow_mul]; rfl
  simp only [Set.mem_inter_iff, mem_seqOrbit_iff, coe_aeval_eq_eval]
  exact ⟨⟨2 * n, by simpa [u] using heval_even n⟩, ⟨2 * n, by simp [u, hpow]⟩⟩

/-- Quadratic ($d = 2$) witness over $\mathbb{Q}$ (proved under standard Lean axioms):
$f = X^2 + 1$ satisfies $\deg f = 2 > 1$ and $\mathcal{O}_f(0) \cap \mathcal{O}_f(1)$ is infinite
at distinct starting points $0 \ne 1$. -/
theorem infinite_inter_seqOrbit_X_sq_add_one_rat :
    (X ^ 2 + 1 : ℚ[X]).natDegree = 2 ∧
      (0 : ℚ) ≠ 1 ∧
      (seqOrbit (fun _ : ℕ ↦ (X ^ 2 + 1 : ℚ[X])) (0 : ℚ) ∩
        seqOrbit (fun _ : ℕ ↦ (X ^ 2 + 1 : ℚ[X])) (1 : ℚ)).Infinite := by
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine ⟨hdeg, by norm_num, ?_⟩
  let g : ℚ → ℚ := fun x ↦ x ^ 2 + 1
  have hg_eq : (X ^ 2 + 1 : ℚ[X]).eval = g := by ext x; simp [g]
  have hstrict : StrictMono fun n : ℕ ↦ g^[n] (1 : ℚ) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      rw [Function.iterate_succ_apply']
      have h1 : 1 ≤ g^[n] (1 : ℚ) := by
        cases n with
        | zero => norm_num
        | succ m =>
          rw [Function.iterate_succ_apply']
          change 1 ≤ (g^[m] (1 : ℚ)) ^ 2 + 1
          linarith [sq_nonneg (g^[m] (1 : ℚ))]
      change g^[n] (1 : ℚ) < (g^[n] (1 : ℚ)) ^ 2 + 1
      nlinarith
  refine (Set.infinite_range_of_injective hstrict.injective).mono ?_
  rintro _ ⟨n, rfl⟩
  simp only [Set.mem_inter_iff, mem_seqOrbit_iff, coe_aeval_eq_eval, seqIter_const_eval, hg_eq]
  refine ⟨⟨n + 1, ?_⟩, ⟨n, rfl⟩⟩
  have hstep : g (0 : ℚ) = 1 := by norm_num [g]
  rw [Function.iterate_succ_apply, hstep]

/-- Hypothesis-sharpness counterexample over $\mathbb{Q}$ for equal degree $1$: the linear
polynomials $f = 2X$ and $g = X + 1$ satisfy $\deg f = \deg g = 1$ and have infinite orbit
intersection $\mathcal{O}_f(1) \cap \mathcal{O}_g(0) \supseteq \{2^m : m \in \mathbb{N}\}$, yet
$f^{\circ r} \ne g^{\circ s}$ for all $r, s \ge 1$, proving sharpness of $\deg > 1$ in
`PaperLib.Polynomial.exists_seqIter_eq_of_natDegree_eq_of_infinite_inter_seqOrbit`. -/
theorem not_exists_seqIter_eq_two_mul_X_and_X_add_one_rat :
    (2 * X : ℚ[X]).natDegree = 1 ∧
      (X + 1 : ℚ[X]).natDegree = 1 ∧
      (seqOrbit (fun _ : ℕ ↦ (2 * X : ℚ[X])) (1 : ℚ) ∩
        seqOrbit (fun _ : ℕ ↦ (X + 1 : ℚ[X])) (0 : ℚ)).Infinite ∧
      ∀ r s : ℕ, 1 ≤ r → 1 ≤ s →
        seqIter (fun _ : ℕ ↦ (2 * X : ℚ[X])) r ≠ seqIter (fun _ : ℕ ↦ (X + 1 : ℚ[X])) s := by
  have hdeg_f : (2 * X : ℚ[X]).natDegree = 1 := by compute_degree!
  have hdeg_g : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have hf_eval : ∀ (n : ℕ) (x : ℚ), ((2 * X : ℚ[X]).eval)^[n] x = (2 : ℚ) ^ n * x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp; ring
  have hg_eval : ∀ (n : ℕ) (x : ℚ), ((X + 1 : ℚ[X]).eval)^[n] x = x + (n : ℚ) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp; ring
  refine ⟨hdeg_f, hdeg_g, ?_, fun r s _ hs heq ↦ ?_⟩
  · let u : ℕ → ℚ := fun m ↦ (2 : ℚ) ^ m
    have hu_inj : Function.Injective u := fun m n hmn ↦
      Nat.pow_right_injective (by decide : 1 < 2) (by exact_mod_cast (by simpa [u] using hmn))
    refine (Set.infinite_range_of_injective hu_inj).mono ?_
    rintro _ ⟨m, rfl⟩
    simp only [Set.mem_inter_iff, mem_seqOrbit_iff, coe_aeval_eq_eval]
    exact ⟨⟨m, by simp [u]⟩, ⟨2 ^ m, by simp [u]⟩⟩
  · have hev := congrArg (fun p : ℚ[X] ↦ p.eval 0) heq
    simp only [seqIter_const_eval, hf_eval, hg_eval, mul_zero, zero_add] at hev
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hs0 hev.symm

/-- Hypothesis-sharpness counterexample over $\mathbb{Q}$ when only one map is nonlinear:
$f = 2X$ ($\deg f = 1$) and $g = X^2$ ($\deg g = 2 > 1$) have infinite orbit intersection
$\mathcal{O}_f(1) \cap \mathcal{O}_g(2) \supseteq \{2^{2^n} : n \in \mathbb{N}\}$, yet
$f^{\circ r} \ne g^{\circ s}$ for all $r, s \ge 1$, proving that $\deg > 1$ is required on both
polynomials in `PaperLib.Polynomial.ghiocaTuckerZieve_commonIterate`. -/
theorem not_exists_seqIter_eq_two_mul_X_and_X_sq_rat :
    (2 * X : ℚ[X]).natDegree = 1 ∧
      1 < (X ^ 2 : ℚ[X]).natDegree ∧
      (seqOrbit (fun _ : ℕ ↦ (2 * X : ℚ[X])) (1 : ℚ) ∩
        seqOrbit (fun _ : ℕ ↦ (X ^ 2 : ℚ[X])) (2 : ℚ)).Infinite ∧
      ∀ r s : ℕ, 1 ≤ r → 1 ≤ s →
        seqIter (fun _ : ℕ ↦ (2 * X : ℚ[X])) r ≠ seqIter (fun _ : ℕ ↦ (X ^ 2 : ℚ[X])) s := by
  have hdeg_f : (2 * X : ℚ[X]).natDegree = 1 := by compute_degree!
  refine ⟨hdeg_f, by simp, ?_, fun r s _ hs heq ↦ ?_⟩
  · let u : ℕ → ℚ := fun n ↦ (2 : ℚ) ^ (2 ^ n)
    have hu_inj : Function.Injective u := fun m n hmn ↦ by
      have hnat : (2 ^ (2 ^ m) : ℕ) = 2 ^ (2 ^ n) := by exact_mod_cast (by simpa [u] using hmn)
      exact Nat.pow_right_injective (by decide : 1 < 2)
        (Nat.pow_right_injective (by decide : 1 < 2) hnat)
    refine (Set.infinite_range_of_injective hu_inj).mono ?_
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_inter_iff, mem_seqOrbit_iff, coe_aeval_eq_eval]
    exact ⟨⟨2 ^ n, by simp [u]⟩, ⟨n, by simp [u]⟩⟩
  · have hdeg := congrArg natDegree heq
    rw [natDegree_seqIter, natDegree_seqIter] at hdeg
    simp only [Finset.prod_const, Finset.card_range, hdeg_f, one_pow, natDegree_pow, natDegree_X,
      mul_one] at hdeg
    have hgt : 1 < 2 ^ s := Nat.one_lt_pow (by omega) (by decide)
    omega

end StandardAxiomWitnesses

end PaperLib.Polynomial
