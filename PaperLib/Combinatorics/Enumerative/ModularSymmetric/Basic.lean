module

public import PaperLib.Combinatorics.Enumerative.Bisnomial.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Modular, $\ell$-Modular, and $s$-Elementary Symmetric Polynomials

Algebraic and combinatorial foundations of three parameterized generalizations of the classical
symmetric polynomials over an arbitrary finite variable type $\sigma$ and commutative semiring $R$:
- `PaperLib.MvPolynomial.lModSymm` ($M_k^{(s,\ell)}$): degree-$k$ monomials with
  $a_i \equiv 0 \text{ or } \ell \pmod{s + 1}$;
- `PaperLib.MvPolynomial.modSymm` ($M_k^{(s)}$): degree-$k$ monomials with
  $a_i \equiv 0 \text{ or } 1 \pmod{s + 1}$;
- `PaperLib.MvPolynomial.sElemSymm` ($E_k^{(s)}$): degree-$k$ monomials with $a_i \le s$.

## Main definitions

- `PaperLib.MvPolynomial.lModSymm`: degree-$k$ $\ell$-modular symmetric polynomial $M_k^{(s,\ell)}$.
- `PaperLib.MvPolynomial.modSymm`: degree-$k$ modular symmetric polynomial $M_k^{(s)}$.
- `PaperLib.MvPolynomial.sElemSymm`: degree-$k$ $s$-elementary symmetric polynomial $E_k^{(s)}$.

## Main results

- Functoriality, symmetry, homogeneity, evaluation, and boundary values:
  `PaperLib.MvPolynomial.lModSymm_def`, `PaperLib.MvPolynomial.modSymm_def`,
  `PaperLib.MvPolynomial.sElemSymm_def`, `map_*`, `rename_*`, `*_isSymmetric`,
  `isHomogeneous_*`, `aeval_*`, `eval_*`, `*_zero_deg`, `*_of_isEmpty`.
- Special-parameter collapses and bisnomial evaluation:
  `PaperLib.MvPolynomial.modSymm_eq_lModSymm_one`, `PaperLib.MvPolynomial.modSymm_zero_eq_hsymm`,
  `PaperLib.MvPolynomial.lModSymm_zero_eq_hsymm`, `PaperLib.MvPolynomial.modSymm_one_eq_hsymm`,
  `PaperLib.MvPolynomial.lModSymm_one_one_eq_hsymm`, `PaperLib.MvPolynomial.sElemSymm_one_eq_esymm`,
  `PaperLib.MvPolynomial.sElemSymm_zero_eq`, `PaperLib.MvPolynomial.aeval_const_one_sElemSymm`,
  `PaperLib.MvPolynomial.eval_const_one_sElemSymm`.
- Coordinate peeling and three-term recurrences:
  `PaperLib.MvPolynomial.lModSymm_fin_succ`, `PaperLib.MvPolynomial.modSymm_fin_succ`,
  `PaperLib.MvPolynomial.sElemSymm_fin_succ`, `PaperLib.MvPolynomial.lModSymm_fin_succ_add_mod`,
  `PaperLib.MvPolynomial.lModSymm_fin_succ_add`, `PaperLib.MvPolynomial.lModSymm_fin_succ_of_le`,
  `PaperLib.MvPolynomial.lModSymm_fin_succ_add_of_dvd`,
  `PaperLib.MvPolynomial.modSymm_fin_succ_add`, `PaperLib.MvPolynomial.modSymm_fin_succ_of_le`.
- Classical Stirling specializations:
  `PaperLib.MvPolynomial.aeval_natSucc_esymm`, `PaperLib.MvPolynomial.eval_natSucc_esymm`,
  `PaperLib.MvPolynomial.aeval_natSucc_hsymm`, `PaperLib.MvPolynomial.eval_natSucc_hsymm`.

## References

- S. Doty and G. Walker, *Modular symmetric functions and irreducible modular representations of
  general linear groups*, J. Pure Appl. Algebra 82 (1992), 1–26,
  DOI: 10.1016/0022-4049(92)90007-3.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, DOI: 10.1093/oso/9780198534891.001.0001.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  DOI: 10.1017/CBO9780511609589.
- B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer, 2001,
  DOI: 10.1007/978-1-4757-6804-6.
-/

public section

open Finset MvPolynomial

namespace PaperLib.MvPolynomial

/-! ### 1. Definitions and Basic Properties -/

section Definitions

variable (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommSemiring R]

/-- The degree-`k` $\ell$-modular symmetric polynomial $M_k^{(s,\ell)}$ in variables indexed by
`σ` over `R`: the sum of all degree-`k` monomials $\prod_i X_i^{a_i}$ whose exponents satisfy
$a_i \equiv 0 \text{ or } \ell \pmod{s + 1}$ for every $i \in \sigma$. -/
noncomputable def lModSymm (s l k : ℕ) : MvPolynomial σ R :=
  ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter
      (fun a ↦ ∀ i, a i % (s + 1) = 0 ∨ a i % (s + 1) = l % (s + 1)),
    ∏ i, (X i : MvPolynomial σ R) ^ a i

/-- The degree-`k` modular symmetric polynomial $M_k^{(s)}$ in variables indexed by `σ` over `R`:
the sum of all degree-`k` monomials $\prod_i X_i^{a_i}$ whose exponents satisfy
$a_i \equiv 0 \text{ or } 1 \pmod{s + 1}$ for every $i \in \sigma$. -/
noncomputable def modSymm (s k : ℕ) : MvPolynomial σ R :=
  ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter
      (fun a ↦ ∀ i, a i % (s + 1) = 0 ∨ a i % (s + 1) = 1),
    ∏ i, (X i : MvPolynomial σ R) ^ a i

/-- The degree-`k` $s$-elementary (truncated) symmetric polynomial $E_k^{(s)}$ in variables
indexed by `σ` over `R`: the sum of all degree-`k` monomials $\prod_i X_i^{a_i}$ whose exponents
satisfy $a_i \le s$ for every $i \in \sigma$. -/
noncomputable def sElemSymm (s k : ℕ) : MvPolynomial σ R :=
  ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter (fun a ↦ ∀ i, a i ≤ s),
    ∏ i, (X i : MvPolynomial σ R) ^ a i

end Definitions

section PrivateHelpers

private lemma map_sum_piAntidiag_filter {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommSemiring S] (P : (σ → ℕ) → Prop) [DecidablePred P]
    (f : R →+* S) (k : ℕ) :
    map f (∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter P,
        ∏ i, (X i : MvPolynomial σ R) ^ a i) =
      ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter P,
        ∏ i, (X i : MvPolynomial σ S) ^ a i := by
  simp only [map_sum, map_prod, map_pow, map_X]

private lemma rename_sum_piAntidiag_filter {σ τ R : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [CommSemiring R] (Q : ℕ → Prop) [DecidablePred Q]
    (e : σ ≃ τ) (k : ℕ) :
    rename e
        (∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter (fun a ↦ ∀ i, Q (a i)),
          ∏ i, (X i : MvPolynomial σ R) ^ a i) =
      ∑ b ∈ (Finset.piAntidiag (Finset.univ : Finset τ) k).filter (fun b ↦ ∀ j, Q (b j)),
        ∏ j, (X j : MvPolynomial τ R) ^ b j := by
  rw [map_sum]
  refine Finset.sum_bij (fun a _ ↦ a ∘ e.symm) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at ha ⊢
    refine ⟨⟨?_, fun j _ ↦ Finset.mem_univ j⟩, fun j ↦ ha.2 (e.symm j)⟩
    rw [← ha.1.1]; exact Fintype.sum_equiv e.symm (fun j ↦ a (e.symm j)) a fun _ ↦ rfl
  · intro a₁ _ a₂ _ h; funext i; simpa using congrFun h (e i)
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hb
    refine ⟨b ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr
        ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, fun i ↦ hb.2 (e i)⟩, funext fun j ↦ by simp⟩
    rw [← hb.1.1]; exact Fintype.sum_equiv e (fun i ↦ b (e i)) b fun _ ↦ rfl
  · intro a _
    rw [map_prod]
    exact Fintype.prod_equiv e (fun i ↦ rename e ((X i : MvPolynomial σ R) ^ a i))
      (fun j ↦ (X j : MvPolynomial τ R) ^ a (e.symm j)) fun i ↦ by simp

private lemma isHomogeneous_sum_piAntidiag_filter {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (P : (σ → ℕ) → Prop) [DecidablePred P] (k : ℕ) :
    (∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter P,
      ∏ i, (X i : MvPolynomial σ R) ^ a i).IsHomogeneous k := by
  refine IsHomogeneous.sum _ _ _ fun a ha ↦ ?_
  rw [Finset.mem_filter, Finset.mem_piAntidiag] at ha
  have hprod := IsHomogeneous.prod Finset.univ (fun i ↦ (X i : MvPolynomial σ R) ^ a i) a
    fun i _ ↦ by simpa using (isHomogeneous_X R i).pow (a i)
  rwa [ha.1.1] at hprod

private lemma aeval_sum_piAntidiag_filter {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommSemiring S] [Algebra R S]
    (P : (σ → ℕ) → Prop) [DecidablePred P] (f : σ → S) (k : ℕ) :
    aeval f (∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter P,
        ∏ i, (X i : MvPolynomial σ R) ^ a i) =
      ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter P, ∏ i, f i ^ a i := by
  simp only [map_sum, map_prod, map_pow, aeval_X]

private lemma sum_piAntidiag_filter_zero {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (Q : ℕ → Prop) [DecidablePred Q] (hQ0 : Q 0) :
    (∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) 0).filter (fun a ↦ ∀ i, Q (a i)),
      ∏ i, (X i : MvPolynomial σ R) ^ a i) = 1 := by
  rw [Finset.piAntidiag_zero, Finset.filter_singleton]; simp [hQ0]

private lemma sum_piAntidiag_filter_of_isEmpty {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [IsEmpty σ] [CommSemiring R] (Q : ℕ → Prop) [DecidablePred Q] (hQ0 : Q 0) (k : ℕ) :
    (∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter (fun a ↦ ∀ i, Q (a i)),
      ∏ i, (X i : MvPolynomial σ R) ^ a i) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; exact sum_piAntidiag_filter_zero Q hQ0
  · rw [Finset.univ_eq_empty, Finset.piAntidiag_empty_of_ne_zero hk, Finset.filter_empty,
      Finset.sum_empty]

end PrivateHelpers

section BasicAPI

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

/-- Definitional unfolding of `PaperLib.MvPolynomial.lModSymm`. -/
theorem lModSymm_def (s l k : ℕ) : lModSymm σ R s l k =
    ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter
        (fun a ↦ ∀ i, a i % (s + 1) = 0 ∨ a i % (s + 1) = l % (s + 1)),
      ∏ i, (X i : MvPolynomial σ R) ^ a i := by rfl

/-- Definitional unfolding of `PaperLib.MvPolynomial.modSymm`. -/
theorem modSymm_def (s k : ℕ) : modSymm σ R s k =
    ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter
        (fun a ↦ ∀ i, a i % (s + 1) = 0 ∨ a i % (s + 1) = 1),
      ∏ i, (X i : MvPolynomial σ R) ^ a i := by rfl

/-- Definitional unfolding of `PaperLib.MvPolynomial.sElemSymm`. -/
theorem sElemSymm_def (s k : ℕ) : sElemSymm σ R s k =
    ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter (fun a ↦ ∀ i, a i ≤ s),
      ∏ i, (X i : MvPolynomial σ R) ^ a i := by rfl

/-- Mapping coefficients along `f : R →+* S` preserves `lModSymm`. -/
@[simp, grind =] theorem map_lModSymm {S : Type*} [CommSemiring S] (f : R →+* S) (s l k : ℕ) :
    map f (lModSymm σ R s l k) = lModSymm σ S s l k := map_sum_piAntidiag_filter _ f k

/-- Mapping coefficients along `f : R →+* S` preserves `modSymm`. -/
@[simp, grind =] theorem map_modSymm {S : Type*} [CommSemiring S] (f : R →+* S) (s k : ℕ) :
    map f (modSymm σ R s k) = modSymm σ S s k := map_sum_piAntidiag_filter _ f k

/-- Mapping coefficients along `f : R →+* S` preserves `sElemSymm`. -/
@[simp, grind =] theorem map_sElemSymm {S : Type*} [CommSemiring S] (f : R →+* S) (s k : ℕ) :
    map f (sElemSymm σ R s k) = sElemSymm σ S s k := map_sum_piAntidiag_filter _ f k

/-- Renaming variables along `e : σ ≃ τ` preserves `lModSymm`. -/
@[simp, grind =] theorem rename_lModSymm {τ : Type*} [Fintype τ] [DecidableEq τ] (e : σ ≃ τ)
    (s l k : ℕ) : rename e (lModSymm σ R s l k) = lModSymm τ R s l k :=
  rename_sum_piAntidiag_filter (fun m ↦ m % (s + 1) = 0 ∨ m % (s + 1) = l % (s + 1)) e k

/-- Renaming variables along `e : σ ≃ τ` preserves `modSymm`. -/
@[simp, grind =] theorem rename_modSymm {τ : Type*} [Fintype τ] [DecidableEq τ] (e : σ ≃ τ)
    (s k : ℕ) : rename e (modSymm σ R s k) = modSymm τ R s k :=
  rename_sum_piAntidiag_filter (fun m ↦ m % (s + 1) = 0 ∨ m % (s + 1) = 1) e k

/-- Renaming variables along `e : σ ≃ τ` preserves `sElemSymm`. -/
@[simp, grind =] theorem rename_sElemSymm {τ : Type*} [Fintype τ] [DecidableEq τ] (e : σ ≃ τ)
    (s k : ℕ) : rename e (sElemSymm σ R s k) = sElemSymm τ R s k :=
  rename_sum_piAntidiag_filter (fun m ↦ m ≤ s) e k

/-- The $\ell$-modular symmetric polynomial `lModSymm σ R s l k` is symmetric. -/
theorem lModSymm_isSymmetric (s l k : ℕ) : (lModSymm σ R s l k).IsSymmetric :=
  fun e ↦ rename_lModSymm e s l k

/-- The modular symmetric polynomial `modSymm σ R s k` is symmetric. -/
theorem modSymm_isSymmetric (s k : ℕ) : (modSymm σ R s k).IsSymmetric :=
  fun e ↦ rename_modSymm e s k

/-- The $s$-elementary symmetric polynomial `sElemSymm σ R s k` is symmetric. -/
theorem sElemSymm_isSymmetric (s k : ℕ) : (sElemSymm σ R s k).IsSymmetric :=
  fun e ↦ rename_sElemSymm e s k

/-- The $\ell$-modular symmetric polynomial `lModSymm σ R s l k` is homogeneous of degree `k`. -/
theorem isHomogeneous_lModSymm (s l k : ℕ) : (lModSymm σ R s l k).IsHomogeneous k :=
  isHomogeneous_sum_piAntidiag_filter _ k

/-- The modular symmetric polynomial `modSymm σ R s k` is homogeneous of degree `k`. -/
theorem isHomogeneous_modSymm (s k : ℕ) : (modSymm σ R s k).IsHomogeneous k :=
  isHomogeneous_sum_piAntidiag_filter _ k

/-- The $s$-elementary symmetric polynomial `sElemSymm σ R s k` is homogeneous of degree `k`. -/
theorem isHomogeneous_sElemSymm (s k : ℕ) : (sElemSymm σ R s k).IsHomogeneous k :=
  isHomogeneous_sum_piAntidiag_filter _ k

/-- Algebra evaluation of `lModSymm σ R s l k` at `f : σ → S`. -/
theorem aeval_lModSymm {S : Type*} [CommSemiring S] [Algebra R S] (f : σ → S) (s l k : ℕ) :
    aeval f (lModSymm σ R s l k) =
      ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter
          (fun a ↦ ∀ i, a i % (s + 1) = 0 ∨ a i % (s + 1) = l % (s + 1)), ∏ i, f i ^ a i :=
  aeval_sum_piAntidiag_filter _ f k

/-- Ring evaluation of `lModSymm σ R s l k` at `f : σ → R`. -/
theorem eval_lModSymm (f : σ → R) (s l k : ℕ) : eval f (lModSymm σ R s l k) =
    ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter
        (fun a ↦ ∀ i, a i % (s + 1) = 0 ∨ a i % (s + 1) = l % (s + 1)), ∏ i, f i ^ a i :=
  aeval_lModSymm f s l k

/-- Algebra evaluation of `modSymm σ R s k` at `f : σ → S`. -/
theorem aeval_modSymm {S : Type*} [CommSemiring S] [Algebra R S] (f : σ → S) (s k : ℕ) :
    aeval f (modSymm σ R s k) =
      ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter
          (fun a ↦ ∀ i, a i % (s + 1) = 0 ∨ a i % (s + 1) = 1), ∏ i, f i ^ a i :=
  aeval_sum_piAntidiag_filter _ f k

/-- Ring evaluation of `modSymm σ R s k` at `f : σ → R`. -/
theorem eval_modSymm (f : σ → R) (s k : ℕ) : eval f (modSymm σ R s k) =
    ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter
        (fun a ↦ ∀ i, a i % (s + 1) = 0 ∨ a i % (s + 1) = 1), ∏ i, f i ^ a i :=
  aeval_modSymm f s k

/-- Algebra evaluation of `sElemSymm σ R s k` at `f : σ → S`. -/
theorem aeval_sElemSymm {S : Type*} [CommSemiring S] [Algebra R S] (f : σ → S) (s k : ℕ) :
    aeval f (sElemSymm σ R s k) =
      ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter (fun a ↦ ∀ i, a i ≤ s),
        ∏ i, f i ^ a i :=
  aeval_sum_piAntidiag_filter _ f k

/-- Ring evaluation of `sElemSymm σ R s k` at `f : σ → R`. -/
theorem eval_sElemSymm (f : σ → R) (s k : ℕ) : eval f (sElemSymm σ R s k) =
    ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset σ) k).filter (fun a ↦ ∀ i, a i ≤ s),
      ∏ i, f i ^ a i :=
  aeval_sElemSymm f s k

/-- At degree `0`, `lModSymm σ R s l 0 = 1`. -/
@[simp, grind =] theorem lModSymm_zero_deg (s l : ℕ) : lModSymm σ R s l 0 = 1 := by
  rw [lModSymm_def]; exact sum_piAntidiag_filter_zero
    (fun m ↦ m % (s + 1) = 0 ∨ m % (s + 1) = l % (s + 1)) (Or.inl (Nat.zero_mod _))

/-- At degree `0`, `modSymm σ R s 0 = 1`. -/
@[simp, grind =] theorem modSymm_zero_deg (s : ℕ) : modSymm σ R s 0 = 1 := by
  rw [modSymm_def]; exact sum_piAntidiag_filter_zero
    (fun m ↦ m % (s + 1) = 0 ∨ m % (s + 1) = 1) (Or.inl (Nat.zero_mod _))

/-- At degree `0`, `sElemSymm σ R s 0 = 1`. -/
@[simp, grind =] theorem sElemSymm_zero_deg (s : ℕ) : sElemSymm σ R s 0 = 1 := by
  rw [sElemSymm_def]; exact sum_piAntidiag_filter_zero (fun m ↦ m ≤ s) (Nat.zero_le s)

/-- Over an empty variable type `σ`, `lModSymm σ R s l k` is `1` at `k = 0` and `0` otherwise. -/
theorem lModSymm_of_isEmpty [IsEmpty σ] (s l k : ℕ) :
    lModSymm σ R s l k = if k = 0 then 1 else 0 := by
  rw [lModSymm_def]; exact sum_piAntidiag_filter_of_isEmpty
    (fun m ↦ m % (s + 1) = 0 ∨ m % (s + 1) = l % (s + 1)) (Or.inl (Nat.zero_mod _)) k

/-- Over an empty variable type `σ`, `modSymm σ R s k` is `1` at `k = 0` and `0` otherwise. -/
theorem modSymm_of_isEmpty [IsEmpty σ] (s k : ℕ) :
    modSymm σ R s k = if k = 0 then 1 else 0 := by
  rw [modSymm_def]; exact sum_piAntidiag_filter_of_isEmpty
    (fun m ↦ m % (s + 1) = 0 ∨ m % (s + 1) = 1) (Or.inl (Nat.zero_mod _)) k

/-- Over an empty variable type `σ`, `sElemSymm σ R s k` is `1` at `k = 0` and `0` otherwise. -/
theorem sElemSymm_of_isEmpty [IsEmpty σ] (s k : ℕ) :
    sElemSymm σ R s k = if k = 0 then 1 else 0 := by
  rw [sElemSymm_def]; exact sum_piAntidiag_filter_of_isEmpty (fun m ↦ m ≤ s) (Nat.zero_le s) k

/-- `modSymm` coincides with `lModSymm` at `l = 1` for all `s, k : ℕ`. -/
theorem modSymm_eq_lModSymm_one (s k : ℕ) : modSymm σ R s k = lModSymm σ R s 1 k := by
  rw [modSymm_def, lModSymm_def]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_piAntidiag]
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Nat.mod_one]
  · rw [Nat.mod_eq_of_lt (by omega : 1 < s + 1)]

/-- At `s = 0`, `modSymm σ R 0 k` reduces to `hsymm σ R k`. -/
theorem modSymm_zero_eq_hsymm (k : ℕ) : modSymm σ R 0 k = hsymm σ R k := by
  rw [modSymm_def, TauCeti.hsymm_eq_sum_piAntidiag]; congr 1; ext a; simp [Nat.mod_one]

/-- At `s = 0`, `lModSymm σ R 0 l k` reduces to `hsymm σ R k`. -/
theorem lModSymm_zero_eq_hsymm (l k : ℕ) : lModSymm σ R 0 l k = hsymm σ R k := by
  rw [lModSymm_def, TauCeti.hsymm_eq_sum_piAntidiag]; congr 1; ext a; simp [Nat.mod_one]

/-- At `s = 1`, `modSymm σ R 1 k` coincides with `hsymm σ R k`. -/
theorem modSymm_one_eq_hsymm (k : ℕ) : modSymm σ R 1 k = hsymm σ R k := by
  rw [modSymm_def, TauCeti.hsymm_eq_sum_piAntidiag]
  congr 1; ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro _ i; exact Nat.mod_two_eq_zero_or_one (a i)

/-- At `s = 1` and `l = 1`, `lModSymm σ R 1 1 k` coincides with `hsymm σ R k`. -/
theorem lModSymm_one_one_eq_hsymm (k : ℕ) : lModSymm σ R 1 1 k = hsymm σ R k := by
  rw [← modSymm_eq_lModSymm_one, modSymm_one_eq_hsymm]

/-- At `s = 1`, `sElemSymm σ R 1 k` coincides with `esymm σ R k`. -/
theorem sElemSymm_one_eq_esymm (k : ℕ) : sElemSymm σ R 1 k = esymm σ R k := by
  rw [sElemSymm_def, esymm]; symm
  refine Finset.sum_bij (fun t _ i ↦ if i ∈ t then 1 else 0) ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_powersetCard] at ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨by simp [ht.2],
      fun _ _ ↦ Finset.mem_univ _⟩, fun i ↦ by dsimp only; split_ifs <;> omega⟩
  · intro t₁ _ t₂ _ h; ext i; have hi := congrFun h i
    by_cases h1 : i ∈ t₁ <;> by_cases h2 : i ∈ t₂ <;> simp [h1, h2] at hi ⊢
  · intro a ha; rw [Finset.mem_filter, Finset.mem_piAntidiag] at ha
    refine ⟨Finset.univ.filter (fun i ↦ a i = 1),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, funext fun i ↦ ?_⟩
    · rw [Finset.card_filter, ← ha.1.1]
      exact Finset.sum_congr rfl fun i _ ↦ by have hi := ha.2 i; split_ifs <;> omega
    · have hi := ha.2 i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
  · intro t _
    have hprod : ∏ i : σ, (X i : MvPolynomial σ R) ^ (if i ∈ t then 1 else 0) =
        ∏ i ∈ Finset.univ, if i ∈ t then (X i : MvPolynomial σ R) else 1 :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hprod, Finset.prod_ite_mem, Finset.univ_inter]

/-- At `s = 0`, `sElemSymm σ R 0 k` vanishes for `k ≠ 0` and equals `1` for `k = 0`. -/
@[simp, grind =] theorem sElemSymm_zero_eq (k : ℕ) :
    sElemSymm σ R 0 k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; exact sElemSymm_zero_deg 0
  · rw [sElemSymm_def]; refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at ha
    exact absurd (ha.1.1 ▸ Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (ha.2 i)) hk

/-- Evaluating `sElemSymm σ R s k` at `1` gives
`PaperLib.Combinatorics.bisnomial (Fintype.card σ) k s`. -/
theorem aeval_const_one_sElemSymm {S : Type*} [CommSemiring S] [Algebra R S] (s k : ℕ) :
    aeval (fun _ : σ ↦ (1 : S)) (sElemSymm σ R s k) =
      (PaperLib.Combinatorics.bisnomial (Fintype.card σ) k s : S) := by
  rw [aeval_sElemSymm]
  have hset : (Finset.piAntidiag (Finset.univ : Finset σ) k).filter (fun a ↦ ∀ i, a i ≤ s) =
      Combinatorics.boundedWeakCompositions (fun _ : σ ↦ s) k := by
    ext a; simp [Finset.mem_piAntidiag, Combinatorics.mem_boundedWeakCompositions_iff, and_comm]
  have hcard : #(Combinatorics.boundedWeakCompositions (fun _ : σ ↦ s) k) =
      PaperLib.Combinatorics.bisnomial (Fintype.card σ) k s := by
    rw [PaperLib.Combinatorics.bisnomial_def, ← PaperLib.Combinatorics.boundedCompCount_def]
    exact (PaperLib.Combinatorics.boundedCompCount_equiv (Fintype.equivFin σ).symm
      (fun _ ↦ s) k).symm
  simp [hset, hcard]

/-- Ring evaluation of `sElemSymm σ R s k` at `1` gives
`PaperLib.Combinatorics.bisnomial (Fintype.card σ) k s`. -/
theorem eval_const_one_sElemSymm (s k : ℕ) : eval (fun _ : σ ↦ (1 : R)) (sElemSymm σ R s k) =
    (PaperLib.Combinatorics.bisnomial (Fintype.card σ) k s : R) := aeval_const_one_sElemSymm s k

end BasicAPI

/-! ### 2. Coordinate Peeling and Modular Recurrences on `Fin (n + 1)` -/

section Recurrences

private lemma sum_piAntidiag_filter_fin_succ {R : Type*} [CommSemiring R]
    (Q : ℕ → Prop) [DecidablePred Q] (n k : ℕ) :
    (∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) k).filter
        (fun a ↦ ∀ i, Q (a i)),
      ∏ i, (X i : MvPolynomial (Fin (n + 1)) R) ^ a i) =
      ∑ j ∈ (Finset.range (k + 1)).filter Q,
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ j *
          rename Fin.castSucc
            (∑ b ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) (k - j)).filter
                (fun b ↦ ∀ i, Q (b i)),
              ∏ i, (X i : MvPolynomial (Fin n) R) ^ b i) := by
  have hrhs :
      ∑ j ∈ (Finset.range (k + 1)).filter Q,
          (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ j *
            rename Fin.castSucc
              (∑ b ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) (k - j)).filter
                  (fun b ↦ ∀ i, Q (b i)),
                ∏ i, (X i : MvPolynomial (Fin n) R) ^ b i) =
        ∑ p ∈ ((Finset.range (k + 1)).filter Q).sigma
            (fun j ↦ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) (k - j)).filter
              (fun b ↦ ∀ i, Q (b i))),
          (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ p.1 *
            ∏ i : Fin n, (X (Fin.castSucc i) : MvPolynomial (Fin (n + 1)) R) ^ p.2 i := by
    simp only [map_sum, map_prod, map_pow, rename_X, Finset.mul_sum]; rw [Finset.sum_sigma']
  rw [hrhs]
  refine Finset.sum_nbij' (fun a ↦ ⟨a (Fin.last n), fun i ↦ a (Fin.castSucc i)⟩)
    (fun p ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_ (fun a _ ↦ by rw [Fin.prod_univ_castSucc, mul_comm])
  · intro a ha; rw [Finset.mem_filter, Finset.mem_piAntidiag] at ha
    have hsum : (∑ i : Fin n, a (Fin.castSucc i)) + a (Fin.last n) = k := by
      simpa [Fin.sum_univ_castSucc] using ha.1.1
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ha.2 (Fin.last n)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr
        ⟨by dsimp only; omega, fun _ _ ↦ Finset.mem_univ _⟩, fun i ↦ ha.2 (Fin.castSucc i)⟩⟩
  · intro p hp; rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_filter,
      Finset.mem_piAntidiag] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [hp.2.1.1]
      exact Nat.sub_add_cancel (Nat.lt_succ_iff.mp hp.1.1)
    · intro i; refine Fin.lastCases (by simpa using hp.1.2) (fun m ↦ by simpa using hp.2.2 m) i
  · intro a _; ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  · rintro ⟨j, b⟩ _; ext <;> simp

private lemma sum_filter_range_add_shift {R : Type*} [CommSemiring R] {n : ℕ}
    (F : ℕ → MvPolynomial (Fin n) R) (Q : ℕ → Prop) [DecidablePred Q]
    (s k : ℕ) (hQ : ∀ j, Q (j + (s + 1)) ↔ Q j) :
    (∑ j ∈ (Finset.range (k + s + 1 + 1)).filter Q,
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ j *
        rename Fin.castSucc (F (k + s + 1 - j))) =
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (s + 1) *
          (∑ a ∈ (Finset.range (k + 1)).filter Q,
            (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ a *
              rename Fin.castSucc (F (k - a))) +
        ∑ j ∈ (Finset.range (s + 1)).filter Q,
          (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ j *
            rename Fin.castSucc (F (k + s + 1 - j)) := by
  have hS : (Finset.range (k + s + 1 + 1)).filter Q = (Finset.range (s + 1)).filter Q ∪
      ((Finset.range (k + 1)).filter Q).image (· + (s + 1)) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hQj⟩; rcases lt_or_ge j (s + 1) with hlt | hge
      · exact Or.inl ⟨hlt, hQj⟩
      · refine Or.inr ⟨j - (s + 1), ⟨by omega, ?_⟩, by omega⟩
        have hsub : j = j - (s + 1) + (s + 1) := by omega
        rwa [hsub, hQ] at hQj
    · rintro (⟨hj, hQj⟩ | ⟨a, ⟨ha, hQa⟩, rfl⟩)
      · exact ⟨by omega, hQj⟩
      · exact ⟨by omega, (hQ a).mpr hQa⟩
  have hdisj : Disjoint ((Finset.range (s + 1)).filter Q)
      (((Finset.range (k + 1)).filter Q).image (· + (s + 1))) := by
    rw [Finset.disjoint_left]; intro x hx hxi
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_image] at hxi; rcases hxi with ⟨a, _, rfl⟩; omega
  rw [hS, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h)]
  have hmap :
      (∑ a ∈ (Finset.range (k + 1)).filter Q,
          (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (a + (s + 1)) *
            rename Fin.castSucc (F (k + s + 1 - (a + (s + 1))))) =
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (s + 1) *
          ∑ a ∈ (Finset.range (k + 1)).filter Q,
            (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ a *
              rename Fin.castSucc (F (k - a)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show k + s + 1 - (a + (s + 1)) = k - a by omega, pow_add]; ring
  rw [hmap]; exact add_comm _ _

private lemma sum_piAntidiag_filter_fin_succ_three_term {R : Type*} [CommSemiring R] {n : ℕ}
    (F : ℕ → MvPolynomial (Fin n) R) (s r k : ℕ) (hr0 : 0 < r) (hrs : r < s + 1) :
    (∑ j ∈ (Finset.range (k + s + 1 + 1)).filter
        (fun j ↦ j % (s + 1) = 0 ∨ j % (s + 1) = r),
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ j *
        rename Fin.castSucc (F (k + s + 1 - j))) =
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (s + 1) *
          (∑ a ∈ (Finset.range (k + 1)).filter (fun j ↦ j % (s + 1) = 0 ∨ j % (s + 1) = r),
            (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ a *
              rename Fin.castSucc (F (k - a))) +
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ r *
          rename Fin.castSucc (F (k + s + 1 - r)) +
        rename Fin.castSucc (F (k + s + 1)) := by
  let Q : ℕ → Prop := fun j ↦ j % (s + 1) = 0 ∨ j % (s + 1) = r
  have hlow : (Finset.range (s + 1)).filter Q = {0, r} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Q]
    constructor
    · rintro ⟨hj, hQj⟩; rw [Nat.mod_eq_of_lt hj] at hQj; exact hQj
    · rintro (rfl | rfl)
      · exact ⟨Nat.succ_pos s, Or.inl (Nat.zero_mod _)⟩
      · exact ⟨hrs, Or.inr (Nat.mod_eq_of_lt hrs)⟩
  rw [sum_filter_range_add_shift F Q s k (fun j ↦ by simp [Q, Nat.add_mod_right]),
    hlow, Finset.sum_pair (ne_of_lt hr0), pow_zero, one_mul, Nat.sub_zero]; ring

private lemma sum_piAntidiag_filter_fin_succ_two_term {R : Type*} [CommSemiring R] {n : ℕ}
    (F : ℕ → MvPolynomial (Fin n) R) (s k : ℕ) :
    (∑ j ∈ (Finset.range (k + s + 1 + 1)).filter (fun j ↦ j % (s + 1) = 0),
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ j *
        rename Fin.castSucc (F (k + s + 1 - j))) =
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (s + 1) *
          (∑ a ∈ (Finset.range (k + 1)).filter (fun j ↦ j % (s + 1) = 0),
            (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ a *
              rename Fin.castSucc (F (k - a))) +
        rename Fin.castSucc (F (k + s + 1)) := by
  let Q : ℕ → Prop := fun j ↦ j % (s + 1) = 0
  have hlow : (Finset.range (s + 1)).filter Q = {0} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Q]
    constructor
    · rintro ⟨hj, hQj⟩; rwa [Nat.mod_eq_of_lt hj] at hQj
    · rintro rfl; exact ⟨Nat.succ_pos s, Nat.zero_mod _⟩
  rw [sum_filter_range_add_shift F Q s k (fun j ↦ by simp [Q, Nat.add_mod_right]),
    hlow, Finset.sum_singleton, pow_zero, one_mul, Nat.sub_zero]

variable {R : Type*} [CommSemiring R]

/-- Coordinate peeling on `Fin (n + 1)` for `lModSymm`, summing over the exponent `j` of the last
variable `X (Fin.last n)`. -/
theorem lModSymm_fin_succ (n s l k : ℕ) :
    lModSymm (Fin (n + 1)) R s l k =
      ∑ j ∈ (Finset.range (k + 1)).filter
          (fun j ↦ j % (s + 1) = 0 ∨ j % (s + 1) = l % (s + 1)),
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ j *
          rename Fin.castSucc (lModSymm (Fin n) R s l (k - j)) := by
  rw [lModSymm_def]; simp_rw [lModSymm_def]
  convert sum_piAntidiag_filter_fin_succ (R := R)
    (fun j ↦ j % (s + 1) = 0 ∨ j % (s + 1) = l % (s + 1)) n k

/-- Coordinate peeling on `Fin (n + 1)` for `modSymm`, summing over the exponent `j` of the last
variable `X (Fin.last n)`. -/
theorem modSymm_fin_succ (n s k : ℕ) :
    modSymm (Fin (n + 1)) R s k =
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ j % (s + 1) = 0 ∨ j % (s + 1) = 1),
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ j *
          rename Fin.castSucc (modSymm (Fin n) R s (k - j)) := by
  rw [modSymm_def]; simp_rw [modSymm_def]
  convert sum_piAntidiag_filter_fin_succ (R := R)
    (fun j ↦ j % (s + 1) = 0 ∨ j % (s + 1) = 1) n k

/-- Coordinate peeling on `Fin (n + 1)` for `sElemSymm`, summing over `0 ≤ j ≤ min s k`. -/
theorem sElemSymm_fin_succ (n s k : ℕ) :
    sElemSymm (Fin (n + 1)) R s k =
      ∑ j ∈ Finset.range (min s k + 1),
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ j *
          rename Fin.castSucc (sElemSymm (Fin n) R s (k - j)) := by
  have hfilt : (Finset.range (k + 1)).filter (fun j ↦ j ≤ s) = Finset.range (min s k + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [sElemSymm_def, ← hfilt]; simp_rw [sElemSymm_def]
  convert sum_piAntidiag_filter_fin_succ (R := R) (fun j ↦ j ≤ s) n k

/-- General three-term modular recurrence for `lModSymm` whenever `l % (s + 1) ≠ 0`. -/
theorem lModSymm_fin_succ_add_mod {s l : ℕ} (hl : l % (s + 1) ≠ 0) (n k : ℕ) :
    lModSymm (Fin (n + 1)) R s l (k + s + 1) =
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (s + 1) *
          lModSymm (Fin (n + 1)) R s l k +
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (l % (s + 1)) *
          rename Fin.castSucc (lModSymm (Fin n) R s l (k + s + 1 - l % (s + 1))) +
        rename Fin.castSucc (lModSymm (Fin n) R s l (k + s + 1)) := by
  rw [lModSymm_fin_succ, lModSymm_fin_succ (n := n) (s := s) (l := l) (k := k)]
  exact sum_piAntidiag_filter_fin_succ_three_term (fun m ↦ lModSymm (Fin n) R s l m)
    s (l % (s + 1)) k (Nat.pos_of_ne_zero hl) (Nat.mod_lt l (Nat.succ_pos s))

/-- Three-term modular recurrence for `lModSymm` when `1 ≤ l ≤ s`. -/
theorem lModSymm_fin_succ_add {s l : ℕ} (hl1 : 1 ≤ l) (hls : l ≤ s) (n k : ℕ) :
    lModSymm (Fin (n + 1)) R s l (k + s + 1) =
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (s + 1) *
          lModSymm (Fin (n + 1)) R s l k +
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ l *
          rename Fin.castSucc (lModSymm (Fin n) R s l (k + s + 1 - l)) +
        rename Fin.castSucc (lModSymm (Fin n) R s l (k + s + 1)) := by
  have hmod : l % (s + 1) = l := Nat.mod_eq_of_lt (by omega)
  have hne : l % (s + 1) ≠ 0 := by omega
  simpa [hmod] using lModSymm_fin_succ_add_mod (R := R) hne n k

/-- Three-term modular recurrence for `lModSymm` in the `s + 1 ≤ k` subtraction form
(`1 ≤ l ≤ s`). -/
theorem lModSymm_fin_succ_of_le {s l : ℕ} (hl1 : 1 ≤ l) (hls : l ≤ s) (n : ℕ)
    {k : ℕ} (hk : s + 1 ≤ k) :
    lModSymm (Fin (n + 1)) R s l k =
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (s + 1) *
          lModSymm (Fin (n + 1)) R s l (k - (s + 1)) +
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ l *
          rename Fin.castSucc (lModSymm (Fin n) R s l (k - l)) +
        rename Fin.castSucc (lModSymm (Fin n) R s l k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := lModSymm_fin_succ_add (R := R) hl1 hls n m
  simpa [show m + (s + 1) = m + s + 1 by omega, show m + s + 1 - (s + 1) = m by omega] using h

/-- Two-term recurrence for `lModSymm` in the degenerate residue case `(s + 1) ∣ l`. -/
theorem lModSymm_fin_succ_add_of_dvd {s l : ℕ} (hdvd : s + 1 ∣ l) (n k : ℕ) :
    lModSymm (Fin (n + 1)) R s l (k + s + 1) =
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (s + 1) *
          lModSymm (Fin (n + 1)) R s l k +
        rename Fin.castSucc (lModSymm (Fin n) R s l (k + s + 1)) := by
  have hmod0 : l % (s + 1) = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  rw [lModSymm_fin_succ, lModSymm_fin_succ (n := n) (s := s) (l := l) (k := k)]
  simp only [hmod0, or_self]
  exact sum_piAntidiag_filter_fin_succ_two_term (fun m ↦ lModSymm (Fin n) R s l m) s k

/-- Three-term modular recurrence for `modSymm` (`1 ≤ s`):
`modSymm (Fin (n + 1)) R s (k + s + 1) = X (Fin.last n) ^ (s + 1) * modSymm (Fin (n + 1)) R s k
  + X (Fin.last n) * rename Fin.castSucc (modSymm (Fin n) R s (k + s))
  + rename Fin.castSucc (modSymm (Fin n) R s (k + s + 1))`. -/
theorem modSymm_fin_succ_add {s : ℕ} (hs : 1 ≤ s) (n k : ℕ) :
    modSymm (Fin (n + 1)) R s (k + s + 1) =
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (s + 1) *
          modSymm (Fin (n + 1)) R s k +
        X (Fin.last n) * rename Fin.castSucc (modSymm (Fin n) R s (k + s)) +
        rename Fin.castSucc (modSymm (Fin n) R s (k + s + 1)) := by
  simp only [modSymm_eq_lModSymm_one]; simpa using lModSymm_fin_succ_add (R := R) le_rfl hs n k

/-- Three-term modular recurrence for `modSymm` in the `s + 1 ≤ k` subtraction form (`1 ≤ s`). -/
theorem modSymm_fin_succ_of_le {s : ℕ} (hs : 1 ≤ s) (n : ℕ) {k : ℕ} (hk : s + 1 ≤ k) :
    modSymm (Fin (n + 1)) R s k =
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (s + 1) *
          modSymm (Fin (n + 1)) R s (k - (s + 1)) +
        X (Fin.last n) * rename Fin.castSucc (modSymm (Fin n) R s (k - 1)) +
        rename Fin.castSucc (modSymm (Fin n) R s k) := by
  simp only [modSymm_eq_lModSymm_one]; simpa using lModSymm_fin_succ_of_le (R := R) le_rfl hs n hk

end Recurrences

/-! ### 3. Classical Stirling Evaluation Identities -/

section StirlingEval

private lemma eval_natCast_lift {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (p : MvPolynomial (Fin n) ℕ) :
    aeval (fun i : Fin n ↦ ((i : ℕ) + 1 : S)) (map (Nat.castRingHom R) p) =
      (eval (fun i : Fin n ↦ (i : ℕ) + 1) p : S) := by
  have hcomp : (algebraMap R S).comp (Nat.castRingHom R) = Nat.castRingHom S :=
    RingHom.ext fun m ↦ by simp
  have hval : (fun i : Fin n ↦ ((i : ℕ) + 1 : S)) =
      (Nat.castRingHom S) ∘ (fun i : Fin n ↦ (i : ℕ) + 1) := funext fun i ↦ by simp
  rw [aeval_def, eval₂_map, hcomp, ← eval_map, hval, ← map_eval (Nat.castRingHom S)]; simp

private lemma eval_natSucc_esymm_nat (n k : ℕ) :
    eval (fun i : Fin n ↦ (i : ℕ) + 1) (esymm (Fin n) ℕ k) =
      if k ≤ n then (n + 1).stirlingFirst (n + 1 - k) else 0 := by
  rw [← aeval_eq_eval, aeval_esymm_eq_multiset_esymm]
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [Nat.stirlingFirst_self]
    | succ k =>
      simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero,
        Multiset.esymm_of_card_lt (by simp : (0 : Multiset ℕ).card < k + 1)]; simp
  | succ n ih =>
    have huniv : (Finset.univ : Finset (Fin (n + 1))).val =
        Fin.last n ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.castSucc := by
      have hset : (Finset.univ : Finset (Fin (n + 1))) =
          insert (Fin.last n) ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) := by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.castSucc_ne_last]) i
      rw [hset, Finset.insert_val_of_notMem (by simp [Finset.mem_map])]; simp [Finset.map_val]
    have hmap : ((Finset.univ : Finset (Fin (n + 1))).val.map fun i : Fin (n + 1) ↦ (i : ℕ) + 1) =
        (n + 1) ::ₘ ((Finset.univ : Finset (Fin n)).val.map fun i : Fin n ↦ (i : ℕ) + 1) := by
      rw [huniv, Multiset.map_cons, Multiset.map_map]; simp
    rw [hmap]
    cases k with
    | zero => simp [Nat.stirlingFirst_self]
    | succ k =>
      rw [Multiset.esymm_cons, ih (k + 1), ih k]
      rcases lt_trichotomy k n with hlt | rfl | hgt
      · simp only [show k + 1 ≤ n from hlt, le_of_lt hlt, show k + 1 ≤ n + 1 by omega, ↓reduceIte]
        rw [show n + 1 - k = (n - k) + 1 by omega, show n + 1 - (k + 1) = n - k by omega,
          show n + 1 + 1 - (k + 1) = (n - k) + 1 by omega]
        conv_rhs => rw [Nat.stirlingFirst_succ_succ]
        ring
      · simp only [Nat.lt_succ_self, not_le_of_gt, le_refl, ↓reduceIte]
        rw [show k + 1 - k = 1 by omega, show k + 1 + 1 - (k + 1) = 1 by omega, zero_add,
          Nat.stirlingFirst_one_right, Nat.stirlingFirst_one_right, Nat.factorial_succ]
      · simp only [show ¬ k + 1 ≤ n by omega, show ¬ k ≤ n by omega,
          show ¬ k + 1 ≤ n + 1 by omega, ↓reduceIte, mul_zero, add_zero]

private lemma hsymm_fin_succ {R : Type*} [CommSemiring R] (n k : ℕ) :
    hsymm (Fin (n + 1)) R (k + 1) =
      X (Fin.last n) * hsymm (Fin (n + 1)) R k +
        rename Fin.castSucc (hsymm (Fin n) R (k + 1)) := by
  have h1 := TauCeti.mk_hsymm_eq_prod_mk_pow (σ := Fin (n + 1)) R
  have h0 := TauCeti.mk_hsymm_eq_prod_mk_pow (σ := Fin n) R
  have hgeom : (PowerSeries.mk fun m ↦ (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ m) =
      1 + PowerSeries.C (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) * PowerSeries.X *
        (PowerSeries.mk fun m ↦ (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ m) := by
    ext m; cases m with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_add, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ']
  have hmap : PowerSeries.map (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
        (PowerSeries.mk fun m ↦ hsymm (Fin n) R m) =
      ∏ i : Fin n, PowerSeries.mk fun m ↦
        (X (Fin.castSucc i) : MvPolynomial (Fin (n + 1)) R) ^ m := by
    rw [h0, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ext m; simp [PowerSeries.coeff_map]
  have hser : PowerSeries.mk (fun m ↦ hsymm (Fin (n + 1)) R m) =
      PowerSeries.map (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
          (PowerSeries.mk fun m ↦ hsymm (Fin n) R m) +
        PowerSeries.C (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) * PowerSeries.X *
          PowerSeries.mk (fun m ↦ hsymm (Fin (n + 1)) R m) := by
    conv_lhs => rw [h1, Fin.prod_univ_castSucc, hgeom, mul_add, mul_one, ← hmap]
    congr 1
    rw [show (PowerSeries.map (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom)
        (PowerSeries.mk fun m ↦ hsymm (Fin n) R m) *
        (PowerSeries.C (X (Fin.last n)) * PowerSeries.X *
          PowerSeries.mk fun m ↦ X (Fin.last n) ^ m) =
        PowerSeries.C (X (Fin.last n)) * PowerSeries.X *
          ((∏ i : Fin n, PowerSeries.mk fun m ↦
            (X (Fin.castSucc i) : MvPolynomial (Fin (n + 1)) R) ^ m) *
            PowerSeries.mk fun m ↦ X (Fin.last n) ^ m) by rw [hmap]; ring,
      ← Fin.prod_univ_castSucc (f := fun i : Fin (n + 1) ↦
        PowerSeries.mk fun m ↦ (X i : MvPolynomial (Fin (n + 1)) R) ^ m), ← h1]
  simpa only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    add_comm] using congrArg (PowerSeries.coeff (k + 1)) hser

private lemma eval_natSucc_hsymm_nat (n k : ℕ) :
    eval (fun i : Fin n ↦ (i : ℕ) + 1) (hsymm (Fin n) ℕ k) = (n + k).stirlingSecond n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      have hempty : (Finset.univ : Finset (Sym (Fin 0) (k + 1))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro s _
        obtain ⟨i, _⟩ := Multiset.card_pos_iff_exists_mem.mp
          (by simp : 0 < (s : Multiset (Fin 0)).card)
        exact Fin.elim0 i
      simp [hsymm]
  | succ n ihn =>
    induction k with
    | zero => simp [Nat.stirlingSecond_self]
    | succ k ihk =>
      rw [hsymm_fin_succ, eval_add, eval_mul, eval_X, Fin.val_last, ihk]
      have hcast : eval (fun i : Fin (n + 1) ↦ (i : ℕ) + 1)
            (rename Fin.castSucc (hsymm (Fin n) ℕ (k + 1))) =
          eval (fun i : Fin n ↦ (i : ℕ) + 1) (hsymm (Fin n) ℕ (k + 1)) := by
        rw [eval_rename]; rfl
      rw [hcast, ihn (k + 1), show (n + 1) + (k + 1) = (n + k + 1) + 1 by omega,
        Nat.stirlingSecond_succ_succ, show n + (k + 1) = n + k + 1 by omega,
        show (n + 1) + k = n + k + 1 by omega]

/-- Classical Stirling specialization of the elementary symmetric polynomials over any commutative
semiring $R$ and $R$-algebra $S$:
$e_k(1, 2, \dots, n) = \genfrac{[}{]}{0pt}{}{n + 1}{n + 1 - k}$ for $k \le n$ and $0$ for
$n < k$. -/
theorem aeval_natSucc_esymm {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (n k : ℕ) : aeval (fun i : Fin n ↦ ((i : ℕ) + 1 : S)) (esymm (Fin n) R k) =
      if k ≤ n then ((n + 1).stirlingFirst (n + 1 - k) : S) else 0 := by
  rw [show esymm (Fin n) R k = map (Nat.castRingHom R) (esymm (Fin n) ℕ k) by rw [map_esymm],
    eval_natCast_lift, eval_natSucc_esymm_nat]; split_ifs <;> simp

/-- Ring evaluation specialization of the elementary symmetric polynomials at $(1, 2, \dots, n)$
over any commutative semiring $R$. -/
theorem eval_natSucc_esymm {R : Type*} [CommSemiring R] (n k : ℕ) :
    eval (fun i : Fin n ↦ ((i : ℕ) + 1 : R)) (esymm (Fin n) R k) =
      if k ≤ n then ((n + 1).stirlingFirst (n + 1 - k) : R) else 0 := aeval_natSucc_esymm n k

/-- Classical Stirling specialization of the complete homogeneous symmetric polynomials over any
commutative semiring $R$ and $R$-algebra $S$:
$h_k(1, 2, \dots, n) = \genfrac{\{}{\}}{0pt}{}{n + k}{n}$. -/
theorem aeval_natSucc_hsymm {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (n k : ℕ) : aeval (fun i : Fin n ↦ ((i : ℕ) + 1 : S)) (hsymm (Fin n) R k) =
      ((n + k).stirlingSecond n : S) := by
  rw [show hsymm (Fin n) R k = map (Nat.castRingHom R) (hsymm (Fin n) ℕ k) by rw [map_hsymm],
    eval_natCast_lift, eval_natSucc_hsymm_nat]

/-- Ring evaluation specialization of the complete homogeneous symmetric polynomials at
$(1, 2, \dots, n)$ over any commutative semiring $R$. -/
theorem eval_natSucc_hsymm {R : Type*} [CommSemiring R] (n k : ℕ) :
    eval (fun i : Fin n ↦ ((i : ℕ) + 1 : R)) (hsymm (Fin n) R k) =
      ((n + k).stirlingSecond n : R) := aeval_natSucc_hsymm n k

end StirlingEval

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

private lemma modSymm_fin_one_int (s k : ℕ) : modSymm (Fin 1) ℤ s k =
    if k % (s + 1) = 0 ∨ k % (s + 1) = 1 then (X 0 : MvPolynomial (Fin 1) ℤ) ^ k else 0 := by
  rw [modSymm_def]
  have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) k = {fun _ : Fin 1 ↦ k} := by
    ext a; rw [Finset.mem_piAntidiag, Finset.mem_singleton, funext_iff, Fin.forall_fin_one]; simp
  rw [hpi, Finset.filter_singleton]; simp only [Fin.forall_fin_one]; split_ifs <;> simp

private lemma hsymm_fin_two_two_int : hsymm (Fin 2) ℤ 2 =
    (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
  rw [hsymm_fin_succ, hsymm_one, Fin.sum_univ_two, ← modSymm_one_eq_hsymm, modSymm_fin_one_int]
  simp; ring

/- Concrete non-vacuity and sharpness witnesses over the nontrivial carriers `ℤ` and `Fin 2`
(together with `Fin 1`):
- explicit evaluation of `modSymm` at `s = 2` on `Fin 1` (`k = 0..5`) and `Fin 2` (`k = 0..3`);
- separation between `modSymm` and `hsymm` at `k = 2, s = 2`;
- separation between `s = 0` and `s ≥ 1` (`modSymm (Fin 2) ℤ 0 2 = hsymm (Fin 2) ℤ 2 ≠
  modSymm (Fin 2) ℤ 2 2`, failure of `modSymm_fin_succ_add` at `s = 0`, `sElemSymm` at `s = 0` vs
  `s = 1`, and `aeval 1 (sElemSymm (Fin 2) ℤ 2 2) = 3`);
- verification of `aeval_natSucc_hsymm` (`stirlingSecond (2 + 1) 2 = 3`) versus the swapped
  formula `stirlingSecond (2 + 1) 1 = 1` at `n = 2, k = 1`, alongside `aeval_natSucc_esymm`. -/
private theorem exists_modularSymmetric_witness :
    Nontrivial ℤ ∧ Nontrivial (Fin 2) ∧
      (modSymm (Fin 1) ℤ 2 0 = 1 ∧ modSymm (Fin 1) ℤ 2 1 = X 0 ∧
        modSymm (Fin 1) ℤ 2 2 = 0 ∧ modSymm (Fin 1) ℤ 2 3 = X 0 ^ 3 ∧
        modSymm (Fin 1) ℤ 2 4 = X 0 ^ 4 ∧ modSymm (Fin 1) ℤ 2 5 = 0) ∧
      (modSymm (Fin 2) ℤ 2 0 = 1 ∧ modSymm (Fin 2) ℤ 2 1 = X 0 + X 1 ∧
        modSymm (Fin 2) ℤ 2 2 = X 0 * X 1 ∧ modSymm (Fin 2) ℤ 2 3 = X 0 ^ 3 + X 1 ^ 3) ∧
      (modSymm (Fin 2) ℤ 2 2 ≠ hsymm (Fin 2) ℤ 2 ∧ modSymm (Fin 1) ℤ 2 2 ≠ hsymm (Fin 1) ℤ 2) ∧
      (modSymm (Fin 2) ℤ 0 2 = hsymm (Fin 2) ℤ 2 ∧
        modSymm (Fin 2) ℤ 0 2 ≠ modSymm (Fin 2) ℤ 2 2 ∧
        modSymm (Fin 2) ℤ 0 (0 + 0 + 1) ≠
          (X (Fin.last 1) : MvPolynomial (Fin 2) ℤ) ^ (0 + 1) * modSymm (Fin 2) ℤ 0 0 +
            X (Fin.last 1) * rename Fin.castSucc (modSymm (Fin 1) ℤ 0 (0 + 0)) +
            rename Fin.castSucc (modSymm (Fin 1) ℤ 0 (0 + 0 + 1)) ∧
        sElemSymm (Fin 2) ℤ 0 1 = 0 ∧ sElemSymm (Fin 2) ℤ 1 1 = X 0 + X 1 ∧
        sElemSymm (Fin 2) ℤ 0 1 ≠ sElemSymm (Fin 2) ℤ 1 1 ∧
        sElemSymm (Fin 2) ℤ 0 2 = 0 ∧ sElemSymm (Fin 2) ℤ 1 2 = X 0 * X 1 ∧
        sElemSymm (Fin 2) ℤ 0 2 ≠ sElemSymm (Fin 2) ℤ 1 2 ∧
        aeval (fun _ : Fin 2 ↦ (1 : ℤ)) (sElemSymm (Fin 2) ℤ 2 2) = 3) ∧
      (aeval (fun i : Fin 2 ↦ ((i : ℕ) + 1 : ℤ)) (hsymm (Fin 2) ℤ 1) =
          (Nat.stirlingSecond (2 + 1) 2 : ℤ) ∧
        (Nat.stirlingSecond (2 + 1) 2 : ℤ) = 3 ∧ (Nat.stirlingSecond (2 + 1) 1 : ℤ) = 1 ∧
        aeval (fun i : Fin 2 ↦ ((i : ℕ) + 1 : ℤ)) (hsymm (Fin 2) ℤ 1) ≠
          (Nat.stirlingSecond (2 + 1) 1 : ℤ) ∧
        aeval (fun i : Fin 2 ↦ ((i : ℕ) + 1 : ℤ)) (esymm (Fin 2) ℤ 1) =
          (Nat.stirlingFirst (2 + 1) 2 : ℤ)) := by
  have hm1_0 : modSymm (Fin 1) ℤ 2 0 = 1 := modSymm_zero_deg 2
  have hm1_1 : modSymm (Fin 1) ℤ 2 1 = X 0 := by rw [modSymm_fin_one_int]; simp
  have hm1_2 : modSymm (Fin 1) ℤ 2 2 = 0 := by rw [modSymm_fin_one_int]; simp
  have hm1_3 : modSymm (Fin 1) ℤ 2 3 = X 0 ^ 3 := by rw [modSymm_fin_one_int]; simp
  have hm1_4 : modSymm (Fin 1) ℤ 2 4 = X 0 ^ 4 := by rw [modSymm_fin_one_int]; simp
  have hm1_5 : modSymm (Fin 1) ℤ 2 5 = 0 := by rw [modSymm_fin_one_int]; simp
  have hm2_0 : modSymm (Fin 2) ℤ 2 0 = 1 := modSymm_zero_deg 2
  have hm2_1 : modSymm (Fin 2) ℤ 2 1 = X 0 + X 1 := by
    rw [modSymm_fin_succ, show (Finset.range 2).filter (fun j ↦ j % 3 = 0 ∨ j % 3 = 1) =
      {0, 1} by decide, Finset.sum_pair (by decide), hm1_1, hm1_0]; simp
  have hm2_2 : modSymm (Fin 2) ℤ 2 2 = X 0 * X 1 := by
    rw [modSymm_fin_succ, show (Finset.range 3).filter (fun j ↦ j % 3 = 0 ∨ j % 3 = 1) =
      {0, 1} by decide, Finset.sum_pair (by decide), show 2 - 1 = 1 by rfl, hm1_2, hm1_1]
    simp [mul_comm]
  have hm2_3 : modSymm (Fin 2) ℤ 2 3 = X 0 ^ 3 + X 1 ^ 3 := by
    rw [modSymm_fin_succ, show (Finset.range 4).filter (fun j ↦ j % 3 = 0 ∨ j % 3 = 1) =
      {0, 1, 3} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, show 3 - 1 = 2 by rfl, Nat.sub_self, hm1_3, hm1_2, hm1_0]
    simp [add_comm]
  have hsep_fin2 : modSymm (Fin 2) ℤ 2 2 ≠ hsymm (Fin 2) ℤ 2 := by
    intro h; have hev := congrArg (eval ![1, 0]) h
    rw [hm2_2, hsymm_fin_two_two_int] at hev; simp at hev
  have hsep_fin1 : modSymm (Fin 1) ℤ 2 2 ≠ hsymm (Fin 1) ℤ 2 := by
    rw [hm1_2, ← modSymm_one_eq_hsymm, modSymm_fin_one_int]; simp only [Nat.reduceAdd, Nat.mod_self]
    intro h; have hev := congrArg (eval (fun _ : Fin 1 ↦ (1 : ℤ))) h; simp at hev
  have hm2_0_2 : modSymm (Fin 2) ℤ 0 2 = hsymm (Fin 2) ℤ 2 := modSymm_zero_eq_hsymm 2
  have hrec_fail : modSymm (Fin 2) ℤ 0 (0 + 0 + 1) ≠
      (X (Fin.last 1) : MvPolynomial (Fin 2) ℤ) ^ (0 + 1) * modSymm (Fin 2) ℤ 0 0 +
        X (Fin.last 1) * rename Fin.castSucc (modSymm (Fin 1) ℤ 0 (0 + 0)) +
        rename Fin.castSucc (modSymm (Fin 1) ℤ 0 (0 + 0 + 1)) := by
    rw [modSymm_zero_eq_hsymm, hsymm_one, modSymm_zero_deg, modSymm_zero_deg,
      modSymm_zero_eq_hsymm, hsymm_one]
    intro h; have hev := congrArg (eval ![0, 1]) h; simp [Fin.sum_univ_two] at hev
  have hs0_1 : sElemSymm (Fin 2) ℤ 0 1 = 0 := by simp
  have hs1_1 : sElemSymm (Fin 2) ℤ 1 1 = X 0 + X 1 := by
    rw [sElemSymm_one_eq_esymm, esymm_one, Fin.sum_univ_two]
  have hs_sep1 : sElemSymm (Fin 2) ℤ 0 1 ≠ sElemSymm (Fin 2) ℤ 1 1 := by
    rw [hs0_1, hs1_1]; intro h; have hev := congrArg (eval ![1, 0]) h; simp at hev
  have hs0_2 : sElemSymm (Fin 2) ℤ 0 2 = 0 := by simp
  have hs1_2 : sElemSymm (Fin 2) ℤ 1 2 = X 0 * X 1 := by
    rw [sElemSymm_one_eq_esymm, esymm,
      show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by decide,
      Finset.sum_singleton, Fin.prod_univ_two]
  have hs_sep2 : sElemSymm (Fin 2) ℤ 0 2 ≠ sElemSymm (Fin 2) ℤ 1 2 := by
    rw [hs0_2, hs1_2]; intro h; have hev := congrArg (eval ![1, 1]) h; simp at hev
  have hs_bis : aeval (fun _ : Fin 2 ↦ (1 : ℤ)) (sElemSymm (Fin 2) ℤ 2 2) = 3 := by
    rw [aeval_const_one_sElemSymm, Fintype.card_fin,
      PaperLib.Combinatorics.bisnomial_eq_choose_of_le (by omega) le_rfl]; decide
  have hst_h : aeval (fun i : Fin 2 ↦ ((i : ℕ) + 1 : ℤ)) (hsymm (Fin 2) ℤ 1) =
      (Nat.stirlingSecond (2 + 1) 2 : ℤ) := aeval_natSucc_hsymm 2 1
  have hst_3 : (Nat.stirlingSecond (2 + 1) 2 : ℤ) = 3 := by decide
  have hst_1 : (Nat.stirlingSecond (2 + 1) 1 : ℤ) = 1 := by decide
  have hst_e : aeval (fun i : Fin 2 ↦ ((i : ℕ) + 1 : ℤ)) (esymm (Fin 2) ℤ 1) =
      (Nat.stirlingFirst (2 + 1) 2 : ℤ) := by simpa using aeval_natSucc_esymm (R := ℤ) (S := ℤ) 2 1
  refine ⟨inferInstance, inferInstance,
    ⟨hm1_0, hm1_1, hm1_2, hm1_3, hm1_4, hm1_5⟩, ⟨hm2_0, hm2_1, hm2_2, hm2_3⟩,
    ⟨hsep_fin2, hsep_fin1⟩,
    ⟨hm2_0_2, hm2_0_2.symm ▸ hsep_fin2.symm, hrec_fail, hs0_1, hs1_1, hs_sep1,
      hs0_2, hs1_2, hs_sep2, hs_bis⟩,
    ⟨hst_h, hst_3, hst_1, by rw [hst_h, hst_3, hst_1]; decide, hst_e⟩⟩

end ConcreteWitnesses

end PaperLib.MvPolynomial
