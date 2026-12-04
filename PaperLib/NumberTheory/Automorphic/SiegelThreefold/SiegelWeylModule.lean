/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelBoundaryCohom
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelUpperHalf

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic $\mathrm{Sp}_4$ Weyl Modules, Siegel Kostant Table, and Siegel Parabolic Lie Algebra

Constructs the finite-rank free algebraic $\mathrm{Sp}_4(R)$ Weyl module
$V_{2m - 1, 0}(R) = \mathrm{Sym}^{2m - 1}(R^4)$ with integral lattice stability under
$\Gamma_B^{(2)}(N)$ and good-prime double-coset semigroups $\Delta_B(N)$, establishes the complete
Siegel-parabolic Kostant shifted-action table `bndCohom_shiftedAct_siegel_regWeight`, and builds
the Siegel Levi $M_{P_{\mathrm{Si}}} \cong \mathrm{GL}_2 \times \mathrm{GL}_1$ and abelian Siegel
unipotent Lie algebra $\mathfrak{u}_{P_{\mathrm{Si}}} \simeq \mathrm{Sym}^2(R^2)$, unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Grad. Texts in Math. **129**,
  Springer, New York, 2004, doi:10.1007/978-1-4612-0979-9.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Math. **1968**, Springer, Berlin, 2009, doi:10.1007/978-3-540-89306-6.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Erg. Math. (3) **22**,
  Springer, Berlin, 1990, doi:10.1007/978-3-662-02632-8.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, Berlin, 1987, doi:10.1007/978-3-642-70341-6.
-/

public section

open Matrix MvPolynomial
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Algebraic $\mathrm{Sp}_4(R)$ Weyl Module $V_{2m - 1, 0}(R)$ and Integral Lattice -/

section AlgebraicWeylModule

/-- Monomial multi-indices `e : Fin 4 →₀ ℕ` of total degree `d` indexing the canonical basis of
$\mathrm{Sym}^d(R^4)$. -/
abbrev SiegelMonomIndex (d : ℕ) : Type :=
  { e : Fin 4 →₀ ℕ // e.degree = d }

/-- Explicit four-variable monomial exponent vector $(a, b, c, t) \in \mathbb{N}^4$ as a
`Fin 4 →₀ ℕ`. -/
@[expose]
noncomputable def siegelMonom4 (a b c t : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 t

/-- Coordinate evaluation of `siegelMonom4 a b c t`. -/
theorem siegelMonom4_apply (a b c t : ℕ) :
    siegelMonom4 a b c t 0 = a ∧ siegelMonom4 a b c t 1 = b ∧
    siegelMonom4 a b c t 2 = c ∧ siegelMonom4 a b c t 3 = t := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [siegelMonom4]

/-- Total degree identity `(siegelMonom4 a b c t).degree = a + b + c + t`. -/
@[simp]
theorem siegelMonom4_degree (a b c t : ℕ) :
    (siegelMonom4 a b c t).degree = a + b + c + t := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]
  have ha := siegelMonom4_apply a b c t
  rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]

private lemma finsupp4_degree_eq (e : Fin 4 →₀ ℕ) : e.degree = e 0 + e 1 + e 2 + e 3 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]

private lemma finsupp4_eq_siegelMonom4 (e : Fin 4 →₀ ℕ) :
    siegelMonom4 (e 0) (e 1) (e 2) (e 3) = e := by
  ext i; have ha := siegelMonom4_apply (e 0) (e 1) (e 2) (e 3)
  fin_cases i; exacts [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]

/-- Explicit `Finset` enumeration of all degree-`d` four-variable monomial multi-indices. -/
@[expose]
noncomputable def siegelMonomFinset (d : ℕ) : Finset (SiegelMonomIndex d) :=
  ((Finset.range (d + 1)).sigma fun a ↦
    ((Finset.range (d - a + 1)).sigma fun b ↦
      Finset.range (d - a - b + 1))).attach.image fun x ↦
    ⟨siegelMonom4 x.1.1 x.1.2.1 x.1.2.2 (d - x.1.1 - x.1.2.1 - x.1.2.2), by
      have hx := x.2
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      rw [siegelMonom4_degree]
      omega⟩

/-- Explicit `Fintype` structure on `SiegelMonomIndex d`. -/
noncomputable instance instFintypeSiegelMonomIndex (d : ℕ) : Fintype (SiegelMonomIndex d) where
  elems := siegelMonomFinset d
  complete := by
    rintro ⟨e, he⟩
    have hdeg : e 0 + e 1 + e 2 + e 3 = d := by rw [← finsupp4_degree_eq e, he]
    have hmem : (⟨e 0, ⟨e 1, e 2⟩⟩ : Σ a : ℕ, Σ _ : ℕ, ℕ) ∈
        (Finset.range (d + 1)).sigma fun a ↦
          (Finset.range (d - a + 1)).sigma fun b ↦ Finset.range (d - a - b + 1) := by
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    rw [siegelMonomFinset, Finset.mem_image]
    refine ⟨⟨⟨e 0, ⟨e 1, e 2⟩⟩, hmem⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    dsimp only
    have h3 : d - e 0 - e 1 - e 2 = e 3 := by omega
    rw [h3, finsupp4_eq_siegelMonom4]

private lemma sum_range_choose_two (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k + 1) = Nat.choose (n + 2) 2 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (k + 2) 1, Nat.choose_one_right]
    ring

private lemma sum_range_choose_three (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (k + 2) 2 = Nat.choose (n + 3) 3 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (k + 3) 2]
    ring

/-- **Stars-and-Bars Rank Identity**: the number of degree-`d` monomials in $4$ variables equals
$\binom{d + 3}{3}$. -/
theorem card_siegelMonomIndex (d : ℕ) :
    Fintype.card (SiegelMonomIndex d) = Nat.choose (d + 3) 3 := by
  change (siegelMonomFinset d).card = Nat.choose (d + 3) 3
  rw [siegelMonomFinset, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_sigma]
    have h1 : ∀ a ∈ Finset.range (d + 1),
        ((Finset.range (d - a + 1)).sigma fun b ↦ Finset.range (d - a - b + 1)).card =
          Nat.choose (d - a + 2) 2 := by
      intro a _
      rw [Finset.card_sigma]
      have h2 : ∑ b ∈ Finset.range (d - a + 1), (Finset.range (d - a - b + 1)).card =
          ∑ k ∈ Finset.range (d - a + 1), (k + 1) := by
        simp only [Finset.card_range]
        rw [← Finset.sum_range_reflect (fun k ↦ k + 1) (d - a + 1)]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hblt : b < d - a + 1 := Finset.mem_range.mp hb
        omega
      rw [h2, sum_range_choose_two]
    rw [Finset.sum_congr rfl h1]
    have h3 : ∑ a ∈ Finset.range (d + 1), Nat.choose (d - a + 2) 2 =
        ∑ k ∈ Finset.range (d + 1), Nat.choose (k + 2) 2 := by
      rw [← Finset.sum_range_reflect (fun k ↦ Nat.choose (k + 2) 2) (d + 1)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have halt : a < d + 1 := Finset.mem_range.mp ha
      have hsub : d + 1 - 1 - a = d - a := by omega
      rw [hsub]
    rw [h3, sum_range_choose_three]
  · intro x y hxy
    have hval := congrArg Subtype.val hxy
    have hax := siegelMonom4_apply x.1.1 x.1.2.1 x.1.2.2 (d - x.1.1 - x.1.2.1 - x.1.2.2)
    have hay := siegelMonom4_apply y.1.1 y.1.2.1 y.1.2.2 (d - y.1.1 - y.1.2.1 - y.1.2.2)
    have h0 : x.1.1 = y.1.1 := by
      simpa [hax.1, hay.1] using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) hval
    have h1 : x.1.2.1 = y.1.2.1 := by
      simpa [hax.2.1, hay.2.1] using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) hval
    have h2 : x.1.2.2 = y.1.2.2 := by
      simpa [hax.2.2.1, hay.2.2.1] using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) hval
    apply Subtype.ext; rcases x with ⟨⟨a₁, b₁, c₁⟩, _⟩; rcases y with ⟨⟨a₂, b₂, c₂⟩, _⟩
    dsimp only at h0 h1 h2; subst h0; subst h1; subst h2; rfl

/-- The $d$-th symmetric power $\mathrm{Sym}^d(R^4)$ realized concretely as the $R$-submodule of
homogeneous degree-`d` polynomials in four variables `MvPolynomial (Fin 4) R`. -/
abbrev SiegelSymPow (R : Type*) [CommRing R] (d : ℕ) : Type _ :=
  MvPolynomial.homogeneousSubmodule (Fin 4) R d

/-- The genuine algebraic $\mathrm{Sp}_4(R)$ Weyl module $V_{2m - 1, 0}(R) =
\mathrm{Sym}^{2m - 1}(R^4)$ attached to the regular Siegel weight $(2m + 2, 3)$. -/
abbrev SiegelWeylMod (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  SiegelSymPow R (2 * m - 1)

/-- Explicit coordinate isomorphism $\mathrm{Sym}^d(R^4) \simeq_R (I_d \to R)$ reading off monomial
coefficients on `SiegelMonomIndex d`. -/
@[expose]
noncomputable def siegelSymPowCoordEquiv (R : Type*) [CommRing R] (d : ℕ) :
    SiegelSymPow R d ≃ₗ[R] (SiegelMonomIndex d → R) where
  toFun P e := P.1.coeff e.1
  invFun c := ⟨∑ e : SiegelMonomIndex d, MvPolynomial.monomial e.1 (c e), by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ ↦ ?_
    exact MvPolynomial.isHomogeneous_monomial (c e) e.2⟩
  left_inv P := by
    apply Subtype.ext
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_sum]
    by_cases hm : m.degree = d
    · let e₀ : SiegelMonomIndex d := ⟨m, hm⟩
      rw [Finset.sum_eq_single e₀]
      · simp [e₀]
      · intro e _ he
        have hne : e.1 ≠ m := fun h ↦ he (Subtype.ext h)
        simp [MvPolynomial.coeff_monomial, hne]
      · intro h
        exact absurd (Finset.mem_univ e₀) h
    · have hzero : P.1.coeff m = 0 := P.2.coeff_eq_zero hm
      rw [hzero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : e.1 ≠ m := fun h ↦ hm (h ▸ e.2)
      simp [MvPolynomial.coeff_monomial, hne]
  right_inv c := by
    funext e
    change (∑ f : SiegelMonomIndex d, MvPolynomial.monomial f.1 (c f)).coeff e.1 = c e
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
    · simp
    · intro f _ hf
      have hne : f.1 ≠ e.1 := fun h ↦ hf (Subtype.ext h)
      simp [MvPolynomial.coeff_monomial, hne]
    · intro h
      exact absurd (Finset.mem_univ e) h
  map_add' P Q := by funext e; exact map_add (MvPolynomial.lcoeff R e.1) P.1 Q.1
  map_smul' r P := by funext e; exact MvPolynomial.coeff_smul e.1 r P.1

/-- Canonical monomial `Module.Basis` of `SiegelSymPow R d` indexed by `SiegelMonomIndex d`. -/
@[expose]
noncomputable def siegelSymPowBasis (R : Type*) [CommRing R] (d : ℕ) :
    Module.Basis (SiegelMonomIndex d) R (SiegelSymPow R d) :=
  Module.Basis.ofEquivFun (siegelSymPowCoordEquiv R d)

/-- `SiegelSymPow R d` is a finite-rank free $R$-module over every commutative ring `R`. -/
theorem siegelSymPow_free_and_finite (R : Type*) [CommRing R] (d : ℕ) :
    Module.Free R (SiegelSymPow R d) ∧ Module.Finite R (SiegelSymPow R d) :=
  ⟨Module.Free.of_basis (siegelSymPowBasis R d), Module.Finite.of_basis (siegelSymPowBasis R d)⟩

/-- Exact rank $\mathrm{finrank}_R\,\mathrm{Sym}^d(R^4) = \binom{d + 3}{3}$ over any commutative
ring `R` satisfying `StrongRankCondition R`. -/
theorem siegelSymPow_finrank (R : Type*) [CommRing R] [StrongRankCondition R] (d : ℕ) :
    Module.finrank R (SiegelSymPow R d) = Nat.choose (d + 3) 3 := by
  rw [Module.finrank_eq_card_basis (siegelSymPowBasis R d), card_siegelMonomIndex]

/-- **Weyl Dimension Formula for $V_{2m - 1, 0}(R)$**: for every $m \ge 1$,
$\mathrm{finrank}_R\,V_{2m - 1, 0}(R) = \binom{2m + 2}{3}$. -/
theorem siegelWeylMod_finrank (R : Type*) [CommRing R] [StrongRankCondition R]
    {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank R (SiegelWeylMod R m) = Nat.choose (2 * m + 2) 3 := by
  change Module.finrank R (SiegelSymPow R (2 * m - 1)) = Nat.choose (2 * m + 2) 3
  rw [siegelSymPow_finrank]
  congr 1
  omega

/-- Genuine matrix algebra endomorphism on `MvPolynomial (Fin 4) R` sending
$X_i \mapsto \sum_{j = 0}^3 \gamma_{j, i} X_j$, i.e. $(\gamma \cdot P)(v) = P(\gamma^{\mathsf{T}}
v)$. -/
@[expose]
noncomputable def siegelMatAlgHom {R : Type*} [CommRing R] (γ : Matrix (Fin 4) (Fin 4) R) :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R :=
  MvPolynomial.aeval fun i : Fin 4 ↦ ∑ j : Fin 4, MvPolynomial.C (γ j i) * MvPolynomial.X j

/-- **Evaluation Formula**: $(\gamma \cdot P)(v) = P(\gamma^{\mathsf{T}} v)$ for every
$4 \times 4$ matrix $\gamma$, polynomial $P \in R[X_0, X_1, X_2, X_3]$, and vector $v \in R^4$. -/
theorem siegelMatAlgHom_eval {R : Type*} [CommRing R] (γ : Matrix (Fin 4) (Fin 4) R)
    (P : MvPolynomial (Fin 4) R) (v : Fin 4 → R) :
    MvPolynomial.eval v (siegelMatAlgHom γ P) = MvPolynomial.eval (γᵀ *ᵥ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [siegelMatAlgHom]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    simp only [siegelMatAlgHom, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Generator and scalar evaluation formulas for `siegelMatAlgHom`. -/
theorem siegelMatAlgHom_X_and_C {R : Type*} [CommRing R] (γ : Matrix (Fin 4) (Fin 4) R) :
    (∀ i : Fin 4, siegelMatAlgHom γ (MvPolynomial.X i) =
      ∑ j : Fin 4, MvPolynomial.C (γ j i) * MvPolynomial.X j) ∧
    (∀ r : R, siegelMatAlgHom γ (MvPolynomial.C r) = MvPolynomial.C r) :=
  ⟨fun i ↦ by simp [siegelMatAlgHom], fun r ↦ by simp [siegelMatAlgHom]⟩

/-- Identity law for `siegelMatAlgHom`. -/
@[simp]
theorem siegelMatAlgHom_one (R : Type*) [CommRing R] :
    siegelMatAlgHom (1 : Matrix (Fin 4) (Fin 4) R) = AlgHom.id R (MvPolynomial (Fin 4) R) := by
  apply MvPolynomial.algHom_ext
  intro i
  change MvPolynomial.aeval _ (MvPolynomial.X i) = MvPolynomial.X i
  rw [MvPolynomial.aeval_X, Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hji
    simp [Matrix.one_apply_ne hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Left-action multiplicativity `siegelMatAlgHom (γ₁ * γ₂) = (siegelMatAlgHom γ₁).comp
(siegelMatAlgHom γ₂)`. -/
theorem siegelMatAlgHom_mul {R : Type*} [CommRing R] (γ₁ γ₂ : Matrix (Fin 4) (Fin 4) R) :
    siegelMatAlgHom (γ₁ * γ₂) = (siegelMatAlgHom γ₁).comp (siegelMatAlgHom γ₂) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, siegelMatAlgHom, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `siegelMatAlgHom γ` preserves homogeneous degree `d`. -/
theorem siegelMatAlgHom_isHomogeneous {R : Type*} [CommRing R] (γ : Matrix (Fin 4) (Fin 4) R)
    {d : ℕ} {P : MvPolynomial (Fin 4) R} (hP : P.IsHomogeneous d) :
    (siegelMatAlgHom γ P).IsHomogeneous d := by
  have hlin : ∀ i : Fin 4,
      (∑ j : Fin 4, MvPolynomial.C (γ j i) * MvPolynomial.X j).IsHomogeneous 1 := fun i ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
      MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X R j) (γ j i)
  dsimp only [siegelMatAlgHom]
  simpa only [one_mul] using
    hP.aeval (g := fun i ↦ ∑ j : Fin 4, MvPolynomial.C (γ j i) * MvPolynomial.X j) hlin

/-- Central negation $-I_4$ acts on every homogeneous degree-`d` polynomial by $(-1)^d$. -/
theorem siegelMatAlgHom_neg_one {R : Type*} [CommRing R] {d : ℕ}
    {P : MvPolynomial (Fin 4) R} (hP : P.IsHomogeneous d) :
    siegelMatAlgHom (-1 : Matrix (Fin 4) (Fin 4) R) P = (-1 : R) ^ d • P := by
  have hg : (fun i : Fin 4 ↦ ∑ j : Fin 4, MvPolynomial.C ((-1 : Matrix (Fin 4) (Fin 4) R) j i) *
      MvPolynomial.X j) = (-1 : R) • fun i : Fin 4 ↦ MvPolynomial.X i := by
    funext i
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply_eq]
    · intro j _ hji
      simp [Matrix.one_apply_ne hji]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [siegelMatAlgHom, hg]
  have h1 := hP.aeval_smul (R := R) (S := MvPolynomial (Fin 4) R) (-1 : R)
    (fun i : Fin 4 ↦ MvPolynomial.X i)
  have hid : MvPolynomial.aeval (fun i : Fin 4 ↦ (MvPolynomial.X i : MvPolynomial (Fin 4) R)) P =
      P := by
    have heq : MvPolynomial.aeval (fun i : Fin 4 ↦ (MvPolynomial.X i : MvPolynomial (Fin 4) R)) =
        AlgHom.id R (MvPolynomial (Fin 4) R) :=
      MvPolynomial.algHom_ext fun i ↦ by simp
    exact congrArg (fun f : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R ↦ f P) heq
  rw [h1, hid]

/-- Restricted $R$-linear matrix action of `γ : Matrix (Fin 4) (Fin 4) R` on `SiegelSymPow R d`. -/
@[expose]
noncomputable def siegelSymPowAct {R : Type*} [CommRing R] {d : ℕ}
    (γ : Matrix (Fin 4) (Fin 4) R) : Module.End R (SiegelSymPow R d) where
  toFun P := ⟨siegelMatAlgHom γ P.1, siegelMatAlgHom_isHomogeneous γ P.2⟩
  map_add' P Q := Subtype.ext (map_add (siegelMatAlgHom γ) P.1 Q.1)
  map_smul' r P := Subtype.ext (map_smul (siegelMatAlgHom γ) r P.1)

/-- Multiplicativity of `siegelSymPowAct`. -/
theorem siegelSymPowAct_mul {R : Type*} [CommRing R] {d : ℕ}
    (γ₁ γ₂ : Matrix (Fin 4) (Fin 4) R) (P : SiegelSymPow R d) :
    siegelSymPowAct (γ₁ * γ₂) P = siegelSymPowAct γ₁ (siegelSymPowAct γ₂ P) := by
  apply Subtype.ext
  exact congrArg (fun f : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R ↦ f P.1)
    (siegelMatAlgHom_mul γ₁ γ₂)

/-- Identity law for `siegelSymPowAct`. -/
@[simp]
theorem siegelSymPowAct_one {R : Type*} [CommRing R] {d : ℕ} (P : SiegelSymPow R d) :
    siegelSymPowAct (1 : Matrix (Fin 4) (Fin 4) R) P = P := by
  apply Subtype.ext
  exact congrArg (fun f : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R ↦ f P.1)
    (siegelMatAlgHom_one R)

/-- Central parity on `SiegelSymPow R d`: $-I_4$ acts by $(-1)^d$. -/
theorem siegelSymPowAct_neg_one {R : Type*} [CommRing R] {d : ℕ} (P : SiegelSymPow R d) :
    siegelSymPowAct (-1 : Matrix (Fin 4) (Fin 4) R) P = (-1 : R) ^ d • P :=
  Subtype.ext (siegelMatAlgHom_neg_one P.2)

/-- Genuine left `DistribMulAction` of `Matrix (Fin 4) (Fin 4) R` on `SiegelSymPow R d`. -/
noncomputable instance instDistribMulActionSiegelSymPow (R : Type*) [CommRing R] (d : ℕ) :
    DistribMulAction (Matrix (Fin 4) (Fin 4) R) (SiegelSymPow R d) where
  smul γ P := siegelSymPowAct γ P
  one_smul := siegelSymPowAct_one
  mul_smul := siegelSymPowAct_mul
  smul_zero γ := map_zero (siegelSymPowAct γ)
  smul_add γ P Q := map_add (siegelSymPowAct γ) P Q

/-- Canonical conversion of a $2 \times 2$ block matrix `γ : Sp4Block R` into a $4 \times 4$
matrix `Matrix (Fin 4) (Fin 4) R`. -/
@[expose]
def sp4BlockToMat4 {R : Type*} (γ : Sp4Block R) : Matrix (Fin 4) (Fin 4) R :=
  !![γ.A 0 0, γ.A 0 1, γ.B 0 0, γ.B 0 1;
     γ.A 1 0, γ.A 1 1, γ.B 1 0, γ.B 1 1;
     γ.C 0 0, γ.C 0 1, γ.D 0 0, γ.D 0 1;
     γ.C 1 0, γ.C 1 1, γ.D 1 0, γ.D 1 1]

private lemma vec4_zero {R : Type*} (a b c d : R) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_one {R : Type*} (a b c d : R) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_two {R : Type*} (a b c d : R) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_three {R : Type*} (a b c d : R) : ![a, b, c, d] 3 = d := rfl

/-- `sp4BlockToMat4` preserves identity, central negation, ring maps, and block multiplication. -/
theorem sp4BlockToMat4_ops {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (γ₁ γ₂ : Sp4Block R) :
    sp4BlockToMat4 (Sp4Block.one (R := R)) = 1 ∧
    sp4BlockToMat4 (Sp4Block.negOne (R := R)) = -1 ∧
    sp4BlockToMat4 (γ₁.map f) = (sp4BlockToMat4 γ₁).map f ∧
    sp4BlockToMat4 (γ₁.mul γ₂) = sp4BlockToMat4 γ₁ * sp4BlockToMat4 γ₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; change (sp4BlockToMat4 ⟨1, 0, 0, 1⟩) i j = _
    fin_cases i <;> fin_cases j <;> simp [sp4BlockToMat4]
  · ext i j; change (sp4BlockToMat4 ⟨-1, 0, 0, -1⟩) i j = _
    fin_cases i <;> fin_cases j <;> simp [sp4BlockToMat4]
  · ext i j; change (sp4BlockToMat4 ⟨γ₁.A.map f, γ₁.B.map f, γ₁.C.map f, γ₁.D.map f⟩) i j = _
    fin_cases i <;> fin_cases j <;> simp [sp4BlockToMat4]
  · ext i j
    change (sp4BlockToMat4 ⟨γ₁.A * γ₂.A + γ₁.B * γ₂.C, γ₁.A * γ₂.B + γ₁.B * γ₂.D,
      γ₁.C * γ₂.A + γ₁.D * γ₂.C, γ₁.C * γ₂.B + γ₁.D * γ₂.D⟩) i j = _
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
      dsimp [sp4BlockToMat4] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring

/-- Symplectic similitude block predicate $\gamma^{\mathsf{T}} J_4 \gamma = \mu J_4$ on
`Sp4Block R`. -/
@[expose]
def SiegelIsSimilitudeBlock {R : Type*} [CommRing R] (μ : R) (γ : Sp4Block R) : Prop :=
  γ.Aᵀ * γ.C = γ.Cᵀ * γ.A ∧ γ.Bᵀ * γ.D = γ.Dᵀ * γ.B ∧ γ.Aᵀ * γ.D - γ.Cᵀ * γ.B = μ • 1

/-- Exact equivalence between block similitude relations and the $4 \times 4$ matrix relation
$M^{\mathsf{T}} J_4 M = \mu J_4$. -/
theorem isSimilitudeBlock_iff_mat4 {R : Type*} [CommRing R] (μ : R) (γ : Sp4Block R) :
    SiegelIsSimilitudeBlock μ γ ↔
      (sp4BlockToMat4 γ)ᵀ * bndCohomStdJ R * sp4BlockToMat4 γ = μ • bndCohomStdJ R := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hJ : bndCohomStdJ R = !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0] := rfl
  rw [hJ]
  constructor
  · rintro ⟨hAC, hBD, hAD⟩
    have hAC01 := congrFun (congrFun hAC 0) 1
    have hBD01 := congrFun (congrFun hBD 0) 1
    have hAD00 := congrFun (congrFun hAD 0) 0
    have hAD01 := congrFun (congrFun hAD 0) 1
    have hAD10 := congrFun (congrFun hAD 1) 0
    have hAD11 := congrFun (congrFun hAD 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul, mul_one, mul_zero,
      ↓reduceIte, Fin.zero_ne_one, h10] at hAC01 hBD01 hAD00 hAD01 hAD10 hAD11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_four] <;>
      dsimp [sp4BlockToMat4] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      first | ring1 | linear_combination hAC01 | linear_combination -hAC01 |
        linear_combination hBD01 | linear_combination -hBD01 |
        linear_combination hAD00 | linear_combination -hAD00 |
        linear_combination hAD01 | linear_combination -hAD01 |
        linear_combination hAD10 | linear_combination -hAD10 |
        linear_combination hAD11 | linear_combination -hAD11
  · intro hM
    let J0 : Matrix (Fin 4) (Fin 4) R := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]
    have hfun : ∀ i j : Fin 4, ((sp4BlockToMat4 γ)ᵀ * J0 * sp4BlockToMat4 γ) i j = (μ • J0) i j :=
      fun i j ↦ congrFun (congrFun hM i) j
    have e01 := hfun 0 1; have e23 := hfun 2 3; have e02 := hfun 0 2
    have e03 := hfun 0 3; have e12 := hfun 1 2; have e13 := hfun 1 3
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four] at e01 e23 e02 e03 e12 e13
    dsimp [sp4BlockToMat4, J0] at e01 e23 e02 e03 e12 e13
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, mul_zero, add_zero, zero_add,
      mul_one, mul_neg] at e01 e23 e02 e03 e12 e13
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          Fin.zero_eta, Fin.mk_one]
      · ring
      · linear_combination e01
      · linear_combination -e01
      · ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          Fin.zero_eta, Fin.mk_one]
      · ring
      · linear_combination e23
      · linear_combination -e23
      · ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
      · simp only [↓reduceIte, mul_one]; linear_combination e02
      · simp only [Fin.zero_ne_one, ↓reduceIte, mul_zero]; linear_combination e03
      · simp only [h10, ↓reduceIte, mul_zero]; linear_combination e12
      · simp only [↓reduceIte, mul_one]; linear_combination e13

/-- Exact bridge `IsSp4Block γ ↔ (sp4BlockToMat4 γ)ᵀ * bndCohomStdJ R * sp4BlockToMat4 γ =
bndCohomStdJ R`. -/
theorem isSp4Block_iff_mat4 {R : Type*} [CommRing R] (γ : Sp4Block R) :
    IsSp4Block γ ↔
      (sp4BlockToMat4 γ)ᵀ * bndCohomStdJ R * sp4BlockToMat4 γ = bndCohomStdJ R := by
  have h := isSimilitudeBlock_iff_mat4 (1 : R) γ
  change (γ.Aᵀ * γ.C = γ.Cᵀ * γ.A ∧ γ.Bᵀ * γ.D = γ.Dᵀ * γ.B ∧ γ.Aᵀ * γ.D - γ.Cᵀ * γ.B = 1) ↔ _
  simpa only [SiegelIsSimilitudeBlock, one_smul] using h

/-- Multiplicativity of symplectic similitudes and determinant square law
$(\det M)^2 = \mu^4$. -/
theorem isSimilitudeBlock_mul_and_det_sq {R : Type*} [CommRing R] {μ₁ μ₂ : R}
    {γ₁ γ₂ : Sp4Block R} (h₁ : SiegelIsSimilitudeBlock μ₁ γ₁)
    (h₂ : SiegelIsSimilitudeBlock μ₂ γ₂) :
    SiegelIsSimilitudeBlock (μ₁ * μ₂) (γ₁.mul γ₂) ∧
    (sp4BlockToMat4 γ₁).det ^ 2 = μ₁ ^ 4 := by
  have hm₁ := (isSimilitudeBlock_iff_mat4 μ₁ γ₁).mp h₁
  have hm₂ := (isSimilitudeBlock_iff_mat4 μ₂ γ₂).mp h₂
  constructor
  · rw [isSimilitudeBlock_iff_mat4, (sp4BlockToMat4_ops (RingHom.id R) γ₁ γ₂).2.2.2,
      Matrix.transpose_mul]
    calc (sp4BlockToMat4 γ₂)ᵀ * (sp4BlockToMat4 γ₁)ᵀ * bndCohomStdJ R *
          (sp4BlockToMat4 γ₁ * sp4BlockToMat4 γ₂)
        = (sp4BlockToMat4 γ₂)ᵀ *
            ((sp4BlockToMat4 γ₁)ᵀ * bndCohomStdJ R * sp4BlockToMat4 γ₁) *
            sp4BlockToMat4 γ₂ := by simp only [Matrix.mul_assoc]
      _ = (sp4BlockToMat4 γ₂)ᵀ * (μ₁ • bndCohomStdJ R) * sp4BlockToMat4 γ₂ := by rw [hm₁]
      _ = μ₁ • ((sp4BlockToMat4 γ₂)ᵀ * bndCohomStdJ R * sp4BlockToMat4 γ₂) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (μ₁ * μ₂) • bndCohomStdJ R := by rw [hm₂, smul_smul]
  · have hdet := congrArg Matrix.det hm₁
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      bndCohom_stdJ_det, Fintype.card_fin] at hdet
    linear_combination hdet

/-- Integral Borel double-coset semigroup $\Delta_B(N)$ on `Sp4Block ℤ` with positive similitude
$\mu$ coprime to $N$. -/
@[expose]
def SiegelIsDeltaBorel (N : ℕ) (γ : Sp4Block ℤ) : Prop :=
  ∃ μ : ℕ, 0 < μ ∧ Nat.Coprime μ N ∧ SiegelIsSimilitudeBlock (μ : ℤ) γ ∧
    (∀ i j : Fin 2, (N : ℤ) ∣ γ.C i j) ∧ (N : ℤ) ∣ γ.A 0 1 ∧ (N : ℤ) ∣ γ.D 1 0

/-- Good-prime double-coset subsemigroup $\Delta_B(N, q) \subseteq \Delta_B(N)$ consisting of
integral Borel symplectic matrices with similitude $\mu = q^r$ ($q$ coprime to $N$). -/
@[expose]
def SiegelIsGoodPrimeDeltaBorel (N q : ℕ) (γ : Sp4Block ℤ) : Prop :=
  0 < q ∧ Nat.Coprime q N ∧ ∃ r : ℕ, SiegelIsSimilitudeBlock ((q ^ r : ℕ) : ℤ) γ ∧
    (∀ i j : Fin 2, (N : ℤ) ∣ γ.C i j) ∧ (N : ℤ) ∣ γ.A 0 1 ∧ (N : ℤ) ∣ γ.D 1 0

/-- Standard good-prime diagonal Hecke matrix $\mathrm{diag}(1, 1, q, q)$ of similitude $q$
and determinant $q^2$. -/
@[expose]
def siegelHeckeDiag1 (q : ℕ) : Sp4Block ℤ :=
  ⟨1, 0, 0, Matrix.diagonal ![(q : ℤ), (q : ℤ)]⟩

/-- Standard good-prime diagonal Hecke matrix $\mathrm{diag}(1, q, q^2, q)$ of similitude $q^2$
and determinant $q^4$. -/
@[expose]
def siegelHeckeDiag2 (q : ℕ) : Sp4Block ℤ :=
  ⟨Matrix.diagonal ![1, (q : ℤ)], 0, 0, Matrix.diagonal ![(q : ℤ) ^ 2, (q : ℤ)]⟩

/-- Inclusion $\Gamma_B^{(2)}(N) \subseteq \Delta_B(N)$, semigroup closure of $\Delta_B(N)$ and
$\Delta_B(N, q)$, and membership of `siegelHeckeDiag1 q` and `siegelHeckeDiag2 q`. -/
theorem siegelDeltaBorel_closure_and_hecke {N q : ℕ} :
    (∀ γ : Sp4Block ℤ, IsGammaBorelSiegel N γ → SiegelIsDeltaBorel N γ) ∧
    (∀ γ₁ γ₂ : Sp4Block ℤ, SiegelIsDeltaBorel N γ₁ → SiegelIsDeltaBorel N γ₂ →
      SiegelIsDeltaBorel N (γ₁.mul γ₂)) ∧
    (∀ γ₁ γ₂ : Sp4Block ℤ, SiegelIsGoodPrimeDeltaBorel N q γ₁ →
      SiegelIsGoodPrimeDeltaBorel N q γ₂ → SiegelIsGoodPrimeDeltaBorel N q (γ₁.mul γ₂)) ∧
    (0 < q → Nat.Coprime q N →
      SiegelIsGoodPrimeDeltaBorel N q (siegelHeckeDiag1 q) ∧
      SiegelIsGoodPrimeDeltaBorel N q (siegelHeckeDiag2 q)) := by
  have hblk : ∀ {γ₁ γ₂ : Sp4Block ℤ},
      (∀ i j : Fin 2, (N : ℤ) ∣ γ₁.C i j) → (N : ℤ) ∣ γ₁.A 0 1 → (N : ℤ) ∣ γ₁.D 1 0 →
      (∀ i j : Fin 2, (N : ℤ) ∣ γ₂.C i j) → (N : ℤ) ∣ γ₂.A 0 1 → (N : ℤ) ∣ γ₂.D 1 0 →
      (∀ i j : Fin 2, (N : ℤ) ∣ (γ₁.mul γ₂).C i j) ∧
      (N : ℤ) ∣ (γ₁.mul γ₂).A 0 1 ∧ (N : ℤ) ∣ (γ₁.mul γ₂).D 1 0 := by
    intro γ₁ γ₂ hC1 hA1 hD1 hC2 hA2 hD2
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · change (N : ℤ) ∣ (γ₁.C * γ₂.A + γ₁.D * γ₂.C) i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (hC1 i 0) _) (dvd_mul_of_dvd_left (hC1 i 1) _))
        (dvd_add (dvd_mul_of_dvd_right (hC2 0 j) _) (dvd_mul_of_dvd_right (hC2 1 j) _))
    · change (N : ℤ) ∣ (γ₁.A * γ₂.A + γ₁.B * γ₂.C) 0 1
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hA2 _) (dvd_mul_of_dvd_left hA1 _))
        (dvd_add (dvd_mul_of_dvd_right (hC2 0 1) _) (dvd_mul_of_dvd_right (hC2 1 1) _))
    · change (N : ℤ) ∣ (γ₁.C * γ₂.B + γ₁.D * γ₂.D) 1 0
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (hC1 1 0) _) (dvd_mul_of_dvd_left (hC1 1 1) _))
        (dvd_add (dvd_mul_of_dvd_left hD1 _) (dvd_mul_of_dvd_right hD2 _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro γ ⟨⟨hsp, hC⟩, hA, hD⟩
    refine ⟨1, one_pos, Nat.coprime_one_left N, ?_, hC, hA, hD⟩
    have hsp' : γ.Aᵀ * γ.C = γ.Cᵀ * γ.A ∧ γ.Bᵀ * γ.D = γ.Dᵀ * γ.B ∧
        γ.Aᵀ * γ.D - γ.Cᵀ * γ.B = 1 := hsp
    simpa only [SiegelIsSimilitudeBlock, Nat.cast_one, one_smul] using hsp'
  · rintro γ₁ γ₂ ⟨μ₁, hpos₁, hcop₁, hsim₁, hC₁, hA₁, hD₁⟩
      ⟨μ₂, hpos₂, hcop₂, hsim₂, hC₂, hA₂, hD₂⟩
    have hc := hblk hC₁ hA₁ hD₁ hC₂ hA₂ hD₂
    refine ⟨μ₁ * μ₂, mul_pos hpos₁ hpos₂, hcop₁.mul_left hcop₂, ?_, hc.1, hc.2.1, hc.2.2⟩
    have hm := (isSimilitudeBlock_mul_and_det_sq hsim₁ hsim₂).1
    simpa only [Nat.cast_mul] using hm
  · rintro γ₁ γ₂ ⟨hq, hcop, r₁, hsim₁, hC₁, hA₁, hD₁⟩ ⟨_, _, r₂, hsim₂, hC₂, hA₂, hD₂⟩
    have hc := hblk hC₁ hA₁ hD₁ hC₂ hA₂ hD₂
    refine ⟨hq, hcop, r₁ + r₂, ?_, hc.1, hc.2.1, hc.2.2⟩
    have hm := (isSimilitudeBlock_mul_and_det_sq hsim₁ hsim₂).1
    rw [pow_add, Nat.cast_mul]
    exact hm
  · intro hq hcop
    refine ⟨⟨hq, hcop, 1, ?_, fun _ _ ↦ by simp [siegelHeckeDiag1],
        by simp [siegelHeckeDiag1], by simp [siegelHeckeDiag1]⟩,
      ⟨hq, hcop, 2, ?_, fun _ _ ↦ by simp [siegelHeckeDiag2],
        by simp [siegelHeckeDiag2], by simp [siegelHeckeDiag2]⟩⟩
    · refine ⟨by simp [siegelHeckeDiag1], by simp [siegelHeckeDiag1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [siegelHeckeDiag1]
    · refine ⟨by simp [siegelHeckeDiag2], by simp [siegelHeckeDiag2], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [siegelHeckeDiag2]
      ring

/-- Canonical base-change homomorphism $V_{d, 0}(\mathcal{O}) \to_{\mathcal{O}} V_{d, 0}(K)$
induced by `MvPolynomial.map (algebraMap 𝒪 K)`. -/
@[expose]
noncomputable def siegelSymPowBaseChange (𝒪 K : Type*) [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K]
    (d : ℕ) : SiegelSymPow 𝒪 d →ₗ[𝒪] SiegelSymPow K d where
  toFun P := ⟨MvPolynomial.map (algebraMap 𝒪 K) P.1, P.2.map (algebraMap 𝒪 K)⟩
  map_add' P Q := Subtype.ext (map_add (MvPolynomial.map (algebraMap 𝒪 K)) P.1 Q.1)
  map_smul' r P := Subtype.ext (by
    change MvPolynomial.map (algebraMap 𝒪 K) (r • P.1) =
      r • MvPolynomial.map (algebraMap 𝒪 K) P.1
    rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_mul, MvPolynomial.map_C]
    rfl)

/-- Genuine integral lattice $V_{d, 0}(\mathcal{O}) \subset V_{d, 0}(K)$ as an
$\mathcal{O}$-submodule of `SiegelSymPow K d`. -/
@[expose]
noncomputable def siegelSymPowLattice (𝒪 K : Type*) [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K]
    (d : ℕ) : Submodule 𝒪 (SiegelSymPow K d) :=
  LinearMap.range (siegelSymPowBaseChange 𝒪 K d)

/-- **Integral Lattice Faithfulness and $\Gamma_B^{(2)}(N)$ / $\Delta_B(N)$ Stability**:
1. Whenever `algebraMap 𝒪 K` is injective, `siegelSymPowBaseChange 𝒪 K d` is injective, identifying
   `siegelSymPowLattice 𝒪 K d` with the free rank-$\binom{d + 3}{3}$ module `SiegelSymPow 𝒪 d`.
2. Every integral matrix `γ : Matrix (Fin 4) (Fin 4) 𝒪` intertwines `siegelSymPowBaseChange`.
3. Every element of $\Gamma_B^{(2)}(N)$ or $\Delta_B(N)$ (in particular every good-prime Hecke
   matrix in $\Delta_B(N, q)$) stabilizes the integral lattice $V_{d, 0}(\mathcal{O}) \subset
   V_{d, 0}(K)$. -/
theorem siegelSymPowLattice_stable_gammaBorel_and_deltaBorel (𝒪 K : Type*)
    [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] (d : ℕ) :
    (Function.Injective (algebraMap 𝒪 K) →
      Function.Injective (siegelSymPowBaseChange 𝒪 K d)) ∧
    (∀ (γ : Matrix (Fin 4) (Fin 4) 𝒪) (P : SiegelSymPow 𝒪 d),
      siegelSymPowAct (γ.map (algebraMap 𝒪 K)) (siegelSymPowBaseChange 𝒪 K d P) =
        siegelSymPowBaseChange 𝒪 K d (siegelSymPowAct γ P)) ∧
    (∀ (N : ℕ) (γ : Sp4Block ℤ), (IsGammaBorelSiegel N γ ∨ SiegelIsDeltaBorel N γ) →
      ∀ v ∈ siegelSymPowLattice 𝒪 K d,
        siegelSymPowAct ((sp4BlockToMat4 γ).map (Int.castRingHom K)) v ∈
          siegelSymPowLattice 𝒪 K d) := by
  have hequiv : ∀ (γ : Matrix (Fin 4) (Fin 4) 𝒪) (P : SiegelSymPow 𝒪 d),
      siegelSymPowAct (γ.map (algebraMap 𝒪 K)) (siegelSymPowBaseChange 𝒪 K d P) =
        siegelSymPowBaseChange 𝒪 K d (siegelSymPowAct γ P) := by
    intro γ P
    apply Subtype.ext
    change siegelMatAlgHom (γ.map (algebraMap 𝒪 K)) (MvPolynomial.map (algebraMap 𝒪 K) P.1) =
      MvPolynomial.map (algebraMap 𝒪 K) (siegelMatAlgHom γ P.1)
    induction P.1 using MvPolynomial.induction_on with
    | C a =>
      simp [siegelMatAlgHom]
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, MvPolynomial.map_X]
      congr 1
      simp only [siegelMatAlgHom, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.map_C,
        MvPolynomial.map_X, Matrix.map_apply]
  refine ⟨?_, hequiv, ?_⟩
  · intro hinj P Q hPQ
    apply Subtype.ext
    exact MvPolynomial.map_injective (algebraMap 𝒪 K) hinj (congrArg Subtype.val hPQ)
  · rintro N γ _ _ ⟨P, rfl⟩
    refine ⟨siegelSymPowAct ((sp4BlockToMat4 γ).map (Int.castRingHom 𝒪)) P, ?_⟩
    have hmap : ((sp4BlockToMat4 γ).map (Int.castRingHom 𝒪)).map (algebraMap 𝒪 K) =
        (sp4BlockToMat4 γ).map (Int.castRingHom K) := by
      ext i j
      simp
    rw [← hequiv, hmap]

end AlgebraicWeylModule

/-! ### 2. Siegel-Parabolic Kostant Shifted-Action Table and Parity -/

section SiegelKostantWeights

/-- Explicit Kostant shifted weights $w_j^P \bullet (a, b)$ for all four Siegel Kostant
representatives $w_j^P \in W^P$ ($j = 0, 1, 2, 3$):
$(a, b)$, $(a, -b - 2)$, $(b - 1, -a - 3)$, $(-b - 3, -a - 3)$. -/
theorem bndCohom_shiftedAct_siegel_all (a b : ℤ) :
    bndCohomShiftedAct (bndCohomKostantSiegel 0) ![a, b] = ![a, b] ∧
    bndCohomShiftedAct (bndCohomKostantSiegel 1) ![a, b] = ![a, -b - 2] ∧
    bndCohomShiftedAct (bndCohomKostantSiegel 2) ![a, b] = ![b - 1, -a - 3] ∧
    bndCohomShiftedAct (bndCohomKostantSiegel 3) ![a, b] = ![-b - 3, -a - 3] := by
  have hact : ∀ (w : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ),
      bndCohomShiftedAct w v = w *ᵥ (v + ![2, 1]) - ![2, 1] := fun _ _ ↦ rfl
  have hs0 : bndCohomKostantSiegel 0 = 1 := rfl
  have hs1 : bndCohomKostantSiegel 1 = Matrix.of ![![1, 0], ![0, -1]] := by decide
  have hs2 : bndCohomKostantSiegel 2 = Matrix.of ![![0, 1], ![-1, 0]] := by decide
  have hs3 : bndCohomKostantSiegel 3 = Matrix.of ![![0, -1], ![-1, 0]] := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hact, hs0, Matrix.one_mulVec, add_sub_cancel_right]
  · rw [hact, hs1]; ext i; fin_cases i <;> simp; ring
  · rw [hact, hs2]; ext i; fin_cases i <;> simp <;> ring
  · rw [hact, hs3]; ext i; fin_cases i <;> simp <;> ring

/-- **Regular-Weight $(2m + 2, 3)$ Siegel-Parabolic Kostant Table**: evaluating
$w_j^P \bullet (2m - 1, 0)$ for all $j \in \mathrm{Fin}\,4$ yields:
* $j = 0$: $(2m - 1, 0)$ ($\mathrm{Sym}^{2m - 1}$, dimension $2m$),
* $j = 1$: $(2m - 1, -2)$ ($\mathrm{Sym}^{2m + 1} \otimes \det^{-2}$, dimension $2m + 2$),
* $j = 2$: $(-1, -(2m + 2))$ ($\mathrm{Sym}^{2m + 1} \otimes \det^{-(2m + 2)}$, dimension
  $2m + 2$, odd elliptic weight $2m + 3$, odd central parity $(-1)^{2m + 1} = -1$),
* $j = 3$: $(-3, -(2m + 2))$ ($\mathrm{Sym}^{2m - 1} \otimes \det^{-(2m + 2)}$, dimension
  $2m$). -/
theorem bndCohom_shiftedAct_siegel_regWeight (m : ℕ) :
    bndCohomShiftedAct (bndCohomKostantSiegel 0) (bndCohomAlgWeight (bndCohomRegWeight m)) =
      ![2 * (m : ℤ) - 1, 0] ∧
    bndCohomShiftedAct (bndCohomKostantSiegel 1) (bndCohomAlgWeight (bndCohomRegWeight m)) =
      ![2 * (m : ℤ) - 1, -2] ∧
    bndCohomShiftedAct (bndCohomKostantSiegel 2) (bndCohomAlgWeight (bndCohomRegWeight m)) =
      ![-1, -(2 * (m : ℤ) + 2)] ∧
    bndCohomShiftedAct (bndCohomKostantSiegel 3) (bndCohomAlgWeight (bndCohomRegWeight m)) =
      ![-3, -(2 * (m : ℤ) + 2)] := by
  have hall := bndCohom_shiftedAct_siegel_all (2 * (m : ℤ) - 1) 0
  have hwt : bndCohomAlgWeight (bndCohomRegWeight m) = ![2 * (m : ℤ) - 1, 0] := by
    change ![((2 * m + 2 : ℕ) : ℤ) - 3, ((3 : ℕ) : ℤ) - 3] = _
    ext i; fin_cases i
    · change ((2 * m + 2 : ℕ) : ℤ) - 3 = 2 * (m : ℤ) - 1; push_cast; ring
    · rfl
  rw [hwt]
  refine ⟨hall.1, ?_, ?_, ?_⟩
  · rw [hall.2.1]; ext i; fin_cases i <;> simp
  · rw [hall.2.2.1]; ext i; fin_cases i <;> simp; ring
  · rw [hall.2.2.2]; ext i; fin_cases i <;> simp; ring

/-- Dimension of the irreducible $\mathrm{GL}_2$-module appearing in
$H^q(\mathfrak{u}_{P_{\mathrm{Si}}}, V_{k_1, k_2})$ at Siegel Kostant degree $q$:
$(k_1 - k_2 + 1, k_1 + k_2 - 3, k_1 + k_2 - 3, k_1 - k_2 + 1)$. -/
@[expose]
def siegelKostantDim (w : BndCohomSiegelWeight) : Fin 4 → ℕ
  | 0 => w.k1 - w.k2 + 1
  | 1 => w.k1 + w.k2 - 3
  | 2 => w.k1 + w.k2 - 3
  | 3 => w.k1 - w.k2 + 1

/-- Elliptic modular weight $(\mu_1 - \mu_2) + 2 = \dim(\mathrm{Sym}^{\mu_1 - \mu_2}) + 1$ attached
to the $\mathrm{GL}_2$-representation in $H^q(\mathfrak{u}_{P_{\mathrm{Si}}}, V_{k_1, k_2})$. -/
@[expose]
def siegelKostantEllipticWeight (w : BndCohomSiegelWeight) (q : Fin 4) : ℕ :=
  siegelKostantDim w q + 1

/-- **Siegel Kostant Dimensions, Euler Characteristic, $\det(\mathfrak{u}_{P_{\mathrm{Si}}})$
Duality, and Odd Central Parity**:
1. For every regular weight $w = (k_1, k_2)$, `siegelKostantDim w q` equals
   $(w_q^P \bullet \lambda)_0 - (w_q^P \bullet \lambda)_1 + 1$, satisfies Poincaré symmetry
   $d_q = d_{3 - q}$, has vanishing Euler characteristic $\sum (-1)^q d_q = 0$, and obeys the
   $\det(\mathfrak{u}_{P_{\mathrm{Si}}})$ duality shift $-3$ across paired degrees $(0, 3)$ and
   $(1, 2)$.
2. At regular weight $(2m + 2, 3)$ and degree $q = 2$, the $\mathrm{GL}_2$-module is
   $\mathrm{Sym}^{2m + 1} \otimes \det^{-(2m + 2)}$ of dimension $2m + 2$, odd elliptic weight
   $2m + 3$, odd central $-I_2$ sign $(-1)^{2m + 1} = -1$, and determinant twist matching the
   symplectic similitude exponent $k_1 + k_2 - 3 = 2m + 2$. -/
theorem siegelKostant_dim_euler_duality_and_parity {w : BndCohomSiegelWeight}
    (hk2 : 3 ≤ w.k2) (hk1 : w.k2 ≤ w.k1) (m : ℕ) :
    (∀ q : Fin 4,
      (siegelKostantDim w q : ℤ) =
        bndCohomShiftedAct (bndCohomKostantSiegel q) (bndCohomAlgWeight w) 0 -
        bndCohomShiftedAct (bndCohomKostantSiegel q) (bndCohomAlgWeight w) 1 + 1) ∧
    (∀ q : Fin 4, siegelKostantDim w q = siegelKostantDim w ⟨3 - q.1, by omega⟩) ∧
    (∑ q : Fin 4, (-1 : ℤ) ^ q.1 * (siegelKostantDim w q : ℤ)) = 0 ∧
    (bndCohomShiftedAct (bndCohomKostantSiegel 0) (bndCohomAlgWeight w) 0 +
        bndCohomShiftedAct (bndCohomKostantSiegel 3) (bndCohomAlgWeight w) 1 = -3 ∧
      bndCohomShiftedAct (bndCohomKostantSiegel 1) (bndCohomAlgWeight w) 0 +
        bndCohomShiftedAct (bndCohomKostantSiegel 2) (bndCohomAlgWeight w) 1 = -3) ∧
    (siegelKostantDim (bndCohomRegWeight m) 2 = 2 * m + 2 ∧
      siegelKostantEllipticWeight (bndCohomRegWeight m) 2 = 2 * m + 3 ∧
      (-1 : ℤ) ^ (2 * m + 1) = -1 ∧
      -(bndCohomShiftedAct (bndCohomKostantSiegel 2)
          (bndCohomAlgWeight (bndCohomRegWeight m)) 1) =
        ((bndCohomRegWeight m).k1 + (bndCohomRegWeight m).k2 - 3 : ℕ)) := by
  have hall := bndCohom_shiftedAct_siegel_all ((w.k1 : ℤ) - 3) ((w.k2 : ℤ) - 3)
  have hwt : bndCohomAlgWeight w = ![(w.k1 : ℤ) - 3, (w.k2 : ℤ) - 3] := rfl
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, ?_, ?_, ?_⟩
  · rw [hwt]
    fin_cases q
    · erw [hall.1]; dsimp [siegelKostantDim]; omega
    · erw [hall.2.1]; dsimp [siegelKostantDim]; omega
    · erw [hall.2.2.1]; dsimp [siegelKostantDim]; omega
    · erw [hall.2.2.2]; dsimp [siegelKostantDim]; omega
  · fin_cases q <;> rfl
  · rw [Fin.sum_univ_four]; dsimp [siegelKostantDim]; ring
  · rw [hwt, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
    constructor <;> simp <;> ring
  · have hreg := (bndCohom_shiftedAct_siegel_regWeight m).2.2.1
    have hrw : bndCohomRegWeight m = ⟨2 * m + 2, 3⟩ := rfl
    refine ⟨by rw [hrw]; dsimp [siegelKostantDim]; omega,
      by rw [hrw]; dsimp [siegelKostantEllipticWeight, siegelKostantDim]; omega,
      by rw [pow_succ, pow_mul]; norm_num, ?_⟩
    rw [hreg, hrw]; dsimp only; simp

end SiegelKostantWeights

/-! ### 3. Binary Symmetric Powers, Siegel Levi $M_{P_{\mathrm{Si}}}$, and Unipotent Lie Algebra
$\mathfrak{u}_{P_{\mathrm{Si}}}$ -/

section SiegelParabolicLie

/-- Binary symmetric power $\mathrm{Sym}^n(R^2)$ realized as homogeneous degree-`n` polynomials
in `MvPolynomial (Fin 2) R`. -/
abbrev SiegelSymPow2 (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R n

/-- Matrix algebra endomorphism on `MvPolynomial (Fin 2) R` sending
$Y_i \mapsto \sum_{j = 0}^1 A_{j, i} Y_j$. -/
@[expose]
noncomputable def siegelMat2AlgHom {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun i : Fin 2 ↦ ∑ j : Fin 2, MvPolynomial.C (A j i) * MvPolynomial.X j

/-- Generator and scalar evaluation formulas for `siegelMat2AlgHom`. -/
theorem siegelMat2AlgHom_X_and_C {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (∀ i : Fin 2, siegelMat2AlgHom A (MvPolynomial.X i) =
      ∑ j : Fin 2, MvPolynomial.C (A j i) * MvPolynomial.X j) ∧
    (∀ r : R, siegelMat2AlgHom A (MvPolynomial.C r) = MvPolynomial.C r) :=
  ⟨fun i ↦ by simp [siegelMat2AlgHom], fun r ↦ by simp [siegelMat2AlgHom]⟩

/-- Restricted $R$-linear action of `A : Matrix (Fin 2) (Fin 2) R` on `SiegelSymPow2 R n`. -/
@[expose]
noncomputable def siegelSymPow2Act {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin 2) (Fin 2) R) : Module.End R (SiegelSymPow2 R n) where
  toFun F := ⟨siegelMat2AlgHom A F.1, by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    have hlin : ∀ i : Fin 2,
        (∑ j : Fin 2, MvPolynomial.C (A j i) * MvPolynomial.X j).IsHomogeneous 1 := fun i ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
        MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X R j) (A j i)
    dsimp only [siegelMat2AlgHom]
    simpa only [one_mul] using
      F.2.aeval (g := fun i ↦ ∑ j : Fin 2, MvPolynomial.C (A j i) * MvPolynomial.X j) hlin⟩
  map_add' F G := Subtype.ext (map_add (siegelMat2AlgHom A) F.1 G.1)
  map_smul' r F := Subtype.ext (map_smul (siegelMat2AlgHom A) r F.1)

/-- Explicit binary monomial exponent vector $(a, b) \in \mathbb{N}^2$ as a `Fin 2 →₀ ℕ`. -/
@[expose]
noncomputable def siegelMonom2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- Coordinate evaluation of `siegelMonom2 a b`. -/
theorem siegelMonom2_apply (a b : ℕ) : siegelMonom2 a b 0 = a ∧ siegelMonom2 a b 1 = b :=
  ⟨by simp [siegelMonom2], by simp [siegelMonom2]⟩

/-- Total degree identity `(siegelMonom2 a b).degree = a + b`. -/
@[simp]
theorem siegelMonom2_degree (a b : ℕ) : (siegelMonom2 a b).degree = a + b := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two,
    (siegelMonom2_apply a b).1, (siegelMonom2_apply a b).2]

/-- Explicit expansion of `siegelMonom2 a b`. -/
theorem siegelMonom2_eq (a b : ℕ) :
    siegelMonom2 a b = Finsupp.single 0 a + Finsupp.single 1 b := rfl

/-- Explicit coordinate isomorphism $\mathrm{Sym}^n(R^2) \simeq_R R^{n + 1}$ sending
$\sum_{k = 0}^n c_k Y_0^{n - k} Y_1^k \mapsto c$. -/
@[expose]
noncomputable def siegelSymPow2CoordEquiv (R : Type*) [CommRing R] (n : ℕ) :
    SiegelSymPow2 R n ≃ₗ[R] (Fin (n + 1) → R) where
  toFun F k := F.1.coeff (siegelMonom2 (n - k.1) k.1)
  invFun c := ⟨∑ k : Fin (n + 1), MvPolynomial.monomial (siegelMonom2 (n - k.1) k.1) (c k), by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦
      MvPolynomial.isHomogeneous_monomial (c k) (by rw [siegelMonom2_degree]; omega)⟩
  left_inv F := by
    apply Subtype.ext
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_sum]
    have hdeg : m.degree = m 0 + m 1 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    by_cases hm : m.degree = n
    · let k₀ : Fin (n + 1) := ⟨m 1, by omega⟩
      have hmk : siegelMonom2 (n - k₀.1) k₀.1 = m := by
        ext i; fin_cases i
        · change siegelMonom2 (n - k₀.1) k₀.1 0 = m 0
          rw [(siegelMonom2_apply _ _).1]; dsimp [k₀]; omega
        · change siegelMonom2 (n - k₀.1) k₀.1 1 = m 1
          exact (siegelMonom2_apply _ _).2
      rw [Finset.sum_eq_single k₀]
      · simp [MvPolynomial.coeff_monomial, hmk]
      · intro k _ hk
        have hne : siegelMonom2 (n - k.1) k.1 ≠ m := fun h ↦ by
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
          rw [(siegelMonom2_apply _ _).2] at h1
          exact hk (Fin.ext h1)
        simp [MvPolynomial.coeff_monomial, hne]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · rw [F.2.coeff_eq_zero hm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : siegelMonom2 (n - k.1) k.1 ≠ m := fun h ↦ by
        have h1 : (siegelMonom2 (n - k.1) k.1).degree = n := by
          rw [siegelMonom2_degree]; omega
        exact hm (h ▸ h1)
      simp [MvPolynomial.coeff_monomial, hne]
  right_inv c := by
    funext k
    change (∑ j : Fin (n + 1), MvPolynomial.monomial (siegelMonom2 (n - j.1) j.1) (c j)).coeff
      (siegelMonom2 (n - k.1) k.1) = c k
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      have hne : siegelMonom2 (n - j.1) j.1 ≠ siegelMonom2 (n - k.1) k.1 := fun h ↦ by
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
        rw [(siegelMonom2_apply _ _).2, (siegelMonom2_apply _ _).2] at h1
        exact hj (Fin.ext h1)
      simp [MvPolynomial.coeff_monomial, hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  map_add' F G := by funext k; exact map_add (MvPolynomial.lcoeff R _) F.1 G.1
  map_smul' r F := by funext k; exact MvPolynomial.coeff_smul _ r F.1

/-- Exact rank $\mathrm{finrank}_R\,\mathrm{Sym}^n(R^2) = n + 1$. -/
theorem siegelSymPow2_finrank (R : Type*) [CommRing R] [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (SiegelSymPow2 R n) = n + 1 := by
  rw [(siegelSymPow2CoordEquiv R n).finrank_eq, Module.finrank_fin_fun]

/-- Central negation $-I_2$ acts on `SiegelSymPow2 R n` by $(-1)^n$, and diagonal matrices
$\mathrm{diag}(t_1, t_2)$ act on the basis monomial $Y_0^{n - k} Y_1^k$ by $t_1^{n - k} t_2^k$. -/
theorem siegelSymPow2Act_neg_one_and_diag {R : Type*} [CommRing R] (n : ℕ) :
    (∀ F : SiegelSymPow2 R n, siegelSymPow2Act (-1 : Matrix (Fin 2) (Fin 2) R) F =
      (-1 : R) ^ n • F) ∧
    (∀ (t₁ t₂ : R) (k : Fin (n + 1)),
      siegelSymPow2Act (Matrix.diagonal ![t₁, t₂])
        ((siegelSymPow2CoordEquiv R n).symm (Pi.single k 1)) =
      (t₁ ^ (n - k.1) * t₂ ^ k.1) •
        ((siegelSymPow2CoordEquiv R n).symm (Pi.single k 1))) := by
  constructor
  · intro F
    apply Subtype.ext
    have hg : (fun i : Fin 2 ↦ ∑ j : Fin 2, MvPolynomial.C ((-1 : Matrix (Fin 2) (Fin 2) R) j i) *
        MvPolynomial.X j) = (-1 : R) • fun i : Fin 2 ↦ MvPolynomial.X i := by
      funext i; fin_cases i <;> simp [Fin.sum_univ_two]
    change siegelMat2AlgHom (-1 : Matrix (Fin 2) (Fin 2) R) F.1 = (-1 : R) ^ n • F.1
    rw [siegelMat2AlgHom, hg]
    have h1 := F.2.aeval_smul (R := R) (S := MvPolynomial (Fin 2) R) (-1 : R)
      (fun i : Fin 2 ↦ MvPolynomial.X i)
    have hid : MvPolynomial.aeval (fun i : Fin 2 ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) R))
        F.1 = F.1 := by
      have heq : MvPolynomial.aeval (fun i : Fin 2 ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) R)) =
          AlgHom.id R (MvPolynomial (Fin 2) R) := MvPolynomial.algHom_ext fun i ↦ by simp
      exact congrArg (fun f : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R ↦ f F.1) heq
    rw [h1, hid]
  · intro t₁ t₂ k
    apply Subtype.ext
    have hbasis : ((siegelSymPow2CoordEquiv R n).symm (Pi.single k (1 : R))).1 =
        MvPolynomial.X 0 ^ (n - k.1) * MvPolynomial.X 1 ^ k.1 := by
      change ∑ j : Fin (n + 1), MvPolynomial.monomial (siegelMonom2 (n - j.1) j.1)
        (Pi.single k (1 : R) j) = _
      rw [Finset.sum_eq_single k]
      · rw [Pi.single_eq_same, siegelMonom2, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      · intro j _ hjk
        rw [Pi.single_eq_of_ne hjk, map_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    change siegelMat2AlgHom (Matrix.diagonal ![t₁, t₂])
      ((siegelSymPow2CoordEquiv R n).symm (Pi.single k (1 : R))).1 =
      (t₁ ^ (n - k.1) * t₂ ^ k.1) • ((siegelSymPow2CoordEquiv R n).symm (Pi.single k (1 : R))).1
    rw [hbasis, map_mul, map_pow, map_pow]
    have h0 : siegelMat2AlgHom (Matrix.diagonal ![t₁, t₂]) (MvPolynomial.X 0) =
        MvPolynomial.C t₁ * MvPolynomial.X 0 := by
      simp [siegelMat2AlgHom, Fin.sum_univ_two]
    have h1 : siegelMat2AlgHom (Matrix.diagonal ![t₁, t₂]) (MvPolynomial.X 1) =
        MvPolynomial.C t₂ * MvPolynomial.X 1 := by
      simp [siegelMat2AlgHom, Fin.sum_univ_two]
    rw [h0, h1, mul_pow, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, map_mul]
    ring

/-- Block matrix embedding $\mathrm{diag}(A, D)$ of the Siegel Levi into `Matrix (Fin 4) (Fin 4) R`.
-/
@[expose]
def siegelLeviMat {R : Type*} [CommRing R] (A D : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![A 0 0, A 0 1, 0, 0;
     A 1 0, A 1 1, 0, 0;
     0, 0, D 0 0, D 0 1;
     0, 0, D 1 0, D 1 1]

/-- Multiplicativity of `siegelLeviMat`. -/
theorem siegelLeviMat_mul {R : Type*} [CommRing R] (A₁ D₁ A₂ D₂ : Matrix (Fin 2) (Fin 2) R) :
    siegelLeviMat A₁ D₁ * siegelLeviMat A₂ D₂ = siegelLeviMat (A₁ * A₂) (D₁ * D₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [siegelLeviMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

/-- Identity law for `siegelLeviMat`. -/
@[simp]
theorem siegelLeviMat_one (R : Type*) [CommRing R] :
    siegelLeviMat (1 : Matrix (Fin 2) (Fin 2) R) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [siegelLeviMat]

/-- Invertible Siegel Levi embedding $m : \mathrm{GL}_2(R) \times R^\times \hookrightarrow
\mathrm{GSp}_4(R)$, $m(A, \nu) = \mathrm{diag}(A, \nu (A^{\mathsf{T}})^{-1})$. -/
@[expose]
def siegelLeviGL {R : Type*} [CommRing R] (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 4) R where
  val := siegelLeviMat A.1 ((ν : R) • (A⁻¹).1ᵀ)
  inv := siegelLeviMat (A⁻¹).1 (((ν⁻¹ : Rˣ) : R) • A.1ᵀ)
  val_inv := by
    rw [siegelLeviMat_mul]
    have hA : A.1 * (A⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel A)
    have hD : ((ν : R) • (A⁻¹).1ᵀ) * (((ν⁻¹ : Rˣ) : R) • A.1ᵀ) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul,
        ← Matrix.transpose_mul, hA, Matrix.transpose_one]
    rw [hA, hD, siegelLeviMat_one]
  inv_val := by
    rw [siegelLeviMat_mul]
    have hA : (A⁻¹).1 * A.1 = 1 := congrArg Units.val (inv_mul_cancel A)
    have hD : (((ν⁻¹ : Rˣ) : R) • A.1ᵀ) * ((ν : R) • (A⁻¹).1ᵀ) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul,
        ← Matrix.transpose_mul, hA, Matrix.transpose_one]
    rw [hA, hD, siegelLeviMat_one]

/-- The Siegel Levi embedding is an injective group homomorphism landing in $\mathrm{GSp}_4(R)$
with similitude $\nu$ (and in $\mathrm{Sp}_4(R)$ when $\nu = 1$). -/
theorem siegelLeviGL_props {R : Type*} [CommRing R] :
    (∀ A B : Matrix.GeneralLinearGroup (Fin 2) R, ∀ ν₁ ν₂ : Rˣ,
      siegelLeviGL (A * B) (ν₁ * ν₂) = siegelLeviGL A ν₁ * siegelLeviGL B ν₂) ∧
    (siegelLeviGL (1 : Matrix.GeneralLinearGroup (Fin 2) R) 1 = 1) ∧
    ((siegelLeviGL (-1 : Matrix.GeneralLinearGroup (Fin 2) R) 1).1 = -1) ∧
    (Function.Injective fun p : Matrix.GeneralLinearGroup (Fin 2) R × Rˣ ↦
      siegelLeviGL p.1 p.2) ∧
    (∀ (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : Rˣ),
      (siegelLeviGL A ν).1ᵀ * bndCohomStdJ R * (siegelLeviGL A ν).1 =
        (ν : R) • bndCohomStdJ R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B ν₁ ν₂
    apply Units.ext
    change siegelLeviMat (A.1 * B.1) (((ν₁ * ν₂ : Rˣ) : R) • ((A * B)⁻¹).1ᵀ) =
      siegelLeviMat A.1 ((ν₁ : R) • (A⁻¹).1ᵀ) * siegelLeviMat B.1 ((ν₂ : R) • (B⁻¹).1ᵀ)
    rw [siegelLeviMat_mul, _root_.mul_inv_rev, Units.val_mul]
    congr 1
    change ((ν₁ : R) * (ν₂ : R)) • ((B⁻¹).1 * (A⁻¹).1)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · apply Units.ext
    change siegelLeviMat (1 : Matrix (Fin 2) (Fin 2) R)
      ((1 : R) • ((1 : Matrix.GeneralLinearGroup (Fin 2) R)⁻¹).1ᵀ) = 1
    rw [inv_one, Units.val_one, Matrix.transpose_one, one_smul, siegelLeviMat_one]
  · change siegelLeviMat (-1 : Matrix (Fin 2) (Fin 2) R)
      ((1 : R) • ((-1 : Matrix.GeneralLinearGroup (Fin 2) R)⁻¹).1ᵀ) = -1
    have hneg : ((-1 : Matrix.GeneralLinearGroup (Fin 2) R)⁻¹).1 = -1 := by
      have h : (-1 : Matrix.GeneralLinearGroup (Fin 2) R)⁻¹ = -1 := inv_neg_one
      rw [h]; rfl
    rw [hneg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [siegelLeviMat]
  · rintro ⟨A₁, ν₁⟩ ⟨A₂, ν₂⟩ h
    have hval := congrArg Units.val h
    have hA : A₁ = A₂ := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j
      · simpa [siegelLeviGL, siegelLeviMat] using congrFun (congrFun hval 0) 0
      · simpa [siegelLeviGL, siegelLeviMat] using congrFun (congrFun hval 0) 1
      · simpa [siegelLeviGL, siegelLeviMat] using congrFun (congrFun hval 1) 0
      · simpa [siegelLeviGL, siegelLeviMat] using congrFun (congrFun hval 1) 1
    subst hA
    have hD : (ν₁ : R) • (A₁⁻¹).1ᵀ = (ν₂ : R) • (A₁⁻¹).1ᵀ := by
      ext i j; fin_cases i <;> fin_cases j
      · simpa [siegelLeviGL, siegelLeviMat] using congrFun (congrFun hval 2) 2
      · simpa [siegelLeviGL, siegelLeviMat] using congrFun (congrFun hval 2) 3
      · simpa [siegelLeviGL, siegelLeviMat] using congrFun (congrFun hval 3) 2
      · simpa [siegelLeviGL, siegelLeviMat] using congrFun (congrFun hval 3) 3
    have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M * A₁.1ᵀ) hD
    have hinv : (A₁⁻¹).1ᵀ * A₁.1ᵀ = 1 := by
      rw [← Matrix.transpose_mul]
      have h1 : A₁.1 * (A₁⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel A₁)
      rw [h1, Matrix.transpose_one]
    simp only [Matrix.smul_mul, hinv] at hmul
    have hν : ν₁ = ν₂ := Units.ext <| by
      simpa using congrFun (congrFun hmul 0) 0
    exact Prod.ext rfl hν
  · intro A ν
    have hblk : (siegelLeviGL A ν).1 = sp4BlockToMat4 ⟨A.1, 0, 0, (ν : R) • (A⁻¹).1ᵀ⟩ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [siegelLeviGL, siegelLeviMat, sp4BlockToMat4]
    rw [hblk, ← isSimilitudeBlock_iff_mat4]
    refine ⟨by simp, by simp, ?_⟩
    dsimp only
    rw [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, Matrix.mul_smul, ← Matrix.transpose_mul]
    have h1 : (A⁻¹).1 * A.1 = 1 := congrArg Units.val (inv_mul_cancel A)
    rw [h1, Matrix.transpose_one]

/-- Explicit matrix entry formulas for `(siegelLeviGL A ν).1`. -/
theorem siegelLeviGL_val_entries {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : Rˣ) :
    (siegelLeviGL A ν).1 = !![A.1 0 0, A.1 0 1, 0, 0; A.1 1 0, A.1 1 1, 0, 0;
      0, 0, (ν : R) * (A⁻¹).1 0 0, (ν : R) * (A⁻¹).1 1 0;
      0, 0, (ν : R) * (A⁻¹).1 0 1, (ν : R) * (A⁻¹).1 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [siegelLeviGL, siegelLeviMat]

/-- Element $X(b_{00}, b_{01}, b_{11}) = u(b_{00}, b_{01}, b_{11}) - I_4$ of the abelian Siegel
unipotent Lie algebra $\mathfrak{u}_{P_{\mathrm{Si}}}(R) \subset \mathfrak{sp}_4(R)$. -/
@[expose]
def siegelUnipLieMat {R : Type*} [CommRing R] (b00 b01 b11 : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, b00, b01; 0, 0, b01, b11; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Relation $X(b_{00}, b_{01}, b_{11}) = u(b_{00}, b_{01}, b_{11}) - I_4$ with
`bndCohomSiegelUnip`. -/
theorem siegelUnipLieMat_eq_sub_one {R : Type*} [CommRing R] (b00 b01 b11 : R) :
    siegelUnipLieMat b00 b01 b11 = bndCohomSiegelUnip b00 b01 b11 - 1 := by
  have hu : bndCohomSiegelUnip b00 b01 b11 =
      !![1, 0, b00, b01; 0, 1, b01, b11; 0, 0, 1, 0; 0, 0, 0, 1] := rfl
  rw [hu]; ext i j; fin_cases i <;> fin_cases j <;> simp [siegelUnipLieMat]

/-- The $3$-dimensional abelian Siegel unipotent Lie algebra $\mathfrak{u}_{P_{\mathrm{Si}}}(R)
\le \mathrm{Mat}_{4 \times 4}(R)$ as an $R$-submodule. -/
@[expose]
def siegelUnipLie (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 4) (Fin 4) R) where
  carrier := { X | ∃ b00 b01 b11 : R, X = siegelUnipLieMat b00 b01 b11 }
  zero_mem' := ⟨0, 0, 0, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [siegelUnipLieMat]⟩
  add_mem' := by
    rintro _ _ ⟨a0, a1, a2, rfl⟩ ⟨b0, b1, b2, rfl⟩
    refine ⟨a0 + b0, a1 + b1, a2 + b2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [siegelUnipLieMat]
  smul_mem' := by
    rintro c _ ⟨a0, a1, a2, rfl⟩
    refine ⟨c * a0, c * a1, c * a2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [siegelUnipLieMat]

/-- Explicit $R$-linear isomorphism $\mathfrak{u}_{P_{\mathrm{Si}}}(R) \simeq_R R^3$. -/
@[expose]
def siegelUnipLieEquivFin3 (R : Type*) [CommRing R] : siegelUnipLie R ≃ₗ[R] (Fin 3 → R) where
  toFun X := ![X.1 0 2, X.1 0 3, X.1 1 3]
  invFun v := ⟨siegelUnipLieMat (v 0) (v 1) (v 2), ⟨v 0, v 1, v 2, rfl⟩⟩
  left_inv := by
    rintro ⟨_, b00, b01, b11, rfl⟩
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [siegelUnipLieMat]
  right_inv v := by
    ext i; fin_cases i <;> simp [siegelUnipLieMat]
  map_add' X Y := by ext i; fin_cases i <;> simp
  map_smul' c X := by ext i; fin_cases i <;> simp

/-- Standard basis elements $E_0, E_1, E_2$ of $\mathfrak{u}_{P_{\mathrm{Si}}}(R)$. -/
@[expose]
def siegelUnipBasis {R : Type*} [CommRing R] : Fin 3 → siegelUnipLie R
  | 0 => ⟨siegelUnipLieMat 1 0 0, ⟨1, 0, 0, rfl⟩⟩
  | 1 => ⟨siegelUnipLieMat 0 1 0, ⟨0, 1, 0, rfl⟩⟩
  | 2 => ⟨siegelUnipLieMat 0 0 1, ⟨0, 0, 1, rfl⟩⟩

/-- Matrix and coordinate evaluation API for `siegelUnipLieMat` and `siegelUnipBasis`. -/
theorem siegelUnipLie_basis_api {R : Type*} [CommRing R] (b00 b01 b11 : R) :
    (siegelUnipLieMat b00 b01 b11 = !![0, 0, b00, b01; 0, 0, b01, b11; 0, 0, 0, 0; 0, 0, 0, 0]) ∧
    (siegelUnipBasis (R := R) 0 = ⟨siegelUnipLieMat 1 0 0, ⟨1, 0, 0, rfl⟩⟩) ∧
    (siegelUnipBasis (R := R) 1 = ⟨siegelUnipLieMat 0 1 0, ⟨0, 1, 0, rfl⟩⟩) ∧
    (siegelUnipBasis (R := R) 2 = ⟨siegelUnipLieMat 0 0 1, ⟨0, 0, 1, rfl⟩⟩) ∧
    (siegelUnipLieMat b00 b01 b11 0 2 = b00 ∧ siegelUnipLieMat b00 b01 b11 0 3 = b01 ∧
      siegelUnipLieMat b00 b01 b11 1 3 = b11) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every matrix in $\mathfrak{u}_{P_{\mathrm{Si}}}(R)$ lies in $\mathfrak{sp}_4(R)$, has
trivial associative product $X Y = 0$ (hence abelian Lie bracket $[X, Y] = 0$). -/
theorem siegelUnipLie_sp4_and_abelian {R : Type*} [CommRing R]
    (a00 a01 a11 b00 b01 b11 : R) :
    (siegelUnipLieMat a00 a01 a11)ᵀ * bndCohomStdJ R +
      bndCohomStdJ R * siegelUnipLieMat a00 a01 a11 = 0 ∧
    siegelUnipLieMat a00 a01 a11 * siegelUnipLieMat b00 b01 b11 = 0 ∧
    siegelUnipLieMat a00 a01 a11 * siegelUnipLieMat b00 b01 b11 -
      siegelUnipLieMat b00 b01 b11 * siegelUnipLieMat a00 a01 a11 = 0 := by
  have hmul : ∀ x0 x1 x2 y0 y1 y2 : R,
      siegelUnipLieMat x0 x1 x2 * siegelUnipLieMat y0 y1 y2 = 0 := fun x0 x1 x2 y0 y1 y2 ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_four] <;>
      dsimp [siegelUnipLieMat] <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> ring
  refine ⟨?_, hmul _ _ _ _ _ _, by rw [hmul, hmul, sub_self]⟩
  have hJ : bndCohomStdJ R = !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0] := rfl
  rw [hJ]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Fin.sum_univ_four] <;>
    dsimp [siegelUnipLieMat] <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> ring

/-- Exact dimension $\dim_k\,\mathfrak{u}_{P_{\mathrm{Si}}}(k) = 3$ over every field `k`. -/
theorem siegelUnipLie_finrank (k : Type*) [Field k] :
    Module.finrank k (siegelUnipLie k) = 3 := by
  rw [(siegelUnipLieEquivFin3 k).finrank_eq, Module.finrank_fin_fun]

/-- Adjoint conjugation action $\mathrm{Ad}(m(A, \nu)) : X \mapsto m(A, \nu) X m(A, \nu)^{-1}$
of the Siegel Levi $M_{P_{\mathrm{Si}}}(R)$ on $\mathfrak{u}_{P_{\mathrm{Si}}}(R)$. -/
@[expose]
def siegelLeviAd {R : Type*} [CommRing R] (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : Rˣ) :
    siegelUnipLie R →ₗ[R] siegelUnipLie R where
  toFun X :=
    ⟨(siegelLeviGL A ν).1 * X.1 * (siegelLeviGL A ν)⁻¹.1, by
      rcases X.2 with ⟨b00, b01, b11, hX⟩
      refine ⟨((ν⁻¹ : Rˣ) : R) * (A.1 0 0 * (b00 * A.1 0 0 + b01 * A.1 0 1) +
            A.1 0 1 * (b01 * A.1 0 0 + b11 * A.1 0 1)),
        ((ν⁻¹ : Rˣ) : R) * (A.1 0 0 * (b00 * A.1 1 0 + b01 * A.1 1 1) +
            A.1 0 1 * (b01 * A.1 1 0 + b11 * A.1 1 1)),
        ((ν⁻¹ : Rˣ) : R) * (A.1 1 0 * (b00 * A.1 1 0 + b01 * A.1 1 1) +
            A.1 1 1 * (b01 * A.1 1 0 + b11 * A.1 1 1)), ?_⟩
      change siegelLeviMat A.1 ((ν : R) • (A⁻¹).1ᵀ) * X.1 *
        siegelLeviMat (A⁻¹).1 (((ν⁻¹ : Rˣ) : R) • A.1ᵀ) = _
      rw [hX]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
        dsimp [siegelLeviMat, siegelUnipLieMat] <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> ring⟩
  map_add' X Y := Subtype.ext (by simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul])
  map_smul' r X := Subtype.ext (by simp only [Submodule.coe_smul, RingHom.id_apply,
    Matrix.mul_smul, Matrix.smul_mul])

/-- Explicit formula for `siegelLeviAd A ν` on `siegelUnipLieMat b00 b01 b11`. -/
theorem siegelLeviAd_apply_mat {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : Rˣ) (b00 b01 b11 : R) :
    (siegelLeviAd A ν ⟨siegelUnipLieMat b00 b01 b11, ⟨b00, b01, b11, rfl⟩⟩).1 =
      siegelUnipLieMat
        (((ν⁻¹ : Rˣ) : R) * (A.1 0 0 * (b00 * A.1 0 0 + b01 * A.1 0 1) +
          A.1 0 1 * (b01 * A.1 0 0 + b11 * A.1 0 1)))
        (((ν⁻¹ : Rˣ) : R) * (A.1 0 0 * (b00 * A.1 1 0 + b01 * A.1 1 1) +
          A.1 0 1 * (b01 * A.1 1 0 + b11 * A.1 1 1)))
        (((ν⁻¹ : Rˣ) : R) * (A.1 1 0 * (b00 * A.1 1 0 + b01 * A.1 1 1) +
          A.1 1 1 * (b01 * A.1 1 0 + b11 * A.1 1 1))) := by
  change siegelLeviMat A.1 ((ν : R) • (A⁻¹).1ᵀ) * siegelUnipLieMat b00 b01 b11 *
    siegelLeviMat (A⁻¹).1 (((ν⁻¹ : Rˣ) : R) • A.1ᵀ) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
    dsimp [siegelLeviMat, siegelUnipLieMat] <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> ring

/-- Group-action laws for `siegelLeviAd`. -/
theorem siegelLeviAd_mul_and_one {R : Type*} [CommRing R] :
    (∀ (A B : Matrix.GeneralLinearGroup (Fin 2) R) (ν₁ ν₂ : Rˣ) (X : siegelUnipLie R),
      siegelLeviAd (A * B) (ν₁ * ν₂) X = siegelLeviAd A ν₁ (siegelLeviAd B ν₂ X)) ∧
    (∀ X : siegelUnipLie R, siegelLeviAd (1 : Matrix.GeneralLinearGroup (Fin 2) R) 1 X = X) := by
  constructor
  · intro A B ν₁ ν₂ X
    apply Subtype.ext
    change (siegelLeviGL (A * B) (ν₁ * ν₂)).1 * X.1 * (siegelLeviGL (A * B) (ν₁ * ν₂))⁻¹.1 =
      (siegelLeviGL A ν₁).1 * ((siegelLeviGL B ν₂).1 * X.1 * (siegelLeviGL B ν₂)⁻¹.1) *
        (siegelLeviGL A ν₁)⁻¹.1
    rw [siegelLeviGL_props.1, _root_.mul_inv_rev]
    simp only [Units.val_mul, Matrix.mul_assoc]
  · intro X
    apply Subtype.ext
    change (siegelLeviGL (1 : Matrix.GeneralLinearGroup (Fin 2) R) 1).1 * X.1 *
      (siegelLeviGL (1 : Matrix.GeneralLinearGroup (Fin 2) R) 1)⁻¹.1 = X.1
    rw [siegelLeviGL_props.2.1, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]

/-- Explicit $M_{P_{\mathrm{Si}}}$-equivariant isomorphism
$\mathfrak{u}_{P_{\mathrm{Si}}}(R) \simeq_R \mathrm{Sym}^2(R^2)$ over any $\mathbb{Q}$-algebra `R`,
sending $X(b_{00}, b_{01}, b_{11}) \mapsto b_{00} Y_0^2 + 2 b_{01} Y_0 Y_1 + b_{11} Y_1^2$. -/
@[expose]
noncomputable def siegelUnipLieEquivSym2 (R : Type*) [CommRing R] [Algebra ℚ R] :
    siegelUnipLie R ≃ₗ[R] SiegelSymPow2 R 2 :=
  (siegelUnipLieEquivFin3 R).trans
    { toFun := fun v ↦ (siegelSymPow2CoordEquiv R 2).symm ![v 0, 2 * v 1, v 2]
      invFun := fun F ↦ ![siegelSymPow2CoordEquiv R 2 F 0,
        (2⁻¹ : ℚ) • siegelSymPow2CoordEquiv R 2 F 1, siegelSymPow2CoordEquiv R 2 F 2]
      left_inv := fun v ↦ by
        have h2 : (2⁻¹ : ℚ) • ((2 : R) * v 1) = v 1 := by
          rw [Algebra.smul_def, ← mul_assoc, show (algebraMap ℚ R 2⁻¹) * (2 : R) = 1 from by
            rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num, one_mul]
        ext i; fin_cases i <;> simp [h2]
      right_inv := fun F ↦ by
        apply (siegelSymPow2CoordEquiv R 2).injective
        rw [LinearEquiv.apply_symm_apply]
        have h2 : (2 : R) * ((2⁻¹ : ℚ) • siegelSymPow2CoordEquiv R 2 F 1) =
            siegelSymPow2CoordEquiv R 2 F 1 := by
          rw [Algebra.smul_def, ← mul_assoc, show (2 : R) * algebraMap ℚ R 2⁻¹ = 1 from by
            rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num, one_mul]
        ext i; fin_cases i <;> simp [h2]
      map_add' := fun u v ↦ by
        rw [← map_add]; congr 1; ext i; fin_cases i <;> simp; ring
      map_smul' := fun r v ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext i; fin_cases i <;> simp; ring }

/-- Exact $M_{P_{\mathrm{Si}}}$-equivariance of `siegelUnipLieEquivSym2`:
$\mathrm{Ad}(m(A, \nu))$ corresponds to $\nu^{-1} \mathrm{Sym}^2(A)$. -/
theorem siegelUnipLieEquivSym2_equivariant {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : Rˣ) (X : siegelUnipLie R) :
    siegelUnipLieEquivSym2 R (siegelLeviAd A ν X) =
      ((ν⁻¹ : Rˣ) : R) • siegelSymPow2Act A.1 (siegelUnipLieEquivSym2 R X) := by
  rcases X with ⟨_, b00, b01, b11, rfl⟩
  apply Subtype.ext
  have hsym : ∀ u0 u1 u2 : R,
      ((siegelSymPow2CoordEquiv R 2).symm ![u0, u1, u2]).1 =
        MvPolynomial.C u0 * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C u1 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.C u2 * MvPolynomial.X 1 ^ 2 := by
    intro u0 u1 u2
    change ∑ k : Fin 3, MvPolynomial.monomial (siegelMonom2 (2 - k.1) k.1) (![u0, u1, u2] k) = _
    rw [Fin.sum_univ_three]
    have hm0 : MvPolynomial.monomial (siegelMonom2 2 0) u0 =
        MvPolynomial.C u0 * MvPolynomial.X 0 ^ 2 := by
      simp [siegelMonom2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
    have hm1 : MvPolynomial.monomial (siegelMonom2 1 1) u1 =
        MvPolynomial.C u1 * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.C_mul_monomial, mul_one]; rfl
    have hm2 : MvPolynomial.monomial (siegelMonom2 0 2) u2 =
        MvPolynomial.C u2 * MvPolynomial.X 1 ^ 2 := by
      simp [siegelMonom2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two] using
      congrArg₂ (· + ·) (congrArg₂ (· + ·) hm0 hm1) hm2
  have hAd := siegelLeviAd_apply_mat A ν b00 b01 b11
  dsimp only [siegelUnipLieEquivSym2, LinearEquiv.trans_apply, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower, siegelSymPow2Act]
  rw [hsym, hsym]
  simp only [siegelUnipLieEquivFin3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [hAd]
  dsimp [siegelUnipLieMat]
  simp only [map_add, map_mul, map_pow, siegelMat2AlgHom, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Fin.sum_univ_two, Algebra.smul_def,
    map_ofNat]
  ring

end SiegelParabolicLie

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
