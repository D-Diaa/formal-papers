module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization

/-!
# Ruppert--Gao PDE Criterion for Absolute Irreducibility of Plane Curves

This module develops the Ruppert--Gao partial differential equation criterion for absolute
irreducibility of bivariate polynomials $f \in R[X_0, X_1]$:

1. **Ruppert--Gao PDE space (`MvPolynomial.RuppertSpace`)**: the $R$-submodule of pairs
   $(g, h) \in R[X_0, X_1]^2$ with $\deg_{X_0}(g) < \deg_{X_0}(f)$,
   $\deg_{X_1}(g) \le \deg_{X_1}(f)$, $\deg_{X_0}(h) \le \deg_{X_0}(f)$,
   $\deg_{X_1}(h) < \deg_{X_1}(f)$ solving
   $$f \cdot \Bigl(\frac{\partial h}{\partial X_0} - \frac{\partial g}{\partial X_1}\Bigr)
     - \frac{\partial f}{\partial X_0} h + \frac{\partial f}{\partial X_1} g = 0.$$
   An explicit linear equivalence `MvPolynomial.ruppertSpaceEquivKer` identifies
   `MvPolynomial.RuppertSpace f` with the kernel of an explicit matrix `MvPolynomial.ruppertMatrix`
   commuting with ring homomorphisms.
2. **Reducibility lower bound (`MvPolynomial.two_le_finrank_ruppertSpace_of_not_irreducible`)**:
   over any field $F$ with $\mathrm{char}(F) = 0$ or $\deg(f) < \mathrm{char}(F)$, every reducible
   squarefree polynomial $f \in F[X_0, X_1]$ of positive degree satisfies
   $\dim_F \mathrm{RuppertSpace}(f) \ge 2$.
3. **Absolute-irreducibility upper bound
   (`MvPolynomial.finrank_ruppertSpace_eq_one_of_isAbsolutelyIrreducible`)**: over any field $F$
   of characteristic $0$, every absolutely irreducible polynomial $f \in F[X_0, X_1]$ satisfies
   $\dim_F \mathrm{RuppertSpace}(f) = 1$, spanned by
   $(\partial f / \partial X_0, \partial f / \partial X_1)$.

## Main declarations

* `MvPolynomial.RuppertSpace`, `MvPolynomial.ruppertSpace_def`,
  `MvPolynomial.mem_ruppertSpace_iff`, `MvPolynomial.pderiv_pair_mem_ruppertSpace`,
  `MvPolynomial.finite_ruppertSpace`.
* `MvPolynomial.ruppertMatrix`, `MvPolynomial.ruppertMatrix_map`,
  `MvPolynomial.ruppertSpaceEquivKer`, `MvPolynomial.ruppertSpaceEquivKer_apply`,
  `MvPolynomial.ruppertSpaceEquivKer_symm_apply`.
* `MvPolynomial.two_le_finrank_ruppertSpace_of_not_irreducible`,
  `MvPolynomial.finrank_ruppertSpace_eq_one_of_isAbsolutelyIrreducible`.
-/

public section

open scoped Polynomial.Bivariate nonZeroDivisors

namespace MvPolynomial

/-! ### 1. Ruppert--Gao PDE space and explicit matrix representation -/

section RuppertSpaceDef

variable {R : Type*} [CommRing R]

/-- The Ruppert--Gao PDE solution space associated to a bivariate polynomial
`f ∈ R[X_0, X_1]`: pairs `(g, h)` of polynomials whose monomial supports satisfy
`s 0 < deg_{X_0}(f), s 1 ≤ deg_{X_1}(f)` for `g` and `s 0 ≤ deg_{X_0}(f), s 1 < deg_{X_1}(f)`
for `h`, solving the closed logarithmic `1`-form PDE
`f * (∂h/∂X_0 - ∂g/∂X_1) - (∂f/∂X_0) * h + (∂f/∂X_1) * g = 0`. -/
def RuppertSpace (f : MvPolynomial (Fin 2) R) :
    Submodule R (MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) where
  carrier :=
    {gh | (∀ s ∈ gh.1.support, s 0 < f.degreeOf 0 ∧ s 1 ≤ f.degreeOf 1) ∧
          (∀ s ∈ gh.2.support, s 0 ≤ f.degreeOf 0 ∧ s 1 < f.degreeOf 1) ∧
          f * (pderiv 0 gh.2 - pderiv 1 gh.1) - pderiv 0 f * gh.2 + pderiv 1 f * gh.1 = 0}
  add_mem' {a b} ha hb := by
    classical
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp (support_add hs) with h | h
      · exact ha.1 s h
      · exact hb.1 s h
    · rcases Finset.mem_union.mp (support_add hs) with h | h
      · exact ha.2.1 s h
      · exact hb.2.1 s h
    · have ha' := ha.2.2
      have hb' := hb.2.2
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      linear_combination ha' + hb'
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    classical
    refine ⟨fun s hs ↦ hx.1 s (support_smul hs), fun s hs ↦ hx.2.1 s (support_smul hs), ?_⟩
    have hx' := hx.2.2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_C_mul, pderiv_C_mul]
    linear_combination C c * hx'

/-- Definitional membership characterization of `MvPolynomial.RuppertSpace`. -/
theorem ruppertSpace_def (f : MvPolynomial (Fin 2) R)
    (gh : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) :
    gh ∈ RuppertSpace f ↔
      (∀ s ∈ gh.1.support, s 0 < f.degreeOf 0 ∧ s 1 ≤ f.degreeOf 1) ∧
      (∀ s ∈ gh.2.support, s 0 ≤ f.degreeOf 0 ∧ s 1 < f.degreeOf 1) ∧
      f * (pderiv 0 gh.2 - pderiv 1 gh.1) - pderiv 0 f * gh.2 + pderiv 1 f * gh.1 = 0 :=
  Iff.rfl

/-- Simplification characterization of membership in `MvPolynomial.RuppertSpace`. -/
@[simp, grind =]
theorem mem_ruppertSpace_iff {f : MvPolynomial (Fin 2) R}
    {gh : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R} :
    gh ∈ RuppertSpace f ↔
      (∀ s ∈ gh.1.support, s 0 < f.degreeOf 0 ∧ s 1 ≤ f.degreeOf 1) ∧
      (∀ s ∈ gh.2.support, s 0 ≤ f.degreeOf 0 ∧ s 1 < f.degreeOf 1) ∧
      f * (pderiv 0 gh.2 - pderiv 1 gh.1) - pderiv 0 f * gh.2 + pderiv 1 f * gh.1 = 0 :=
  Iff.rfl

/-- Column index type `(Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)` for the Ruppert matrix
associated to bidegree `(m, n)`. -/
abbrev RuppertCol (m n : ℕ) := (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)

/-- Row index type `Fin (2 * m + 1) × Fin (2 * n + 1)` for the Ruppert matrix associated to
bidegree `(m, n)`. -/
abbrev RuppertRow (m n : ℕ) := Fin (2 * m + 1) × Fin (2 * n + 1)

/-- Bivariate exponent tuple `i · e₀ + j · e₁` in `Fin 2 →₀ ℕ`. -/
noncomputable def bidegExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp, grind =] lemma bidegExp_apply_zero (i j : ℕ) : bidegExp i j 0 = i := by simp [bidegExp]

@[simp, grind =] lemma bidegExp_apply_one (i j : ℕ) : bidegExp i j 1 = j := by simp [bidegExp]

/-- Every exponent tuple `s : Fin 2 →₀ ℕ` equals `bidegExp (s 0) (s 1)`. -/
theorem eq_bidegExp (s : Fin 2 →₀ ℕ) : s = bidegExp (s 0) (s 1) := by
  ext i; fin_cases i <;> simp

/-- Cardinality of the Ruppert column index type `RuppertCol m n`. -/
theorem card_ruppertCol (m n : ℕ) :
    Fintype.card (RuppertCol m n) = m * (n + 1) + (m + 1) * n := by
  simp [Fintype.card_sum, Fintype.card_prod]

private lemma bidegExp_inj {i₁ j₁ i₂ j₂ : ℕ} (h : bidegExp i₁ j₁ = bidegExp i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have h0 := congrArg (fun t : Fin 2 →₀ ℕ ↦ t 0) h
  have h1 := congrArg (fun t : Fin 2 →₀ ℕ ↦ t 1) h
  simpa using And.intro h0 h1

private lemma support_mul_decomp {p q : MvPolynomial (Fin 2) R} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ (p * q).support) : ∃ u ∈ p.support, ∃ v ∈ q.support, u + v = s := by
  classical
  exact Finset.mem_add.mp (MvPolynomial.support_mul p q hs)

private lemma coeff_pderiv_le_degreeOf {p : MvPolynomial (Fin 2) R} {i : Fin 2}
    {s : Fin 2 →₀ ℕ} (hs : s ∈ (pderiv i p).support) :
    s i < p.degreeOf i ∧ ∀ j, s j ≤ p.degreeOf j := by
  have hne : (pderiv i p).coeff s ≠ 0 := mem_support_iff.mp hs
  rw [coeff_pderiv] at hne
  have hmem : s + Finsupp.single i 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hle (j : Fin 2) : (s + Finsupp.single i 1 : Fin 2 →₀ ℕ) j ≤ p.degreeOf j := by
    rw [degreeOf_eq_sup]
    exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t j) hmem
  refine ⟨?_, fun j ↦ ?_⟩
  · have := hle i; simp at this; omega
  · have := hle j; simp at this; omega

/-- The gradient `(∂f/∂X_0, ∂f/∂X_1)` always lies in `MvPolynomial.RuppertSpace f`. -/
theorem pderiv_pair_mem_ruppertSpace (f : MvPolynomial (Fin 2) R) :
    (pderiv 0 f, pderiv 1 f) ∈ RuppertSpace f := by
  refine ⟨fun s hs ↦ ⟨(coeff_pderiv_le_degreeOf hs).1, (coeff_pderiv_le_degreeOf hs).2 1⟩,
    fun s hs ↦ ⟨(coeff_pderiv_le_degreeOf hs).2 0, (coeff_pderiv_le_degreeOf hs).1⟩, ?_⟩
  rw [pderiv_comm 0 1 f, sub_self, mul_zero, zero_sub, neg_add_eq_zero]
  ring

/-- The Ruppert PDE expression `f * (∂h/∂X_0 - ∂g/∂X_1) - (∂f/∂X_0) * h + (∂f/∂X_1) * g`. -/
noncomputable def ruppertPDE (f g h : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  f * (pderiv 0 h - pderiv 1 g) - pderiv 0 f * h + pderiv 1 f * g

/-- Definitional formula for `MvPolynomial.ruppertPDE`. -/
theorem ruppertPDE_def (f g h : MvPolynomial (Fin 2) R) :
    ruppertPDE f g h = f * (pderiv 0 h - pderiv 1 g) - pderiv 0 f * h + pderiv 1 f * g := by
  rfl

private lemma ruppertPDE_map {S : Type*} [CommRing S] (φ : R →+* S)
    (f g h : MvPolynomial (Fin 2) R) :
    (ruppertPDE f g h).map φ = ruppertPDE (f.map φ) (g.map φ) (h.map φ) := by
  simp [ruppertPDE, pderiv_map]

private lemma ruppertPDE_add (f g₁ h₁ g₂ h₂ : MvPolynomial (Fin 2) R) :
    ruppertPDE f (g₁ + g₂) (h₁ + h₂) = ruppertPDE f g₁ h₁ + ruppertPDE f g₂ h₂ := by
  simp only [ruppertPDE, map_add]; ring

private lemma ruppertPDE_smul (f : MvPolynomial (Fin 2) R) (r : R)
    (g h : MvPolynomial (Fin 2) R) :
    ruppertPDE f (r • g) (r • h) = r • ruppertPDE f g h := by
  simp only [ruppertPDE, smul_eq_C_mul, pderiv_C_mul]; ring

/-- Explicit matrix of the Ruppert--Gao PDE operator on the monomial basis of bidegree `(m, n)`. -/
noncomputable def ruppertMatrix (f : MvPolynomial (Fin 2) R) (m n : ℕ) :
    Matrix (RuppertRow m n) (RuppertCol m n) R :=
  Matrix.of fun ab c ↦
    match c with
    | Sum.inl ij => (ruppertPDE f (monomial (bidegExp ij.1 ij.2) 1) 0).coeff (bidegExp ab.1 ab.2)
    | Sum.inr ij => (ruppertPDE f 0 (monomial (bidegExp ij.1 ij.2) 1)).coeff (bidegExp ab.1 ab.2)

/-- Definitional entry formula for `MvPolynomial.ruppertMatrix`. -/
theorem ruppertMatrix_def (f : MvPolynomial (Fin 2) R) (m n : ℕ)
    (ab : RuppertRow m n) (c : RuppertCol m n) :
    ruppertMatrix f m n ab c =
      match c with
      | Sum.inl ij =>
        (ruppertPDE f (monomial (bidegExp ij.1 ij.2) 1) 0).coeff (bidegExp ab.1 ab.2)
      | Sum.inr ij =>
        (ruppertPDE f 0 (monomial (bidegExp ij.1 ij.2) 1)).coeff (bidegExp ab.1 ab.2) := by
  rfl

/-- Mapping coefficients along a ring homomorphism commutes with `MvPolynomial.ruppertMatrix`. -/
theorem ruppertMatrix_map {S : Type*} [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) (m n : ℕ) :
    (ruppertMatrix f m n).map φ = ruppertMatrix (f.map φ) m n := by
  ext ab c
  cases c <;> simp [ruppertMatrix, ← coeff_map, ruppertPDE_map]

private lemma sum_coeff_monomial_eq {p : MvPolynomial (Fin 2) R} {a b : ℕ}
    (hp : ∀ s ∈ p.support, s 0 < a ∧ s 1 < b) :
    (∑ ij : Fin a × Fin b, p.coeff (bidegExp ij.1 ij.2) • monomial (bidegExp ij.1 ij.2) 1) = p := by
  classical
  ext s
  rw [coeff_sum]
  simp_rw [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s 0 < a ∧ s 1 < b
  · rw [Finset.sum_eq_single (⟨s 0, hs.1⟩, ⟨s 1, hs.2⟩)]
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (eq_bidegExp s).symm).elim]
      exact congrArg p.coeff (eq_bidegExp s).symm
    · intro ij _ hij
      exact ite_eq_right_iff.mpr fun heq ↦ by
        obtain ⟨h0, h1⟩ := bidegExp_inj (heq.trans (eq_bidegExp s))
        exact (hij (Prod.ext (Fin.ext h0) (Fin.ext h1))).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      exact hs (hp s (mem_support_iff.mpr (Ne.symm hne)))
    · intro ij _
      exact ite_eq_right_iff.mpr fun heq ↦ by
        obtain ⟨h0, h1⟩ := bidegExp_inj (heq.trans (eq_bidegExp s))
        exact (hs ⟨h0 ▸ ij.1.2, h1 ▸ ij.2.2⟩).elim

/-- Explicit linear equivalence identifying `MvPolynomial.RuppertSpace f` with the kernel of
`MvPolynomial.ruppertMatrix f (f.degreeOf 0) (f.degreeOf 1)`. -/
noncomputable def ruppertSpaceEquivKer (f : MvPolynomial (Fin 2) R) :
    RuppertSpace f ≃ₗ[R]
      LinearMap.ker (ruppertMatrix f (f.degreeOf 0) (f.degreeOf 1)).mulVecLin := by
  classical
  set m := f.degreeOf 0
  set n := f.degreeOf 1
  have hmul_sup {p q : MvPolynomial (Fin 2) R} {a₁ b₁ a₂ b₂ : ℕ}
      (hp : ∀ s ∈ p.support, s 0 ≤ a₁ ∧ s 1 ≤ b₁)
      (hq : ∀ s ∈ q.support, s 0 ≤ a₂ ∧ s 1 ≤ b₂)
      {s : Fin 2 →₀ ℕ} (hs : s ∈ (p * q).support) :
      s 0 ≤ a₁ + a₂ ∧ s 1 ≤ b₁ + b₂ := by
    obtain ⟨u, hu, v, hv, rfl⟩ := support_mul_decomp hs
    have hpu := hp u hu; have hqv := hq v hv
    simp only [Finsupp.add_apply]; omega
  have hf_sup : ∀ s ∈ f.support, s 0 ≤ m ∧ s 1 ≤ n := fun s hs ↦ by
    refine ⟨?_, ?_⟩
    · change s 0 ≤ f.degreeOf 0; rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t 0) hs
    · change s 1 ≤ f.degreeOf 1; rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t 1) hs
  let hpde_lin :
      (MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) →ₗ[R] MvPolynomial (Fin 2) R :=
    { toFun := fun gh ↦ ruppertPDE f gh.1 gh.2
      map_add' := fun a b ↦ ruppertPDE_add f a.1 a.2 b.1 b.2
      map_smul' := fun r a ↦ ruppertPDE_smul f r a.1 a.2 }
  have hpde_eq (v : RuppertCol m n → R) :
      let g : MvPolynomial (Fin 2) R :=
        ∑ ij : Fin m × Fin (n + 1), v (Sum.inl ij) • monomial (bidegExp ij.1 ij.2) 1
      let h : MvPolynomial (Fin 2) R :=
        ∑ ij : Fin (m + 1) × Fin n, v (Sum.inr ij) • monomial (bidegExp ij.1 ij.2) 1
      ∀ ab : RuppertRow m n,
        (ruppertPDE f g h).coeff (bidegExp ab.1 ab.2) =
          (ruppertMatrix f m n).mulVecLin v ab := by
    intro g h ab
    have hpair : (g, h) =
        (∑ ij : Fin m × Fin (n + 1),
          v (Sum.inl ij) • (monomial (bidegExp ij.1 ij.2) 1, (0 : MvPolynomial (Fin 2) R))) +
        (∑ ij : Fin (m + 1) × Fin n,
          v (Sum.inr ij) • ((0 : MvPolynomial (Fin 2) R), monomial (bidegExp ij.1 ij.2) 1)) := by
      apply Prod.ext
      · simp [g, Prod.fst_sum]
      · simp [h, Prod.snd_sum]
    have hval := congrArg (fun x ↦ (hpde_lin x).coeff (bidegExp ab.1 ab.2)) hpair
    simp only [map_add, map_sum, LinearMap.map_smul] at hval
    change (hpde_lin (g, h)).coeff (bidegExp ab.1 ab.2) =
      ∑ c : RuppertCol m n, ruppertMatrix f m n ab c * v c
    rw [hval, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_sum,
      Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [coeff_smul, smul_eq_mul, mul_comm]; rfl
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [coeff_smul, smul_eq_mul, mul_comm]; rfl
  refine
    { toFun := fun gh ↦
        ⟨fun c ↦ match c with
          | Sum.inl ij => gh.1.1.coeff (bidegExp ij.1 ij.2)
          | Sum.inr ij => gh.1.2.coeff (bidegExp ij.1 ij.2), by
          rw [LinearMap.mem_ker]
          ext ab
          rw [← hpde_eq,
            sum_coeff_monomial_eq (fun s hs ↦ ⟨(gh.2.1 s hs).1, Nat.lt_succ_of_le (gh.2.1 s hs).2⟩),
            sum_coeff_monomial_eq (fun s hs ↦
              ⟨Nat.lt_succ_of_le (gh.2.2.1 s hs).1, (gh.2.2.1 s hs).2⟩)]
          change (ruppertPDE f gh.1.1 gh.1.2).coeff (bidegExp ab.1 ab.2) = 0
          rw [ruppertPDE, gh.2.2.2]; simp⟩
      map_add' := fun a b ↦ by ext c; cases c <;> simp
      map_smul' := fun r a ↦ by ext c; cases c <;> simp
      invFun := fun v ↦
        let g : MvPolynomial (Fin 2) R :=
          ∑ ij : Fin m × Fin (n + 1), v.1 (Sum.inl ij) • monomial (bidegExp ij.1 ij.2) 1
        let h : MvPolynomial (Fin 2) R :=
          ∑ ij : Fin (m + 1) × Fin n, v.1 (Sum.inr ij) • monomial (bidegExp ij.1 ij.2) 1
        have hg_sup : ∀ s ∈ g.support, s 0 < m ∧ s 1 ≤ n := fun s hs ↦ by
          rcases Finset.mem_biUnion.mp (support_sum hs) with ⟨ij, _, hsij⟩
          have h1 : s = bidegExp ij.1 ij.2 :=
            Finset.mem_singleton.mp (support_monomial_subset (support_smul hsij))
          rw [h1, bidegExp_apply_zero, bidegExp_apply_one]
          exact ⟨ij.1.2, Nat.le_of_lt_succ ij.2.2⟩
        have hh_sup : ∀ s ∈ h.support, s 0 ≤ m ∧ s 1 < n := fun s hs ↦ by
          rcases Finset.mem_biUnion.mp (support_sum hs) with ⟨ij, _, hsij⟩
          have h1 : s = bidegExp ij.1 ij.2 :=
            Finset.mem_singleton.mp (support_monomial_subset (support_smul hsij))
          rw [h1, bidegExp_apply_zero, bidegExp_apply_one]
          exact ⟨Nat.le_of_lt_succ ij.1.2, ij.2.2⟩
        ⟨(g, h), hg_sup, hh_sup, by
          ext s
          change (ruppertPDE f g h).coeff s = 0
          by_cases hs : s 0 ≤ 2 * m ∧ s 1 ≤ 2 * n
          · have hker : (ruppertMatrix f m n).mulVecLin v.1
                (⟨s 0, Nat.lt_succ_of_le hs.1⟩, ⟨s 1, Nat.lt_succ_of_le hs.2⟩) = 0 := by
              rw [LinearMap.mem_ker.mp v.2]; rfl
            rw [eq_bidegExp s]
            exact (hpde_eq v.1 (⟨s 0, Nat.lt_succ_of_le hs.1⟩,
              ⟨s 1, Nat.lt_succ_of_le hs.2⟩)).trans hker
          · by_contra hne
            have hmem : s ∈ (ruppertPDE f g h).support := mem_support_iff.mpr hne
            have hdg : ∀ t ∈ (pderiv 1 g).support, t 0 ≤ m ∧ t 1 ≤ n := fun t ht ↦ by
              have hne' : (pderiv 1 g).coeff t ≠ 0 := mem_support_iff.mp ht
              rw [coeff_pderiv] at hne'
              have hmem' := hg_sup _ (mem_support_iff.mpr (left_ne_zero_of_mul hne'))
              simp at hmem'; omega
            have hdh : ∀ t ∈ (pderiv 0 h).support, t 0 ≤ m ∧ t 1 ≤ n := fun t ht ↦ by
              have hne' : (pderiv 0 h).coeff t ≠ 0 := mem_support_iff.mp ht
              rw [coeff_pderiv] at hne'
              have hmem' := hh_sup _ (mem_support_iff.mpr (left_ne_zero_of_mul hne'))
              simp at hmem'; omega
            have hsub_sup : ∀ t ∈ (pderiv 0 h - pderiv 1 g).support, t 0 ≤ m ∧ t 1 ≤ n := by
              intro t ht
              rw [sub_eq_add_neg] at ht
              rcases Finset.mem_union.mp (support_add ht) with h1 | h1
              · exact hdh t h1
              · exact hdg t (by rwa [support_neg] at h1)
            have h1 := hmul_sup hf_sup hsub_sup (s := s)
            have h2 := hmul_sup (p := pderiv 0 f) (fun t ht ↦
              ⟨(coeff_pderiv_le_degreeOf ht).2 0, (coeff_pderiv_le_degreeOf ht).2 1⟩)
              (fun t ht ↦ ⟨(hh_sup t ht).1, Nat.le_of_lt (hh_sup t ht).2⟩) (s := s)
            have h3 := hmul_sup (p := pderiv 1 f) (fun t ht ↦
              ⟨(coeff_pderiv_le_degreeOf ht).2 0, (coeff_pderiv_le_degreeOf ht).2 1⟩)
              (fun t ht ↦ ⟨Nat.le_of_lt (hg_sup t ht).1, (hg_sup t ht).2⟩) (s := s)
            rcases Finset.mem_union.mp (support_add hmem) with h12 | h3'
            · rw [sub_eq_add_neg] at h12
              rcases Finset.mem_union.mp (support_add h12) with h1' | h2'
              · exact hs (by have := h1 h1'; omega)
              · exact hs (by have := h2 (by rwa [support_neg] at h2'); omega)
            · exact hs (by have := h3 h3'; omega)⟩
      left_inv := fun gh ↦ Subtype.ext (Prod.ext
        (sum_coeff_monomial_eq fun s hs ↦ ⟨(gh.2.1 s hs).1, Nat.lt_succ_of_le (gh.2.1 s hs).2⟩)
        (sum_coeff_monomial_eq fun s hs ↦ ⟨Nat.lt_succ_of_le (gh.2.2.1 s hs).1, (gh.2.2.1 s hs).2⟩))
      right_inv := fun v ↦ by
        ext c
        cases c with
        | inl ij =>
          simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single ij]
          · simp
          · intro ij' _ hne
            exact ite_eq_right_iff.mpr fun heq ↦ by
              obtain ⟨h0, h1⟩ := bidegExp_inj heq
              exact (hne (Prod.ext (Fin.ext h0) (Fin.ext h1))).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        | inr ij =>
          simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single ij]
          · simp
          · intro ij' _ hne
            exact ite_eq_right_iff.mpr fun heq ↦ by
              obtain ⟨h0, h1⟩ := bidegExp_inj heq
              exact (hne (Prod.ext (Fin.ext h0) (Fin.ext h1))).elim
          · intro h; exact (h (Finset.mem_univ _)).elim }

/-- Forward map of `MvPolynomial.ruppertSpaceEquivKer` evaluated at a column index. -/
@[simp]
theorem ruppertSpaceEquivKer_apply (f : MvPolynomial (Fin 2) R) (gh : RuppertSpace f)
    (c : RuppertCol (f.degreeOf 0) (f.degreeOf 1)) :
    (ruppertSpaceEquivKer f gh : RuppertCol (f.degreeOf 0) (f.degreeOf 1) → R) c =
      match c with
      | Sum.inl ij => gh.1.1.coeff (bidegExp ij.1 ij.2)
      | Sum.inr ij => gh.1.2.coeff (bidegExp ij.1 ij.2) := by
  cases c <;> rfl

/-- Inverse map of `MvPolynomial.ruppertSpaceEquivKer`: reconstructs the polynomial pair `(g, h)`
from a kernel vector of `MvPolynomial.ruppertMatrix`. -/
@[simp]
theorem ruppertSpaceEquivKer_symm_apply (f : MvPolynomial (Fin 2) R)
    (v : LinearMap.ker (ruppertMatrix f (f.degreeOf 0) (f.degreeOf 1)).mulVecLin) :
    ((ruppertSpaceEquivKer f).symm v : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) =
      (∑ ij : Fin (f.degreeOf 0) × Fin (f.degreeOf 1 + 1),
          v.1 (Sum.inl ij) • monomial (bidegExp ij.1 ij.2) 1,
       ∑ ij : Fin (f.degreeOf 0 + 1) × Fin (f.degreeOf 1),
          v.1 (Sum.inr ij) • monomial (bidegExp ij.1 ij.2) 1) := by
  rfl

/-- Over any field, `MvPolynomial.RuppertSpace f` is finite-dimensional. -/
instance finite_ruppertSpace {F : Type*} [Field F] (f : MvPolynomial (Fin 2) F) :
    Module.Finite F (RuppertSpace f) :=
  Module.Finite.equiv (ruppertSpaceEquivKer f).symm

end RuppertSpaceDef

/-! ### 2. Reducibility lower bound -/

section RuppertReducible

private lemma degreeOf_le_of_dvd {F : Type*} [Field F] {p q : MvPolynomial (Fin 2) F}
    (hdvd : p ∣ q) (hq : q ≠ 0) (i : Fin 2) : p.degreeOf i ≤ q.degreeOf i := by
  rcases hdvd with ⟨r, rfl⟩
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

private lemma degreeOf_pderiv_lt {F : Type*} [Field F] {q : MvPolynomial (Fin 2) F} {i : Fin 2}
    (hq : pderiv i q ≠ 0) : (pderiv i q).degreeOf i < q.degreeOf i := by
  classical
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup (pderiv i q).support
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hq)) (fun t : Fin 2 →₀ ℕ ↦ t i)
  have hlt := (coeff_pderiv_le_degreeOf hs).1
  rw [degreeOf_eq_sup, show ((pderiv i q).support.sup fun t : Fin 2 →₀ ℕ ↦ t i) = s i from hsup]
  exact hlt

private lemma exists_pderiv_ne_zero_of_totalDegree_pos {F : Type*} [Field F]
    {q : MvPolynomial (Fin 2) F} (hq : 1 ≤ q.totalDegree)
    (hchar : ringChar F = 0 ∨ q.totalDegree < ringChar F) :
    pderiv 0 q ≠ 0 ∨ pderiv 1 q ≠ 0 := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨s, hs, hsum⟩ := exists_mem_support_add_eq_totalDegree hq0
  have hcast_ne {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ q.totalDegree) : (k : F) ≠ 0 := by
    intro h0
    have hdvd := ringChar.dvd h0
    rcases hchar with hc0 | hclt
    · rw [hc0, zero_dvd_iff] at hdvd; omega
    · have := Nat.le_of_dvd (by omega) hdvd; omega
  have hstep (i : Fin 2) (hsi : 1 ≤ s i) : pderiv i q ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff (s - Finsupp.single i 1)) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_pderiv] at hcoeff
    have hadd : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
      ext j
      by_cases hij : j = i
      · subst hij; simp; omega
      · simp [Finsupp.single_eq_of_ne hij]
    have hval : ((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : F) + 1 = (s i : F) := by
      rw [← Nat.cast_add_one]
      congr 1; simp; omega
    rw [hadd, hval] at hcoeff
    exact mul_ne_zero (mem_support_iff.mp hs)
      (hcast_ne hsi (by fin_cases i <;> dsimp <;> omega)) hcoeff
  by_cases h0 : 1 ≤ s 0
  · exact Or.inl (hstep 0 h0)
  · exact Or.inr (hstep 1 (by omega))

/-- **Ruppert's reducibility lower bound.** Over a field `F` with `char(F) = 0` or
`deg(f) < char(F)`, any reducible squarefree bivariate polynomial `f ∈ F[X_0, X_1]` of positive
total degree satisfies `2 ≤ Module.finrank F (RuppertSpace f)`. -/
theorem two_le_finrank_ruppertSpace_of_not_irreducible {F : Type*} [Field F]
    {f : MvPolynomial (Fin 2) F} (hd : 1 ≤ f.totalDegree) (hsqf : Squarefree f)
    (hred : ¬ Irreducible f) (hchar : ringChar F = 0 ∨ f.totalDegree < ringChar F) :
    2 ≤ Module.finrank F (RuppertSpace f) := by
  classical
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  have hnu : ¬ IsUnit f := fun hu ↦ by
    have h0 := (isUnit_iff_totalDegree_eq_zero hf0).mp hu; omega
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨f₁, f₂, hfac, hnu₁, hnu₂⟩ := hred hnu
  have hf₁0 : f₁ ≠ 0 := fun h0 ↦ hf0 (by simp [hfac, h0])
  have hf₂0 : f₂ ≠ 0 := fun h0 ↦ hf0 (by simp [hfac, h0])
  have hdeg_add : f₁.totalDegree + f₂.totalDegree = f.totalDegree := by
    rw [hfac, totalDegree_mul_of_isDomain hf₁0 hf₂0]
  have hd₁ : 1 ≤ f₁.totalDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hnu₁ ((isUnit_iff_totalDegree_eq_zero hf₁0).mpr h0)
  have hd₂ : 1 ≤ f₂.totalDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hnu₂ ((isUnit_iff_totalDegree_eq_zero hf₂0).mpr h0)
  have hrel : _root_.IsRelPrime f₁ f₂ := fun w hw₁ hw₂ ↦
    hsqf w (hfac ▸ mul_dvd_mul hw₁ hw₂)
  have hmem₁ : (f₂ * pderiv 0 f₁, f₂ * pderiv 1 f₁) ∈ RuppertSpace f := by
    have hdeg_mul (i : Fin 2) : f.degreeOf i = f₁.degreeOf i + f₂.degreeOf i := by
      rw [hfac, degreeOf_mul_eq hf₁0 hf₂0]
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := support_mul_decomp hs
      have hu0 : u 0 ≤ f₂.degreeOf 0 := by
        rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t 0) hu
      have hu1 : u 1 ≤ f₂.degreeOf 1 := by
        rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t 1) hu
      have hv0 := (coeff_pderiv_le_degreeOf hv).1
      have hv1 := (coeff_pderiv_le_degreeOf hv).2 1
      rw [hdeg_mul 0, hdeg_mul 1]; simp only [Finsupp.add_apply]; omega
    · obtain ⟨u, hu, v, hv, rfl⟩ := support_mul_decomp hs
      have hu0 : u 0 ≤ f₂.degreeOf 0 := by
        rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t 0) hu
      have hu1 : u 1 ≤ f₂.degreeOf 1 := by
        rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t 1) hu
      have hv1 := (coeff_pderiv_le_degreeOf hv).1
      have hv0 := (coeff_pderiv_le_degreeOf hv).2 0
      rw [hdeg_mul 0, hdeg_mul 1]; simp only [Finsupp.add_apply]; omega
    · simp only [hfac, Derivation.leibniz, smul_eq_mul, pderiv_comm 0 1 f₁]
      ring
  let v₁ : RuppertSpace f := ⟨(f₂ * pderiv 0 f₁, f₂ * pderiv 1 f₁), hmem₁⟩
  let v₂ : RuppertSpace f := ⟨(pderiv 0 f, pderiv 1 f), pderiv_pair_mem_ruppertSpace f⟩
  have hli : LinearIndependent F ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • (f₂ * pderiv 0 f₁) + c 1 • pderiv 0 f = 0 := by
      simpa [Fin.sum_univ_two, v₁, v₂] using congrArg (fun x : RuppertSpace f ↦ x.1.1) hc
    have h1 : c 0 • (f₂ * pderiv 1 f₁) + c 1 • pderiv 1 f = 0 := by
      simpa [Fin.sum_univ_two, v₁, v₂] using congrArg (fun x : RuppertSpace f ↦ x.1.2) hc
    have hchar₁ : ringChar F = 0 ∨ f₁.totalDegree < ringChar F := hchar.imp id fun h ↦ by omega
    have hchar₂ : ringChar F = 0 ∨ f₂.totalDegree < ringChar F := hchar.imp id fun h ↦ by omega
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      have hdvd_pderiv (i : Fin 2)
          (hi : c 0 • (f₂ * pderiv i f₁) + c 1 • pderiv i f = 0) : pderiv i f₂ = 0 := by
        have hfac_d : pderiv i f = f₁ * pderiv i f₂ + f₂ * pderiv i f₁ := by
          rw [hfac, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        rw [hfac_d, smul_eq_C_mul, smul_eq_C_mul] at hi
        have hdvd1 : f₂ ∣ C (c 1) * (f₁ * pderiv i f₂) :=
          ⟨-(C (c 0) + C (c 1)) * pderiv i f₁, by linear_combination hi⟩
        have hdvd2 : f₂ ∣ f₁ * pderiv i f₂ := by
          rcases hdvd1 with ⟨q, hq⟩
          refine ⟨C (c 1)⁻¹ * q, ?_⟩
          have hinv : C (c 1)⁻¹ * C (c 1) = (1 : MvPolynomial (Fin 2) F) := by
            rw [← map_mul, inv_mul_cancel₀ hc1_ne, map_one]
          calc f₁ * pderiv i f₂ = (C (c 1)⁻¹ * C (c 1)) * (f₁ * pderiv i f₂) := by
                rw [hinv, one_mul]
            _ = C (c 1)⁻¹ * (C (c 1) * (f₁ * pderiv i f₂)) := by ring
            _ = C (c 1)⁻¹ * (f₂ * q) := by rw [hq]
            _ = f₂ * (C (c 1)⁻¹ * q) := by ring
        have hdvd3 : f₂ ∣ pderiv i f₂ := hrel.symm.dvd_of_dvd_mul_left hdvd2
        by_contra hne
        exact (degreeOf_pderiv_lt hne).not_ge (degreeOf_le_of_dvd hdvd3 hne i)
      rcases exists_pderiv_ne_zero_of_totalDegree_pos hd₂ hchar₂ with hp | hp
      · exact hp (hdvd_pderiv 0 h0)
      · exact hp (hdvd_pderiv 1 h1)
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_C_mul] at h0 h1
      rcases exists_pderiv_ne_zero_of_totalDegree_pos hd₁ hchar₁ with hp | hp
      · exact (map_eq_zero_iff C (C_injective (Fin 2) F)).mp
          ((mul_eq_zero.mp h0).resolve_right (mul_ne_zero hf₂0 hp))
      · exact (map_eq_zero_iff C (C_injective (Fin 2) F)).mp
          ((mul_eq_zero.mp h1).resolve_right (mul_ne_zero hf₂0 hp))
    intro i; fin_cases i <;> assumption
  simpa using hli.fintype_card_le_finrank

end RuppertReducible

/-! ### 3. Absolute-irreducibility upper bound in characteristic zero -/

section RuppertAbsIrred

private noncomputable def ruppertSwap {R : Type*} [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  renameEquiv R (Equiv.swap (0 : Fin 2) 1)

private lemma mapDomain_swap_swap (s : Fin 2 →₀ ℕ) :
    Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)
      (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) s) = s := by
  rw [← Finsupp.mapDomain_comp]
  have hcomp : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id := by
    funext i; exact Equiv.swap_apply_self 0 1 i
  rw [hcomp, Finsupp.mapDomain_id]

private lemma mapDomain_swap_apply (s : Fin 2 →₀ ℕ) (i : Fin 2) :
    (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) s) i = s (Equiv.swap 0 1 i) := by
  conv_lhs => rw [← Equiv.swap_apply_self (0 : Fin 2) 1 i]
  exact Finsupp.mapDomain_apply_of_injective (Equiv.swap (0 : Fin 2) 1).injective s _

private lemma coeff_ruppertSwap {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) :
    (ruppertSwap f).coeff s = f.coeff (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) s) := by
  rw [ruppertSwap, renameEquiv_apply, ← mapDomain_swap_swap s]
  nth_rw 2 [mapDomain_swap_swap s]
  exact coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective _ _

private lemma degreeOf_ruppertSwap {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R)
    (i : Fin 2) : (ruppertSwap f).degreeOf i = f.degreeOf (Equiv.swap 0 1 i) := by
  classical
  simp only [degreeOf_eq_sup]
  have hsup : (ruppertSwap f).support =
      f.support.image (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)) := by
    ext s
    simp only [mem_support_iff, Finset.mem_image, coeff_ruppertSwap]
    constructor
    · intro h; exact ⟨Finsupp.mapDomain (Equiv.swap 0 1) s, h, mapDomain_swap_swap s⟩
    · rintro ⟨t, ht, rfl⟩; rwa [mapDomain_swap_swap]
  rw [hsup, Finset.sup_image]
  exact Finset.sup_congr rfl fun t _ ↦ mapDomain_swap_apply t i

private lemma pderiv_ruppertSwap {R : Type*} [CommRing R] (i : Fin 2)
    (f : MvPolynomial (Fin 2) R) :
    pderiv i (ruppertSwap f) = ruppertSwap (pderiv (Equiv.swap 0 1 i) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ruppertSwap]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [ruppertSwap, renameEquiv_apply, map_mul, rename_X, Derivation.leibniz,
      smul_eq_mul, pderiv_X]
    rw [show pderiv i (rename (Equiv.swap (0 : Fin 2) 1) p) =
      rename (Equiv.swap (0 : Fin 2) 1) (pderiv (Equiv.swap 0 1 i) p) from hp]
    by_cases h : Equiv.swap (0 : Fin 2) 1 j = i
    · have h' : j = Equiv.swap 0 1 i := by rw [← h, Equiv.swap_apply_self]
      simp [h']
    · have h' : j ≠ Equiv.swap 0 1 i := fun heq ↦ h (by rw [heq, Equiv.swap_apply_self])
      simp [h, h']

private lemma mem_ruppertSpace_ruppertSwap {R : Type*} [CommRing R]
    {f g h : MvPolynomial (Fin 2) R} (hgh : (g, h) ∈ RuppertSpace f) :
    (ruppertSwap h, ruppertSwap g) ∈ RuppertSpace (ruppertSwap f) := by
  have hmem_map {p : MvPolynomial (Fin 2) R} {s : Fin 2 →₀ ℕ}
      (hs : s ∈ (ruppertSwap p).support) :
      Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) s ∈ p.support := by
    rw [mem_support_iff, coeff_ruppertSwap] at hs
    exact mem_support_iff.mpr hs
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
  · have ht := hgh.2.1 _ (hmem_map hs)
    rw [degreeOf_ruppertSwap, degreeOf_ruppertSwap, mapDomain_swap_apply, mapDomain_swap_apply] at *
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at ht ⊢
    omega
  · have ht := hgh.1 _ (hmem_map hs)
    rw [degreeOf_ruppertSwap, degreeOf_ruppertSwap, mapDomain_swap_apply, mapDomain_swap_apply] at *
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at ht ⊢
    omega
  · rw [pderiv_ruppertSwap 0, pderiv_ruppertSwap 1, pderiv_ruppertSwap 0, pderiv_ruppertSwap 1]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hpde := congrArg ruppertSwap hgh.2.2
    simp only [map_add, map_sub, map_mul, map_zero] at hpde
    linear_combination -hpde

private lemma ratFunc_deriv_ker_eq_range {K : Type*} [Field K] [CharZero K]
    (dF : Derivation K (RatFunc K) (RatFunc K))
    (hdF : ∀ p : Polynomial K, dF (algebraMap (Polynomial K) (RatFunc K) p) =
      algebraMap (Polynomial K) (RatFunc K) p.derivative)
    {z : RatFunc K} (hz : dF z = 0) :
    ∃ c : K, z = algebraMap K (RatFunc K) c := by
  classical
  obtain ⟨⟨p₀, q₀⟩, hq₀_eq⟩ := IsLocalization.surj (Polynomial K)⁰ z
  have hq₀0 : (q₀ : Polynomial K) ≠ 0 := nonZeroDivisors.ne_zero q₀.2
  let g := EuclideanDomain.gcd p₀ q₀
  have hg0 : g ≠ 0 := fun h0 ↦ hq₀0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨p, hp⟩ := EuclideanDomain.gcd_dvd_left p₀ q₀
  obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right p₀ q₀
  have hq0 : q ≠ 0 := fun h0 ↦ hq₀0 (by rw [hq, h0, mul_zero])
  have hcop : IsCoprime p q := by
    refine EuclideanDomain.gcd_isUnit_iff.mp ?_
    have hmul : g * EuclideanDomain.gcd p q ∣ g := by
      refine EuclideanDomain.dvd_gcd ?_ ?_
      · rw [hp]; exact mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_left p q)
      · rw [hq]; exact mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_right p q)
    rcases hmul with ⟨u, hu⟩
    exact isUnit_of_dvd_one ⟨u, (mul_left_cancel₀ hg0 (by linear_combination -hu)).symm⟩
  have hzq : z * algebraMap (Polynomial K) (RatFunc K) q =
      algebraMap (Polynomial K) (RatFunc K) p := by
    apply mul_left_cancel₀ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hg0)
    calc algebraMap (Polynomial K) (RatFunc K) g *
          (z * algebraMap (Polynomial K) (RatFunc K) q)
        = z * algebraMap (Polynomial K) (RatFunc K) (g * q) := by rw [map_mul]; ring
      _ = algebraMap (Polynomial K) (RatFunc K) (g * p) := by rw [← hq, ← hp]; exact hq₀_eq
      _ = algebraMap (Polynomial K) (RatFunc K) g *
          algebraMap (Polynomial K) (RatFunc K) p := map_mul _ _ _
  have hder := congrArg dF hzq
  rw [dF.leibniz, hz, smul_zero, add_zero, hdF, hdF, smul_eq_mul] at hder
  have hpoly' : p * q.derivative = q * p.derivative :=
    RatFunc.algebraMap_injective K (by
      rw [map_mul, map_mul, ← hzq]
      linear_combination algebraMap (Polynomial K) (RatFunc K) q * hder)
  have hq_dvd_q' : q ∣ q.derivative := hcop.symm.dvd_of_dvd_mul_left ⟨p.derivative, hpoly'⟩
  have hq_deg : q.natDegree = 0 := by
    by_contra hpos
    have hq'_ne : q.derivative ≠ 0 := fun h0 ↦ hpos (Polynomial.derivative_eq_zero.mp h0)
    have := Polynomial.natDegree_le_of_dvd hq_dvd_q' hq'_ne
    have := Polynomial.natDegree_derivative_lt hpos
    omega
  have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hq'_zero : q.derivative = 0 := by rw [hq_eq, Polynomial.derivative_C]
  rw [hq'_zero, mul_zero] at hpoly'
  have hp_eq : p = Polynomial.C (p.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.derivative_eq_zero.mp ((mul_eq_zero.mp hpoly'.symm).resolve_left hq0))
  have hq_c0 : q.coeff 0 ≠ 0 := fun h0 ↦ hq0 (by rw [hq_eq, h0, map_zero])
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  have hq_alg : algebraMap (Polynomial K) (RatFunc K) q = algebraMap K (RatFunc K) (q.coeff 0) := by
    conv_lhs => rw [hq_eq]
    exact (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) (q.coeff 0)).symm
  have hp_alg : algebraMap (Polynomial K) (RatFunc K) p = algebraMap K (RatFunc K) (p.coeff 0) := by
    conv_lhs => rw [hp_eq]
    exact (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) (p.coeff 0)).symm
  rw [hq_alg, hp_alg] at hzq
  apply mul_right_cancel₀ ((map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hq_c0)
  rw [hzq, ← map_mul, div_mul_cancel₀ _ hq_c0]

private lemma ker_derivation_eq_range_of_isAlgClosed {K E : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [Field E] [Algebra K E] [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [Algebra.IsIntegral (RatFunc K) E]
    (d_Fx : Derivation K (RatFunc K) (RatFunc K))
    (hd_Fx_poly : ∀ q : Polynomial K, d_Fx (algebraMap (Polynomial K) (RatFunc K) q) =
      algebraMap (Polynomial K) (RatFunc K) q.derivative)
    (D : Derivation K E E)
    (hD_Fx : ∀ z : RatFunc K, D (algebraMap (RatFunc K) E z) =
      algebraMap (RatFunc K) E (d_Fx z))
    {u : E} (hu : D u = 0) : ∃ c : K, u = algebraMap K E c := by
  classical
  let Q : Polynomial (RatFunc K) := minpoly (RatFunc K) u
  have hQ_int : IsIntegral (RatFunc K) u := Algebra.IsIntegral.isIntegral u
  have hQ_monic : Q.Monic := minpoly.monic hQ_int
  have hQ_irr : Irreducible Q := minpoly.irreducible hQ_int
  have hQ_eval : Polynomial.aeval u Q = 0 := minpoly.aeval (RatFunc K) u
  let Q' : Polynomial (RatFunc K) := PolynomialModule.equivPolynomialSelf (d_Fx.mapCoeffs Q)
  have hQ'_coeff (k : ℕ) : Q'.coeff k = d_Fx (Q.coeff k) := rfl
  have hDQ_eval : Polynomial.aeval u Q' = 0 := by
    have h1 := d_Fx.apply_aeval_eq' D (Algebra.linearMap (RatFunc K) E)
      (fun a ↦ (hD_Fx a).symm) u Q
    rw [hQ_eval, map_zero, hu, smul_zero, add_zero] at h1
    have hev : ∀ q : PolynomialModule (RatFunc K) (RatFunc K),
        PolynomialModule.eval u (PolynomialModule.map E (Algebra.linearMap (RatFunc K) E) q) =
          Polynomial.aeval u (PolynomialModule.equivPolynomialSelf q) := by
      intro q
      induction q using PolynomialModule.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | single k a =>
        have hsingle : PolynomialModule.equivPolynomialSelf
            (PolynomialModule.single (RatFunc K) k a) = Polynomial.monomial k a :=
          PolynomialModule.equivPolynomial_single (R := RatFunc K) k a
        rw [PolynomialModule.map_single, PolynomialModule.eval_single, hsingle,
          Polynomial.aeval_monomial, Algebra.linearMap_apply, smul_eq_mul, mul_comm]
    rw [hev] at h1
    exact h1.symm
  have hQ'_zero : Q' = 0 := by
    by_contra hne
    have hlt : Q'.natDegree < Q.natDegree := by
      have hle : Q'.natDegree ≤ Q.natDegree :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
          rw [hQ'_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
      have htop : Q'.coeff Q.natDegree = 0 := by
        rw [hQ'_coeff, hQ_monic.coeff_natDegree, Derivation.map_one_eq_zero]
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso
        have := Polynomial.leadingCoeff_ne_zero.mpr hne
        rw [Polynomial.leadingCoeff, heq] at this
        exact this htop
    have hdvd : Q ∣ Q' := minpoly.dvd (RatFunc K) u hDQ_eval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    omega
  have hQ_coeff (k : ℕ) : ∃ c : K, Q.coeff k = algebraMap K (RatFunc K) c := by
    have h0 : d_Fx (Q.coeff k) = 0 := by
      rw [← hQ'_coeff, hQ'_zero, Polynomial.coeff_zero]
    exact ratFunc_deriv_ker_eq_range d_Fx hd_Fx_poly h0
  let Q₀ : Polynomial K :=
    ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial k (hQ_coeff k).choose
  have hQ_eq_map : Q = Q₀.map (algebraMap K (RatFunc K)) := by
    ext k
    rw [Polynomial.coeff_map]
    simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hk : k < Q.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        exact (hQ_coeff k).choose_spec
      · intro b _ hbk; exact ite_eq_right_iff.mpr fun h ↦ (hbk h).elim
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      intro b hb
      exact ite_eq_right_iff.mpr fun h ↦ by subst h; exact (hk (Finset.mem_range.mp hb)).elim
  have hQ₀_deg : Q₀.natDegree = Q.natDegree := by
    rw [hQ_eq_map, Polynomial.natDegree_map_eq_of_injective (algebraMap K (RatFunc K)).injective]
  have hQ₀_pos : 0 < Q₀.natDegree := hQ₀_deg ▸ minpoly.natDegree_pos hQ_int
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root Q₀ (fun h0 ↦ by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega)
  have hdvd : Polynomial.X - Polynomial.C (algebraMap K (RatFunc K) c) ∣ Q := by
    rw [hQ_eq_map]
    simpa [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using
      Polynomial.map_dvd (algebraMap K (RatFunc K)) (Polynomial.dvd_iff_isRoot.mpr hc)
  rcases hdvd with ⟨S, hS⟩
  rcases hQ_irr.isUnit_or_isUnit hS with hu | hu
  · exact ((Polynomial.irreducible_X_sub_C _).not_isUnit hu).elim
  · have hSc := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hu)
    have hlc : S.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hS
      rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
        (Polynomial.monic_X_sub_C _).leadingCoeff, one_mul] at this
      exact this.symm
    rw [hSc, Polynomial.leadingCoeff_C] at hlc
    rw [hSc, hlc, map_one, mul_one] at hS
    have h0 := hS ▸ hQ_eval
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
    rw [← IsScalarTower.algebraMap_apply K (RatFunc K) E c] at h0
    exact ⟨c, h0⟩

private lemma coeffDeriv_equivMvPolynomial_symm {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 2) K) :
    let e := (Polynomial.Bivariate.equivMvPolynomial K).symm
    PolynomialModule.equivPolynomialSelf (Polynomial.derivative'.mapCoeffs (e p)) =
      e (pderiv 0 p) := by
  intro e
  induction p using MvPolynomial.induction_on with
  | C a => ext i; simp [e, Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, map_add, PolynomialModule.equivPolynomialSelf.map_smul,
      PolynomialModule.equivPolynomialSelf.map_smul, smul_eq_mul, smul_eq_mul, hp,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    fin_cases j
    · dsimp only [Fin.zero_eta]
      have h0 : PolynomialModule.equivPolynomialSelf
          (Polynomial.derivative'.mapCoeffs (e (X 0))) = 1 := by
        ext i; simp [e, Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
      change e p * _ + e (X 0) * e (pderiv 0 p) =
        e p * e (pderiv 0 (X 0)) + e (X 0) * e (pderiv 0 p)
      rw [h0, pderiv_X_self, map_one]
    · dsimp only [Fin.mk_one]
      have h1 : PolynomialModule.equivPolynomialSelf
          (Polynomial.derivative'.mapCoeffs (e (X 1))) = 0 := by
        ext i; simp [e, Polynomial.Bivariate.equivMvPolynomial_symm_X_1]
      change e p * _ + e (X 1) * e (pderiv 0 p) =
        e p * e (pderiv 0 (X 1)) + e (X 1) * e (pderiv 0 p)
      rw [h1, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero]

private lemma derivative_equivMvPolynomial_symm {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 2) K) :
    ((Polynomial.Bivariate.equivMvPolynomial K).symm p).derivative =
      (Polynomial.Bivariate.equivMvPolynomial K).symm (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    fin_cases j
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), hp, mul_comm]
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_1, hp, mul_comm]

private lemma natDegree_equivMvPolynomial_symm_eq_degreeOf {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 2) K) :
    ((Polynomial.Bivariate.equivMvPolynomial K).symm p).natDegree = p.degreeOf 1 := by
  classical
  let e := (Polynomial.Bivariate.equivMvPolynomial K).symm
  have hcoeff (k : ℕ) : (e p).coeff k =
      ∑ s ∈ p.support.filter (fun s : Fin 2 →₀ ℕ ↦ s 1 = k),
        Polynomial.monomial (s 0) (p.coeff s) := by
    conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
    rw [← Finset.sum_filter_add_sum_filter_not p.support (fun s : Fin 2 →₀ ℕ ↦ s 1 = k)]
    have hmon (s : Fin 2 →₀ ℕ) :
        e (monomial s (p.coeff s)) =
          Polynomial.C (Polynomial.monomial (s 0) (p.coeff s)) * Polynomial.X ^ s 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul, map_mul,
        map_pow, map_pow, Polynomial.Bivariate.equivMvPolynomial_symm_C,
        Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
        Polynomial.Bivariate.equivMvPolynomial_symm_X_1, ← Polynomial.C_pow, ← mul_assoc,
        ← Polynomial.C_mul, ← Polynomial.C_mul_X_pow_eq_monomial]
    have h1 : ∑ x ∈ p.support.filter (fun s : Fin 2 →₀ ℕ ↦ s 1 = k),
        (e (monomial x (p.coeff x))).coeff k =
        ∑ s ∈ p.support.filter (fun s : Fin 2 →₀ ℕ ↦ s 1 = k),
          Polynomial.monomial (s 0) (p.coeff s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hmon, Polynomial.coeff_C_mul_X_pow,
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hs).2.symm).elim]
    have h2 : ∑ x ∈ p.support.filter (fun s : Fin 2 →₀ ℕ ↦ ¬ s 1 = k),
        (e (monomial x (p.coeff x))).coeff k = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [hmon, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hs).2 h.symm).elim]
    rw [h1, h2, add_zero]
  have hle : (e p).natDegree ≤ p.degreeOf 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [hcoeff k]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hmem := (Finset.mem_filter.mp hs).1
    have hs1 := (Finset.mem_filter.mp hs).2
    have hle1 : s 1 ≤ p.degreeOf 1 := by
      rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t 1) hmem
    omega
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup p.support
      (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp0)) (fun t : Fin 2 →₀ ℕ ↦ t 1)
    have hdeg1 : p.degreeOf 1 = s 1 := by rw [degreeOf_eq_sup, ← hsup]
    have hcoeff_ne : (e p).coeff (p.degreeOf 1) ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun q : Polynomial K ↦ q.coeff (s 0)) h0
      rw [hcoeff, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc0
      rw [Finset.sum_eq_single s] at hc0
      · rw [Polynomial.coeff_monomial_same] at hc0; exact mem_support_iff.mp hs hc0
      · intro t ht hts
        rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff.mpr]
        intro h0eq; exfalso; apply hts
        ext i; fin_cases i
        · exact h0eq
        · change t 1 = s 1; rw [(Finset.mem_filter.mp ht).2, hdeg1]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hs, hdeg1.symm⟩)).elim
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)

private lemma isPrimitive_of_irreducible_natDegree_pos {R : Type*} [CommRing R] [IsDomain R]
    {P : Polynomial R} (hP : Irreducible P) (hdeg : 1 ≤ P.natDegree) : P.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨Q, hQ⟩
  rcases hP.isUnit_or_isUnit hQ with hu | hu
  · exact Polynomial.isUnit_C.mp hu
  · exfalso
    have hQ0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hP0 : P.natDegree = 0 := by
      rw [hQ]; exact Nat.le_zero.mp ((Polynomial.natDegree_C_mul_le r Q).trans hQ0.le)
    omega

private lemma eval_ratio_mem_ker_derivation {K E : Type*} [Field K] [Field E] [Algebra K E]
    (ιKE : Polynomial K →+* E) (D : Derivation K E E)
    (hD_poly : ∀ q : Polynomial K, D (ιKE q) = ιKE q.derivative)
    {f g h : MvPolynomial (Fin 2) K} (hpde : ruppertPDE f g h = 0)
    {α : E} (hroot : ((Polynomial.Bivariate.equivMvPolynomial K).symm f |>.map ιKE).eval α = 0)
    (hder_ne :
      ((Polynomial.Bivariate.equivMvPolynomial K).symm f |>.map ιKE).derivative.eval α ≠ 0) :
    D ((((Polynomial.Bivariate.equivMvPolynomial K).symm h).map ιKE).eval α /
        (((Polynomial.Bivariate.equivMvPolynomial K).symm f).map ιKE).derivative.eval α) = 0 := by
  let e := (Polynomial.Bivariate.equivMvPolynomial K).symm
  let P_E : Polynomial E := (e f).map ιKE
  let G_E : Polynomial E := (e g).map ιKE
  let H_E : Polynomial E := (e h).map ιKE
  let Px_E : Polynomial E := (e (pderiv 0 f)).map ιKE
  let Hx_E : Polynomial E := (e (pderiv 0 h)).map ιKE
  have hD_eval (p : MvPolynomial (Fin 2) K) :
      D (((e p).map ιKE).eval α) =
        (((e (pderiv 0 p)).map ιKE).eval α) + (((e (pderiv 1 p)).map ιKE).eval α) * D α := by
    have h1 := D.apply_eval_eq α ((e p).map ιKE)
    have hpoly_eq : PolynomialModule.equivPolynomialSelf (D.mapCoeffs ((e p).map ιKE)) =
        (e (pderiv 0 p)).map ιKE := by
      rw [← coeffDeriv_equivMvPolynomial_symm p]
      ext k
      rw [Polynomial.coeff_map]
      change D (((e p).map ιKE).coeff k) =
        ιKE ((Polynomial.derivative'.mapCoeffs (e p)).coeff k)
      rw [Polynomial.coeff_map, hD_poly]; rfl
    have hev : ∀ q : PolynomialModule E E,
        PolynomialModule.eval α q = (PolynomialModule.equivPolynomialSelf q).eval α := by
      intro q
      induction q using PolynomialModule.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
      | single k a =>
        have hsingle : PolynomialModule.equivPolynomialSelf (PolynomialModule.single E k a) =
            Polynomial.monomial k a :=
          PolynomialModule.equivPolynomial_single (R := E) k a
        rw [PolynomialModule.eval_single, hsingle, Polynomial.eval_monomial, smul_eq_mul, mul_comm]
    rw [hev, hpoly_eq, smul_eq_mul, Polynomial.derivative_map,
      derivative_equivMvPolynomial_symm p] at h1
    exact h1.trans (by ring)
  have hroot' : P_E.eval α = 0 := hroot
  have hPDE_E : P_E * (Hx_E - G_E.derivative) - Px_E * H_E + P_E.derivative * G_E = 0 := by
    have h0 := congrArg (fun q ↦ (e q).map ιKE) hpde
    simp only [ruppertPDE, map_add, map_sub, map_mul, map_zero, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_zero] at h0
    have hdg : (e (pderiv 1 g)).map ιKE = G_E.derivative := by
      rw [← derivative_equivMvPolynomial_symm, ← Polynomial.derivative_map]
    have hdf : (e (pderiv 1 f)).map ιKE = P_E.derivative := by
      rw [← derivative_equivMvPolynomial_symm, ← Polynomial.derivative_map]
    rw [hdg, hdf] at h0
    exact h0
  have hDα : Px_E.eval α + P_E.derivative.eval α * D α = 0 := by
    have h1 := hD_eval f
    have hdf : (e (pderiv 1 f)).map ιKE = P_E.derivative := by
      rw [← derivative_equivMvPolynomial_symm, ← Polynomial.derivative_map]
    rw [hdf] at h1
    change D (P_E.eval α) = Px_E.eval α + P_E.derivative.eval α * D α at h1
    rw [hroot', map_zero] at h1
    exact h1.symm
  have hGα : G_E.eval α = -(H_E.eval α * D α) := by
    have h1 := congrArg (Polynomial.eval α) hPDE_E
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_zero, hroot', zero_mul, zero_sub] at h1
    apply mul_left_cancel₀ hder_ne
    linear_combination h1 + H_E.eval α * hDα
  have hPDE_der := congrArg (fun q : Polynomial E ↦ q.derivative.eval α) hPDE_E
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_zero, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_zero, hroot', zero_mul, add_zero] at hPDE_der
  have hDH : D (H_E.eval α) = Hx_E.eval α + H_E.derivative.eval α * D α := by
    have h1 := hD_eval h
    have hdh : (e (pderiv 1 h)).map ιKE = H_E.derivative := by
      rw [← derivative_equivMvPolynomial_symm, ← Polynomial.derivative_map]
    rwa [hdh] at h1
  have hDP' : D (P_E.derivative.eval α) =
      Px_E.derivative.eval α + P_E.derivative.derivative.eval α * D α := by
    have h1 := hD_eval (pderiv 1 f)
    have h1' : (e (pderiv 1 f)).map ιKE = P_E.derivative := by
      rw [← derivative_equivMvPolynomial_symm, ← Polynomial.derivative_map]
    have h2' : (e (pderiv 0 (pderiv 1 f))).map ιKE = Px_E.derivative := by
      rw [pderiv_comm 0 1 f, ← derivative_equivMvPolynomial_symm, ← Polynomial.derivative_map]
    have h3' : (e (pderiv 1 (pderiv 1 f))).map ιKE = P_E.derivative.derivative := by
      rw [← derivative_equivMvPolynomial_symm, ← derivative_equivMvPolynomial_symm,
        ← Polynomial.derivative_map, ← Polynomial.derivative_map]
    rwa [h1', h2', h3'] at h1
  have hnum : P_E.derivative.eval α * D (H_E.eval α) -
      H_E.eval α * D (P_E.derivative.eval α) = 0 := by
    rw [hDH, hDP']
    linear_combination hPDE_der + H_E.derivative.eval α * hDα -
      P_E.derivative.derivative.eval α * hGα
  set cα := H_E.eval α / P_E.derivative.eval α
  have hmul_eq : cα * P_E.derivative.eval α = H_E.eval α := div_mul_cancel₀ _ hder_ne
  have hleib := congrArg D hmul_eq
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hleib
  apply mul_left_cancel₀ (mul_ne_zero hder_ne hder_ne)
  linear_combination P_E.derivative.eval α * hleib + hnum - D (P_E.derivative.eval α) * hmul_eq

private lemma exists_const_smul_pderiv_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {f g h : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hgh : (g, h) ∈ RuppertSpace f) :
    ∃ c : K, g = C c * pderiv 0 f ∧ h = C c * pderiv 1 f := by
  classical
  have hf0 : f ≠ 0 := hf.ne_zero
  have hf_deg_pos : 1 ≤ f.totalDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hf.not_isUnit ((isUnit_iff_totalDegree_eq_zero hf0).mpr h0)
  suffices hcore : ∀ {f' g' h' : MvPolynomial (Fin 2) K}, Irreducible f' →
      (g', h') ∈ RuppertSpace f' → 1 ≤ f'.degreeOf 1 →
      ∃ c : K, g' = C c * pderiv 0 f' ∧ h' = C c * pderiv 1 f' by
    by_cases hn : 1 ≤ f.degreeOf 1
    · exact hcore hf hgh hn
    · have hm : 1 ≤ f.degreeOf 0 := by
        obtain ⟨s, hs, hsum⟩ := exists_mem_support_add_eq_totalDegree hf0
        have h1 : s 1 ≤ f.degreeOf 1 := by
          rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t 1) hs
        have h0 : s 0 ≤ f.degreeOf 0 := by
          rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t 0) hs
        omega
      have hf_sw : Irreducible (ruppertSwap f) :=
        (MulEquiv.irreducible_iff (ruppertSwap (R := K)).toMulEquiv).mpr hf
      have hdeg_sw : 1 ≤ (ruppertSwap f).degreeOf 1 := by
        rw [degreeOf_ruppertSwap]; simpa using hm
      obtain ⟨c, hg_sw, hh_sw⟩ := hcore hf_sw (mem_ruppertSpace_ruppertSwap hgh) hdeg_sw
      refine ⟨c, ?_, ?_⟩
      · apply (ruppertSwap (R := K)).injective
        rw [hh_sw, map_mul, pderiv_ruppertSwap 1]; simp [ruppertSwap]
      · apply (ruppertSwap (R := K)).injective
        rw [hg_sw, map_mul, pderiv_ruppertSwap 0]; simp [ruppertSwap]
  intro f' g' h' hf' hgh' hn_pos
  set n := f'.degreeOf 1
  let e := (Polynomial.Bivariate.equivMvPolynomial K).symm
  let P : K[X][Y] := e f'
  let H : K[X][Y] := e h'
  have hP_irr : Irreducible P := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hf'
  have hP_deg : P.natDegree = n := natDegree_equivMvPolynomial_symm_eq_degreeOf f'
  have hP_prim : P.IsPrimitive := isPrimitive_of_irreducible_natDegree_pos hP_irr (hP_deg ▸ hn_pos)
  let ιF : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  let P_rat : Polynomial (RatFunc K) := P.map ιF
  have hPrat_irr : Irreducible P_rat :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_prim).mp hP_irr
  have hPrat_sep : P_rat.Separable := hPrat_irr.separable
  let E := P_rat.SplittingField
  let ιE : RatFunc K →+* E := algebraMap (RatFunc K) E
  let ιKE : Polynomial K →+* E := ιE.comp ιF
  have hιKE_inj : Function.Injective ιKE := ιE.injective.comp (RatFunc.algebraMap_injective K)
  let P_E : Polynomial E := P.map ιKE
  let H_E : Polynomial E := H.map ιKE
  have hPE_eq : P_E = P_rat.map ιE := by rw [Polynomial.map_map]
  have hPE_deg : P_E.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective hιKE_inj, hP_deg]
  have hPE_ne : P_E ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hPE_deg; omega
  have hPE_splits : P_E.Splits := hPE_eq ▸ Polynomial.SplittingField.splits P_rat
  have hPE_nodup : P_E.roots.Nodup := Polynomial.nodup_roots (hPE_eq ▸ hPrat_sep.map)
  have hPE_card : P_E.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hPE_nodup, hPE_splits.natDegree_eq_card_roots.symm, hPE_deg]
  let d_poly : Derivation K (Polynomial K) (RatFunc K) :=
    (Algebra.linearMap (Polynomial K) (RatFunc K)).compDer Polynomial.derivative'
  let d_Fx : Derivation K (RatFunc K) (RatFunc K) := d_poly.extendOfIsLocalization (Polynomial K)⁰
  have hd_Fx_poly (q : Polynomial K) : d_Fx (ιF q) = ιF q.derivative := by
    simpa [d_Fx, d_poly] using d_poly.extendOfIsLocalization_algebraMap (Polynomial K)⁰ q
  have : Algebra.FormallyEtale (RatFunc K) E := Algebra.FormallyEtale.of_isSeparable (RatFunc K) E
  let d_FxE : Derivation K (RatFunc K) E := (Algebra.linearMap (RatFunc K) E).compDer d_Fx
  let D : Derivation K E E := d_FxE.extendOfFormallyEtale E
  have hD_Fx (z : RatFunc K) : D (ιE z) = ιE (d_Fx z) :=
    Derivation.extendOfFormallyEtale_algebraMap (T := E) d_FxE z
  have hD_poly (q : Polynomial K) : D (ιKE q) = ιKE q.derivative := by
    change D (ιE (ιF q)) = ιE (ιF q.derivative); rw [hD_Fx, hd_Fx_poly]
  obtain ⟨α₀, hα₀⟩ : P_E.roots.toFinset.Nonempty := Finset.card_pos.mp (by rw [hPE_card]; omega)
  have hroot₀ : P_E.eval α₀ = 0 :=
    (Polynomial.mem_roots hPE_ne).mp (Multiset.mem_toFinset.mp hα₀)
  have hder₀ : P_E.derivative.eval α₀ ≠ 0 := by
    intro h0
    have hmul : P_E.rootMultiplicity α₀ = 1 := by
      rw [← Polynomial.count_roots]
      exact (Multiset.nodup_iff_count_eq_one.mp hPE_nodup) α₀ (Multiset.mem_toFinset.mp hα₀)
    rcases Polynomial.dvd_iff_isRoot.mpr hroot₀ with ⟨Q, hQ⟩
    have hQroot : Q.eval α₀ = 0 := by
      have hd := congrArg (fun q : Polynomial E ↦ q.derivative.eval α₀) hQ
      simp [Polynomial.derivative_mul, h0] at hd
      exact hd.symm
    rcases Polynomial.dvd_iff_isRoot.mpr hQroot with ⟨R, hR⟩
    have hle2 : 2 ≤ P_E.rootMultiplicity α₀ :=
      (Polynomial.le_rootMultiplicity_iff hPE_ne).mpr ⟨R, by rw [hQ, hR]; ring⟩
    omega
  have hD₀ : D (H_E.eval α₀ / P_E.derivative.eval α₀) = 0 :=
    eval_ratio_mem_ker_derivation ιKE D hD_poly hgh'.2.2 hroot₀ hder₀
  obtain ⟨c, hc⟩ := ker_derivation_eq_range_of_isAlgClosed d_Fx hd_Fx_poly D hD_Fx hD₀
  have hH_at_roots (α : E) (hα : α ∈ P_E.roots.toFinset) :
      H_E.eval α = algebraMap K E c * P_E.derivative.eval α := by
    have hmin_eq : minpoly (RatFunc K) α = minpoly (RatFunc K) α₀ := by
      have hroot_aeval (x : E) (hx : x ∈ P_E.roots.toFinset) : Polynomial.aeval x P_rat = 0 := by
        have h1 : P_E.eval x = 0 := (Polynomial.mem_roots hPE_ne).mp (Multiset.mem_toFinset.mp hx)
        rwa [hPE_eq, Polynomial.eval_map, ← Polynomial.aeval_def] at h1
      exact (minpoly.eq_of_irreducible hPrat_irr (hroot_aeval α hα)).symm.trans
        (minpoly.eq_of_irreducible hPrat_irr (hroot_aeval α₀ hα₀))
    obtain ⟨σ, hσα⟩ := (Normal.minpoly_eq_iff_mem_orbit E).mp hmin_eq
    change σ α₀ = α at hσα
    have hσ_map (q : Polynomial (RatFunc K)) (x : E) :
        σ ((q.map ιE).eval x) = (q.map ιE).eval (σ x) := by
      have h1 := Polynomial.eval_map_apply (f := σ.toRingHom) (p := q.map ιE) x
      rw [Polynomial.map_map] at h1
      have hcomp : σ.toRingHom.comp ιE = ιE := by ext z; exact σ.commutes z
      rw [hcomp] at h1
      exact h1.symm
    have hσ_H : σ (H_E.eval α₀) = H_E.eval α := by
      have hH_eq : H_E = (H.map ιF).map ιE := by rw [Polynomial.map_map]
      rw [hH_eq, hσ_map, hσα]
    have hσ_P' : σ (P_E.derivative.eval α₀) = P_E.derivative.eval α := by
      have hP'_eq : P_E.derivative = P_rat.derivative.map ιE := by
        rw [hPE_eq, Polynomial.derivative_map]
      rw [hP'_eq, hσ_map, hσα]
    have hσ_c : σ (algebraMap K E c) = algebraMap K E c := by
      change σ (ιE (algebraMap K (RatFunc K) c)) = ιE (algebraMap K (RatFunc K) c)
      exact σ.commutes _
    have h0 : H_E.eval α₀ = algebraMap K E c * P_E.derivative.eval α₀ := by
      rw [← hc, div_mul_cancel₀ _ hder₀]
    have h1 := congrArg σ h0
    rwa [map_mul, hσ_H, hσ_P', hσ_c] at h1
  have hHE_eq : H_E = Polynomial.C (algebraMap K E c) * P_E.derivative := by
    set Q := H_E - Polynomial.C (algebraMap K E c) * P_E.derivative
    by_contra hQne'
    have hQne : Q ≠ 0 := sub_ne_zero.mpr hQne'
    have hQ_sub : P_E.roots.toFinset ⊆ Q.roots.toFinset := fun α hα ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      simp [Q, hH_at_roots α hα]
    have hcard_le : n ≤ Q.natDegree :=
      hPE_card.symm.trans_le ((Finset.card_le_card hQ_sub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q)))
    have hH_lt : H_E.natDegree < n := by
      have hH_le : H.natDegree < n := by
        rw [natDegree_equivMvPolynomial_symm_eq_degreeOf]
        rcases eq_or_ne h' 0 with rfl | hh0
        · simp; omega
        · obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup h'.support
            (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hh0))
            (fun t : Fin 2 →₀ ℕ ↦ t 1)
          rw [degreeOf_eq_sup, show (h'.support.sup fun t : Fin 2 →₀ ℕ ↦ t 1) = s 1 from hsup]
          exact (hgh'.2.1 s hs).2
      exact (Polynomial.natDegree_map_le (f := ιKE) (p := H)).trans_lt hH_le
    have hP'_lt : (Polynomial.C (algebraMap K E c) * P_E.derivative).natDegree < n :=
      (Polynomial.natDegree_C_mul_le _ _).trans_lt
        ((Polynomial.natDegree_derivative_lt (by omega : P_E.natDegree ≠ 0)).trans_eq hPE_deg)
    have hQ_lt : Q.natDegree < n := (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hH_lt hP'_lt)
    omega
  have hh'_eq : h' = C c * pderiv 1 f' := by
    apply e.injective
    apply Polynomial.map_injective ιKE hιKE_inj
    rw [map_mul, Polynomial.map_mul, ← derivative_equivMvPolynomial_symm,
      ← Polynomial.derivative_map]
    have hCc : (e (C c)).map ιKE = Polynomial.C (algebraMap K E c) := by
      rw [Polynomial.Bivariate.equivMvPolynomial_symm_C, Polynomial.map_C]
      rfl
    rw [hCc]; exact hHE_eq
  set g₁ : MvPolynomial (Fin 2) K := g' - C c * pderiv 0 f'
  have hg₁_mem : (g₁, 0) ∈ RuppertSpace f' := by
    have hsub := (RuppertSpace f').sub_mem hgh'
      ((RuppertSpace f').smul_mem c (pderiv_pair_mem_ruppertSpace f'))
    simpa [g₁, hh'_eq, smul_eq_C_mul] using hsub
  have hg₁_pde : f' * pderiv 1 g₁ = pderiv 1 f' * g₁ := by
    have h0 := hg₁_mem.2.2
    simp only [map_zero, zero_sub, mul_neg, mul_zero, sub_zero] at h0
    linear_combination -h0
  have hg₁_zero : g₁ = 0 := by
    have hdp1_ne : pderiv 1 f' ≠ 0 := by
      intro h0
      have h1 : (e f').derivative = 0 := by rw [derivative_equivMvPolynomial_symm, h0, map_zero]
      have h2 := Polynomial.derivative_eq_zero.mp h1
      rw [hP_deg] at h2; omega
    have hnot_dvd : ¬ (f' ∣ pderiv 1 f') := fun hdvd ↦
      (degreeOf_pderiv_lt hdp1_ne).not_ge (degreeOf_le_of_dvd hdvd hdp1_ne 1)
    have hdvd_g₁ : f' ∣ g₁ :=
      (hf'.prime.dvd_or_dvd ⟨pderiv 1 g₁, hg₁_pde.symm⟩).resolve_left hnot_dvd
    by_contra hg₁_ne
    have hle := degreeOf_le_of_dvd hdvd_g₁ hg₁_ne 0
    obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup g₁.support
      (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hg₁_ne))
      (fun t : Fin 2 →₀ ℕ ↦ t 0)
    have hlt := (hg₁_mem.1 s hs).1
    have hdeg0 : g₁.degreeOf 0 = s 0 := by rw [degreeOf_eq_sup, ← hsup]
    omega
  exact ⟨c, sub_eq_zero.mp hg₁_zero, hh'_eq⟩

/-- **Ruppert's PDE criterion for absolute irreducibility.** Over a field `F` of characteristic
zero, every absolutely irreducible bivariate polynomial `f ∈ F[X_0, X_1]` has one-dimensional
Ruppert space `Module.finrank F (RuppertSpace f) = 1`, spanned by `(∂f/∂X_0, ∂f/∂X_1)`. -/
theorem finrank_ruppertSpace_eq_one_of_isAbsolutelyIrreducible {F : Type*} [Field F] [CharZero F]
    {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) :
    Module.finrank F (RuppertSpace f) = 1 := by
  let Ω := AlgebraicClosure F
  let ι : F →+* Ω := algebraMap F Ω
  have hι_inj : Function.Injective ι := ι.injective
  have hf_irr_Ω : Irreducible (f.map ι) := hf.1
  have hdeg_map (p : MvPolynomial (Fin 2) F) (i : Fin 2) :
      (p.map ι).degreeOf i = p.degreeOf i := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup, support_map_of_injective p hι_inj]
  have hpderiv_ne : (pderiv 0 f, pderiv 1 f) ≠ 0 := by
    rcases exists_pderiv_ne_zero_of_totalDegree_pos hf.totalDegree_pos
        (Or.inl (ringChar.eq_zero (R := F))) with h0 | h1
    · intro h; exact h0 (congrArg Prod.fst h)
    · intro h; exact h1 (congrArg Prod.snd h)
  let v₀ : RuppertSpace f := ⟨(pderiv 0 f, pderiv 1 f), pderiv_pair_mem_ruppertSpace f⟩
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hpderiv_ne (congrArg Subtype.val h)
  have hspan : Submodule.span F ({v₀} : Set (RuppertSpace f)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨⟨g, h⟩, hgh⟩ _
    have hgh_Ω : (g.map ι, h.map ι) ∈ RuppertSpace (f.map ι) := by
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
      · rw [support_map_of_injective g hι_inj] at hs
        rw [hdeg_map f 0, hdeg_map f 1]; exact hgh.1 s hs
      · rw [support_map_of_injective h hι_inj] at hs
        rw [hdeg_map f 0, hdeg_map f 1]; exact hgh.2.1 s hs
      · have h0 := congrArg (MvPolynomial.map ι) hgh.2.2
        simpa [map_add, map_sub, map_mul, map_zero, pderiv_map] using h0
    obtain ⟨c, hg_Ω, hh_Ω⟩ := exists_const_smul_pderiv_of_isAlgClosed hf_irr_Ω hgh_Ω
    have hdesc : ∃ c₀ : F, ι c₀ = c := by
      rcases exists_pderiv_ne_zero_of_totalDegree_pos hf.totalDegree_pos
          (Or.inl (ringChar.eq_zero (R := F))) with h0 | h1
      · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h0)
        have hcs : (pderiv 0 f).coeff s ≠ 0 := mem_support_iff.mp hs
        have hEq := congrArg (fun p : MvPolynomial (Fin 2) Ω ↦ p.coeff s) hg_Ω
        rw [coeff_map, coeff_C_mul, pderiv_map, coeff_map] at hEq
        refine ⟨g.coeff s / (pderiv 0 f).coeff s, ?_⟩
        apply mul_right_cancel₀ ((map_ne_zero_iff ι hι_inj).mpr hcs)
        rw [← map_mul, div_mul_cancel₀ _ hcs, hEq]
      · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h1)
        have hcs : (pderiv 1 f).coeff s ≠ 0 := mem_support_iff.mp hs
        have hEq := congrArg (fun p : MvPolynomial (Fin 2) Ω ↦ p.coeff s) hh_Ω
        rw [coeff_map, coeff_C_mul, pderiv_map, coeff_map] at hEq
        refine ⟨h.coeff s / (pderiv 1 f).coeff s, ?_⟩
        apply mul_right_cancel₀ ((map_ne_zero_iff ι hι_inj).mpr hcs)
        rw [← map_mul, div_mul_cancel₀ _ hcs, hEq]
    obtain ⟨c₀, rfl⟩ := hdesc
    have hg_eq : g = C c₀ * pderiv 0 f := by
      apply MvPolynomial.map_injective ι hι_inj
      simpa [map_mul, map_C, pderiv_map] using hg_Ω
    have hh_eq : h = C c₀ * pderiv 1 f := by
      apply MvPolynomial.map_injective ι hι_inj
      simpa [map_mul, map_C, pderiv_map] using hh_Ω
    rw [Submodule.mem_span_singleton]
    exact ⟨c₀, Subtype.ext (Prod.ext (by simp [v₀, hg_eq, smul_eq_C_mul])
      (by simp [v₀, hh_eq, smul_eq_C_mul]))⟩
  rw [← finrank_top F (RuppertSpace f), ← hspan, finrank_span_singleton hv₀_ne]

end RuppertAbsIrred

end MvPolynomial
