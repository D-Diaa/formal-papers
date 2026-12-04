module

public import PaperLib.Algebra.Algebra.Zeon.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Generalized Zeon Algebras, Truncated Monomial Bases, and Signature Sharpness

This module develops generalized zeon algebras $\mathcal{Z}_{\mathbf{s}}(R) =
R[X_i \mid i \in \iota] / \langle X_i^{s_i} \mid i \in \iota \rangle$ over a commutative ring `R`
for an arbitrary index type `ι` and signature `s : ι → ℕ`. We construct the truncated monomial
`R`-module basis indexed by `{a : ι →₀ ℕ // ∀ i, a i < s i}` when `∀ i, 0 < s i`, establish the
universal property and constant-signature-`2` isomorphism with `PaperLib.ZeonAlgebra R ι`, prove
the exact generator nilpotency and pairwise-product vanishing characterizations, prove the
impossibility of satisfying both generator equivalences when some `s i = 1`, and verify concrete
identities in $\mathcal{Z}_{(2, 3, 5)}(\mathbb{R})$.

## Main definitions

- `PaperLib.GenZeonAlgebra`: the generalized zeon algebra
  $R[X_i \mid i \in \iota] / \langle X_i^{s_i} \rangle$ of signature `s : ι → ℕ`.
- `PaperLib.GenZeonAlgebra.TruncExp`, `PaperLib.GenZeonAlgebra.gen`,
  `PaperLib.GenZeonAlgebra.monomial`: truncated exponent tuples, generators $\nu_i$, and monomial
  cosets $\nu^a$.
- `PaperLib.GenZeonAlgebra.basis`: the `R`-module basis of truncated monomials when
  `∀ i, 0 < s i`.
- `PaperLib.GenZeonAlgebra.lift`, `PaperLib.GenZeonAlgebra.zeonAlgEquiv`: universal property for
  families satisfying `f i ^ s i = 0`, and canonical isomorphism
  `PaperLib.GenZeonAlgebra R (fun _ : ι ↦ 2) ≃ₐ[R] PaperLib.ZeonAlgebra R ι`.

## Main results

- `PaperLib.GenZeonAlgebra.monomial_mul_monomial`: truncated monomial multiplication rule.
- `PaperLib.GenZeonAlgebra.gen_pow_eq_zero_iff`,
  `PaperLib.GenZeonAlgebra.gen_mul_gen_eq_zero_iff`,
  `PaperLib.GenZeonAlgebra.not_exists_gen_relations_of_eq_one`:
  generator relation characterizations and signature sharpness at `s i = 1`.
- `PaperLib.GenZeonAlgebra.example_235_sq`, `PaperLib.GenZeonAlgebra.example_235_mul`:
  concrete identities in `PaperLib.GenZeonAlgebra ℝ ![2, 3, 5]`.

## References

- G. S. Staples, *Clifford Algebras and Zeons*, World Scientific, 2019. DOI: 10.1142/11340.
- R. Schott and G. S. Staples, *Operator Calculus on Graphs*, Imperial College Press, 2012.
  DOI: 10.1142/p843.
- P. Feinsilver, *Zeon algebra, Fock space, and Markov chains*, Communications on Stochastic
  Analysis 2 (2008). DOI: 10.31390/cosa.2.2.06.
- A. F. Neto and P. H. R. dos Anjos, *Zeon Algebra and Combinatorial Identities*, SIAM Review
  56 (2014), 353–370. DOI: 10.1137/130906684.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, GTM 150, Springer,
  1995. DOI: 10.1007/978-1-4612-5350-1.
-/

public noncomputable section

namespace PaperLib

/-- The generalized zeon algebra $\mathcal{Z}_{\mathbf{s}}(R) :=
R[X_i \mid i \in \iota] / \langle X_i^{s_i} \mid i \in \iota \rangle$ of signature `s : ι → ℕ`. -/
abbrev GenZeonAlgebra (R : Type*) [CommRing R] {ι : Type*} (s : ι → ℕ) : Type _ :=
  MvPolynomial ι R ⧸
    Ideal.span (Set.range fun i : ι ↦ (MvPolynomial.X i : MvPolynomial ι R) ^ s i)

namespace GenZeonAlgebra

section Core

variable {R ι : Type*} [CommRing R] {s : ι → ℕ}

/-- Finitely supported multi-indices strictly bounded pointwise by the signature `s`. -/
abbrev TruncExp {ι : Type*} (s : ι → ℕ) : Type _ :=
  {a : ι →₀ ℕ // ∀ i, a i < s i}

/-- The $i$-th generalized zeon generator $\nu_i \in \mathcal{Z}_{\mathbf{s}}(R)$. -/
def gen (R' : Type*) [CommRing R'] {ι' : Type*} (s' : ι' → ℕ) (i : ι') :
    GenZeonAlgebra R' s' :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The monomial coset $\nu^a \in \mathcal{Z}_{\mathbf{s}}(R)$ associated to `a : ι →₀ ℕ`. -/
def monomial (R' : Type*) [CommRing R'] {ι' : Type*} (s' : ι' → ℕ) (a : ι' →₀ ℕ) :
    GenZeonAlgebra R' s' :=
  Ideal.Quotient.mk _ (MvPolynomial.monomial a 1)

theorem gen_def (i : ι) : gen R s i = Ideal.Quotient.mk _ (MvPolynomial.X i) := by rfl

theorem monomial_def (a : ι →₀ ℕ) :
    monomial R s a = Ideal.Quotient.mk _ (MvPolynomial.monomial a 1) := by rfl

@[simp]
theorem monomial_zero : monomial R s 0 = 1 := by
  rw [monomial_def, MvPolynomial.monomial_zero', map_one, map_one]

theorem monomial_single (i : ι) (k : ℕ) :
    monomial R s (Finsupp.single i k) = gen R s i ^ k := by
  rw [monomial_def, gen_def, ← map_pow, MvPolynomial.X_pow_eq_monomial]

@[simp]
theorem monomial_single_one (i : ι) :
    monomial R s (Finsupp.single i 1) = gen R s i := by
  rw [monomial_single, pow_one]

theorem monomial_add (a b : ι →₀ ℕ) :
    monomial R s (a + b) = monomial R s a * monomial R s b := by
  rw [monomial_def, monomial_def, monomial_def, ← map_mul, MvPolynomial.monomial_mul_monomial,
    one_mul]

/-- Product of generator powers over `a.support` equals `monomial R s a`. -/
theorem prod_gen_pow (a : ι →₀ ℕ) :
    ∏ i ∈ a.support, gen R s i ^ a i = monomial R s a := by
  rw [monomial_def, MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
    Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, gen_def]

@[simp]
theorem gen_pow_self (i : ι) : gen R s i ^ s i = 0 := by
  rw [gen_def, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

/-- Any monomial whose exponent meets or exceeds `s i` at some coordinate `i` vanishes in
`GenZeonAlgebra R s`. -/
theorem monomial_eq_zero_of_exists_le {a : ι →₀ ℕ} (h : ∃ i, s i ≤ a i) :
    monomial R s a = 0 := by
  classical
  obtain ⟨i, hi⟩ := h
  have hdecomp : a = Finsupp.single i (s i) + (a - Finsupp.single i (s i)) := by
    ext j
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hj : j = i
    · subst hj
      simp only [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hj]
      omega
  rw [hdecomp, monomial_add, monomial_single, gen_pow_self, zero_mul]

@[simp]
theorem monomial_mul_monomial (a b : ι →₀ ℕ) [Decidable (∀ i, a i + b i < s i)] :
    monomial R s a * monomial R s b =
      if ∀ i, a i + b i < s i then monomial R s (a + b) else 0 := by
  rw [← monomial_add]
  by_cases h : ∀ i, a i + b i < s i
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    exact monomial_eq_zero_of_exists_le h

theorem monomial_mul_monomial_of_lt {a b : ι →₀ ℕ} (_ : ∀ i, a i + b i < s i) :
    monomial R s a * monomial R s b = monomial R s (a + b) :=
  (monomial_add a b).symm

theorem monomial_mul_monomial_of_exists_le {a b : ι →₀ ℕ} (h : ∃ i, s i ≤ a i + b i) :
    monomial R s a * monomial R s b = 0 := by
  rw [← monomial_add]
  exact monomial_eq_zero_of_exists_le h

/-- Linear map extracting the underlying finitely supported exponent-coefficient function of an
`MvPolynomial`. -/
def polyCoeffLinearMap (R' : Type*) [CommRing R'] (ι' : Type*) :
    MvPolynomial ι' R' →ₗ[R'] ((ι' →₀ ℕ) →₀ R') where
  toFun := AddMonoidAlgebra.coeff
  map_add' p q := AddMonoidAlgebra.coeff_add p q
  map_smul' r p := AddMonoidAlgebra.coeff_smul r p

/-- Projection of `MvPolynomial ι R` onto truncated exponents `a < s`. -/
def polyTruncProj (R' : Type*) [CommRing R'] {ι' : Type*} (s' : ι' → ℕ) :
    MvPolynomial ι' R' →ₗ[R'] (TruncExp s' →₀ R') :=
  (Finsupp.lsum R' fun a : ι' →₀ ℕ ↦ by
      classical
      exact if h : ∀ i, a i < s' i then Finsupp.lsingle (⟨a, h⟩ : TruncExp s') else 0) ∘ₗ
    polyCoeffLinearMap R' ι'

theorem polyTruncProj_monomial (a : ι →₀ ℕ) (r : R) :
    polyTruncProj R s (MvPolynomial.monomial a r) = by
      classical
      exact if h : ∀ i, a i < s i then Finsupp.single (⟨a, h⟩ : TruncExp s) r else 0 := by
  classical
  have hcoeff : polyCoeffLinearMap R ι (MvPolynomial.monomial a r) = Finsupp.single a r := rfl
  rw [polyTruncProj, LinearMap.comp_apply, hcoeff, Finsupp.lsum_single]
  by_cases h : ∀ i, a i < s i
  · simp [h]
  · simp [h]

theorem polyTruncProj_apply (p : MvPolynomial ι R) (a : TruncExp s) :
    polyTruncProj R s p a = AddMonoidAlgebra.coeff p a.1 := by
  classical
  let L : MvPolynomial ι R →ₗ[R] R := (Finsupp.lapply a) ∘ₗ polyTruncProj R s
  let M : MvPolynomial ι R →ₗ[R] R := MvPolynomial.lcoeff R a.1
  have hLM : L = M := by
    refine MvPolynomial.linearMap_ext fun b ↦ LinearMap.ext fun r ↦ ?_
    simp only [L, M, LinearMap.comp_apply, Finsupp.lapply_apply, MvPolynomial.lcoeff_apply,
      polyTruncProj_monomial, MvPolynomial.coeff_monomial]
    by_cases hb : ∀ i, b i < s i
    · by_cases hba : b = a.1
      · subst hba; simp [hb]
      · have hne : (⟨b, hb⟩ : TruncExp s) ≠ a := fun hEq ↦ hba (congrArg Subtype.val hEq)
        simp [hb, hne, hba]
    · simp only [hb, ↓reduceDIte, Finsupp.zero_apply]
      have hba : b ≠ a.1 := fun hEq ↦ hb (hEq ▸ a.2)
      simp [hba]
  exact DFunLike.congr_fun hLM p

theorem polyTruncProj_eq_zero_of_mem_span {p : MvPolynomial ι R}
    (hp : p ∈ Ideal.span (Set.range fun i : ι ↦ (MvPolynomial.X i : MvPolynomial ι R) ^ s i)) :
    polyTruncProj R s p = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun q x _ hx ↦ ?_) hp
  · rintro _ ⟨i, rfl⟩
    dsimp only
    rw [MvPolynomial.X_pow_eq_monomial, polyTruncProj_monomial]
    have hnot : ¬ ∀ j, (Finsupp.single i (s i)) j < s j := by
      intro hall
      have hlt := hall i
      rw [Finsupp.single_eq_same] at hlt
      exact lt_irrefl (s i) hlt
    classical
    simp [hnot]
  · ext a
    classical
    rw [Finsupp.zero_apply, polyTruncProj_apply, smul_eq_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun bc hbc ↦ ?_
    rw [Finset.mem_antidiagonal] at hbc
    have hc : ∀ i, bc.2 i < s i := fun i ↦ by
      have hle : bc.2 i ≤ a.1 i := by
        rw [← hbc]
        exact Nat.le_add_left _ _
      exact lt_of_le_of_lt hle (a.2 i)
    have hx0 : AddMonoidAlgebra.coeff x bc.2 = 0 := by
      rw [← polyTruncProj_apply (s := s) x ⟨bc.2, hc⟩, hx, Finsupp.zero_apply]
    rw [hx0, mul_zero]

/-- Canonical `R`-linear equivalence between `GenZeonAlgebra R s` and `TruncExp s →₀ R` when
`∀ i, 0 < s i`. -/
def truncRepr (R' : Type*) [CommRing R'] {ι' : Type*} {s' : ι' → ℕ} (_hs : ∀ i, 0 < s' i) :
    GenZeonAlgebra R' s' ≃ₗ[R'] (TruncExp s' →₀ R') := by
  let J : Ideal (MvPolynomial ι' R') :=
    Ideal.span (Set.range fun i : ι' ↦ (MvPolynomial.X i : MvPolynomial ι' R') ^ s' i)
  let toTrunc : GenZeonAlgebra R' s' →ₗ[R'] (TruncExp s' →₀ R') :=
    (Submodule.liftQ (J.restrictScalars R') (polyTruncProj R' s') fun p hp ↦
      polyTruncProj_eq_zero_of_mem_span hp) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R' J).symm.toLinearMap
  let fromTrunc : (TruncExp s' →₀ R') →ₗ[R'] GenZeonAlgebra R' s' :=
    Finsupp.linearCombination R' fun a : TruncExp s' ↦ monomial R' s' a.1
  refine LinearEquiv.ofLinearMap toTrunc fromTrunc ?_ ?_
  · refine Finsupp.lhom_ext' fun a ↦ LinearMap.ext fun r ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_coe, id_eq, fromTrunc,
      Finsupp.linearCombination_single, map_smul]
    have hto : toTrunc (monomial R' s' a.1) = polyTruncProj R' s' (MvPolynomial.monomial a.1 1) :=
      rfl
    rw [hto, polyTruncProj_monomial]
    classical
    simp [a.2]
  · refine LinearMap.ext fun z ↦ Quotient.inductionOn' z fun p ↦ ?_
    induction p using MvPolynomial.induction_on' with
    | monomial a r =>
      have hmk : Ideal.Quotient.mk J (MvPolynomial.monomial a r) =
          r • monomial R' s' a := by
        rw [monomial_def, ← Ideal.Quotient.mkₐ_eq_mk R' J, ← map_smul, MvPolynomial.smul_monomial,
          smul_eq_mul, mul_one]
      have hto : toTrunc (Ideal.Quotient.mk J (MvPolynomial.monomial a r)) =
          polyTruncProj R' s' (MvPolynomial.monomial a r) := rfl
      change fromTrunc (toTrunc (Ideal.Quotient.mk J (MvPolynomial.monomial a r))) =
        Ideal.Quotient.mk J (MvPolynomial.monomial a r)
      rw [hto, hmk, polyTruncProj_monomial]
      classical
      by_cases ha : ∀ j, a j < s' j
      · simp [ha, fromTrunc]
      · simp only [ha, ↓reduceDIte, map_zero]
        push Not at ha
        rw [monomial_eq_zero_of_exists_le ha, smul_zero]
    | add q₁ q₂ ih₁ ih₂ =>
      change fromTrunc (toTrunc (Ideal.Quotient.mk J (q₁ + q₂))) =
        Ideal.Quotient.mk J (q₁ + q₂)
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂

/-- The truncated monomial `R`-module basis of `GenZeonAlgebra R s` when `∀ i, 0 < s i`. -/
def basis (R' : Type*) [CommRing R'] {ι' : Type*} {s' : ι' → ℕ}
    (hs : ∀ i, 0 < s' i) :
    Module.Basis (TruncExp s') R' (GenZeonAlgebra R' s') :=
  Module.Basis.ofRepr (truncRepr R' hs)

@[simp]
theorem basis_apply (hs : ∀ i, 0 < s i) (a : TruncExp s) :
    basis R hs a = monomial R s a.1 := by
  simp [basis, truncRepr]

@[simp]
theorem basis_repr_monomial (hs : ∀ i, 0 < s i) (a : TruncExp s) :
    (basis R hs).repr (monomial R s a.1) = Finsupp.single a 1 := by
  rw [← basis_apply hs a, Module.Basis.repr_self]

/-- Universal property of `GenZeonAlgebra R s`: `R`-algebra homomorphisms into a commutative
`R`-algebra `A` correspond bijectively to families `f : ι → A` satisfying `∀ i, f i ^ s i = 0`. -/
def lift (R' : Type*) {ι' A : Type*} [CommRing R'] [CommRing A] [Algebra R' A]
    (s' : ι' → ℕ) :
    {f : ι' → A // ∀ i, f i ^ s' i = 0} ≃ (GenZeonAlgebra R' s' →ₐ[R'] A) where
  toFun f :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval f.1) fun p hp ↦ by
      have hle :
          Ideal.span (Set.range fun i : ι' ↦ (MvPolynomial.X i : MvPolynomial ι' R') ^ s' i) ≤
            RingHom.ker (MvPolynomial.aeval (R := R') f.1).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        simp [f.2 i]
      exact hle hp
  invFun φ := ⟨fun i ↦ φ (gen R' s' i), fun i ↦ by rw [← map_pow, gen_pow_self, map_zero]⟩
  left_inv f := by
    ext i
    let J : Ideal (MvPolynomial ι' R') :=
      Ideal.span (Set.range fun j : ι' ↦ (MvPolynomial.X j : MvPolynomial ι' R') ^ s' j)
    have hJ : ∀ p ∈ J, (MvPolynomial.aeval f.1) p = 0 := fun p hp ↦ by
      have hle : J ≤ RingHom.ker (MvPolynomial.aeval (R := R') f.1).toRingHom := by
        rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, RingHom.mem_ker]; simp [f.2 j]
      exact hle hp
    have hmk := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J (MvPolynomial.aeval f.1) hJ)
      (MvPolynomial.X i)
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X] at hmk
    dsimp only
    rw [gen_def, ← Ideal.Quotient.mkₐ_eq_mk R' J]
    exact hmk
  right_inv φ := by
    let J : Ideal (MvPolynomial ι' R') :=
      Ideal.span (Set.range fun j : ι' ↦ (MvPolynomial.X j : MvPolynomial ι' R') ^ s' j)
    have hJ : ∀ p ∈ J, (MvPolynomial.aeval fun j ↦ φ (gen R' s' j)) p = 0 := fun p hp ↦ by
      let ev := MvPolynomial.aeval (R := R') fun j ↦ φ (gen R' s' j)
      have hle : J ≤ RingHom.ker ev.toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        change ev (MvPolynomial.X j ^ s' j) = 0
        rw [map_pow, MvPolynomial.aeval_X, ← map_pow, gen_pow_self, map_zero]
      exact hle hp
    refine Ideal.Quotient.algHom_ext R' (MvPolynomial.algHom_ext fun i ↦ ?_)
    have hmk := DFunLike.congr_fun
      (Ideal.Quotient.liftₐ_comp J (MvPolynomial.aeval fun j ↦ φ (gen R' s' j)) hJ)
      (MvPolynomial.X i)
    simpa [gen_def] using hmk

@[simp]
theorem lift_symm_apply {A : Type*} [CommRing A] [Algebra R A]
    (φ : GenZeonAlgebra R s →ₐ[R] A) (i : ι) :
    ((lift R s).symm φ).1 i = φ (gen R s i) := by rfl

@[simp]
theorem lift_gen {A : Type*} [CommRing A] [Algebra R A]
    (f : {f : ι → A // ∀ i, f i ^ s i = 0}) (i : ι) :
    lift R s f (gen R s i) = f.1 i := by
  change ((lift R s).symm (lift R s f)).1 i = f.1 i
  rw [Equiv.symm_apply_apply]

/-- Constant signature `2` recovers the ordinary zeon algebra `ZeonAlgebra R ι`. -/
def zeonAlgEquiv (R' : Type*) (ι' : Type*) [CommRing R'] :
    GenZeonAlgebra R' (fun _ : ι' ↦ 2) ≃ₐ[R'] ZeonAlgebra R' ι' :=
  ZeonAlgebra.mvPolynomialQuotientAlgEquiv R' ι'

@[simp]
theorem zeonAlgEquiv_gen (i : ι) :
    zeonAlgEquiv R ι (gen R (fun _ : ι ↦ 2) i) = ZeonAlgebra.gen R i :=
  ZeonAlgebra.mvPolynomialQuotientAlgEquiv_mk_X i

@[simp]
theorem zeonAlgEquiv_symm_gen (i : ι) :
    (zeonAlgEquiv R ι).symm (ZeonAlgebra.gen R i) = gen R (fun _ : ι ↦ 2) i :=
  ZeonAlgebra.mvPolynomialQuotientAlgEquiv_symm_gen i

/-- Generators of `GenZeonAlgebra R s` commute pairwise. -/
theorem gen_mul_comm (i j : ι) : gen R s i * gen R s j = gen R s j * gen R s i :=
  mul_comm _ _

/-- Over a nontrivial commutative ring with `∀ i, 0 < s i`, a generator power `gen R s i ^ k`
vanishes if and only if `s i ≤ k`. -/
theorem gen_pow_eq_zero_iff [Nontrivial R] (hs : ∀ i, 0 < s i) (i : ι) (k : ℕ) :
    gen R s i ^ k = 0 ↔ s i ≤ k := by
  constructor
  · intro hk0
    by_contra hnot
    have hlt : k < s i := Nat.lt_of_not_ge hnot
    have ha : ∀ j : ι, (Finsupp.single i k) j < s j := fun j ↦ by
      classical
      by_cases hj : j = i
      · subst hj; simpa using hlt
      · rw [Finsupp.single_eq_of_ne hj]
        exact hs j
    have hne : basis R hs ⟨Finsupp.single i k, ha⟩ ≠ 0 := fun hzero ↦ by
      have hc := congrArg (fun z ↦ (basis R hs).repr z ⟨Finsupp.single i k, ha⟩) hzero
      rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at hc
      exact one_ne_zero hc
    rw [basis_apply hs, monomial_single] at hne
    exact hne hk0
  · intro hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add, gen_pow_self, zero_mul]

/-- Over a nontrivial commutative ring with `∀ i, 2 ≤ s i`, a product of two generators vanishes
if and only if they are the same generator of signature `2`. -/
theorem gen_mul_gen_eq_zero_iff [Nontrivial R] (hs : ∀ i, 2 ≤ s i) (i j : ι) :
    gen R s i * gen R s j = 0 ↔ i = j ∧ s i = 2 := by
  have hs0 : ∀ l, 0 < s l := fun l ↦ lt_of_lt_of_le zero_lt_two (hs l)
  constructor
  · intro hmul0
    by_contra hnot
    let a : ι →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
    have ha : ∀ l : ι, a l < s l := fun l ↦ by
      classical
      simp only [a, Finsupp.coe_add, Pi.add_apply]
      by_cases hij : i = j
      · subst hij
        have hne2 : s i ≠ 2 := fun h2 ↦ hnot ⟨rfl, h2⟩
        have hsi : 3 ≤ s i := by
          have := hs i
          omega
        by_cases hli : l = i
        · subst hli
          simp only [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hli, zero_add]
          exact hs0 l
      · by_cases hli : l = i
        · subst hli
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, add_zero]
          exact lt_of_lt_of_le one_lt_two (hs l)
        · by_cases hlj : l = j
          · subst hlj
            rw [Finsupp.single_eq_of_ne hli, Finsupp.single_eq_same, zero_add]
            exact lt_of_lt_of_le one_lt_two (hs l)
          · rw [Finsupp.single_eq_of_ne hli, Finsupp.single_eq_of_ne hlj, zero_add]
            exact hs0 l
    have hne : basis R hs0 ⟨a, ha⟩ ≠ 0 := fun hzero ↦ by
      have hc := congrArg (fun z ↦ (basis R hs0).repr z ⟨a, ha⟩) hzero
      rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at hc
      exact one_ne_zero hc
    rw [basis_apply hs0] at hne
    change monomial R s (Finsupp.single i 1 + Finsupp.single j 1) ≠ 0 at hne
    rw [monomial_add, monomial_single_one, monomial_single_one] at hne
    exact hne hmul0
  · rintro ⟨rfl, hsi⟩
    rw [← sq, ← hsi, gen_pow_self]

end Core

section SharpnessAndExamples

universe u

/-- When `s i = 1` for some index `i`, no ring (even trivial or noncommutative) can contain a
family `ν : ι → A` simultaneously satisfying both generator characterization equivalences
`ν i ^ k = 0 ↔ s i ≤ k` and `ν i * ν j = 0 ↔ i = j ∧ s i = 2`. -/
theorem not_exists_gen_relations_of_eq_one {ι : Type*} {s : ι → ℕ} (h1 : ∃ i, s i = 1) :
    ¬ ∃ (A : Type u) (_ : Ring A) (ν : ι → A),
        (∀ i k, ν i ^ k = 0 ↔ s i ≤ k) ∧
        (∀ i j, ν i * ν j = 0 ↔ i = j ∧ s i = 2) := by
  rintro ⟨A, _, ν, hpow, hmul⟩
  obtain ⟨i, hi⟩ := h1
  have hν0 : ν i = 0 := by
    have hp := (hpow i 1).mpr (by omega)
    simpa using hp
  have hmul0 : ν i * ν i = 0 := by simp [hν0]
  have hs2 : s i = 2 := ((hmul i i).mp hmul0).2
  omega

/-- Concrete calculation $(\nu_2 + 2\nu_1)^2 = \nu_2^2 + 4\nu_1\nu_2$ in
$\mathcal{Z}_{(2, 3, 5)}(\mathbb{R})$. -/
theorem example_235_sq :
    (gen ℝ ![2, 3, 5] 1 + 2 • gen ℝ ![2, 3, 5] 0) ^ 2 =
      gen ℝ ![2, 3, 5] 1 ^ 2 + 4 • (gen ℝ ![2, 3, 5] 0 * gen ℝ ![2, 3, 5] 1) := by
  have h0 : gen ℝ ![2, 3, 5] 0 ^ 2 = 0 := gen_pow_self 0
  calc
    (gen ℝ ![2, 3, 5] 1 + 2 • gen ℝ ![2, 3, 5] 0) ^ 2
        = gen ℝ ![2, 3, 5] 1 ^ 2 + 4 • (gen ℝ ![2, 3, 5] 0 * gen ℝ ![2, 3, 5] 1) +
            4 • gen ℝ ![2, 3, 5] 0 ^ 2 := by
          simp only [nsmul_eq_mul]
          ring
    _ = gen ℝ ![2, 3, 5] 1 ^ 2 + 4 • (gen ℝ ![2, 3, 5] 0 * gen ℝ ![2, 3, 5] 1) := by
          rw [h0, smul_zero, add_zero]

/-- Concrete calculation $(1 - \nu_1 + \nu_3^2)\nu_3^3 = \nu_3^3 - \nu_1\nu_3^3$ in
$\mathcal{Z}_{(2, 3, 5)}(\mathbb{R})$. -/
theorem example_235_mul :
    (1 - gen ℝ ![2, 3, 5] 0 + gen ℝ ![2, 3, 5] 2 ^ 2) * gen ℝ ![2, 3, 5] 2 ^ 3 =
      gen ℝ ![2, 3, 5] 2 ^ 3 - gen ℝ ![2, 3, 5] 0 * gen ℝ ![2, 3, 5] 2 ^ 3 := by
  have h2 : gen ℝ ![2, 3, 5] 2 ^ 5 = 0 := gen_pow_self 2
  calc
    (1 - gen ℝ ![2, 3, 5] 0 + gen ℝ ![2, 3, 5] 2 ^ 2) * gen ℝ ![2, 3, 5] 2 ^ 3
        = gen ℝ ![2, 3, 5] 2 ^ 3 - gen ℝ ![2, 3, 5] 0 * gen ℝ ![2, 3, 5] 2 ^ 3 +
            gen ℝ ![2, 3, 5] 2 ^ 5 := by ring
    _ = gen ℝ ![2, 3, 5] 2 ^ 3 - gen ℝ ![2, 3, 5] 0 * gen ℝ ![2, 3, 5] 2 ^ 3 := by
          rw [h2, add_zero]

end SharpnessAndExamples

end GenZeonAlgebra

end PaperLib
