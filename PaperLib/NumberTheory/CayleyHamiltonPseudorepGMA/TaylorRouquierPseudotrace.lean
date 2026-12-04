module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.PolynomialDetLaw
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.SymmTrace
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Taylor–Rouquier Pseudotraces and Equivalence with Determinant Laws

This file develops degree-`d` Taylor–Rouquier pseudotraces `TaylorRouquierPseudotrace A R d`,
establishes the characteristic-free forward map from degree-`d` determinant laws to degree-`d`
Taylor–Rouquier pseudotraces via polarized exterior traces, and proves the equivalence between
`DeterminantLaw A R d` and `TaylorRouquierPseudotrace A R d` whenever `d!` is a unit in `A`.

## Main Definitions

* `PolynomialLaw.TaylorRouquierPseudotrace A R d`: a central `A`-linear map `T : R →ₗ[A] A`
  with `T(1) = d` and `S_{d+1}(T) = 0`.
* `PolynomialLaw.TaylorRouquierPseudotrace.baseChange`: base change of a Taylor–Rouquier
  pseudotrace along any commutative `A`-algebra `S`.
* `PolynomialLaw.DeterminantLaw.polarizedExtTrace`: the multilinear coefficient of
  `∏ i, X_i` in `D(1 + ∑ i, X_i ⊗ x_i)`.
* `PolynomialLaw.DeterminantLaw.toPseudotrace`: the characteristic-free forward map
  `DeterminantLaw A R d → TaylorRouquierPseudotrace A R d`.
* `PolynomialLaw.TaylorRouquierPseudotrace.toDeterminantLaw` and
  `PolynomialLaw.DeterminantLaw.pseudotraceEquiv`: the inverse construction and equivalence
  `DeterminantLaw A R d ≃ TaylorRouquierPseudotrace A R d` when `IsUnit (d.factorial : A)`.

## Main Results

* `PolynomialLaw.DeterminantLaw.polarizedExtTrace_succ`: the characteristic-free recursion for
  polarized exterior traces.
* `PolynomialLaw.DeterminantLaw.symmTrace_trace_eq_polarizedExtTrace`: characteristic-free
  identification `S_m(D.trace)(x) = polarizedExtTrace D m x` for all `m : ℕ`.
* `PolynomialLaw.TaylorRouquierPseudotrace.descFactorial_mul_symmTrace_eq`: the
  characteristic-free Rouquier–Chenevier identity implying multiplicativity of `D_T`.
* `PolynomialLaw.DeterminantLaw.pseudotraceEquiv`: canonical equivalence between degree-`d`
  determinant laws and Taylor–Rouquier pseudotraces when `d!` is invertible in `A`.
* `PolynomialLaw.exists_nontrivial_taylorRouquierPseudotrace_fin_two_rat`: concrete
  non-vacuity witness on `M_2(ℚ)`.
-/

open scoped TensorProduct Polynomial
open Polynomial TensorProduct

namespace PolynomialLaw

public noncomputable section

universe u v w

/-! ### Taylor–Rouquier Pseudotraces -/

/-- A degree-`d` Taylor–Rouquier pseudotrace (pseudocharacter) on an `A`-algebra `R`:
an `A`-linear map `T : R →ₗ[A] A` satisfying `T(1) = d`, `T(xy) = T(yx)`, and
`S_{d+1}(T) = 0`. -/
@[ext]
structure TaylorRouquierPseudotrace (A : Type u) [CommRing A] (R : Type v) [Ring R] [Algebra A R]
    (d : ℕ) where
  /-- The underlying `A`-linear trace map `R →ₗ[A] A`. -/
  toLinearMap : R →ₗ[A] A
  /-- Normalization on the unit element: `T(1) = d`. -/
  map_one : toLinearMap 1 = (d : A)
  /-- Centrality: `T(x * y) = T(y * x)`. -/
  map_mul_comm : ∀ x y : R, toLinearMap (x * y) = toLinearMap (y * x)
  /-- Vanishing of the `(d + 1)`-st Taylor–Rouquier symmetric multilinear trace. -/
  symmTrace_succ_eq_zero : ∀ x : Fin (d + 1) → R, symmTrace toLinearMap (d + 1) x = 0

namespace TaylorRouquierPseudotrace

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {d : ℕ}

instance : FunLike (TaylorRouquierPseudotrace A R d) R A where
  coe T := T.toLinearMap
  coe_injective T₁ T₂ h := by ext r; exact congrFun h r

@[simp]
theorem coe_toLinearMap (T : TaylorRouquierPseudotrace A R d) :
    ⇑T.toLinearMap = T := by rfl

@[simp]
theorem apply_zero (T : TaylorRouquierPseudotrace A R d) : T 0 = 0 :=
  T.toLinearMap.map_zero

@[simp]
theorem apply_add (T : TaylorRouquierPseudotrace A R d) (x y : R) : T (x + y) = T x + T y :=
  T.toLinearMap.map_add x y

@[simp]
theorem apply_smul (T : TaylorRouquierPseudotrace A R d) (a : A) (x : R) :
    T (a • x) = a * T x := by
  change T.toLinearMap (a • x) = a * T.toLinearMap x
  rw [map_smul, smul_eq_mul]

private lemma multilinear_eq_zero_of_one_tmul {S : Type w} [CommRing S] [Algebra A S]
    {n : ℕ} (M : (Fin n → S ⊗[A] R) →ₘₗ[S] S)
    (h : ∀ r : Fin n → R, M (fun i ↦ (1 : S) ⊗ₜ[A] r i) = 0) :
    ∀ x : Fin n → S ⊗[A] R, M x = 0 := by
  have haux : ∀ k : ℕ, k ≤ n →
      ∀ x : Fin n → S ⊗[A] R,
        (∀ i : Fin n, k ≤ i.val → ∃ r : R, x i = (1 : S) ⊗ₜ[A] r) → M x = 0 := by
    intro k; induction k with
    | zero =>
      intro _ x hx
      choose r hr using fun i : Fin n ↦ hx i (Nat.zero_le _)
      rw [show x = fun i ↦ (1 : S) ⊗ₜ[A] r i from funext hr]; exact h r
    | succ k ih =>
      intro hkn x hx
      let i₀ : Fin n := ⟨k, Nat.lt_of_succ_le hkn⟩
      have hupdate : ∀ z : S ⊗[A] R, M (Function.update x i₀ z) = 0 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul s r =>
          rw [show s ⊗ₜ[A] r = s • ((1 : S) ⊗ₜ[A] r) by simp [TensorProduct.smul_tmul'],
            M.map_update_smul, ih (Nat.le_of_succ_le hkn)]
          · simp
          · intro i hi
            by_cases hieq : i = i₀
            · subst hieq; exact ⟨r, by simp⟩
            · have hne : i.val ≠ k := fun heq ↦ hieq (Fin.ext heq)
              simpa [Function.update_of_ne hieq] using hx i (by omega)
        | add z₁ z₂ hz₁ hz₂ => rw [M.map_update_add, hz₁, hz₂, add_zero]
      simpa using hupdate (x i₀)
  intro x; exact haux n (le_refl n) x (fun i hi ↦ absurd hi (not_le_of_gt i.isLt))

/-- Base change of a degree-`d` Taylor–Rouquier pseudotrace along a commutative `A`-algebra `S`. -/
def baseChange (S : Type w) [CommRing S] [Algebra A S]
    (T : TaylorRouquierPseudotrace A R d) :
    TaylorRouquierPseudotrace S (S ⊗[A] R) d where
  toLinearMap := baseChangeTrace S T.toLinearMap
  map_one := by
    change baseChangeTrace S T.toLinearMap ((1 : S) ⊗ₜ[A] (1 : R)) = (d : S)
    rw [baseChangeTrace_one_tmul, T.map_one, map_natCast]
  map_mul_comm x y := by
    induction x using TensorProduct.inductionOn with
    | tmul s₁ r₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul s₂ r₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          baseChangeTrace_tmul, baseChangeTrace_tmul, mul_comm s₁ s₂, T.map_mul_comm r₁ r₂]
      | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, add_mul, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, mul_add, map_add, hx₁, hx₂]
  symmTrace_succ_eq_zero x := by
    rw [← symmTraceMultilinearMap_apply]
    refine multilinear_eq_zero_of_one_tmul
      (symmTraceMultilinearMap (baseChangeTrace S T.toLinearMap) (d + 1)) ?_ x
    intro r
    rw [symmTraceMultilinearMap_apply, symmTrace_baseChange, T.symmTrace_succ_eq_zero r, map_zero]

@[simp]
theorem baseChange_toLinearMap (S : Type w) [CommRing S] [Algebra A S]
    (T : TaylorRouquierPseudotrace A R d) :
    (T.baseChange S).toLinearMap = baseChangeTrace S T.toLinearMap := by rfl

@[simp]
theorem baseChange_tmul (S : Type w) [CommRing S] [Algebra A S]
    (T : TaylorRouquierPseudotrace A R d) (s : S) (r : R) :
    T.baseChange S (s ⊗ₜ[A] r) = s * algebraMap A S (T r) :=
  baseChangeTrace_tmul S T.toLinearMap s r

end TaylorRouquierPseudotrace

/-! ### Forward Map `DeterminantLaw.toPseudotrace` (Characteristic-Free) -/

namespace DeterminantLaw

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {d : ℕ}

private def unitMonom (m : ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ 1

@[simp] private lemma unitMonom_apply (m : ℕ) (i : Fin m) : unitMonom m i = 1 := rfl

/-- The `m`-th polarized exterior trace of a determinant law `D`: the coefficient of `∏ i, X_i`
in `D(1 + ∑ i, X_i ⊗ x_i) ∈ A[X_0, ..., X_{m-1}]`. -/
def polarizedExtTrace (D : DeterminantLaw A R d) (m : ℕ) (x : Fin m → R) : A :=
  (D.eval (MvPolynomial (Fin m) A)
    (1 + ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) A) ⊗ₜ[A] x i)).coeff (unitMonom m)

theorem polarizedExtTrace_def (D : DeterminantLaw A R d) (m : ℕ) (x : Fin m → R) :
    D.polarizedExtTrace m x =
      (D.eval (MvPolynomial (Fin m) A)
        (1 + ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) A) ⊗ₜ[A] x i)).coeff
          (Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ 1) := by rfl

@[simp]
theorem polarizedExtTrace_zero (D : DeterminantLaw A R d) (x : Fin 0 → R) :
    D.polarizedExtTrace 0 x = 1 := by
  rw [polarizedExtTrace]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, eval_one]
  rw [show unitMonom 0 = 0 by ext i; exact Fin.elim0 i, MvPolynomial.coeff_one]; simp

private lemma rTensor_one_eq_one {S₁ S₂ : Type*} [CommRing S₁] [Algebra A S₁]
    [CommRing S₂] [Algebra A S₂] (φ : S₁ →ₐ[A] S₂) :
    φ.toLinearMap.rTensor R (1 : S₁ ⊗[A] R) = (1 : S₂ ⊗[A] R) := by
  change φ.toLinearMap.rTensor R ((1 : S₁) ⊗ₜ[A] (1 : R)) = (1 : S₂) ⊗ₜ[A] (1 : R); simp

@[simp]
theorem polarizedExtTrace_one (D : DeterminantLaw A R d) (x : Fin 1 → R) :
    D.polarizedExtTrace 1 x = D.trace (x 0) := by
  let ev : MvPolynomial (Fin 1) A →ₐ[A] Polynomial A :=
    MvPolynomial.aeval fun _ : Fin 1 ↦ Polynomial.X
  let P : MvPolynomial (Fin 1) A :=
    D.eval (MvPolynomial (Fin 1) A)
      (1 + ∑ i : Fin 1, (MvPolynomial.X i : MvPolynomial (Fin 1) A) ⊗ₜ[A] x i)
  have hev_P : ev P = (D.charpolyRev (x 0)).comp (-Polynomial.X) := by
    rw [D.eval_isCompat ev]
    let negX : Polynomial A →ₐ[A] Polynomial A := Polynomial.aeval (-Polynomial.X)
    have h2 := D.eval_isCompat negX ((1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] x 0)
    have hneg : negX (D.charpolyRev (x 0)) = (D.charpolyRev (x 0)).comp (-Polynomial.X) := by
      rw [Polynomial.aeval_def, Polynomial.comp_eq_aeval]; rfl
    rw [← hneg, charpolyRev_def, h2]; congr 1
    simp only [Fin.sum_univ_one, map_add, map_sub, rTensor_one_eq_one, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply]
    have hX1 : ev (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.aeval_X _ 0
    have hX2 : negX Polynomial.X = -Polynomial.X := by simp [negX]
    have h1b : negX (1 : Polynomial A) = 1 := map_one negX
    rw [hX1, hX2, h1b, TensorProduct.neg_tmul, sub_neg_eq_add]; rfl
  have hcoeff : (ev P).coeff 1 = P.coeff (unitMonom 1) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum, show ∀ s : Finset (Fin 1 →₀ ℕ), ∀ f : (Fin 1 →₀ ℕ) → Polynomial A,
      (∑ μ ∈ s, f μ).coeff 1 = ∑ μ ∈ s, (f μ).coeff 1 from
      fun s f ↦ map_sum (Polynomial.lcoeff A 1) f s]
    have hterm : ∀ μ ∈ P.support,
        (ev (MvPolynomial.monomial μ (P.coeff μ))).coeff 1 =
          if μ = unitMonom 1 then P.coeff μ else 0 := by
      intro μ _
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_one, ← Polynomial.C_eq_algebraMap, Polynomial.coeff_C_mul_X_pow]
      have hiff : 1 = μ 0 ↔ μ = unitMonom 1 :=
        ⟨fun h ↦ Finsupp.ext fun i ↦ by rw [Fin.eq_zero i, unitMonom_apply, ← h],
         fun h ↦ by rw [h, unitMonom_apply]⟩
      by_cases h : 1 = μ 0
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mp h) hn)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mpr hp) h)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hm).symm
  rw [polarizedExtTrace, ← hcoeff, hev_P]
  have hneg1 : ∀ Q : Polynomial A, (Q.comp (-Polynomial.X)).coeff 1 = -Q.coeff 1 := by
    intro Q; induction Q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, neg_add]
    | monomial n a =>
      rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial]
      have hpow : (-Polynomial.X : Polynomial A) ^ n =
          Polynomial.C ((-1 : A) ^ n) * Polynomial.X ^ n := by
        rw [neg_eq_neg_one_mul, mul_pow, ← map_one Polynomial.C, ← map_neg, ← map_pow]
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, hpow, ← mul_assoc,
        ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hn : 1 = n
      · subst hn; simp
      · simp [hn]
  rw [hneg1, trace_eq_neg_coeff_charpolyRev_one]

private lemma coeff_aeval_monomial_sum {σ τ : Type*}
    (f : σ → MvPolynomial τ A) (P : MvPolynomial σ A) (ν : τ →₀ ℕ) :
    (MvPolynomial.aeval f P).coeff ν =
      ∑ μ ∈ P.support, P.coeff μ *
        (MvPolynomial.aeval f (MvPolynomial.monomial μ (1 : A))).coeff ν := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [show MvPolynomial.monomial μ (P.coeff μ) =
      MvPolynomial.C (P.coeff μ) * MvPolynomial.monomial μ (1 : A) by
    rw [MvPolynomial.C_mul_monomial, mul_one],
    map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]

private lemma aeval_monomial_one_eq_prod {σ τ : Type*} [Fintype σ]
    (f : σ → MvPolynomial τ A) (μ : σ →₀ ℕ) :
    MvPolynomial.aeval f (MvPolynomial.monomial μ (1 : A)) = ∏ s : σ, (f s) ^ (μ s) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

private lemma coeff_aeval_embedding {σ : Type*} [Finite σ] {n : ℕ}
    (P : MvPolynomial σ A) (g : Fin n ↪ σ) (f : σ → MvPolynomial (Fin n) A)
    (hf_in : ∀ t : Fin n, f (g t) = MvPolynomial.X t)
    (hf_out : ∀ s : σ, (∀ t : Fin n, g t ≠ s) → f s = 0)
    (μ₀ : σ →₀ ℕ) (hμ₀_in : ∀ t : Fin n, μ₀ (g t) = 1)
    (hμ₀_out : ∀ s : σ, (∀ t : Fin n, g t ≠ s) → μ₀ s = 0) :
    (MvPolynomial.aeval f P).coeff (unitMonom n) = P.coeff μ₀ := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  rw [coeff_aeval_monomial_sum]
  have hterm : ∀ μ ∈ P.support,
      P.coeff μ * (MvPolynomial.aeval f (MvPolynomial.monomial μ (1 : A))).coeff (unitMonom n) =
        if μ = μ₀ then P.coeff μ else 0 := by
    intro μ _
    rw [aeval_monomial_one_eq_prod]
    by_cases hsupp : ∀ s : σ, (∀ t : Fin n, g t ≠ s) → μ s = 0
    · let ν : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t ↦ μ (g t)
      have hprod : (∏ s : σ, (f s) ^ μ s) = MvPolynomial.monomial ν 1 := by
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image g)),
          Finset.prod_image (fun a _ b _ h ↦ g.injective h),
          MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        · exact Finset.prod_congr rfl fun t _ ↦ by simp [hf_in, ν]
        · intro s _ hs
          rw [hsupp s (fun t ht ↦ hs (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)), pow_zero]
      rw [hprod, MvPolynomial.coeff_monomial]
      have hiff : ν = unitMonom n ↔ μ = μ₀ := by
        constructor
        · intro hν; ext s
          by_cases hs : ∃ t : Fin n, g t = s
          · rcases hs with ⟨t, rfl⟩
            simpa [ν, hμ₀_in t] using congrArg (fun q : Fin n →₀ ℕ ↦ q t) hν
          · push Not at hs; rw [hsupp s hs, hμ₀_out s hs]
        · intro hμ; subst hμ; ext t; simp [ν, hμ₀_in t]
      by_cases hν : ν = unitMonom n
      · simp [hν, hiff.mp hν]
      · simp [hν, show μ ≠ μ₀ from fun h ↦ hν (hiff.mpr h)]
    · push Not at hsupp
      rcases hsupp with ⟨s, hs, hμs⟩
      have h0 : (∏ u : σ, (f u) ^ μ u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hf_out s hs, zero_pow hμs])
      simp [h0, show μ ≠ μ₀ from fun h ↦ hμs (by rw [h, hμ₀_out s hs])]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hm).symm

private lemma coeff_rename_castSucc_mul_last {m : ℕ}
    (Q₁ : MvPolynomial (Fin m) A) (Q₂ : MvPolynomial (Fin 1) A) :
    (MvPolynomial.rename Fin.castSucc Q₁ *
      MvPolynomial.rename (fun _ : Fin 1 ↦ Fin.last m) Q₂).coeff (unitMonom (m + 1)) =
      Q₁.coeff (unitMonom m) * Q₂.coeff (unitMonom 1) := by
  rw [MvPolynomial.coeff_mul]
  let ν₁ : Fin (m + 1) →₀ ℕ := Finsupp.mapDomain Fin.castSucc (unitMonom m)
  let ν₂ : Fin (m + 1) →₀ ℕ := Finsupp.single (Fin.last m) 1
  have hν₁_last : ν₁ (Fin.last m) = 0 :=
    Finsupp.mapDomain_of_notMem_range (f := Fin.castSucc) (unitMonom m) (Fin.last m)
      (fun ⟨i, hi⟩ ↦ Fin.castSucc_ne_last i hi)
  have hν₁_cast : ∀ i : Fin m, ν₁ i.castSucc = 1 := fun i ↦ by
    change Finsupp.mapDomain Fin.castSucc (unitMonom m) (Fin.castSucc i) = 1
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m), unitMonom_apply]
  have hmem : (ν₁, ν₂) ∈ Finset.antidiagonal (unitMonom (m + 1)) :=
    Finset.mem_antidiagonal.mpr (by
      ext j; refine Fin.lastCases (by simp [hν₁_last, ν₂]) (fun i ↦ by
        simp [hν₁_cast i, ν₂, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]) j)
  rw [Finset.sum_eq_single (ν₁, ν₂)]
  · have h1 := MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective m)
      Q₁ (unitMonom m)
    have hν₂ : ν₂ = Finsupp.mapDomain (fun _ : Fin 1 ↦ Fin.last m) (unitMonom 1) := by
      ext j; refine Fin.lastCases ?_ ?_ j
      · dsimp only [ν₂]
        rw [Finsupp.single_eq_same]
        symm
        exact (Finsupp.mapDomain_apply_of_injective (f := fun _ : Fin 1 ↦ Fin.last m)
          (fun a b _ ↦ Subsingleton.elim a b) (unitMonom 1) 0).trans (unitMonom_apply 1 0)
      · intro i; rw [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]; symm
        exact Finsupp.mapDomain_of_notMem_range (f := fun _ : Fin 1 ↦ Fin.last m) (unitMonom 1)
          i.castSucc (fun ⟨_, h⟩ ↦ (Fin.castSucc_ne_last i).symm h)
    rw [h1, hν₂, MvPolynomial.coeff_rename_mapDomain (fun _ : Fin 1 ↦ Fin.last m)
      (fun a b _ ↦ Subsingleton.elim a b) Q₂ (unitMonom 1)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha_last : a (Fin.last m) = 0
    · by_cases hb_cast : ∀ i : Fin m, b i.castSucc = 0
      · exfalso; apply hne
        refine Prod.ext (by
          ext j; refine Fin.lastCases (by rw [ha_last, hν₁_last]) (fun i ↦ by
            have htot := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f i.castSucc) hab
            simp only [Finsupp.add_apply, hb_cast i, add_zero, unitMonom_apply] at htot
            rw [htot, hν₁_cast i]) j) (by
          ext j; refine Fin.lastCases (by
            have htot := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f (Fin.last m)) hab
            simp only [Finsupp.add_apply, ha_last, zero_add, unitMonom_apply] at htot
            simp [ν₂, htot]) (fun i ↦ by simp [ν₂, hb_cast i, Fin.castSucc_ne_last i]) j)
      · push Not at hb_cast; rcases hb_cast with ⟨i, hi⟩
        have hz : (MvPolynomial.rename (fun _ : Fin 1 ↦ Fin.last m) Q₂).coeff b = 0 := by
          rw [MvPolynomial.coeff_rename_eq_zero]
          intro μ hμ
          have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f i.castSucc) hμ
          rw [Finsupp.mapDomain_of_notMem_range (f := fun _ : Fin 1 ↦ Fin.last m) μ i.castSucc
            (fun ⟨_, h⟩ ↦ (Fin.castSucc_ne_last i).symm h)] at h1
          exact False.elim (hi h1.symm)
        rw [hz, mul_zero]
    · have hz : (MvPolynomial.rename Fin.castSucc Q₁).coeff a = 0 := by
        rw [MvPolynomial.coeff_rename_eq_zero]
        intro μ hμ
        have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f (Fin.last m)) hμ
        rw [Finsupp.mapDomain_of_notMem_range (f := Fin.castSucc) μ (Fin.last m)
          (fun ⟨i, hi⟩ ↦ Fin.castSucc_ne_last i hi)] at h1
        exact False.elim (ha_last h1.symm)
      rw [hz, zero_mul]
  · intro h; exact absurd hmem h

/-- The characteristic-free recursion for `polarizedExtTrace`. -/
theorem polarizedExtTrace_succ (D : DeterminantLaw A R d) (m : ℕ) (x : Fin (m + 1) → R) :
    D.polarizedExtTrace (m + 1) x =
      D.polarizedExtTrace m (x ∘ Fin.castSucc) * D.trace (x (Fin.last m)) -
        ∑ k : Fin m,
          D.polarizedExtTrace m
            (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * x (Fin.last m))) := by
  let ι := Fin (m + 1) ⊕ Fin m
  let S_big := MvPolynomial ι A
  let u : S_big ⊗[A] R :=
    1 + (∑ j : Fin (m + 1), (MvPolynomial.X (Sum.inl j) : S_big) ⊗ₜ[A] x j) +
      ∑ k : Fin m, (MvPolynomial.X (Sum.inr k) : S_big) ⊗ₜ[A] (x k.castSucc * x (Fin.last m))
  let P : S_big := D.eval S_big u
  let f_φ : ι → MvPolynomial (Fin (m + 1)) A :=
    Sum.elim MvPolynomial.X (fun k ↦ MvPolynomial.X k.castSucc * MvPolynomial.X (Fin.last m))
  let φ : S_big →ₐ[A] MvPolynomial (Fin (m + 1)) A := MvPolynomial.aeval f_φ
  have hφ_P :
      φ P =
        MvPolynomial.rename Fin.castSucc
          (D.eval (MvPolynomial (Fin m) A)
            (1 + ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) A) ⊗ₜ[A] x i.castSucc)) *
        MvPolynomial.rename (fun _ : Fin 1 ↦ Fin.last m)
          (D.eval (MvPolynomial (Fin 1) A)
            (1 + ∑ _i : Fin 1,
              (MvPolynomial.X 0 : MvPolynomial (Fin 1) A) ⊗ₜ[A] x (Fin.last m))) := by
    rw [D.eval_isCompat φ u, D.eval_isCompat (MvPolynomial.rename Fin.castSucc),
      D.eval_isCompat (MvPolynomial.rename (fun _ : Fin 1 ↦ Fin.last m)), ← eval_mul]
    congr 1
    rw [Fin.sum_univ_one]
    simp only [u, map_add, map_sum, rTensor_one_eq_one, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, Fin.sum_univ_castSucc]
    have h1 : ∀ j : Fin (m + 1), φ (MvPolynomial.X (Sum.inl j)) = MvPolynomial.X j := fun j ↦
      MvPolynomial.aeval_X f_φ (Sum.inl j)
    have h2 : ∀ k : Fin m, φ (MvPolynomial.X (Sum.inr k)) =
        MvPolynomial.X k.castSucc * MvPolynomial.X (Fin.last m) := fun k ↦
      MvPolynomial.aeval_X f_φ (Sum.inr k)
    simp only [h1, h2, MvPolynomial.rename_X, mul_add, add_mul, one_mul,
      mul_one, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul]
    abel
  have hLHS :
      (φ P).coeff (unitMonom (m + 1)) =
        D.polarizedExtTrace m (x ∘ Fin.castSucc) * D.trace (x (Fin.last m)) := by
    rw [hφ_P, coeff_rename_castSucc_mul_last,
      ← D.polarizedExtTrace_one (fun _ : Fin 1 ↦ x (Fin.last m))]
    simp [polarizedExtTrace]
  let μ₀ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
  let μ_k (k : Fin m) : ι →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Sum.elim
      (Fin.lastCases 0 (fun i ↦ if i = k then 0 else 1))
      (fun i ↦ if i = k then 1 else 0))
  let expMap (μ : ι →₀ ℕ) : Fin (m + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.lastCases
      (μ (Sum.inl (Fin.last m)) + ∑ k : Fin m, μ (Sum.inr k))
      (fun i ↦ μ (Sum.inl i.castSucc) + μ (Sum.inr i)))
  have hφ_mon : ∀ μ : ι →₀ ℕ,
      φ (MvPolynomial.monomial μ (1 : A)) = MvPolynomial.monomial (expMap μ) 1 := by
    intro μ
    rw [aeval_monomial_one_eq_prod, Fintype.prod_sum_type, Fin.prod_univ_castSucc]
    simp only [f_φ, Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rw [show ∀ a b c d : MvPolynomial (Fin (m + 1)) A, a * b * (c * d) = (a * c) * (b * d)
        from fun _ _ _ _ ↦ by ring,
      ← Finset.prod_mul_distrib, ← pow_add, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc]
    simp only [expMap, Finsupp.coe_equivFunOnFinite_symm, Fin.lastCases_last,
      Fin.lastCases_castSucc, pow_add]
  have hexp_iff : ∀ μ : ι →₀ ℕ,
      expMap μ = unitMonom (m + 1) ↔ μ = μ₀ ∨ ∃ k : Fin m, μ = μ_k k := by
    intro μ; constructor
    · intro h
      have hlast : μ (Sum.inl (Fin.last m)) + ∑ k : Fin m, μ (Sum.inr k) = 1 := by
        simpa [expMap] using congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f (Fin.last m)) h
      have hcast : ∀ i : Fin m, μ (Sum.inl i.castSucc) + μ (Sum.inr i) = 1 := fun i ↦ by
        simpa [expMap] using congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f i.castSucc) h
      by_cases h0 : μ (Sum.inl (Fin.last m)) = 1
      · left
        have hinr0 : ∀ k : Fin m, μ (Sum.inr k) = 0 := fun k ↦
          (Finset.sum_eq_zero_iff.mp (show ∑ k : Fin m, μ (Sum.inr k) = 0 by omega)) k
            (Finset.mem_univ k)
        ext s; rcases s with j | k
        · refine Fin.lastCases (by simp [μ₀, h0]) (fun i ↦ by
            have := hcast i; rw [hinr0 i, add_zero] at this; simp [μ₀, this]) j
        · simp [μ₀, hinr0 k]
      · right
        have hsum1 : ∑ k : Fin m, μ (Sum.inr k) = 1 := by omega
        have hex : ∃ k : Fin m, μ (Sum.inr k) ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ k : Fin m, μ (Sum.inr k) = 0 := Finset.sum_eq_zero fun k _ ↦ hall k; omega
        rcases hex with ⟨k, hk⟩
        have hle : μ (Sum.inr k) ≤ 1 :=
          (Finset.single_le_sum (f := fun t : Fin m ↦ μ (Sum.inr t))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans_eq hsum1
        have hother : ∀ i : Fin m, i ≠ k → μ (Sum.inr i) = 0 := fun i hik ↦ by
          have hpair : μ (Sum.inr k) + μ (Sum.inr i) ≤ ∑ t : Fin m, μ (Sum.inr t) := by
            rw [← Finset.sum_pair (f := fun t : Fin m ↦ μ (Sum.inr t)) hik.symm]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          omega
        refine ⟨k, ?_⟩
        ext s; rcases s with j | i
        · refine Fin.lastCases (by simp [μ_k]; omega) (fun i ↦ by
            have hi := hcast i
            by_cases hik : i = k
            · subst hik; simp [μ_k]; omega
            · rw [hother i hik, add_zero] at hi; simp [μ_k, hik, hi]) j
        · by_cases hik : i = k
          · subst hik; simp [μ_k]; omega
          · simp [μ_k, hik, hother i hik]
    · rintro (rfl | ⟨k, rfl⟩)
      · ext j; refine Fin.lastCases ?_ ?_ j <;> simp [expMap, μ₀]
      · ext j; refine Fin.lastCases (by simp [expMap, μ_k])
          (fun i ↦ by by_cases hik : i = k <;> simp [expMap, μ_k, hik]) j
  have hRHS_sum :
      (φ P).coeff (unitMonom (m + 1)) = P.coeff μ₀ + ∑ k : Fin m, P.coeff (μ_k k) := by
    rw [coeff_aeval_monomial_sum f_φ P (unitMonom (m + 1))]
    let Tset : Finset (ι →₀ ℕ) := insert μ₀ (Finset.univ.image μ_k)
    have hrew : ∀ μ ∈ P.support,
        P.coeff μ * (MvPolynomial.aeval f_φ (MvPolynomial.monomial μ (1 : A))).coeff
          (unitMonom (m + 1)) = if μ ∈ Tset then P.coeff μ else 0 := by
      intro μ _
      rw [show MvPolynomial.aeval f_φ (MvPolynomial.monomial μ (1 : A)) =
        φ (MvPolynomial.monomial μ (1 : A)) from rfl, hφ_mon μ, MvPolynomial.coeff_monomial]
      have hmem : expMap μ = unitMonom (m + 1) ↔ μ ∈ Tset := by
        rw [hexp_iff μ]; simp [Tset, eq_comm]
      by_cases h : μ ∈ Tset
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hmem.mpr h) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), mul_one]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hmem.mp hp) h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), mul_zero]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
    have hfilt : ∑ μ ∈ P.support.filter (· ∈ Tset), P.coeff μ = ∑ μ ∈ Tset, P.coeff μ :=
      Finset.sum_subset (fun μ h ↦ (Finset.mem_filter.mp h).2)
        fun μ hμT hnot ↦ MvPolynomial.notMem_support_iff.mp fun hS ↦
          hnot (Finset.mem_filter.mpr ⟨hS, hμT⟩)
    rw [hfilt, Finset.sum_insert (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro k hk
      have := congrArg (fun f : ι →₀ ℕ ↦ f (Sum.inl (Fin.last m))) hk
      simp [μ₀, μ_k] at this)]
    congr 1
    rw [Finset.sum_image]
    intro k₁ _ k₂ _ hk
    have := congrArg (fun f : ι →₀ ℕ ↦ f (Sum.inr k₁)) hk
    by_contra hne; simp [μ_k, hne] at this
  have hcoeff_μ₀ : P.coeff μ₀ = D.polarizedExtTrace (m + 1) x := by
    let f₀ : ι → MvPolynomial (Fin (m + 1)) A := Sum.elim MvPolynomial.X (fun _ ↦ 0)
    have h1 := coeff_aeval_embedding P ⟨Sum.inl, Sum.inl_injective⟩ f₀
      (fun _ ↦ rfl)
      (fun s hs ↦ by
        rcases s with j | k
        · exact absurd rfl (hs j)
        · rfl)
      μ₀ (fun _ ↦ by simp [μ₀])
      (fun s hs ↦ by
        rcases s with j | k
        · exact absurd rfl (hs j)
        · simp [μ₀])
    rw [← h1, polarizedExtTrace, D.eval_isCompat (MvPolynomial.aeval f₀) u]
    congr 2
    simp only [u, map_add, map_sum, rTensor_one_eq_one, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, MvPolynomial.aeval_X, f₀, Sum.elim_inl, Sum.elim_inr,
      TensorProduct.zero_tmul, Finset.sum_const_zero, add_zero]
  have hcoeff_μk : ∀ k : Fin m,
      P.coeff (μ_k k) =
        D.polarizedExtTrace m
          (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * x (Fin.last m))) := by
    intro k
    let gk : Fin m ↪ ι :=
      ⟨fun i ↦ if i = k then Sum.inr k else Sum.inl i.castSucc, fun i₁ i₂ h ↦ by
        by_cases h1 : i₁ = k <;> by_cases h2 : i₂ = k
        · rw [h1, h2]
        · simp [h1, h2] at h
        · simp [h1, h2] at h
        · simp only [h1, h2, ↓reduceIte] at h
          exact Fin.castSucc_injective m (Sum.inl.inj h)⟩
    let fk : ι → MvPolynomial (Fin m) A :=
      Sum.elim (Fin.lastCases 0 (fun i ↦ if i = k then 0 else MvPolynomial.X i))
        (fun i ↦ if i = k then MvPolynomial.X k else 0)
    have hgk_eq : gk k = Sum.inr k := by
      change (if k = k then Sum.inr k else Sum.inl k.castSucc) = Sum.inr k; simp
    have hgk_ne : ∀ i : Fin m, i ≠ k → gk i = Sum.inl i.castSucc := fun i hi ↦ by
      change (if i = k then Sum.inr k else Sum.inl i.castSucc) = Sum.inl i.castSucc; simp [hi]
    have h1 := coeff_aeval_embedding P gk fk
      (fun t ↦ by
        by_cases ht : t = k
        · subst ht; rw [hgk_eq]; simp [fk]
        · rw [hgk_ne t ht]; simp [fk, ht])
      (fun s hs ↦ by
        rcases s with j | i
        · revert hs
          refine Fin.lastCases (fun _ ↦ by simp [fk]) (fun i hs ↦ ?_) j
          by_cases hi : i = k
          · simp [fk, hi]
          · exact absurd (hgk_ne i hi) (hs i)
        · by_cases hi : i = k
          · subst hi; exact absurd hgk_eq (hs i)
          · simp [fk, hi])
      (μ_k k)
      (fun t ↦ by
        by_cases ht : t = k
        · subst ht; rw [hgk_eq]; simp [μ_k]
        · rw [hgk_ne t ht]; simp [μ_k, ht])
      (fun s hs ↦ by
        rcases s with j | i
        · revert hs
          refine Fin.lastCases (fun _ ↦ by simp [μ_k]) (fun i hs ↦ ?_) j
          by_cases hi : i = k
          · simp [μ_k, hi]
          · exact absurd (hgk_ne i hi) (hs i)
        · by_cases hi : i = k
          · subst hi; exact absurd hgk_eq (hs i)
          · simp [μ_k, hi])
    rw [← h1, polarizedExtTrace, D.eval_isCompat (MvPolynomial.aeval fk) u]
    congr 2
    simp only [u, map_add, map_sum, rTensor_one_eq_one, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, MvPolynomial.aeval_X, Fin.sum_univ_castSucc, fk, Sum.elim_inl,
      Sum.elim_inr, Fin.lastCases_last, Fin.lastCases_castSucc, TensorProduct.zero_tmul, add_zero]
    rw [add_assoc]; congr 1
    have hsum_inr :
        ∑ i : Fin m, (if i = k then (MvPolynomial.X k : MvPolynomial (Fin m) A) else 0) ⊗ₜ[A]
            (x i.castSucc * x (Fin.last m)) =
          (MvPolynomial.X k : MvPolynomial (Fin m) A) ⊗ₜ[A] (x k.castSucc * x (Fin.last m)) := by
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp
    rw [hsum_inr, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase (f := fun i : Fin m ↦
        (MvPolynomial.X i : MvPolynomial (Fin m) A) ⊗ₜ[A] _) _ (Finset.mem_univ k)]
    simp only [↓reduceIte, TensorProduct.zero_tmul, zero_add, Function.update_self]
    congr 1
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  have hcomb :
      D.polarizedExtTrace m (x ∘ Fin.castSucc) * D.trace (x (Fin.last m)) =
        D.polarizedExtTrace (m + 1) x +
          ∑ k : Fin m, D.polarizedExtTrace m
            (Function.update (x ∘ Fin.castSucc) k (x k.castSucc * x (Fin.last m))) := by
    rw [← hLHS, hRHS_sum, hcoeff_μ₀]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ hcoeff_μk k
  exact eq_sub_of_add_eq hcomb.symm

/-- **Characteristic-free identification**: for every degree-`d` determinant law `D`, every `m : ℕ`,
and every `x : Fin m → R`, `symmTrace D.trace m x = polarizedExtTrace D m x`. -/
theorem symmTrace_trace_eq_polarizedExtTrace (D : DeterminantLaw A R d) (m : ℕ) (x : Fin m → R) :
    symmTrace D.trace m x = D.polarizedExtTrace m x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [symmTrace_succ, polarizedExtTrace_succ, ih (x ∘ Fin.castSucc)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ ih _

/-- For `d < m`, the `m`-th polarized exterior trace of a degree-`d` determinant law vanishes. -/
theorem polarizedExtTrace_eq_zero_of_lt (D : DeterminantLaw A R d) {m : ℕ} (hm : d < m)
    (x : Fin m → R) :
    D.polarizedExtTrace m x = 0 := by
  let g : Option (Fin m) → R := Option.elim' (1 : R) x
  let ev : MvPolynomial (Option (Fin m)) A →ₐ[A] MvPolynomial (Fin m) A :=
    MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) A) MvPolynomial.X)
  let Q : MvPolynomial (Option (Fin m)) A :=
    D.eval (MvPolynomial (Option (Fin m)) A)
      (∑ j : Option (Fin m), (MvPolynomial.X j : MvPolynomial (Option (Fin m)) A) ⊗ₜ[A] g j)
  have hQ_eq : Q =
      (PolynomialLaw.coeff A A g D.toPolynomialLaw).sum fun μ a ↦
        MvPolynomial.monomial μ a := by
    dsimp only [Q]
    rw [eval_def, PolynomialLaw.toFun_sum_X_tmul, map_finsuppSum]
    exact Finsupp.sum_congr fun μ _ ↦ by
      simp [MvPolynomial.monomial_eq, Algebra.smul_def, mul_comm]
  have hev_Q : ev Q =
      D.eval (MvPolynomial (Fin m) A)
        (1 + ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) A) ⊗ₜ[A] x i) := by
    rw [D.eval_isCompat ev]; congr 1
    rw [Fintype.sum_option, map_add, map_sum]; congr 1
    · change (ev (MvPolynomial.X none)) ⊗ₜ[A] (1 : R) = (1 : MvPolynomial (Fin m) A) ⊗ₜ[A] 1
      simp [ev]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [ev, g]
  rw [polarizedExtTrace, ← hev_Q, hQ_eq, Finsupp.sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  have hdeg : ∑ j : Option (Fin m), μ j = d := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hμ) (D.isHomogeneous.coeff_eq_zero g hne)
  let ν : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ μ (some i)
  have hev_mon : ev (MvPolynomial.monomial μ (PolynomialLaw.coeff A A g D.toPolynomialLaw μ)) =
      MvPolynomial.monomial ν (PolynomialLaw.coeff A A g D.toPolynomialLaw μ) := by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_option]
    simp [ν, MvPolynomial.algebraMap_eq]
  rw [hev_mon, MvPolynomial.coeff_monomial]
  have hne : ν ≠ unitMonom m := fun heq ↦ by
    have hsum_ν : ∑ i : Fin m, ν i = m := by simp [heq]
    have hsum_le : ∑ i : Fin m, ν i ≤ ∑ j : Option (Fin m), μ j := by
      rw [Fintype.sum_option]; simp [ν]
    omega
  simp [hne]

/-- Vanishing of `S_{d+1}(D.trace)` for every degree-`d` determinant law `D`,
in every characteristic. -/
theorem symmTrace_trace_succ_eq_zero (D : DeterminantLaw A R d) (x : Fin (d + 1) → R) :
    symmTrace D.trace (d + 1) x = 0 := by
  rw [D.symmTrace_trace_eq_polarizedExtTrace (d + 1) x]
  exact D.polarizedExtTrace_eq_zero_of_lt (Nat.lt_succ_self d) x

/-- The characteristic-free forward map associating a degree-`d` Taylor–Rouquier pseudotrace
to every degree-`d` determinant law. -/
def toPseudotrace (D : DeterminantLaw A R d) : TaylorRouquierPseudotrace A R d where
  toLinearMap := D.trace
  map_one := D.trace_one
  map_mul_comm := D.trace_mul_comm
  symmTrace_succ_eq_zero := D.symmTrace_trace_succ_eq_zero

@[simp]
theorem toPseudotrace_toLinearMap (D : DeterminantLaw A R d) :
    D.toPseudotrace.toLinearMap = D.trace := by rfl

@[simp]
theorem toPseudotrace_apply (D : DeterminantLaw A R d) (r : R) :
    D.toPseudotrace r = D.trace r := by rfl

end DeterminantLaw

/-! ### Backward Map `TaylorRouquierPseudotrace.toDeterminantLaw` and Equivalence -/

namespace TaylorRouquierPseudotrace

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {d : ℕ}

private lemma prod_sub_range_eq_factorial (n : ℕ) :
    (∏ j ∈ Finset.range n, ((n : A) - (j : A))) = (n.factorial : A) := by
  have hnat : ∀ m : ℕ, (∏ j ∈ Finset.range m, (m - j)) = m.factorial := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm, ← ih]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by omega
  rw [← hnat n, Nat.cast_prod]
  exact Finset.prod_congr rfl fun j hj ↦ (Nat.cast_sub (le_of_lt (Finset.mem_range.mp hj))).symm

/-- Evaluation of `symmTrace T k` on `(1, ..., 1)` equals `∏ j < k, (d - j)`. -/
theorem symmTrace_const_one (T : TaylorRouquierPseudotrace A R d) (k : ℕ) :
    symmTrace T.toLinearMap k (fun _ ↦ (1 : R)) =
      ∏ j ∈ Finset.range k, ((d : A) - (j : A)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [symmTrace_succ, Finset.prod_range_succ]
    have hcomp : (fun _ : Fin (k + 1) ↦ (1 : R)) ∘ Fin.castSucc = fun _ : Fin k ↦ (1 : R) := rfl
    have hupd : ∀ j : Fin k,
        Function.update (fun _ : Fin k ↦ (1 : R)) j (1 * 1) = fun _ : Fin k ↦ (1 : R) :=
      fun j ↦ by ext i; by_cases hi : i = j <;> simp [hi]
    simp only [hcomp, hupd, T.map_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ih]
    ring

/-- Evaluation of `symmTrace T d` on `(1, ..., 1)` equals `(d.factorial : A)`. -/
theorem symmTrace_const_one_self (T : TaylorRouquierPseudotrace A R d) :
    symmTrace T.toLinearMap d (fun _ ↦ (1 : R)) = (d.factorial : A) := by
  rw [T.symmTrace_const_one d, prod_sub_range_eq_factorial]

private lemma symmTrace_ones_last (T : TaylorRouquierPseudotrace A R d) (k : ℕ) (r : R) :
    symmTrace T.toLinearMap (k + 1) (Function.update (fun _ : Fin (k + 1) ↦ (1 : R))
        (Fin.last k) r) =
      (∏ j ∈ Finset.range k, ((d : A) - 1 - (j : A))) * T r := by
  induction k with
  | zero => rw [symmTrace_one]; simp
  | succ k ih =>
    rw [symmTrace_succ]
    have hcast :
        (Function.update (fun _ : Fin (k + 2) ↦ (1 : R)) (Fin.last (k + 1)) r) ∘ Fin.castSucc =
          fun _ : Fin (k + 1) ↦ (1 : R) := by ext j; simp [Fin.castSucc_ne_last]
    have hterm : ∀ j : Fin (k + 1),
        symmTrace T.toLinearMap (k + 1)
          (Function.update (fun _ : Fin (k + 1) ↦ (1 : R)) j
            (Function.update (fun _ : Fin (k + 2) ↦ (1 : R)) (Fin.last (k + 1)) r j.castSucc * r)) =
        symmTrace T.toLinearMap (k + 1)
          (Function.update (fun _ : Fin (k + 1) ↦ (1 : R)) (Fin.last k) r) := by
      intro j
      simp only [Function.update_of_ne (Fin.castSucc_ne_last j), one_mul]
      rw [← symmTrace_comp_equiv T.toLinearMap T.map_mul_comm (Equiv.swap j (Fin.last k))]
      congr 1; ext i
      by_cases hi : i = Fin.last k
      · subst hi; simp
      · by_cases hij : i = j
        · subst hij; simp [Equiv.swap_apply_left, hi, Ne.symm hi]
        · simp [Equiv.swap_apply_of_ne_of_ne hij hi, hi, hij]
    rw [hcast, Function.update_self, T.symmTrace_const_one (k + 1),
      Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ih]
    have hshift :
        (∏ j ∈ Finset.range (k + 1), ((d : A) - (j : A))) =
          (d : A) * ∏ j ∈ Finset.range k, ((d : A) - 1 - (j : A)) := by
      rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    rw [hshift, Finset.prod_range_succ]
    change (d : A) * (∏ j ∈ Finset.range k, ((d : A) - 1 - (j : A))) * T r -
        ((k + 1 : ℕ) : A) * ((∏ j ∈ Finset.range k, ((d : A) - 1 - (j : A))) * T r) = _
    push_cast; ring

private def mixedTuple {k : ℕ} (x : R) (y : Fin k → R) : Fin d → R :=
  fun i ↦ if h : i.val < k then x * y ⟨i.val, h⟩ else x

/-- **Characteristic-free Rouquier–Chenevier identity**: for every `0 ≤ k ≤ d`, `x : R`, and
`y : Fin k → R`,
`(d.descFactorial k : A) * S_d(T)(x y_0, ..., x y_{k-1}, x, ..., x) =
  S_k(T)(y) * S_d(T)(x, ..., x)`. -/
theorem descFactorial_mul_symmTrace_eq (T : TaylorRouquierPseudotrace A R d) :
    ∀ {k : ℕ} (_hk : k ≤ d) (x : R) (y : Fin k → R),
      ((Nat.descFactorial d k : ℕ) : A) *
          symmTrace T.toLinearMap d (fun i : Fin d ↦
            if h : i.val < k then x * y ⟨i.val, h⟩ else x) =
        symmTrace T.toLinearMap k y * symmTrace T.toLinearMap d (fun _ ↦ x) := by
  intro k; induction k with
  | zero => intro _ x y; simp
  | succ k ih =>
    intro hk x y
    let y' : Fin k → R := y ∘ Fin.castSucc
    let z : R := y (Fin.last k)
    let v : Fin d → R := mixedTuple x y'
    let w : Fin (d + 1) → R := Fin.lastCases z v
    have hw0 : symmTrace T.toLinearMap (d + 1) w = 0 := T.symmTrace_succ_eq_zero w
    rw [symmTrace_succ, show w ∘ Fin.castSucc = v by ext i; simp [w],
      show w (Fin.last d) = z by simp [w]] at hw0
    let S_lt : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ j.val < k)
    let S_ge : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ ¬ j.val < k)
    have hsplit :
        ∑ j : Fin d, symmTrace T.toLinearMap d (Function.update v j (w j.castSucc * z)) =
        (∑ j ∈ S_lt, symmTrace T.toLinearMap d (Function.update v j (v j * z))) +
        (∑ j ∈ S_ge, symmTrace T.toLinearMap d (Function.update v j (v j * z))) := by
      simp only [show ∀ j : Fin d, w j.castSucc = v j from fun j ↦ by simp [w]]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.val < k) _).symm
    have hpart1 :
        (∑ j ∈ S_lt, symmTrace T.toLinearMap d (Function.update v j (v j * z))) =
        ∑ j : Fin k, symmTrace T.toLinearMap d
          (mixedTuple x (Function.update y' j (y' j * z))) := by
      refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun j hj ↦ ?_)
      have hjlt : j.val < k := (Finset.mem_filter.mp hj).2
      congr 1; ext i
      by_cases hij : i = j
      · subst hij; simp [v, mixedTuple, hjlt, mul_assoc]
      · by_cases hilt : i.val < k
        · have hne : (⟨i.val, hilt⟩ : Fin k) ≠ ⟨j.val, hjlt⟩ :=
            fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
          simp [v, mixedTuple, hij, hilt, hne]
        · simp [v, mixedTuple, hij, hilt]
    have hpart2 :
        (∑ j ∈ S_ge, symmTrace T.toLinearMap d (Function.update v j (v j * z))) =
        ((d - k : ℕ) : A) * symmTrace T.toLinearMap d (mixedTuple x y) := by
      let kFin : Fin d := ⟨k, hk⟩
      have heach : ∀ j ∈ S_ge,
          symmTrace T.toLinearMap d (Function.update v j (v j * z)) =
            symmTrace T.toLinearMap d (mixedTuple x y) := by
        intro j hj
        have hjge : ¬ j.val < k := (Finset.mem_filter.mp hj).2
        rw [show v j = x by simp [v, mixedTuple, hjge],
          ← symmTrace_comp_equiv T.toLinearMap T.map_mul_comm (Equiv.swap j kFin)]
        congr 1; ext i
        by_cases hik : i = kFin
        · subst hik; simp [mixedTuple, kFin, z, Fin.last]
        · by_cases hij : i = j
          · subst hij
            have hne' : i.val ≠ k := fun h ↦ hik (Fin.ext h)
            simp [v, mixedTuple, Equiv.swap_apply_left, show kFin ≠ i from fun h ↦ hik h.symm,
              show ¬ i.val < k + 1 by omega, kFin]
          · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hij hik,
              Function.update_of_ne hij]
            by_cases hilt : i.val < k
            · simp [v, mixedTuple, hilt, Nat.lt_succ_of_lt hilt, y', Fin.castSucc]
            · have hne' : i.val ≠ k := fun h ↦ hik (Fin.ext h)
              simp [v, mixedTuple, hilt, show ¬ i.val < k + 1 by omega]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have h1 : S_lt.card + S_ge.card = d := by
        simpa [S_lt, S_ge] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
            (p := fun j : Fin d ↦ j.val < k)
      have hlt_card : S_lt.card = k := by
        simpa using Finset.card_bij (s := S_lt) (t := (Finset.univ : Finset (Fin k)))
          (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      exact congrArg Nat.cast (by omega)
    rw [hsplit, hpart1, hpart2] at hw0
    have hstep :
        ((d - k : ℕ) : A) * symmTrace T.toLinearMap d (mixedTuple x y) =
        symmTrace T.toLinearMap d v * T.toLinearMap z -
          ∑ j : Fin k, symmTrace T.toLinearMap d
            (mixedTuple x (Function.update y' j (y' j * z))) := by linear_combination -hw0
    have hmul := congrArg (fun a : A ↦ ((Nat.descFactorial d k : ℕ) : A) * a) hstep
    rw [← mul_assoc, ← Nat.cast_mul, mul_comm (Nat.descFactorial d k),
      ← Nat.descFactorial_succ d k, mul_sub, Finset.mul_sum, ← mul_assoc] at hmul
    have hv_ih : ((Nat.descFactorial d k : ℕ) : A) * symmTrace T.toLinearMap d v =
        symmTrace T.toLinearMap k y' * symmTrace T.toLinearMap d (fun _ ↦ x) :=
      ih (Nat.le_of_succ_le hk) x y'
    have hsum_ih :
        ∑ j : Fin k, ((Nat.descFactorial d k : ℕ) : A) *
            symmTrace T.toLinearMap d (mixedTuple x (Function.update y' j (y' j * z))) =
        (∑ j : Fin k, symmTrace T.toLinearMap k (Function.update y' j (y' j * z))) *
          symmTrace T.toLinearMap d (fun _ ↦ x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦
        ih (Nat.le_of_succ_le hk) x (Function.update y' j (y' j * z))
    rw [hv_ih, hsum_ih] at hmul
    change ((Nat.descFactorial d (k + 1) : ℕ) : A) * symmTrace T.toLinearMap d (mixedTuple x y) = _
    rw [hmul, symmTrace_succ T.toLinearMap k y]
    change (symmTrace T.toLinearMap k y' * symmTrace T.toLinearMap d (fun _ ↦ x) * T.toLinearMap z -
        (∑ j : Fin k, symmTrace T.toLinearMap k (Function.update y' j (y' j * z))) *
          symmTrace T.toLinearMap d (fun _ ↦ x)) =
      (symmTrace T.toLinearMap k y' * T.toLinearMap z -
        ∑ j : Fin k, symmTrace T.toLinearMap k (Function.update y' j (y' j * z))) *
        symmTrace T.toLinearMap d (fun _ ↦ x)
    ring

/-- **Characteristic-free multiplicativity relation**:
`d! * S_d(T)(x * y, ..., x * y) = S_d(T)(x, ..., x) * S_d(T)(y, ..., y)`. -/
theorem factorial_mul_symmTrace_mul (T : TaylorRouquierPseudotrace A R d) (x y : R) :
    (d.factorial : A) * symmTrace T.toLinearMap d (fun _ ↦ x * y) =
      symmTrace T.toLinearMap d (fun _ ↦ x) * symmTrace T.toLinearMap d (fun _ ↦ y) := by
  have h := T.descFactorial_mul_symmTrace_eq (le_refl d) x (fun _ : Fin d ↦ y)
  rw [Nat.descFactorial_self, mul_comm (symmTrace T.toLinearMap d (fun _ ↦ y))] at h
  have hfun : (fun i : Fin d ↦ if h : i.val < d then x * y else x) = fun _ : Fin d ↦ x * y := by
    ext i; simp [i.isLt]
  simpa [hfun] using h

private lemma baseChangeTrace_rTensor {S₁ : Type*} [CommRing S₁] [Algebra A S₁]
    {S₂ : Type*} [CommRing S₂] [Algebra A S₂] (T : R →ₗ[A] A) (φ : S₁ →ₐ[A] S₂)
    (z : S₁ ⊗[A] R) :
    baseChangeTrace S₂ T (φ.toLinearMap.rTensor R z) = φ (baseChangeTrace S₁ T z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s r => simp [map_mul]
  | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma symmTrace_baseChange_map {S₁ : Type*} [CommRing S₁] [Algebra A S₁]
    {S₂ : Type*} [CommRing S₂] [Algebra A S₂] (T : R →ₗ[A] A) (φ : S₁ →ₐ[A] S₂)
    (m : ℕ) (z : Fin m → S₁ ⊗[A] R) :
    symmTrace (baseChangeTrace S₂ T) m (fun i ↦ φ.toLinearMap.rTensor R (z i)) =
      φ (symmTrace (baseChangeTrace S₁ T) m z) := by
  let f : (S₁ ⊗[A] R) →+* (S₂ ⊗[A] R) :=
    (Algebra.TensorProduct.map φ (AlgHom.id A R)).toRingHom
  have hf_eq : ∀ w : S₁ ⊗[A] R, f w = φ.toLinearMap.rTensor R w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul s r => simp [f]
    | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have h := symmTrace_map (baseChangeTrace S₁ T) (baseChangeTrace S₂ T) φ.toRingHom f
    (fun w ↦ by rw [hf_eq]; exact baseChangeTrace_rTensor T φ w) m z
  have hcomp : (f ∘ z) = fun i ↦ φ.toLinearMap.rTensor R (z i) := funext fun i ↦ hf_eq (z i)
  rw [← hcomp]; exact h

private def toPolynomialLawAux (T : TaylorRouquierPseudotrace A R d)
    (hd : IsUnit (d.factorial : A)) : R →ₚₗ[A] A where
  toFun' S _ _ x :=
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap A S)
    (algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) *
      symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ x)) ⊗ₜ[A] (1 : A)
  isCompat' {S₁ _ _ S₂ _ _} φ := by
    let _ : CommRing S₁ := RingHom.commSemiringToCommRing (algebraMap A S₁)
    let _ : CommRing S₂ := RingHom.commSemiringToCommRing (algebraMap A S₂)
    ext x
    simp only [Function.comp_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_mul,
      AlgHom.commutes]
    congr 2
    exact (symmTrace_baseChange_map T.toLinearMap φ d (fun _ ↦ x)).symm

private lemma toPolynomialLawAux_toFun' (T : TaylorRouquierPseudotrace A R d)
    (hd : IsUnit (d.factorial : A)) (S : Type u) [inst : CommRing S] [Algebra A S]
    (x : S ⊗[A] R) :
    (T.toPolynomialLawAux hd).toFun' S x =
      (algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) *
        symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ x)) ⊗ₜ[A] (1 : A) := by
  dsimp only [toPolynomialLawAux]
  congr 2
  let inst' : CommRing S := RingHom.commSemiringToCommRing (algebraMap A S)
  have hneg : ∀ s : S, @Neg.neg S inst'.toNeg s = @Neg.neg S inst.toNeg s := fun s ↦ by
    have h1 : s + @Neg.neg S inst'.toNeg s = 0 := @add_neg_cancel S inst'.toAddGroup s
    have h2 : s + @Neg.neg S inst.toNeg s = 0 := @add_neg_cancel S inst.toAddGroup s
    exact add_left_cancel (h1.trans h2.symm)
  have hint : ∀ z : ℤ, @Int.cast S inst'.toIntCast z = @Int.cast S inst.toIntCast z := fun z ↦ by
    cases z with
    | ofNat n =>
      change @Int.cast S inst'.toIntCast (n : ℤ) = @Int.cast S inst.toIntCast (n : ℤ)
      rw [@Int.cast_natCast S inst'.toAddGroupWithOne, @Int.cast_natCast S inst.toAddGroupWithOne]
    | negSucc n =>
      rw [@Int.cast_negSucc S inst'.toAddGroupWithOne, @Int.cast_negSucc S inst.toAddGroupWithOne,
        hneg]
  have hbc : ∀ z : S ⊗[A] R,
      (@baseChangeTrace A _ R _ _ S inst' _ T.toLinearMap) z =
        (@baseChangeTrace A _ R _ _ S inst _ T.toLinearMap) z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s r =>
      rw [@baseChangeTrace_tmul A _ R _ _ S inst' _ T.toLinearMap s r,
        @baseChangeTrace_tmul A _ R _ _ S inst _ T.toLinearMap s r]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]
  rw [@symmTrace_def S inst' (S ⊗[A] R) (@Algebra.TensorProduct.instRing A S R _ inst'.toRing _ _ _)
      _,
    @symmTrace_def S inst (S ⊗[A] R) (@Algebra.TensorProduct.instRing A S R _ inst.toRing _ _ _) _]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  · exact hint (Equiv.Perm.sign σ : ℤ)
  · rw [@cycleTrace_def S inst' (S ⊗[A] R)
        (@Algebra.TensorProduct.instRing A S R _ inst'.toRing _ _ _) _,
      @cycleTrace_def S inst (S ⊗[A] R)
        (@Algebra.TensorProduct.instRing A S R _ inst.toRing _ _ _) _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact hbc _

private lemma toPolynomialLawAux_toFun (T : TaylorRouquierPseudotrace A R d)
    (hd : IsUnit (d.factorial : A)) (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    (T.toPolynomialLawAux hd).toFun S x =
      (algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) *
        symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ x)) ⊗ₜ[A] (1 : A) := by
  obtain ⟨n, ψ, p, rfl⟩ := PolynomialLaw.exists_lift x
  rw [← PolynomialLaw.isCompat_apply (f := T.toPolynomialLawAux hd) ψ p,
    ← PolynomialLaw.toFun'_eq_toFun, T.toPolynomialLawAux_toFun' hd,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_mul, AlgHom.commutes]
  congr 2
  exact (symmTrace_baseChange_map T.toLinearMap ψ d (fun _ ↦ p)).symm

/-- Given `IsUnit (d.factorial : A)`, the degree-`d` determinant law `D_T` reconstructed from a
Taylor–Rouquier pseudotrace `T`, with `D_T(x) = (d!)⁻¹ • S_d(T)(x, ..., x)`. -/
def toDeterminantLaw (T : TaylorRouquierPseudotrace A R d) (hd : IsUnit (d.factorial : A)) :
    DeterminantLaw A R d where
  toPolynomialLaw := T.toPolynomialLawAux hd
  isHomogeneous := by
    rw [PolynomialLaw.isHomogeneousOfDegree_iff]
    intro S _ _ s x
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap A S)
    rw [T.toPolynomialLawAux_toFun' hd S, T.toPolynomialLawAux_toFun' hd S]
    have hsmul : symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ s • x) =
        s ^ d * symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ x) := by
      rw [← symmTraceMultilinearMap_apply, MultilinearMap.map_smul_univ,
        symmTraceMultilinearMap_apply]
      simp [Finset.prod_const, smul_eq_mul]
    rw [hsmul, TensorProduct.smul_tmul', smul_eq_mul]; congr 1; ring
  isMultiplicative :=
    { toFun'_one := fun S _ _ ↦ by
        let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap A S)
        rw [T.toPolynomialLawAux_toFun' hd S]
        change (algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) *
            symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ 1)) ⊗ₜ[A] (1 : A) =
          (1 : S) ⊗ₜ[A] (1 : A)
        rw [(T.baseChange S).symmTrace_const_one_self, ← map_natCast (algebraMap A S), ← map_mul,
          show ((hd.unit⁻¹ : Aˣ) : A) * (d.factorial : A) = 1 by simp, _root_.map_one]
      toFun'_mul := fun {S _ _} x y ↦ by
        let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap A S)
        rw [T.toPolynomialLawAux_toFun' hd S, T.toPolynomialLawAux_toFun' hd S,
          T.toPolynomialLawAux_toFun' hd S, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        congr 1
        have hu : algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) * (d.factorial : S) = 1 := by
          rw [← map_natCast (algebraMap A S), ← map_mul,
            show ((hd.unit⁻¹ : Aˣ) : A) * (d.factorial : A) = 1 by simp, _root_.map_one]
        have hmul := (T.baseChange S).factorial_mul_symmTrace_mul x y
        calc
          algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) *
              symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ x * y)
              = algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) *
                  (algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) * (d.factorial : S)) *
                  symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ x * y) := by rw [hu, mul_one]
          _ = algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) * algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) *
                ((d.factorial : S) *
                  symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ x * y)) := by ring
          _ = algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) * algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) *
                (symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ x) *
                  symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ y)) := by rw [hmul]
          _ = (algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) *
                symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ x)) *
              (algebraMap A S ((hd.unit⁻¹ : Aˣ) : A) *
                symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ y)) := by ring }

/-- Evaluation formula for `T.toDeterminantLaw hd` over any commutative `A`-algebra `S`. -/
theorem eval_toDeterminantLaw (T : TaylorRouquierPseudotrace A R d)
    (hd : IsUnit (d.factorial : A)) (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    (T.toDeterminantLaw hd).eval S x =
      ((hd.unit⁻¹ : Aˣ) : A) • symmTrace (T.baseChange S).toLinearMap d (fun _ ↦ x) := by
  rw [DeterminantLaw.eval_def]
  change TensorProduct.rid A S ((T.toPolynomialLawAux hd).toFun S x) = _
  rw [toPolynomialLawAux_toFun, TensorProduct.rid_tmul, Algebra.smul_def, _root_.map_one, one_mul,
    Algebra.smul_def]

/-- Ground evaluation formula for `T.toDeterminantLaw hd`. -/
theorem ground_toDeterminantLaw (T : TaylorRouquierPseudotrace A R d)
    (hd : IsUnit (d.factorial : A)) (r : R) :
    (T.toDeterminantLaw hd).ground r =
      ((hd.unit⁻¹ : Aˣ) : A) * symmTrace T.toLinearMap d (fun _ ↦ r) := by
  have h := T.eval_toDeterminantLaw hd A ((1 : A) ⊗ₜ[A] r)
  rw [DeterminantLaw.eval_one_tmul, Algebra.algebraMap_self, RingHom.id_apply,
    baseChange_toLinearMap, symmTrace_baseChange, Algebra.algebraMap_self, RingHom.id_apply,
    smul_eq_mul] at h
  exact h

/-- The trace of `T.toDeterminantLaw hd` recovers `T.toLinearMap`. -/
@[simp]
theorem trace_toDeterminantLaw (T : TaylorRouquierPseudotrace A R d)
    (hd : IsUnit (d.factorial : A)) :
    (T.toDeterminantLaw hd).trace = T.toLinearMap := by
  ext r
  rcases d with _ | d'
  · rw [DeterminantLaw.trace_apply,
      (T.toDeterminantLaw hd).extTrace_eq_zero_of_lt r Nat.zero_lt_one]
    symm; simpa using T.symmTrace_succ_eq_zero (fun _ : Fin 1 ↦ r)
  · rw [DeterminantLaw.trace_eq_neg_coeff_charpolyRev_one, DeterminantLaw.charpolyRev_def,
      T.eval_toDeterminantLaw hd (Polynomial A)]
    let P : Polynomial A :=
      symmTrace (T.baseChange (Polynomial A)).toLinearMap (d' + 1)
        (fun _ ↦ (1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r)
    change -((((hd.unit⁻¹ : Aˣ) : A) • P).coeff 1) = T.toLinearMap r
    have hP_expand :
        P = ∑ s : Finset (Fin (d' + 1)),
          Polynomial.C ((-1 : A) ^ s.card *
            symmTrace T.toLinearMap (d' + 1) (fun i ↦ if i ∈ s then r else 1)) *
          Polynomial.X ^ s.card := by
      have hfun : (fun _ : Fin (d' + 1) ↦
            (1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r) =
          (fun _ ↦ (-Polynomial.X) ⊗ₜ[A] r) + (fun _ ↦ (1 : Polynomial A) ⊗ₜ[A] (1 : R)) := by
        ext _; change (1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r =
          (-Polynomial.X) ⊗ₜ[A] r + (1 : Polynomial A) ⊗ₜ[A] (1 : R)
        rw [TensorProduct.neg_tmul, sub_eq_neg_add]
      dsimp only [P]
      rw [← symmTraceMultilinearMap_apply, hfun, MultilinearMap.map_add_univ]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      let c : Fin (d' + 1) → Polynomial A := fun i ↦ if i ∈ s then -Polynomial.X else 1
      let v : Fin (d' + 1) → Polynomial A ⊗[A] R :=
        fun i ↦ (1 : Polynomial A) ⊗ₜ[A] (if i ∈ s then r else 1)
      have harg : s.piecewise (fun _ : Fin (d' + 1) ↦ (-Polynomial.X) ⊗ₜ[A] r)
            (fun _ : Fin (d' + 1) ↦ (1 : Polynomial A) ⊗ₜ[A] (1 : R)) =
          fun i ↦ c i • v i := by
        ext i
        by_cases hi : i ∈ s
        · simp only [Finset.piecewise, hi, ↓reduceIte, c, v, TensorProduct.smul_tmul',
            smul_eq_mul, mul_one]
        · simp only [Finset.piecewise, hi, ↓reduceIte, c, v, TensorProduct.smul_tmul',
            smul_eq_mul, one_mul]
      rw [harg, MultilinearMap.map_smul_univ, symmTraceMultilinearMap_apply,
        baseChange_toLinearMap, symmTrace_baseChange]
      have hprod_c : (∏ i : Fin (d' + 1), c i) =
          Polynomial.C ((-1 : A) ^ s.card) * Polynomial.X ^ s.card := by
        rw [← Finset.prod_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [c, hi]),
          Finset.prod_congr rfl (g := fun _ ↦ (-Polynomial.X : Polynomial A))
            (fun i hi ↦ by simp [c, hi]),
          Finset.prod_const, neg_eq_neg_one_mul, mul_pow, ← _root_.map_one Polynomial.C,
          ← map_neg, ← map_pow]
      simp only [RingHom.id_apply]
      rw [smul_eq_mul, hprod_c, Polynomial.algebraMap_eq, map_mul]; ring
    have hcoeffP : P.coeff 1 = -(((d' + 1).factorial : A) * T.toLinearMap r) := by
      rw [hP_expand, show ∀ f : Finset (Fin (d' + 1)) → Polynomial A,
        (∑ s, f s).coeff 1 = ∑ s, (f s).coeff 1 from fun f ↦ map_sum (Polynomial.lcoeff A 1) f _]
      have hterm : ∀ s : Finset (Fin (d' + 1)),
          (Polynomial.C ((-1 : A) ^ s.card *
              symmTrace T.toLinearMap (d' + 1) (fun i ↦ if i ∈ s then r else 1)) *
            Polynomial.X ^ s.card).coeff 1 =
          if s.card = 1 then -((d'.factorial : A) * T.toLinearMap r) else 0 := by
        intro s
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hs : s.card = 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs.symm h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hs h), hs, pow_one, neg_one_mul]
          rcases Finset.card_eq_one.mp hs with ⟨i₀, rfl⟩
          have hswap : symmTrace T.toLinearMap (d' + 1)
                (fun i ↦ if i ∈ ({i₀} : Finset _) then r else 1) =
              symmTrace T.toLinearMap (d' + 1)
                (Function.update (fun _ : Fin (d' + 1) ↦ (1 : R)) (Fin.last d') r) := by
            rw [← symmTrace_comp_equiv T.toLinearMap T.map_mul_comm (Equiv.swap i₀ (Fin.last d'))]
            congr 1; ext j
            by_cases hj : j = Fin.last d'
            · subst hj; simp
            · by_cases hji : j = i₀
              · subst hji; simp [Equiv.swap_apply_left, hj, Ne.symm hj]
              · simp [Equiv.swap_apply_of_ne_of_ne hji hj, hj, hji]
          rw [hswap, T.symmTrace_ones_last d' r]
          have hfac : (∏ j ∈ Finset.range d', (((d' + 1 : ℕ) : A) - 1 - (j : A))) =
              (d'.factorial : A) := by
            rw [← prod_sub_range_eq_factorial (A := A) d']
            exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
          rw [hfac]; rfl
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hs),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]
      rw [Finset.sum_congr rfl (fun s _ ↦ hterm s), ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun s : Finset (Fin (d' + 1)) ↦ s.card = 1)).card =
          d' + 1 := by
        rw [Finset.card_bij
          (s := Finset.univ.filter (fun s : Finset (Fin (d' + 1)) ↦ s.card = 1))
          (t := (Finset.univ : Finset (Fin (d' + 1))))
          (fun s hs ↦ (Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2).choose)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun s₁ hs₁ s₂ hs₂ h ↦ by
            rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp hs₁).2).choose_spec,
              (Finset.card_eq_one.mp (Finset.mem_filter.mp hs₂).2).choose_spec, h])
          (fun i _ ↦ ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩,
            Finset.singleton_injective
              (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm⟩)]
        simp
      rw [hcard, Nat.factorial_succ, Nat.cast_mul]; ring
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hcoeffP]
    have hu : ((hd.unit⁻¹ : Aˣ) : A) * ((d' + 1).factorial : A) = 1 := by simp
    calc
      -(((hd.unit⁻¹ : Aˣ) : A) * -(((d' + 1).factorial : A) * T.toLinearMap r))
          = (((hd.unit⁻¹ : Aˣ) : A) * ((d' + 1).factorial : A)) * T.toLinearMap r := by ring
      _ = T.toLinearMap r := by rw [hu, one_mul]

end TaylorRouquierPseudotrace

namespace DeterminantLaw

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {d : ℕ}

/-- **Equivalence between determinant laws and Taylor–Rouquier pseudotraces**: whenever `d!` is
invertible in `A`, `DeterminantLaw A R d` is canonically equivalent to
`TaylorRouquierPseudotrace A R d`. -/
def pseudotraceEquiv (hd : IsUnit (d.factorial : A)) :
    DeterminantLaw A R d ≃ TaylorRouquierPseudotrace A R d where
  toFun D := D.toPseudotrace
  invFun T := T.toDeterminantLaw hd
  left_inv D := by
    apply DeterminantLaw.eq_of_trace_eq_of_isUnit_factorial hd
    rw [TaylorRouquierPseudotrace.trace_toDeterminantLaw, toPseudotrace_toLinearMap]
  right_inv T := by
    ext r
    change (T.toDeterminantLaw hd).trace r = T.toLinearMap r
    rw [TaylorRouquierPseudotrace.trace_toDeterminantLaw]

@[simp]
theorem pseudotraceEquiv_apply (hd : IsUnit (d.factorial : A)) (D : DeterminantLaw A R d) :
    pseudotraceEquiv hd D = D.toPseudotrace := by rfl

@[simp]
theorem pseudotraceEquiv_symm_apply (hd : IsUnit (d.factorial : A))
    (T : TaylorRouquierPseudotrace A R d) :
    (pseudotraceEquiv hd).symm T = T.toDeterminantLaw hd := by rfl

end DeterminantLaw

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness: there exists a nontrivial degree-`2` Taylor–Rouquier pseudotrace on
`M_2(ℚ)` whose associated determinant law recovers `Matrix.det` on a concrete matrix. -/
theorem exists_nontrivial_taylorRouquierPseudotrace_fin_two_rat :
    ∃ (T : TaylorRouquierPseudotrace ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2)
      (hd : IsUnit ((2 : ℕ).factorial : ℚ)),
      T !![(2 : ℚ), 3; 5, 7] = 9 ∧
      (T.toDeterminantLaw hd).ground !![(2 : ℚ), 3; 5, 7] = -1 := by
  let D : DeterminantLaw ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 :=
    DeterminantLaw.ofMatrixRep (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ))
  have hd : IsUnit ((2 : ℕ).factorial : ℚ) := by norm_num
  refine ⟨D.toPseudotrace, hd, ?_, ?_⟩
  · rw [DeterminantLaw.toPseudotrace_apply, DeterminantLaw.trace_ofMatrixRep]
    norm_num [Matrix.trace]
  · have hD : D.toPseudotrace.toDeterminantLaw hd = D :=
      (DeterminantLaw.pseudotraceEquiv hd).left_inv D
    rw [hD, DeterminantLaw.ground_ofMatrixRep]
    norm_num [Matrix.det_fin_two]

end

end PolynomialLaw
