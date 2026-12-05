module

public import PaperLib.Combinatorics.DoubleSchubert.SingleSchubert
public import Mathlib.Data.Finsupp.Lex

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Standard Elementary and Complete Homogeneous Monomial Bases

Develops standard elementary monomials (SEMs) $e_a(x) = \prod_i e^{i+1}_{a_i}(x)$ and complete
homogeneous monomials (CHMs) $h_a(x) = \prod_i h^{i+1}_{a_i}(x)$ in $R[x]$ over any commutative
semiring or ring $R$: product-splitting and divided-difference laws, integer coefficient
nonnegativity, `Finsupp.Lex` leading-monomial unitriangularity, the Fomin--Gelfand--Postnikov
free $R$-module basis theorems `chmBasis` and `semBasis`, and the canonical SEM positivity
conjecture `SemPositivityConjecture`.

## Main declarations

* `IsSEMCode`, `SEMCode`, `semPoly`, `chmPoly`, `IsSingleSEM`, `IsSingleCHM`, `map_semPoly`,
  `map_chmPoly`, `adjNatDivDiff_semPoly`, `adjNatDivDiff_chmPoly`.
* `coeff_esymmPrefixPoly`, `coeff_hsymmPrefixPoly`, `coeff_esymmPrefixPoly_nonneg`,
  `coeff_semPoly_nonneg`, `coeff_hsymmPrefixPoly_nonneg`, `coeff_chmPoly_nonneg`, `esymmMinExp`,
  `coeff_esymmPrefixPoly_esymmMinExp`, `esymmMinExp_le_lex_of_coeff_ne_zero`, `semMinExp`,
  `coeff_semPoly_semMinExp`, `semMinExp_le_lex_of_coeff_ne_zero`, `semMinExp_le_succ_add_one`,
  `coeff_hsymmPrefixPoly_single`, `single_le_lex_of_coeff_hsymmPrefixPoly_ne_zero`,
  `coeff_chmPoly_self`, `le_lex_of_coeff_chmPoly_ne_zero`, `chmPoly_ne_zero`, `semPoly_ne_zero`.
* `chmPoly_linearIndependent`, `chmBasis`, `semPoly_mem_staircaseSubmodule`,
  `semPoly_linearIndependent`, `semBasis`, `SemPositivityConjecture`.
-/

@[expose] public section

namespace Combinatorics.DoubleSchubert

section SemChmDefs

/-- Predicate characterizing exponent sequences for standard elementary monomials:
$a_i \le i + 1$ for all $i \in \mathbb{N}_0$. -/
def IsSEMCode (a : ℕ →₀ ℕ) : Prop := ∀ i : ℕ, a i ≤ i + 1

@[simp, grind =] theorem isSEMCode_iff {a : ℕ →₀ ℕ} : IsSEMCode a ↔ ∀ i : ℕ, a i ≤ i + 1 :=
  Iff.rfl

/-- The zero sequence is an SEM code. -/
theorem isSEMCode_zero : IsSEMCode 0 := fun _ ↦ Nat.zero_le _

/-- A singleton sequence `Finsupp.single i d` is an SEM code iff $d \le i + 1$. -/
theorem isSEMCode_single_iff {i d : ℕ} : IsSEMCode (Finsupp.single i d) ↔ d ≤ i + 1 := by
  refine ⟨fun h ↦ by simpa using h i, fun h j ↦ ?_⟩
  by_cases hji : j = i; · subst hji; simpa using h
  · simp [Finsupp.single_eq_of_ne hji]

/-- The subtype of all SEM codes $\{a : \mathbb{N}_0 \to_0 \mathbb{N}_0 \mid \forall i,\,
a_i \le i + 1\}$. -/
abbrev SEMCode : Type := { a : ℕ →₀ ℕ // IsSEMCode a }

section SemiringAPI
variable {R : Type*} [CommSemiring R]

variable (R) in
/-- Standard elementary monomial $e_a(x) = \prod_{i \in \mathrm{supp}(a)} e^{i+1}_{a_i}(x)$. -/
noncomputable def semPoly (a : ℕ →₀ ℕ) : MvPolynomial ℕ R :=
  ∏ i ∈ a.support, esymmPrefixPoly R (i + 1) (a i)

variable (R) in
/-- Complete homogeneous monomial $h_a(x) = \prod_{i \in \mathrm{supp}(a)} h^{i+1}_{a_i}(x)$. -/
noncomputable def chmPoly (a : ℕ →₀ ℕ) : MvPolynomial ℕ R :=
  ∏ i ∈ a.support, hsymmPrefixPoly R (i + 1) (a i)

variable (R) in
/-- Predicate asserting that $f \in R[x]$ equals a single SEM $e_a(x)$ for some SEM code $a$. -/
def IsSingleSEM (f : MvPolynomial ℕ R) : Prop := ∃ a : ℕ →₀ ℕ, IsSEMCode a ∧ f = semPoly R a

variable (R) in
/-- Predicate asserting that $f \in R[x]$ equals a single CHM $h_a(x)$. -/
def IsSingleCHM (f : MvPolynomial ℕ R) : Prop := ∃ a : ℕ →₀ ℕ, f = chmPoly R a

variable (R) in
lemma semPoly_def (a : ℕ →₀ ℕ) :
    semPoly R a = ∏ i ∈ a.support, esymmPrefixPoly R (i + 1) (a i) := rfl

variable (R) in
lemma chmPoly_def (a : ℕ →₀ ℕ) :
    chmPoly R a = ∏ i ∈ a.support, hsymmPrefixPoly R (i + 1) (a i) := rfl

@[simp, grind =] theorem isSingleSEM_iff {f : MvPolynomial ℕ R} :
    IsSingleSEM R f ↔ ∃ a : ℕ →₀ ℕ, IsSEMCode a ∧ f = semPoly R a := Iff.rfl

@[simp, grind =] theorem isSingleCHM_iff {f : MvPolynomial ℕ R} :
    IsSingleCHM R f ↔ ∃ a : ℕ →₀ ℕ, f = chmPoly R a := Iff.rfl

/-- Product formula for `semPoly R a` over any finset containing `a.support`. -/
theorem semPoly_eq_prod_of_support_subset {a : ℕ →₀ ℕ} {s : Finset ℕ} (hs : a.support ⊆ s) :
    semPoly R a = ∏ i ∈ s, esymmPrefixPoly R (i + 1) (a i) :=
  Finset.prod_subset hs fun _ _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, esymmPrefixPoly_zero_right]

/-- Product formula for `chmPoly R a` over any finset containing `a.support`. -/
theorem chmPoly_eq_prod_of_support_subset {a : ℕ →₀ ℕ} {s : Finset ℕ} (hs : a.support ⊆ s) :
    chmPoly R a = ∏ i ∈ s, hsymmPrefixPoly R (i + 1) (a i) :=
  Finset.prod_subset hs fun _ _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, hsymmPrefixPoly_zero_right]

@[simp] theorem semPoly_zero : semPoly R 0 = 1 := by simp [semPoly_def]

@[simp] theorem chmPoly_zero : chmPoly R 0 = 1 := by simp [chmPoly_def]

/-- Singleton SEM: $e_{\delta_i \cdot d}(x) = e^{i+1}_d(x)$. -/
theorem semPoly_single (i d : ℕ) :
    semPoly R (Finsupp.single i d) = esymmPrefixPoly R (i + 1) d := by
  rw [semPoly_eq_prod_of_support_subset (s := {i}) Finsupp.support_single_subset,
    Finset.prod_singleton, Finsupp.single_eq_same]

/-- Singleton CHM: $h_{\delta_i \cdot d}(x) = h^{i+1}_d(x)$. -/
theorem chmPoly_single (i d : ℕ) :
    chmPoly R (Finsupp.single i d) = hsymmPrefixPoly R (i + 1) d := by
  rw [chmPoly_eq_prod_of_support_subset (s := {i}) Finsupp.support_single_subset,
    Finset.prod_singleton, Finsupp.single_eq_same]

private lemma prod_add_of_disjoint (P : ℕ → ℕ → MvPolynomial ℕ R) (h0 : ∀ i, P i 0 = 1)
    {a b : ℕ →₀ ℕ} (h : Disjoint a.support b.support) :
    ∏ i ∈ (a + b).support, P i ((a + b) i) =
      (∏ i ∈ a.support, P i (a i)) * (∏ i ∈ b.support, P i (b i)) := by
  rw [Finset.prod_subset Finsupp.support_add fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, h0], Finset.prod_union h]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
    (Finset.prod_congr rfl fun i hi ↦ ?_)
  · rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi), add_zero]
  · rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp h hi), zero_add]

/-- Multiplicativity of `semPoly` across disjoint supports. -/
theorem semPoly_add_of_disjoint {a b : ℕ →₀ ℕ} (h : Disjoint a.support b.support) :
    semPoly R (a + b) = semPoly R a * semPoly R b :=
  prod_add_of_disjoint (fun i d ↦ esymmPrefixPoly R (i + 1) d)
    (fun i ↦ esymmPrefixPoly_zero_right (i + 1)) h

/-- Multiplicativity of `chmPoly` across disjoint supports. -/
theorem chmPoly_add_of_disjoint {a b : ℕ →₀ ℕ} (h : Disjoint a.support b.support) :
    chmPoly R (a + b) = chmPoly R a * chmPoly R b :=
  prod_add_of_disjoint (fun i d ↦ hsymmPrefixPoly R (i + 1) d)
    (fun i ↦ hsymmPrefixPoly_zero_right (i + 1)) h

/-- Base change of `semPoly` under any semiring homomorphism $\varphi : R \to S$. -/
theorem map_semPoly {S : Type*} [CommSemiring S] (φ : R →+* S) (a : ℕ →₀ ℕ) :
    MvPolynomial.map φ (semPoly R a) = semPoly S a := by
  rw [semPoly_def, semPoly_def, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ map_esymmPrefixPoly φ _ _

/-- Base change of `chmPoly` under any semiring homomorphism $\varphi : R \to S$. -/
theorem map_chmPoly {S : Type*} [CommSemiring S] (φ : R →+* S) (a : ℕ →₀ ℕ) :
    MvPolynomial.map φ (chmPoly R a) = chmPoly S a := by
  rw [chmPoly_def, chmPoly_def, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ map_hsymmPrefixPoly φ _ _

end SemiringAPI

section RingDivDiff
variable {R : Type*} [CommRing R]

private lemma adjNatDivDiff_prefixProd (P : ℕ → ℕ → MvPolynomial ℕ R) (Q : ℕ → MvPolynomial ℕ R)
    (i : ℕ) (h0 : ∀ k, P k 0 = 1)
    (hne : ∀ k d, k ≠ i + 1 → adjNatDivDiff R i (P k d) = 0)
    (hsucc : ∀ d, adjNatDivDiff R i (P (i + 1) (d + 1)) = Q d) (a : ℕ →₀ ℕ) :
    adjNatDivDiff R i (∏ j ∈ a.support, P (j + 1) (a j)) =
      if a i = 0 then 0
      else Q (a i - 1) * ∏ j ∈ (a.erase i).support, P (j + 1) (a.erase i j) := by
  have hsplit : a = Finsupp.single i (a i) + a.erase i := by
    ext j; simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.erase_apply]
    by_cases hji : j = i; · subst hji; simp
    · simp [hji, Ne.symm hji]
  have hdisj : Disjoint (Finsupp.single i (a i)).support (a.erase i).support :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finsupp.mem_support_iff.mp h2)
        (by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1), Finsupp.erase_same])
  have hswap : MvPolynomial.rename (Equiv.swap i (i + 1))
      (∏ j ∈ (a.erase i).support, P (j + 1) (a.erase i j)) =
      ∏ j ∈ (a.erase i).support, P (j + 1) (a.erase i j) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun j hj ↦ (adjNatDivDiff_eq_zero_iff i).mp
      (hne (j + 1) _ fun heq ↦ (Finsupp.mem_support_iff.mp hj)
        (by have hji : j = i := Nat.succ.inj heq; rw [hji, Finsupp.erase_same]))
  conv_lhs =>
    rw [hsplit, prod_add_of_disjoint (fun j d ↦ P (j + 1) d) (fun j ↦ h0 (j + 1)) hdisj,
      Finset.prod_subset (s₂ := {i}) Finsupp.support_single_subset fun _ _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, h0],
      Finset.prod_singleton, Finsupp.single_eq_same, mul_comm]
  rw [adjNatDivDiff_mul_of_swap_eq i hswap]
  cases hai : a i with
  | zero => rw [h0, (adjNatDivDiff_eq_zero_iff i).mpr (map_one _), mul_zero, ite_eq_left rfl]
  | succ d => rw [ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel, hsucc, mul_comm]

/-- Adjacent divided-difference action on a standard elementary monomial $e_a(x)$. -/
theorem adjNatDivDiff_semPoly (i : ℕ) (a : ℕ →₀ ℕ) :
    adjNatDivDiff R i (semPoly R a) =
      if a i = 0 then 0 else esymmPrefixPoly R i (a i - 1) * semPoly R (a.erase i) :=
  adjNatDivDiff_prefixProd (esymmPrefixPoly R) (esymmPrefixPoly R i) i esymmPrefixPoly_zero_right
    (fun _ _ h ↦ adjNatDivDiff_esymmPrefixPoly_of_ne h) (adjNatDivDiff_esymmPrefixPoly_succ i) a

/-- Adjacent divided-difference action on a complete homogeneous monomial $h_a(x)$. -/
theorem adjNatDivDiff_chmPoly (i : ℕ) (a : ℕ →₀ ℕ) :
    adjNatDivDiff R i (chmPoly R a) =
      if a i = 0 then 0 else hsymmPrefixPoly R (i + 2) (a i - 1) * chmPoly R (a.erase i) :=
  adjNatDivDiff_prefixProd (hsymmPrefixPoly R) (hsymmPrefixPoly R (i + 2)) i
    hsymmPrefixPoly_zero_right (fun _ _ h ↦ adjNatDivDiff_hsymmPrefixPoly_of_ne h)
    (adjNatDivDiff_hsymmPrefixPoly_succ i) a

end RingDivDiff

end SemChmDefs

section MonomialExpansionAndLex

section CoeffFormulas
variable {R : Type*} [CommSemiring R]

private lemma sum_single_one_apply (t : Finset ℕ) (j : ℕ) :
    (∑ i ∈ t, Finsupp.single i 1) j = if j ∈ t then 1 else 0 := by
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

private lemma sum_fin_single_apply {k : ℕ} (f : Fin k → ℕ) (j : ℕ) :
    (∑ i : Fin k, Finsupp.single i.val (f i)) j = if h : j < k then f ⟨j, h⟩ else 0 := by
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hj : j < k
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
    · exact Finsupp.single_eq_same
    · intro i _ hne
      exact Finsupp.single_eq_of_ne fun h ↦ hne (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hj]
    exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (by have := i.isLt; omega)

private lemma sum_fin_single_one_apply {k : ℕ} (s : Finset (Fin k)) (j : ℕ) :
    (∑ i ∈ s, Finsupp.single i.val 1) j =
      if h : j < k then (if (⟨j, h⟩ : Fin k) ∈ s then 1 else 0) else 0 := by
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hj : j < k
  · rw [dite_eq_left hj]
    have hcongr : ∑ i ∈ s, (Finsupp.single i.val 1) j =
        ∑ i ∈ s, if i = (⟨j, hj⟩ : Fin k) then 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [Finsupp.single_apply, show (i.val = j) ↔ (i = ⟨j, hj⟩) from
          ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩]
    rw [hcongr, Finset.sum_ite_eq']
  · rw [dite_eq_right hj]
    exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (by have := i.isLt; omega)

private lemma prod_X_pow_eq_monomial_sum_single {ι : Type*} (s : Finset ι) (f e : ι → ℕ) :
    (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial ℕ R) ^ e i) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Exact monomial coefficient formula for `esymmPrefixPoly R k d`. -/
theorem coeff_esymmPrefixPoly (k d : ℕ) (m : ℕ →₀ ℕ) :
    (esymmPrefixPoly R k d).coeff m =
      if m.support ⊆ Finset.range k ∧ m.support.card = d ∧ ∀ i ∈ m.support, m i = 1 then
        1
      else 0 := by
  rw [esymmPrefixPoly_def, MvPolynomial.esymm, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ s : Finset (Fin k),
      (MvPolynomial.aeval (R := R)
        (fun i : Fin k ↦ (MvPolynomial.X i.val : MvPolynomial ℕ R))
        (∏ i ∈ s, MvPolynomial.X i)).coeff m =
        if ∑ i ∈ s, Finsupp.single i.val 1 = m then 1 else 0 := fun s ↦ by
    rw [map_prod, Finset.prod_congr rfl fun _ _ ↦ by
        rw [MvPolynomial.aeval_X, ← pow_one (MvPolynomial.X _)],
      prod_X_pow_eq_monomial_sum_single, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  by_cases hm : m.support ⊆ Finset.range k ∧ m.support.card = d ∧ ∀ i ∈ m.support, m i = 1
  · rw [ite_eq_left hm]
    let s₀ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.val ∈ m.support
    have hs₀_eq : ∑ i ∈ s₀, Finsupp.single i.val 1 = m := by
      ext j; rw [sum_fin_single_one_apply]; split_ifs with hj hjs
      · exact (hm.2.2 j (Finset.mem_filter.mp hjs).2).symm
      · exact (Finsupp.notMem_support_iff.mp fun h ↦
          hjs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).symm
      · exact (Finsupp.notMem_support_iff.mp fun h ↦ hj (Finset.mem_range.mp (hm.1 h))).symm
    have hs₀_mem : s₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard d := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [← hm.2.1]
      exact Finset.card_bij (fun i _ ↦ i.val) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ⟨⟨x, Finset.mem_range.mp (hm.1 hx)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    rw [Finset.sum_eq_single s₀ (fun s _ hne ↦ ite_eq_right fun heq ↦ hne <| by
          ext i; have hi := congrFun (congrArg DFunLike.coe (heq.trans hs₀_eq.symm)) i.val
          rw [sum_fin_single_one_apply, sum_fin_single_one_apply, dite_eq_left i.isLt,
            dite_eq_left i.isLt] at hi
          by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ s₀ <;> simp [h1, h2] at hi ⊢)
      (fun h ↦ absurd hs₀_mem h), ite_eq_left hs₀_eq]
  · rw [ite_eq_right hm]; refine Finset.sum_eq_zero fun s hs ↦ ite_eq_right fun heq ↦ hm ?_
    have hsupp : m.support = s.image Fin.val := by
      ext j; rw [Finsupp.mem_support_iff, ← heq, sum_fin_single_one_apply, Finset.mem_image]
      split_ifs with hj hjs
      · exact ⟨fun _ ↦ ⟨⟨j, hj⟩, hjs, rfl⟩, fun _ ↦ one_ne_zero⟩
      · exact ⟨fun h ↦ absurd rfl h,
          fun ⟨i, his, hij⟩ ↦ False.elim (hjs (by subst hij; exact his))⟩
      · exact ⟨fun h ↦ absurd rfl h, fun ⟨i, _, hij⟩ ↦ False.elim (hj (hij ▸ i.isLt))⟩
    refine ⟨hsupp ▸ fun _ hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_range.mpr i.isLt,
      by rw [hsupp, Finset.card_image_of_injective _ Fin.val_injective,
        (Finset.mem_powersetCard.mp hs).2], fun j hj ↦ ?_⟩
    obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp (hsupp ▸ hj)
    rw [← heq, sum_fin_single_one_apply, dite_eq_left i.isLt, ite_eq_left his]

/-- Exact monomial coefficient formula for `hsymmPrefixPoly R k d`. -/
theorem coeff_hsymmPrefixPoly (k d : ℕ) (m : ℕ →₀ ℕ) :
    (hsymmPrefixPoly R k d).coeff m =
      if m.support ⊆ Finset.range k ∧ m.sum (fun _ c ↦ c) = d then 1 else 0 := by
  rw [hsymmPrefixPoly_def, TauCeti.hsymm_eq_sum_piAntidiag, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ γ : Fin k → ℕ,
      (MvPolynomial.aeval (R := R)
        (fun i : Fin k ↦ (MvPolynomial.X i.val : MvPolynomial ℕ R))
        (∏ i : Fin k, MvPolynomial.X i ^ γ i)).coeff m =
        if ∑ i : Fin k, Finsupp.single i.val (γ i) = m then 1 else 0 := fun γ ↦ by
    rw [map_prod, Finset.prod_congr rfl fun _ _ ↦ by rw [map_pow, MvPolynomial.aeval_X],
      prod_X_pow_eq_monomial_sum_single, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  by_cases hm : m.support ⊆ Finset.range k ∧ m.sum (fun _ c ↦ c) = d
  · rw [ite_eq_left hm]; let γ₀ : Fin k → ℕ := fun i ↦ m i.val
    have hγ₀_eq : ∑ i : Fin k, Finsupp.single i.val (γ₀ i) = m := by
      ext j; rw [sum_fin_single_apply]; split_ifs with hj; · rfl
      · exact (Finsupp.notMem_support_iff.mp fun h ↦ hj (Finset.mem_range.mp (hm.1 h))).symm
    have hγ₀_mem : γ₀ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) d :=
      Finset.mem_piAntidiag.mpr ⟨by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ m j)]
        exact (Finsupp.sum_of_support_subset m hm.1 (fun _ c ↦ c)
          (fun _ _ ↦ rfl)).symm.trans hm.2,
        fun _ _ ↦ Finset.mem_univ _⟩
    rw [Finset.sum_eq_single γ₀ (fun γ _ hne ↦ ite_eq_right fun heq ↦ hne <| funext fun i ↦ by
          have hi := congrFun (congrArg DFunLike.coe heq) i.val
          simpa [sum_fin_single_apply, i.isLt, γ₀] using hi)
      (fun h ↦ absurd hγ₀_mem h), ite_eq_left hγ₀_eq]
  · rw [ite_eq_right hm]; refine Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right fun heq ↦ hm ?_
    have hsub : m.support ⊆ Finset.range k := fun j hj ↦ by
      by_contra hnot; rw [Finset.mem_range] at hnot
      exact (Finsupp.mem_support_iff.mp hj)
        (by rw [← heq, sum_fin_single_apply, dite_eq_right hnot])
    refine ⟨hsub, ?_⟩
    rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl), ← Fin.sum_univ_eq_sum_range]
    simpa [← heq, sum_fin_single_apply] using (Finset.mem_piAntidiag.mp hγ).1

end CoeffFormulas

section Positivity

private lemma coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial ℕ ℤ)
    (hf : ∀ i ∈ s, ∀ m, 0 ≤ (f i).coeff m) (m : ℕ →₀ ℕ) : 0 ≤ (∏ i ∈ s, f i).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => rw [Finset.prod_empty, MvPolynomial.coeff_one]; split_ifs <;> omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf a (Finset.mem_insert_self a s) x.1)
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) x.2)

/-- All integer monomial coefficients of `esymmPrefixPoly ℤ k d` are nonnegative. -/
theorem coeff_esymmPrefixPoly_nonneg (k d : ℕ) (m : ℕ →₀ ℕ) :
    0 ≤ (esymmPrefixPoly ℤ k d).coeff m := by rw [coeff_esymmPrefixPoly]; split_ifs <;> omega

/-- All integer monomial coefficients of `semPoly ℤ a` are nonnegative. -/
theorem coeff_semPoly_nonneg (a : ℕ →₀ ℕ) (m : ℕ →₀ ℕ) : 0 ≤ (semPoly ℤ a).coeff m :=
  coeff_prod_nonneg a.support _ (fun _ _ ↦ coeff_esymmPrefixPoly_nonneg _ _) m

/-- All integer monomial coefficients of `hsymmPrefixPoly ℤ k d` are nonnegative. -/
theorem coeff_hsymmPrefixPoly_nonneg (k d : ℕ) (m : ℕ →₀ ℕ) :
    0 ≤ (hsymmPrefixPoly ℤ k d).coeff m := by rw [coeff_hsymmPrefixPoly]; split_ifs <;> omega

/-- All integer monomial coefficients of `chmPoly ℤ a` are nonnegative. -/
theorem coeff_chmPoly_nonneg (a : ℕ →₀ ℕ) (m : ℕ →₀ ℕ) : 0 ≤ (chmPoly ℤ a).coeff m :=
  coeff_prod_nonneg a.support _ (fun _ _ ↦ coeff_hsymmPrefixPoly_nonneg _ _) m

end Positivity

section LexMinima

/-- Lexicographically smallest exponent vector in $e^k_d(x)$: indicator of $\{k - d, \dots, k - 1\}$
when $d \le k$, and $0$ otherwise. -/
noncomputable def esymmMinExp (k d : ℕ) : ℕ →₀ ℕ :=
  if d ≤ k then ∑ i ∈ Finset.Ico (k - d) k, Finsupp.single i 1 else 0

lemma esymmMinExp_def (k d : ℕ) :
    esymmMinExp k d = if d ≤ k then ∑ i ∈ Finset.Ico (k - d) k, Finsupp.single i 1 else 0 := rfl

/-- Entrywise evaluation of `esymmMinExp k d`. -/
theorem esymmMinExp_apply (k d j : ℕ) :
    esymmMinExp k d j = if d ≤ k ∧ k - d ≤ j ∧ j < k then 1 else 0 := by
  rw [esymmMinExp_def]; by_cases hdk : d ≤ k
  · rw [ite_eq_left hdk, sum_single_one_apply]
    by_cases hj : k - d ≤ j ∧ j < k <;> simp [hdk, hj]
  · simp [hdk]

private lemma support_esymmMinExp {k d : ℕ} (hdk : d ≤ k) :
    (esymmMinExp k d).support = Finset.Ico (k - d) k := by
  ext j; rw [Finsupp.mem_support_iff, esymmMinExp_apply, Finset.mem_Ico]
  by_cases hj : k - d ≤ j ∧ j < k <;> simp [hdk, hj]

/-- Lexicographically smallest exponent vector in `semPoly R a`. -/
noncomputable def semMinExp (a : ℕ →₀ ℕ) : ℕ →₀ ℕ := a.sum fun i d ↦ esymmMinExp (i + 1) d

lemma semMinExp_def (a : ℕ →₀ ℕ) : semMinExp a = a.sum fun i d ↦ esymmMinExp (i + 1) d := rfl

/-- Adjacent entry bound: for every SEM code $a$,
$\mathrm{semMinExp}(a)_j \le \mathrm{semMinExp}(a)_{j+1} + 1$. -/
theorem semMinExp_le_succ_add_one {a : ℕ →₀ ℕ} (ha : IsSEMCode a) (j : ℕ) :
    semMinExp a j ≤ semMinExp a (j + 1) + 1 := by
  rw [semMinExp_def, Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
  calc ∑ i ∈ a.support, esymmMinExp (i + 1) (a i) j
      ≤ ∑ i ∈ a.support, (esymmMinExp (i + 1) (a i) (j + 1) + if i = j then 1 else 0) :=
        Finset.sum_le_sum fun i _ ↦ by
          have := ha i; rw [esymmMinExp_apply, esymmMinExp_apply]; split_ifs <;> omega
    _ = (∑ i ∈ a.support, esymmMinExp (i + 1) (a i) (j + 1)) +
          ∑ i ∈ a.support, if i = j then 1 else 0 := Finset.sum_add_distrib
    _ ≤ (∑ i ∈ a.support, esymmMinExp (i + 1) (a i) (j + 1)) + 1 := by
        rw [Finset.sum_ite_eq']; split_ifs <;> omega

variable {R : Type*} [CommSemiring R]

private lemma coeff_prod_lexMin {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial ℕ R) (e : ι → ℕ →₀ ℕ) (h1 : ∀ i ∈ s, (P i).coeff (e i) = 1)
    (hle : ∀ i ∈ s, ∀ m, (P i).coeff m ≠ 0 → toLex (e i) ≤ toLex m) :
    (∏ i ∈ s, P i).coeff (∑ i ∈ s, e i) = 1 ∧
      ∀ m, (∏ i ∈ s, P i).coeff m ≠ 0 → toLex (∑ i ∈ s, e i) ≤ toLex m := by
  induction s using Finset.cons_induction_on with
  | empty =>
    refine ⟨by simp, fun m hm ↦ ?_⟩
    rw [Finset.prod_empty, MvPolynomial.coeff_one] at hm
    obtain rfl : m = 0 := by by_contra h; rw [ite_eq_right (Ne.symm h)] at hm; exact hm rfl
    exact le_rfl
  | cons a s ha ih =>
    have ih' := ih (fun i hi ↦ h1 i (Finset.mem_cons.mpr (Or.inr hi)))
      (fun i hi ↦ hle i (Finset.mem_cons.mpr (Or.inr hi)))
    have ha1 := h1 a (Finset.mem_cons_self a s)
    have hale := hle a (Finset.mem_cons_self a s)
    rw [Finset.prod_cons, Finset.sum_cons]; refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (e a, ∑ i ∈ s, e i)]
      · rw [ha1, ih'.1, mul_one]
      · intro ⟨m₁, m₂⟩ hm hne
        by_cases hf0 : (P a).coeff m₁ = 0; · rw [hf0, zero_mul]
        by_cases hg0 : (∏ i ∈ s, P i).coeff m₂ = 0; · rw [hg0, mul_zero]
        have h1' := hale m₁ hf0; have h2' := ih'.2 m₂ hg0
        have hadd : toLex m₁ + toLex m₂ = toLex (e a) + toLex (∑ i ∈ s, e i) :=
          congrArg toLex (Finset.mem_antidiagonal.mp hm)
        have hm₁ : m₁ = e a := toLex.injective <| le_antisymm
          (le_of_not_gt fun hlt ↦ ne_of_lt (add_lt_add_of_lt_of_le hlt h2') hadd.symm) h1'
        have hm₂ : m₂ = ∑ i ∈ s, e i := toLex.injective <| le_antisymm
          (le_of_not_gt fun hlt ↦ ne_of_lt (add_lt_add_of_le_of_lt h1' hlt) hadd.symm) h2'
        exact absurd (Prod.ext hm₁ hm₂) hne
      · intro h; rw [Finset.mem_antidiagonal] at h; exact absurd rfl h
    · rw [MvPolynomial.coeff_mul] at hm
      obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [← Finset.mem_antidiagonal.mp hmem]
      exact add_le_add (hale m₁ (left_ne_zero_of_mul hne)) (ih'.2 m₂ (right_ne_zero_of_mul hne))

/-- Coefficient of `esymmMinExp k d` in $e^k_d(x)$ is $1$ when $d \le k$. -/
theorem coeff_esymmPrefixPoly_esymmMinExp {k d : ℕ} (hdk : d ≤ k) :
    (esymmPrefixPoly R k d).coeff (esymmMinExp k d) = 1 := by
  rw [coeff_esymmPrefixPoly, ite_eq_left]
  refine ⟨(support_esymmMinExp hdk) ▸ fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2,
    by rw [support_esymmMinExp hdk, Nat.card_Ico]; omega, fun i hi ↦ by
      rw [esymmMinExp_apply, ite_eq_left ⟨hdk, Finset.mem_Ico.mp (support_esymmMinExp hdk ▸ hi)⟩]⟩

/-- Every monomial with nonzero coefficient in $e^k_d(x)$ ($d \le k$) is $\ge_{\mathrm{lex}}$
`esymmMinExp k d`. -/
theorem esymmMinExp_le_lex_of_coeff_ne_zero {k d : ℕ} {m : ℕ →₀ ℕ} (hdk : d ≤ k)
    (hm : (esymmPrefixPoly R k d).coeff m ≠ 0) : toLex (esymmMinExp k d) ≤ toLex m := by
  rw [coeff_esymmPrefixPoly] at hm
  have hcond : m.support ⊆ Finset.range k ∧ m.support.card = d ∧ ∀ i ∈ m.support, m i = 1 := by
    by_contra h; rw [ite_eq_right h] at hm; exact hm rfl
  rcases eq_or_ne (esymmMinExp k d) m with rfl | hne; · exact le_rfl
  refine le_of_lt ?_; rw [Finsupp.Lex.lt_iff, ofLex_toLex, ofLex_toLex]
  have hex : ∃ j, esymmMinExp k d j ≠ m j := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  classical
  let j := Nat.find hex; have hj_ne : esymmMinExp k d j ≠ m j := Nat.find_spec hex
  have hj_min : ∀ i < j, esymmMinExp k d i = m i := fun i hi ↦ not_ne_iff.mp (Nat.find_min hex hi)
  refine ⟨j, hj_min, ?_⟩; by_contra hnotlt
  have hmval : m j ≤ 1 := by
    by_cases hjm : j ∈ m.support; · exact (hcond.2.2 j hjm).le
    · rw [Finsupp.notMem_support_iff.mp hjm]; exact Nat.zero_le 1
  have heval : esymmMinExp k d j ≤ 1 := by rw [esymmMinExp_apply]; split_ifs <;> omega
  have hmj0 : m j = 0 := by omega
  have hej1 : esymmMinExp k d j = 1 := by omega
  have hjIco : k - d ≤ j ∧ j < k := by
    rw [esymmMinExp_apply] at hej1
    by_contra h; rw [ite_eq_right fun h' ↦ h h'.2] at hej1; omega
  have hsub : m.support ⊆ (Finset.Ico (k - d) k).erase j := fun i hi ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ (Finsupp.mem_support_iff.mp hi) (h ▸ hmj0), Finset.mem_Ico.mpr
      ⟨by by_contra hlt; have heq := hj_min i (by omega)
          rw [esymmMinExp_apply, ite_eq_right (by omega)] at heq
          exact (Finsupp.mem_support_iff.mp hi) heq.symm, Finset.mem_range.mp (hcond.1 hi)⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [hcond.2.1, Finset.card_erase_of_mem (Finset.mem_Ico.mpr hjIco), Nat.card_Ico] at hcard; omega

/-- Coefficient of `semMinExp a` in `semPoly R a` is $1$ for any SEM code $a$. -/
theorem coeff_semPoly_semMinExp {a : ℕ →₀ ℕ} (ha : IsSEMCode a) :
    (semPoly R a).coeff (semMinExp a) = 1 :=
  (coeff_prod_lexMin a.support (fun i ↦ esymmPrefixPoly R (i + 1) (a i))
    (fun i ↦ esymmMinExp (i + 1) (a i)) (fun i _ ↦ coeff_esymmPrefixPoly_esymmMinExp (ha i))
    (fun i _ _ hm ↦ esymmMinExp_le_lex_of_coeff_ne_zero (ha i) hm)).1

/-- Every monomial in `semPoly R a` (for an SEM code $a$) is $\ge_{\mathrm{lex}}$ `semMinExp a`. -/
theorem semMinExp_le_lex_of_coeff_ne_zero {a m : ℕ →₀ ℕ} (ha : IsSEMCode a)
    (hm : (semPoly R a).coeff m ≠ 0) : toLex (semMinExp a) ≤ toLex m :=
  (coeff_prod_lexMin a.support (fun i ↦ esymmPrefixPoly R (i + 1) (a i))
    (fun i ↦ esymmMinExp (i + 1) (a i)) (fun i _ ↦ coeff_esymmPrefixPoly_esymmMinExp (ha i))
    (fun i _ _ h ↦ esymmMinExp_le_lex_of_coeff_ne_zero (ha i) h)).2 m hm

/-- Coefficient of $x_{k-1}^d$ in $h^k_d(x)$ is $1$ whenever $k \ge 1$. -/
theorem coeff_hsymmPrefixPoly_single {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (hsymmPrefixPoly R k d).coeff (Finsupp.single (k - 1) d) = 1 := by
  rw [coeff_hsymmPrefixPoly, ite_eq_left]
  exact ⟨Finsupp.support_single_subset.trans
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))), by simp⟩

/-- Every monomial in $h^k_d(x)$ ($k \ge 1$) is $\ge_{\mathrm{lex}}$ `Finsupp.single (k - 1) d`. -/
theorem single_le_lex_of_coeff_hsymmPrefixPoly_ne_zero {k d : ℕ} {m : ℕ →₀ ℕ} (hk : 1 ≤ k)
    (hm : (hsymmPrefixPoly R k d).coeff m ≠ 0) : toLex (Finsupp.single (k - 1) d) ≤ toLex m := by
  rw [coeff_hsymmPrefixPoly] at hm
  have hcond : m.support ⊆ Finset.range k ∧ m.sum (fun _ c ↦ c) = d := by
    by_contra h; rw [ite_eq_right h] at hm; exact hm rfl
  rcases eq_or_ne (Finsupp.single (k - 1) d) m with rfl | hne; · exact le_rfl
  refine le_of_lt ?_; rw [Finsupp.Lex.lt_iff, ofLex_toLex, ofLex_toLex]
  have hex : ∃ j < k - 1, 0 < m j := by
    by_contra hall; push Not at hall; apply hne; ext j
    by_cases hj : j = k - 1
    · subst hj; rw [Finsupp.single_eq_same]
      have hsub : m.support ⊆ {k - 1} := fun i hi ↦ Finset.mem_singleton.mpr <| by
        have := Finset.mem_range.mp (hcond.1 hi); by_contra hne'
        exact (Finsupp.mem_support_iff.mp hi) (Nat.eq_zero_of_le_zero (hall i (by omega)))
      rw [← hcond.2, Finsupp.sum_of_support_subset m hsub _ (fun _ _ ↦ rfl), Finset.sum_singleton]
    · rw [Finsupp.single_eq_of_ne hj]; by_cases hlt : j < k - 1
      · exact (Nat.eq_zero_of_le_zero (hall j hlt)).symm
      · exact (Finsupp.notMem_support_iff.mp fun h ↦
          by have := Finset.mem_range.mp (hcond.1 h); omega).symm
  classical
  let j := Nat.find hex; obtain ⟨hjk, hmj⟩ : j < k - 1 ∧ 0 < m j := Nat.find_spec hex
  refine ⟨j, fun i hi ↦ ?_, by rw [Finsupp.single_eq_of_ne (by omega)]; exact hmj⟩
  have hnot := Nat.find_min hex hi; push Not at hnot
  rw [Finsupp.single_eq_of_ne (by omega), Nat.eq_zero_of_le_zero (hnot (lt_trans hi hjk))]

/-- Coefficient of $x^a$ in `chmPoly R a` is $1$. -/
theorem coeff_chmPoly_self (a : ℕ →₀ ℕ) : (chmPoly R a).coeff a = 1 := by
  have ha : (∑ i ∈ a.support, Finsupp.single i (a i)) = a := Finsupp.sum_single a
  have h := (coeff_prod_lexMin a.support (fun i ↦ hsymmPrefixPoly R (i + 1) (a i))
    (fun i ↦ Finsupp.single i (a i))
    (fun i _ ↦ coeff_hsymmPrefixPoly_single (Nat.succ_pos i) (a i))
    (fun i _ _ hm ↦ single_le_lex_of_coeff_hsymmPrefixPoly_ne_zero (Nat.succ_pos i) hm)).1
  rwa [← chmPoly_def, ha] at h

/-- Every monomial in `chmPoly R a` is $\ge_{\mathrm{lex}}$ $a$. -/
theorem le_lex_of_coeff_chmPoly_ne_zero {a m : ℕ →₀ ℕ} (hm : (chmPoly R a).coeff m ≠ 0) :
    toLex a ≤ toLex m := by
  have ha : (∑ i ∈ a.support, Finsupp.single i (a i)) = a := Finsupp.sum_single a
  have h := (coeff_prod_lexMin a.support (fun i ↦ hsymmPrefixPoly R (i + 1) (a i))
    (fun i ↦ Finsupp.single i (a i))
    (fun i _ ↦ coeff_hsymmPrefixPoly_single (Nat.succ_pos i) (a i))
    (fun i _ _ h ↦ single_le_lex_of_coeff_hsymmPrefixPoly_ne_zero (Nat.succ_pos i) h)).2 m hm
  rwa [ha] at h

/-- Over a nontrivial semiring, every CHM `chmPoly R a` is nonzero. -/
theorem chmPoly_ne_zero [Nontrivial R] (a : ℕ →₀ ℕ) : chmPoly R a ≠ 0 := fun h0 ↦ one_ne_zero <| by
  have h1 := congrArg (fun p : MvPolynomial ℕ R ↦ p.coeff a) h0
  rwa [coeff_chmPoly_self, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1

/-- Over a nontrivial semiring, every SEM `semPoly R a` (for an SEM code $a$) is nonzero. -/
theorem semPoly_ne_zero [Nontrivial R] {a : ℕ →₀ ℕ} (ha : IsSEMCode a) : semPoly R a ≠ 0 :=
  fun h0 ↦ one_ne_zero <| by
    have h1 := congrArg (fun p : MvPolynomial ℕ R ↦ p.coeff (semMinExp a)) h0
    rwa [coeff_semPoly_semMinExp ha, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h1

end LexMinima

end MonomialExpansionAndLex

section BasisTheorems

section ChmBasis
variable {R : Type*} [CommRing R]

private lemma chmPoly_support_mem_finsuppAntidiag {N d : ℕ} {a m : ℕ →₀ ℕ}
    (ha : a ∈ Finset.finsuppAntidiag (Finset.range N) d) (hm : m ∈ (chmPoly R a).support) :
    m ∈ Finset.finsuppAntidiag (Finset.range N) d := by
  obtain ⟨hsum, hsub⟩ := Finset.mem_finsuppAntidiag'.mp ha
  suffices ∀ (s : Finset ℕ) (m : ℕ →₀ ℕ),
      (∏ i ∈ s, hsymmPrefixPoly R (i + 1) (a i)).coeff m ≠ 0 →
      (∀ i ∈ s, i < N) → m.support ⊆ Finset.range N ∧ m.sum (fun _ c ↦ c) = ∑ i ∈ s, a i by
    have h := this a.support m (MvPolynomial.mem_support_iff.mp hm)
      (fun i hi ↦ Finset.mem_range.mp (hsub hi))
    exact Finset.mem_finsuppAntidiag'.mpr ⟨h.2.trans hsum, h.1⟩
  intro s; classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm' _; rw [Finset.prod_empty, MvPolynomial.coeff_one] at hm'
    obtain rfl : m = 0 := by by_contra h; rw [ite_eq_right (Ne.symm h)] at hm'; exact hm' rfl
    simp
  | insert i s hi ih =>
    intro m hm' hN; rw [Finset.prod_insert hi, MvPolynomial.coeff_mul] at hm'
    obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
    have h1 := left_ne_zero_of_mul hne; rw [coeff_hsymmPrefixPoly] at h1
    have hc1 : m₁.support ⊆ Finset.range (i + 1) ∧ m₁.sum (fun _ c ↦ c) = a i := by
      by_contra h; rw [ite_eq_right h] at h1; exact h1 rfl
    have hc2 := ih m₂ (right_ne_zero_of_mul hne) (fun j hj ↦ hN j (Finset.mem_insert_of_mem hj))
    have hiN := hN i (Finset.mem_insert_self i s)
    rw [← Finset.mem_antidiagonal.mp hmem, Finset.sum_insert hi]
    exact ⟨Finsupp.support_add.trans (Finset.union_subset
      (hc1.1.trans (Finset.range_mono (by omega))) hc2.1),
      by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hc1.2, hc2.2]⟩

/-- The complete homogeneous monomials $\{h_a(x)\}$ are $R$-linearly independent in $R[x]$. -/
theorem chmPoly_linearIndependent : LinearIndependent R (chmPoly R) := by
  classical
  rw [linearIndependent_iff']; intro s c hc
  by_contra hnot; push Not at hnot; obtain ⟨a, has, hca⟩ := hnot
  obtain ⟨a₀, ha₀t, ha₀min⟩ := Finset.exists_min_image (s.filter fun b ↦ c b ≠ 0) toLex
    ⟨a, Finset.mem_filter.mpr ⟨has, hca⟩⟩
  have hcoeff := congrArg (fun p : MvPolynomial ℕ R ↦ p.coeff a₀) hc
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    Finset.sum_eq_single a₀ (fun b hbs hne ↦ by
      by_cases hcb : c b = 0; · simp [hcb]
      · have hlt : toLex a₀ < toLex b := lt_of_le_of_ne
          (ha₀min b (Finset.mem_filter.mpr ⟨hbs, hcb⟩)) (fun h ↦ hne (toLex.injective h.symm))
        rw [MvPolynomial.coeff_smul, show (chmPoly R b).coeff a₀ = 0 from by
          by_contra h0; exact not_lt.mpr (le_lex_of_coeff_chmPoly_ne_zero h0) hlt, smul_zero])
      (fun h ↦ absurd (Finset.mem_filter.mp ha₀t).1 h),
    MvPolynomial.coeff_smul, coeff_chmPoly_self, smul_eq_mul, mul_one] at hcoeff
  exact (Finset.mem_filter.mp ha₀t).2 hcoeff

variable (R) in
/-- The free $R$-module basis $\{h_a(x) \mid a : \mathbb{N}_0 \to_0 \mathbb{N}_0\}$ of $R[x]$. -/
noncomputable def chmBasis : Module.Basis (ℕ →₀ ℕ) R (MvPolynomial ℕ R) := by
  refine Module.Basis.mk chmPoly_linearIndependent fun f _ ↦ ?_
  have hmono : ∀ (N d : ℕ) (a : ℕ →₀ ℕ), a ∈ Finset.finsuppAntidiag (Finset.range N) d →
      MvPolynomial.monomial a (1 : R) ∈ Submodule.span R (Set.range (chmPoly R)) := fun N d ↦ by
    suffices ∀ k : ℕ, ∀ a ∈ Finset.finsuppAntidiag (Finset.range N) d,
        ((Finset.finsuppAntidiag (Finset.range N) d).filter fun x ↦ toLex a < toLex x).card = k →
        MvPolynomial.monomial a (1 : R) ∈ Submodule.span R (Set.range (chmPoly R)) from
      fun a ha ↦ this _ a ha rfl
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a ha hcard
      have heq : MvPolynomial.monomial a (1 : R) = chmPoly R a -
          ∑ m ∈ (chmPoly R a).support.erase a,
            (chmPoly R a).coeff m • MvPolynomial.monomial m (1 : R) := by
        rw [eq_sub_iff_add_eq]; conv_rhs => rw [MvPolynomial.as_sum (chmPoly R a)]
        by_cases ha_supp : a ∈ (chmPoly R a).support
        · rw [← Finset.add_sum_erase _ _ ha_supp, coeff_chmPoly_self]
          exact congrArg (MvPolynomial.monomial a 1 + ·) (Finset.sum_congr rfl fun _ _ ↦ by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one])
        · have : Subsingleton R := subsingleton_of_zero_eq_one
            (by rw [← coeff_chmPoly_self (R := R) a, Finsupp.notMem_support_iff.mp ha_supp])
          exact Subsingleton.elim _ _
      rw [heq]; refine Submodule.sub_mem _ (Submodule.subset_span ⟨a, rfl⟩)
        (Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_)
      have hm_supp := Finset.mem_of_mem_erase hm
      have hm_anti := chmPoly_support_mem_finsuppAntidiag ha hm_supp
      have hlt : toLex a < toLex m := lt_of_le_of_ne
        (le_lex_of_coeff_chmPoly_ne_zero (MvPolynomial.mem_support_iff.mp hm_supp))
        (fun h ↦ Finset.ne_of_mem_erase hm (toLex.injective h.symm))
      have hss : ((Finset.finsuppAntidiag (Finset.range N) d).filter fun x ↦ toLex m < toLex x) ⊂
          ((Finset.finsuppAntidiag (Finset.range N) d).filter fun x ↦ toLex a < toLex x) :=
        Finset.ssubset_iff_of_subset (fun _ hx ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨h1, lt_trans hlt h2⟩)
        |>.mpr ⟨m, Finset.mem_filter.mpr ⟨hm_anti, hlt⟩,
          fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      exact ih _ (hcard ▸ Finset.card_lt_card hss) m hm_anti rfl
  rw [MvPolynomial.as_sum f]; refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [show MvPolynomial.monomial m (f.coeff m) = f.coeff m • MvPolynomial.monomial m 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _ (hmono (m.support.sup id + 1) (m.sum fun _ c ↦ c) m
    (Finset.mem_finsuppAntidiag'.mpr ⟨rfl, fun _ hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩))

@[simp, grind =] theorem chmBasis_apply (a : ℕ →₀ ℕ) : chmBasis R a = chmPoly R a := by
  simp [chmBasis]

end ChmBasis

section SemBasis

/-- Every finite-level SEM `semPoly R a` with `∀ i ∈ a.support, i + 1 < n` belongs to
`staircaseSubmodule R n`. -/
theorem semPoly_mem_staircaseSubmodule {R : Type*} [CommRing R] {n : ℕ} {a : ℕ →₀ ℕ}
    (hsupp : ∀ i ∈ a.support, i + 1 < n) : semPoly R a ∈ staircaseSubmodule R n := by
  suffices ∀ (s : Finset ℕ), (∀ i ∈ s, i + 1 < n) → ∀ m ∈ (∏ i ∈ s,
      esymmPrefixPoly R (i + 1) (a i)).support, ∀ j : ℕ, m j ≤ (s.filter (j ≤ ·)).card by
    refine mem_staircaseSubmodule_iff.mpr fun m hm j ↦ (this a.support hsupp m hm j).trans ?_
    exact (Finset.card_le_card (t := Finset.Ico j (n - 1)) fun i hi ↦ by
      obtain ⟨his, hji⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Ico.mpr ⟨hji, by have := hsupp i his; omega⟩).trans
        (by rw [Nat.card_Ico])
  intro s; classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ m hm j
    rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    obtain rfl : m = 0 := by by_contra h; rw [ite_eq_right (Ne.symm h)] at hm; exact hm rfl
    simp
  | insert i s hi ih =>
    intro hs m hm j
    rw [Finset.prod_insert hi, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have h1 := left_ne_zero_of_mul hne; rw [coeff_esymmPrefixPoly] at h1
    have hc1 : m₁.support ⊆ Finset.range (i + 1) ∧ m₁.support.card = a i ∧
        ∀ x ∈ m₁.support, m₁ x = 1 := by by_contra h; rw [ite_eq_right h] at h1; exact h1 rfl
    have hm1j : m₁ j ≤ if j ≤ i then 1 else 0 := by
      by_cases hj : j ∈ m₁.support
      · rw [hc1.2.2 j hj, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc1.1 hj)))]
      · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
    have hm2j := ih (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)) m₂
      (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)) j
    have hadd : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem
    rw [← hadd, Finsupp.add_apply, Finset.filter_insert]
    split_ifs at hm1j ⊢ with hji
    · rw [Finset.card_insert_of_notMem (fun h ↦ hi (Finset.mem_filter.mp h).1)]; omega
    · omega

private abbrev SEMIdx (n : ℕ) : Type := (i : Fin n) → Fin (i.val + 2)

private noncomputable def semIdxToFinsupp {n : ℕ} (f : SEMIdx n) : ℕ →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single i.val (f i).val

private lemma semIdxToFinsupp_apply {n : ℕ} (f : SEMIdx n) (j : ℕ) :
    semIdxToFinsupp f j = if h : j < n then (f ⟨j, h⟩).val else 0 :=
  sum_fin_single_apply (fun i ↦ (f i).val) j

private lemma isSEMCode_semIdxToFinsupp {n : ℕ} (f : SEMIdx n) : IsSEMCode (semIdxToFinsupp f) :=
  fun j ↦ by
    rw [semIdxToFinsupp_apply]; split_ifs with hj
    · exact Nat.lt_succ_iff.mp (f ⟨j, hj⟩).isLt
    · exact Nat.zero_le _

private lemma support_semIdxToFinsupp_lt {n : ℕ} (f : SEMIdx n) {i : ℕ}
    (hi : i ∈ (semIdxToFinsupp f).support) : i < n := by
  by_contra hnot
  exact (Finsupp.mem_support_iff.mp hi) (by rw [semIdxToFinsupp_apply, dite_eq_right hnot])

private lemma card_semIdx (n : ℕ) : Fintype.card (SEMIdx n) = (n + 1).factorial := by
  rw [Fintype.card_pi]; simp only [Fintype.card_fin]; induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih, mul_comm, ← Nat.factorial_succ]

private lemma semPoly_semIdxToFinsupp {R : Type*} [CommSemiring R] {n : ℕ} (f : SEMIdx n) :
    semPoly R (semIdxToFinsupp f) = ∏ i : Fin n, esymmPrefixPoly R (i.val + 1) (f i).val := by
  rw [semPoly_eq_prod_of_support_subset (s := Finset.range n)
      (fun i hi ↦ Finset.mem_range.mpr (support_semIdxToFinsupp_lt f hi)),
    ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [semIdxToFinsupp_apply, dite_eq_left i.isLt]

private def semIdxSplit (m : ℕ) : Fin (m + 2) × SEMIdx m ≃ SEMIdx (m + 1) where
  toFun p i := if h : i.val < m then p.2 ⟨i.val, h⟩
    else ⟨p.1.val, by have := i.isLt; have := p.1.isLt; omega⟩
  invFun f := (f (Fin.last m), fun i ↦ f i.castSucc)
  left_inv p := Prod.ext (Fin.ext <| by simp [Fin.last])
    (funext fun i ↦ Fin.ext <| by simp [i.isLt])
  right_inv f := funext fun i ↦ Fin.ext <| by
    dsimp only; split_ifs with h; · congr 1
    · have hi : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      subst hi; rfl

private lemma semIdx_linearIndependent :
    ∀ (n : ℕ) (R : Type*) [CommRing R],
      LinearIndependent R (fun f : SEMIdx n ↦ semPoly R (semIdxToFinsupp f)) := by
  intro n; induction n with
  | zero =>
    intro R _; rw [Fintype.linearIndependent_iff]; intro c hc f
    have h1 : c f • (1 : MvPolynomial ℕ R) = 0 := by
      rw [← hc, Finset.sum_eq_single f (fun _ _ hne ↦ absurd (funext fun i ↦ Fin.elim0 i) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h), semPoly_semIdxToFinsupp, Fin.prod_univ_zero]
    simpa [MvPolynomial.smul_eq_C_mul] using congrArg (MvPolynomial.eval fun _ ↦ (0 : R)) h1
  | succ m ih =>
    intro R _; classical
    rw [Fintype.linearIndependent_iff]; intro c hc
    let φ := semIdxSplit m
    let p : Fin (m + 2) → staircaseSubmodule R (m + 1) := fun r ↦
      ∑ f : SEMIdx m, c (φ (r, f)) • ⟨semPoly R (semIdxToFinsupp f),
        semPoly_mem_staircaseSubmodule fun i hi ↦ Nat.add_lt_add_right
          (support_semIdxToFinsupp_lt f hi) 1⟩
    have hsum : ∑ r : Fin (m + 2), (p r : MvPolynomial ℕ R) *
        esymmPrefixPoly R (m + 1) r.val = 0 := by
      have hbij : ∑ r : Fin (m + 2), ∑ f : SEMIdx m,
          c (φ (r, f)) • semPoly R (semIdxToFinsupp (φ (r, f))) =
          ∑ b : SEMIdx (m + 1), c b • semPoly R (semIdxToFinsupp b) := by
        rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv φ _ _ fun _ ↦ rfl
      rw [← hc, ← hbij]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Submodule.coe_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [SetLike.val_smul, smul_mul_assoc]; dsimp only
      rw [semPoly_semIdxToFinsupp, semPoly_semIdxToFinsupp, Fin.prod_univ_castSucc]
      congr 1; congr 1
      · exact Finset.prod_congr rfl fun i _ ↦ by simp [φ, semIdxSplit, i.isLt]
      · simp [φ, semIdxSplit]
    have hp0 : ∀ r : Fin (m + 2), p r = 0 := by
      let d : Fin (m + 2) → symmSubgroup (m + 1) → R := fun r u ↦
        (staircaseSchubertBasis R (m + 1)).repr (p r) u
      have hd0 : ∀ r u, d r u = 0 := by
        by_contra hnot; push Not at hnot; obtain ⟨r₁, u₁, hr₁u₁⟩ := hnot
        let S := Finset.univ.filter fun u : symmSubgroup (m + 1) ↦ ∃ r : Fin (m + 2), d r u ≠ 0
        obtain ⟨u₀, hu₀S, hu₀max⟩ := Finset.exists_max_image S (fun u ↦ coxeterLength u.1)
          ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r₁, hr₁u₁⟩⟩
        have hdiff := congrArg (divDiff R u₀.1) hsum; rw [map_sum, map_zero] at hdiff
        have hterm : ∀ r : Fin (m + 2),
            divDiff R u₀.1 ((p r : MvPolynomial ℕ R) * esymmPrefixPoly R (m + 1) r.val) =
              d r u₀ • esymmPrefixPoly R (m + 1) r.val := fun r ↦ by
          rw [divDiff_mul_of_forall_swap_eq u₀.2
            (fun i hi ↦ rename_swap_esymmPrefixPoly_of_lt r.val hi)]
          have hpr : (p r : MvPolynomial ℕ R) =
              ∑ u : symmSubgroup (m + 1), d r u • schubertPoly R u.1 := by
            simpa only [Submodule.coe_sum, SetLike.val_smul, staircaseSchubertBasis_apply] using
              congrArg Subtype.val ((staircaseSchubertBasis R (m + 1)).sum_repr (p r)).symm
          rw [hpr, map_sum, Finset.sum_eq_single u₀]
          · rw [LinearMap.map_smul, divDiff_schubertPoly_self,
              MvPolynomial.smul_eq_C_mul, mul_one, MvPolynomial.smul_eq_C_mul]
          · intro u _ hne
            by_cases hdru : d r u = 0; · simp [hdru]
            · rw [LinearMap.map_smul, divDiff_schubertPoly_of_length_le_of_ne
                (hu₀max u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hdru⟩))
                (fun h ↦ hne (Subtype.ext h)), smul_zero]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun r _ ↦ hterm r] at hdiff
        obtain ⟨r₀, hr₀⟩ := (Finset.mem_filter.mp hu₀S).2
        have hcoeff := congrArg
          (fun q : MvPolynomial ℕ R ↦ q.coeff (esymmMinExp (m + 1) r₀.val)) hdiff
        rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
          Finset.sum_eq_single r₀] at hcoeff
        · rw [MvPolynomial.coeff_smul, coeff_esymmPrefixPoly_esymmMinExp
            (Nat.lt_succ_iff.mp r₀.isLt), smul_eq_mul, mul_one] at hcoeff; exact hr₀ hcoeff
        · intro r _ hne
          have hcard : (esymmMinExp (m + 1) r₀.val).support.card = r₀.val := by
            rw [support_esymmMinExp (Nat.lt_succ_iff.mp r₀.isLt), Nat.card_Ico]; omega
          rw [MvPolynomial.coeff_smul, coeff_esymmPrefixPoly,
            ite_eq_right fun h ↦ hne (Fin.ext (h.2.1.symm.trans hcard)), smul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      intro r; rw [← (staircaseSchubertBasis R (m + 1)).sum_repr (p r)]
      exact Finset.sum_eq_zero fun u _ ↦ by change d r u • _ = 0; rw [hd0, zero_smul]
    intro b; rw [← φ.apply_symm_apply b]
    have hpr0 : ∑ f : SEMIdx m, c (φ ((φ.symm b).1, f)) • semPoly R (semIdxToFinsupp f) = 0 := by
      simpa only [p, Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
        congrArg Subtype.val (hp0 (φ.symm b).1)
    exact (Fintype.linearIndependent_iff.mp (ih R) _ hpr0) (φ.symm b).2

private lemma mulVec_map_injective_of_semIdx {n : ℕ} (e : SEMIdx n ≃ symmSubgroup (n + 1))
    (A : Matrix (symmSubgroup (n + 1)) (symmSubgroup (n + 1)) ℤ)
    (hA : ∀ v : symmSubgroup (n + 1), semPoly ℤ (semIdxToFinsupp (e.symm v)) =
      ∑ u : symmSubgroup (n + 1), A u v • schubertPoly ℤ u.1)
    (R : Type*) [CommRing R] {c : symmSubgroup (n + 1) → R}
    (hc : (A.map (Int.castRingHom R)).mulVec c = 0) : c = 0 := by
  have hlin : ∑ v : symmSubgroup (n + 1), c v • semPoly R (semIdxToFinsupp (e.symm v)) = 0 := by
    have hmap : ∀ v : symmSubgroup (n + 1), semPoly R (semIdxToFinsupp (e.symm v)) =
        ∑ u : symmSubgroup (n + 1), (A.map (Int.castRingHom R)) u v • schubertPoly R u.1 :=
      fun v ↦ by
        have hm := congrArg (MvPolynomial.map (Int.castRingHom R)) (hA v)
        rw [map_semPoly, map_sum] at hm; rw [hm]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_schubertPoly,
            Matrix.map_apply, ← MvPolynomial.smul_eq_C_mul]
    simp_rw [hmap, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [← Finset.sum_smul, show ∑ v : symmSubgroup (n + 1),
        c v * (A.map (Int.castRingHom R)) u v = 0 from by
      simpa only [Matrix.mulVec, dotProduct, mul_comm, Pi.zero_apply] using congrFun hc u,
      zero_smul]
  exact funext (Fintype.linearIndependent_iff.mp
    ((semIdx_linearIndependent n R).comp e.symm e.symm.injective) c hlin)

private lemma zmod_det_ne_zero_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (p : ℕ) [Fact p.Prime]
    (hinj : ∀ c : ι → ZMod p, (A.map (Int.castRingHom (ZMod p))).mulVec c = 0 → c = 0) :
    ((A.det : ℤ) : ZMod p) ≠ 0 := by
  rw [← show (A.map (Int.castRingHom (ZMod p))).det = (A.det : ZMod p) from
    ((Int.castRingHom (ZMod p)).map_det A).symm]
  intro h0; obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0; exact hv0 (hinj v hmv)

private lemma schubertPoly_mem_span_semPoly {R : Type*} [CommRing R] {n : ℕ}
    {u₀ : SymmInf} (hu₀ : u₀ ∈ symmSubgroup (n + 1)) :
    schubertPoly R u₀ ∈ Submodule.span R (Set.range fun a : SEMCode ↦ semPoly R a.1) := by
  classical
  let e : SEMIdx n ≃ symmSubgroup (n + 1) := Fintype.equivOfCardEq <| by
    rw [card_semIdx, Fintype.card_congr (symmSubgroupEquivPermFin (n + 1)).toEquiv,
      Fintype.card_perm, Fintype.card_fin]
  let A : Matrix (symmSubgroup (n + 1)) (symmSubgroup (n + 1)) ℤ := Matrix.of fun u v ↦
    (staircaseSchubertBasis ℤ (n + 1)).repr ⟨semPoly ℤ (semIdxToFinsupp (e.symm v)),
      semPoly_mem_staircaseSubmodule fun i hi ↦ Nat.add_lt_add_right
        (support_semIdxToFinsupp_lt (e.symm v) hi) 1⟩ u
  have hA : ∀ v : symmSubgroup (n + 1), semPoly ℤ (semIdxToFinsupp (e.symm v)) =
      ∑ u : symmSubgroup (n + 1), A u v • schubertPoly ℤ u.1 := fun v ↦ by
    simpa only [A, Matrix.of_apply, Submodule.coe_sum, SetLike.val_smul,
      staircaseSchubertBasis_apply] using congrArg Subtype.val
        ((staircaseSchubertBasis ℤ (n + 1)).sum_repr ⟨semPoly ℤ (semIdxToFinsupp (e.symm v)),
          semPoly_mem_staircaseSubmodule fun i hi ↦ Nat.add_lt_add_right
            (support_semIdxToFinsupp_lt (e.symm v) hi) 1⟩).symm
  have hunit : IsUnit A.det := Int.isUnit_iff_natAbs_eq.mpr <| by
    by_contra hne1; obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    exact @zmod_det_ne_zero_of_mulVec _ _ _ A p ⟨hp⟩
      (fun _ hc ↦ mulVec_map_injective_of_semIdx e A hA (ZMod p) hc)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd A.det p).mpr (Int.natCast_dvd.mpr hpdvd))
  have hinv := Matrix.mul_nonsing_inv A hunit
  have hZ : schubertPoly ℤ u₀ = ∑ v : symmSubgroup (n + 1),
      A⁻¹ v ⟨u₀, hu₀⟩ • semPoly ℤ (semIdxToFinsupp (e.symm v)) := by
    have hmul : ∀ u, ∑ v, A⁻¹ v ⟨u₀, hu₀⟩ * A u v = if u = ⟨u₀, hu₀⟩ then 1 else 0 := fun u ↦ by
      have h := congrFun (congrFun hinv u) ⟨u₀, hu₀⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h]
      exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
    symm
    calc ∑ v : symmSubgroup (n + 1), A⁻¹ v ⟨u₀, hu₀⟩ • semPoly ℤ (semIdxToFinsupp (e.symm v))
        = ∑ v, ∑ u, (A⁻¹ v ⟨u₀, hu₀⟩ * A u v) • schubertPoly ℤ u.1 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hA v, Finset.smul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ smul_smul _ _ _
      _ = ∑ u, (∑ v, A⁻¹ v ⟨u₀, hu₀⟩ * A u v) • schubertPoly ℤ u.1 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_smul ..).symm
      _ = schubertPoly ℤ u₀ := by
          rw [Finset.sum_eq_single ⟨u₀, hu₀⟩]
          · rw [hmul, ite_eq_left rfl, one_smul]
          · intro u _ hne; rw [hmul, ite_eq_right hne, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
  have hR := congrArg (MvPolynomial.map (Int.castRingHom R)) hZ
  rw [map_schubertPoly, map_sum] at hR; rw [hR]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_semPoly,
    ← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨semIdxToFinsupp (e.symm v), isSEMCode_semIdxToFinsupp _⟩, rfl⟩)

/-- The standard elementary monomials $\{e_a(x) \mid a \in \mathrm{SEMCode}\}$ are $R$-linearly
independent in $R[x]$. -/
theorem semPoly_linearIndependent {R : Type*} [CommRing R] :
    LinearIndependent R (fun a : SEMCode ↦ semPoly R a.1) := by
  classical
  rw [linearIndependent_iff']; intro s g hg a ha
  let N : ℕ := s.sup (fun b : SEMCode ↦ b.1.support.sup id + 1)
  let emb : SEMCode → SEMIdx N := fun b i ↦ ⟨b.1 i.val, Nat.lt_succ_of_le (b.2 i.val)⟩
  have hemb : ∀ b ∈ s, semIdxToFinsupp (emb b) = b.1 := fun b hbs ↦ Finsupp.ext fun j ↦ by
    rw [semIdxToFinsupp_apply]; split_ifs with hj; · rfl
    · exact (Finsupp.notMem_support_iff.mp fun h ↦ by
        have h1 : j ≤ b.1.support.sup id := Finset.le_sup (f := id) h
        have h2 : b.1.support.sup id + 1 ≤ N :=
          Finset.le_sup (f := fun x : SEMCode ↦ x.1.support.sup id + 1) hbs
        omega).symm
  have hinj : Set.InjOn emb s := fun b₁ h₁ b₂ h₂ heq ↦
    Subtype.ext <| (hemb b₁ h₁).symm.trans ((congrArg semIdxToFinsupp heq).trans (hemb b₂ h₂))
  let c : SEMIdx N → R := fun f ↦ if h : ∃ b ∈ s, emb b = f then g h.choose else 0
  have hc : ∑ f : SEMIdx N, c f • semPoly R (semIdxToFinsupp f) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (s.image emb)) fun f _ hf ↦ by
          dsimp only [c]
          rw [dite_eq_right fun ⟨b, hbs, hbf⟩ ↦ hf (Finset.mem_image.mpr ⟨b, hbs, hbf⟩), zero_smul],
      Finset.sum_image hinj, ← hg]
    refine Finset.sum_congr rfl fun b hbs ↦ ?_
    have hex : ∃ b' ∈ s, emb b' = emb b := ⟨b, hbs, rfl⟩
    dsimp only [c]
    rw [dite_eq_left hex, hinj hex.choose_spec.1 hbs hex.choose_spec.2, hemb b hbs]
  have h0 := Fintype.linearIndependent_iff.mp (semIdx_linearIndependent N R) c hc (emb a)
  have hex : ∃ b' ∈ s, emb b' = emb a := ⟨a, ha, rfl⟩
  dsimp only [c] at h0
  rwa [dite_eq_left hex, hinj hex.choose_spec.1 ha hex.choose_spec.2] at h0

variable (R : Type*) [CommRing R] in
/-- The **Fomin--Gelfand--Postnikov SEM basis**: $\{e_a(x) \mid a \in \mathrm{SEMCode}\}$ is a
free $R$-module basis of $R[x]$. -/
noncomputable def semBasis : Module.Basis SEMCode R (MvPolynomial ℕ R) :=
  Module.Basis.mk semPoly_linearIndependent fun f _ ↦ by
    rw [eq_sum_evalZero_divDiff_mul_schubertPoly f]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w; rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _
      (schubertPoly_mem_span_semPoly (symmSubgroup_mono (Nat.le_succ n) hw))

@[simp, grind =] theorem semBasis_apply {R : Type*} [CommRing R] (a : SEMCode) :
    semBasis R a = semPoly R a.1 := by simp [semBasis]

end SemBasis

end BasisTheorems

section OpenConjecture

/-- The **SEM positivity conjecture** (Woodruff, 2026): if a single Schubert polynomial
$\mathfrak{S}_w(x) \in \mathbb{Z}[x]$ has nonnegative coordinates in the standard elementary
monomial basis `semBasis ℤ`, then $\mathfrak{S}_w(x)$ is itself a single standard elementary
monomial. -/
def SemPositivityConjecture : Prop :=
  ∀ w : SymmInf, (∀ a : SEMCode, 0 ≤ (semBasis ℤ).repr (schubertPoly ℤ w) a) →
    IsSingleSEM ℤ (schubertPoly ℤ w)

theorem semPositivityConjecture_def :
    SemPositivityConjecture ↔
      ∀ w : SymmInf, (∀ a : SEMCode, 0 ≤ (semBasis ℤ).repr (schubertPoly ℤ w) a) →
        IsSingleSEM ℤ (schubertPoly ℤ w) := Iff.rfl

end OpenConjecture

section Witnesses

/-- Positive witness for `IsSEMCode`: `Finsupp.single 1 2` is an SEM code. -/
theorem isSEMCode_single_one_two : IsSEMCode (Finsupp.single 1 2) := isSEMCode_single_iff.mpr le_rfl

/-- Negative witness for `IsSEMCode`: `Finsupp.single 0 2` fails $a_0 \le 1$. -/
theorem not_isSEMCode_single_zero_two : ¬ IsSEMCode (Finsupp.single 0 2) := by
  rw [isSEMCode_single_iff]; omega

/-- Concrete witness: $e_{(1, 2)}(x) = e^1_1(x) e^2_2(x) = x_0^2 x_1 = \mathfrak{S}_{w_0(2)}(x)$. -/
theorem semPoly_int_longestPerm_two :
    semPoly ℤ (Finsupp.single 0 1 + Finsupp.single 1 2) = schubertPoly ℤ (longestPerm 2) := by
  have hdisj : Disjoint (Finsupp.single 0 1).support (Finsupp.single 1 2).support := by simp
  rw [semPoly_add_of_disjoint hdisj, semPoly_single, semPoly_single, esymmPrefixPoly_one_right,
    Finset.sum_range_one, esymmPrefixPoly_self, Finset.prod_range_succ, Finset.prod_range_one,
    schubertPoly_longestPerm]
  have hcode : lehmerCode (longestPerm 2) = Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext i; rcases i with _ | _ | _ | i
    · simp [lehmerCode_longestPerm_of_le (by omega : 0 ≤ 2)]
    · simp [lehmerCode_longestPerm_of_le (by omega : 1 ≤ 2)]
    · simp [lehmerCode_longestPerm_of_le (by omega : 2 ≤ 2)]
    · simp [lehmerCode_longestPerm_of_gt (by omega : 2 < i + 3)]
  rw [hcode, ← mul_one (1 : ℤ), ← MvPolynomial.monomial_mul_monomial,
    ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial]; ring

/-- Concrete witness: $\mathfrak{S}_{w_0(2)}(x)$ is a single SEM. -/
theorem isSingleSEM_schubertPoly_longestPerm_two :
    IsSingleSEM ℤ (schubertPoly ℤ (longestPerm 2)) :=
  ⟨Finsupp.single 0 1 + Finsupp.single 1 2,
    fun i ↦ by simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega,
    semPoly_int_longestPerm_two.symm⟩

/-- Concrete witness: $h_{(0, 2)}(x) = h^2_2(x) = x_0^2 + x_0 x_1 + x_1^2$. -/
theorem chmPoly_int_single_one_two :
    chmPoly ℤ (Finsupp.single 1 2) =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 := by
  rw [chmPoly_single, hsymmPrefixPoly_succ_succ 1 1, hsymmPrefixPoly_succ_succ 0 1,
    hsymmPrefixPoly_zero_left (Nat.succ_pos 1), zero_add, hsymmPrefixPoly_one_right,
    Finset.sum_range_one, hsymmPrefixPoly_one_right, Finset.sum_range_succ,
    Finset.sum_range_one]; ring

end Witnesses

end Combinatorics.DoubleSchubert
