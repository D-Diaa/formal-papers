module

public import PaperLib.Analysis.Complex.GraceWalshSzego.SymmetricDiag

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Asano–Ruelle Contraction on Open Disks

This module defines the single-pair Asano contraction `MvPolynomial.asanoContract` on
`MvPolynomial (Fin 2 ⊕ ι) R` and proves the asymmetric-radius and equal-radius open-disk
contraction theorems (`MvPolynomial.asanoContract_ne_zero_ball₂` and
`MvPolynomial.asanoContract_ne_zero_ball`), along with an explicit sharpness witness at `κ ^ 2`.

## Main declarations

* `MvPolynomial.asanoContract`, `MvPolynomial.asanoContract_def`,
  `MvPolynomial.asanoContract_zero`, `MvPolynomial.asanoContract_add`,
  `MvPolynomial.asanoContract_C_mul`, `MvPolynomial.asanoContract_smul`.
* `MvPolynomial.degreeOf_asanoContract_none_le`, `MvPolynomial.degreeOf_asanoContract_some_le`,
  `MvPolynomial.IsMultiaffine.asanoContract`, `MvPolynomial.eval_asanoContract_optionElim`.
* `MvPolynomial.asanoContract_ne_zero_ball₂`, `MvPolynomial.asanoContract_ne_zero_ball`.
* Witness: `MvPolynomial.asanoContract_witness_ball`.
-/

namespace MvPolynomial

section AsanoContraction

variable {ι R : Type*}

private lemma eval_bind₁ {σ τ R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (g : τ → R) (P : MvPolynomial σ R) :
    (bind₁ f P).eval g = P.eval (fun i ↦ (f i).eval g) :=
  eval₂Hom_bind₁ (RingHom.id R) g f P

private noncomputable def dropInl [CommSemiring R] :
    MvPolynomial (Fin 2 ⊕ ι) R →ₐ[R] MvPolynomial ι R :=
  bind₁ (Sum.elim (fun _ ↦ 0) X)

private lemma eval_dropInl [CommSemiring R] (P : MvPolynomial (Fin 2 ⊕ ι) R) (z : ι → R) :
    (dropInl P).eval z = P.eval (Sum.elim (fun _ ↦ 0) z) := by
  rw [dropInl, eval_bind₁]
  exact congrArg (fun g ↦ P.eval g) (funext fun x ↦ by rcases x with k | i <;> simp)

private lemma dropInl_monomial [CommSemiring R] (m : Fin 2 ⊕ ι →₀ ℕ) (c : R) :
    dropInl (monomial m c) =
      if m (.inl 0) = 0 ∧ m (.inl 1) = 0 then
        monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c
      else 0 := by
  classical
  rw [dropInl, bind₁, aeval_monomial, algebraMap_eq]
  split_ifs with h0
  · have hprod : m.prod (fun x k ↦ (Sum.elim (fun _ ↦ (0 : MvPolynomial ι R)) X x) ^ k) =
        monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1 := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
      have hsub : (m.comapDomain Sum.inr Sum.inr_injective.injOn).support =
          m.support.preimage Sum.inr Sum.inr_injective.injOn := by
        ext i; simp [Finsupp.mem_support_iff]
      rw [hsub]
      have hcongr :
          (∏ x ∈ m.support.preimage Sum.inr Sum.inr_injective.injOn,
            (X x : MvPolynomial ι R) ^ (m.comapDomain Sum.inr Sum.inr_injective.injOn x)) =
            ∏ x ∈ m.support.preimage Sum.inr Sum.inr_injective.injOn,
              (Sum.elim (fun _ : Fin 2 ↦ (0 : MvPolynomial ι R)) X (Sum.inr x)) ^
                m (Sum.inr x) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [Finsupp.comapDomain_apply]
      rw [hcongr]
      symm
      refine Finset.prod_preimage Sum.inr m.support Sum.inr_injective.injOn
        (fun x ↦ (Sum.elim (fun _ : Fin 2 ↦ (0 : MvPolynomial ι R)) X x) ^ m x) ?_
      intro x hx hnot
      rcases x with k | i
      · fin_cases k <;> simp [h0.1, h0.2] at hx
      · exfalso; exact hnot ⟨i, rfl⟩
    rw [hprod, C_mul', smul_monomial, smul_eq_mul, mul_one]
  · push Not at h0
    have hzero : m.prod (fun x k ↦ (Sum.elim (fun _ ↦ (0 : MvPolynomial ι R)) X x) ^ k) = 0 := by
      by_cases h00 : m (.inl 0) = 0
      · have h1 := h0 h00
        have hmem : Sum.inl (1 : Fin 2) ∈ m.support := Finsupp.mem_support_iff.mpr h1
        rw [Finsupp.prod, ← Finset.mul_prod_erase m.support _ hmem]
        simp [zero_pow h1]
      · have hmem : Sum.inl (0 : Fin 2) ∈ m.support := Finsupp.mem_support_iff.mpr h00
        rw [Finsupp.prod, ← Finset.mul_prod_erase m.support _ hmem]
        simp [zero_pow h00]
    rw [hzero, mul_zero]

private lemma degreeOf_dropInl_le [CommSemiring R] (P : MvPolynomial (Fin 2 ⊕ ι) R) (i : ι) :
    (dropInl P).degreeOf i ≤ P.degreeOf (.inr i) := by
  classical
  have hsum : dropInl P = ∑ m ∈ P.support, dropInl (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hsum, degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  obtain ⟨m, hm, hsm⟩ := Finset.mem_biUnion.mp (support_sum hs)
  rw [dropInl_monomial] at hsm
  split_ifs at hsm with h0
  · rw [Finset.mem_singleton.mp (support_monomial_subset hsm)]
    simpa using monomial_le_degreeOf (.inr i) hm
  · simp at hsm

/-- Single-pair **Asano contraction** on `MvPolynomial (Fin 2 ⊕ ι) R`:
for `P(u, v, z) = A(z) + B(z) u + C(z) v + D(z) u v`, returns `A(z) + D(z) w` in
`MvPolynomial (Option ι) R`, sending `(u, v) ↦ w` (`none`) and deleting the singleton terms. -/
@[expose] public noncomputable def asanoContract [CommSemiring R]
    (P : MvPolynomial (Fin 2 ⊕ ι) R) : MvPolynomial (Option ι) R :=
  bind₁ (Sum.elim (fun _ ↦ 0) (fun i ↦ X (some i))) P +
    X none * bind₁ (Sum.elim (fun _ ↦ 0) (fun i ↦ X (some i)))
      (pderiv (.inl 0) (pderiv (.inl 1) P))

/-- Definitional unfolding of `MvPolynomial.asanoContract` in terms of `bind₁`. -/
public theorem asanoContract_def [CommSemiring R] (P : MvPolynomial (Fin 2 ⊕ ι) R) :
    asanoContract P =
      bind₁ (Sum.elim (fun _ ↦ 0) (fun i ↦ X (some i))) P +
        X none * bind₁ (Sum.elim (fun _ ↦ 0) (fun i ↦ X (some i)))
          (pderiv (.inl 0) (pderiv (.inl 1) P)) := rfl

private lemma asanoContract_eq_rename_dropInl [CommSemiring R]
    (P : MvPolynomial (Fin 2 ⊕ ι) R) :
    asanoContract P = rename Option.some (dropInl P) +
      X none * rename Option.some (dropInl (pderiv (.inl 0) (pderiv (.inl 1) P))) := by
  have hren : ∀ Q : MvPolynomial (Fin 2 ⊕ ι) R,
      rename Option.some (dropInl Q) =
        bind₁ (Sum.elim (fun _ ↦ 0) (fun i ↦ X (some i))) Q := fun Q ↦ by
    rw [dropInl, rename_bind₁]
    congr 1
    ext x
    rcases x with _ | i <;> simp
  rw [asanoContract_def, hren P, hren]

@[simp, grind =] public theorem asanoContract_zero [CommSemiring R] :
    asanoContract (0 : MvPolynomial (Fin 2 ⊕ ι) R) = 0 := by simp [asanoContract_def]

@[simp, grind =] public theorem asanoContract_add [CommSemiring R]
    (P Q : MvPolynomial (Fin 2 ⊕ ι) R) :
    asanoContract (P + Q) = asanoContract P + asanoContract Q := by
  simp only [asanoContract_def, map_add]; ring

@[simp, grind =] public theorem asanoContract_C_mul [CommSemiring R] (a : R)
    (P : MvPolynomial (Fin 2 ⊕ ι) R) :
    asanoContract (C a * P) = C a * asanoContract P := by
  simp only [asanoContract_def, pderiv_C_mul, map_mul, bind₁_C_right]
  ring

@[simp, grind =] public theorem asanoContract_smul [CommSemiring R] (a : R)
    (P : MvPolynomial (Fin 2 ⊕ ι) R) :
    asanoContract (a • P) = a • asanoContract P := by
  rw [smul_eq_C_mul, asanoContract_C_mul, smul_eq_C_mul]

/-- The contracted variable `none` always has coordinate degree at most `1` in
`asanoContract P`. -/
public theorem degreeOf_asanoContract_none_le [CommSemiring R] (P : MvPolynomial (Fin 2 ⊕ ι) R) :
    (asanoContract P).degreeOf none ≤ 1 := by
  have hren0 : ∀ Q : MvPolynomial ι R, (rename Option.some Q).degreeOf none = 0 := by
    classical
    intro Q
    refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm ↦ ?_)
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp
      (by rwa [support_rename_of_injective (Option.some_injective ι)] at hm)
    rw [Finsupp.mapDomain_of_notMem_range s none
      (by rintro ⟨i, hi⟩; exact Option.some_ne_none i hi)]
  rw [asanoContract_eq_rename_dropInl]
  refine (degreeOf_add_le none _ _).trans (max_le ?_ ?_)
  · have h0 := hren0 (dropInl P)
    omega
  · refine (degreeOf_mul_le none _ _).trans ?_
    have hX : (X none : MvPolynomial (Option ι) R).degreeOf none ≤ 1 := by
      simpa using degreeOf_mul_X_self none (1 : MvPolynomial (Option ι) R)
    have h0 := hren0 (dropInl (pderiv (.inl 0) (pderiv (.inl 1) P)))
    omega

/-- Residual coordinate degrees under `asanoContract`: `(asanoContract P).degreeOf (some i)`
never exceeds `P.degreeOf (.inr i)`. -/
public theorem degreeOf_asanoContract_some_le [CommSemiring R] (P : MvPolynomial (Fin 2 ⊕ ι) R)
    (i : ι) : (asanoContract P).degreeOf (some i) ≤ P.degreeOf (.inr i) := by
  rw [asanoContract_eq_rename_dropInl]
  refine (degreeOf_add_le (some i) _ _).trans (max_le ?_ ?_)
  · rw [degreeOf_rename_of_injective (Option.some_injective ι)]
    exact degreeOf_dropInl_le P i
  · refine (degreeOf_mul_le (some i) _ _).trans ?_
    rw [degreeOf_X_of_ne (Option.some_ne_none i), zero_add,
      degreeOf_rename_of_injective (Option.some_injective ι)]
    let Q : MvPolynomial (Fin 2 ⊕ ι) R := pderiv (Sum.inl 0) (pderiv (Sum.inl 1) P)
    change (dropInl Q).degreeOf i ≤ P.degreeOf (.inr i)
    refine (degreeOf_dropInl_le Q i).trans ?_
    classical
    refine degreeOf_le_iff.mpr fun m hm ↦ ?_
    rw [mem_support_iff, coeff_pderiv] at hm
    have hm1 := mem_support_iff.mpr (left_ne_zero_of_mul hm)
    rw [mem_support_iff, coeff_pderiv] at hm1
    have hm2 := mem_support_iff.mpr (left_ne_zero_of_mul hm1)
    have hms := monomial_le_degreeOf (.inr i) hm2
    have hle : m (.inr i) ≤
        ((m + Finsupp.single (.inl 0) 1) +
          Finsupp.single (.inl 1) 1 : Fin 2 ⊕ ι →₀ ℕ) (.inr i) := by
      simp
    exact hle.trans hms

/-- `asanoContract` preserves `IsMultiaffine`. -/
public theorem IsMultiaffine.asanoContract [CommSemiring R] {P : MvPolynomial (Fin 2 ⊕ ι) R}
    (hP : P.IsMultiaffine) : (MvPolynomial.asanoContract P).IsMultiaffine := by
  rw [isMultiaffine_iff] at hP ⊢
  rintro (_ | i)
  · exact degreeOf_asanoContract_none_le P
  · exact (degreeOf_asanoContract_some_le P i).trans (hP (.inr i))

/-- Pointwise evaluation formula for `asanoContract P` at `Option.elim' w z`. -/
@[simp, grind =] public theorem eval_asanoContract_optionElim [CommSemiring R]
    (P : MvPolynomial (Fin 2 ⊕ ι) R) (w : R) (z : ι → R) :
    (asanoContract P).eval (Option.elim' w z) =
      P.eval (Sum.elim (fun _ ↦ 0) z) +
        w * (pderiv (.inl 0) (pderiv (.inl 1) P)).eval (Sum.elim (fun _ ↦ 0) z) := by
  rw [asanoContract_eq_rename_dropInl, map_add, map_mul, eval_rename, eval_rename, eval_X,
    Option.elim'_none]
  have hcomp : Option.elim' w z ∘ Option.some = z := by ext i; rfl
  rw [hcomp, eval_dropInl, eval_dropInl]

private lemma prod_finTwo_sumElim [CommSemiring R] [DecidableEq ι] (m : Fin 2 ⊕ ι →₀ ℕ)
    (f : Fin 2 → R) (z : ι → R) :
    (m.prod fun x k ↦ Sum.elim f z x ^ k) =
      f 0 ^ m (.inl 0) * f 1 ^ m (.inl 1) *
        ∏ x ∈ (m.support.erase (.inl 0)).erase (.inl 1),
          (Sum.elim (fun _ : Fin 2 ↦ (0 : R)) z x) ^ m x := by
  have h0 :
      (∏ x ∈ m.support, Sum.elim f z x ^ m x) =
        f 0 ^ m (.inl 0) * ∏ x ∈ m.support.erase (.inl 0), Sum.elim f z x ^ m x := by
    by_cases hm0 : Sum.inl (0 : Fin 2) ∈ m.support
    · rw [← Finset.mul_prod_erase m.support (fun x ↦ Sum.elim f z x ^ m x) hm0]; rfl
    · have hz0 : m (.inl 0) = 0 := Finsupp.notMem_support_iff.mp hm0
      rw [hz0, pow_zero, one_mul, Finset.erase_eq_of_notMem hm0]
  have h1 :
      (∏ x ∈ m.support.erase (.inl 0), Sum.elim f z x ^ m x) =
        f 1 ^ m (.inl 1) *
          ∏ x ∈ (m.support.erase (.inl 0)).erase (.inl 1), Sum.elim f z x ^ m x := by
    by_cases hm1 : Sum.inl (1 : Fin 2) ∈ m.support.erase (.inl 0)
    · rw [← Finset.mul_prod_erase (m.support.erase (.inl 0))
        (fun x ↦ Sum.elim f z x ^ m x) hm1]; rfl
    · have hne : (Sum.inl (1 : Fin 2) : Fin 2 ⊕ ι) ≠ .inl 0 := by simp
      have hm1' : Sum.inl (1 : Fin 2) ∉ m.support := by
        simpa [Finset.mem_erase, hne] using hm1
      have hz1 : m (.inl 1) = 0 := Finsupp.notMem_support_iff.mp hm1'
      rw [hz1, pow_zero, one_mul, Finset.erase_eq_of_notMem hm1]
  have htail :
      (∏ x ∈ (m.support.erase (.inl 0)).erase (.inl 1), Sum.elim f z x ^ m x) =
        ∏ x ∈ (m.support.erase (.inl 0)).erase (.inl 1),
          (Sum.elim (fun _ : Fin 2 ↦ (0 : R)) z x) ^ m x := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hx1 : x ≠ .inl 1 := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ .inl 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    rcases x with k | i
    · fin_cases k
      · exact absurd rfl hx0
      · exact absurd rfl hx1
    · rfl
  rw [Finsupp.prod, h0, h1, htail, mul_assoc]

private lemma erase_inl_sub_single [DecidableEq ι] (m : Fin 2 ⊕ ι →₀ ℕ) (k : Fin 2) :
    ((m - Finsupp.single (Sum.inl k : Fin 2 ⊕ ι) (1 : ℕ) : Fin 2 ⊕ ι →₀ ℕ).support.erase
        (.inl 0)).erase (.inl 1) =
      (m.support.erase (.inl 0)).erase (.inl 1) := by
  ext x
  simp only [Finset.mem_erase, Finsupp.mem_support_iff, ne_eq]
  have hsub_eq : ∀ (h1 : x ≠ .inl 1) (h0 : x ≠ .inl 0),
      (m - Finsupp.single (Sum.inl k : Fin 2 ⊕ ι) (1 : ℕ) : Fin 2 ⊕ ι →₀ ℕ) x = m x :=
    fun h1 h0 ↦ by
      have hne : (Sum.inl k : Fin 2 ⊕ ι) ≠ x := by
        intro h; subst h; fin_cases k <;> simp_all
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne.symm, tsub_zero]
  constructor
  · rintro ⟨h1, h0, hx⟩; exact ⟨h1, h0, by rwa [hsub_eq h1 h0] at hx⟩
  · rintro ⟨h1, h0, hx⟩; exact ⟨h1, h0, by rwa [hsub_eq h1 h0]⟩

private lemma eval_sumElim_finTwo_monomial [CommSemiring R]
    (m : Fin 2 ⊕ ι →₀ ℕ) (c : R)
    (hm0 : m (.inl 0) ≤ 1) (hm1 : m (.inl 1) ≤ 1) (u v : R) (z : ι → R) :
    (monomial m c).eval (Sum.elim ![u, v] z) =
      (monomial m c).eval (Sum.elim (fun _ ↦ 0) z) +
        u * (pderiv (.inl 0) (monomial m c)).eval (Sum.elim (fun _ ↦ 0) z) +
        v * (pderiv (.inl 1) (monomial m c)).eval (Sum.elim (fun _ ↦ 0) z) +
        u * v * (pderiv (.inl 0) (pderiv (.inl 1) (monomial m c))).eval
          (Sum.elim (fun _ ↦ 0) z) := by
  classical
  set T : R := ∏ x ∈ (m.support.erase (.inl 0)).erase (.inl 1),
    (Sum.elim (fun _ : Fin 2 ↦ (0 : R)) z x) ^ m x
  have hev_uv : (monomial m c).eval (Sum.elim ![u, v] z) =
      c * (u ^ m (.inl 0) * v ^ m (.inl 1) * T) := by
    rw [eval_monomial, prod_finTwo_sumElim]
    simp [T]
  have hev_00 : (monomial m c).eval (Sum.elim (fun _ ↦ 0) z) =
      c * ((0 : R) ^ m (.inl 0) * (0 : R) ^ m (.inl 1) * T) := by
    rw [eval_monomial, prod_finTwo_sumElim]
  have htail_sub : ∀ k : Fin 2,
      (∏ x ∈ ((m - Finsupp.single (Sum.inl k : Fin 2 ⊕ ι) (1 : ℕ) : Fin 2 ⊕ ι →₀ ℕ).support.erase
          (.inl 0)).erase (.inl 1),
        (Sum.elim (fun _ : Fin 2 ↦ (0 : R)) z x) ^
          (m - Finsupp.single (Sum.inl k : Fin 2 ⊕ ι) (1 : ℕ) : Fin 2 ⊕ ι →₀ ℕ) x) = T :=
    fun k ↦ by
      rw [erase_inl_sub_single]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx1 : x ≠ .inl 1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ .inl 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hne : (Sum.inl k : Fin 2 ⊕ ι) ≠ x := by
        intro h; subst h; fin_cases k <;> simp_all
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne.symm, tsub_zero]
  have hev_p0 : (pderiv (.inl 0) (monomial m c)).eval (Sum.elim (fun _ ↦ 0) z) =
      if m (.inl 0) = 0 then 0 else c * ((0 : R) ^ m (.inl 1) * T) := by
    rw [pderiv_monomial]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm0 with h0 | h0
    · simp [h0]
    · simp only [h0, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
      rw [eval_monomial, prod_finTwo_sumElim, htail_sub 0]
      simp [Finsupp.tsub_apply, h0]
  have hev_p1 : (pderiv (.inl 1) (monomial m c)).eval (Sum.elim (fun _ ↦ 0) z) =
      if m (.inl 1) = 0 then 0 else c * ((0 : R) ^ m (.inl 0) * T) := by
    rw [pderiv_monomial]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h1 | h1
    · simp [h1]
    · simp only [h1, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
      rw [eval_monomial, prod_finTwo_sumElim, htail_sub 1]
      simp [Finsupp.tsub_apply, h1]
  have hev_p01 :
      (pderiv (.inl 0) (pderiv (.inl 1) (monomial m c))).eval (Sum.elim (fun _ ↦ 0) z) =
        if m (.inl 0) = 1 ∧ m (.inl 1) = 1 then c * T else 0 := by
    rw [pderiv_monomial, pderiv_monomial]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm0 with h0 | h0 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h1 | h1
    · simp [h0, h1]
    · simp [h0, h1, Finsupp.tsub_apply]
    · simp [h0, h1]
    · have hm_sub0 : (m - Finsupp.single (Sum.inl 1 : Fin 2 ⊕ ι) (1 : ℕ) -
          Finsupp.single (Sum.inl 0 : Fin 2 ⊕ ι) (1 : ℕ) : Fin 2 ⊕ ι →₀ ℕ) (.inl 0) = 0 := by
        simp [Finsupp.tsub_apply, h0]
      have hm_sub1 : (m - Finsupp.single (Sum.inl 1 : Fin 2 ⊕ ι) (1 : ℕ) -
          Finsupp.single (Sum.inl 0 : Fin 2 ⊕ ι) (1 : ℕ) : Fin 2 ⊕ ι →₀ ℕ) (.inl 1) = 0 := by
        simp [Finsupp.tsub_apply, h1]
      have htail2 :
          (∏ x ∈ (m.support.erase (.inl 0)).erase (.inl 1),
            (Sum.elim (fun _ : Fin 2 ↦ (0 : R)) z x) ^
              (m - Finsupp.single (Sum.inl 1 : Fin 2 ⊕ ι) (1 : ℕ) -
                Finsupp.single (Sum.inl 0 : Fin 2 ⊕ ι) (1 : ℕ) : Fin 2 ⊕ ι →₀ ℕ) x) = T := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hx1 : x ≠ .inl 1 := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ .inl 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rw [Finsupp.tsub_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne hx0, Finsupp.single_eq_of_ne hx1,
          tsub_zero, tsub_zero]
      have hsub_c : ((m - Finsupp.single (Sum.inl 1 : Fin 2 ⊕ ι) (1 : ℕ) : Fin 2 ⊕ ι →₀ ℕ)
          (.inl 0) : R) = 1 := by
        simp [Finsupp.tsub_apply, h0]
      simp only [h0, h1, and_self, ↓reduceIte, Nat.cast_one, mul_one]
      rw [eval_monomial, prod_finTwo_sumElim, hm_sub0, hm_sub1, erase_inl_sub_single,
        erase_inl_sub_single, htail2, hsub_c]
      simp only [pow_zero, one_mul, mul_one]
  rw [hev_uv, hev_00, hev_p0, hev_p1, hev_p01]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm0 with h0 | h0 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h1 | h1 <;>
    simp [h0, h1] <;> ring

private lemma eval_sumElim_finTwo_of_degreeOf_le_one [CommSemiring R]
    {P : MvPolynomial (Fin 2 ⊕ ι) R}
    (h0 : P.degreeOf (.inl 0) ≤ 1) (h1 : P.degreeOf (.inl 1) ≤ 1)
    (u v : R) (z : ι → R) :
    P.eval (Sum.elim ![u, v] z) =
      P.eval (Sum.elim (fun _ ↦ 0) z) +
        u * (pderiv (.inl 0) P).eval (Sum.elim (fun _ ↦ 0) z) +
        v * (pderiv (.inl 1) P).eval (Sum.elim (fun _ ↦ 0) z) +
        u * v * (pderiv (.inl 0) (pderiv (.inl 1) P)).eval (Sum.elim (fun _ ↦ 0) z) := by
  classical
  have hsumL : P.eval (Sum.elim ![u, v] z) =
      ∑ m ∈ P.support, (monomial m (P.coeff m)).eval (Sum.elim ![u, v] z) := by
    conv_lhs => rw [P.as_sum, eval_sum]
  have hsum0 : P.eval (Sum.elim (fun _ ↦ 0) z) =
      ∑ m ∈ P.support, (monomial m (P.coeff m)).eval (Sum.elim (fun _ ↦ 0) z) := by
    conv_lhs => rw [P.as_sum, eval_sum]
  have hsum_p0 : (pderiv (.inl 0) P).eval (Sum.elim (fun _ ↦ 0) z) =
      ∑ m ∈ P.support, (pderiv (.inl 0) (monomial m (P.coeff m))).eval
        (Sum.elim (fun _ ↦ 0) z) := by
    conv_lhs => rw [P.as_sum, map_sum, eval_sum]
  have hsum_p1 : (pderiv (.inl 1) P).eval (Sum.elim (fun _ ↦ 0) z) =
      ∑ m ∈ P.support, (pderiv (.inl 1) (monomial m (P.coeff m))).eval
        (Sum.elim (fun _ ↦ 0) z) := by
    conv_lhs => rw [P.as_sum, map_sum, eval_sum]
  have hsum_p01 : (pderiv (.inl 0) (pderiv (.inl 1) P)).eval (Sum.elim (fun _ ↦ 0) z) =
      ∑ m ∈ P.support, (pderiv (.inl 0) (pderiv (.inl 1) (monomial m (P.coeff m)))).eval
        (Sum.elim (fun _ ↦ 0) z) := by
    conv_lhs => rw [P.as_sum, map_sum, map_sum, eval_sum]
  rw [hsumL, hsum0, hsum_p0, hsum_p1, hsum_p01, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  exact eval_sumElim_finTwo_monomial m (P.coeff m) ((monomial_le_degreeOf (.inl 0) hm).trans h0)
    ((monomial_le_degreeOf (.inl 1) hm).trans h1) u v z

/-- **Asymmetric-Radius Asano–Ruelle Contraction on Open Disks**: if `0 < κ₀`, `0 < κ₁`,
`P : MvPolynomial (Fin 2 ⊕ ι) ℂ` is multiaffine in `.inl 0` and `.inl 1`, and `P.eval z ≠ 0`
whenever `‖z (.inl 0)‖ < κ₀`, `‖z (.inl 1)‖ < κ₁`, and `∀ i, ‖z (.inr i)‖ < κ`, then for
`‖w‖ < κ₀ * κ₁` and `∀ i, ‖z i‖ < κ`, `(asanoContract P).eval (Option.elim' w z) ≠ 0`.
Note that `0 < κ` is not needed separately (it follows from `hz` whenever `ι` is nonempty). -/
public theorem asanoContract_ne_zero_ball₂ {κ₀ κ₁ κ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    {P : MvPolynomial (Fin 2 ⊕ ι) ℂ}
    (h0 : P.degreeOf (.inl 0) ≤ 1) (h1 : P.degreeOf (.inl 1) ≤ 1)
    (hball : ∀ z : Fin 2 ⊕ ι → ℂ,
      ‖z (.inl 0)‖ < κ₀ → ‖z (.inl 1)‖ < κ₁ → (∀ i, ‖z (.inr i)‖ < κ) → P.eval z ≠ 0)
    {w : ℂ} (hw : ‖w‖ < κ₀ * κ₁) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < κ) :
    (asanoContract P).eval (Option.elim' w z) ≠ 0 := by
  rw [eval_asanoContract_optionElim]
  set a : ℂ := P.eval (Sum.elim (fun _ ↦ 0) z)
  set b : ℂ := (pderiv (.inl 0) P).eval (Sum.elim (fun _ ↦ 0) z)
  set c : ℂ := (pderiv (.inl 1) P).eval (Sum.elim (fun _ ↦ 0) z)
  set d : ℂ := (pderiv (.inl 0) (pderiv (.inl 1) P)).eval (Sum.elim (fun _ ↦ 0) z)
  have ha0 : a ≠ 0 := hball (Sum.elim (fun _ ↦ 0) z) (by simpa using hκ₀)
    (by simpa using hκ₁) hz
  intro heq
  have hd0 : d ≠ 0 := by
    intro hd
    rw [hd, mul_zero, add_zero] at heq
    exact ha0 heq
  set κc₀ : ℂ := (κ₀ : ℂ)
  set κc₁ : ℂ := (κ₁ : ℂ)
  set f : Polynomial ℂ :=
    Polynomial.C a + Polynomial.C (b * κc₀ + c * κc₁) * Polynomial.X +
      Polynomial.C (d * κc₀ * κc₁) * Polynomial.X ^ 2
  have hf_eval : ∀ t : ℂ, f.eval t = P.eval (Sum.elim ![κc₀ * t, κc₁ * t] z) := fun t ↦ by
    rw [eval_sumElim_finTwo_of_degreeOf_le_one h0 h1]
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    change a + (b * κc₀ + c * κc₁) * t + (d * κc₀ * κc₁) * t ^ 2 =
      a + (κc₀ * t) * b + (κc₁ * t) * c + (κc₀ * t) * (κc₁ * t) * d
    ring
  have hf_ball : ∀ t : ℂ, ‖t‖ < 1 → f.eval t ≠ 0 := fun t ht ↦ by
    rw [hf_eval]
    refine hball (Sum.elim ![κc₀ * t, κc₁ * t] z) ?_ ?_ hz
    · simp only [Sum.elim_inl, Matrix.cons_val_zero, norm_mul, κc₀, Complex.norm_of_nonneg hκ₀.le]
      nlinarith
    · simp only [Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul, κc₁,
        Complex.norm_of_nonneg hκ₁.le]
      nlinarith
  have hdκ_ne : d * κc₀ * κc₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd0 (Complex.ofReal_ne_zero.mpr hκ₀.ne'))
      (Complex.ofReal_ne_zero.mpr hκ₁.ne')
  have hf_deg : f.natDegree = 2 := by
    have hlt : (Polynomial.C a + Polynomial.C (b * κc₀ + c * κc₁) * Polynomial.X).natDegree <
        (Polynomial.C (d * κc₀ * κc₁) * Polynomial.X ^ 2).natDegree := by
      have h1 : (Polynomial.C a + Polynomial.C (b * κc₀ + c * κc₁) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp)
            ((Polynomial.natDegree_mul_le).trans
              (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])))
      have h2 : (Polynomial.C (d * κc₀ * κc₁) * Polynomial.X ^ 2).natDegree = 2 :=
        Polynomial.natDegree_C_mul_X_pow 2 _ hdκ_ne
      omega
    rw [show f = (Polynomial.C a + Polynomial.C (b * κc₀ + c * κc₁) * Polynomial.X) +
        Polynomial.C (d * κc₀ * κc₁) * Polynomial.X ^ 2 from rfl]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X_pow 2 _ hdκ_ne]
  have hf_lead : f.leadingCoeff = d * κc₀ * κc₁ := by
    rw [Polynomial.leadingCoeff, hf_deg]
    dsimp [f]
    rw [Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hsplit : f.Splits := IsAlgClosed.splits f
  have ha_prod : a = d * κc₀ * κc₁ * (f.roots.map fun r ↦ -r).prod := by
    have h0eval : f.eval 0 = a := by simp [f]
    rw [← h0eval, hsplit.eval_eq_prod_roots, hf_lead]
    simp
  have hroots_ge : ∀ r ∈ f.roots, 1 ≤ ‖r‖ := fun r hr ↦ by
    have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_deg
    have hr_ev : f.eval r = 0 := (Polynomial.mem_roots hf0).mp hr
    exact not_lt.mp fun hlt ↦ hf_ball r hlt hr_ev
  have hprod_ge : 1 ≤ ‖(f.roots.map fun r ↦ -r).prod‖ := by
    rw [Multiset.norm_prod, Multiset.map_map]
    have hge : ∀ r ∈ f.roots, 1 ≤ (norm ∘ fun r ↦ -r) r := fun r hr ↦ by
      simpa using hroots_ge r hr
    suffices hgen : ∀ s : Multiset ℂ,
        (∀ r ∈ s, 1 ≤ (norm ∘ fun r ↦ -r) r) →
          1 ≤ (s.map (norm ∘ fun r ↦ -r)).prod from hgen f.roots hge
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have hr1 := hs r (Multiset.mem_cons_self r s)
      have hs1 := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      nlinarith
  have ha_ge : ‖d‖ * (κ₀ * κ₁) ≤ ‖a‖ := by
    have hnorm : ‖a‖ = ‖d‖ * (κ₀ * κ₁) * ‖(f.roots.map fun r ↦ -r).prod‖ := by
      rw [ha_prod, norm_mul, norm_mul, norm_mul,
        show ‖κc₀‖ = κ₀ from Complex.norm_of_nonneg hκ₀.le,
        show ‖κc₁‖ = κ₁ from Complex.norm_of_nonneg hκ₁.le]
      ring
    rw [hnorm]
    exact le_mul_of_one_le_right (by positivity) hprod_ge
  have ha_lt : ‖a‖ < ‖d‖ * (κ₀ * κ₁) := by
    have ha_eq : a = -(w * d) := eq_neg_of_add_eq_zero_left heq
    rw [ha_eq, norm_neg, norm_mul, mul_comm ‖w‖ ‖d‖]
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    nlinarith
  linarith

/-- **Asano–Ruelle Contraction on Open Disks**: if `0 < κ`, `P : MvPolynomial (Fin 2 ⊕ ι) ℂ` has
`P.degreeOf (.inl 0) ≤ 1` and `P.degreeOf (.inl 1) ≤ 1`, and `∀ z, (∀ x, ‖z x‖ < κ) → P.eval z ≠ 0`,
then `(asanoContract P).eval (Option.elim' w z) ≠ 0` whenever `‖w‖ < κ ^ 2` and `∀ i, ‖z i‖ < κ`. -/
public theorem asanoContract_ne_zero_ball {κ : ℝ} (hκ : 0 < κ) {P : MvPolynomial (Fin 2 ⊕ ι) ℂ}
    (h0 : P.degreeOf (.inl 0) ≤ 1) (h1 : P.degreeOf (.inl 1) ≤ 1)
    (hball : ∀ z : Fin 2 ⊕ ι → ℂ, (∀ x, ‖z x‖ < κ) → P.eval z ≠ 0)
    {w : ℂ} (hw : ‖w‖ < κ ^ 2) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < κ) :
    (asanoContract P).eval (Option.elim' w z) ≠ 0 := by
  refine asanoContract_ne_zero_ball₂ hκ hκ h0 h1 (fun z' hz0 hz1 hzi ↦ hball z' ?_)
    (by simpa [sq] using hw) hz
  rintro (k | i)
  · fin_cases k <;> assumption
  · exact hzi i

end AsanoContraction

/-- Asano–Ruelle contraction witness (`κ = 2`) with exact radius sharpness (`‖-4‖ = 4 = 2 ^ 2`):
for `P(u, v) = (1 + u / 2)(1 + v / 2)` (which is zero-free on `‖u‖ < 2, ‖v‖ < 2`, as verified in
the proof), its contraction `asanoContract P = 1 + (1 / 4) X none` is zero-free on `‖w‖ < 4` and
vanishes at `w = -4`. -/
public theorem asanoContract_witness_ball :
    let P : MvPolynomial (Fin 2 ⊕ Empty) ℂ :=
      (1 + C (1 / 2) * X (.inl 0)) * (1 + C (1 / 2) * X (.inl 1))
    (∀ w : ℂ, ‖w‖ < 4 → (asanoContract P).eval (Option.elim' w Empty.elim) ≠ 0) ∧
      (asanoContract P).eval (Option.elim' (-4) Empty.elim) = 0 := by
  let P : MvPolynomial (Fin 2 ⊕ Empty) ℂ :=
    (1 + C (1 / 2) * X (.inl 0)) * (1 + C (1 / 2) * X (.inl 1))
  have hp0 : P.degreeOf (.inl 0) ≤ 1 := by
    refine (degreeOf_mul_le (Sum.inl 0) _ _).trans ?_
    have ha : (1 + C (1 / 2 : ℂ) * X (.inl 0) : MvPolynomial (Fin 2 ⊕ Empty) ℂ).degreeOf
        (.inl 0) ≤ 1 :=
      (degreeOf_add_le _ _ _).trans
        (max_le (by simp) ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X_self])))
    have hb : (1 + C (1 / 2 : ℂ) * X (.inl 1) : MvPolynomial (Fin 2 ⊕ Empty) ℂ).degreeOf
        (.inl 0) ≤ 0 :=
      (degreeOf_add_le _ _ _).trans
        (max_le (by simp) ((degreeOf_C_mul_le _ _ _).trans
          (by rw [degreeOf_X_of_ne (by decide)])))
    omega
  have hp1 : P.degreeOf (.inl 1) ≤ 1 := by
    refine (degreeOf_mul_le (Sum.inl 1) _ _).trans ?_
    have ha : (1 + C (1 / 2 : ℂ) * X (.inl 0) : MvPolynomial (Fin 2 ⊕ Empty) ℂ).degreeOf
        (.inl 1) ≤ 0 :=
      (degreeOf_add_le _ _ _).trans
        (max_le (by simp) ((degreeOf_C_mul_le _ _ _).trans
          (by rw [degreeOf_X_of_ne (by decide)])))
    have hb : (1 + C (1 / 2 : ℂ) * X (.inl 1) : MvPolynomial (Fin 2 ⊕ Empty) ℂ).degreeOf
        (.inl 1) ≤ 1 :=
      (degreeOf_add_le _ _ _).trans
        (max_le (by simp) ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X_self])))
    omega
  have hball : ∀ z : Fin 2 ⊕ Empty → ℂ, (∀ x, ‖z x‖ < 2) → P.eval z ≠ 0 := by
    intro z hz h0
    simp only [P, map_mul, map_add, map_one, eval_C, eval_X, mul_eq_zero] at h0
    rcases h0 with h | h
    · have hz0 : z (.inl 0) = -2 := by linear_combination 2 * h
      have hlt := hz (.inl 0)
      rw [hz0, norm_neg] at hlt; norm_num at hlt
    · have hz1 : z (.inl 1) = -2 := by linear_combination 2 * h
      have hlt := hz (.inl 1)
      rw [hz1, norm_neg] at hlt; norm_num at hlt
  refine ⟨fun w hw ↦ asanoContract_ne_zero_ball (by norm_num : (0 : ℝ) < 2) hp0 hp1 hball
    (by norm_num; exact hw) (fun i ↦ Empty.elim i), ?_⟩
  rw [eval_asanoContract_optionElim]
  have hpd : pderiv (.inl 0) (pderiv (.inl 1) P) = C (1 / 4 : ℂ) := by
    have h00 :
        pderiv (Sum.inl 0 : Fin 2 ⊕ Empty) (X (.inl 0) : MvPolynomial (Fin 2 ⊕ Empty) ℂ) = 1 :=
      pderiv_X_self _
    have h11 :
        pderiv (Sum.inl 1 : Fin 2 ⊕ Empty) (X (.inl 1) : MvPolynomial (Fin 2 ⊕ Empty) ℂ) = 1 :=
      pderiv_X_self _
    have h01 :
        pderiv (Sum.inl 0 : Fin 2 ⊕ Empty) (X (.inl 1) : MvPolynomial (Fin 2 ⊕ Empty) ℂ) = 0 :=
      pderiv_X_of_ne (by decide)
    have h10 :
        pderiv (Sum.inl 1 : Fin 2 ⊕ Empty) (X (.inl 0) : MvPolynomial (Fin 2 ⊕ Empty) ℂ) = 0 :=
      pderiv_X_of_ne (by decide)
    simp only [P, pderiv_mul, map_add, pderiv_one, pderiv_C, h10, h11, h00, h01]
    simp only [Fin.isValue, map_zero, zero_mul, mul_one, add_zero, mul_zero, one_div, zero_add]
    rw [← C_mul]
    norm_num
  rw [hpd]
  simp

end MvPolynomial
