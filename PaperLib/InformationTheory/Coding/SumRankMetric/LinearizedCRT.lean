module

public import PaperLib.InformationTheory.Coding.SumRankMetric.LinearizedPolynomial
public import PaperLib.InformationTheory.Coding.SumRankMetric.LinearizedGCD
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

import PaperLib.InformationTheory.Coding.SumRankMetric.Basic

/-!
# Effective Chinese Remainder Theorem and Subfield Coefficient Support Bounds

This module develops constructive Chinese Remainder Theorem lifting and subfield coefficient
support bounds in the noncommutative linearized polynomial ring
$\mathcal{L}_q(K/F) = K[X; \sigma_q]$:

1. **Effective Chinese Remainder Theorem**:
   Constructive two-block (`PaperLib.LinearizedPolynomial.isRightDvd_llcm_sub_crtTwo`,
   `PaperLib.LinearizedPolynomial.rmod_crtTwo_eq`), sequential $s$-block
   (`PaperLib.LinearizedPolynomial.seqLlcm`, `PaperLib.LinearizedPolynomial.crtSeqLift`,
   `PaperLib.LinearizedPolynomial.rmod_crtSeqLift_eq`), and Lagrange-form $s$-block
   (`PaperLib.LinearizedPolynomial.llcmAll`, `PaperLib.LinearizedPolynomial.llcmExcept`,
   `PaperLib.LinearizedPolynomial.crtLagrange`,
   `PaperLib.LinearizedPolynomial.rmod_crtLagrange_eq`,
   `PaperLib.LinearizedPolynomial.crtLagrange_rmod_eq`) Chinese Remainder Theorems.
2. **Coefficient support bounds over intermediate fields**:
   The $F$-linear coefficient support `PaperLib.LinearizedPolynomial.polySupport` satisfies
   $\mathrm{Supp}_F(P \cdot Q) \le \mathrm{Supp}_F(P) \cdot L$ and
   $\mathrm{Supp}_F(\mathrm{rmod}(P, B)) \le \mathrm{Supp}_F(P) \cdot L$ for $Q, B \in
   \mathcal{L}_q(L/F)$ (`PaperLib.LinearizedPolynomial.polySupport_mul_le_mul_subfield`,
   `PaperLib.LinearizedPolynomial.polySupport_rmod_le_mul_subfield`), specializing to
   $\mathrm{Supp}_F(P)$ when $L = F$.
3. **Concrete benchmark over $\mathbb{F}_2$**:
   Right coprimality of $X$ and $X - 1$ in $\mathcal{L}_2(\mathbb{F}_2/\mathbb{F}_2)$ and explicit
   two-block CRT reconstruction modulo $\mathrm{llcm}(X, X - 1) = X^2 - X$.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.LinearizedPolynomial.isRightDvd_llcm_sub_crtTwo`,
  `PaperLib.LinearizedPolynomial.rmod_crtTwo_eq`.
* `PaperLib.LinearizedPolynomial.seqLlcm`, `PaperLib.LinearizedPolynomial.seqLlcm_zero`,
  `PaperLib.LinearizedPolynomial.seqLlcm_succ`, `PaperLib.LinearizedPolynomial.isMonic_seqLlcm`,
  `PaperLib.LinearizedPolynomial.seqLlcm_ne_zero`,
  `PaperLib.LinearizedPolynomial.natDegree_seqLlcm`,
  `PaperLib.LinearizedPolynomial.crtSeqLiftFromRemainders`,
  `PaperLib.LinearizedPolynomial.crtSeqLift`,
  `PaperLib.LinearizedPolynomial.isRightDvd_sub_crtSeqLift`,
  `PaperLib.LinearizedPolynomial.rmod_crtSeqLift_eq`.
* `PaperLib.LinearizedPolynomial.llcmFinset`, `PaperLib.LinearizedPolynomial.llcmFinset_def`,
  `PaperLib.LinearizedPolynomial.isMonic_llcmFinset`,
  `PaperLib.LinearizedPolynomial.isRightDvd_llcmFinset`,
  `PaperLib.LinearizedPolynomial.llcmFinset_isRightDvd`, `PaperLib.LinearizedPolynomial.llcmAll`,
  `PaperLib.LinearizedPolynomial.llcmAll_def`, `PaperLib.LinearizedPolynomial.llcmExcept`,
  `PaperLib.LinearizedPolynomial.llcmExcept_def`, `PaperLib.LinearizedPolynomial.isMonic_llcmAll`,
  `PaperLib.LinearizedPolynomial.llcmAll_ne_zero`,
  `PaperLib.LinearizedPolynomial.isMonic_llcmExcept`,
  `PaperLib.LinearizedPolynomial.llcmExcept_ne_zero`,
  `PaperLib.LinearizedPolynomial.isRightDvd_llcmAll`,
  `PaperLib.LinearizedPolynomial.llcmAll_isRightDvd`,
  `PaperLib.LinearizedPolynomial.isRightDvd_llcmExcept`,
  `PaperLib.LinearizedPolynomial.natDegree_llcmAll_of_isRightCoprime`,
  `PaperLib.LinearizedPolynomial.crtLagrangeLift`,
  `PaperLib.LinearizedPolynomial.crtLagrangeLift_def`,
  `PaperLib.LinearizedPolynomial.crtLagrange`, `PaperLib.LinearizedPolynomial.crtLagrange_def`,
  `PaperLib.LinearizedPolynomial.isRightDvd_sub_crtLagrangeLift`,
  `PaperLib.LinearizedPolynomial.isRightDvd_llcmAll_sub_crtLagrangeLift`,
  `PaperLib.LinearizedPolynomial.rmod_crtLagrange_eq`,
  `PaperLib.LinearizedPolynomial.crtLagrange_rmod_eq`.
* `PaperLib.LinearizedPolynomial.polySupport`, `PaperLib.LinearizedPolynomial.polySupport_def`,
  `PaperLib.LinearizedPolynomial.coeff_mem_polySupport`,
  `PaperLib.LinearizedPolynomial.polySupport_zero`,
  `PaperLib.LinearizedPolynomial.polySupport_add_le`,
  `PaperLib.LinearizedPolynomial.polySupport_neg`,
  `PaperLib.LinearizedPolynomial.polySupport_sub_le`,
  `PaperLib.LinearizedPolynomial.mapSubfield_llcmFinset`,
  `PaperLib.LinearizedPolynomial.mapSubfield_llcmExcept`,
  `PaperLib.LinearizedPolynomial.polySupport_mul_le_mul_subfield`,
  `PaperLib.LinearizedPolynomial.polySupport_rmod_le_mul_subfield`,
  `PaperLib.LinearizedPolynomial.polySupport_mul_le_base`,
  `PaperLib.LinearizedPolynomial.polySupport_rmod_le_base`.
* `PaperLib.LinearizedPolynomial.rgcd_X_X_sub_one_zmod_two`,
  `PaperLib.LinearizedPolynomial.isRightCoprime_X_X_sub_one_zmod_two`,
  `PaperLib.LinearizedPolynomial.llcm_X_X_sub_one_zmod_two`,
  `PaperLib.LinearizedPolynomial.crtTwo_X_X_sub_one_zmod_two`.
-/

public section

namespace PaperLib.LinearizedPolynomial

open TauCeti.OreExtension

/-! ### 1. Effective Chinese Remainder Theorem (two-block, sequential, and Lagrange-form) -/

section EffectiveCRT
variable {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]
  {q : ℕ} [NeZero q] [IsFrobeniusPower F K q]

private lemma natDegree_neg_eq (P : QPoly F K q) : (-P).natDegree = P.natDegree := by
  apply le_antisymm <;> refine natDegree_le_iff.mpr fun i hi ↦ ?_
  · simp [coeff_eq_zero_of_natDegree_lt hi]
  · have h0 := coeff_eq_zero_of_natDegree_lt hi; simp only [coeff_neg, neg_eq_zero] at h0; exact h0

private lemma eq_C_of_natDegree_eq_zero {P : QPoly F K q} (h : P.natDegree = 0) :
    P = C (P.coeff 0) := by
  ext i; rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [coeff_C, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hi.ne',
      coeff_eq_zero_of_natDegree_lt (h ▸ hi)]

private lemma eq_one_of_isMonic_of_natDegree_eq_zero {P : QPoly F K q}
    (hm : IsMonic P) (hd : P.natDegree = 0) : P = 1 := by
  rw [eq_C_of_natDegree_eq_zero hd, ← C_one]; congr 1
  rw [isMonic_iff, leadingCoeff_def, hd] at hm; exact hm

private lemma eq_of_isMonic_of_isRightDvd_of_natDegree_eq {G₁ G₂ : QPoly F K q}
    (h₁ : IsMonic G₁) (h₂ : IsMonic G₂) (hdvd : IsRightDvd G₁ G₂)
    (hdeg : G₁.natDegree = G₂.natDegree) : G₁ = G₂ := by
  rcases (isRightDvd_iff G₁ G₂).mp hdvd with ⟨Q, rfl⟩
  have hQ : Q ≠ 0 := left_ne_zero_of_mul h₂.ne_zero
  have hdegQ : Q.natDegree = 0 := by
    have hmul := natDegree_mul frobeniusAlgHom_injective hQ h₁.ne_zero; omega
  have hmQ : IsMonic Q := by
    have hlc := leadingCoeff_mul frobeniusAlgHom_injective Q G₁
    rw [(isMonic_iff (Q * G₁)).mp h₂, (isMonic_iff G₁).mp h₁,
      Function.iterate_fixed (map_one _) _, mul_one] at hlc
    rw [isMonic_iff]; exact hlc.symm
  rw [eq_one_of_isMonic_of_natDegree_eq_zero hmQ hdegQ, one_mul]

private lemma IsRightDvd.trans {A B C : QPoly F K q}
    (hAB : IsRightDvd A B) (hBC : IsRightDvd B C) : IsRightDvd A C := by
  rw [isRightDvd_iff] at hAB hBC ⊢
  rcases hAB with ⟨Q₁, rfl⟩; rcases hBC with ⟨Q₂, rfl⟩; exact ⟨Q₂ * Q₁, (mul_assoc Q₂ Q₁ A).symm⟩

private lemma IsRightDvd.add {D A B : QPoly F K q}
    (hA : IsRightDvd D A) (hB : IsRightDvd D B) : IsRightDvd D (A + B) := by
  rw [isRightDvd_iff] at hA hB ⊢
  rcases hA with ⟨Q₁, rfl⟩; rcases hB with ⟨Q₂, rfl⟩; exact ⟨Q₁ + Q₂, (add_mul Q₁ Q₂ D).symm⟩

private lemma IsRightDvd.neg {D A : QPoly F K q} (hA : IsRightDvd D A) : IsRightDvd D (-A) := by
  rw [isRightDvd_iff] at hA ⊢; rcases hA with ⟨Q, rfl⟩; exact ⟨-Q, (neg_mul Q D).symm⟩

private lemma IsRightDvd.sub {D A B : QPoly F K q}
    (hA : IsRightDvd D A) (hB : IsRightDvd D B) : IsRightDvd D (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

private lemma IsRightDvd.mul_left_of_isRightDvd (R : QPoly F K q) {D A : QPoly F K q}
    (hA : IsRightDvd D A) : IsRightDvd D (R * A) := by
  rw [isRightDvd_iff] at hA ⊢; rcases hA with ⟨Q, rfl⟩; exact ⟨R * Q, (mul_assoc R Q D).symm⟩

private lemma IsRightDvd.sum {ι : Type*} (s : Finset ι) (f : ι → QPoly F K q)
    (D : QPoly F K q) (h : ∀ i ∈ s, IsRightDvd D (f i)) : IsRightDvd D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isRightDvd_zero D
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma IsRightDvd.rmod_eq {D A B : QPoly F K q}
    (h : IsRightDvd D (A - B)) : rmod A D = rmod B D := by
  have h0 : rmod (A - B) D = 0 := (isRightDvd_iff_rmod_eq_zero D (A - B)).mp h
  by_cases hD : D = 0
  · subst hD
    have hA0 : rmod A (0 : QPoly F K q) = A := by simpa using rdiv_mul_add_rmod A 0
    have hB0 : rmod B (0 : QPoly F K q) = B := by simpa using rdiv_mul_add_rmod B 0
    have hAB0 : rmod (A - B) (0 : QPoly F K q) = A - B := by
      simpa using rdiv_mul_add_rmod (A - B) 0
    rw [hAB0] at h0; rw [hA0, hB0]; exact sub_eq_zero.mp h0
  · rw [sub_eq_add_neg, rmod_add hD, ← neg_one_smul K B, rmod_smul hD, neg_one_smul,
      ← sub_eq_add_neg, sub_eq_zero] at h0; exact h0

private lemma isRightDvd_self_sub_rmod (A B : QPoly F K q) : IsRightDvd B (A - rmod A B) :=
  (isRightDvd_iff B (A - rmod A B)).mpr ⟨rdiv A B, (eq_sub_of_add_eq (rdiv_mul_add_rmod A B)).symm⟩

private lemma rmod_of_mem_degreeLt {B g : QPoly F K q}
    (hg : g ∈ degreeLt F K q B.natDegree) : rmod g B = g := by
  rw [mem_degreeLt_iff] at hg
  rcases hg with rfl | hlt
  · exact rmod_zero B
  · exact rmod_of_natDegree_lt hlt

private lemma crtTwo_sub_left {f₁ f₂ S₁ S₂ r₁ r₂ : QPoly F K q}
    (hbez : S₁ * f₁ + S₂ * f₂ = 1) :
    IsRightDvd f₁ ((r₂ * S₁ * f₁ + r₁ * S₂ * f₂) - r₁) := by
  rw [isRightDvd_iff]; refine ⟨r₂ * S₁ - r₁ * S₁, ?_⟩
  have hS₂ : S₂ * f₂ = 1 - S₁ * f₁ := eq_sub_of_add_eq' hbez
  calc
    (r₂ * S₁ * f₁ + r₁ * S₂ * f₂) - r₁ =
        r₂ * S₁ * f₁ + r₁ * (S₂ * f₂) - r₁ := by rw [mul_assoc r₁ S₂ f₂]
    _ = r₂ * S₁ * f₁ + r₁ * (1 - S₁ * f₁) - r₁ := by rw [hS₂]
    _ = (r₂ * S₁ - r₁ * S₁) * f₁ := by
      rw [mul_sub, mul_one, ← mul_assoc r₁ S₁ f₁, sub_mul]; abel

private lemma crtTwo_sub_right {f₁ f₂ S₁ S₂ r₁ r₂ : QPoly F K q}
    (hbez : S₁ * f₁ + S₂ * f₂ = 1) :
    IsRightDvd f₂ ((r₂ * S₁ * f₁ + r₁ * S₂ * f₂) - r₂) := by
  rw [isRightDvd_iff]; refine ⟨r₁ * S₂ - r₂ * S₂, ?_⟩
  have hS₁ : S₁ * f₁ = 1 - S₂ * f₂ := eq_sub_of_add_eq hbez
  calc
    (r₂ * S₁ * f₁ + r₁ * S₂ * f₂) - r₂ =
        r₂ * (S₁ * f₁) + r₁ * S₂ * f₂ - r₂ := by rw [mul_assoc r₂ S₁ f₁]
    _ = r₂ * (1 - S₂ * f₂) + r₁ * S₂ * f₂ - r₂ := by rw [hS₁]
    _ = (r₁ * S₂ - r₂ * S₂) * f₂ := by
      rw [mul_sub, mul_one, ← mul_assoc r₂ S₂ f₂, sub_mul]; abel

/-- **Two-block effective CRT (divisibility)**: for $S_1 f_1 + S_2 f_2 = 1$,
$\mathrm{llcm}(f_1, f_2)$ divides
$g - (\mathrm{rmod}(g, f_2) S_1 f_1 + \mathrm{rmod}(g, f_1) S_2 f_2)$ on the right. -/
theorem isRightDvd_llcm_sub_crtTwo {f₁ f₂ S₁ S₂ : QPoly F K q}
    (hbez : S₁ * f₁ + S₂ * f₂ = 1) (g : QPoly F K q) :
    IsRightDvd (llcm f₁ f₂) (g - (rmod g f₂ * S₁ * f₁ + rmod g f₁ * S₂ * f₂)) := by
  refine llcm_isRightDvd ?_ ?_
  · have h1 := (isRightDvd_self_sub_rmod g f₁).sub (crtTwo_sub_left (r₁ := rmod g f₁)
      (r₂ := rmod g f₂) hbez)
    have heq : (g - rmod g f₁) - ((rmod g f₂ * S₁ * f₁ + rmod g f₁ * S₂ * f₂) - rmod g f₁) =
        g - (rmod g f₂ * S₁ * f₁ + rmod g f₁ * S₂ * f₂) := by abel
    rwa [heq] at h1
  · have h2 := (isRightDvd_self_sub_rmod g f₂).sub (crtTwo_sub_right (r₁ := rmod g f₁)
      (r₂ := rmod g f₂) hbez)
    have heq : (g - rmod g f₂) - ((rmod g f₂ * S₁ * f₁ + rmod g f₁ * S₂ * f₂) - rmod g f₂) =
        g - (rmod g f₂ * S₁ * f₁ + rmod g f₁ * S₂ * f₂) := by abel
    rwa [heq] at h2

/-- **Two-block effective CRT (reconstruction)**: for nonzero right-coprime $f_1, f_2$ with
$S_1 f_1 + S_2 f_2 = 1$ and $g \in \mathcal{L}_q^{<\deg f_1 + \deg f_2}(K/F)$,
$\mathrm{rmod}(\mathrm{rmod}(g, f_2) S_1 f_1 + \mathrm{rmod}(g, f_1) S_2 f_2,\,
\mathrm{llcm}(f_1, f_2)) = g$. -/
theorem rmod_crtTwo_eq {f₁ f₂ S₁ S₂ : QPoly F K q} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hcop : IsRightCoprime f₁ f₂) (hbez : S₁ * f₁ + S₂ * f₂ = 1)
    {g : QPoly F K q} (hg : g ∈ degreeLt F K q (f₁.natDegree + f₂.natDegree)) :
    rmod (rmod g f₂ * S₁ * f₁ + rmod g f₁ * S₂ * f₂) (llcm f₁ f₂) = g := by
  have heq := (isRightDvd_llcm_sub_crtTwo hbez g).rmod_eq.symm
  rw [heq]; refine rmod_of_mem_degreeLt ?_
  rwa [natDegree_llcm_of_isRightCoprime hf₁ hf₂ hcop]

/-- Sequential monic left LCM $M_k = \mathrm{llcm}(f_0, \dots, f_k)$ of a tuple
$f : \mathrm{Fin}\, s \to \mathcal{L}_q(K/F)$. -/
noncomputable def seqLlcm {s : ℕ} (f : Fin s → QPoly F K q) : ℕ → QPoly F K q
  | 0 => if h0 : 0 < s then C (f ⟨0, h0⟩).leadingCoeff⁻¹ * f ⟨0, h0⟩ else 1
  | k + 1 => if hk : k + 1 < s then llcm (seqLlcm f k) (f ⟨k + 1, hk⟩) else seqLlcm f k

theorem seqLlcm_zero {s : ℕ} (f : Fin s → QPoly F K q) (h0 : 0 < s) :
    seqLlcm f 0 = C (f ⟨0, h0⟩).leadingCoeff⁻¹ * f ⟨0, h0⟩ := by
  simp [seqLlcm, h0]

theorem seqLlcm_succ {s : ℕ} (f : Fin s → QPoly F K q) (k : ℕ) (hk : k + 1 < s) :
    seqLlcm f (k + 1) = llcm (seqLlcm f k) (f ⟨k + 1, hk⟩) := by
  simp [seqLlcm, hk]

/-- Every prefix `seqLlcm f k` ($k < s$) of nonzero polynomials is monic. -/
theorem isMonic_seqLlcm {s : ℕ} {f : Fin s → QPoly F K q} (hf : ∀ i, f i ≠ 0) :
    ∀ k : ℕ, k < s → IsMonic (seqLlcm f k)
  | 0, hk => by
    rw [seqLlcm_zero f hk]; have h0 := hf ⟨0, hk⟩
    have hlc : (f ⟨0, hk⟩).leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr h0
    rw [isMonic_iff, leadingCoeff_mul frobeniusAlgHom_injective, leadingCoeff_C, natDegree_C,
      Function.iterate_zero_apply, inv_mul_cancel₀ hlc]
  | k + 1, hk => by
    rw [seqLlcm_succ f k hk]
    exact isMonic_llcm (isMonic_seqLlcm hf k (Nat.lt_of_succ_lt hk)).ne_zero (hf ⟨k + 1, hk⟩)

theorem seqLlcm_ne_zero {s : ℕ} {f : Fin s → QPoly F K q} (hf : ∀ i, f i ≠ 0)
    (k : ℕ) (hk : k < s) : seqLlcm f k ≠ 0 :=
  (isMonic_seqLlcm hf k hk).ne_zero

/-- Under sequential right coprimality, $\deg M_k = \sum_{j = 0}^k \deg f_j$. -/
theorem natDegree_seqLlcm {s : ℕ} (hs : 0 < s) {f : Fin s → QPoly F K q} (hf : ∀ i, f i ≠ 0)
    (hcop : ∀ (k : ℕ) (hk : k + 1 < s), IsRightCoprime (seqLlcm f k) (f ⟨k + 1, hk⟩)) :
    (seqLlcm f (s - 1)).natDegree = ∑ i : Fin s, (f i).natDegree := by
  suffices h : ∀ (k : ℕ), k < s →
      (seqLlcm f k).natDegree = ∑ j ∈ Finset.range (k + 1),
        if hj : j < s then (f ⟨j, hj⟩).natDegree else 0 by
    have hs1 : s - 1 + 1 = s := by omega
    rw [h (s - 1) (Nat.sub_lt hs zero_lt_one), hs1,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < s then (f ⟨j, hj⟩).natDegree else 0) s]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  intro k; induction k with
  | zero =>
    intro hk; rw [seqLlcm_zero f hk, Finset.range_one, Finset.sum_singleton]; split_ifs
    have h0 := hf ⟨0, hk⟩
    have hlc : (f ⟨0, hk⟩).leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr h0
    have hC : (C (f ⟨0, hk⟩).leadingCoeff⁻¹ : QPoly F K q) ≠ 0 := fun hC0 ↦
      inv_ne_zero hlc (by simpa using congrArg leadingCoeff hC0)
    rw [natDegree_mul frobeniusAlgHom_injective hC h0, natDegree_C, zero_add]
  | succ k ih =>
    intro hk; rw [seqLlcm_succ f k hk,
      natDegree_llcm_of_isRightCoprime (seqLlcm_ne_zero hf k (Nat.lt_of_succ_lt hk))
        (hf ⟨k + 1, hk⟩) (hcop k hk),
      ih (Nat.lt_of_succ_lt hk),
      Finset.sum_range_succ (fun j ↦ if hj : j < s then (f ⟨j, hj⟩).natDegree else 0) (k + 1),
      dite_eq_left hk]

/-- Iterative sequential CRT lift $g_k$ from a tuple of remainders $r : \mathrm{Fin}\, s \to
\mathcal{L}_q(K/F)$. -/
noncomputable def crtSeqLiftFromRemainders {s : ℕ} (f r : Fin s → QPoly F K q) :
    ℕ → QPoly F K q
  | 0 => if h0 : 0 < s then r ⟨0, h0⟩ else 0
  | k + 1 =>
    if hk : k + 1 < s then
      r ⟨k + 1, hk⟩ * bezoutLeft (seqLlcm f k) (f ⟨k + 1, hk⟩) * seqLlcm f k +
        crtSeqLiftFromRemainders f r k * bezoutRight (seqLlcm f k) (f ⟨k + 1, hk⟩) *
          f ⟨k + 1, hk⟩
    else crtSeqLiftFromRemainders f r k

/-- Sequential $s$-block CRT lift $\mathrm{crtSeqLift}(f, g) = g_{s-1}$ for
$g \in \mathcal{L}_q(K/F)$. -/
noncomputable def crtSeqLift {s : ℕ} (f : Fin s → QPoly F K q) (g : QPoly F K q) : QPoly F K q :=
  crtSeqLiftFromRemainders f (fun i ↦ rmod g (f i)) (s - 1)

private lemma isRightDvd_seqLlcm_sub_crtSeqLift {s : ℕ} {f : Fin s → QPoly F K q}
    (hcop : ∀ (k : ℕ) (hk : k + 1 < s), IsRightCoprime (seqLlcm f k) (f ⟨k + 1, hk⟩))
    (g : QPoly F K q) :
    ∀ (k : ℕ), k < s →
      IsRightDvd (seqLlcm f k) (g - crtSeqLiftFromRemainders f (fun i ↦ rmod g (f i)) k)
  | 0, hk => by
    rw [seqLlcm_zero f hk]; simp only [crtSeqLiftFromRemainders, hk, ↓reduceDIte]
    rcases (isRightDvd_iff (f ⟨0, hk⟩) (g - rmod g (f ⟨0, hk⟩))).mp
      (isRightDvd_self_sub_rmod g (f ⟨0, hk⟩)) with ⟨Q, hQ⟩
    rw [isRightDvd_iff]
    refine ⟨Q * C (f ⟨0, hk⟩).leadingCoeff, ?_⟩
    by_cases h0 : f ⟨0, hk⟩ = 0
    · rw [h0] at hQ ⊢; rw [mul_zero] at hQ; rw [mul_zero, mul_zero]; exact hQ
    · have hlc : (f ⟨0, hk⟩).leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr h0
      calc
        g - rmod g (f ⟨0, hk⟩) = Q * f ⟨0, hk⟩ := hQ
        _ = Q * (C (f ⟨0, hk⟩).leadingCoeff *
              (C (f ⟨0, hk⟩).leadingCoeff⁻¹ * f ⟨0, hk⟩)) := by
          rw [← mul_assoc (C _), ← C_mul, mul_inv_cancel₀ hlc, C_one, one_mul]
        _ = Q * C (f ⟨0, hk⟩).leadingCoeff *
              (C (f ⟨0, hk⟩).leadingCoeff⁻¹ * f ⟨0, hk⟩) := by rw [mul_assoc]
  | k + 1, hk => by
    rw [seqLlcm_succ f k hk]; simp only [crtSeqLiftFromRemainders, hk, ↓reduceDIte]
    have hbez : bezoutLeft (seqLlcm f k) (f ⟨k + 1, hk⟩) * seqLlcm f k +
        bezoutRight (seqLlcm f k) (f ⟨k + 1, hk⟩) * f ⟨k + 1, hk⟩ = 1 :=
      (bezoutLeft_mul_add_bezoutRight_mul _ _).trans
        ((isRightCoprime_iff _ _).mp (hcop k hk))
    have ih := isRightDvd_seqLlcm_sub_crtSeqLift hcop g k (Nat.lt_of_succ_lt hk)
    refine llcm_isRightDvd ?_ ?_
    · have h1 := ih.sub (crtTwo_sub_left
        (f₁ := seqLlcm f k) (f₂ := f ⟨k + 1, hk⟩)
        (r₁ := crtSeqLiftFromRemainders f (fun i ↦ rmod g (f i)) k)
        (r₂ := rmod g (f ⟨k + 1, hk⟩)) hbez)
      have heq : (g - crtSeqLiftFromRemainders f (fun i ↦ rmod g (f i)) k) -
          ((rmod g (f ⟨k + 1, hk⟩) * bezoutLeft (seqLlcm f k) (f ⟨k + 1, hk⟩) * seqLlcm f k +
            crtSeqLiftFromRemainders f (fun i ↦ rmod g (f i)) k *
              bezoutRight (seqLlcm f k) (f ⟨k + 1, hk⟩) * f ⟨k + 1, hk⟩) -
           crtSeqLiftFromRemainders f (fun i ↦ rmod g (f i)) k) =
          g - (rmod g (f ⟨k + 1, hk⟩) * bezoutLeft (seqLlcm f k) (f ⟨k + 1, hk⟩) * seqLlcm f k +
            crtSeqLiftFromRemainders f (fun i ↦ rmod g (f i)) k *
              bezoutRight (seqLlcm f k) (f ⟨k + 1, hk⟩) * f ⟨k + 1, hk⟩) := by abel
      rwa [heq] at h1
    · have h2 := (isRightDvd_self_sub_rmod g (f ⟨k + 1, hk⟩)).sub (crtTwo_sub_right
        (f₁ := seqLlcm f k) (f₂ := f ⟨k + 1, hk⟩)
        (r₁ := crtSeqLiftFromRemainders f (fun i ↦ rmod g (f i)) k)
        (r₂ := rmod g (f ⟨k + 1, hk⟩)) hbez)
      have heq : (g - rmod g (f ⟨k + 1, hk⟩)) -
          ((rmod g (f ⟨k + 1, hk⟩) * bezoutLeft (seqLlcm f k) (f ⟨k + 1, hk⟩) * seqLlcm f k +
            crtSeqLiftFromRemainders f (fun i ↦ rmod g (f i)) k *
              bezoutRight (seqLlcm f k) (f ⟨k + 1, hk⟩) * f ⟨k + 1, hk⟩) -
           rmod g (f ⟨k + 1, hk⟩)) =
          g - (rmod g (f ⟨k + 1, hk⟩) * bezoutLeft (seqLlcm f k) (f ⟨k + 1, hk⟩) * seqLlcm f k +
            crtSeqLiftFromRemainders f (fun i ↦ rmod g (f i)) k *
              bezoutRight (seqLlcm f k) (f ⟨k + 1, hk⟩) * f ⟨k + 1, hk⟩) := by abel
      rwa [heq] at h2

/-- **Sequential $s$-block effective CRT (divisibility)**: under sequential right coprimality,
$M_{s-1}$ divides $g - \mathrm{crtSeqLift}(f, g)$ on the right. -/
theorem isRightDvd_sub_crtSeqLift {s : ℕ} (hs : 0 < s) {f : Fin s → QPoly F K q}
    (hcop : ∀ (k : ℕ) (hk : k + 1 < s), IsRightCoprime (seqLlcm f k) (f ⟨k + 1, hk⟩))
    (g : QPoly F K q) :
    IsRightDvd (seqLlcm f (s - 1)) (g - crtSeqLift f g) :=
  isRightDvd_seqLlcm_sub_crtSeqLift hcop g (s - 1) (Nat.sub_lt hs zero_lt_one)

/-- **Sequential $s$-block effective CRT (reconstruction)**: for
$g \in \mathcal{L}_q^{<\sum_i \deg f_i}(K/F)$,
$\mathrm{rmod}(\mathrm{crtSeqLift}(f, g), M_{s-1}) = g$. -/
theorem rmod_crtSeqLift_eq {s : ℕ} (hs : 0 < s) {f : Fin s → QPoly F K q}
    (hf : ∀ i, f i ≠ 0)
    (hcop : ∀ (k : ℕ) (hk : k + 1 < s), IsRightCoprime (seqLlcm f k) (f ⟨k + 1, hk⟩))
    {g : QPoly F K q} (hg : g ∈ degreeLt F K q (∑ i : Fin s, (f i).natDegree)) :
    rmod (crtSeqLift f g) (seqLlcm f (s - 1)) = g := by
  rw [(isRightDvd_sub_crtSeqLift hs hcop g).rmod_eq.symm]
  refine rmod_of_mem_degreeLt ?_
  rwa [natDegree_seqLlcm hs hf hcop]

private lemma llcm_assoc (A B C : QPoly F K q) : llcm (llcm A B) C = llcm A (llcm B C) := by
  by_cases hA : A = 0; · subst hA; simp
  by_cases hB : B = 0; · subst hB; simp
  by_cases hC : C = 0; · subst hC; simp
  have hAB : llcm A B ≠ 0 := llcm_ne_zero hA hB
  have hBC : llcm B C ≠ 0 := llcm_ne_zero hB hC
  exact (isMonic_llcm hAB hC).eq_of_isRightDvd (isMonic_llcm hA hBC)
    (llcm_isRightDvd
      (llcm_isRightDvd (left_isRightDvd_llcm A (llcm B C))
        ((left_isRightDvd_llcm B C).trans (right_isRightDvd_llcm A (llcm B C))))
      ((right_isRightDvd_llcm B C).trans (right_isRightDvd_llcm A (llcm B C))))
    (llcm_isRightDvd
      ((left_isRightDvd_llcm A B).trans (left_isRightDvd_llcm (llcm A B) C))
      (llcm_isRightDvd
        ((right_isRightDvd_llcm A B).trans (left_isRightDvd_llcm (llcm A B) C))
        (right_isRightDvd_llcm (llcm A B) C)))

scoped instance instStdCommutativeLlcm :
    Std.Commutative (llcm (F := F) (K := K) (q := q)) := ⟨llcm_comm⟩

scoped instance instStdAssociativeLlcm :
    Std.Associative (llcm (F := F) (K := K) (q := q)) := ⟨llcm_assoc⟩

/-- Iterated monic left least common multiple over a finite set of indices. -/
@[expose] noncomputable def llcmFinset {ι : Type*}
    (S : Finset ι) (f : ι → QPoly F K q) : QPoly F K q :=
  S.fold llcm 1 f

/-- Unfolding lemma for `llcmFinset`. -/
theorem llcmFinset_def {ι : Type*} (S : Finset ι) (f : ι → QPoly F K q) :
    llcmFinset S f = S.fold llcm 1 f := rfl

private lemma llcm_one_left_of_isMonic {P : QPoly F K q} (hm : IsMonic P) : llcm 1 P = P :=
  (isMonic_llcm one_ne_zero hm.ne_zero).eq_of_isRightDvd hm
    (llcm_isRightDvd ((isRightDvd_iff 1 P).mpr ⟨P, (mul_one P).symm⟩) (isRightDvd_refl P))
    (right_isRightDvd_llcm 1 P)

/-- `llcmFinset S f` is monic whenever every $f_i$ ($i \in S$) is nonzero. -/
theorem isMonic_llcmFinset {ι : Type*} {S : Finset ι}
    {f : ι → QPoly F K q} (hf : ∀ i ∈ S, f i ≠ 0) : IsMonic (llcmFinset S f) := by
  classical
  induction S using Finset.induction_on with
  | empty => dsimp only [llcmFinset]; simp
  | @insert a S ha ih =>
    dsimp only [llcmFinset]; rw [Finset.fold_insert ha]
    exact isMonic_llcm (hf a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).ne_zero

/-- For every $i \in S$, $f_i$ divides `llcmFinset S f` on the right. -/
theorem isRightDvd_llcmFinset {ι : Type*} {S : Finset ι}
    {f : ι → QPoly F K q} {i : ι} (hi : i ∈ S) : IsRightDvd (f i) (llcmFinset S f) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | @insert a S ha ih =>
    dsimp only [llcmFinset]; rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact left_isRightDvd_llcm (f i) (llcmFinset S f)
    · exact (ih hiS).trans (right_isRightDvd_llcm (f a) (llcmFinset S f))

/-- Universal property of `llcmFinset`: `llcmFinset S f` divides any common right multiple of
$\{f_i \mid i \in S\}$ on the right. -/
theorem llcmFinset_isRightDvd {ι : Type*} {S : Finset ι}
    {f : ι → QPoly F K q} {M : QPoly F K q} (hM : ∀ i ∈ S, IsRightDvd (f i) M) :
    IsRightDvd (llcmFinset S f) M := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    dsimp only [llcmFinset]; simp only [Finset.fold_empty]
    exact (isRightDvd_iff 1 M).mpr ⟨M, (mul_one M).symm⟩
  | @insert a S ha ih =>
    dsimp only [llcmFinset]; rw [Finset.fold_insert ha]
    exact llcm_isRightDvd (hM a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

private lemma llcm_llcmFinset_erase {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {f : ι → QPoly F K q} (hf : ∀ j ∈ S, f j ≠ 0) {i : ι} (hi : i ∈ S) :
    llcm (f i) (llcmFinset (S.erase i) f) = llcmFinset S f := by
  have hmL : IsMonic (llcm (f i) (llcmFinset (S.erase i) f)) :=
    isMonic_llcm (hf i hi)
      (isMonic_llcmFinset fun j hj ↦ hf j (Finset.mem_of_mem_erase hj)).ne_zero
  have hmR : IsMonic (llcmFinset S f) := isMonic_llcmFinset hf
  have h12 : IsRightDvd (llcm (f i) (llcmFinset (S.erase i) f)) (llcmFinset S f) :=
    llcm_isRightDvd (isRightDvd_llcmFinset (f := f) hi)
      (llcmFinset_isRightDvd fun j hj ↦ isRightDvd_llcmFinset (f := f) (Finset.mem_of_mem_erase hj))
  have h21 : IsRightDvd (llcmFinset S f) (llcm (f i) (llcmFinset (S.erase i) f)) :=
    llcmFinset_isRightDvd fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; exact left_isRightDvd_llcm _ _
      · exact (isRightDvd_llcmFinset (f := f) (Finset.mem_erase.mpr ⟨hji, hj⟩)).trans
          (right_isRightDvd_llcm _ _)
  exact hmL.eq_of_isRightDvd hmR h12 h21

/-- Total monic left least common multiple
$\mathrm{llcmAll}(f) = \mathrm{llcm}_{i \in \mathrm{Fin}\, s} f_i$. -/
@[expose] noncomputable def llcmAll {s : ℕ} (f : Fin s → QPoly F K q) : QPoly F K q :=
  llcmFinset Finset.univ f

/-- Unfolding lemma for `llcmAll`. -/
theorem llcmAll_def {s : ℕ} (f : Fin s → QPoly F K q) :
    llcmAll f = llcmFinset Finset.univ f := rfl

/-- Punctured monic left least common multiple
$\mathrm{llcmExcept}(f, i) = \mathrm{llcm}_{j \neq i} f_j$. -/
@[expose] noncomputable def llcmExcept {s : ℕ} (f : Fin s → QPoly F K q) (i : Fin s) :
    QPoly F K q :=
  llcmFinset (Finset.univ.erase i) f

/-- Unfolding lemma for `llcmExcept`. -/
theorem llcmExcept_def {s : ℕ} (f : Fin s → QPoly F K q) (i : Fin s) :
    llcmExcept f i = llcmFinset (Finset.univ.erase i) f := rfl

theorem isMonic_llcmAll {s : ℕ} {f : Fin s → QPoly F K q} (hf : ∀ i, f i ≠ 0) :
    IsMonic (llcmAll f) := isMonic_llcmFinset fun i _ ↦ hf i

theorem llcmAll_ne_zero {s : ℕ} {f : Fin s → QPoly F K q} (hf : ∀ i, f i ≠ 0) :
    llcmAll f ≠ 0 := (isMonic_llcmAll hf).ne_zero

theorem isMonic_llcmExcept {s : ℕ} {f : Fin s → QPoly F K q} (hf : ∀ i, f i ≠ 0) (i : Fin s) :
    IsMonic (llcmExcept f i) := isMonic_llcmFinset fun j _ ↦ hf j

theorem llcmExcept_ne_zero {s : ℕ} {f : Fin s → QPoly F K q} (hf : ∀ i, f i ≠ 0) (i : Fin s) :
    llcmExcept f i ≠ 0 := (isMonic_llcmExcept hf i).ne_zero

theorem isRightDvd_llcmAll {s : ℕ} (f : Fin s → QPoly F K q) (i : Fin s) :
    IsRightDvd (f i) (llcmAll f) := isRightDvd_llcmFinset (Finset.mem_univ i)

theorem llcmAll_isRightDvd {s : ℕ} {f : Fin s → QPoly F K q} {M : QPoly F K q}
    (hM : ∀ i, IsRightDvd (f i) M) : IsRightDvd (llcmAll f) M :=
  llcmFinset_isRightDvd fun i _ ↦ hM i

theorem isRightDvd_llcmExcept {s : ℕ} (f : Fin s → QPoly F K q) {i j : Fin s} (hij : j ≠ i) :
    IsRightDvd (f j) (llcmExcept f i) :=
  isRightDvd_llcmFinset (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)

private lemma natDegree_llcmFinset_of_isRightCoprime {s : ℕ} {f : Fin s → QPoly F K q}
    (hf : ∀ i, f i ≠ 0) (hcop : ∀ i, IsRightCoprime (llcmExcept f i) (f i))
    (S : Finset (Fin s)) :
    (llcmFinset S f).natDegree = ∑ i ∈ S, (f i).natDegree := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]; dsimp only [llcmFinset]; simp
  | @insert i S hi ih =>
    rw [← llcm_llcmFinset_erase (fun j _ ↦ hf j) (Finset.mem_insert_self i S),
      Finset.erase_insert hi, Finset.sum_insert hi]
    have hsub : IsRightDvd (llcmFinset S f) (llcmExcept f i) :=
      llcmFinset_isRightDvd fun j hj ↦ isRightDvd_llcmExcept f (fun hji ↦ hi (hji ▸ hj))
    have hcopS : IsRightCoprime (llcmFinset S f) (f i) := by
      rw [isRightCoprime_iff]
      have h1 : IsRightDvd (rgcd (llcmFinset S f) (f i)) (rgcd (llcmExcept f i) (f i)) :=
        isRightDvd_rgcd ((rgcd_isRightDvd_left (llcmFinset S f) (f i)).trans hsub)
          (rgcd_isRightDvd_right (llcmFinset S f) (f i))
      rw [(isRightCoprime_iff (llcmExcept f i) (f i)).mp (hcop i)] at h1
      exact (isMonic_rgcd (Or.inr (hf i))).eq_of_isRightDvd isMonic_one h1
        ((isRightDvd_iff 1 (rgcd (llcmFinset S f) (f i))).mpr
          ⟨rgcd (llcmFinset S f) (f i), (mul_one _).symm⟩)
    rw [natDegree_llcm_of_isRightCoprime (hf i)
      (isMonic_llcmFinset fun j _ ↦ hf j).ne_zero (isRightCoprime_comm.mp hcopS), ih]

/-- Degree formula for `llcmAll f` under mutual right coprimality:
$\deg \mathrm{llcmAll}(f) = \sum_{i \in \mathrm{Fin}\, s} \deg f_i$. -/
theorem natDegree_llcmAll_of_isRightCoprime {s : ℕ} {f : Fin s → QPoly F K q}
    (hf : ∀ i, f i ≠ 0) (hcop : ∀ i, IsRightCoprime (llcmExcept f i) (f i)) :
    (llcmAll f).natDegree = ∑ i : Fin s, (f i).natDegree :=
  natDegree_llcmFinset_of_isRightCoprime hf hcop Finset.univ

/-- Unreduced Lagrange-form CRT lift:
$\sum_{i \in \mathrm{Fin}\, s} r_i \, \mathrm{bezoutLeft}(\mathrm{llcmExcept}(f, i), f_i) \,
\mathrm{llcmExcept}(f, i)$. -/
@[expose] noncomputable def crtLagrangeLift {s : ℕ} (f r : Fin s → QPoly F K q) : QPoly F K q :=
  ∑ i : Fin s, r i * bezoutLeft (llcmExcept f i) (f i) * llcmExcept f i

/-- Unfolding lemma for `crtLagrangeLift`. -/
theorem crtLagrangeLift_def {s : ℕ} (f r : Fin s → QPoly F K q) :
    crtLagrangeLift f r =
      ∑ i : Fin s, r i * bezoutLeft (llcmExcept f i) (f i) * llcmExcept f i := rfl

/-- Reduced Lagrange-form CRT interpolant modulo $\mathrm{llcmAll}(f)$. -/
@[expose] noncomputable def crtLagrange {s : ℕ} (f r : Fin s → QPoly F K q) : QPoly F K q :=
  rmod (crtLagrangeLift f r) (llcmAll f)

/-- Unfolding lemma for `crtLagrange`. -/
theorem crtLagrange_def {s : ℕ} (f r : Fin s → QPoly F K q) :
    crtLagrange f r = rmod (crtLagrangeLift f r) (llcmAll f) := rfl

/-- For each block $i \in \mathrm{Fin}\, s$, $f_i$ divides $\mathrm{crtLagrangeLift}(f, r) - r_i$
on the right. -/
theorem isRightDvd_sub_crtLagrangeLift {s : ℕ} {f : Fin s → QPoly F K q}
    (hcop : ∀ i, IsRightCoprime (llcmExcept f i) (f i))
    (r : Fin s → QPoly F K q) (i : Fin s) :
    IsRightDvd (f i) (crtLagrangeLift f r - r i) := by
  have hsplit : crtLagrangeLift f r =
      r i * bezoutLeft (llcmExcept f i) (f i) * llcmExcept f i +
        ∑ j ∈ Finset.univ.erase i,
          r j * bezoutLeft (llcmExcept f j) (f j) * llcmExcept f j := by
    dsimp only [crtLagrangeLift]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hbez : bezoutLeft (llcmExcept f i) (f i) * llcmExcept f i +
      bezoutRight (llcmExcept f i) (f i) * f i = 1 :=
    (bezoutLeft_mul_add_bezoutRight_mul _ _).trans
      ((isRightCoprime_iff (llcmExcept f i) (f i)).mp (hcop i))
  have hdiag : IsRightDvd (f i)
      (r i * bezoutLeft (llcmExcept f i) (f i) * llcmExcept f i - r i) := by
    rw [isRightDvd_iff]; refine ⟨-(r i * bezoutRight (llcmExcept f i) (f i)), ?_⟩
    have h1 : bezoutLeft (llcmExcept f i) (f i) * llcmExcept f i =
        1 - bezoutRight (llcmExcept f i) (f i) * f i := eq_sub_of_add_eq hbez
    calc
      r i * bezoutLeft (llcmExcept f i) (f i) * llcmExcept f i - r i =
          r i * (bezoutLeft (llcmExcept f i) (f i) * llcmExcept f i) - r i := by rw [mul_assoc]
      _ = r i * (1 - bezoutRight (llcmExcept f i) (f i) * f i) - r i := by rw [h1]
      _ = -(r i * bezoutRight (llcmExcept f i) (f i)) * f i := by
        rw [mul_sub, mul_one, ← mul_assoc, neg_mul]; abel
  have hoff : IsRightDvd (f i)
      (∑ j ∈ Finset.univ.erase i,
        r j * bezoutLeft (llcmExcept f j) (f j) * llcmExcept f j) :=
    IsRightDvd.sum _ _ _ fun j hj ↦
      IsRightDvd.mul_left_of_isRightDvd _
        (isRightDvd_llcmExcept f (Finset.ne_of_mem_erase hj).symm)
  rw [hsplit]
  have heq : (r i * bezoutLeft (llcmExcept f i) (f i) * llcmExcept f i +
      ∑ j ∈ Finset.univ.erase i,
        r j * bezoutLeft (llcmExcept f j) (f j) * llcmExcept f j) - r i =
      (r i * bezoutLeft (llcmExcept f i) (f i) * llcmExcept f i - r i) +
      ∑ j ∈ Finset.univ.erase i,
        r j * bezoutLeft (llcmExcept f j) (f j) * llcmExcept f j := by abel
  rw [heq]; exact hdiag.add hoff

/-- **Lagrange-form $s$-block CRT (right inverse)**: for every $i \in \mathrm{Fin}\, s$ and every
remainder $r_i \in \mathcal{L}_q^{<\deg f_i}(K/F)$, right reduction of
$\mathrm{crtLagrange}(f, r)$ modulo $f_i$ equals $r_i$. -/
theorem rmod_crtLagrange_eq {s : ℕ} {f : Fin s → QPoly F K q}
    (hcop : ∀ i, IsRightCoprime (llcmExcept f i) (f i))
    (r : Fin s → QPoly F K q) (i : Fin s)
    (hr : r i ∈ degreeLt F K q (f i).natDegree) :
    rmod (crtLagrange f r) (f i) = r i := by
  have hd1 : IsRightDvd (f i) (crtLagrange f r - crtLagrangeLift f r) := by
    have h := (isRightDvd_llcmAll f i).trans
      (isRightDvd_self_sub_rmod (crtLagrangeLift f r) (llcmAll f)).neg
    rwa [(neg_sub _ _).symm]
  have hd2 : IsRightDvd (f i) (crtLagrange f r - r i) := by
    have heq : crtLagrange f r - r i =
        (crtLagrange f r - crtLagrangeLift f r) + (crtLagrangeLift f r - r i) := by abel
    rw [heq]; exact hd1.add (isRightDvd_sub_crtLagrangeLift hcop r i)
  rw [hd2.rmod_eq]; exact rmod_of_mem_degreeLt hr

/-- **Lagrange-form $s$-block effective CRT (divisibility)**: under mutual right coprimality,
$\mathrm{llcmAll}(f)$ divides $g - \mathrm{crtLagrangeLift}(f, (\mathrm{rmod}(g, f_i))_i)$ on the
right. -/
theorem isRightDvd_llcmAll_sub_crtLagrangeLift {s : ℕ} {f : Fin s → QPoly F K q}
    (hcop : ∀ i, IsRightCoprime (llcmExcept f i) (f i)) (g : QPoly F K q) :
    IsRightDvd (llcmAll f) (g - crtLagrangeLift f (fun i ↦ rmod g (f i))) := by
  refine llcmAll_isRightDvd fun i ↦ ?_
  have heq : g - crtLagrangeLift f (fun i ↦ rmod g (f i)) =
      (g - rmod g (f i)) - (crtLagrangeLift f (fun i ↦ rmod g (f i)) - rmod g (f i)) := by abel
  rw [heq]
  exact (isRightDvd_self_sub_rmod g (f i)).sub
    (isRightDvd_sub_crtLagrangeLift hcop (fun i ↦ rmod g (f i)) i)

/-- **Lagrange-form $s$-block CRT (left inverse / reconstruction)**: for every
$g \in \mathcal{L}_q^{<\deg \mathrm{llcmAll}(f)}(K/F)$,
$\mathrm{crtLagrange}(f, (\mathrm{rmod}(g, f_i))_i) = g$. -/
theorem crtLagrange_rmod_eq {s : ℕ} {f : Fin s → QPoly F K q}
    (hcop : ∀ i, IsRightCoprime (llcmExcept f i) (f i))
    {g : QPoly F K q} (hg : g ∈ degreeLt F K q (llcmAll f).natDegree) :
    crtLagrange f (fun i ↦ rmod g (f i)) = g := by
  have hall : IsRightDvd (llcmAll f) (crtLagrangeLift f (fun i ↦ rmod g (f i)) - g) := by
    have hneg := (isRightDvd_llcmAll_sub_crtLagrangeLift hcop g).neg
    rwa [neg_sub] at hneg
  have heq : crtLagrange f (fun i ↦ rmod g (f i)) = rmod g (llcmAll f) := hall.rmod_eq
  rw [heq]; exact rmod_of_mem_degreeLt hg

end EffectiveCRT

/-! ### 2. Coefficient support bounds over intermediate fields -/

section SupportBounds

/-- The $F$-linear coefficient support
$\mathrm{Supp}_F(P) = \mathrm{span}_F \{P_i \mid i \in \mathbb{N}\} \le K$ of a $q$-linearized
polynomial $P \in \mathcal{L}_q(K/F)$. -/
@[expose] def polySupport (F : Type*) {K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] (P : QPoly F K q) : Submodule F K :=
  Submodule.span F (Set.range P.coeff)

theorem polySupport_def (F : Type*) {K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] (P : QPoly F K q) :
    polySupport F P = Submodule.span F (Set.range P.coeff) := rfl

section BasicSupport
variable (F : Type*) {K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
  {q : ℕ} [NeZero q] [IsFrobeniusPower F K q]

theorem coeff_mem_polySupport (P : QPoly F K q) (n : ℕ) :
    coeff P n ∈ polySupport F P :=
  Submodule.subset_span ⟨n, rfl⟩

@[simp, grind =] theorem polySupport_zero : polySupport F (0 : QPoly F K q) = ⊥ := by
  rw [polySupport_def, Submodule.span_eq_bot]; rintro _ ⟨n, rfl⟩; exact coeff_zero n

/-- Subadditivity of `polySupport`. -/
theorem polySupport_add_le (P Q : QPoly F K q) :
    polySupport F (P + Q) ≤ polySupport F P ⊔ polySupport F Q := by
  rw [polySupport_def, Submodule.span_le]; rintro _ ⟨n, rfl⟩; rw [coeff_add]
  exact Submodule.add_mem_sup (coeff_mem_polySupport F P n) (coeff_mem_polySupport F Q n)

end BasicSupport

section SubfieldSupport
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  {q : ℕ} [NeZero q] [IsFrobeniusPower F K q]

@[simp, grind =] theorem polySupport_neg (P : QPoly F K q) :
    polySupport F (-P) = polySupport F P := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨n, rfl⟩; rw [coeff_neg]; exact neg_mem (coeff_mem_polySupport F P n)
  · rintro _ ⟨n, rfl⟩; simpa using neg_mem (coeff_mem_polySupport F (-P) n)

/-- Subadditivity of `polySupport` under subtraction. -/
theorem polySupport_sub_le (P Q : QPoly F K q) :
    polySupport F (P - Q) ≤ polySupport F P ⊔ polySupport F Q := by
  rw [sub_eq_add_neg]; exact (polySupport_add_le F P (-Q)).trans (by rw [polySupport_neg])

/-- `mapSubfield L` commutes with `llcmFinset`. -/
theorem mapSubfield_llcmFinset (L : IntermediateField F K) {ι : Type*} (S : Finset ι)
    (f : ι → QPoly F L q) :
    mapSubfield L (llcmFinset S f) = llcmFinset S (fun i ↦ mapSubfield L (f i)) := by
  classical
  rw [llcmFinset_def, llcmFinset_def]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, mapSubfield_llcm, ih]

/-- `mapSubfield L` commutes with `llcmExcept`. -/
theorem mapSubfield_llcmExcept (L : IntermediateField F K) {s : ℕ}
    (f : Fin s → QPoly F L q) (i : Fin s) :
    mapSubfield L (llcmExcept f i) = llcmExcept (fun j ↦ mapSubfield L (f j)) i := by
  rw [llcmExcept_def, llcmExcept_def, mapSubfield_llcmFinset]

private lemma polySupport_monomial_le (n : ℕ) (a : K) :
    polySupport F (monomial (σ := frobeniusAlgHom F K q) (δ := 0) n a) ≤
      Submodule.span F {a} := by
  rw [polySupport_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; rw [coeff_monomial]
  split_ifs
  · exact Submodule.subset_span rfl
  · exact zero_mem _

private lemma X_pow_mul_C_support (m : ℕ) (a : K) :
    (X : QPoly F K q) ^ m * C a = monomial m ((frobeniusAlgHom F K q)^[m] a) := by
  induction m with
  | zero => simp [monomial_zero_left]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih]; simp [X_mul_monomial, Function.iterate_succ_apply']

private lemma monomial_mul_monomial (i j : ℕ) (a c : K) :
    (monomial i a : QPoly F K q) * monomial j c = monomial (i + j) (a * c ^ (q ^ i)) := by
  rw [← C_mul_X_pow_eq_monomial (n := j), ← mul_assoc, ← C_mul_X_pow_eq_monomial (n := i),
    mul_assoc (C a), X_pow_mul_C_support, frobeniusAlgHom_iterate_apply, C_mul_monomial,
    ← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, C_mul_X_pow_eq_monomial]

private lemma submodule_mul_le_mul_left {U₁ U₂ V : Submodule F K} (h : U₁ ≤ U₂) :
    U₁ * V ≤ U₂ * V :=
  Submodule.mul_le.mpr fun _ hx _ hy ↦ Submodule.mul_mem_mul (h hx) hy

private lemma submodule_mul_subfield_mul_self (U : Submodule F K) (L : IntermediateField F K) :
    (U * L.toSubmodule) * L.toSubmodule ≤ U * L.toSubmodule := by
  rw [Submodule.mul_le]; intro x hx y hy
  refine Submodule.mul_induction_on (C := fun z ↦ z * y ∈ U * L.toSubmodule) hx ?_ ?_
  · intro u hu l hl; rw [mul_assoc]; exact Submodule.mul_mem_mul hu (L.mul_mem hl hy)
  · intro x₁ x₂ ih₁ ih₂; rw [add_mul]; exact (U * L.toSubmodule).add_mem ih₁ ih₂

/-- **Coefficient support bound for multiplication by subfield polynomials**: for $P \in
\mathcal{L}_q(K/F)$ and $Q \in \mathcal{L}_q(L/F)$,
$\mathrm{Supp}_F(P \cdot Q) \le \mathrm{Supp}_F(P) \cdot L$. -/
theorem polySupport_mul_le_mul_subfield {L : IntermediateField F K}
    {P : QPoly F K q} {Q : QPoly F L q} :
    polySupport F (P * mapSubfield L Q) ≤ polySupport F P * L.toSubmodule := by
  have hmon : ∀ (m : ℕ) (b : L),
      polySupport F (P * monomial m (algebraMap L K b)) ≤ polySupport F P * L.toSubmodule := by
    intro m b; conv_lhs => rw [← P.sum_monomial_eq]; rw [Finset.sum_mul]
    induction P.toFinsupp.support using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]; refine (polySupport_add_le F _ _).trans (sup_le ?_ ih)
      rw [monomial_mul_monomial]; refine (polySupport_monomial_le (i + m) _).trans ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mul_mem_mul (coeff_mem_polySupport F P i)
        (Subsemiring.pow_mem L.toSubsemiring b.2 (q ^ i))
  induction Q using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m b Q _ _ ih =>
    have hm : mapSubfield L (monomial m b : QPoly F L q) = monomial m (algebraMap L K b) :=
      mapSubfield_monomial L m b
    rw [map_add, mul_add, hm]; exact (polySupport_add_le F _ _).trans (sup_le (hmon m b) ih)

private lemma rdivMod_step_natDegree_lt_support {A B : QPoly F K q}
    (hB : B ≠ 0) (hdeg : ¬A.natDegree < B.natDegree)
    (hA' : A - monomial (A.natDegree - B.natDegree)
      (A.leadingCoeff * (B.leadingCoeff ^ (q ^ (A.natDegree - B.natDegree)))⁻¹) * B ≠ 0) :
    (A - monomial (A.natDegree - B.natDegree)
      (A.leadingCoeff * (B.leadingCoeff ^ (q ^ (A.natDegree - B.natDegree)))⁻¹) * B).natDegree <
      A.natDegree := by
  set k := A.natDegree - B.natDegree
  set c := A.leadingCoeff * (B.leadingCoeff ^ (q ^ k))⁻¹
  set A' := A - monomial k c * B
  have hle : B.natDegree ≤ A.natDegree := Nat.not_lt.mp hdeg
  have hkB : k + B.natDegree = A.natDegree := Nat.sub_add_cancel hle
  have hdeg_term : (monomial k c * B).natDegree ≤ A.natDegree :=
    (natDegree_mul_le _ _).trans (by
      have := natDegree_monomial_le (σ := frobeniusAlgHom F K q) (δ := 0) k c; omega)
  have hcoeff_ge : ∀ i, A.natDegree ≤ i → coeff A' i = 0 := by
    intro i hi; rcases Nat.eq_or_lt_of_le hi with rfl | hgt
    · rw [coeff_sub, ← hkB,
        coeff_mul_add_eq_of_natDegree_le (natDegree_monomial_le k c) le_rfl,
        coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, frobeniusAlgHom_iterate_apply]
      have hbq : B.leadingCoeff ^ (q ^ k) ≠ 0 := pow_ne_zero _ (leadingCoeff_eq_zero.not.mpr hB)
      rw [hkB, ← leadingCoeff_def, ← leadingCoeff_def]
      dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hbq, mul_one, sub_self]
    · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hgt,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_term hgt), sub_zero]
  by_contra hnotlt
  have hlc : A'.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hA'
  rw [leadingCoeff_def] at hlc; exact hlc (hcoeff_ge _ (Nat.not_lt.mp hnotlt))

/-- **Coefficient support bound for right remainder by subfield polynomials**: for
$P \in \mathcal{L}_q(K/F)$ and nonzero $B \in \mathcal{L}_q(L/F)$,
$\mathrm{Supp}_F(\mathrm{rmod}(P, B)) \le \mathrm{Supp}_F(P) \cdot L$. -/
theorem polySupport_rmod_le_mul_subfield {L : IntermediateField F K}
    {P : QPoly F K q} {B : QPoly F L q} (hB : B ≠ 0) :
    polySupport F (rmod P (mapSubfield L B)) ≤ polySupport F P * L.toSubmodule := by
  have hBK : mapSubfield L B ≠ 0 := (mapSubfield_eq_zero_iff L B).not.mpr hB
  suffices h : ∀ (n : ℕ) (P : QPoly F K q), P.natDegree ≤ n →
      polySupport F (rmod P (mapSubfield L B)) ≤ polySupport F P * L.toSubmodule from
    h P.natDegree P le_rfl
  intro n; induction n with
  | zero =>
    intro P hn
    by_cases hBdeg : B.natDegree = 0
    · have hBK_deg : (mapSubfield L B).natDegree = 0 := (natDegree_mapSubfield L B).trans hBdeg
      have hrm0 : rmod P (mapSubfield L B) = 0 := by
        rcases rmod_eq_zero_or_natDegree_lt hBK P with h0 | hlt
        · exact h0
        · omega
      rw [hrm0, polySupport_zero]; exact bot_le
    · by_cases hP0 : P = 0; · subst hP0; simp
      have hlt : P.natDegree < (mapSubfield L B).natDegree := by rw [natDegree_mapSubfield]; omega
      rw [rmod_of_natDegree_lt hlt]; exact PaperLib.Submodule.le_mul_of_one_mem_right L.one_mem
  | succ n ih =>
    intro P hn
    by_cases hP0 : P = 0; · subst hP0; simp
    by_cases hlt : P.natDegree < (mapSubfield L B).natDegree
    · rw [rmod_of_natDegree_lt hlt]; exact PaperLib.Submodule.le_mul_of_one_mem_right L.one_mem
    let k := P.natDegree - (mapSubfield L B).natDegree
    let c := P.leadingCoeff * ((mapSubfield L B).leadingCoeff ^ (q ^ k))⁻¹
    let P' := P - monomial k c * mapSubfield L B
    have hc_mem : c ∈ polySupport F P * L.toSubmodule := by
      have hPlc : P.leadingCoeff ∈ polySupport F P := by
        rw [leadingCoeff_def]; exact coeff_mem_polySupport F P P.natDegree
      have hBlc : ((mapSubfield L B).leadingCoeff ^ (q ^ k))⁻¹ ∈ L.toSubmodule := by
        rw [leadingCoeff_mapSubfield]
        exact L.inv_mem (Subsemiring.pow_mem L.toSubsemiring B.leadingCoeff.2 (q ^ k))
      exact Submodule.mul_mem_mul hPlc hBlc
    have hterm_supp : polySupport F (monomial k c * mapSubfield L B) ≤
        polySupport F P * L.toSubmodule := by
      refine polySupport_mul_le_mul_subfield.trans ?_
      refine (submodule_mul_le_mul_left ?_).trans (submodule_mul_subfield_mul_self _ L)
      refine (polySupport_monomial_le k c).trans ?_
      rw [Submodule.span_singleton_le_iff_mem]; exact hc_mem
    have hP'_supp : polySupport F P' ≤ polySupport F P * L.toSubmodule :=
      (polySupport_sub_le P _).trans
        (sup_le (PaperLib.Submodule.le_mul_of_one_mem_right L.one_mem) hterm_supp)
    have hrm_eq : rmod P (mapSubfield L B) = rmod P' (mapSubfield L B) :=
      ((isRightDvd_iff (mapSubfield L B) (P - P')).mpr ⟨monomial k c, sub_sub_cancel P _⟩).rmod_eq
    rw [hrm_eq]; by_cases hP'0 : P' = 0
    · rw [hP'0, rmod_zero, polySupport_zero]; exact bot_le
    · have hP'_lt : P'.natDegree < P.natDegree :=
        rdivMod_step_natDegree_lt_support hBK hlt hP'0
      exact (ih P' (by omega)).trans
        ((submodule_mul_le_mul_left hP'_supp).trans (submodule_mul_subfield_mul_self _ L))

private lemma mul_bot_intermediateField_le (U : Submodule F K) :
    U * (⊥ : IntermediateField F K).toSubmodule ≤ U := by
  rw [Submodule.mul_le]; rintro x hx y hy
  rcases IntermediateField.mem_bot.mp hy with ⟨c, rfl⟩
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact U.smul_mem c hx

/-- Base-field specialization ($L = F$) of `polySupport_mul_le_mul_subfield`: right multiplication
by a polynomial with coefficients in $F$ does not enlarge the $F$-coefficient support. -/
theorem polySupport_mul_le_base {P : QPoly F K q} {Q : QPoly F (⊥ : IntermediateField F K) q} :
    polySupport F (P * mapSubfield ⊥ Q) ≤ polySupport F P :=
  polySupport_mul_le_mul_subfield.trans (mul_bot_intermediateField_le _)

/-- Base-field specialization ($L = F$) of `polySupport_rmod_le_mul_subfield`: right reduction
modulo a nonzero polynomial with coefficients in $F$ does not enlarge the $F$-coefficient
support. -/
theorem polySupport_rmod_le_base {P : QPoly F K q} {B : QPoly F (⊥ : IntermediateField F K) q}
    (hB : B ≠ 0) : polySupport F (rmod P (mapSubfield ⊥ B)) ≤ polySupport F P :=
  (polySupport_rmod_le_mul_subfield hB).trans (mul_bot_intermediateField_le _)

end SubfieldSupport
end SupportBounds

/-! ### 3. Non-degenerate concrete benchmark over $\mathbb{F}_2$ -/

section Benchmarks

private lemma bezout_X_X_sub_one_zmod_two :
    (1 : QPoly (ZMod 2) (ZMod 2) 2) * X + 1 * (X - 1) = 1 := by
  ext n; rw [one_mul, one_mul, coeff_add, coeff_sub, coeff_X, ← C_one, coeff_C]
  split_ifs <;> decide

private lemma natDegree_X_sub_one_zmod_two :
    (X - 1 : QPoly (ZMod 2) (ZMod 2) 2).natDegree = 1 := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (n := 1) ?_)
  · rw [sub_eq_add_neg]; exact (natDegree_add_le _ _).trans (by simp)
  · rw [coeff_sub, coeff_X, ← C_one, coeff_C]; simp

/-- In $\mathcal{L}_2(\mathbb{F}_2/\mathbb{F}_2)$, $1 \cdot X + 1 \cdot (X - 1) = 1$, so
$\mathrm{rgcd}(X, X - 1) = 1$. -/
theorem rgcd_X_X_sub_one_zmod_two :
    rgcd (X : QPoly (ZMod 2) (ZMod 2) 2) (X - 1) = 1 :=
  (isRightCoprime_iff _ _).mp
    (isRightCoprime_iff_exists_bezout.mpr ⟨1, 1, bezout_X_X_sub_one_zmod_two⟩)

/-- In $\mathcal{L}_2(\mathbb{F}_2/\mathbb{F}_2)$, $X$ and $X - 1$ are right-coprime. -/
theorem isRightCoprime_X_X_sub_one_zmod_two :
    IsRightCoprime (X : QPoly (ZMod 2) (ZMod 2) 2) (X - 1) :=
  (isRightCoprime_iff _ _).mpr rgcd_X_X_sub_one_zmod_two

/-- In $\mathcal{L}_2(\mathbb{F}_2/\mathbb{F}_2)$, $\mathrm{llcm}(X, X - 1) = X^2 - X$. -/
theorem llcm_X_X_sub_one_zmod_two :
    llcm (X : QPoly (ZMod 2) (ZMod 2) 2) (X - 1) = X ^ 2 - X := by
  have hX_ne : (X : QPoly (ZMod 2) (ZMod 2) 2) ≠ 0 := isMonic_X.ne_zero
  have hX1_ne : (X - 1 : QPoly (ZMod 2) (ZMod 2) 2) ≠ 0 := X_sub_one_ne_zero_zmod_two
  have hdvdL : IsRightDvd (llcm (X : QPoly (ZMod 2) (ZMod 2) 2) (X - 1)) (X ^ 2 - X) :=
    llcm_isRightDvd
      ((isRightDvd_iff _ _).mpr ⟨X - 1, by rw [sub_mul, sq, one_mul]⟩)
      ((isRightDvd_iff _ _).mpr ⟨X, by rw [mul_sub, sq, mul_one]⟩)
  have hdeg_rhs : (X ^ 2 - X : QPoly (ZMod 2) (ZMod 2) 2).natDegree = 2 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (n := 2) ?_)
    · rw [sub_eq_add_neg]
      exact (natDegree_add_le _ _).trans (by simp [natDegree_X_pow, natDegree_X])
    · rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_X]; simp
  have hmon_rhs : IsMonic (X ^ 2 - X : QPoly (ZMod 2) (ZMod 2) 2) := by
    rw [isMonic_iff, leadingCoeff_def, hdeg_rhs, coeff_sub, X_pow_eq_monomial, coeff_monomial,
      coeff_X]; simp
  have hdeg_eq : (llcm (X : QPoly (ZMod 2) (ZMod 2) 2) (X - 1)).natDegree =
      (X ^ 2 - X : QPoly (ZMod 2) (ZMod 2) 2).natDegree := by
    rw [natDegree_llcm_of_isRightCoprime hX_ne hX1_ne isRightCoprime_X_X_sub_one_zmod_two,
      natDegree_X, natDegree_X_sub_one_zmod_two, hdeg_rhs]
  exact eq_of_isMonic_of_isRightDvd_of_natDegree_eq
    (isMonic_llcm hX_ne hX1_ne) hmon_rhs hdvdL hdeg_eq

/-- Concrete two-block CRT reconstruction in $\mathcal{L}_2(\mathbb{F}_2/\mathbb{F}_2)$ modulo
$\mathrm{llcm}(X, X - 1) = X^2 - X$. -/
theorem crtTwo_X_X_sub_one_zmod_two {g : QPoly (ZMod 2) (ZMod 2) 2}
    (hg : g ∈ degreeLt (ZMod 2) (ZMod 2) 2 2) :
    rmod (rmod g (X - 1) * 1 * X + rmod g X * 1 * (X - 1)) (X ^ 2 - X) = g := by
  rw [← llcm_X_X_sub_one_zmod_two]
  exact rmod_crtTwo_eq isMonic_X.ne_zero X_sub_one_ne_zero_zmod_two
    isRightCoprime_X_X_sub_one_zmod_two bezout_X_X_sub_one_zmod_two
    (by rwa [natDegree_X, natDegree_X_sub_one_zmod_two])

end Benchmarks

end PaperLib.LinearizedPolynomial
