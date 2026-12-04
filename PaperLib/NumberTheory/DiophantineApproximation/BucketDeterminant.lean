module

public import PaperLib.NumberTheory.DiophantineApproximation.LocalDeterminant
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Veronese
public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.NumberTheory.Height.MvPolynomial

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula

/-!
# Global Bucket Determinants and Heath-Brown Height Dichotomy

This module establishes the monomial basis, product-formula single-bucket auxiliary form
construction (`exists_aux_form_of_bucket`), and Heath-Brown large-height dichotomy
(`heathBrown_height_or_aux_form`) used by `SalbergerCovering`.

## Main declarations

- `NumberField.monomialsOfDeg`, `NumberField.mem_monomialsOfDeg`,
  `NumberField.card_monomialsOfDeg_succ`, `NumberField.monomialBasis`,
  `NumberField.mem_monomialBasis`, `NumberField.card_monomialBasis`.
- `NumberField.infinitePlace_sum_le`, `NumberField.finitePlace_sum_le`,
  `NumberField.infinitePlace_eval_monomial_le`, `NumberField.finitePlace_eval_monomial_le`,
  `NumberField.mulHeight_le_of_absMulHeight_le`, `NumberField.hasFiniteMulSupport_comp_mk`,
  `NumberField.hasFiniteMulSupport_finset_prod`.
- `NumberField.exists_aux_form_of_bucket`, `NumberField.card_monomialsOfDeg_ge_two`,
  `NumberField.heathBrown_height_or_aux_form`.
-/

public section

open scoped LinearAlgebra.Projectivization NumberField

namespace NumberField

/-! ### Part 1: Monomial Bases and Non-Divisibility by a Monic Hypersurface -/

section MonomialBases

/-- All multi-indices in `Fin m →₀ ℕ` of exact total degree `d`. -/
noncomputable def monomialsOfDeg (m d : ℕ) : Finset (Fin m →₀ ℕ) :=
  (monomialBox m d).filter fun α ↦ α.degree = d

/-- Membership in `monomialsOfDeg m d`: `α ∈ monomialsOfDeg m d` if and only if
`α.degree = d`. -/
theorem mem_monomialsOfDeg {m d : ℕ} {α : Fin m →₀ ℕ} :
    α ∈ monomialsOfDeg m d ↔ α.degree = d := by
  simp only [monomialsOfDeg, Finset.mem_filter, mem_monomialBox, and_iff_right_iff_imp]
  intro h
  omega

/-- The number of multi-indices in `Fin (n + 1) →₀ ℕ` of exact total degree `d` is
`(d + n).choose n`. -/
theorem card_monomialsOfDeg_succ (n d : ℕ) :
    (monomialsOfDeg (n + 1) d).card = (d + n).choose n := by
  classical
  rw [← card_monomialBox n d]
  refine Finset.card_bij (fun α _ ↦ Finsupp.tail α) ?_ ?_ ?_
  · intro α hα
    rw [mem_monomialBox]
    have hd : α.degree = d := mem_monomialsOfDeg.mp hα
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hd
    rw [Finsupp.degree_eq_sum]
    have htail : ∑ i : Fin n, Finsupp.tail α i = ∑ i : Fin n, α i.succ := rfl
    rw [htail]
    omega
  · intro α₁ hα₁ α₂ hα₂ hEq
    have hd1 : α₁.degree = d := mem_monomialsOfDeg.mp hα₁
    have hd2 : α₂.degree = d := mem_monomialsOfDeg.mp hα₂
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hd1 hd2
    have hsucc : ∀ j : Fin n, α₁ j.succ = α₂ j.succ := fun j ↦
      congrArg (fun f : Fin n →₀ ℕ ↦ f j) hEq
    have hsum_eq : ∑ j : Fin n, α₁ j.succ = ∑ j : Fin n, α₂ j.succ :=
      Finset.sum_congr rfl fun j _ ↦ hsucc j
    ext i
    refine Fin.cases ?_ hsucc i
    omega
  · intro β hβ
    have hβd : β.degree ≤ d := mem_monomialBox.mp hβ
    refine ⟨Finsupp.cons (d - β.degree) β, ?_, Finsupp.tail_cons _ _⟩
    rw [mem_monomialsOfDeg, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ]
    rw [← Finsupp.degree_eq_sum]
    omega

/-- Monomials of degree `D` in `n + 2` variables whose `Y_0`-degree is strictly less than `δ`. -/
noncomputable def monomialBasis (n δ D : ℕ) : Finset (Fin (n + 2) →₀ ℕ) :=
  (monomialsOfDeg (n + 2) D).filter fun α ↦ α 0 < δ

/-- Membership in `monomialBasis n δ D`: `α` has total degree `D` and `Y₀`-exponent `< δ`. -/
theorem mem_monomialBasis {n δ D : ℕ} {α : Fin (n + 2) →₀ ℕ} :
    α ∈ monomialBasis n δ D ↔ α.degree = D ∧ α 0 < δ := by
  simp only [monomialBasis, Finset.mem_filter, mem_monomialsOfDeg]

/-- For `δ ≤ D`, the cardinality of `monomialBasis n δ D` equals
`(D + n + 1).choose (n + 1) - (D - δ + n + 1).choose (n + 1)`. -/
theorem card_monomialBasis {n δ D : ℕ} (hD : δ ≤ D) :
    (monomialBasis n δ D).card =
      (D + n + 1).choose (n + 1) - (D - δ + n + 1).choose (n + 1) := by
  classical
  have hpart : (monomialBasis n δ D).card +
      ((monomialsOfDeg (n + 2) D).filter fun α ↦ ¬ α 0 < δ).card =
      (monomialsOfDeg (n + 2) D).card :=
    Finset.card_filter_add_card_filter_not (s := monomialsOfDeg (n + 2) D)
      (p := fun α ↦ α 0 < δ)
  have hcomp : ((monomialsOfDeg (n + 2) D).filter fun α ↦ ¬ α 0 < δ).card =
      (monomialsOfDeg (n + 2) (D - δ)).card := by
    refine Finset.card_bij (fun α _ ↦ α.update 0 (α 0 - δ)) ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_filter, mem_monomialsOfDeg] at hα
      rw [mem_monomialsOfDeg, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
      have hd : α.degree = D := hα.1
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hd
      have hrest : ∑ j : Fin (n + 1), (α.update 0 (α 0 - δ)) j.succ =
          ∑ j : Fin (n + 1), α j.succ :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.update_apply]
      rw [hrest]
      simp only [Finsupp.update_apply, ↓reduceIte]
      omega
    · intro α₁ hα₁ α₂ hα₂ hEq
      rw [Finset.mem_filter] at hα₁ hα₂
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have h0 := congrArg (fun f : Fin (n + 2) →₀ ℕ ↦ f 0) hEq
        simp only [Finsupp.update_apply, ↓reduceIte] at h0
        omega
      · have hj := congrArg (fun f : Fin (n + 2) →₀ ℕ ↦ f j.succ) hEq
        simpa [Finsupp.update_apply] using hj
    · intro β hβ
      have hβd : β.degree = D - δ := mem_monomialsOfDeg.mp hβ
      refine ⟨β + Finsupp.single 0 δ, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_monomialsOfDeg]
        refine ⟨?_, ?_⟩
        · rw [Finsupp.degree_eq_sum]
          simp_rw [Finsupp.add_apply]
          rw [Finset.sum_add_distrib, ← Finsupp.degree_eq_sum, hβd]
          have hs : (∑ j : Fin (n + 2), Finsupp.single (0 : Fin (n + 2)) δ j) = δ := by
            simp [Finsupp.single_apply]
          rw [hs]
          omega
        · simp [Finsupp.add_apply]
      · ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Finsupp.update_apply]
        · simp [Finsupp.update_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
  have hc1 := card_monomialsOfDeg_succ (n + 1) D
  have hc2 := card_monomialsOfDeg_succ (n + 1) (D - δ)
  have h1 : D + (n + 1) = D + n + 1 := by omega
  have h2 : D - δ + (n + 1) = D - δ + n + 1 := by omega
  rw [h1] at hc1
  rw [h2] at hc2
  rw [hcomp] at hpart
  change (monomialBasis n δ D).card + (monomialsOfDeg (n + 1 + 1) (D - δ)).card =
    (monomialsOfDeg (n + 1 + 1) D).card at hpart
  rw [hc1, hc2] at hpart
  omega

private lemma isHomogeneous_sum_monomialBasis {K : Type*} [Field K] {n δ D : ℕ}
    (c : (Fin (n + 2) →₀ ℕ) → K) :
    (∑ m ∈ monomialBasis n δ D, MvPolynomial.monomial m (c m)).IsHomogeneous D := by
  classical
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hd : m.degree = D := (mem_monomialBasis.mp hm).1
  intro s hs
  rw [MvPolynomial.coeff_monomial] at hs
  split_ifs at hs with hEq
  · subst hEq
    rw [Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    rw [Finsupp.sum_fintype m (fun _ a ↦ a) (fun _ ↦ rfl), ← Finsupp.degree_eq_sum]
    exact hd
  · exact False.elim (hs rfl)

private lemma notMem_span_singleton_of_monomialBasis {K : Type*} [Field K] {n δ D : ℕ}
    {f : MvPolynomial (Fin (n + 2)) K}
    (hf_monic : (MvPolynomial.finSuccEquiv K (n + 1) f).Monic)
    (hf_deg : (MvPolynomial.finSuccEquiv K (n + 1) f).natDegree = δ)
    {c : (Fin (n + 2) →₀ ℕ) → K}
    (hc_ne : ∃ m ∈ monomialBasis n δ D, c m ≠ 0) :
    (∑ m ∈ monomialBasis n δ D, MvPolynomial.monomial m (c m)) ∉ Ideal.span {f} := by
  classical
  let G : MvPolynomial (Fin (n + 2)) K :=
    ∑ m ∈ monomialBasis n δ D, MvPolynomial.monomial m (c m)
  have hG_coeff : ∀ m, G.coeff m = if m ∈ monomialBasis n δ D then c m else 0 := by
    intro m
    dsimp only [G]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ monomialBasis n δ D
    · rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro b _ hb; simp [hb]
      · intro hnot; exact False.elim (hnot hm)
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hne : b ≠ m := fun hEq ↦ hm (hEq ▸ hb)
      simp [hne]
  have hG_ne : G ≠ 0 := by
    rcases hc_ne with ⟨m, hm, hcm⟩
    intro h0
    have hc0 : G.coeff m = 0 := by rw [h0]; rfl
    simp only [hG_coeff, hm, ↓reduceIte] at hc0
    exact hcm hc0
  intro hmem
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hG_ne hq
  let e := MvPolynomial.finSuccEquiv K (n + 1)
  have heG : e G = e f * e q := by
    change e (∑ m ∈ monomialBasis n δ D, MvPolynomial.monomial m (c m)) = _
    rw [hq, map_mul]
  have heq_ne : e q ≠ 0 := fun h0 ↦ hq_ne (e.injective (by rw [h0, map_zero]))
  have hdeg_ge : δ ≤ (e G).natDegree := by
    rw [heG, hf_monic.natDegree_mul' heq_ne, hf_deg]
    omega
  have heG_ne : e G ≠ 0 := fun h0 ↦ hG_ne (e.injective (by rw [h0, map_zero]))
  have hlc : (e G).coeff (e G).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr heG_ne
  apply hlc
  ext m'
  rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  change G.coeff (Finsupp.cons (e G).natDegree m') = 0
  rw [hG_coeff]
  refine ite_eq_right_iff.mpr fun hmemB ↦ False.elim ?_
  have hlt := (mem_monomialBasis.mp hmemB).2
  simp only [Finsupp.cons_zero] at hlt
  omega

private lemma det_ne_zero_of_linearIndependent_rows {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} (hli : LinearIndependent K fun i : Fin s ↦ A i) :
    A.det ≠ 0 := by
  let f : (Fin s → K) →ₗ[K] (Fin s → K) := Matrix.toLin' A.transpose
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hsum : ∑ i : Fin s, u i • A i = 0 := by
      funext j
      have hj := congrFun hu j
      simpa [f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm] using hj
    exact funext (Fintype.linearIndependent_iff.mp hli u hsum)
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
  let B : Matrix (Fin s) (Fin s) K := Matrix.of fun i j ↦ (hsurj (Pi.single i 1)).choose j
  have hBA : B * A = 1 := by
    ext i j
    have hi := congrFun (hsurj (Pi.single i 1)).choose_spec j
    simpa [B, f, Matrix.mul_apply, Matrix.one_apply, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, mul_comm, eq_comm, Pi.single_apply] using hi
  intro h0
  have h1 := congrArg Matrix.det hBA
  rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
  exact zero_ne_one h1

end MonomialBases

/-! ### Part 2: Local & Global Determinant Bounds and Single-Bucket Auxiliary Forms -/

section GlobalDetBucket

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- Triangle inequality for finite sums at an infinite place `w : InfinitePlace K`. -/
theorem infinitePlace_sum_le {α : Type*} (w : InfinitePlace K) (S : Finset α)
    (g : α → K) : w (∑ a ∈ S, g a) ≤ ∑ a ∈ S, w (g a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (w.1.add_le _ _) (add_le_add le_rfl ih)

/-- Ultrametric inequality for finite sums at a finite place `v : FinitePlace K`. -/
theorem finitePlace_sum_le {α : Type*} (v : FinitePlace K) (S : Finset α)
    (g : α → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a ∈ S, v (g a) ≤ B) :
    v (∑ a ∈ S, g a) ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (FinitePlace.add_le v _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)))

omit [NumberField K] in
/-- Local upper bound at an infinite place `w` for evaluating a degree-`D` monic monomial at `x`.
-/
theorem infinitePlace_eval_monomial_le {m D : ℕ} (w : InfinitePlace K)
    (α : Fin m →₀ ℕ) (hα : α.degree = D) (x : Fin m → K) :
    w (MvPolynomial.eval x (MvPolynomial.monomial α (1 : K))) ≤
      (⨆ r : Fin m, w (x r)) ^ D := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    map_prod]
  calc ∏ r : Fin m, w (x r ^ α r)
    _ = ∏ r : Fin m, w (x r) ^ α r := Finset.prod_congr rfl fun r _ ↦ map_pow w (x r) (α r)
    _ ≤ ∏ r : Fin m, (⨆ j : Fin m, w (x j)) ^ α r :=
        Finset.prod_le_prod₀ (fun r _ ↦ pow_nonneg (AbsoluteValue.nonneg w.1 _) _) fun r _ ↦
          pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _)
            (le_ciSup_of_le (Finite.bddAbove_range _) r le_rfl) _
    _ = (⨆ j : Fin m, w (x j)) ^ (∑ r : Fin m, α r) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = (⨆ j : Fin m, w (x j)) ^ D := by rw [← Finsupp.degree_eq_sum, hα]

/-- Local upper bound at a finite place `v` for evaluating a degree-`D` monic monomial at `x`. -/
theorem finitePlace_eval_monomial_le {m D : ℕ} (v : FinitePlace K)
    (α : Fin m →₀ ℕ) (hα : α.degree = D) (x : Fin m → K) :
    v (MvPolynomial.eval x (MvPolynomial.monomial α (1 : K))) ≤
      (⨆ r : Fin m, v (x r)) ^ D := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    map_prod]
  calc ∏ r : Fin m, v (x r ^ α r)
    _ = ∏ r : Fin m, v (x r) ^ α r := Finset.prod_congr rfl fun r _ ↦ map_pow v (x r) (α r)
    _ ≤ ∏ r : Fin m, (⨆ j : Fin m, v (x j)) ^ α r :=
        Finset.prod_le_prod₀ (fun r _ ↦ pow_nonneg (AbsoluteValue.nonneg v.1 _) _) fun r _ ↦
          pow_le_pow_left₀ (AbsoluteValue.nonneg v.1 _)
            (le_ciSup_of_le (Finite.bddAbove_range _) r le_rfl) _
    _ = (⨆ j : Fin m, v (x j)) ^ (∑ r : Fin m, α r) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = (⨆ j : Fin m, v (x j)) ^ D := by rw [← Finsupp.degree_eq_sum, hα]

omit [NumberField K] in
private lemma infinitePlace_sign_smul {s : ℕ} (w : InfinitePlace K) (σ : Equiv.Perm (Fin s))
    (a : K) : w (Equiv.Perm.sign σ • a) = w a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · simp [h1]
  · have hneg : (-1 : ℤˣ) • a = -a := by simp
    rw [h1, hneg]
    exact w.1.map_neg a

private lemma finitePlace_sign_smul {s : ℕ} (v : FinitePlace K) (σ : Equiv.Perm (Fin s))
    (a : K) : v (Equiv.Perm.sign σ • a) = v a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · simp [h1]
  · have hneg : (-1 : ℤˣ) • a = -a := by simp
    rw [h1, hneg]
    exact v.1.map_neg a

omit [NumberField K] in
private lemma infinitePlace_det_monomial_le {m D s : ℕ} (w : InfinitePlace K)
    (x : Fin s → Fin m → K) (α : Fin s → (Fin m →₀ ℕ)) (hα : ∀ j, (α j).degree = D) :
    w ((Matrix.of fun i j ↦ MvPolynomial.eval (x i) (MvPolynomial.monomial (α j) (1 : K))).det) ≤
      (s.factorial : ℝ) * ∏ i : Fin s, (⨆ r : Fin m, w (x i r)) ^ D := by
  rw [Matrix.det_apply]
  refine le_trans (infinitePlace_sum_le w Finset.univ _) ?_
  calc ∑ σ : Equiv.Perm (Fin s),
        w (Equiv.Perm.sign σ • ∏ j : Fin s,
          MvPolynomial.eval (x (σ j)) (MvPolynomial.monomial (α j) (1 : K)))
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), ∏ i : Fin s, (⨆ r : Fin m, w (x i r)) ^ D := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [infinitePlace_sign_smul, map_prod]
        have hperm : ∏ j : Fin s, (⨆ r : Fin m, w (x (σ j) r)) ^ D =
            ∏ i : Fin s, (⨆ r : Fin m, w (x i r)) ^ D :=
          Fintype.prod_equiv σ _ _ fun _ ↦ rfl
        rw [← hperm]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ AbsoluteValue.nonneg w.1 _) fun j _ ↦
          infinitePlace_eval_monomial_le w (α j) (hα j) (x (σ j))
    _ = (s.factorial : ℝ) * ∏ i : Fin s, (⨆ r : Fin m, w (x i r)) ^ D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma finitePlace_det_monomial_le {m D s : ℕ} (v : FinitePlace K)
    (x : Fin s → Fin m → K) (α : Fin s → (Fin m →₀ ℕ)) (hα : ∀ j, (α j).degree = D) :
    v ((Matrix.of fun i j ↦ MvPolynomial.eval (x i) (MvPolynomial.monomial (α j) (1 : K))).det) ≤
      ∏ i : Fin s, (⨆ r : Fin m, v (x i r)) ^ D := by
  rw [Matrix.det_apply]
  refine finitePlace_sum_le v Finset.univ _
    (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (Real.iSup_nonneg fun r ↦ AbsoluteValue.nonneg v.1 _) D)
    fun σ _ ↦ ?_
  rw [finitePlace_sign_smul, map_prod]
  have hperm : ∏ j : Fin s, (⨆ r : Fin m, v (x (σ j) r)) ^ D =
      ∏ i : Fin s, (⨆ r : Fin m, v (x i r)) ^ D :=
    Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  rw [← hperm]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ AbsoluteValue.nonneg v.1 _) fun j _ ↦
    finitePlace_eval_monomial_le v (α j) (hα j) (x (σ j))

/-- Converting an absolute multiplicative projective height bound `absMulHeight [x] ≤ B'` into a
relative multiplicative height bound `Height.mulHeight x ≤ B' ^ [K : ℚ]`. -/
theorem mulHeight_le_of_absMulHeight_le {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {B' : ℝ}
    (hB' : (Projectivization.mk K x hx).absMulHeight ≤ B') :
    Height.mulHeight x ≤ B' ^ Module.finrank ℚ K := by
  have hpos : 0 < Height.mulHeight x := Height.mulHeight_pos x
  have h1 : (Projectivization.mk K x hx).absMulHeight =
      (Height.mulHeight x) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [Projectivization.absMulHeight_def, Projectivization.mulHeight_mk]
  rw [h1] at hB'
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hpos.le _) hB' (Module.finrank ℚ K)
  rwa [Real.rpow_inv_natCast_pow hpos.le Module.finrank_pos.ne'] at hpow

/-- Pulling back finite multiplicative support along `FinitePlace.mk`. -/
theorem hasFiniteMulSupport_comp_mk {α : Type*} [One α] {g : FinitePlace K → α}
    (hg : g.HasFiniteMulSupport) :
    (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦ g (FinitePlace.mk v)).HasFiniteMulSupport :=
  hg.preimage fun v₁ _ v₂ _ h ↦ by
    rw [← FinitePlace.maximalIdeal_mk v₁, ← FinitePlace.maximalIdeal_mk v₂, h]

/-- A finite product of functions with finite multiplicative support has finite multiplicative
support. -/
theorem hasFiniteMulSupport_finset_prod {α ι : Type*} (S : Finset ι)
    (g : ι → α → ℝ) (hg : ∀ i ∈ S, (g i).HasFiniteMulSupport) :
    (fun x ↦ ∏ i ∈ S, g i x).HasFiniteMulSupport := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Set.finite_empty.subset fun x hx ↦ hx rfl
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∏ i ∈ insert a s, g i x) = fun x ↦ g a x * ∏ i ∈ s, g i x := by
      funext x; exact Finset.prod_insert ha
    rw [hEq]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma det_monomial_eq_zero_of_same_residue_smooth {n δ D k s : ℕ}
    (hks : (k + n).choose n ≤ s) (hs0 : 0 < s)
    {B' : ℝ} (_hB' : 1 ≤ B')
    {T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    (hT_prod : (s.factorial : ℝ) ^ Module.finrank ℚ K *
        B' ^ (Module.finrank ℚ K * D * s) <
        (∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ (n * (k + n).choose (n + 1)))
    {f : MvPolynomial (Fin (n + 2)) K} (hfh : f.IsHomogeneous δ) (hf0 : f ≠ 0)
    {x : Fin s → Fin (n + 2) → K} (hx_ne : ∀ i, x i ≠ 0)
    (hx_f : ∀ i, MvPolynomial.eval (x i) f = 0)
    (hx_ht : ∀ i, (Projectivization.mk K (x i) (hx_ne i)).absMulHeight ≤ B')
    (h_same : ∀ v ∈ T, ∀ i j, projReduceMod v (x i) (hx_ne i) = projReduceMod v (x j) (hx_ne j))
    (h_smooth : ∀ v ∈ T,
      FinitePlace.mk v (MvPolynomial.eval (x ⟨0, hs0⟩) (MvPolynomial.pderiv 0 f)) =
        (⨆ m : f.support, FinitePlace.mk v (f.coeff m)) *
          (⨆ r : Fin (n + 2), FinitePlace.mk v (x ⟨0, hs0⟩ r)) ^ (δ - 1))
    (α : Fin s → (Fin (n + 2) →₀ ℕ)) (hα : ∀ j, (α j).degree = D) :
    (Matrix.of fun i j ↦
      MvPolynomial.eval (x i) (MvPolynomial.monomial (α j) (1 : K))).det = 0 := by
  classical
  let K₀ : ℕ := n * (k + n).choose (n + 1)
  let d : ℕ := Module.finrank ℚ K
  let Δ : K := (Matrix.of fun i j ↦
    MvPolynomial.eval (x i) (MvPolynomial.monomial (α j) (1 : K))).det
  by_contra hΔ_ne
  have hprod1 := NumberField.prod_abs_eq_one hΔ_ne
  -- Infinite places bound
  have hinf : (∏ w : InfinitePlace K, w Δ ^ w.mult) ≤
      (s.factorial : ℝ) ^ d *
        ∏ i : Fin s, (∏ w : InfinitePlace K, (⨆ r : Fin (n + 2), w (x i r)) ^ w.mult) ^ D := by
    calc ∏ w : InfinitePlace K, w Δ ^ w.mult
      _ ≤ ∏ w : InfinitePlace K,
            ((s.factorial : ℝ) * ∏ i : Fin s, (⨆ r : Fin (n + 2), w (x i r)) ^ D) ^ w.mult := by
          refine Finset.prod_le_prod₀
            (fun w _ ↦ pow_nonneg (AbsoluteValue.nonneg w.1 _) _) fun w _ ↦ ?_
          exact pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _)
            (infinitePlace_det_monomial_le w x α hα) _
      _ = (∏ w : InfinitePlace K, (s.factorial : ℝ) ^ w.mult) *
            ∏ w : InfinitePlace K,
              ∏ i : Fin s, ((⨆ r : Fin (n + 2), w (x i r)) ^ D) ^ w.mult := by
          simp_rw [mul_pow, Finset.prod_pow]
          rw [Finset.prod_mul_distrib]
      _ = (s.factorial : ℝ) ^ d *
            ∏ i : Fin s, (∏ w : InfinitePlace K, (⨆ r : Fin (n + 2), w (x i r)) ^ w.mult) ^ D := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          rw [pow_right_comm]
  -- Finite places bound
  let indT : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    if v ∈ T then (v.asIdeal.absNorm : ℝ) ^ (-(K₀ : ℤ)) else 1
  have hsupp_ind : indT.HasFiniteMulSupport := by
    refine T.finite_toSet.subset fun v hv ↦ ?_
    by_contra hnot
    have hnot' : v ∉ T := Finset.mem_coe.not.mp hnot
    exact hv (by simp [indT, hnot'])
  have hsupp_x : ∀ i : Fin s,
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
        (⨆ r : Fin (n + 2), FinitePlace.mk v (x i r)) ^ D).HasFiniteMulSupport := fun i ↦ by
    have h1 := FinitePlace.hasFiniteMulSupport_iSup (hx_ne i)
    have h2 : (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
        ⨆ r : Fin (n + 2), FinitePlace.mk v (x i r)).HasFiniteMulSupport :=
      hasFiniteMulSupport_comp_mk h1
    exact h2.pow D
  have hsupp_prodx : (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
      ∏ i : Fin s, (⨆ r : Fin (n + 2), FinitePlace.mk v (x i r)) ^ D).HasFiniteMulSupport :=
    hasFiniteMulSupport_finset_prod Finset.univ _ fun i _ ↦ hsupp_x i
  have hsupp_Δ : (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
      FinitePlace.mk v Δ).HasFiniteMulSupport :=
    hasFiniteMulSupport_comp_mk (FinitePlace.hasFiniteMulSupport hΔ_ne)
  have hfin_le : (∏ᶠ v : FinitePlace K, v Δ) ≤
      ((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ *
        ∏ i : Fin s, (∏ᶠ v : FinitePlace K, ⨆ r : Fin (n + 2), v (x i r)) ^ D := by
    rw [← FinitePlace.finprod_comp_mk (fun v : FinitePlace K ↦ v Δ)]
    have hstep : (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), FinitePlace.mk v Δ) ≤
        ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          indT v * ∏ i : Fin s, (⨆ r : Fin (n + 2), FinitePlace.mk v (x i r)) ^ D := by
      refine finprod_le_finprod₀ hsupp_Δ
        (fun v ↦ AbsoluteValue.nonneg (FinitePlace.mk v).1 Δ)
        (hsupp_ind.mul hsupp_prodx) fun v ↦ ?_
      by_cases hv : v ∈ T
      · simp only [indT, hv, ↓reduceIte]
        refine finitePlace_det_le_of_same_residue_smooth hks v hfh hf0 hx_ne hx_f
          (h_same v hv) hs0 (h_smooth v hv)
          (fun j ↦ MvPolynomial.monomial (α j) (1 : K)) (fun j ↦ ?_) (fun j m ↦ ?_)
        · intro s hs
          rw [MvPolynomial.coeff_monomial] at hs
          split_ifs at hs with hEq
          · subst hEq
            rw [Finsupp.weight_apply]
            simp only [Pi.one_apply, smul_eq_mul, mul_one]
            rw [Finsupp.sum_fintype _ (fun _ a ↦ a) (fun _ ↦ rfl), ← Finsupp.degree_eq_sum]
            exact hα j
          · exact False.elim (hs rfl)
        · rw [MvPolynomial.coeff_monomial]
          split_ifs <;> simp
      · simp only [indT, hv, ↓reduceIte, one_mul]
        exact finitePlace_det_monomial_le (FinitePlace.mk v) x α hα
    refine le_trans hstep ?_
    rw [finprod_mul_distrib hsupp_ind hsupp_prodx]
    have hind_eq : (∏ᶠ v, indT v) = ((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ := by
      rw [finprod_eq_prod_of_mulSupport_subset indT (s := T) (fun v hv ↦ by
        by_contra hnot
        have hnot' : v ∉ T := Finset.mem_coe.not.mp hnot
        exact hv (by simp [indT, hnot']))]
      calc ∏ v ∈ T, indT v
        _ = ∏ v ∈ T, ((v.asIdeal.absNorm : ℝ) ^ K₀)⁻¹ :=
            Finset.prod_congr rfl fun v hv ↦ by simp [indT, hv, zpow_neg, zpow_natCast]
        _ = (∏ v ∈ T, (v.asIdeal.absNorm : ℝ) ^ K₀)⁻¹ := by rw [Finset.prod_inv_distrib]
        _ = ((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ := by rw [Finset.prod_pow]
    have hprodx_eq : (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          ∏ i : Fin s, (⨆ r : Fin (n + 2), FinitePlace.mk v (x i r)) ^ D) =
        ∏ i : Fin s, (∏ᶠ v : FinitePlace K, ⨆ r : Fin (n + 2), v (x i r)) ^ D := by
      rw [finprod_prod_comm Finset.univ _ (fun i _ ↦ hsupp_x i)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← finprod_pow
        (hasFiniteMulSupport_comp_mk (FinitePlace.hasFiniteMulSupport_iSup (hx_ne i))),
        FinitePlace.finprod_comp_mk (fun v : FinitePlace K ↦ ⨆ r : Fin (n + 2), v (x i r))]
    rw [hind_eq, hprodx_eq]
  have hmul : (1 : ℝ) ≤ (s.factorial : ℝ) ^ d *
      ((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ *
      ∏ i : Fin s, (Height.mulHeight (x i)) ^ D := by
    calc (1 : ℝ)
      _ = (∏ w : InfinitePlace K, w Δ ^ w.mult) * ∏ᶠ v : FinitePlace K, v Δ := hprod1.symm
      _ ≤ ((s.factorial : ℝ) ^ d *
            ∏ i : Fin s, (∏ w : InfinitePlace K, (⨆ r, w (x i r)) ^ w.mult) ^ D) *
          (((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ *
            ∏ i : Fin s, (∏ᶠ v : FinitePlace K, ⨆ r, v (x i r)) ^ D) := by
          refine mul_le_mul hinf hfin_le
            (finprod_nonneg fun v ↦ AbsoluteValue.nonneg v.1 Δ)
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦
              pow_nonneg (Finset.prod_nonneg fun w _ ↦
                pow_nonneg (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _) _) _))
      _ = (s.factorial : ℝ) ^ d * ((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ *
            ∏ i : Fin s, ((∏ w : InfinitePlace K, (⨆ r, w (x i r)) ^ w.mult) *
              ∏ᶠ v : FinitePlace K, ⨆ r, v (x i r)) ^ D := by
          simp_rw [mul_pow, Finset.prod_mul_distrib]
          ring
      _ = (s.factorial : ℝ) ^ d * ((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ *
            ∏ i : Fin s, (Height.mulHeight (x i)) ^ D := by
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [NumberField.mulHeight_eq (hx_ne i)]
  have hht_prod : (∏ i : Fin s, (Height.mulHeight (x i)) ^ D) ≤ B' ^ (d * D * s) := by
    calc ∏ i : Fin s, (Height.mulHeight (x i)) ^ D
      _ ≤ ∏ _i : Fin s, (B' ^ d) ^ D :=
          Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (Height.mulHeight_pos _).le D) fun i _ ↦
            pow_le_pow_left₀ (Height.mulHeight_pos _).le
              (mulHeight_le_of_absMulHeight_le (hx_ne i) (hx_ht i)) D
      _ = B' ^ (d * D * s) := by
          rw [Finset.prod_const, Finset.card_fin, ← pow_mul, ← pow_mul, mul_assoc]
  have hT_pos : 0 < (∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀ := by
    refine pow_pos (Finset.prod_pos fun v _ ↦ ?_) K₀
    exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  have hle1 : (1 : ℝ) ≤ (s.factorial : ℝ) ^ d * B' ^ (d * D * s) *
      ((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ := by
    calc (1 : ℝ)
      _ ≤ (s.factorial : ℝ) ^ d * ((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ *
            ∏ i : Fin s, (Height.mulHeight (x i)) ^ D := hmul
      _ ≤ (s.factorial : ℝ) ^ d * ((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ *
            B' ^ (d * D * s) :=
          mul_le_mul_of_nonneg_left hht_prod (by positivity)
      _ = (s.factorial : ℝ) ^ d * B' ^ (d * D * s) *
            ((∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀)⁻¹ := by ring
  have hcontra : (∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ K₀ ≤
      (s.factorial : ℝ) ^ d * B' ^ (d * D * s) := by
    have := mul_le_mul_of_nonneg_right hle1 hT_pos.le
    rw [one_mul, mul_assoc, inv_mul_cancel₀ hT_pos.ne', mul_one] at this
    exact this
  exact hT_prod.not_ge hcontra

/-- Single-bucket determinant auxiliary form construction: if points `x ∈ S` on the hypersurface
`V(f)` of height at most `B'` share a smooth residue modulo every prime `v ∈ T` and the norm
product of `T` exceeds the global determinant bound, then some nonzero degree-`D` homogeneous form
`G ∉ Ideal.span {f}` vanishes on `S`. -/
theorem exists_aux_form_of_bucket {n δ D k : ℕ} (_hD : δ ≤ D)
    (hks : (k + n).choose n ≤ (monomialBasis n δ D).card)
    {B' : ℝ} (hB' : 1 ≤ B')
    {T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    (hT_prod : ((monomialBasis n δ D).card.factorial : ℝ) ^ Module.finrank ℚ K *
        B' ^ (Module.finrank ℚ K * D * (monomialBasis n δ D).card) <
        (∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ (n * (k + n).choose (n + 1)))
    {f : MvPolynomial (Fin (n + 2)) K} (hfh : f.IsHomogeneous δ)
    (hf_monic : (MvPolynomial.finSuccEquiv K (n + 1) f).Monic)
    (hf_deg : (MvPolynomial.finSuccEquiv K (n + 1) f).natDegree = δ)
    (S : Set (Fin (n + 2) → K))
    (hS_ne : ∀ x ∈ S, x ≠ 0)
    (hS_f : ∀ x ∈ S, MvPolynomial.eval x f = 0)
    (hS_ht : ∀ x (hx : x ∈ S), (Projectivization.mk K x (hS_ne x hx)).absMulHeight ≤ B')
    (hS_same : ∀ v ∈ T, ∀ x (hx : x ∈ S) y (hy : y ∈ S),
      projReduceMod v x (hS_ne x hx) = projReduceMod v y (hS_ne y hy))
    (hS_smooth : ∀ v ∈ T, ∀ x ∈ S,
      FinitePlace.mk v (MvPolynomial.eval x (MvPolynomial.pderiv 0 f)) =
        (⨆ m : f.support, FinitePlace.mk v (f.coeff m)) *
          (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) ^ (δ - 1)) :
    ∃ G : MvPolynomial (Fin (n + 2)) K,
      G.IsHomogeneous D ∧ G ∉ Ideal.span {f} ∧ ∀ x ∈ S, MvPolynomial.eval x G = 0 := by
  classical
  let s : ℕ := (monomialBasis n δ D).card
  have hs0 : 0 < s := lt_of_lt_of_le (Nat.choose_pos (Nat.le_add_left n k)) hks
  have hf0 : f ≠ 0 := fun h0 ↦ hf_monic.ne_zero (by rw [h0, map_zero])
  let eB : Fin s ≃ monomialBasis n δ D := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let ev : (Fin (n + 2) → K) → (Fin s → K) := fun x j ↦
    MvPolynomial.eval x (MvPolynomial.monomial (eB j).1 (1 : K))
  let W : Submodule K (Fin s → K) := Submodule.span K (ev '' S)
  have hfinrank_lt : Module.finrank K W < s := by
    have hle : Module.finrank K W ≤ s := by
      calc Module.finrank K W
        _ ≤ Module.finrank K (Fin s → K) := Submodule.finrank_le W
        _ = s := by simp
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    obtain ⟨Bset, hBsub, hBspan, hBli⟩ := exists_linearIndependent K (ev '' S)
    have hB_fin : Bset.Finite := by
      by_contra hinf
      obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf (s + 1)
      have hli_t : LinearIndependent K (fun v : t ↦ (v : Fin s → K)) :=
        hBli.comp (fun v : t ↦ ⟨v.1, ht_sub v.2⟩) fun a b hab ↦
          Subtype.ext (Subtype.mk.inj hab)
      have hle_t := hli_t.fintype_card_le_finrank
      simp only [Fintype.card_coe, ht_card, Module.finrank_pi, Fintype.card_fin] at hle_t
      omega
    let Bfin : Finset (Fin s → K) := hB_fin.toFinset
    have hBcard : Bfin.card = s := by
      let bW : Module.Basis Bfin K W :=
        Module.Basis.mk (v := fun v : Bfin ↦ ⟨v.1, Submodule.subset_span (hBsub
          ((Set.Finite.mem_toFinset hB_fin).mp v.2))⟩)
          (by
            have hli1 : LinearIndependent K (fun v : Bfin ↦ (v : Fin s → K)) :=
              hBli.comp (fun v : Bfin ↦ ⟨v.1, (Set.Finite.mem_toFinset hB_fin).mp v.2⟩)
                fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)
            exact LinearIndependent.of_comp W.subtype hli1)
          (by
            intro ⟨w, hw⟩ _
            have hw' : w ∈ Submodule.span K Bset := hBspan.symm ▸ hw
            suffices hmem : ∀ u, u ∈ Submodule.span K Bset →
                ∀ hu : u ∈ W, (⟨u, hu⟩ : W) ∈ Submodule.span K
                  (Set.range fun v : Bfin ↦ (⟨v.1, Submodule.subset_span (hBsub
                    ((Set.Finite.mem_toFinset hB_fin).mp v.2))⟩ : W)) from hmem w hw' hw
            intro u hu
            refine Submodule.span_induction ?_ (fun _ ↦ Submodule.zero_mem _)
              (fun a b ha hb iha ihb hab ↦ by
                have haW : a ∈ W := by
                  change a ∈ Submodule.span K (ev '' S); rw [← hBspan]; exact ha
                have hbW : b ∈ W := by
                  change b ∈ Submodule.span K (ev '' S); rw [← hBspan]; exact hb
                exact Submodule.add_mem _ (iha haW) (ihb hbW))
              (fun r a ha iha hra ↦ by
                have haW : a ∈ W := by
                  change a ∈ Submodule.span K (ev '' S); rw [← hBspan]; exact ha
                exact Submodule.smul_mem _ r (iha haW)) hu
            intro v hv hvW
            exact Submodule.subset_span ⟨⟨v, (Set.Finite.mem_toFinset hB_fin).mpr hv⟩, rfl⟩)
      have hcard := Module.finrank_eq_card_basis bW
      rw [Fintype.card_coe, hEq] at hcard
      exact hcard.symm
    let eFin : Fin s ≃ Bfin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
    have hpre : ∀ i : Fin s, ∃ x ∈ S, ev x = (eFin i).1 := fun i ↦
      hBsub ((Set.Finite.mem_toFinset hB_fin).mp (eFin i).2)
    let x : Fin s → Fin (n + 2) → K := fun i ↦ (hpre i).choose
    have hxS : ∀ i, x i ∈ S := fun i ↦ (hpre i).choose_spec.1
    have hxeq : ∀ i, ev (x i) = (eFin i).1 := fun i ↦ (hpre i).choose_spec.2
    have hli_rows : LinearIndependent K fun i : Fin s ↦ ev (x i) := by
      have hEqFun : (fun i : Fin s ↦ ev (x i)) =
          (fun v : Bset ↦ (v : Fin s → K)) ∘
            (fun i : Fin s ↦ ⟨(eFin i).1, (Set.Finite.mem_toFinset hB_fin).mp (eFin i).2⟩) := by
        funext i; exact hxeq i
      rw [hEqFun]
      exact hBli.comp _ fun a b hab ↦
        eFin.injective (Subtype.ext (Subtype.mk.inj hab))
    have hdet_ne : (Matrix.of fun i j ↦
        MvPolynomial.eval (x i) (MvPolynomial.monomial (eB j).1 (1 : K))).det ≠ 0 :=
      det_ne_zero_of_linearIndependent_rows hli_rows
    have hdet_zero := det_monomial_eq_zero_of_same_residue_smooth hks hs0 hB' hT_prod hfh hf0
      (fun i ↦ hS_ne (x i) (hxS i)) (fun i ↦ hS_f (x i) (hxS i))
      (fun i ↦ hS_ht (x i) (hxS i))
      (fun v hv i j ↦ hS_same v hv (x i) (hxS i) (x j) (hxS j))
      (fun v hv ↦ hS_smooth v hv (x ⟨0, hs0⟩) (hxS ⟨0, hs0⟩))
      (fun j ↦ (eB j).1) (fun j ↦ (mem_monomialBasis.mp (eB j).2).1)
    exact hdet_ne hdet_zero
  -- Extract nonzero vector in orthogonal complement of W
  let bW := Module.finBasis K W
  let L : (Fin s → K) →ₗ[K] (Fin (Module.finrank K W) → K) :=
    { toFun := fun c i ↦ ∑ j : Fin s, c j * (bW i : Fin s → K) j
      map_add' := fun c₁ c₂ ↦ by funext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by funext i; simp [mul_assoc, Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank K (Fin s → K) = s := by simp
    have hrng : Module.finrank K (LinearMap.range L) ≤ Module.finrank K W := by
      calc Module.finrank K (LinearMap.range L)
        _ ≤ Module.finrank K (Fin (Module.finrank K W) → K) := Submodule.finrank_le _
        _ = Module.finrank K W := by simp
    omega
  obtain ⟨⟨c, hc_ker⟩, hc_ne0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hc_ne : c ≠ 0 := fun h0 ↦ hc_ne0 (Subtype.ext h0)
  let coeffOf : (Fin (n + 2) →₀ ℕ) → K := fun m ↦
    if hm : m ∈ monomialBasis n δ D then c (eB.symm ⟨m, hm⟩) else 0
  let G : MvPolynomial (Fin (n + 2)) K :=
    ∑ m ∈ monomialBasis n δ D, MvPolynomial.monomial m (coeffOf m)
  refine ⟨G, isHomogeneous_sum_monomialBasis coeffOf, ?_, ?_⟩
  · refine notMem_span_singleton_of_monomialBasis hf_monic hf_deg ?_
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
    refine ⟨(eB j₀).1, (eB j₀).2, ?_⟩
    simp only [coeffOf, (eB j₀).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    exact hj₀
  · intro x hx
    have hev_mem : ev x ∈ W := Submodule.subset_span ⟨x, hx, rfl⟩
    have hG_eval : MvPolynomial.eval x G = ∑ j : Fin s, c j * ev x j := by
      dsimp only [G]
      rw [map_sum]
      calc ∑ m ∈ monomialBasis n δ D, MvPolynomial.eval x (MvPolynomial.monomial m (coeffOf m))
        _ = ∑ m : monomialBasis n δ D,
              MvPolynomial.eval x (MvPolynomial.monomial m.1 (coeffOf m.1)) :=
            (Finset.sum_coe_sort (monomialBasis n δ D) _).symm
        _ = ∑ j : Fin s, MvPolynomial.eval x (MvPolynomial.monomial (eB j).1 (coeffOf (eB j).1)) :=
            Fintype.sum_equiv eB.symm _ _ fun m ↦ by simp
        _ = ∑ j : Fin s, c j * ev x j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [coeffOf, (eB j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, ev,
              MvPolynomial.eval_monomial, one_mul]
    rw [hG_eval]
    have hrep : (⟨ev x, hev_mem⟩ : W) = ∑ i : Fin (Module.finrank K W),
        (bW.repr ⟨ev x, hev_mem⟩ i) • bW i := (bW.sum_repr ⟨ev x, hev_mem⟩).symm
    have hrep_val : ev x = ∑ i : Fin (Module.finrank K W),
        (bW.repr ⟨ev x, hev_mem⟩ i) • (bW i : Fin s → K) := by
      have h := congrArg Subtype.val hrep
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
    rw [hrep_val]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hLi : ∑ j : Fin s, c j * (bW i : Fin s → K) j = 0 :=
      congrFun (LinearMap.mem_ker.mp hc_ker) i
    calc ∑ j : Fin s, c j * ((bW.repr ⟨ev x, hev_mem⟩ i) * (bW i : Fin s → K) j)
      _ = (bW.repr ⟨ev x, hev_mem⟩ i) * ∑ j : Fin s, c j * (bW i : Fin s → K) j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hLi, mul_zero]

end GlobalDetBucket

/-! ### Part 3: Heath-Brown Large-Height Lemma and Bad-Prime Product Bound -/

section HeathBrownAndBadPrimes

variable {K : Type*} [Field K] [NumberField K]

/-- For `1 ≤ δ`, there are at least `2` degree-`δ` monomials in `n + 2` variables. -/
theorem card_monomialsOfDeg_ge_two {n δ : ℕ} (_hn : 1 ≤ n) (hδ : 1 ≤ δ) :
    2 ≤ (monomialsOfDeg (n + 2) δ).card := by
  let a : Fin (n + 2) →₀ ℕ := Finsupp.single 0 δ
  let b : Fin (n + 2) →₀ ℕ := Finsupp.single 1 δ
  have ha : a ∈ monomialsOfDeg (n + 2) δ := by
    rw [mem_monomialsOfDeg, Finsupp.degree_eq_sum]
    simp [a, Finsupp.single_apply]
  have hb : b ∈ monomialsOfDeg (n + 2) δ := by
    rw [mem_monomialsOfDeg, Finsupp.degree_eq_sum]
    simp [b, Finsupp.single_apply]
  have hab : a ≠ b := by
    intro h0
    have := congrArg (fun f : Fin (n + 2) →₀ ℕ ↦ f 0) h0
    have h10 : (1 : Fin (n + 2)) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    simp only [a, b, Finsupp.single_apply, ↓reduceIte, h10] at this
    omega
  have hsub : ({a, b} : Finset (Fin (n + 2) →₀ ℕ)) ⊆ monomialsOfDeg (n + 2) δ := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact ha
    · rw [Finset.mem_singleton.mp hm']; exact hb
  calc 2 = ({a, b} : Finset (Fin (n + 2) →₀ ℕ)).card := (Finset.card_pair hab).symm
    _ ≤ (monomialsOfDeg (n + 2) δ).card := Finset.card_le_card hsub

omit [NumberField K] in
private lemma eq_C_mul_of_isHomogeneous_mul {m δ : ℕ} {f G q : MvPolynomial (Fin m) K}
    (hfh : f.IsHomogeneous δ) (hf0 : f ≠ 0) (hGh : G.IsHomogeneous δ) (hEq : G = f * q) :
    ∃ a : K, G = a • f := by
  refine ⟨q.coeff 0, ?_⟩
  have hq0 : q = MvPolynomial.C (q.coeff 0) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
    rw [Finset.sum_eq_single 0]
    · exact MvPolynomial.homogeneousComponent_zero q
    · intro k _ hk0
      have hmul0 : f * MvPolynomial.homogeneousComponent k q = 0 := by
        have hcomp : MvPolynomial.homogeneousComponent (δ + k) G = 0 := by
          rw [MvPolynomial.homogeneousComponent_of_mem hGh]
          simp [hk0]
        have hfg : MvPolynomial.homogeneousComponent (δ + k) (f * q) =
            f * MvPolynomial.homogeneousComponent k q := by
          ext s
          rw [MvPolynomial.coeff_homogeneousComponent]
          split_ifs with hs
          · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [MvPolynomial.coeff_homogeneousComponent]
            by_cases hf1 : f.coeff p.1 = 0
            · simp [hf1]
            · have hp1 : p.1.degree = δ := by
                have hw := hfh hf1
                rw [Finsupp.weight_apply] at hw
                simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
                rw [Finsupp.sum_fintype _ (fun _ a ↦ a) (fun _ ↦ rfl),
                  ← Finsupp.degree_eq_sum] at hw
                exact hw
              have hp2 : p.2.degree = k := by
                have hadd : p.1 + p.2 = s := Finset.mem_antidiagonal.mp hp
                have hsum : p.1.degree + p.2.degree = s.degree := by
                  rw [← hadd, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
                  simp_rw [Finsupp.add_apply]
                  exact (Finset.sum_add_distrib).symm
                omega
              simp only [hp2, ↓reduceIte]
          · symm
            rw [MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            by_cases hf1 : f.coeff p.1 = 0
            · simp [hf1]
            · rw [MvPolynomial.coeff_homogeneousComponent]
              split_ifs with hw2
              · exfalso
                apply hs
                have hadd : p.1 + p.2 = s := Finset.mem_antidiagonal.mp hp
                have hp1 : p.1.degree = δ := by
                  have hw := hfh hf1
                  rw [Finsupp.weight_apply] at hw
                  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
                  rw [Finsupp.sum_fintype _ (fun _ a ↦ a) (fun _ ↦ rfl),
                    ← Finsupp.degree_eq_sum] at hw
                  exact hw
                rw [← hadd, Finsupp.degree_eq_sum]
                simp_rw [Finsupp.add_apply]
                rw [Finset.sum_add_distrib, ← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum,
                  hp1, hw2]
              · simp
        rw [← hfg, ← hEq, hcomp]
      exact (mul_eq_zero.mp hmul0).resolve_left hf0
    · intro h0
      rw [MvPolynomial.homogeneousComponent_zero]
      have hc0 : q.coeff 0 = 0 := by
        by_contra hne
        have hmem : (0 : ℕ) ∈ Finset.range (q.totalDegree + 1) :=
          Finset.mem_range.mpr (Nat.succ_pos _)
        exact h0 hmem
      simp [hc0]
  rw [hEq]
  conv_lhs => rw [hq0]
  rw [mul_comm, MvPolynomial.smul_eq_C_mul]

/-- **Heath-Brown large-height dichotomy**: either an auxiliary degree-`δ` form `G ∉ Ideal.span {f}`
vanishes on all smooth points of `V(f)` of height `≤ B'`, or `f.mulHeight` is bounded polynomially
in `B'`. -/
theorem heathBrown_height_or_aux_form {n δ : ℕ} (hn : 1 ≤ n) (hδ : 1 ≤ δ)
    {B' : ℝ} (_hB' : 1 ≤ B')
    {f : MvPolynomial (Fin (n + 2)) K} (hfh : f.IsHomogeneous δ) (hf0 : f ≠ 0) :
    (∃ G : MvPolynomial (Fin (n + 2)) K,
        G.IsHomogeneous δ ∧ G ∉ Ideal.span {f} ∧
        ∀ (x : Fin (n + 2) → K) (hx : x ≠ 0),
          MvPolynomial.eval x f = 0 →
          (Projectivization.mk K x hx).absMulHeight ≤ B' →
          MvPolynomial.eval x (MvPolynomial.pderiv 0 f) ≠ 0 →
          MvPolynomial.eval x G = 0) ∨
      f.mulHeight ≤
        (((monomialsOfDeg (n + 2) δ).card - 1).factorial : ℝ) ^ Module.finrank ℚ K *
          B' ^ (Module.finrank ℚ K * δ * ((monomialsOfDeg (n + 2) δ).card - 1)) := by
  classical
  let M_δ := monomialsOfDeg (n + 2) δ
  let N : ℕ := M_δ.card
  have hN2 : 2 ≤ N := card_monomialsOfDeg_ge_two hn hδ
  let N' : ℕ := N - 1
  have hN_eq : N = N' + 1 := by omega
  let eM : Fin (N' + 1) ≃ M_δ :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hN_eq)).symm
  let P_sm : Set (Fin (n + 2) → K) :=
    {x | ∃ hx : x ≠ 0, MvPolynomial.eval x f = 0 ∧
      (Projectivization.mk K x hx).absMulHeight ≤ B' ∧
      MvPolynomial.eval x (MvPolynomial.pderiv 0 f) ≠ 0}
  let ev : (Fin (n + 2) → K) → (Fin (N' + 1) → K) := fun x j ↦
    MvPolynomial.eval x (MvPolynomial.monomial (eM j).1 (1 : K))
  let W : Submodule K (Fin (N' + 1) → K) := Submodule.span K (ev '' P_sm)
  let cf : Fin (N' + 1) → K := fun j ↦ f.coeff (eM j).1
  have hsupp_f : f.support ⊆ M_δ := fun m hm ↦ by
    rw [mem_monomialsOfDeg]
    have hw := hfh (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at hw
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
    rw [Finsupp.sum_fintype _ (fun _ a ↦ a) (fun _ ↦ rfl), ← Finsupp.degree_eq_sum] at hw
    exact hw
  have hcf_ne : cf ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf0
    intro h0
    have hj := congrFun h0 (eM.symm ⟨m, hsupp_f hm⟩)
    simp only [cf, Equiv.apply_symm_apply, Pi.zero_apply] at hj
    exact (MvPolynomial.mem_support_iff.mp hm) hj
  have hcf_orth : ∀ v ∈ W, ∑ j : Fin (N' + 1), cf j * v j = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simp [mul_add, Finset.sum_add_distrib, ha, hb])
      (fun r a _ ha ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j, cf j * (r * a j) = r * ∑ j, cf j * a j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [ha, mul_zero]) hv
    rintro _ ⟨x, ⟨_, hxf, _, _⟩, rfl⟩
    have hsum : ∑ j : Fin (N' + 1), cf j * ev x j = MvPolynomial.eval x f := by
      have hrhs : MvPolynomial.eval x f =
          ∑ m ∈ M_δ, MvPolynomial.eval x (MvPolynomial.monomial m (f.coeff m)) := by
        conv_lhs => rw [f.as_sum, map_sum]
        exact Finset.sum_subset hsupp_f fun m _ hnot ↦ by
          rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, map_zero]
      rw [hrhs, ← Finset.sum_coe_sort M_δ]
      exact (Fintype.sum_equiv eM.symm _ _ fun m ↦ by
        simp [cf, ev, MvPolynomial.eval_monomial]).symm
    rw [hsum, hxf]
  have hfinrank_le : Module.finrank K W ≤ N' := by
    let φ : (Fin (N' + 1) → K) →ₗ[K] K :=
      { toFun := fun v ↦ ∑ j : Fin (N' + 1), cf j * v j
        map_add' := fun a b ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    have hW_ker : W ≤ LinearMap.ker φ := fun v hv ↦ hcf_orth v hv
    have hφ_ne : φ ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hcf_ne
      intro h0
      have h1 : φ (Pi.single j₀ 1) = 0 := by rw [h0]; rfl
      have h2 : φ (Pi.single j₀ 1) = cf j₀ := by
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
      rw [h2] at h1
      exact hj₀ h1
    have hrange_pos : 1 ≤ Module.finrank K (LinearMap.range φ) := by
      by_contra h0
      have hbot : LinearMap.range φ = ⊥ :=
        Submodule.finrank_eq_zero.mp (by omega)
      apply hφ_ne
      refine LinearMap.ext fun v ↦ ?_
      have : φ v ∈ (⊥ : Submodule K K) := hbot ▸ LinearMap.mem_range_self φ v
      exact (Submodule.mem_bot K).mp this
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank K (Fin (N' + 1) → K) = N' + 1 := by simp
    have hW_le := Submodule.finrank_mono hW_ker
    omega
  by_cases hlt : Module.finrank K W < N'
  · -- Case 1: finrank W < N', orthogonal complement has dim ≥ 2, pick G not a scalar multiple of f
    left
    let bW := Module.finBasis K W
    let L : (Fin (N' + 1) → K) →ₗ[K] (Fin (Module.finrank K W) → K) :=
      { toFun := fun c i ↦ ∑ j : Fin (N' + 1), c j * (bW i : Fin (N' + 1) → K) j
        map_add' := fun a b ↦ by funext i; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by funext i; simp [mul_assoc, Finset.mul_sum] }
    have hker_ge2 : 2 ≤ Module.finrank K (LinearMap.ker L) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hdom : Module.finrank K (Fin (N' + 1) → K) = N' + 1 := by simp
      have hrng : Module.finrank K (LinearMap.range L) ≤ Module.finrank K W := by
        calc Module.finrank K (LinearMap.range L)
          _ ≤ Module.finrank K (Fin (Module.finrank K W) → K) := Submodule.finrank_le _
          _ = Module.finrank K W := by simp
      omega
    have hexists_c :
        ∃ c ∈ LinearMap.ker L, c ∉ Submodule.span K ({cf} : Set (Fin (N' + 1) → K)) := by
      by_contra hno
      push Not at hno
      have hle_span : LinearMap.ker L ≤ Submodule.span K ({cf} : Set (Fin (N' + 1) → K)) := hno
      have h1 := Submodule.finrank_mono hle_span
      have h2 : Module.finrank K (Submodule.span K ({cf} : Set (Fin (N' + 1) → K))) ≤ 1 :=
        (finrank_span_singleton hcf_ne).le
      omega
    rcases hexists_c with ⟨c, hc_ker, hc_not_span⟩
    let G : MvPolynomial (Fin (n + 2)) K :=
      ∑ j : Fin (N' + 1), MvPolynomial.monomial (eM j).1 (c j)
    have hG_hom : G.IsHomogeneous δ := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
      have hd : (eM j).1.degree = δ := mem_monomialsOfDeg.mp (eM j).2
      intro s hs
      rw [MvPolynomial.coeff_monomial] at hs
      split_ifs at hs with hEq
      · subst hEq
        rw [Finsupp.weight_apply]
        simp only [Pi.one_apply, smul_eq_mul, mul_one]
        rw [Finsupp.sum_fintype _ (fun _ a ↦ a) (fun _ ↦ rfl), ← Finsupp.degree_eq_sum]
        exact hd
      · exact False.elim (hs rfl)
    have hG_not_span : G ∉ Ideal.span {f} := by
      intro hmem
      rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
      obtain ⟨a, ha⟩ := eq_C_mul_of_isHomogeneous_mul hfh hf0 hG_hom hq
      apply hc_not_span
      rw [Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      funext j
      have hj := congrArg (fun p : MvPolynomial (Fin (n + 2)) K ↦ p.coeff (eM j).1) ha
      have hGc : G.coeff (eM j).1 = c j := by
        dsimp only [G]
        rw [MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          have hne : (eM b).1 ≠ (eM j).1 := fun hEq ↦ hb (eM.injective (Subtype.ext hEq))
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
      rw [hGc, MvPolynomial.coeff_smul] at hj
      exact hj.symm
    refine ⟨G, hG_hom, hG_not_span, fun x hx hxf hxht hxsm ↦ ?_⟩
    have hev_mem : ev x ∈ W := Submodule.subset_span ⟨x, ⟨hx, hxf, hxht, hxsm⟩, rfl⟩
    have hG_eval : MvPolynomial.eval x G = ∑ j : Fin (N' + 1), c j * ev x j := by
      dsimp only [G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ev, MvPolynomial.eval_monomial]
    rw [hG_eval]
    have hrep_val : ev x = ∑ i : Fin (Module.finrank K W),
        (bW.repr ⟨ev x, hev_mem⟩ i) • (bW i : Fin (N' + 1) → K) := by
      have h := congrArg Subtype.val (bW.sum_repr ⟨ev x, hev_mem⟩).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
    rw [hrep_val]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hLi : ∑ j : Fin (N' + 1), c j * (bW i : Fin (N' + 1) → K) j = 0 :=
      congrFun (LinearMap.mem_ker.mp hc_ker) i
    calc ∑ j : Fin (N' + 1), c j * ((bW.repr ⟨ev x, hev_mem⟩ i) * (bW i : Fin (N' + 1) → K) j)
      _ = (bW.repr ⟨ev x, hev_mem⟩ i) * ∑ j : Fin (N' + 1), c j * (bW i : Fin (N' + 1) → K) j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hLi, mul_zero]
  · -- Case 2: finrank W = N', compute Cramer minors of N' × (N' + 1) evaluation matrix
    right
    have hW_eq : Module.finrank K W = N' := by omega
    obtain ⟨Bset, hBsub, hBspan, hBli⟩ := exists_linearIndependent K (ev '' P_sm)
    have hB_fin : Bset.Finite := by
      by_contra hinf
      obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf (N' + 2)
      have hli_t : LinearIndependent K (fun v : t ↦ (v : Fin (N' + 1) → K)) :=
        hBli.comp (fun v : t ↦ ⟨v.1, ht_sub v.2⟩) fun a b hab ↦
          Subtype.ext (Subtype.mk.inj hab)
      have hle_t := hli_t.fintype_card_le_finrank
      simp only [Fintype.card_coe, ht_card, Module.finrank_pi, Fintype.card_fin] at hle_t
      omega
    let Bfin : Finset (Fin (N' + 1) → K) := hB_fin.toFinset
    have hBcard : Bfin.card = N' := by
      let bW : Module.Basis Bfin K W :=
        Module.Basis.mk (v := fun v : Bfin ↦ ⟨v.1, Submodule.subset_span (hBsub
          ((Set.Finite.mem_toFinset hB_fin).mp v.2))⟩)
          (LinearIndependent.of_comp W.subtype (hBli.comp
            (fun v : Bfin ↦ ⟨v.1, (Set.Finite.mem_toFinset hB_fin).mp v.2⟩)
            fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)))
          (by
            intro ⟨w, hw⟩ _
            have hw' : w ∈ Submodule.span K Bset := hBspan.symm ▸ hw
            suffices hmem : ∀ u, u ∈ Submodule.span K Bset →
                ∀ hu : u ∈ W, (⟨u, hu⟩ : W) ∈ Submodule.span K
                  (Set.range fun v : Bfin ↦ (⟨v.1, Submodule.subset_span (hBsub
                    ((Set.Finite.mem_toFinset hB_fin).mp v.2))⟩ : W)) from hmem w hw' hw
            intro u hu
            refine Submodule.span_induction ?_ (fun _ ↦ Submodule.zero_mem _)
              (fun a b ha hb iha ihb hab ↦ by
                have haW : a ∈ W := by
                  change a ∈ Submodule.span K (ev '' P_sm); rw [← hBspan]; exact ha
                have hbW : b ∈ W := by
                  change b ∈ Submodule.span K (ev '' P_sm); rw [← hBspan]; exact hb
                exact Submodule.add_mem _ (iha haW) (ihb hbW))
              (fun r a ha iha hra ↦ by
                have haW : a ∈ W := by
                  change a ∈ Submodule.span K (ev '' P_sm); rw [← hBspan]; exact ha
                exact Submodule.smul_mem _ r (iha haW)) hu
            intro v hv hvW
            exact Submodule.subset_span ⟨⟨v, (Set.Finite.mem_toFinset hB_fin).mpr hv⟩, rfl⟩)
      have hc := Module.finrank_eq_card_basis bW
      rw [Fintype.card_coe, hW_eq] at hc
      exact hc.symm
    let eFin : Fin N' ≃ Bfin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
    have hpre : ∀ i : Fin N', ∃ z ∈ P_sm, ev z = (eFin i).1 := fun i ↦
      hBsub ((Set.Finite.mem_toFinset hB_fin).mp (eFin i).2)
    let z : Fin N' → Fin (n + 2) → K := fun i ↦ (hpre i).choose
    have hzP : ∀ i, z i ∈ P_sm := fun i ↦ (hpre i).choose_spec.1
    have hz_ne : ∀ i, z i ≠ 0 := fun i ↦ (hzP i).1
    have hz_ht : ∀ i, (Projectivization.mk K (z i) (hz_ne i)).absMulHeight ≤ B' :=
      fun i ↦ (hzP i).2.2.1
    have hzeq : ∀ i, ev (z i) = (eFin i).1 := fun i ↦ (hpre i).choose_spec.2
    let A : Matrix (Fin N') (Fin (N' + 1)) K := Matrix.of fun i j ↦ ev (z i) j
    have hA_rows_li : LinearIndependent K fun i : Fin N' ↦ A i := by
      have hEqFun : (fun i : Fin N' ↦ A i) =
          (fun v : Bset ↦ (v : Fin (N' + 1) → K)) ∘
            (fun i : Fin N' ↦ ⟨(eFin i).1, (Set.Finite.mem_toFinset hB_fin).mp (eFin i).2⟩) := by
        funext i; exact hzeq i
      rw [hEqFun]
      exact hBli.comp _ fun a b hab ↦
        eFin.injective (Subtype.ext (Subtype.mk.inj hab))
    -- Define the Cramer vector c_cr : Fin (N' + 1) → K
    let c_cr : Fin (N' + 1) → K := fun j ↦
      (-1 : K) ^ (j : ℕ) * (Matrix.of fun i k : Fin N' ↦ A i (j.succAbove k)).det
    have hc_cr_ker : ∀ i : Fin N', ∑ j : Fin (N' + 1), A i j * c_cr j = 0 := by
      intro i₀
      let Bmat : Matrix (Fin (N' + 1)) (Fin (N' + 1)) K :=
        Matrix.of fun r j ↦ Fin.cases (A i₀ j) (fun i ↦ A i j) r
      have hBdet0 : Bmat.det = 0 :=
        Matrix.det_zero_of_row_eq (i := 0) (j := i₀.succ) (Fin.succ_ne_zero i₀).symm (by
          funext j; simp [Bmat])
      rw [Matrix.det_succ_row_zero] at hBdet0
      rw [← hBdet0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub_eq : Bmat.submatrix Fin.succ j.succAbove =
          Matrix.of fun i k : Fin N' ↦ A i (j.succAbove k) := by
        ext i k; simp [Bmat]
      simp only [c_cr, Bmat, Matrix.of_apply, Fin.cases_zero, hsub_eq]
      ring
    -- Show c_cr ≠ 0 by column rank = N'
    have hc_cr_ne : c_cr ≠ 0 := by
      let T_A : (Fin (N' + 1) → K) →ₗ[K] (Fin N' → K) := Matrix.mulVecLin A
      have hT_surj : Function.Surjective T_A := by
        -- ker (transpose of T_A) = ⊥ since rows of A are linearly independent
        let T_t : (Fin N' → K) →ₗ[K] (Fin (N' + 1) → K) := Matrix.mulVecLin A.transpose
        have hTt_inj : Function.Injective T_t := by
          rw [injective_iff_map_eq_zero]
          intro u hu
          have hsum : ∑ i : Fin N', u i • A i = 0 := by
            funext j
            have hj := congrFun hu j
            simpa [T_t, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
          exact funext (Fintype.linearIndependent_iff.mp hA_rows_li u hsum)
        -- If range T_A ≠ ⊤, pick nonzero functional vanishing on range T_A
        by_contra hnot_surj
        have hrng_lt : Module.finrank K (LinearMap.range T_A) < N' := by
          have hle : Module.finrank K (LinearMap.range T_A) ≤ N' := by
            calc Module.finrank K (LinearMap.range T_A)
              _ ≤ Module.finrank K (Fin N' → K) := Submodule.finrank_le _
              _ = N' := by simp
          refine lt_of_le_of_ne hle fun hEq ↦ hnot_surj ?_
          have htop : LinearMap.range T_A = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [hEq]; simp)
          intro y
          have hy : y ∈ LinearMap.range T_A := htop ▸ Submodule.mem_top
          exact hy
        let bR := Module.finBasis K (LinearMap.range T_A)
        let L_R : (Fin N' → K) →ₗ[K] (Fin (Module.finrank K (LinearMap.range T_A)) → K) :=
          { toFun := fun u k ↦ ∑ i : Fin N', u i * (bR k : Fin N' → K) i
            map_add' := fun a b ↦ by funext k; simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun r a ↦ by funext k; simp [mul_assoc, Finset.mul_sum] }
        have hkerR_pos : 0 < Module.finrank K (LinearMap.ker L_R) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker L_R
          have hdom : Module.finrank K (Fin N' → K) = N' := by simp
          have hrng : Module.finrank K (LinearMap.range L_R) ≤
              Module.finrank K (LinearMap.range T_A) := by
            calc Module.finrank K (LinearMap.range L_R)
              _ ≤ Module.finrank K (Fin (Module.finrank K (LinearMap.range T_A)) → K) :=
                  Submodule.finrank_le _
              _ = Module.finrank K (LinearMap.range T_A) := by simp
          omega
        obtain ⟨⟨u, hu_ker⟩, hu_ne0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hkerR_pos
        have hu_ne : u ≠ 0 := fun h0 ↦ hu_ne0 (Subtype.ext h0)
        have hTu0 : T_t u = 0 := by
          funext j
          have hcol_mem : (fun i ↦ A i j) ∈ LinearMap.range T_A := by
            refine ⟨Pi.single j 1, ?_⟩
            funext i
            simp [T_A, Matrix.mulVec, dotProduct, Pi.single_apply]
          have hrep : (fun i ↦ A i j) = ∑ k : Fin (Module.finrank K (LinearMap.range T_A)),
              (bR.repr ⟨fun i ↦ A i j, hcol_mem⟩ k) • (bR k : Fin N' → K) := by
            have h := congrArg Subtype.val (bR.sum_repr ⟨fun i ↦ A i j, hcol_mem⟩).symm
            simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
          change ∑ i : Fin N', A i j * u i = 0
          have hrew : (∑ i : Fin N', A i j * u i) = ∑ i : Fin N', u i * (fun i ↦ A i j) i :=
            Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          rw [hrew, hrep]
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hLk : ∑ i : Fin N', u i * (bR k : Fin N' → K) i = 0 :=
            congrFun (LinearMap.mem_ker.mp hu_ker) k
          calc ∑ i : Fin N', u i * ((bR.repr ⟨fun i ↦ A i j, hcol_mem⟩ k) * (bR k : Fin N' → K) i)
            _ = (bR.repr ⟨fun i ↦ A i j, hcol_mem⟩ k) *
                  ∑ i : Fin N', u i * (bR k : Fin N' → K) i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = 0 := by rw [hLk, mul_zero]
        exact hu_ne (hTt_inj (by rw [hTu0, map_zero]))
      -- Columns span Fin N' → K, so some N' columns are linearly independent
      let col : Fin (N' + 1) → (Fin N' → K) := fun j i ↦ A i j
      have hcol_span : Submodule.span K (Set.range col) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        obtain ⟨v, hv⟩ := hT_surj y
        have hy_eq : y = ∑ j : Fin (N' + 1), v j • col j := by
          funext i
          have hi := congrFun hv i
          simpa [T_A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, col, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, mul_comm] using hi.symm
        rw [hy_eq]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨Cset, hCsub, hCspan, hCli⟩ := exists_linearIndependent K (Set.range col)
      have hC_fin : Cset.Finite := (Set.finite_range col).subset hCsub
      let Cfin : Finset (Fin N' → K) := hC_fin.toFinset
      have hCcard : Cfin.card = N' := by
        let bC : Module.Basis Cfin K (Fin N' → K) :=
          Module.Basis.mk (v := fun v : Cfin ↦ (v : Fin N' → K))
            (hCli.comp (fun v : Cfin ↦ ⟨v.1, (Set.Finite.mem_toFinset hC_fin).mp v.2⟩)
              fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab))
            (by
              have hr : Set.range (fun v : Cfin ↦ (v : Fin N' → K)) = Cset := by ext y; simp [Cfin]
              rw [hr, hCspan, hcol_span])
        have hc := Module.finrank_eq_card_basis bC
        simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hc
        exact hc.symm
      let eC : Fin N' ≃ Cfin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCcard])).symm
      let g : Fin N' → Fin (N' + 1) := fun k ↦
        (hCsub ((Set.Finite.mem_toFinset hC_fin).mp (eC k).2)).choose
      have hg_col : ∀ k, col (g k) = (eC k).1 := fun k ↦
        (hCsub ((Set.Finite.mem_toFinset hC_fin).mp (eC k).2)).choose_spec
      have hg_inj : Function.Injective g := fun a b hab ↦
        eC.injective (Subtype.ext (by rw [← hg_col a, ← hg_col b, hab]))
      -- Find the unique j₀ ∉ range g
      have hcard_img : (Finset.univ.image g).card = N' := by
        rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
      have hexists_j0 : ∃ j₀ : Fin (N' + 1), j₀ ∉ Finset.univ.image g := by
        by_contra hno
        push Not at hno
        have huniv : Finset.univ ⊆ Finset.univ.image g := fun j _ ↦ hno j
        have hle := Finset.card_le_card huniv
        rw [Finset.card_fin, hcard_img] at hle
        omega
      rcases hexists_j0 with ⟨j₀, hj₀_not⟩
      -- Then range g = range j₀.succAbove, so j₀.succAbove permutes g
      have hmem_succ : ∀ k : Fin N', j₀.succAbove k ∈ Finset.univ.image g := by
        have hsub : Finset.univ.image g ⊆ Finset.univ.erase j₀ := by
          intro j hj
          exact Finset.mem_erase.mpr ⟨fun hEq ↦ hj₀_not (hEq ▸ hj), Finset.mem_univ j⟩
        have hEq_set : Finset.univ.image g = Finset.univ.erase j₀ :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin, hcard_img]; omega)
        intro k
        rw [hEq_set, Finset.mem_erase]
        exact ⟨Fin.succAbove_ne j₀ k, Finset.mem_univ _⟩
      let perm : Fin N' → Fin N' := fun k ↦ (Finset.mem_image.mp (hmem_succ k)).choose
      have hperm_eq : ∀ k, g (perm k) = j₀.succAbove k := fun k ↦
        (Finset.mem_image.mp (hmem_succ k)).choose_spec.2
      have hperm_inj : Function.Injective perm := fun a b hab ↦
        Fin.succAbove_right_injective (by rw [← hperm_eq a, ← hperm_eq b, hab])
      have hli_cols : LinearIndependent K fun k : Fin N' ↦ col (j₀.succAbove k) := by
        have hEqFun : (fun k : Fin N' ↦ col (j₀.succAbove k)) =
            (fun v : Cset ↦ (v : Fin N' → K)) ∘
              (fun k : Fin N' ↦ ⟨(eC (perm k)).1,
                (Set.Finite.mem_toFinset hC_fin).mp (eC (perm k)).2⟩) := by
          funext k; dsimp only [Function.comp_apply]; rw [← hperm_eq k, hg_col (perm k)]
        rw [hEqFun]
        exact hCli.comp _ fun a b hab ↦
          hperm_inj (eC.injective (Subtype.ext (Subtype.mk.inj hab)))
      have hdet_ne : (Matrix.of fun i k : Fin N' ↦ A i (j₀.succAbove k)).det ≠ 0 := by
        rw [← Matrix.det_transpose]
        exact det_ne_zero_of_linearIndependent_rows hli_cols
      intro hc0
      have hj0 := congrFun hc0 j₀
      simp only [c_cr, Pi.zero_apply, mul_eq_zero] at hj0
      rcases hj0 with hsign | hdet0
      · exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hsign
      · exact hdet_ne hdet0
    -- Both cf and c_cr are nonzero in the 1-dimensional kernel of Matrix.mulVecLin A
    let T_A : (Fin (N' + 1) → K) →ₗ[K] (Fin N' → K) := Matrix.mulVecLin A
    have hker_le1 : Module.finrank K (LinearMap.ker T_A) ≤ 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker T_A
      have hdom : Module.finrank K (Fin (N' + 1) → K) = N' + 1 := by simp
      have hrank_ge : N' ≤ Module.finrank K (LinearMap.range T_A) := by
        -- From c_cr ≠ 0, some N'×N' submatrix has det ≠ 0, so T_A is surjective
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_cr_ne
        have hdet_ne : (Matrix.of fun i k : Fin N' ↦ A i (j₀.succAbove k)).det ≠ 0 := by
          intro h0; exact hj₀ (by simp [c_cr, h0])
        have hcol_li := Matrix.linearIndependent_cols_of_det_ne_zero hdet_ne
        have hcol_mem : ∀ k : Fin N', (fun i ↦ A i (j₀.succAbove k)) ∈ LinearMap.range T_A :=
          fun k ↦ ⟨Pi.single (j₀.succAbove k) 1, by
            funext i
            simp [T_A, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
        have hli_rng : LinearIndependent K
            (fun k : Fin N' ↦ (⟨fun i ↦ A i (j₀.succAbove k), hcol_mem k⟩ : LinearMap.range T_A)) :=
          LinearIndependent.of_comp (LinearMap.range T_A).subtype hcol_li
        simpa only [Fintype.card_fin] using hli_rng.fintype_card_le_finrank
      omega
    have hcf_mem : cf ∈ LinearMap.ker T_A := by
      rw [LinearMap.mem_ker]
      funext i
      have h1 := hcf_orth (ev (z i)) (Submodule.subset_span ⟨z i, hzP i, rfl⟩)
      change ∑ j : Fin (N' + 1), A i j * cf j = 0
      calc ∑ j : Fin (N' + 1), A i j * cf j
        _ = ∑ j : Fin (N' + 1), cf j * ev (z i) j :=
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = 0 := h1
    have hccr_mem : c_cr ∈ LinearMap.ker T_A := by
      rw [LinearMap.mem_ker]
      funext i
      exact hc_cr_ker i
    have hcf_smul : ∃ c₀ : K, c₀ ≠ 0 ∧ cf = c₀ • c_cr := by
      have hnot_li : ¬ LinearIndependent K ![((⟨c_cr, hccr_mem⟩ : LinearMap.ker T_A)),
          ⟨cf, hcf_mem⟩] := by
        intro hli
        have hle := hli.fintype_card_le_finrank
        simp only [Fintype.card_fin] at hle
        omega
      rw [Fintype.linearIndependent_iff] at hnot_li
      push Not at hnot_li
      obtain ⟨g, hgsum, k₀, hk₀⟩ := hnot_li
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hgsum
      have hval := congrArg Subtype.val hgsum
      simp only [Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero] at hval
      have hg1 : g 1 ≠ 0 := by
        intro h1
        rw [h1, zero_smul, add_zero] at hval
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hval).resolve_right hc_cr_ne
        fin_cases k₀
        · exact hk₀ hg0
        · exact hk₀ h1
      refine ⟨-(g 1)⁻¹ * g 0, ?_, ?_⟩
      · intro h0
        have hg0 : g 0 = 0 := by
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact False.elim ((neg_ne_zero.mpr (inv_ne_zero hg1)) h1)
          · exact h2
        rw [hg0, zero_smul, zero_add] at hval
        exact hcf_ne ((smul_eq_zero.mp hval).resolve_left hg1)
      · have h1 : g 1 • cf = -(g 0 • c_cr) := eq_neg_of_add_eq_zero_right hval
        have h2 := congrArg (fun v : Fin (N' + 1) → K ↦ (g 1)⁻¹ • v) h1
        rw [inv_smul_smul₀ hg1, smul_neg, smul_smul] at h2
        simpa [neg_mul] using h2
    rcases hcf_smul with ⟨c₀, hc₀, hcf_eq⟩
    have hf_ht_eq : f.mulHeight = Height.mulHeight c_cr := by
      rw [MvPolynomial.mulHeight_eq_coeff f M_δ hsupp_f]
      have h1 : Height.mulHeight (fun i : M_δ ↦ f.coeff i.1) = Height.mulHeight cf := by
        have hcomp : cf = (fun i : M_δ ↦ f.coeff i.1) ∘ eM := rfl
        rw [hcomp]
        exact (Height.mulHeight_comp_equiv eM _).symm
      rw [h1, hcf_eq, Height.mulHeight_smul_eq_mulHeight _ hc₀]
    rw [hf_ht_eq, NumberField.mulHeight_eq hc_cr_ne]
    -- Bound each infinite and finite place of c_cr
    let d : ℕ := Module.finrank ℚ K
    have hinf : (∏ w : InfinitePlace K, (⨆ j : Fin (N' + 1), w (c_cr j)) ^ w.mult) ≤
        (N'.factorial : ℝ) ^ d *
          ∏ i : Fin N', (∏ w : InfinitePlace K, (⨆ r : Fin (n + 2), w (z i r)) ^ w.mult) ^ δ := by
      calc ∏ w : InfinitePlace K, (⨆ j : Fin (N' + 1), w (c_cr j)) ^ w.mult
        _ ≤ ∏ w : InfinitePlace K,
              ((N'.factorial : ℝ) * ∏ i : Fin N', (⨆ r : Fin (n + 2), w (z i r)) ^ δ) ^ w.mult := by
            refine Finset.prod_le_prod₀
              (fun w _ ↦ pow_nonneg (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _) _)
              fun w _ ↦ ?_
            refine pow_le_pow_left₀ (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _) ?_ _
            refine ciSup_le fun j ↦ ?_
            dsimp only [c_cr]
            rw [map_mul, map_pow, map_neg_eq_map, map_one, one_pow, one_mul]
            exact infinitePlace_det_monomial_le w z (fun k ↦ (eM (j.succAbove k)).1)
              (fun k ↦ mem_monomialsOfDeg.mp (eM (j.succAbove k)).2)
        _ = (∏ w : InfinitePlace K, (N'.factorial : ℝ) ^ w.mult) *
              ∏ w : InfinitePlace K,
                ∏ i : Fin N', ((⨆ r : Fin (n + 2), w (z i r)) ^ δ) ^ w.mult := by
            simp_rw [mul_pow, Finset.prod_pow]
            rw [Finset.prod_mul_distrib]
        _ = (N'.factorial : ℝ) ^ d *
              ∏ i : Fin N',
                (∏ w : InfinitePlace K, (⨆ r : Fin (n + 2), w (z i r)) ^ w.mult) ^ δ := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
            congr 1
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun w _ ↦ by rw [pow_right_comm]
    have hfin : (∏ᶠ v : FinitePlace K, ⨆ j : Fin (N' + 1), v (c_cr j)) ≤
        ∏ i : Fin N', (∏ᶠ v : FinitePlace K, ⨆ r : Fin (n + 2), v (z i r)) ^ δ := by
      have hsupp_z : ∀ i : Fin N',
          (fun v : FinitePlace K ↦ (⨆ r : Fin (n + 2), v (z i r)) ^ δ).HasFiniteMulSupport :=
        fun i ↦ (FinitePlace.hasFiniteMulSupport_iSup (hz_ne i)).pow δ
      have hstep : (∏ᶠ v : FinitePlace K, ⨆ j : Fin (N' + 1), v (c_cr j)) ≤
          ∏ᶠ v : FinitePlace K, ∏ i : Fin N', (⨆ r : Fin (n + 2), v (z i r)) ^ δ := by
        refine finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport_iSup hc_cr_ne)
          (fun v ↦ Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg v.1 _)
          (hasFiniteMulSupport_finset_prod Finset.univ _ fun i _ ↦ hsupp_z i) fun v ↦ ?_
        refine ciSup_le fun j ↦ ?_
        dsimp only [c_cr]
        rw [map_mul, map_pow, map_neg_eq_map, map_one, one_pow, one_mul]
        exact finitePlace_det_monomial_le v z (fun k ↦ (eM (j.succAbove k)).1)
          (fun k ↦ mem_monomialsOfDeg.mp (eM (j.succAbove k)).2)
      refine le_trans hstep (le_of_eq ?_)
      rw [finprod_prod_comm Finset.univ _ (fun i _ ↦ hsupp_z i)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← finprod_pow (FinitePlace.hasFiniteMulSupport_iSup (hz_ne i))]
    calc (∏ w : InfinitePlace K, (⨆ j, w (c_cr j)) ^ w.mult) *
          ∏ᶠ v : FinitePlace K, ⨆ j, v (c_cr j)
      _ ≤ ((N'.factorial : ℝ) ^ d *
            ∏ i : Fin N', (∏ w : InfinitePlace K, (⨆ r, w (z i r)) ^ w.mult) ^ δ) *
          (∏ i : Fin N', (∏ᶠ v : FinitePlace K, ⨆ r, v (z i r)) ^ δ) :=
          mul_le_mul hinf hfin
            (finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg v.1 _)
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦
              pow_nonneg (Finset.prod_nonneg fun w _ ↦
                pow_nonneg (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _) _) _))
      _ = (N'.factorial : ℝ) ^ d * ∏ i : Fin N', (Height.mulHeight (z i)) ^ δ := by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← mul_pow, ← NumberField.mulHeight_eq (hz_ne i)]
      _ ≤ (N'.factorial : ℝ) ^ d * ∏ _i : Fin N', (B' ^ d) ^ δ :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
            (fun i _ ↦ pow_nonneg (Height.mulHeight_pos _).le δ) fun i _ ↦
              pow_le_pow_left₀ (Height.mulHeight_pos _).le
                (mulHeight_le_of_absMulHeight_le (hz_ne i) (hz_ht i)) δ) (by positivity)
      _ = (N'.factorial : ℝ) ^ d * B' ^ (d * δ * N') := by
          rw [Finset.prod_const, Finset.card_fin, ← pow_mul, ← pow_mul, mul_assoc]


end HeathBrownAndBadPrimes

end NumberField
