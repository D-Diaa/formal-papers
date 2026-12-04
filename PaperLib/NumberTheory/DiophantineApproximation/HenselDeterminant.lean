module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Monoid

/-!
# Monomial Weight Asymptotics and Commutative-Ring Hensel–Taylor Determinant Lemma

This module proves the algebraic and combinatorial core of the local determinant method:

1. **Monomial box combinatorics and asymptotics**: cardinality `(k + n).choose n` and total
   degree sum `n * (k + n).choose (n + 1)` of `monomialBox n k = {m : Fin n →₀ ℕ | m.degree ≤ k}`,
   the degree-sum lower bound for any `s ≥ (k + n).choose n` distinct multi-indices, and the
   asymptotic existence of `(D, k)` attaining the optimal determinant exponent
   `(1 + ε) * (n + 1) / δ ^ (1 / n)`.
2. **Commutative-ring Hensel–Taylor determinant lemma**: over any commutative ring `R` and ideal
   `𝔪`, if `s ≥ (k + n).choose n` points on `V(F)` share a smooth residue `x₀` mod `𝔪` (with
   common unit coordinate `k₁ ≠ 0`), then any `s × s` determinant of polynomials evaluated at
   these points lies in `𝔪 ^ (n * (k + n).choose (n + 1))`.

## Main declarations

- `NumberField.monomialBox`, `NumberField.mem_monomialBox`, `NumberField.card_monomialBox`,
  `NumberField.sum_degree_monomialBox`, `NumberField.sum_degree_ge_of_injective`,
  `NumberField.exists_aux_degree_and_exponent`.
- `NumberField.newtonPoly`, `NumberField.eval_zero_newtonPoly`,
  `NumberField.sub_eval_newtonPoly_mem_pow`, `NumberField.coordSubst`,
  `NumberField.eval_det_mem_ideal_pow_of_smooth_residue`.
-/

public section

open Filter Topology

namespace NumberField

/-! ### Part 1: Monomial Box Combinatorics and Determinant Exponent Asymptotics -/

section MonomialCombinatorics

private lemma degree_add_single {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) (c : ℕ) :
    (m + Finsupp.single i c).degree = m.degree + c := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  simp_rw [Finsupp.add_apply]
  rw [Finset.sum_add_distrib]
  simp [Finsupp.single_apply]

/-- The finite set of multi-indices `m : Fin n →₀ ℕ` of total degree at most `k`. -/
noncomputable def monomialBox (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).image
    Finsupp.equivFunOnFinite.symm).filter (fun m ↦ m.degree ≤ k)

/-- A multi-index `m : Fin n →₀ ℕ` belongs to `monomialBox n k` if and only if its total degree is
at most `k`. -/
theorem mem_monomialBox {n k : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ monomialBox n k ↔ m.degree ≤ k := by
  classical
  simp only [monomialBox, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hdeg
  refine ⟨fun i ↦ m i, fun i ↦ ?_, ?_⟩
  · have hle : m i ≤ ∑ j : Fin n, m j :=
      Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [← Finsupp.degree_eq_sum] at hle
    dsimp only
    omega
  · ext i; simp

private lemma monomialBox_zero (k : ℕ) : monomialBox 0 k = {0} := by
  ext m
  simp only [mem_monomialBox, Finset.mem_singleton]
  constructor
  · intro _; ext i; exact Fin.elim0 i
  · rintro rfl; simp

private lemma monomialBox_succ_zero (n : ℕ) : monomialBox (n + 1) 0 = {0} := by
  ext m
  simp only [mem_monomialBox, Finset.mem_singleton, Nat.le_zero, Finsupp.degree_eq_sum]
  constructor
  · intro h
    ext i
    have h0 := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
    simpa using h0
  · rintro rfl; simp

private lemma monomialBox_succ_succ_decomp (n k : ℕ) :
    monomialBox (n + 1) (k + 1) =
      ((monomialBox n (k + 1)).image (Finsupp.cons (0 : ℕ))) ∪
      ((monomialBox (n + 1) k).image (fun m ↦ m + Finsupp.single (0 : Fin (n + 1)) 1)) := by
  classical
  ext m
  simp only [mem_monomialBox, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hm
    by_cases h0 : m 0 = 0
    · left
      refine ⟨Finsupp.tail m, ?_, ?_⟩
      · rw [Finsupp.degree_eq_sum] at hm ⊢
        rw [Fin.sum_univ_succ, h0, zero_add] at hm
        simpa [Finsupp.tail_apply] using hm
      · ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [h0]
        · simp [Finsupp.tail_apply]
    · right
      let m' : Fin (n + 1) →₀ ℕ := m.update 0 (m 0 - 1)
      refine ⟨m', ?_, ?_⟩
      · have hsum : m'.degree + 1 = m.degree := by
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have hrest : ∑ j : Fin n, m' j.succ = ∑ j : Fin n, m j.succ :=
            Finset.sum_congr rfl fun j _ ↦ by simp [m']
          rw [hrest]
          simp only [m', Finsupp.update_apply, ↓reduceIte]
          omega
        omega
      · ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Finsupp.add_apply, m', Finsupp.update_apply, ↓reduceIte,
            Finsupp.single_eq_same]
          omega
        · simp [m', Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
  · rintro (⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩)
    · rw [Finsupp.degree_eq_sum] at hm' ⊢
      rw [Fin.sum_univ_succ]
      simpa using hm'
    · rw [degree_add_single]
      omega

private lemma monomialBox_succ_succ_disjoint (n k : ℕ) :
    Disjoint ((monomialBox n (k + 1)).image (Finsupp.cons (0 : ℕ)))
      ((monomialBox (n + 1) k).image (fun m ↦ m + Finsupp.single (0 : Fin (n + 1)) 1)) := by
  classical
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  rcases Finset.mem_image.mp hm1 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hm2 with ⟨b, _, hb⟩
  have h0 := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f 0) hb
  simp at h0

private lemma cons_zero_injective (n : ℕ) :
    Function.Injective (Finsupp.cons (0 : ℕ) : (Fin n →₀ ℕ) → (Fin (n + 1) →₀ ℕ)) := by
  intro a b hab
  ext i
  have := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i.succ) hab
  simpa using this

private lemma degree_cons_zero {n : ℕ} (m : Fin n →₀ ℕ) :
    (Finsupp.cons (0 : ℕ) m).degree = m.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp

/-- The number of multi-indices in `Fin n →₀ ℕ` of total degree at most `k` is `(k + n).choose n`.
-/
@[simp]
theorem card_monomialBox (n k : ℕ) : (monomialBox n k).card = (k + n).choose n := by
  classical
  induction n generalizing k with
  | zero => simp [monomialBox_zero]
  | succ n ihn =>
    induction k with
    | zero => simp [monomialBox_succ_zero]
    | succ k ihk =>
      rw [monomialBox_succ_succ_decomp, Finset.card_union_of_disjoint
        (monomialBox_succ_succ_disjoint n k)]
      rw [Finset.card_image_of_injective _ (cons_zero_injective n)]
      rw [Finset.card_image_of_injective _ (add_left_injective _)]
      rw [ihn (k + 1), ihk]
      have h1 : k + 1 + n = k + n + 1 := by omega
      have h2 : k + (n + 1) = k + n + 1 := by omega
      have h3 : k + 1 + (n + 1) = k + n + 1 + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (k + n + 1) n]

/-- The sum of total degrees over all multi-indices in `Fin n →₀ ℕ` of degree at most `k` equals
`n * (k + n).choose (n + 1)`. -/
theorem sum_degree_monomialBox (n k : ℕ) :
    ∑ m ∈ monomialBox n k, m.degree = n * (k + n).choose (n + 1) := by
  classical
  induction n generalizing k with
  | zero => simp [monomialBox_zero]
  | succ n ihn =>
    induction k with
    | zero =>
      rw [monomialBox_succ_zero, Finset.sum_singleton]
      simp
    | succ k ihk =>
      rw [monomialBox_succ_succ_decomp, Finset.sum_union (monomialBox_succ_succ_disjoint n k)]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ cons_zero_injective n h)]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective _ h)]
      simp_rw [degree_cons_zero, degree_add_single]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        card_monomialBox, ihn (k + 1), ihk]
      have h1 : k + 1 + n = k + n + 1 := by omega
      have h2 : k + (n + 1) = k + n + 1 := by omega
      have h3 : k + 1 + (n + 1) = k + n + 1 + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (k + n + 1) (n + 1)]
      ring

/-- Any `s ≥ (k + n).choose n` distinct multi-indices in `Fin n →₀ ℕ` have total degree sum at
least `n * (k + n).choose (n + 1)`. -/
theorem sum_degree_ge_of_injective {n k s : ℕ} {α : Fin s → (Fin n →₀ ℕ)}
    (hα : Function.Injective α) (hks : (k + n).choose n ≤ s) :
    n * (k + n).choose (n + 1) ≤ ∑ i : Fin s, (α i).degree := by
  classical
  let S : Finset (Fin n →₀ ℕ) := Finset.univ.image α
  let B : Finset (Fin n →₀ ℕ) := monomialBox n k
  have hS_card : S.card = s := by
    rw [Finset.card_image_of_injective _ hα, Finset.card_fin]
  have hB_card : B.card = (k + n).choose n := card_monomialBox n k
  have hsumS : ∑ i : Fin s, (α i).degree = ∑ m ∈ S, m.degree := by
    symm
    exact Finset.sum_image (fun _ _ _ _ h ↦ hα h)
  rw [hsumS, ← sum_degree_monomialBox n k]
  change ∑ m ∈ B, m.degree ≤ ∑ m ∈ S, m.degree
  have hdisjB : Disjoint (S ∩ B) (B \ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hdisjS : Disjoint (S ∩ B) (S \ B) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunionB : (S ∩ B) ∪ (B \ S) = B := by
    ext m; by_cases hm : m ∈ S <;> simp [hm]
  have hunionS : (S ∩ B) ∪ (S \ B) = S := by
    ext m; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hB_split : ∑ m ∈ B, m.degree = ∑ m ∈ S ∩ B, m.degree + ∑ m ∈ B \ S, m.degree := by
    rw [← Finset.sum_union hdisjB, hunionB]
  have hS_split : ∑ m ∈ S, m.degree = ∑ m ∈ S ∩ B, m.degree + ∑ m ∈ S \ B, m.degree := by
    rw [← Finset.sum_union hdisjS, hunionS]
  have hB_card_split : B.card = (S ∩ B).card + (B \ S).card := by
    rw [← Finset.card_union_of_disjoint hdisjB, hunionB]
  have hS_card_split : S.card = (S ∩ B).card + (S \ B).card := by
    rw [← Finset.card_union_of_disjoint hdisjS, hunionS]
  have hcard_diff : (B \ S).card ≤ (S \ B).card := by omega
  have hle_BS : ∑ m ∈ B \ S, m.degree ≤ (B \ S).card * k := by
    calc ∑ m ∈ B \ S, m.degree
      _ ≤ ∑ _m ∈ B \ S, k := Finset.sum_le_sum fun m hm ↦
          mem_monomialBox.mp (Finset.mem_sdiff.mp hm).1
      _ = (B \ S).card * k := by simp
  have hge_SB : (S \ B).card * k ≤ ∑ m ∈ S \ B, m.degree := by
    calc (S \ B).card * k
      _ = ∑ _m ∈ S \ B, k := by simp
      _ ≤ ∑ m ∈ S \ B, m.degree := Finset.sum_le_sum fun m hm ↦ by
          have hnot : ¬ m.degree ≤ k := fun hle ↦
            (Finset.mem_sdiff.mp hm).2 (mem_monomialBox.mpr hle)
          omega
  have hdiff_le : ∑ m ∈ B \ S, m.degree ≤ ∑ m ∈ S \ B, m.degree :=
    le_trans hle_BS (le_trans (Nat.mul_le_mul_right k hcard_diff) hge_SB)
  omega

/-- Telescoping identity for the Hilbert function of a degree-`δ` hypersurface in `ℙ^{n+1}`. -/
theorem choose_sub_choose_eq_sum {n δ D : ℕ} (hD : δ ≤ D) :
    (D + n + 1).choose (n + 1) - (D - δ + n + 1).choose (n + 1) =
      ∑ j ∈ Finset.range δ, (D - δ + n + 1 + j).choose n := by
  have htele : ∀ t : ℕ, (D - δ + n + 1).choose (n + 1) +
      ∑ j ∈ Finset.range t, (D - δ + n + 1 + j).choose n =
      (D - δ + n + 1 + t).choose (n + 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have harg : D - δ + n + 1 + (t + 1) = (D - δ + n + 1 + t) + 1 := by omega
      rw [harg, Nat.choose_succ_succ (D - δ + n + 1 + t) n, add_comm]
  have hadd := htele δ
  have htop : D - δ + n + 1 + δ = D + n + 1 := by omega
  rw [htop] at hadd
  omega

private lemma tendsto_choose_div_pow (m : ℕ) (a : ℤ) :
    Tendsto (fun D : ℕ ↦ (((Int.toNat ((D : ℤ) + a)).choose m : ℕ) : ℝ) / (D : ℝ) ^ m)
      atTop (𝓝 (1 / (m.factorial : ℝ))) := by
  have hprod : Tendsto (fun D : ℕ ↦
      (∏ j ∈ Finset.range m, (1 + (a - (j : ℝ)) / (D : ℝ))) / (m.factorial : ℝ))
      atTop (𝓝 ((∏ _j ∈ Finset.range m, (1 : ℝ)) / (m.factorial : ℝ))) := by
    refine (tendsto_finsetProd (Finset.range m) fun j _ ↦ ?_).div_const _
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  simp only [Finset.prod_const_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (a.natAbs + m + 1)] with D hD
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN : (Int.toNat ((D : ℤ) + a) : ℤ) = (D : ℤ) + a := by omega
  have hchoose : ((Int.toNat ((D : ℤ) + a)).choose m : ℝ) * (m.factorial : ℝ) =
      ∏ j ∈ Finset.range m, ((D : ℝ) + (a : ℝ) - (j : ℝ)) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (Int.toNat ((D : ℤ) + a)) m
    have hdesc' : ((Int.toNat ((D : ℤ) + a)).descFactorial m : ℝ) =
        ∏ j ∈ Finset.range m, ((Int.toNat ((D : ℤ) + a) - j : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hmul : ((Int.toNat ((D : ℤ) + a)).choose m : ℝ) * (m.factorial : ℝ) =
        ((Int.toNat ((D : ℤ) + a)).descFactorial m : ℝ) := by
      exact_mod_cast (mul_comm _ _).trans hdesc.symm
    rw [hmul, hdesc']
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    have hle : j ≤ Int.toNat ((D : ℤ) + a) := by omega
    rw [Nat.cast_sub hle]
    have hcast : ((Int.toNat ((D : ℤ) + a) : ℕ) : ℝ) = (D : ℝ) + (a : ℝ) := by
      exact_mod_cast hN
    linarith
  have hfact_ne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hpow_eq : (∏ j ∈ Finset.range m, (1 + (a - (j : ℝ)) / (D : ℝ))) =
      (∏ j ∈ Finset.range m, ((D : ℝ) + (a : ℝ) - (j : ℝ))) / (D : ℝ) ^ m := by
    have hDpow : (D : ℝ) ^ m = ∏ _j ∈ Finset.range m, (D : ℝ) := by simp
    rw [hDpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hDpos.ne']
    ring
  rw [hpow_eq, ← hchoose]
  field_simp [hfact_ne, hDpos.ne']

private lemma tendsto_floor_mul_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun D : ℕ ↦ ((⌊c * (D : ℝ)⌋₊ : ℕ) : ℝ) / (D : ℝ)) atTop (𝓝 c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun D : ℕ ↦ c - 1 / (D : ℝ))
    (f := fun D : ℕ ↦ ((⌊c * (D : ℝ)⌋₊ : ℕ) : ℝ) / (D : ℝ))
    (h := fun _ : ℕ ↦ c) ?_ tendsto_const_nhds ?_ ?_
  · have hlim : Tendsto (fun D : ℕ ↦ c - 1 / (D : ℝ)) atTop (𝓝 (c - 0)) :=
      (tendsto_const_nhds (x := c)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [sub_zero] using hlim
  · filter_upwards [eventually_ge_atTop 1] with D hD
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt := Nat.lt_floor_add_one (c * (D : ℝ))
    rw [le_div_iff₀ hDpos]
    have : (c - 1 / (D : ℝ)) * (D : ℝ) = c * (D : ℝ) - 1 := by field_simp [hDpos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with D hD
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hDpos]
    exact Nat.floor_le (by positivity)

private lemma tendsto_natFloor_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun D : ℕ ↦ ⌊c * (D : ℝ)⌋₊) atTop atTop :=
  tendsto_atTop.mpr fun b ↦
    (tendsto_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc) (b : ℝ)).mono
      fun _ hD ↦ Nat.le_floor hD

private lemma tendsto_choose_floor_div_pow (m a : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun D : ℕ ↦ (((⌊c * (D : ℝ)⌋₊ + a).choose m : ℕ) : ℝ) / (D : ℝ) ^ m)
      atTop (𝓝 (c ^ m / (m.factorial : ℝ))) := by
  have hbase := tendsto_floor_mul_div c hc
  have hprod : Tendsto (fun D : ℕ ↦
      (∏ j ∈ Finset.range m, (((⌊c * (D : ℝ)⌋₊ : ℕ) : ℝ) / (D : ℝ) +
        ((a : ℝ) - (j : ℝ)) / (D : ℝ))) / (m.factorial : ℝ))
      atTop (𝓝 ((∏ _j ∈ Finset.range m, c) / (m.factorial : ℝ))) := by
    refine (tendsto_finsetProd (Finset.range m) fun j _ ↦ ?_).div_const _
    simpa using hbase.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  simp only [Finset.prod_const, Finset.card_range] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_natFloor_mul_atTop hc).eventually_ge_atTop m]
    with D hD hfl
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_ne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hchoose : (((⌊c * (D : ℝ)⌋₊ + a).choose m : ℕ) : ℝ) * (m.factorial : ℝ) =
      ∏ j ∈ Finset.range m, (((⌊c * (D : ℝ)⌋₊ : ℕ) : ℝ) + (a : ℝ) - (j : ℝ)) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (⌊c * (D : ℝ)⌋₊ + a) m
    have hdesc' : (((⌊c * (D : ℝ)⌋₊ + a).descFactorial m : ℕ) : ℝ) =
        ∏ j ∈ Finset.range m, (((⌊c * (D : ℝ)⌋₊ + a - j : ℕ) : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hmul : (((⌊c * (D : ℝ)⌋₊ + a).choose m : ℕ) : ℝ) * (m.factorial : ℝ) =
        (((⌊c * (D : ℝ)⌋₊ + a).descFactorial m : ℕ) : ℝ) := by
      exact_mod_cast (mul_comm _ _).trans hdesc.symm
    rw [hmul, hdesc']
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    have hle : j ≤ ⌊c * (D : ℝ)⌋₊ + a := by omega
    rw [Nat.cast_sub hle, Nat.cast_add]
  have hpow_eq :
      (∏ j ∈ Finset.range m, (((⌊c * (D : ℝ)⌋₊ : ℕ) : ℝ) / (D : ℝ) +
        ((a : ℝ) - (j : ℝ)) / (D : ℝ))) =
      (∏ j ∈ Finset.range m, (((⌊c * (D : ℝ)⌋₊ : ℕ) : ℝ) + (a : ℝ) - (j : ℝ))) /
        (D : ℝ) ^ m := by
    have hDpow : (D : ℝ) ^ m = ∏ _j ∈ Finset.range m, (D : ℝ) := by simp
    rw [hDpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hDpos.ne']
    ring
  rw [hpow_eq, ← hchoose]
  field_simp [hfact_ne, hDpos.ne']

/-- **Asymptotic determinant-degree existence**: for `n ≥ 1`, `δ ≥ 1`, and `ε > 0`, there exist
an auxiliary degree `D ≥ δ` and a Taylor order `k ≥ 1` such that `(k + n).choose n ≤ s(D)` and
`n * D * s(D) / (n * (k + n).choose (n + 1)) < (1 + ε) * (n + 1) / δ ^ (1 / n)`, where
`s(D) = (D + n + 1).choose (n + 1) - (D - δ + n + 1).choose (n + 1)`. -/
theorem exists_aux_degree_and_exponent {n δ : ℕ} (hn : 1 ≤ n) (hδ : 1 ≤ δ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D k : ℕ,
      δ ≤ D ∧ 1 ≤ k ∧
      (k + n).choose n ≤ (D + n + 1).choose (n + 1) - (D - δ + n + 1).choose (n + 1) ∧
      0 < n * (k + n).choose (n + 1) ∧
      ((n : ℝ) * (D : ℝ) *
          (((D + n + 1).choose (n + 1) - (D - δ + n + 1).choose (n + 1) : ℕ) : ℝ)) /
        ((n * (k + n).choose (n + 1) : ℕ) : ℝ) <
          (1 + ε) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1e2 : (1 : ℝ) < 1 + ε / 2 := by linarith
  let θ : ℝ := (1 + ε / 2) ^ (-(1 : ℝ) / ((n : ℝ) + 1))
  let c : ℝ := θ * (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by linarith) _
  have hθ_lt : θ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg h1e2 (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hc_pos : 0 < c := mul_pos hθ_pos (Real.rpow_pos_of_pos hδ_pos _)
  have hc_pow_n : c ^ n < (δ : ℝ) := by
    have hθn : θ ^ n < 1 := pow_lt_one₀ hθ_pos.le hθ_lt (by omega)
    have hδn : ((δ : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ n = (δ : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le, one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
    rw [mul_pow, hδn]
    exact (mul_lt_iff_lt_one_left hδ_pos).mpr hθn
  have hc_pow_succ : c ^ (n + 1) = (1 + ε / 2)⁻¹ * (δ : ℝ) * (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    have hθ_pow : θ ^ (n + 1) = (1 + ε / 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have hexp : -(1 : ℝ) / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = -1 := by
        push_cast
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      rw [hexp, Real.rpow_neg_one]
    have hδ_pow : ((δ : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ (n + 1) =
        (δ : ℝ) * (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      rw [pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    rw [mul_pow, hθ_pow, hδ_pow]
    ring
  let sFun : ℕ → ℕ := fun D ↦ (D + n + 1).choose (n + 1) - (D - δ + n + 1).choose (n + 1)
  have hs_lim : Tendsto (fun D : ℕ ↦ (sFun D : ℝ) / (D : ℝ) ^ n) atTop
      (𝓝 ((δ : ℝ) / (n.factorial : ℝ))) := by
    have hsum_lim : Tendsto (fun D : ℕ ↦
        ∑ j ∈ Finset.range δ,
          (((Int.toNat ((D : ℤ) + ((n + 1 + j : ℕ) - (δ : ℤ)))).choose n : ℕ) : ℝ) /
            (D : ℝ) ^ n)
        atTop (𝓝 (∑ _j ∈ Finset.range δ, (1 : ℝ) / (n.factorial : ℝ))) :=
      tendsto_finsetSum (Finset.range δ) fun j _ ↦
        tendsto_choose_div_pow n ((n + 1 + j : ℕ) - (δ : ℤ))
    have hval : (∑ _j ∈ Finset.range δ, (1 : ℝ) / (n.factorial : ℝ)) =
        (δ : ℝ) / (n.factorial : ℝ) := by
      simp [div_eq_mul_inv]
    rw [hval] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop δ] with D hD
    rw [show sFun D = ∑ j ∈ Finset.range δ, (D - δ + n + 1 + j).choose n from
      choose_sub_choose_eq_sum hD]
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    have hEq : Int.toNat ((D : ℤ) + ((n + 1 + j : ℕ) - (δ : ℤ))) = D - δ + n + 1 + j := by
      omega
    rw [hEq]
  have hk_box_lim : Tendsto (fun D : ℕ ↦
      (((⌊c * (D : ℝ)⌋₊ + n).choose n : ℕ) : ℝ) / (D : ℝ) ^ n)
      atTop (𝓝 (c ^ n / (n.factorial : ℝ))) :=
    tendsto_choose_floor_div_pow n n c hc_pos
  have hk_wt_lim : Tendsto (fun D : ℕ ↦
      (((⌊c * (D : ℝ)⌋₊ + n).choose (n + 1) : ℕ) : ℝ) / (D : ℝ) ^ (n + 1))
      atTop (𝓝 (c ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
    tendsto_choose_floor_div_pow (n + 1) n c hc_pos
  have hratio_lim : Tendsto (fun D : ℕ ↦
      ((sFun D : ℝ) / (D : ℝ) ^ n) /
        ((((⌊c * (D : ℝ)⌋₊ + n).choose (n + 1) : ℕ) : ℝ) / (D : ℝ) ^ (n + 1)))
      atTop (𝓝 (((δ : ℝ) / (n.factorial : ℝ)) / (c ^ (n + 1) / ((n + 1).factorial : ℝ)))) :=
    hs_lim.div hk_wt_lim (by positivity)
  have hlim_eq : ((δ : ℝ) / (n.factorial : ℝ)) / (c ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      (1 + ε / 2) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [hc_pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hδr : (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
    have h1e : (1 + ε / 2 : ℝ) ≠ 0 := by linarith
    field_simp [hnf, hδ_pos.ne', hδr, h1e]
  rw [hlim_eq] at hratio_lim
  have htarget_lt :
      (1 + ε / 2) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) <
        (1 + ε) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    gcongr
    linarith
  have hbox_lt : c ^ n / (n.factorial : ℝ) < (δ : ℝ) / (n.factorial : ℝ) := by
    gcongr
  have hev : ∀ᶠ D : ℕ in atTop,
      δ ≤ D ∧ 1 ≤ ⌊c * (D : ℝ)⌋₊ ∧
      (((⌊c * (D : ℝ)⌋₊ + n).choose n : ℕ) : ℝ) / (D : ℝ) ^ n <
        (sFun D : ℝ) / (D : ℝ) ^ n ∧
      ((sFun D : ℝ) / (D : ℝ) ^ n) /
        ((((⌊c * (D : ℝ)⌋₊ + n).choose (n + 1) : ℕ) : ℝ) / (D : ℝ) ^ (n + 1)) <
        (1 + ε) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max δ 1),
      (tendsto_natFloor_mul_atTop hc_pos).eventually_ge_atTop 1,
      (hs_lim.sub hk_box_lim).eventually (Ioi_mem_nhds (sub_pos.mpr hbox_lt)),
      hratio_lim.eventually (Iio_mem_nhds htarget_lt)] with D hD hfl hsub hrat
    exact ⟨le_trans (le_max_left _ _) hD, hfl, sub_pos.mp hsub, hrat⟩
  rcases hev.exists with ⟨D, hDδ, hk1, hbox, hrat⟩
  let k : ℕ := ⌊c * (D : ℝ)⌋₊
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hks : (k + n).choose n ≤ sFun D := by
    have hlt : (((k + n).choose n : ℕ) : ℝ) < (sFun D : ℝ) := by
      have hpow_pos : (0 : ℝ) < (D : ℝ) ^ n := by positivity
      exact (div_lt_div_iff_of_pos_right hpow_pos).mp hbox
    exact_mod_cast hlt.le
  have hwt_pos : 0 < n * (k + n).choose (n + 1) :=
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hratio_eq :
      ((n : ℝ) * (D : ℝ) * (sFun D : ℝ)) / ((n * (k + n).choose (n + 1) : ℕ) : ℝ) =
        ((sFun D : ℝ) / (D : ℝ) ^ n) /
          ((((k + n).choose (n + 1) : ℕ) : ℝ) / (D : ℝ) ^ (n + 1)) := by
    have hch_ne : (((k + n).choose (n + 1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : n + 1 ≤ k + n)).ne'
    rw [Nat.cast_mul, pow_succ]
    field_simp [hn_pos.ne', hDpos.ne', hch_ne]
  exact ⟨D, k, hDδ, hk1, hks, hwt_pos, hratio_eq.symm ▸ hrat⟩

end MonomialCombinatorics

/-! ### Part 2: Commutative-Ring Hensel–Taylor Determinant Lemma -/

section HenselTaylorDet

variable {R : Type*} [CommRing R]

private lemma eval_bind₁_eq {σ τ : Type*} (v : τ → R) (g : σ → MvPolynomial τ R)
    (φ : MvPolynomial σ R) :
    MvPolynomial.eval v (MvPolynomial.bind₁ g φ) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (g i)) φ := by
  simpa using MvPolynomial.aeval_bind₁ (R := R) (S := R) v g φ

private lemma exists_add_pow_eq (w δ : R) (m : ℕ) :
    ∃ r : R, (w + δ) ^ m = w ^ m + δ * ((m : R) * w ^ (m - 1)) + δ ^ 2 * r := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨(m : R) * w ^ (m - 1) + (w + δ) * r, ?_⟩
    rw [pow_succ', hr]
    cases m with
    | zero => simp; ring
    | succ m' =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hw : w * w ^ m' = w ^ (m' + 1) := (pow_succ' w m').symm
      calc (w + δ) * (w ^ (m' + 1) + δ * (((m' : R) + 1) * w ^ m') + δ ^ 2 * r)
        _ = w * w ^ (m' + 1) + δ * (w ^ (m' + 1) + ((m' : R) + 1) * (w * w ^ m')) +
              δ ^ 2 * (((m' : R) + 1) * w ^ m' + (w + δ) * r) := by ring
        _ = w ^ (m' + 1 + 1) + δ * (((m' : R) + 1 + 1) * w ^ (m' + 1)) +
              δ ^ 2 * (((m' : R) + 1) * w ^ m' + (w + δ) * r) := by
          rw [hw, pow_succ']
          ring

/-- First-order Taylor expansion with quadratic remainder over an arbitrary commutative ring. -/
theorem polynomial_exists_eval_add_eq (g : Polynomial R) (w δ : R) :
    ∃ r : R, g.eval (w + δ) = g.eval w + δ * g.derivative.eval w + δ ^ 2 * r := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨rp, hrp⟩
    rcases hq with ⟨rq, hrq⟩
    refine ⟨rp + rq, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    rw [hrp, hrq]
    ring
  | monomial m a =>
    rcases exists_add_pow_eq w δ m with ⟨r, hr⟩
    refine ⟨a * r, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    rw [hr]
    ring

/-- Polynomial evaluation respects congruence modulo any ideal `J`. -/
theorem mvPolynomial_eval_sub_eval_mem_of_forall_sub_mem {σ : Type*} (J : Ideal R)
    (H : MvPolynomial σ R) {v₁ v₂ : σ → R} (hv : ∀ z, v₁ z - v₂ z ∈ J) :
    MvPolynomial.eval v₁ H - MvPolynomial.eval v₂ H ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hvq : (fun z ↦ Ideal.Quotient.mk J (v₁ z)) = (fun z ↦ Ideal.Quotient.mk J (v₂ z)) := by
    funext z
    exact Ideal.Quotient.eq.mpr (hv z)
  have h1 : Ideal.Quotient.mk J (MvPolynomial.eval v₁ H) =
      MvPolynomial.eval₂ (Ideal.Quotient.mk J) (fun z ↦ Ideal.Quotient.mk J (v₁ z)) H := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, RingHom.comp_id]
  have h2 : Ideal.Quotient.mk J (MvPolynomial.eval v₂ H) =
      MvPolynomial.eval₂ (Ideal.Quotient.mk J) (fun z ↦ Ideal.Quotient.mk J (v₂ z)) H := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, RingHom.comp_id]
  rw [h1, h2, hvq]

/-- Partial derivative with respect to `none` corresponds to univariate derivative under
`MvPolynomial.optionEquivLeft`. -/
theorem optionEquivLeft_pderiv_none {σ : Type*} (H : MvPolynomial (Option σ) R) :
    MvPolynomial.optionEquivLeft R σ (MvPolynomial.pderiv none H) =
      (MvPolynomial.optionEquivLeft R σ H).derivative := by
  induction H using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.pderiv_C, map_zero, MvPolynomial.optionEquivLeft_C, Polynomial.derivative_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    conv_rhs => rw [map_mul, Polynomial.derivative_mul]
    cases i with
    | none =>
      rw [MvPolynomial.pderiv_X_self, map_one, MvPolynomial.optionEquivLeft_X_none,
        Polynomial.derivative_X]
      ring
    | some j =>
      rw [MvPolynomial.pderiv_X_of_ne (Option.some_ne_none j), map_zero, mul_zero, zero_add,
        MvPolynomial.optionEquivLeft_X_some, Polynomial.derivative_C]
      ring

/-- Formal Newton iteration approximating the `none`-coordinate solution of `F₀(a, b) = 0` as a
polynomial in `b : Fin n → R`, starting from `0`. -/
noncomputable def newtonPoly {n : ℕ} (F₀ : MvPolynomial (Option (Fin n)) R) (u : Rˣ) :
    ℕ → MvPolynomial (Fin n) R
  | 0 => 0
  | k + 1 => newtonPoly F₀ u k -
      MvPolynomial.C ((u⁻¹ : Rˣ) : R) *
        MvPolynomial.bind₁ (fun z ↦ Option.elim z (newtonPoly F₀ u k) MvPolynomial.X) F₀

/-- Every iterate `newtonPoly F₀ u k` vanishes at `0` whenever `F₀` vanishes at `0`. -/
theorem eval_zero_newtonPoly {n : ℕ} {F₀ : MvPolynomial (Option (Fin n)) R} (u : Rˣ)
    (hF₀ : MvPolynomial.eval 0 F₀ = 0) (k : ℕ) :
    MvPolynomial.eval 0 (newtonPoly F₀ u k) = 0 := by
  induction k with
  | zero => simp [newtonPoly]
  | succ k ih =>
    simp only [newtonPoly, map_sub, map_mul, MvPolynomial.eval_C, ih, zero_sub]
    rw [eval_bind₁_eq]
    have hfun : (fun z : Option (Fin n) ↦
        MvPolynomial.eval 0 (Option.elim z (newtonPoly F₀ u k) MvPolynomial.X)) = 0 := by
      funext z
      cases z with
      | none => simpa using ih
      | some r => simp
    rw [hfun, hF₀, mul_zero, neg_zero]

/-- For every solution `(a, b) ∈ 𝔪 × 𝔪^n` of `F₀(a, b) = 0` with unit `∂_none F₀(0) = u`,
the `k`-th Newton polynomial approximates `a` modulo `𝔪 ^ (k + 1)`. -/
theorem sub_eval_newtonPoly_mem_pow {n : ℕ} (𝔪 : Ideal R)
    {F₀ : MvPolynomial (Option (Fin n)) R} (u : Rˣ)
    (hF₀ : MvPolynomial.eval 0 F₀ = 0)
    (hu : MvPolynomial.eval 0 (MvPolynomial.pderiv none F₀) = (u : R))
    {a : R} {b : Fin n → R} (ha : a ∈ 𝔪) (hb : ∀ r, b r ∈ 𝔪)
    (hab : MvPolynomial.eval (fun z ↦ Option.elim z a b) F₀ = 0) (k : ℕ) :
    a - MvPolynomial.eval b (newtonPoly F₀ u k) ∈ 𝔪 ^ (k + 1) := by
  induction k with
  | zero =>
    simpa [newtonPoly] using ha
  | succ k ih =>
    let w : R := MvPolynomial.eval b (newtonPoly F₀ u k)
    let δ : R := a - w
    have hδ : δ ∈ 𝔪 ^ (k + 1) := ih
    have hw : w ∈ 𝔪 := by
      have hsub := mvPolynomial_eval_sub_eval_mem_of_forall_sub_mem 𝔪 (newtonPoly F₀ u k)
        (v₁ := b) (v₂ := 0) (fun r ↦ by simpa using hb r)
      rwa [eval_zero_newtonPoly u hF₀ k, sub_zero] at hsub
    let g : Polynomial R := (MvPolynomial.optionEquivLeft R (Fin n) F₀).map (MvPolynomial.eval b)
    have hg_eval : ∀ t : R, g.eval t = MvPolynomial.eval (fun z ↦ Option.elim z t b) F₀ := by
      intro t
      exact (MvPolynomial.optionEquivLeft_elim_eval (R := R) (S₁ := Fin n) b t F₀).symm
    have hg_deriv : ∀ t : R,
        g.derivative.eval t =
          MvPolynomial.eval (fun z ↦ Option.elim z t b) (MvPolynomial.pderiv none F₀) := by
      intro t
      have hmap_d : g.derivative =
          (MvPolynomial.optionEquivLeft R (Fin n) (MvPolynomial.pderiv none F₀)).map
            (MvPolynomial.eval b) := by
        simp only [g, Polynomial.derivative_map, optionEquivLeft_pderiv_none]
      rw [hmap_d]
      exact (MvPolynomial.optionEquivLeft_elim_eval (R := R) (S₁ := Fin n) b t
        (MvPolynomial.pderiv none F₀)).symm
    rcases polynomial_exists_eval_add_eq g w δ with ⟨r, hr⟩
    have hwa : w + δ = a := by simp [δ]
    rw [hwa, hg_eval a, hab] at hr
    have hdu : (u : R) - g.derivative.eval w ∈ 𝔪 := by
      rw [hg_deriv w, ← hu]
      have hneg := mvPolynomial_eval_sub_eval_mem_of_forall_sub_mem 𝔪
        (MvPolynomial.pderiv none F₀)
        (v₁ := fun z ↦ Option.elim z w b) (v₂ := 0) (fun z ↦ by
          cases z with
          | none => simpa using hw
          | some j => simpa using hb j)
      simpa using 𝔪.neg_mem hneg
    have hnext_eval :
        MvPolynomial.eval b (newtonPoly F₀ u (k + 1)) = w - ((u⁻¹ : Rˣ) : R) * g.eval w := by
      simp only [newtonPoly, map_sub, map_mul, MvPolynomial.eval_C]
      rw [eval_bind₁_eq, hg_eval w]
      congr 2
      congr 2
      funext z
      cases z with
      | none => rfl
      | some j => simp
    have hEq : a - MvPolynomial.eval b (newtonPoly F₀ u (k + 1)) =
        ((u⁻¹ : Rˣ) : R) * (δ * ((u : R) - g.derivative.eval w) - δ ^ 2 * r) := by
      rw [hnext_eval]
      have hgw : g.eval w = -(δ * g.derivative.eval w + δ ^ 2 * r) := by
        linear_combination -hr
      calc a - (w - ((u⁻¹ : Rˣ) : R) * g.eval w)
        _ = δ + ((u⁻¹ : Rˣ) : R) * g.eval w := by ring
        _ = ((u⁻¹ : Rˣ) : R) * ((u : R) * δ + g.eval w) := by
            rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : Rˣ) : R) * (δ * ((u : R) - g.derivative.eval w) - δ ^ 2 * r) := by
            rw [hgw]; ring
    rw [hEq]
    refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ ?_ ?_)
    · rw [pow_succ]
      exact Ideal.mul_mem_mul hδ hdu
    · have hδ1 : δ ∈ 𝔪 := Ideal.pow_le_self (Nat.succ_ne_zero k) hδ
      have hδ2 : δ ^ 2 ∈ 𝔪 ^ (k + 2) := by
        rw [sq, pow_succ]
        exact Ideal.mul_mem_mul hδ hδ1
      exact Ideal.mul_mem_right r _ hδ2

/-- Coordinate substitution placing `none` at coordinate `0`, `1` at coordinate `k₁'.succ`,
and `some r` at the remaining `n` coordinates, centered at `x₀`. -/
noncomputable def coordSubst {n : ℕ} (x₀ : Fin (n + 2) → R) (k₁' : Fin (n + 1)) :
    Fin (n + 2) → MvPolynomial (Option (Fin n)) R :=
  Fin.cons (MvPolynomial.X none + MvPolynomial.C (x₀ 0))
    (Fin.insertNth (α := fun _ ↦ MvPolynomial (Option (Fin n)) R) k₁' 1 fun r : Fin n ↦
      MvPolynomial.X (some r) + MvPolynomial.C (x₀ (k₁'.succAbove r).succ))

private lemma pderiv_none_bind₁_coordSubst {n : ℕ} (x₀ : Fin (n + 2) → R) (k₁' : Fin (n + 1))
    (F : MvPolynomial (Fin (n + 2)) R) :
    MvPolynomial.pderiv none (MvPolynomial.bind₁ (coordSubst x₀ k₁') F) =
      MvPolynomial.bind₁ (coordSubst x₀ k₁') (MvPolynomial.pderiv 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h0 : MvPolynomial.bind₁ (coordSubst x₀ k₁') (MvPolynomial.X 0) =
          MvPolynomial.X none + MvPolynomial.C (x₀ 0) := by
        simp [coordSubst]
      rw [h0, MvPolynomial.pderiv_X_self, map_one, map_add, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_C, add_zero]
    · have hsucc : MvPolynomial.pderiv none
          (MvPolynomial.bind₁ (coordSubst x₀ k₁') (MvPolynomial.X j.succ)) = 0 := by
        rw [MvPolynomial.bind₁_X_right]
        let tail : Fin (n + 1) → MvPolynomial (Option (Fin n)) R :=
          Fin.insertNth (α := fun _ ↦ MvPolynomial (Option (Fin n)) R) k₁' 1
            (fun r : Fin n ↦ MvPolynomial.X (some r) +
              MvPolynomial.C (x₀ (k₁'.succAbove r).succ))
        change MvPolynomial.pderiv none (tail j) = 0
        refine Fin.succAboveCases (α := fun j ↦ MvPolynomial.pderiv none (tail j) = 0) k₁' ?_ ?_ j
        · simp [tail]
        · intro r
          simp only [tail, Fin.insertNth_apply_succAbove, map_add,
            MvPolynomial.pderiv_X_of_ne (Option.some_ne_none r), MvPolynomial.pderiv_C, add_zero]
      rw [hsucc, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j), map_zero]

private lemma eval_coordSubst {n : ℕ} {x₀ x : Fin (n + 2) → R} {k₁' : Fin (n + 1)}
    (hxk₁ : x k₁'.succ = 1) :
    ∀ j : Fin (n + 2),
      MvPolynomial.eval
        (fun z ↦ Option.elim z (x 0 - x₀ 0)
          (fun r ↦ x (k₁'.succAbove r).succ - x₀ (k₁'.succAbove r).succ))
        (coordSubst x₀ k₁' j) = x j := by
  intro j
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [coordSubst]
  · let tail : Fin (n + 1) → MvPolynomial (Option (Fin n)) R :=
      Fin.insertNth (α := fun _ ↦ MvPolynomial (Option (Fin n)) R) k₁' 1
        (fun r : Fin n ↦ MvPolynomial.X (some r) +
          MvPolynomial.C (x₀ (k₁'.succAbove r).succ))
    change MvPolynomial.eval _ (tail j') = x j'.succ
    refine Fin.succAboveCases (α := fun j' ↦ MvPolynomial.eval _ (tail j') = x j'.succ) k₁'
      ?_ ?_ j'
    · simp [tail, hxk₁]
    · intro r
      simp [tail]

private lemma prod_pow_mem_ideal_pow {n : ℕ} (𝔪 : Ideal R) {v : Fin n → R}
    (hv : ∀ r, v r ∈ 𝔪) (m : Fin n →₀ ℕ) :
    (∏ r : Fin n, v r ^ m r) ∈ 𝔪 ^ m.degree := by
  rw [Finsupp.degree_eq_sum]
  have hgen : ∀ S : Finset (Fin n), (∏ r ∈ S, v r ^ m r) ∈ 𝔪 ^ (∑ r ∈ S, m r) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hv a) (m a)) ih
  exact hgen Finset.univ

private lemma det_eval_mem_ideal_pow_of_mem {n k s : ℕ} (𝔪 : Ideal R)
    (hks : (k + n).choose n ≤ s) {b : Fin s → Fin n → R} (hb : ∀ i r, b i r ∈ 𝔪)
    (g : Fin s → MvPolynomial (Fin n) R) :
    (Matrix.of (fun i j ↦ MvPolynomial.eval (b i) (g j))).det ∈
      𝔪 ^ (n * (k + n).choose (n + 1)) := by
  classical
  let K₀ : ℕ := n * (k + n).choose (n + 1)
  let S : Finset (Fin n →₀ ℕ) := Finset.univ.biUnion fun j : Fin s ↦ (g j).support
  have heval_sum : ∀ i j, MvPolynomial.eval (b i) (g j) =
      ∑ m : S, (g j).coeff m.1 * ∏ r : Fin n, b i r ^ m.1 r := by
    intro i j
    rw [MvPolynomial.eval_eq',
      Finset.sum_coe_sort S (fun m ↦ (g j).coeff m * ∏ r : Fin n, b i r ^ m r)]
    have hsub : (g j).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun j : Fin s ↦ (g j).support) (Finset.mem_univ j)
    exact Finset.sum_subset hsub fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
  let M : Matrix (Fin s) (Fin s) R := Matrix.of fun i j ↦ MvPolynomial.eval (b i) (g j)
  let Nmat : (Fin s → S) → Matrix (Fin s) (Fin s) R := fun α ↦
    Matrix.of fun i j ↦ ∏ r : Fin n, b i r ^ (α j : Fin n →₀ ℕ) r
  have hdet_eq : M.det =
      ∑ α : Fin s → S, (∏ j : Fin s, (g j).coeff (α j : Fin n →₀ ℕ)) * (Nmat α).det := by
    rw [Matrix.det_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin s),
        (∏ j : Fin s, M (σ j) j) =
          ∑ α : Fin s → S, (∏ j : Fin s, (g j).coeff (α j : Fin n →₀ ℕ)) *
            ∏ j : Fin s, Nmat α (σ j) j := by
      intro σ
      simp only [M, Nmat, Matrix.of_apply]
      simp_rw [heval_sum]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
    simp_rw [hperm, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    ring
  change M.det ∈ 𝔪 ^ K₀
  rw [hdet_eq]
  refine Submodule.sum_mem _ fun α _ ↦ Ideal.mul_mem_left _ _ ?_
  by_cases hinj : Function.Injective (fun j : Fin s ↦ (α j : Fin n →₀ ℕ))
  · have hdeg_ge : K₀ ≤ ∑ j : Fin s, (α j : Fin n →₀ ℕ).degree :=
      sum_degree_ge_of_injective hinj hks
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    have hprod_mem : (∏ j : Fin s, Nmat α (σ j) j) ∈
        𝔪 ^ (∑ j : Fin s, (α j : Fin n →₀ ℕ).degree) := by
      have hgen : ∀ T : Finset (Fin s),
          (∏ j ∈ T, Nmat α (σ j) j) ∈ 𝔪 ^ (∑ j ∈ T, (α j : Fin n →₀ ℕ).degree) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
          exact Ideal.mul_mem_mul (prod_pow_mem_ideal_pow 𝔪 (hb (σ a)) _) ih
      exact hgen Finset.univ
    exact Ideal.pow_le_pow_right hdeg_ge hprod_mem
  · simp only [Function.Injective, not_forall] at hinj
    rcases hinj with ⟨j₁, j₂, hEq, hne⟩
    have hdet0 : (Nmat α).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [Nmat, hEq])
    rw [hdet0]
    exact Ideal.zero_mem _

/-- **Commutative-ring Hensel–Taylor determinant lemma**: over any commutative ring `R` and ideal
`𝔪`, if `s ≥ (k + n).choose n` points `x i` on `V(F)` satisfy `x i k₁ = 1` (`k₁ ≠ 0`), share
residue `x₀` mod `𝔪`, and `∂_0 F (x₀)` is a unit in `R`, then the `s × s` determinant of any `s`
polynomials evaluated at `x i` lies in `𝔪 ^ (n * (k + n).choose (n + 1))`. -/
theorem eval_det_mem_ideal_pow_of_smooth_residue {n k s : ℕ} (𝔪 : Ideal R)
    (hks : (k + n).choose n ≤ s)
    (F : MvPolynomial (Fin (n + 2)) R)
    {x₀ : Fin (n + 2) → R} {x : Fin s → Fin (n + 2) → R}
    {k₁ : Fin (n + 2)} (hk₁ : k₁ ≠ 0)
    (hF₀ : MvPolynomial.eval x₀ F = 0)
    (hF : ∀ i, MvPolynomial.eval (x i) F = 0)
    (hx₀k₁ : x₀ k₁ = 1) (hxk₁ : ∀ i, x i k₁ = 1)
    (hres : ∀ i j, x i j - x₀ j ∈ 𝔪)
    (hu : IsUnit (MvPolynomial.eval x₀ (MvPolynomial.pderiv 0 F)))
    (h : Fin s → MvPolynomial (Fin (n + 2)) R) :
    (Matrix.of (fun i j ↦ MvPolynomial.eval (x i) (h j))).det ∈
      𝔪 ^ (n * (k + n).choose (n + 1)) := by
  let K₀ : ℕ := n * (k + n).choose (n + 1)
  let k₁' : Fin (n + 1) := k₁.pred hk₁
  have hk₁_eq : k₁'.succ = k₁ := Fin.succ_pred k₁ hk₁
  let F₀ : MvPolynomial (Option (Fin n)) R := MvPolynomial.bind₁ (coordSubst x₀ k₁') F
  rcases hu with ⟨u, hu_eq⟩
  have hF₀_zero : MvPolynomial.eval 0 F₀ = 0 := by
    rw [eval_bind₁_eq]
    have harg : (fun j ↦ MvPolynomial.eval 0 (coordSubst x₀ k₁' j)) = x₀ := by
      funext j
      have h0 := eval_coordSubst (x₀ := x₀) (x := x₀) (k₁' := k₁') (hk₁_eq ▸ hx₀k₁) j
      have hz : (fun z : Option (Fin n) ↦ Option.elim z (x₀ 0 - x₀ 0)
          (fun r ↦ x₀ (k₁'.succAbove r).succ - x₀ (k₁'.succAbove r).succ)) = 0 := by
        funext z; cases z <;> simp
      rwa [hz] at h0
    rw [harg, hF₀]
  have hu_F₀ : MvPolynomial.eval 0 (MvPolynomial.pderiv none F₀) = (u : R) := by
    rw [pderiv_none_bind₁_coordSubst, eval_bind₁_eq]
    have harg : (fun j ↦ MvPolynomial.eval 0 (coordSubst x₀ k₁' j)) = x₀ := by
      funext j
      have h0 := eval_coordSubst (x₀ := x₀) (x := x₀) (k₁' := k₁') (hk₁_eq ▸ hx₀k₁) j
      have hz : (fun z : Option (Fin n) ↦ Option.elim z (x₀ 0 - x₀ 0)
          (fun r ↦ x₀ (k₁'.succAbove r).succ - x₀ (k₁'.succAbove r).succ)) = 0 := by
        funext z; cases z <;> simp
      rwa [hz] at h0
    rw [harg, hu_eq]
  let P : MvPolynomial (Fin n) R := newtonPoly F₀ u K₀
  let a : Fin s → R := fun i ↦ x i 0 - x₀ 0
  let b : Fin s → Fin n → R := fun i r ↦ x i (k₁'.succAbove r).succ - x₀ (k₁'.succAbove r).succ
  have ha_approx : ∀ i, a i - MvPolynomial.eval (b i) P ∈ 𝔪 ^ K₀ := by
    intro i
    have hmem := sub_eval_newtonPoly_mem_pow 𝔪 u hF₀_zero hu_F₀ (hres i 0)
      (fun r ↦ hres i (k₁'.succAbove r).succ) ?_ K₀
    · exact Ideal.pow_le_pow_right (Nat.le_succ K₀) hmem
    · rw [eval_bind₁_eq]
      have harg : (fun j ↦ MvPolynomial.eval (fun z ↦ Option.elim z (a i) (b i))
          (coordSubst x₀ k₁' j)) = x i :=
        funext (eval_coordSubst (x₀ := x₀) (x := x i) (k₁' := k₁') (hk₁_eq ▸ hxk₁ i))
      rw [harg, hF i]
  let g : Fin s → MvPolynomial (Fin n) R := fun j ↦
    MvPolynomial.bind₁ (fun z ↦ Option.elim z P MvPolynomial.X)
      (MvPolynomial.bind₁ (coordSubst x₀ k₁') (h j))
  have hmat_cong : ∀ i j,
      MvPolynomial.eval (x i) (h j) - MvPolynomial.eval (b i) (g j) ∈ 𝔪 ^ K₀ := by
    intro i j
    have h1 : MvPolynomial.eval (x i) (h j) =
        MvPolynomial.eval (fun z ↦ Option.elim z (a i) (b i))
          (MvPolynomial.bind₁ (coordSubst x₀ k₁') (h j)) := by
      rw [eval_bind₁_eq]
      congr 2
      exact (funext (eval_coordSubst (x₀ := x₀) (x := x i) (k₁' := k₁') (hk₁_eq ▸ hxk₁ i))).symm
    have h2 : MvPolynomial.eval (b i) (g j) =
        MvPolynomial.eval (fun z ↦ Option.elim z (MvPolynomial.eval (b i) P) (b i))
          (MvPolynomial.bind₁ (coordSubst x₀ k₁') (h j)) := by
      rw [eval_bind₁_eq]
      congr 2
      funext z
      cases z with
      | none => rfl
      | some r => simp
    rw [h1, h2]
    refine mvPolynomial_eval_sub_eval_mem_of_forall_sub_mem (𝔪 ^ K₀) _ fun z ↦ ?_
    cases z with
    | none => exact ha_approx i
    | some r => simp
  let Mx : Matrix (Fin s) (Fin s) R := Matrix.of fun i j ↦ MvPolynomial.eval (x i) (h j)
  let Mb : Matrix (Fin s) (Fin s) R := Matrix.of fun i j ↦ MvPolynomial.eval (b i) (g j)
  have hdet_cong : Mx.det - Mb.det ∈ 𝔪 ^ K₀ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    exact Ideal.Quotient.eq.mpr (hmat_cong i j)
  have hdet_g : Mb.det ∈ 𝔪 ^ K₀ :=
    det_eval_mem_ideal_pow_of_mem 𝔪 hks (fun i r ↦ hres i (k₁'.succAbove r).succ) g
  have hfinal := Ideal.add_mem (𝔪 ^ K₀) hdet_cong hdet_g
  simpa [Mx, Mb, K₀] using hfinal

end HenselTaylorDet

end NumberField
