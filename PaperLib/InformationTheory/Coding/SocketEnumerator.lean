module

public import PaperLib.InformationTheory.Coding.SocketEnsemble
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum

import PaperLib.Analysis.Interpolation.MixedRieszThorin
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Regular Bipartite Socket Weight Enumerators and Three-Pool Bounds

This module develops the univariate check-parity polynomials `evenCheckPoly` and `oddCheckPoly`,
the regular bipartite socket average weight enumerator `socketOuterAvgWeight`, the square socket
syndrome transition kernel `socketTransitionKernel` with its exact combinatorial probability laws
and support-vanishing criteria, the three-pool multivariate parity generating polynomials
`threePoolEvenGenPoly` and `threePoolOddGenPoly` with their saddle-point bounds and parity-vanishing
identities, and the two-point Clarkson inequality derived from Benedek–Panzone mixed-norm
Riesz–Thorin interpolation, verified under standard Lean axioms.

## Main declarations

* `InformationTheory.evenCheckPoly`, `InformationTheory.oddCheckPoly`: univariate parity-check
  generating polynomials `((1 + X)^k ± (1 - X)^k) / 2` over `ℝ` and saddle-point coefficient
  bounds `InformationTheory.coeff_le_eval_div_pow`.
* `InformationTheory.socketOuterAvgWeight`,
  `InformationTheory.socketUniformExpect_card_codewords_eq_socketOuterAvgWeight`: exact expected
  weight enumerator of `(k, j)`-regular bipartite socket ensembles.
* `InformationTheory.socketTransitionKernel`,
  `InformationTheory.socketUniformProb_hammingNorm_mulVec_eq`: exact square `(k, k)` socket
  syndrome weight transition kernel, Markov normalization, and support-vanishing bounds.
* `InformationTheory.threePoolEvenGenPoly`, `InformationTheory.threePoolOddGenPoly`,
  `InformationTheory.threePoolEvenCoeff`, `InformationTheory.threePoolOddCoeff`,
  `InformationTheory.socketUniformProb_threePool_add_eq_zero`,
  `InformationTheory.socketUniformProb_threePool_add_eq_ones`: exact three-pool column subset-parity
  enumerators, parity-vanishing identities, and saddle-point upper bounds.
* `InformationTheory.two_point_clarkson_ineq`,
  `InformationTheory.eval_evenCheckPoly_le_one_add_rpow`: two-point Clarkson inequality
  `(1 + t)^k + |1 - t|^k ≤ 2 (1 + t^{k/(k-1)})^{k-1}` via mixed-norm Riesz–Thorin interpolation.
* `InformationTheory.exists_socketEnumerator_fin2_witness`: concrete non-degenerate evaluation
  witness on `Fin 2 × Fin 2`.

## Source correspondence

* T. Richardson and R. Urbanke, *Modern Coding Theory*, Cambridge University Press, 2008,
  Sections 3.3–3.4, Lemmas 3.22 and 3.27.
* C. Di, T. J. Richardson, and R. L. Urbanke, "Weight distribution of low-density parity-check
  codes," *IEEE Transactions on Information Theory* 52 (2006), no. 11, 4839–4855.
* A. Benedek and R. Panzone, "The space $L^p$, with mixed norm," *Duke Mathematical Journal* 28
  (1961), 301–324.
-/

public section

open scoped BigOperators Matrix Nat

namespace InformationTheory

/-! ### 1. Univariate Check-Parity Polynomials and Saddle-Point Bounds -/

section CheckPolynomials

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

private lemma natCast_zmod_two_eq_zero_iff (m : ℕ) : (m : ZMod 2) = 0 ↔ Even m := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma natCast_zmod_two_eq_one_iff (m : ℕ) : (m : ZMod 2) = 1 ↔ Odd m := by
  rw [← Nat.not_even_iff_odd, ← natCast_zmod_two_eq_zero_iff]
  rcases zmod_two_eq_zero_or_one (m : ZMod 2) with h | h <;> simp [h]

/-- Degree-`k` even-parity check polynomial `((1 + X)^k + (1 - X)^k) / 2` over `ℝ`. -/
noncomputable def evenCheckPoly (k : ℕ) : Polynomial ℝ :=
  ((1 + Polynomial.X) ^ k + (1 - Polynomial.X) ^ k) * Polynomial.C (1 / 2)

/-- Degree-`k` odd-parity check polynomial `((1 + X)^k - (1 - X)^k) / 2` over `ℝ`. -/
noncomputable def oddCheckPoly (k : ℕ) : Polynomial ℝ :=
  ((1 + Polynomial.X) ^ k - (1 - Polynomial.X) ^ k) * Polynomial.C (1 / 2)

theorem evenCheckPoly_def (k : ℕ) :
    evenCheckPoly k =
      ((1 + Polynomial.X) ^ k + (1 - Polynomial.X) ^ k) * Polynomial.C (1 / 2) := by
  rfl

theorem oddCheckPoly_def (k : ℕ) :
    oddCheckPoly k =
      ((1 + Polynomial.X) ^ k - (1 - Polynomial.X) ^ k) * Polynomial.C (1 / 2) := by
  rfl

private lemma coeff_one_add_mul_X_pow (a : ℝ) (k c : ℕ) :
    ((1 + Polynomial.C a * Polynomial.X) ^ k).coeff c = a ^ c * (k.choose c : ℝ) := by
  rw [add_comm, (Commute.one_right (Polynomial.C a * Polynomial.X)).add_pow,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ m, ((Polynomial.C a * Polynomial.X) ^ m * 1 ^ (k - m) *
      (k.choose m : Polynomial ℝ)).coeff c = if c = m then a ^ m * (k.choose m : ℝ) else 0 := by
    intro m
    rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, mul_comm _ (k.choose m : Polynomial ℝ),
      Polynomial.coeff_natCast_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hc : c ≤ k
  · rw [Finset.sum_eq_single c (fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hc), Nat.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := Finset.mem_range.mp hm; omega

@[simp, grind =]
theorem coeff_evenCheckPoly (k c : ℕ) :
    (evenCheckPoly k).coeff c = if Even c then (k.choose c : ℝ) else 0 := by
  have h1 : (1 + Polynomial.X : Polynomial ℝ) = 1 + Polynomial.C 1 * Polynomial.X := by simp
  have h2 : (1 - Polynomial.X : Polynomial ℝ) = 1 + Polynomial.C (-1) * Polynomial.X := by
    simp [sub_eq_add_neg]
  rw [evenCheckPoly_def, Polynomial.coeff_mul_C, Polynomial.coeff_add, h1, h2,
    coeff_one_add_mul_X_pow, coeff_one_add_mul_X_pow, one_pow, one_mul]
  split_ifs with hc
  · rw [hc.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp hc).neg_one_pow]; ring

@[simp, grind =]
theorem coeff_oddCheckPoly (k c : ℕ) :
    (oddCheckPoly k).coeff c = if Odd c then (k.choose c : ℝ) else 0 := by
  have h1 : (1 + Polynomial.X : Polynomial ℝ) = 1 + Polynomial.C 1 * Polynomial.X := by simp
  have h2 : (1 - Polynomial.X : Polynomial ℝ) = 1 + Polynomial.C (-1) * Polynomial.X := by
    simp [sub_eq_add_neg]
  rw [oddCheckPoly_def, Polynomial.coeff_mul_C, Polynomial.coeff_sub, h1, h2,
    coeff_one_add_mul_X_pow, coeff_one_add_mul_X_pow, one_pow, one_mul]
  split_ifs with hc
  · rw [hc.neg_one_pow]; ring
  · rw [(Nat.not_odd_iff_even.mp hc).neg_one_pow]; ring

@[simp]
theorem eval_evenCheckPoly (k : ℕ) (x : ℝ) :
    (evenCheckPoly k).eval x = ((1 + x) ^ k + (1 - x) ^ k) / 2 := by
  simp [evenCheckPoly_def, div_eq_mul_inv]

@[simp]
theorem eval_oddCheckPoly (k : ℕ) (x : ℝ) :
    (oddCheckPoly k).eval x = ((1 + x) ^ k - (1 - x) ^ k) / 2 := by
  simp [oddCheckPoly_def, div_eq_mul_inv]

theorem coeff_evenCheckPoly_nonneg (k c : ℕ) : 0 ≤ (evenCheckPoly k).coeff c := by
  rw [coeff_evenCheckPoly]; split_ifs <;> positivity

theorem coeff_oddCheckPoly_nonneg (k c : ℕ) : 0 ≤ (oddCheckPoly k).coeff c := by
  rw [coeff_oddCheckPoly]; split_ifs <;> positivity

theorem evenCheckPoly_add_oddCheckPoly (k : ℕ) :
    evenCheckPoly k + oddCheckPoly k = (1 + Polynomial.X) ^ k := by
  ext c
  have h1 : (1 + Polynomial.X : Polynomial ℝ) = 1 + Polynomial.C 1 * Polynomial.X := by simp
  rw [Polynomial.coeff_add, coeff_evenCheckPoly, coeff_oddCheckPoly, h1,
    coeff_one_add_mul_X_pow, one_pow, one_mul]
  by_cases hc : Even c
  · simp [hc, Nat.not_odd_iff_even.mpr hc]
  · simp [hc, Nat.not_even_iff_odd.mp hc]

private lemma coeff_mul_nonneg {p q : Polynomial ℝ} (hp : ∀ i, 0 ≤ p.coeff i)
    (hq : ∀ i, 0 ≤ q.coeff i) (m : ℕ) : 0 ≤ (p * q).coeff m := by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

private lemma coeff_pow_nonneg {p : Polynomial ℝ} (hp : ∀ i, 0 ≤ p.coeff i) :
    ∀ (n m : ℕ), 0 ≤ (p ^ n).coeff m
  | 0, m => by rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> positivity
  | n + 1, m => by rw [pow_succ]; exact coeff_mul_nonneg (coeff_pow_nonneg hp n) hp m

theorem coeff_evenCheckPoly_pow_nonneg (k m c : ℕ) : 0 ≤ (evenCheckPoly k ^ m).coeff c :=
  coeff_pow_nonneg (coeff_evenCheckPoly_nonneg k) m c

theorem coeff_oddCheckPoly_pow_nonneg (k l c : ℕ) : 0 ≤ (oddCheckPoly k ^ l).coeff c :=
  coeff_pow_nonneg (coeff_oddCheckPoly_nonneg k) l c

/-- Saddle-point coefficient upper bound for polynomials over `ℝ` with nonnegative coefficients.
-/
theorem coeff_le_eval_div_pow {p : Polynomial ℝ} (hp : ∀ i, 0 ≤ p.coeff i) (m : ℕ)
    {x : ℝ} (hx : 0 < x) : p.coeff m ≤ p.eval x / x ^ m := by
  rw [le_div_iff₀ (pow_pos hx m), Polynomial.eval_eq_sum_range]
  by_cases hm : m ≤ p.natDegree
  · exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp i) (pow_nonneg hx.le i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hm), zero_mul]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (pow_nonneg hx.le i)

theorem coeff_zero_le_eval {p : Polynomial ℝ} (hp : ∀ i, 0 ≤ p.coeff i)
    {x : ℝ} (hx : 0 ≤ x) : p.coeff 0 ≤ p.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  simpa using Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp i) (pow_nonneg hx i))
    (Finset.mem_range.mpr (Nat.zero_lt_succ p.natDegree))

end CheckPolynomials

/-! ### 2. Regular Socket Average Weight Enumerator and Syndrome Transition Kernel -/

section UniformAndEnumerators

private def finsetProdSliceEquiv (R β : Type*) [Fintype R] [DecidableEq R]
    [Fintype β] [DecidableEq β] : Finset (R × β) ≃ (R → Finset β) :=
  ⟨fun A r ↦ Finset.univ.filter fun b ↦ (r, b) ∈ A,
   fun D ↦ Finset.univ.biUnion fun r ↦ (D r).image fun b ↦ (r, b),
   fun A ↦ by ext ⟨r, b⟩; simp, fun D ↦ by ext r b; simp⟩

private lemma card_finsetProdSliceEquiv {R β : Type*} [Fintype R] [DecidableEq R]
    [Fintype β] [DecidableEq β] (A : Finset (R × β)) :
    (∑ r : R, (finsetProdSliceEquiv R β A r).card) = A.card := by
  conv_rhs => rw [← (finsetProdSliceEquiv R β).left_inv A]
  dsimp [finsetProdSliceEquiv]; rw [Finset.card_biUnion]
  · exact (Finset.sum_congr rfl fun r _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
  · intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, hab⟩
    exact (Prod.mk.inj hab).1.symm

private lemma card_powersetCard_prod_filter_eq_coeff {R : Type*} [Fintype R] [DecidableEq R]
    (k : ℕ) (Φ : R → Finset (Fin k) → Prop) [∀ r, DecidablePred (Φ r)]
    (p : R → Polynomial ℝ)
    (hp : ∀ r c, (p r).coeff c =
      (((Finset.powersetCard c (Finset.univ : Finset (Fin k))).filter (Φ r)).card : ℝ))
    (M : ℕ) :
    (((Finset.powersetCard M (Finset.univ : Finset (R × Fin k))).filter
      (fun A ↦ ∀ r : R, Φ r (Finset.univ.filter fun a ↦ (r, a) ∈ A))).card : ℝ) =
      (∏ r : R, p r).coeff M := by
  have hite_coeff : ∀ (q : Prop) [Decidable q] (d m : ℕ),
      (if q then (Polynomial.X : Polynomial ℝ) ^ d else 0).coeff m =
        if q ∧ m = d then 1 else 0 := by
    intro q _ d m; by_cases hq : q <;> simp [hq, Polynomial.coeff_X_pow]
  have hp_eq : ∀ r : R, p r = ∑ D : Finset (Fin k),
      if Φ r D then (Polynomial.X : Polynomial ℝ) ^ D.card else 0 := by
    intro r; ext c; rw [hp r c, Polynomial.finsetSum_coeff]; simp_rw [hite_coeff]
    have hfilt : (Finset.univ.filter fun D : Finset (Fin k) ↦ Φ r D ∧ c = D.card) =
        (Finset.powersetCard c (Finset.univ : Finset (Fin k))).filter (Φ r) := by
      ext D; simp [Finset.mem_powersetCard, eq_comm, and_comm]
    rw [← hfilt, ← Finset.sum_boole]
  have hprod_term : ∀ D : R → Finset (Fin k),
      (∏ r : R, if Φ r (D r) then (Polynomial.X : Polynomial ℝ) ^ (D r).card else 0) =
        if (∀ r : R, Φ r (D r)) then Polynomial.X ^ (∑ r : R, (D r).card) else 0 := by
    intro D; split_ifs with h
    · rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun r _ ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (h r) hc
    · push Not at h; rcases h with ⟨r₀, hr₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right_iff.mpr fun hc ↦ absurd hc hr₀)
  simp_rw [hp_eq]; rw [Fintype.prod_sum, Polynomial.finsetSum_coeff]
  simp_rw [hprod_term, hite_coeff, ← (finsetProdSliceEquiv R (Fin k)).sum_comp,
    card_finsetProdSliceEquiv]
  have hfilt : (Finset.univ.filter fun A : Finset (R × Fin k) ↦
      (∀ r : R, Φ r (finsetProdSliceEquiv R (Fin k) A r)) ∧ M = A.card) =
      (Finset.powersetCard M (Finset.univ : Finset (R × Fin k))).filter
        (fun A ↦ ∀ r : R, Φ r (Finset.univ.filter fun a ↦ (r, a) ∈ A)) := by
    ext A; simp [finsetProdSliceEquiv, Finset.mem_powersetCard, eq_comm, and_comm]
  rw [← hfilt, ← Finset.sum_boole]

private lemma coeff_evenCheckPoly_eq_card_filter (k c : ℕ) :
    (evenCheckPoly k).coeff c =
      (((Finset.powersetCard c (Finset.univ : Finset (Fin k))).filter
        (Even ·.card)).card : ℝ) := by
  rw [coeff_evenCheckPoly]; split_ifs with hc
  · rw [Finset.filter_true_of_mem (fun D hD ↦ (Finset.mem_powersetCard.mp hD).2 ▸ hc),
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.filter_false_of_mem (fun D hD ↦ (Finset.mem_powersetCard.mp hD).2.symm ▸ hc),
      Finset.card_empty, Nat.cast_zero]

private lemma coeff_oddCheckPoly_eq_card_filter (k c : ℕ) :
    (oddCheckPoly k).coeff c =
      (((Finset.powersetCard c (Finset.univ : Finset (Fin k))).filter
        (Odd ·.card)).card : ℝ) := by
  rw [coeff_oddCheckPoly]; split_ifs with hc
  · rw [Finset.filter_true_of_mem (fun D hD ↦ (Finset.mem_powersetCard.mp hD).2 ▸ hc),
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.filter_false_of_mem (fun D hD ↦ (Finset.mem_powersetCard.mp hD).2.symm ▸ hc),
      Finset.card_empty, Nat.cast_zero]

/-- Expected number of weight-`s` codewords in a uniform `(k, j)`-regular bipartite socket LDPC
ensemble with `m` rows and `n` columns ([RU08, Lemma 3.22], [DRU06]). -/
noncomputable def socketOuterAvgWeight (m n k j s : ℕ) : ℝ :=
  (n.choose s : ℝ) * ((evenCheckPoly k ^ m).coeff (j * s)) / ((n * j).choose (j * s) : ℝ)

theorem socketOuterAvgWeight_def (m n k j s : ℕ) :
    socketOuterAvgWeight m n k j s =
      (n.choose s : ℝ) * ((evenCheckPoly k ^ m).coeff (j * s)) /
        ((n * j).choose (j * s) : ℝ) := by rfl

/-- Exact probability that a fixed binary word `u : C → ZMod 2` of Hamming weight `s` lies in the
nullspace of `H(π)` under a uniform `(k, j)`-regular socket configuration. -/
theorem socketUniformProb_mulVec_eq_zero {R C : Type*} {k j s : ℕ}
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (hbal : Fintype.card R * k = Fintype.card C * j) {u : C → ZMod 2} (hu : hammingNorm u = s) :
    socketUniformProb {π : BipartiteSocketConfig R C k j | π.parityCheckMatrix *ᵥ u = 0} =
      ((evenCheckPoly k ^ Fintype.card R).coeff (j * s)) /
        ((Fintype.card C * j).choose (j * s) : ℝ) := by
  let U : Finset C := Finset.univ.filter fun c ↦ u c ≠ 0
  let B : Finset (C × Fin j) := U ×ˢ Finset.univ
  have hBcard : B.card = j * s := by
    rw [Finset.card_product, show U.card = s from hu, Finset.card_univ,
      Fintype.card_fin, mul_comm]
  have hcard : Fintype.card (R × Fin k) = Fintype.card (C × Fin j) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hbal
  let Q : Finset (R × Fin k) → Prop :=
    fun A ↦ ∀ r : R, Even (Finset.univ.filter fun a : Fin k ↦ (r, a) ∈ A).card
  have hev : {π : BipartiteSocketConfig R C k j | π.parityCheckMatrix *ᵥ u = 0} =
      (BipartiteSocketConfig.equivEquiv R C k j) ⁻¹'
        {e : (R × Fin k) ≃ (C × Fin j) | Q (Finset.univ.filter fun x ↦ e x ∈ B)} := by
    ext π; rw [eq_socketIndicatorVec_support u]
    simp only [Set.mem_ofPred, Set.mem_preimage, BipartiteSocketConfig.equivEquiv_apply,
      funext_iff, Pi.zero_apply, BipartiteSocketConfig.mulVec_socketIndicatorVec_eq_zero_iff,
      Q, B, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
  rw [hev, socketUniformProb_preimage_equiv, socketUniformProb_equiv_preimage_finset hcard hBcard]
  have hcnt := card_powersetCard_prod_filter_eq_coeff (R := R) k (fun _ D ↦ Even D.card)
    (fun _ ↦ evenCheckPoly k) (fun _ ↦ coeff_evenCheckPoly_eq_card_filter k) (j * s)
  simp only [Finset.prod_const, Finset.card_univ] at hcnt
  rw [hcnt, hcard, Fintype.card_prod, Fintype.card_fin]

/-- **Exact regular socket LDPC weight enumerator**: under `|R| * k = |C| * j`, the expected
number of weight-`s` codewords of `H(π)` equals `socketOuterAvgWeight |R| |C| k j s`. -/
theorem socketUniformExpect_card_codewords_eq {R C : Type*} {k j s : ℕ}
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (hbal : Fintype.card R * k = Fintype.card C * j) :
    socketUniformExpect (fun π : BipartiteSocketConfig R C k j ↦
      ((Finset.univ.filter fun u : C → ZMod 2 ↦
        hammingNorm u = s ∧ π.parityCheckMatrix *ᵥ u = 0).card : ℝ)) =
      ((Fintype.card C).choose s : ℝ) * ((evenCheckPoly k ^ Fintype.card R).coeff (j * s)) /
        ((Fintype.card C * j).choose (j * s) : ℝ) := by
  let W : Finset (C → ZMod 2) := Finset.univ.filter fun u ↦ hammingNorm u = s
  have hWcard : W.card = (Fintype.card C).choose s := by
    dsimp only [W]; rw [filter_hammingNorm_eq_image_socketIndicatorVec,
      Finset.card_image_of_injective _ socketIndicatorVec_injective,
      Finset.card_powersetCard, Finset.card_univ]
  have hrew : (fun π : BipartiteSocketConfig R C k j ↦
      ((Finset.univ.filter fun u : C → ZMod 2 ↦
        hammingNorm u = s ∧ π.parityCheckMatrix *ᵥ u = 0).card : ℝ)) =
      fun π ↦ ∑ u ∈ W, ({π' : BipartiteSocketConfig R C k j |
        π'.parityCheckMatrix *ᵥ u = 0} : Set _).indicator (fun _ ↦ (1 : ℝ)) π := by
    ext π; have hfilt : (Finset.univ.filter fun u : C → ZMod 2 ↦
        hammingNorm u = s ∧ π.parityCheckMatrix *ᵥ u = 0) =
        W.filter (fun u ↦ π.parityCheckMatrix *ᵥ u = 0) := by ext u; simp [W]
    rw [hfilt]; simp [Set.indicator_apply, Finset.sum_boole]
  rw [hrew, socketUniformExpect_sum, Finset.sum_congr rfl fun u hu ↦ by
      rw [← socketUniformProb_eq_expect_indicator,
        socketUniformProb_mulVec_eq_zero hbal (Finset.mem_filter.mp hu).2],
    Finset.sum_const, hWcard, nsmul_eq_mul, mul_div_assoc]

theorem socketUniformExpect_card_codewords_eq_socketOuterAvgWeight {R C : Type*} {k j s : ℕ}
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (hbal : Fintype.card R * k = Fintype.card C * j) :
    socketUniformExpect (fun π : BipartiteSocketConfig R C k j ↦
      ((Finset.univ.filter fun u : C → ZMod 2 ↦
        hammingNorm u = s ∧ π.parityCheckMatrix *ᵥ u = 0).card : ℝ)) =
      socketOuterAvgWeight (Fintype.card R) (Fintype.card C) k j s :=
  socketUniformExpect_card_codewords_eq hbal

/-- Square `(k, k)` socket transition kernel mapping input weight `s` to output syndrome weight
`l` on `n` rows and `n` columns. -/
noncomputable def socketTransitionKernel (n k s l : ℕ) : ℝ :=
  if l ≤ n then
    (n.choose l : ℝ) * ((oddCheckPoly k ^ l * evenCheckPoly k ^ (n - l)).coeff (k * s)) /
      ((k * n).choose (k * s) : ℝ)
  else 0

theorem socketTransitionKernel_def (n k s l : ℕ) :
    socketTransitionKernel n k s l =
      if l ≤ n then
        (n.choose l : ℝ) * ((oddCheckPoly k ^ l * evenCheckPoly k ^ (n - l)).coeff (k * s)) /
          ((k * n).choose (k * s) : ℝ)
      else 0 := by rfl

theorem socketTransitionKernel_of_le {n k s l : ℕ} (hl : l ≤ n) :
    socketTransitionKernel n k s l =
      (n.choose l : ℝ) * ((oddCheckPoly k ^ l * evenCheckPoly k ^ (n - l)).coeff (k * s)) /
        ((k * n).choose (k * s) : ℝ) := by
  rw [socketTransitionKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hl h]

theorem socketTransitionKernel_of_gt {n k s l : ℕ} (hl : n < l) :
    socketTransitionKernel n k s l = 0 := by
  rw [socketTransitionKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hl)]

private lemma sum_choose_odd_even_coeff_eq (n k m : ℕ) :
    ∑ l ∈ Finset.range (n + 1),
      (n.choose l : ℝ) * ((oddCheckPoly k ^ l * evenCheckPoly k ^ (n - l)).coeff m) =
      ((k * n).choose m : ℝ) := by
  have hbin : ∑ l ∈ Finset.range (n + 1),
      oddCheckPoly k ^ l * evenCheckPoly k ^ (n - l) * (n.choose l : Polynomial ℝ) =
      ((1 + Polynomial.X : Polynomial ℝ) ^ k) ^ n := by
    rw [← (Commute.all (oddCheckPoly k) (evenCheckPoly k)).add_pow, add_comm,
      evenCheckPoly_add_oddCheckPoly]
  have h1 : (((1 + Polynomial.X : Polynomial ℝ) ^ k) ^ n).coeff m = ((k * n).choose m : ℝ) := by
    have heq : (1 + Polynomial.X : Polynomial ℝ) = 1 + Polynomial.C 1 * Polynomial.X := by simp
    rw [← pow_mul, heq, coeff_one_add_mul_X_pow, one_pow, one_mul]
  rw [← h1, ← hbin, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [mul_comm _ (n.choose l : Polynomial ℝ), Polynomial.coeff_natCast_mul]

theorem socketTransitionKernel_nonneg (n k s l : ℕ) : 0 ≤ socketTransitionKernel n k s l := by
  rw [socketTransitionKernel_def]; split_ifs with hl
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (coeff_mul_nonneg (coeff_pow_nonneg (coeff_oddCheckPoly_nonneg k) l)
        (coeff_pow_nonneg (coeff_evenCheckPoly_nonneg k) (n - l)) (k * s))) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Total-mass normalization of `socketTransitionKernel` over `l ∈ {0, ..., n}` when `s ≤ n`. -/
theorem sum_socketTransitionKernel_eq_one {n k s : ℕ} (hs : s ≤ n) :
    ∑ l ∈ Finset.range (n + 1), socketTransitionKernel n k s l = 1 := by
  have hpos : (((k * n).choose (k * s) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.mul_le_mul_left k hs)).ne'
  rw [Finset.sum_congr rfl fun l hl ↦
      socketTransitionKernel_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
    ← Finset.sum_div, sum_choose_odd_even_coeff_eq, div_self hpos]

theorem socketTransitionKernel_le_one (n k s l : ℕ) : socketTransitionKernel n k s l ≤ 1 := by
  by_cases hl : l ≤ n
  · by_cases hs : s ≤ n
    · rw [← sum_socketTransitionKernel_eq_one hs]
      exact Finset.single_le_sum (fun i _ ↦ socketTransitionKernel_nonneg n k s i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · have he0 : evenCheckPoly 0 = 1 := by
          ext c; rw [coeff_evenCheckPoly, Polynomial.coeff_one]; rcases c with _ | c <;> simp
        have ho0 : oddCheckPoly 0 = 0 := by
          ext c; rw [coeff_oddCheckPoly, Polynomial.coeff_zero]; rcases c with _ | c <;> simp
        rw [socketTransitionKernel_of_le hl, he0, ho0, one_pow]
        rcases Nat.eq_zero_or_pos l with rfl | hlpos
        · simp
        · simp [zero_pow hlpos.ne']
      · rw [socketTransitionKernel_of_le hl,
          Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hs) hk),
          Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [socketTransitionKernel_of_gt (Nat.lt_of_not_ge hl)]; exact zero_le_one

private lemma coeff_oddCheckPoly_pow_eq_zero_of_lt (k : ℕ) :
    ∀ {l m : ℕ}, m < l → (oddCheckPoly k ^ l).coeff m = 0
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | l + 1, m, hm => by
    rw [pow_succ, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, coeff_oddCheckPoly]; simp
    · rw [coeff_oddCheckPoly_pow_eq_zero_of_lt k (by omega : x.1 < l), zero_mul]

private lemma coeff_oddCheckPoly_pow_eq_zero_of_even_lt {k : ℕ} (hk : Even k) (hkpos : 0 < k) :
    ∀ {l m : ℕ}, l * (k - 1) < m → (oddCheckPoly k ^ l).coeff m = 0
  | 0, m, hm => by rw [pow_zero, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]
  | l + 1, m, hm => by
    rw [pow_succ, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases hx2 : k ≤ x.2
    · rcases eq_or_lt_of_le hx2 with rfl | hgt
      · rw [coeff_oddCheckPoly]; simp [Nat.not_odd_iff_even.mpr hk]
      · rw [coeff_oddCheckPoly, Nat.choose_eq_zero_of_lt hgt]; simp
    · have hstep : (l + 1) * (k - 1) = l * (k - 1) + (k - 1) := Nat.succ_mul l (k - 1)
      have hle2 : x.2 ≤ k - 1 := by omega
      rw [coeff_oddCheckPoly_pow_eq_zero_of_even_lt hk hkpos (by linarith : l * (k - 1) < x.1),
        zero_mul]

private lemma coeff_evenCheckPoly_pow_eq_zero_of_lt (k : ℕ) :
    ∀ {r m : ℕ}, r * k < m → (evenCheckPoly k ^ r).coeff m = 0
  | 0, m, hm => by rw [pow_zero, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]
  | r + 1, m, hm => by
    rw [pow_succ, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases hx2 : k < x.2
    · rw [coeff_evenCheckPoly, Nat.choose_eq_zero_of_lt hx2]; simp
    · have hstep : (r + 1) * k = r * k + k := Nat.succ_mul r k
      rw [coeff_evenCheckPoly_pow_eq_zero_of_lt k (by linarith [not_lt.mp hx2] : r * k < x.1),
        zero_mul]

/-- Lower-support vanishing of `socketTransitionKernel`: if `0 < k` and `s < ⌈(l : ℝ) / k⌉₊`,
then `socketTransitionKernel n k s l = 0`. -/
theorem socketTransitionKernel_eq_zero_of_lt_ceil {n k s l : ℕ} (hk : 0 < k)
    (hsl : s < ⌈(l : ℝ) / (k : ℝ)⌉₊) : socketTransitionKernel n k s l = 0 := by
  by_cases hl : l ≤ n
  · have hmul : (k : ℝ) * (s : ℝ) < (l : ℝ) := by
      have := (lt_div_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp (Nat.lt_ceil.mp hsl); linarith
    have hksl : k * s < l := by exact_mod_cast hmul
    rw [socketTransitionKernel_of_le hl, Polynomial.coeff_mul, Finset.sum_eq_zero fun x hx ↦ by
      rw [coeff_oddCheckPoly_pow_eq_zero_of_lt k
        (Nat.lt_of_le_of_lt (Nat.le.intro (Finset.mem_antidiagonal.mp hx)) hksl), zero_mul],
      mul_zero, zero_div]
  · exact socketTransitionKernel_of_gt (Nat.lt_of_not_ge hl)

/-- Upper-support vanishing of `socketTransitionKernel` for even positive `k`: if
`n * k - l < k * s`, then `socketTransitionKernel n k s l = 0`. -/
theorem socketTransitionKernel_eq_zero_of_sub_lt {n k s l : ℕ} (hk : Even k) (hkpos : 0 < k)
    (hsl : n * k - l < k * s) : socketTransitionKernel n k s l = 0 := by
  by_cases hl : l ≤ n
  · have hzero : ∑ x ∈ Finset.antidiagonal (k * s),
        (oddCheckPoly k ^ l).coeff x.1 * (evenCheckPoly k ^ (n - l)).coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = k * s := Finset.mem_antidiagonal.mp hx
      have h1 : l * (k - 1) + l = l * k := by
        cases k with | zero => omega | succ k' => simpa using (Nat.mul_succ l k').symm
      have h2 : l * k + (n - l) * k = n * k := by rw [← Nat.add_mul, Nat.add_sub_of_le hl]
      have hsub := Nat.sub_add_cancel (le_trans hl (Nat.le_mul_of_pos_right n hkpos))
      by_cases hx2 : (n - l) * k < x.2
      · rw [coeff_evenCheckPoly_pow_eq_zero_of_lt k hx2, mul_zero]
      · rw [coeff_oddCheckPoly_pow_eq_zero_of_even_lt hk hkpos
          (by linarith [not_lt.mp hx2] : l * (k - 1) < x.1), zero_mul]
    rw [socketTransitionKernel_of_le hl, Polynomial.coeff_mul, hzero, mul_zero, zero_div]
  · exact socketTransitionKernel_of_gt (Nat.lt_of_not_ge hl)

/-- **Exact square socket transition kernel law**: for `|R| = |C| = n` and a fixed word
`u : C → ZMod 2` of Hamming weight `s`, the probability over uniform
`π : BipartiteSocketConfig R C k k` that `H(π) *ᵥ u` has Hamming weight `l` equals
`socketTransitionKernel n k s l`. -/
theorem socketUniformProb_hammingNorm_mulVec_eq {R C : Type*} {n k s l : ℕ}
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (hR : Fintype.card R = n) (hC : Fintype.card C = n)
    {u : C → ZMod 2} (hu : hammingNorm u = s) :
    socketUniformProb
        {π : BipartiteSocketConfig R C k k | hammingNorm (π.parityCheckMatrix *ᵥ u) = l} =
      socketTransitionKernel n k s l := by
  by_cases hl : l ≤ n
  · let U : Finset C := Finset.univ.filter fun c ↦ u c ≠ 0
    let B : Finset (C × Fin k) := U ×ˢ Finset.univ
    have hBcard : B.card = k * s := by
      rw [Finset.card_product, show U.card = s from hu, Finset.card_univ, Fintype.card_fin,
        mul_comm]
    have hcard : Fintype.card (R × Fin k) = Fintype.card (C × Fin k) := by
      simp [Fintype.card_prod, hR, hC]
    let Q : Finset (R × Fin k) → Prop := fun A ↦
      (Finset.univ.filter fun r : R ↦
        Odd (Finset.univ.filter fun a : Fin k ↦ (r, a) ∈ A).card).card = l
    have hev : {π : BipartiteSocketConfig R C k k | hammingNorm (π.parityCheckMatrix *ᵥ u) = l} =
        (BipartiteSocketConfig.equivEquiv R C k k) ⁻¹'
          {e : (R × Fin k) ≃ (C × Fin k) | Q (Finset.univ.filter fun x ↦ e x ∈ B)} := by
      ext π; rw [eq_socketIndicatorVec_support u]
      simp only [Set.mem_ofPred, Set.mem_preimage, BipartiteSocketConfig.equivEquiv_apply, Q, B]
      have hset : (Finset.univ.filter fun i : R ↦
          (π.parityCheckMatrix *ᵥ socketIndicatorVec U) i ≠ 0) =
          Finset.univ.filter fun r : R ↦
            Odd (Finset.univ.filter fun a : Fin k ↦
              (r, a) ∈ Finset.univ.filter fun x ↦ π.toEquiv x ∈ U ×ˢ Finset.univ).card := by
        ext r
        rcases zmod_two_eq_zero_or_one ((π.parityCheckMatrix *ᵥ socketIndicatorVec U) r) with
          h0 | h1
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, h0, not_true_eq_false,
            false_iff, Nat.not_odd_iff_even]
          simpa using (π.mulVec_socketIndicatorVec_eq_zero_iff U r).mp h0
        · have hne : (1 : ZMod 2) ≠ 0 := by decide
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, h1, hne,
            not_false_eq_true, true_iff]
          simpa using (π.mulVec_socketIndicatorVec_eq_one_iff U r).mp h1
      unfold hammingNorm; rw [hset]
    rw [hev, socketUniformProb_preimage_equiv,
      socketUniformProb_equiv_preimage_finset hcard hBcard, socketTransitionKernel_of_le hl]
    have hpart :
        ((Finset.powersetCard (k * s) (Finset.univ : Finset (R × Fin k))).filter Q).card =
        ∑ L ∈ Finset.powersetCard l (Finset.univ : Finset R),
          ((Finset.powersetCard (k * s) (Finset.univ : Finset (R × Fin k))).filter fun A ↦
            ∀ r : R, (if r ∈ L then Odd (Finset.univ.filter fun a : Fin k ↦ (r, a) ∈ A).card
              else Even (Finset.univ.filter fun a : Fin k ↦ (r, a) ∈ A).card)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext A
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Q]
        refine ⟨fun ⟨hA, hL⟩ ↦ ⟨Finset.univ.filter fun r : R ↦
          Odd (Finset.univ.filter fun a : Fin k ↦ (r, a) ∈ A).card, hL, hA, fun r ↦ ?_⟩, ?_⟩
        · by_cases hr : Odd (Finset.univ.filter fun a : Fin k ↦ (r, a) ∈ A).card
          · simp [hr]
          · simp [hr, Nat.not_odd_iff_even.mp hr]
        · rintro ⟨L, rfl, hA, hA'⟩; refine ⟨hA, ?_⟩; congr 1; ext r; specialize hA' r
          by_cases hr : r ∈ L
          · simp [hr] at hA'; simp [hr, hA']
          · simp [hr] at hA'; simp [hr, Nat.not_odd_iff_even.mpr hA']
      · intro L₁ _ L₂ _ hne; refine Finset.disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
        ext r
        have h₁ := (Finset.mem_filter.mp hA₁).2 r
        have h₂ := (Finset.mem_filter.mp hA₂).2 r
        by_cases hr₁ : r ∈ L₁ <;> by_cases hr₂ : r ∈ L₂
        · simp [hr₁, hr₂]
        · simp only [hr₁, hr₂, ↓reduceIte] at h₁ h₂
          exact False.elim ((Nat.not_even_iff_odd.mpr h₁) h₂)
        · simp only [hr₁, hr₂, ↓reduceIte] at h₁ h₂
          exact False.elim ((Nat.not_even_iff_odd.mpr h₂) h₁)
        · simp [hr₁, hr₂]
    rw [hpart, Nat.cast_sum]
    have hLterm : ∀ L ∈ Finset.powersetCard l (Finset.univ : Finset R),
        (((Finset.powersetCard (k * s) (Finset.univ : Finset (R × Fin k))).filter fun A ↦
          ∀ r : R, (if r ∈ L then Odd (Finset.univ.filter fun a : Fin k ↦ (r, a) ∈ A).card
            else Even (Finset.univ.filter fun a : Fin k ↦ (r, a) ∈ A).card)).card : ℝ) =
        (oddCheckPoly k ^ l * evenCheckPoly k ^ (n - l)).coeff (k * s) := by
      intro L hL; have hLcard : L.card = l := (Finset.mem_powersetCard.mp hL).2
      rw [card_powersetCard_prod_filter_eq_coeff (R := R) k
        (fun r D ↦ if r ∈ L then Odd D.card else Even D.card)
        (fun r ↦ if r ∈ L then oddCheckPoly k else evenCheckPoly k)
        (fun r c ↦ by
          by_cases hr : r ∈ L
          · simpa [hr] using coeff_oddCheckPoly_eq_card_filter k c
          · simpa [hr] using coeff_evenCheckPoly_eq_card_filter k c) (k * s)]
      have hcompl : (Finset.univ.filter fun r : R ↦ r ∉ L).card = n - l := by
        rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (Finset.subset_univ L),
          Finset.card_univ, hR, hLcard]
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
        Finset.prod_const, hLcard, hcompl]
    rw [Finset.sum_congr rfl hLterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      hR, nsmul_eq_mul, hcard, Fintype.card_prod, Fintype.card_fin, hC, mul_comm n k]
  · rw [socketTransitionKernel_of_gt (Nat.lt_of_not_ge hl)]
    have hempty : {π : BipartiteSocketConfig R C k k |
        hammingNorm (π.parityCheckMatrix *ᵥ u) = l} = ∅ := by
      ext π; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      have := hR ▸ (hammingNorm_le_card_fintype (x := π.parityCheckMatrix *ᵥ u)); omega
    classical rw [hempty, socketUniformProb_def]; simp

end UniformAndEnumerators

/-! ### 3. Three-Pool Multivariate Parity Generating Polynomials and Enumerators -/

section ThreePool

/-- Three-variable even-parity column generating polynomial
`((1 + u)^{j₁}(1 + v)^{j₂}(1 + r)^{j₃} + (1 - u)^{j₁}(1 - v)^{j₂}(1 - r)^{j₃}) / 2`. -/
noncomputable def threePoolEvenGenPoly (j₁ j₂ j₃ : ℕ) : MvPolynomial (Fin 3) ℝ :=
  (((1 + MvPolynomial.X 0) ^ j₁ * (1 + MvPolynomial.X 1) ^ j₂ * (1 + MvPolynomial.X 2) ^ j₃) +
   ((1 - MvPolynomial.X 0) ^ j₁ * (1 - MvPolynomial.X 1) ^ j₂ * (1 - MvPolynomial.X 2) ^ j₃)) *
  MvPolynomial.C (1 / 2)

/-- Three-variable odd-parity column generating polynomial
`((1 + u)^{j₁}(1 + v)^{j₂}(1 + r)^{j₃} - (1 - u)^{j₁}(1 - v)^{j₂}(1 - r)^{j₃}) / 2`. -/
noncomputable def threePoolOddGenPoly (j₁ j₂ j₃ : ℕ) : MvPolynomial (Fin 3) ℝ :=
  (((1 + MvPolynomial.X 0) ^ j₁ * (1 + MvPolynomial.X 1) ^ j₂ * (1 + MvPolynomial.X 2) ^ j₃) -
   ((1 - MvPolynomial.X 0) ^ j₁ * (1 - MvPolynomial.X 1) ^ j₂ * (1 - MvPolynomial.X 2) ^ j₃)) *
  MvPolynomial.C (1 / 2)

theorem threePoolEvenGenPoly_def (j₁ j₂ j₃ : ℕ) :
    threePoolEvenGenPoly j₁ j₂ j₃ =
      (((1 + MvPolynomial.X 0) ^ j₁ * (1 + MvPolynomial.X 1) ^ j₂ * (1 + MvPolynomial.X 2) ^ j₃) +
       ((1 - MvPolynomial.X 0) ^ j₁ * (1 - MvPolynomial.X 1) ^ j₂ * (1 - MvPolynomial.X 2) ^ j₃)) *
      MvPolynomial.C (1 / 2) := by rfl

theorem threePoolOddGenPoly_def (j₁ j₂ j₃ : ℕ) :
    threePoolOddGenPoly j₁ j₂ j₃ =
      (((1 + MvPolynomial.X 0) ^ j₁ * (1 + MvPolynomial.X 1) ^ j₂ * (1 + MvPolynomial.X 2) ^ j₃) -
       ((1 - MvPolynomial.X 0) ^ j₁ * (1 - MvPolynomial.X 1) ^ j₂ * (1 - MvPolynomial.X 2) ^ j₃)) *
      MvPolynomial.C (1 / 2) := by rfl

@[simp]
theorem threePoolEvenGenPoly_eval (j₁ j₂ j₃ : ℕ) (s t r : ℝ) :
    MvPolynomial.eval ![s, t, r] (threePoolEvenGenPoly j₁ j₂ j₃) =
      ((1 + s) ^ j₁ * (1 + t) ^ j₂ * (1 + r) ^ j₃ +
       (1 - s) ^ j₁ * (1 - t) ^ j₂ * (1 - r) ^ j₃) / 2 := by
  simp [threePoolEvenGenPoly_def, div_eq_mul_inv]

/-- Multi-index `(M₁, M₂, M₃) : Fin 3 →₀ ℕ` for three-pool monomial extraction. -/
noncomputable def threePoolMonomial (M₁ M₂ M₃ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 M₁ + Finsupp.single 1 M₂ + Finsupp.single 2 M₃

theorem threePoolMonomial_def (M₁ M₂ M₃ : ℕ) :
    threePoolMonomial M₁ M₂ M₃ =
      Finsupp.single 0 M₁ + Finsupp.single 1 M₂ + Finsupp.single 2 M₃ := by rfl

@[simp]
theorem threePoolMonomial_zero (M₁ M₂ M₃ : ℕ) : threePoolMonomial M₁ M₂ M₃ 0 = M₁ := by
  simp [threePoolMonomial_def]

@[simp]
theorem threePoolMonomial_one (M₁ M₂ M₃ : ℕ) : threePoolMonomial M₁ M₂ M₃ 1 = M₂ := by
  simp [threePoolMonomial_def]

@[simp]
theorem threePoolMonomial_two (M₁ M₂ M₃ : ℕ) : threePoolMonomial M₁ M₂ M₃ 2 = M₃ := by
  simp [threePoolMonomial_def]

/-- Coefficient `[u^{M₁} v^{M₂} r^{M₃}] (threePoolEvenGenPoly j₁ j₂ j₃)^n`. -/
noncomputable def threePoolEvenCoeff (j₁ j₂ j₃ n M₁ M₂ M₃ : ℕ) : ℝ :=
  (threePoolEvenGenPoly j₁ j₂ j₃ ^ n).coeff (threePoolMonomial M₁ M₂ M₃)

/-- Coefficient `[u^{M₁} v^{M₂} r^{M₃}] (threePoolOddGenPoly j₁ j₂ j₃)^n`. -/
noncomputable def threePoolOddCoeff (j₁ j₂ j₃ n M₁ M₂ M₃ : ℕ) : ℝ :=
  (threePoolOddGenPoly j₁ j₂ j₃ ^ n).coeff (threePoolMonomial M₁ M₂ M₃)

theorem threePoolEvenCoeff_def (j₁ j₂ j₃ n M₁ M₂ M₃ : ℕ) :
    threePoolEvenCoeff j₁ j₂ j₃ n M₁ M₂ M₃ =
      (threePoolEvenGenPoly j₁ j₂ j₃ ^ n).coeff (threePoolMonomial M₁ M₂ M₃) := by rfl

theorem threePoolOddCoeff_def (j₁ j₂ j₃ n M₁ M₂ M₃ : ℕ) :
    threePoolOddCoeff j₁ j₂ j₃ n M₁ M₂ M₃ =
      (threePoolOddGenPoly j₁ j₂ j₃ ^ n).coeff (threePoolMonomial M₁ M₂ M₃) := by rfl

private lemma mvOne_add_sign_X_pow_eq_sum (a : ℝ) (i : Fin 3) (j : ℕ) :
    (1 + MvPolynomial.C a * MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ j =
      ∑ D : Finset (Fin j), MvPolynomial.monomial (Finsupp.single i D.card) (a ^ D.card) := by
  have hprod : (1 + MvPolynomial.C a * MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ j =
      ∏ _b : Fin j, ∑ s : Bool,
        if s then MvPolynomial.monomial (Finsupp.single i 1) a else 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
    simp [add_comm, MvPolynomial.X, MvPolynomial.C_mul_monomial]
  rw [hprod, Fintype.prod_sum]
  let eB : Finset (Fin j) ≃ (Fin j → Bool) :=
    ⟨fun D b ↦ decide (b ∈ D), fun f ↦ Finset.univ.filter (f · = true), fun D ↦ by ext b; simp,
      fun f ↦ by ext b; rcases Bool.dichotomy (f b) with h | h <;> simp [h]⟩
  rw [← eB.sum_comp]; refine Finset.sum_congr rfl fun D _ ↦ ?_
  have hind : ∀ S : Finset (Fin j),
      (∏ b ∈ S, if eB D b then MvPolynomial.monomial (Finsupp.single i 1) a else 1) =
        MvPolynomial.monomial (Finsupp.single i (S ∩ D).card) (a ^ (S ∩ D).card) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert b₀ S hb₀ ih =>
      rw [Finset.prod_insert hb₀, ih]; by_cases hbD : b₀ ∈ D
      · have hcard : (insert b₀ S ∩ D).card = (S ∩ D).card + 1 := by
          rw [Finset.insert_inter_of_mem hbD, Finset.card_insert_of_notMem (by simp [hb₀])]
        rw [show eB D b₀ = true from decide_eq_true hbD]
        simp only [↓reduceIte, hcard, Finsupp.single_add, add_comm (Finsupp.single i 1),
          pow_succ', MvPolynomial.monomial_mul_monomial]
      · rw [show eB D b₀ = false from decide_eq_false hbD,
          congrArg Finset.card (Finset.insert_inter_of_notMem hbD)]; simp
  simpa [Finset.univ_inter] using hind Finset.univ

private lemma mvThreePool_prod_eq_sum (a : ℝ) (j₁ j₂ j₃ : ℕ) :
    (1 + MvPolynomial.C a * MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ j₁ *
      (1 + MvPolynomial.C a * MvPolynomial.X 1) ^ j₂ *
      (1 + MvPolynomial.C a * MvPolynomial.X 2) ^ j₃ =
      ∑ d : Finset (Fin j₁) × Finset (Fin j₂) × Finset (Fin j₃),
        MvPolynomial.monomial (threePoolMonomial d.1.card d.2.1.card d.2.2.card)
          (a ^ (d.1.card + d.2.1.card + d.2.2.card)) := by
  rw [mul_assoc, mvOne_add_sign_X_pow_eq_sum a 0 j₁, mvOne_add_sign_X_pow_eq_sum a 1 j₂,
    mvOne_add_sign_X_pow_eq_sum a 2 j₃, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₃ _ ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
  congr 1
  · ext k; simp [threePoolMonomial_def, add_assoc]
  · rw [← pow_add, ← pow_add, add_assoc]

private lemma threePoolEvenGenPoly_eq_sum (j₁ j₂ j₃ : ℕ) :
    threePoolEvenGenPoly j₁ j₂ j₃ =
      ∑ d : Finset (Fin j₁) × Finset (Fin j₂) × Finset (Fin j₃),
        if Even (d.1.card + d.2.1.card + d.2.2.card) then
          MvPolynomial.monomial (threePoolMonomial d.1.card d.2.1.card d.2.2.card) 1 else 0 := by
  have hp : ∀ i : Fin 3, (1 + MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) =
      1 + MvPolynomial.C 1 * MvPolynomial.X i := fun _ ↦ by simp
  have hm : ∀ i : Fin 3, (1 - MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) =
      1 + MvPolynomial.C (-1) * MvPolynomial.X i := fun _ ↦ by simp [sub_eq_add_neg]
  rw [threePoolEvenGenPoly_def, hp 0, hp 1, hp 2, hm 0, hm 1, hm 2, mvThreePool_prod_eq_sum 1,
    mvThreePool_prod_eq_sum (-1), ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [one_pow, ← map_add (MvPolynomial.monomial _ : ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ),
    mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul_monomial]
  split_ifs with hev
  · rw [hev.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num

private lemma threePoolOddGenPoly_eq_sum (j₁ j₂ j₃ : ℕ) :
    threePoolOddGenPoly j₁ j₂ j₃ =
      ∑ d : Finset (Fin j₁) × Finset (Fin j₂) × Finset (Fin j₃),
        if Odd (d.1.card + d.2.1.card + d.2.2.card) then
          MvPolynomial.monomial (threePoolMonomial d.1.card d.2.1.card d.2.2.card) 1 else 0 := by
  have hp : ∀ i : Fin 3, (1 + MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) =
      1 + MvPolynomial.C 1 * MvPolynomial.X i := fun _ ↦ by simp
  have hm : ∀ i : Fin 3, (1 - MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) =
      1 + MvPolynomial.C (-1) * MvPolynomial.X i := fun _ ↦ by simp [sub_eq_add_neg]
  rw [threePoolOddGenPoly_def, hp 0, hp 1, hp 2, hm 0, hm 1, hm 2, mvThreePool_prod_eq_sum 1,
    mvThreePool_prod_eq_sum (-1), ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [one_pow, ← map_sub (MvPolynomial.monomial _ : ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ),
    mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul_monomial]
  split_ifs with hod
  · rw [hod.neg_one_pow]; norm_num
  · rw [(Nat.not_odd_iff_even.mp hod).neg_one_pow]; norm_num

private lemma mvCoeff_pow_nonneg {P : MvPolynomial (Fin 3) ℝ} (hP : ∀ m, 0 ≤ P.coeff m) :
    ∀ (n : ℕ) (m : Fin 3 →₀ ℕ), 0 ≤ (P ^ n).coeff m
  | 0, m => by rw [pow_zero, MvPolynomial.coeff_one]; split_ifs <;> positivity
  | n + 1, m => by
    rw [pow_succ, MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun kl _ ↦ mul_nonneg (mvCoeff_pow_nonneg hP n kl.1) (hP kl.2)

private lemma coeff_sum_monomial_nonneg {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → Fin 3 →₀ ℕ) (m : Fin 3 →₀ ℕ) :
    0 ≤ (∑ i : ι, if p i then MvPolynomial.monomial (f i) (1 : ℝ) else 0).coeff m := by
  rw [MvPolynomial.coeff_sum]; refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · rw [MvPolynomial.coeff_monomial]; split_ifs <;> positivity
  · simp

theorem threePoolEvenCoeff_nonneg (j₁ j₂ j₃ n M₁ M₂ M₃ : ℕ) :
    0 ≤ threePoolEvenCoeff j₁ j₂ j₃ n M₁ M₂ M₃ :=
  mvCoeff_pow_nonneg (fun m ↦ by
    rw [threePoolEvenGenPoly_eq_sum]; exact coeff_sum_monomial_nonneg _ _ m) n _

theorem threePoolOddCoeff_nonneg (j₁ j₂ j₃ n M₁ M₂ M₃ : ℕ) :
    0 ≤ threePoolOddCoeff j₁ j₂ j₃ n M₁ M₂ M₃ :=
  mvCoeff_pow_nonneg (fun m ↦ by
    rw [threePoolOddGenPoly_eq_sum]; exact coeff_sum_monomial_nonneg _ _ m) n _

private lemma mvCoeff_pow_coeff_eq_zero_of_mod_ne {P : MvPolynomial (Fin 3) ℝ} {b : ℕ} (hb : b < 2)
    (hP : ∀ m : Fin 3 →₀ ℕ, (m 0 + m 1 + m 2) % 2 ≠ b → P.coeff m = 0) :
    ∀ (n : ℕ) (m : Fin 3 →₀ ℕ), (m 0 + m 1 + m 2) % 2 ≠ (n * b) % 2 → (P ^ n).coeff m = 0
  | 0, m, hm => by
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs with h0
    · subst h0; simp at hm
    · rfl
  | n + 1, m, hm => by
    rw [pow_succ, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    have hdeg : m 0 + m 1 + m 2 = (x.1 0 + x.1 1 + x.1 2) + (x.2 0 + x.2 1 + x.2 2) := by
      rw [← hsum]; simp only [Finsupp.add_apply]; omega
    by_cases hx1 : (x.1 0 + x.1 1 + x.1 2) % 2 = (n * b) % 2
    · have hx2 : (x.2 0 + x.2 1 + x.2 2) % 2 ≠ b := by
        intro h2
        apply hm
        rw [hdeg, Nat.add_mod, hx1, h2, Nat.succ_mul, Nat.add_mod]
        simp [Nat.mod_eq_of_lt hb]
      rw [hP x.2 hx2, mul_zero]
    · rw [mvCoeff_pow_coeff_eq_zero_of_mod_ne hb hP n x.1 hx1, zero_mul]

/-- Parity vanishing for `threePoolEvenCoeff`: if `M₁ + M₂ + M₃` is odd, then
`threePoolEvenCoeff j₁ j₂ j₃ n M₁ M₂ M₃ = 0`. -/
theorem threePoolEvenCoeff_eq_zero_of_odd {j₁ j₂ j₃ n M₁ M₂ M₃ : ℕ}
    (h : Odd (M₁ + M₂ + M₃)) :
    threePoolEvenCoeff j₁ j₂ j₃ n M₁ M₂ M₃ = 0 := by
  have hP : ∀ m : Fin 3 →₀ ℕ, (m 0 + m 1 + m 2) % 2 ≠ 0 →
      (threePoolEvenGenPoly j₁ j₂ j₃).coeff m = 0 := by
    intro m hm
    rw [threePoolEvenGenPoly_eq_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs with hev
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with hmeq
      · subst hmeq
        simp only [threePoolMonomial_zero, threePoolMonomial_one, threePoolMonomial_two] at hm
        exact absurd (Nat.even_iff.mp hev) hm
      · rfl
    · rfl
  have hmod : (threePoolMonomial M₁ M₂ M₃ 0 + threePoolMonomial M₁ M₂ M₃ 1 +
      threePoolMonomial M₁ M₂ M₃ 2) % 2 ≠ (n * 0) % 2 := by
    simp [Nat.odd_iff.mp h]
  exact mvCoeff_pow_coeff_eq_zero_of_mod_ne (by decide) hP n _ hmod

/-- Parity vanishing for `threePoolOddCoeff`: if `n % 2 ≠ (M₁ + M₂ + M₃) % 2`, then
`threePoolOddCoeff j₁ j₂ j₃ n M₁ M₂ M₃ = 0`. -/
theorem threePoolOddCoeff_eq_zero_of_parity_ne {j₁ j₂ j₃ n M₁ M₂ M₃ : ℕ}
    (h : n % 2 ≠ (M₁ + M₂ + M₃) % 2) :
    threePoolOddCoeff j₁ j₂ j₃ n M₁ M₂ M₃ = 0 := by
  have hP : ∀ m : Fin 3 →₀ ℕ, (m 0 + m 1 + m 2) % 2 ≠ 1 →
      (threePoolOddGenPoly j₁ j₂ j₃).coeff m = 0 := by
    intro m hm
    rw [threePoolOddGenPoly_eq_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs with hod
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with hmeq
      · subst hmeq
        simp only [threePoolMonomial_zero, threePoolMonomial_one, threePoolMonomial_two] at hm
        exact absurd (Nat.odd_iff.mp hod) hm
      · rfl
    · rfl
  have hmod : (threePoolMonomial M₁ M₂ M₃ 0 + threePoolMonomial M₁ M₂ M₃ 1 +
      threePoolMonomial M₁ M₂ M₃ 2) % 2 ≠ (n * 1) % 2 := by
    simpa using h.symm
  exact mvCoeff_pow_coeff_eq_zero_of_mod_ne (by decide) hP n _ hmod

private lemma mvCoeff_le_eval_div {P : MvPolynomial (Fin 3) ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    (M₁ M₂ M₃ : ℕ) {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    P.coeff (threePoolMonomial M₁ M₂ M₃) ≤
      MvPolynomial.eval ![s, t, r] P / (s ^ M₁ * t ^ M₂ * r ^ M₃) := by
  rw [le_div_iff₀ (by positivity), MvPolynomial.eval_eq]
  have hnonneg : ∀ d : Fin 3 →₀ ℕ, 0 ≤ P.coeff d * ∏ i ∈ d.support, (![s, t, r] i) ^ d i :=
    fun d ↦ mul_nonneg (hP d) (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (by fin_cases i <;> simp [hs.le, ht.le, hr.le]) _)
  set m₀ := threePoolMonomial M₁ M₂ M₃
  have hm₀_prod : (∏ i ∈ m₀.support, (![s, t, r] i) ^ m₀ i) = s ^ M₁ * t ^ M₂ * r ^ M₃ := by
    change m₀.prod (fun i e ↦ (![s, t, r] i) ^ e) = s ^ M₁ * t ^ M₂ * r ^ M₃
    rw [Finsupp.prod_of_support_subset m₀ (Finset.subset_univ _) _ (fun i _ ↦ pow_zero _),
      Fin.prod_univ_three]; simp [m₀, mul_assoc]
  by_cases hm₀ : m₀ ∈ P.support
  · rw [← hm₀_prod]
    exact Finset.single_le_sum (f := fun d ↦ P.coeff d * ∏ i ∈ d.support, (![s, t, r] i) ^ d i)
      (fun d _ ↦ hnonneg d) hm₀
  · rw [MvPolynomial.notMem_support_iff.mp hm₀, zero_mul]
    exact Finset.sum_nonneg fun d _ ↦ hnonneg d

/-- Saddle-point upper bound for `threePoolEvenCoeff` at any positive parameters `s, t, r > 0`. -/
theorem threePoolEvenCoeff_le_eval_div (j₁ j₂ j₃ n M₁ M₂ M₃ : ℕ)
    {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    threePoolEvenCoeff j₁ j₂ j₃ n M₁ M₂ M₃ ≤
      ((((1 + s) ^ j₁ * (1 + t) ^ j₂ * (1 + r) ^ j₃ +
         (1 - s) ^ j₁ * (1 - t) ^ j₂ * (1 - r) ^ j₃) / 2) ^ n) /
        (s ^ M₁ * t ^ M₂ * r ^ M₃) := by
  have h := mvCoeff_le_eval_div (P := threePoolEvenGenPoly j₁ j₂ j₃ ^ n)
    (mvCoeff_pow_nonneg (fun m ↦ by
      rw [threePoolEvenGenPoly_eq_sum]; exact coeff_sum_monomial_nonneg _ _ m) n)
    M₁ M₂ M₃ hs ht hr
  simpa [threePoolEvenCoeff_def, threePoolEvenGenPoly_def, div_eq_mul_inv] using h

/-- Saddle-point upper bound for `threePoolOddCoeff` at any positive parameters `s, t, r > 0`. -/
theorem threePoolOddCoeff_le_eval_div (j₁ j₂ j₃ n M₁ M₂ M₃ : ℕ)
    {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    threePoolOddCoeff j₁ j₂ j₃ n M₁ M₂ M₃ ≤
      ((((1 + s) ^ j₁ * (1 + t) ^ j₂ * (1 + r) ^ j₃ -
         (1 - s) ^ j₁ * (1 - t) ^ j₂ * (1 - r) ^ j₃) / 2) ^ n) /
        (s ^ M₁ * t ^ M₂ * r ^ M₃) := by
  have h := mvCoeff_le_eval_div (P := threePoolOddGenPoly j₁ j₂ j₃ ^ n)
    (mvCoeff_pow_nonneg (fun m ↦ by
      rw [threePoolOddGenPoly_eq_sum]; exact coeff_sum_monomial_nonneg _ _ m) n)
    M₁ M₂ M₃ hs ht hr
  simpa [threePoolOddCoeff_def, threePoolOddGenPoly_def, div_eq_mul_inv] using h

private def threePoolParFinset (C : Type*) [Fintype C] [DecidableEq C]
    (j₁ j₂ j₃ M₁ M₂ M₃ : ℕ) (par : ℕ → Prop) [DecidablePred par] :
    Finset (Finset (C × Fin j₁) × Finset (C × Fin j₂) × Finset (C × Fin j₃)) :=
  (Finset.powersetCard M₁ Finset.univ ×ˢ
    (Finset.powersetCard M₂ Finset.univ ×ˢ Finset.powersetCard M₃ Finset.univ)).filter fun A ↦
    ∀ c : C, par ((Finset.univ.filter fun b : Fin j₁ ↦ (c, b) ∈ A.1).card +
      (Finset.univ.filter fun b : Fin j₂ ↦ (c, b) ∈ A.2.1).card +
      (Finset.univ.filter fun b : Fin j₃ ↦ (c, b) ∈ A.2.2).card)

private lemma card_threePool_filter_eq_mvCoeff {C : Type*} [Fintype C] [DecidableEq C]
    (j₁ j₂ j₃ M₁ M₂ M₃ : ℕ) (par : ℕ → Prop) [DecidablePred par] (P : MvPolynomial (Fin 3) ℝ)
    (hP : P = ∑ d : Finset (Fin j₁) × Finset (Fin j₂) × Finset (Fin j₃),
      if par (d.1.card + d.2.1.card + d.2.2.card) then
        MvPolynomial.monomial (threePoolMonomial d.1.card d.2.1.card d.2.2.card) 1 else 0) :
    ((threePoolParFinset C j₁ j₂ j₃ M₁ M₂ M₃ par).card : ℝ) =
      (P ^ Fintype.card C).coeff (threePoolMonomial M₁ M₂ M₃) := by
  let T := Finset (Fin j₁) × Finset (Fin j₂) × Finset (Fin j₃)
  have hpow : P ^ Fintype.card C = ∏ _c : C, ∑ d : T,
      if par (d.1.card + d.2.1.card + d.2.2.card) then
        MvPolynomial.monomial (threePoolMonomial d.1.card d.2.1.card d.2.2.card) 1 else 0 := by
    rw [← hP, Finset.prod_const, Finset.card_univ]
  have hprod_mon : ∀ (s : Finset C) (f : C → Fin 3 →₀ ℕ),
      (∏ c ∈ s, MvPolynomial.monomial (f c) (1 : ℝ)) =
        MvPolynomial.monomial (∑ c ∈ s, f c) 1 := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | @insert c₀ s hc₀ ih =>
      rw [Finset.prod_insert hc₀, ih, MvPolynomial.monomial_mul_monomial, mul_one,
        Finset.sum_insert hc₀]
  have hsum3 : ∀ f₁ f₂ f₃ : C → ℕ, (∑ c : C, threePoolMonomial (f₁ c) (f₂ c) (f₃ c)) =
      threePoolMonomial (∑ c : C, f₁ c) (∑ c : C, f₂ c) (∑ c : C, f₃ c) := fun _ _ _ ↦ by
    ext i; fin_cases i <;> simp [threePoolMonomial_def]
  have hterm : ∀ D : C → T,
      (∏ c : C, if par ((D c).1.card + (D c).2.1.card + (D c).2.2.card) then
          MvPolynomial.monomial (threePoolMonomial (D c).1.card (D c).2.1.card (D c).2.2.card) 1
        else (0 : MvPolynomial (Fin 3) ℝ)) =
      if (∀ c : C, par ((D c).1.card + (D c).2.1.card + (D c).2.2.card)) then
        MvPolynomial.monomial (threePoolMonomial
          (∑ c : C, (D c).1.card) (∑ c : C, (D c).2.1.card) (∑ c : C, (D c).2.2.card)) 1
      else 0 := by
    intro D; split_ifs with h
    · rw [← hsum3, ← hprod_mon]
      exact Finset.prod_congr rfl fun c _ ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (h c) hc
    · push Not at h; rcases h with ⟨c₀, hc₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ c₀) (ite_eq_right_iff.mpr fun hc ↦ absurd hc hc₀)
  have hcoeff_ite : ∀ (p : Prop) [Decidable p] (m₀ : Fin 3 →₀ ℕ),
      (if p then MvPolynomial.monomial m₀ (1 : ℝ) else 0).coeff (threePoolMonomial M₁ M₂ M₃) =
        if p ∧ m₀ = threePoolMonomial M₁ M₂ M₃ then 1 else 0 := by
    intro p _ m₀; by_cases hp : p <;> simp [hp, MvPolynomial.coeff_monomial]
  rw [hpow, Fintype.prod_sum, MvPolynomial.coeff_sum]; simp_rw [hterm, hcoeff_ite]
  let e3 : (Finset (C × Fin j₁) × Finset (C × Fin j₂) × Finset (C × Fin j₃)) ≃ (C → T) :=
    ⟨fun A c ↦ (finsetProdSliceEquiv C (Fin j₁) A.1 c,
        finsetProdSliceEquiv C (Fin j₂) A.2.1 c, finsetProdSliceEquiv C (Fin j₃) A.2.2 c),
     fun D ↦ ((finsetProdSliceEquiv C (Fin j₁)).symm (fun c ↦ (D c).1),
        (finsetProdSliceEquiv C (Fin j₂)).symm (fun c ↦ (D c).2.1),
        (finsetProdSliceEquiv C (Fin j₃)).symm (fun c ↦ (D c).2.2)),
     fun ⟨_, _, _⟩ ↦ by simp, fun D ↦ by ext c b <;> simp⟩
  rw [← e3.sum_comp]
  have hmon_eq : ∀ a₁ a₂ a₃ : ℕ,
      threePoolMonomial a₁ a₂ a₃ = threePoolMonomial M₁ M₂ M₃ ↔ a₁ = M₁ ∧ a₂ = M₂ ∧ a₃ = M₃ :=
    fun _ _ _ ↦ ⟨fun h ↦ ⟨by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h,
      by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h,
      by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h⟩,
      by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp only [e3, Equiv.coe_fn_mk, card_finsetProdSliceEquiv, hmon_eq]
  have hfilt : (Finset.univ.filter fun A :
        Finset (C × Fin j₁) × Finset (C × Fin j₂) × Finset (C × Fin j₃) ↦
      (∀ c : C, par ((finsetProdSliceEquiv C (Fin j₁) A.1 c).card +
        (finsetProdSliceEquiv C (Fin j₂) A.2.1 c).card +
        (finsetProdSliceEquiv C (Fin j₃) A.2.2 c).card)) ∧
        A.1.card = M₁ ∧ A.2.1.card = M₂ ∧ A.2.2.card = M₃) =
      threePoolParFinset C j₁ j₂ j₃ M₁ M₂ M₃ par := by
    ext ⟨A₁, A₂, A₃⟩; simp [threePoolParFinset, finsetProdSliceEquiv, Finset.mem_powersetCard,
      and_comm]
  rw [← hfilt, ← Finset.sum_boole]

section ThreePoolProb

variable {R₁ R₂ R₃ C : Type*} {k₁ j₁ k₂ j₂ k₃ j₃ : ℕ}
  [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂]
  [Fintype R₃] [DecidableEq R₃] [Fintype C] [DecidableEq C]

private lemma socketUniformProb_threePool_parity_aux
    (hbal₁ : Fintype.card R₁ * k₁ = Fintype.card C * j₁)
    (hbal₂ : Fintype.card R₂ * k₂ = Fintype.card C * j₂)
    (hbal₃ : Fintype.card R₃ * k₃ = Fintype.card C * j₃)
    (S₁ : Finset R₁) (S₂ : Finset R₂) (S₃ : Finset R₃)
    (par : ℕ → Prop) [DecidablePred par] :
    socketUniformProb {π : BipartiteSocketConfig R₁ C k₁ j₁ ×
        BipartiteSocketConfig R₂ C k₂ j₂ × BipartiteSocketConfig R₃ C k₃ j₃ |
      ∀ c : C, par
        ((Finset.univ.filter fun b : Fin j₁ ↦ (π.1.toEquiv.symm (c, b)).1 ∈ S₁).card +
         (Finset.univ.filter fun b : Fin j₂ ↦ (π.2.1.toEquiv.symm (c, b)).1 ∈ S₂).card +
         (Finset.univ.filter fun b : Fin j₃ ↦ (π.2.2.toEquiv.symm (c, b)).1 ∈ S₃).card)} =
      ((threePoolParFinset C j₁ j₂ j₃
          (k₁ * S₁.card) (k₂ * S₂.card) (k₃ * S₃.card) par).card : ℝ) /
        (((Fintype.card C * j₁).choose (k₁ * S₁.card) : ℝ) *
         ((Fintype.card C * j₂).choose (k₂ * S₂.card) : ℝ) *
         ((Fintype.card C * j₃).choose (k₃ * S₃.card) : ℝ)) := by
  let eAll : (BipartiteSocketConfig R₁ C k₁ j₁ ×
      BipartiteSocketConfig R₂ C k₂ j₂ × BipartiteSocketConfig R₃ C k₃ j₃) ≃
      (((C × Fin j₁) ≃ (R₁ × Fin k₁)) × ((C × Fin j₂) ≃ (R₂ × Fin k₂)) ×
        ((C × Fin j₃) ≃ (R₃ × Fin k₃))) :=
    ⟨fun π ↦ (π.1.toEquiv.symm, π.2.1.toEquiv.symm, π.2.2.toEquiv.symm),
     fun e ↦ (⟨e.1.symm⟩, ⟨e.2.1.symm⟩, ⟨e.2.2.symm⟩),
     fun ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩ ↦ by simp, fun ⟨_, _, _⟩ ↦ by simp⟩
  let B₁ : Finset (R₁ × Fin k₁) := S₁ ×ˢ Finset.univ
  let B₂ : Finset (R₂ × Fin k₂) := S₂ ×ˢ Finset.univ
  let B₃ : Finset (R₃ × Fin k₃) := S₃ ×ˢ Finset.univ
  have hc₁ : Fintype.card (C × Fin j₁) = Fintype.card (R₁ × Fin k₁) := by
    simpa [Fintype.card_prod] using hbal₁.symm
  have hc₂ : Fintype.card (C × Fin j₂) = Fintype.card (R₂ × Fin k₂) := by
    simpa [Fintype.card_prod] using hbal₂.symm
  have hc₃ : Fintype.card (C × Fin j₃) = Fintype.card (R₃ × Fin k₃) := by
    simpa [Fintype.card_prod] using hbal₃.symm
  let Φ : Finset (C × Fin j₁) → Finset (C × Fin j₂) → Finset (C × Fin j₃) → ℝ :=
    fun A₁ A₂ A₃ ↦ if (∀ c : C, par ((Finset.univ.filter fun b : Fin j₁ ↦ (c, b) ∈ A₁).card +
      (Finset.univ.filter fun b : Fin j₂ ↦ (c, b) ∈ A₂).card +
      (Finset.univ.filter fun b : Fin j₃ ↦ (c, b) ∈ A₃).card)) then 1 else 0
  rw [socketUniformProb_eq_expect_indicator, ← socketUniformExpect_equiv eAll.symm]
  have hcongr : (fun e : ((C × Fin j₁) ≃ (R₁ × Fin k₁)) × ((C × Fin j₂) ≃ (R₂ × Fin k₂)) ×
        ((C × Fin j₃) ≃ (R₃ × Fin k₃)) ↦
      ({π : BipartiteSocketConfig R₁ C k₁ j₁ ×
          BipartiteSocketConfig R₂ C k₂ j₂ × BipartiteSocketConfig R₃ C k₃ j₃ |
        ∀ c : C, par
          ((Finset.univ.filter fun b : Fin j₁ ↦ (π.1.toEquiv.symm (c, b)).1 ∈ S₁).card +
           (Finset.univ.filter fun b : Fin j₂ ↦ (π.2.1.toEquiv.symm (c, b)).1 ∈ S₂).card +
           (Finset.univ.filter fun b : Fin j₃ ↦ (π.2.2.toEquiv.symm (c, b)).1 ∈ S₃).card)} :
        Set _).indicator (fun _ ↦ (1 : ℝ)) (eAll.symm e)) =
      fun e ↦ Φ (Finset.univ.filter fun x ↦ e.1 x ∈ B₁)
        (Finset.univ.filter fun x ↦ e.2.1 x ∈ B₂)
        (Finset.univ.filter fun x ↦ e.2.2 x ∈ B₃) := by
    ext ⟨e₁, e₂, e₃⟩; simp [Set.indicator_apply, eAll, Φ, B₁, B₂, B₃]
  have hexp : socketUniformExpect (fun e : ((C × Fin j₁) ≃ (R₁ × Fin k₁)) ×
        ((C × Fin j₂) ≃ (R₂ × Fin k₂)) × ((C × Fin j₃) ≃ (R₃ × Fin k₃)) ↦
        Φ (Finset.univ.filter fun x ↦ e.1 x ∈ B₁)
          (Finset.univ.filter fun x ↦ e.2.1 x ∈ B₂)
          (Finset.univ.filter fun x ↦ e.2.2 x ∈ B₃)) =
      socketUniformExpect (fun e₁ : (C × Fin j₁) ≃ (R₁ × Fin k₁) ↦
        socketUniformExpect (fun e₂ : (C × Fin j₂) ≃ (R₂ × Fin k₂) ↦
          socketUniformExpect (fun e₃ : (C × Fin j₃) ≃ (R₃ × Fin k₃) ↦
            Φ (Finset.univ.filter fun x ↦ e₁ x ∈ B₁)
              (Finset.univ.filter fun x ↦ e₂ x ∈ B₂)
              (Finset.univ.filter fun x ↦ e₃ x ∈ B₃)))) := by
    simp only [socketUniformExpect_def, Fintype.sum_prod_type, Finset.sum_div, div_div,
      Fintype.card_prod, Nat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcongr, hexp]
  have hstep1 : ∀ e₁ : (C × Fin j₁) ≃ (R₁ × Fin k₁),
      socketUniformExpect (fun e₂ : (C × Fin j₂) ≃ (R₂ × Fin k₂) ↦
        socketUniformExpect (fun e₃ : (C × Fin j₃) ≃ (R₃ × Fin k₃) ↦
          Φ (Finset.univ.filter fun x ↦ e₁ x ∈ B₁)
            (Finset.univ.filter fun x ↦ e₂ x ∈ B₂)
            (Finset.univ.filter fun x ↦ e₃ x ∈ B₃))) =
      (∑ A₂ ∈ Finset.powersetCard B₂.card Finset.univ,
        ∑ A₃ ∈ Finset.powersetCard B₃.card Finset.univ,
          Φ (Finset.univ.filter fun x ↦ e₁ x ∈ B₁) A₂ A₃) /
        ((Fintype.card (C × Fin j₂)).choose B₂.card : ℝ) /
        ((Fintype.card (C × Fin j₃)).choose B₃.card : ℝ) := by
    intro e₁
    have h3 : ∀ e₂ : (C × Fin j₂) ≃ (R₂ × Fin k₂),
        socketUniformExpect (fun e₃ : (C × Fin j₃) ≃ (R₃ × Fin k₃) ↦
          Φ (Finset.univ.filter fun x ↦ e₁ x ∈ B₁)
            (Finset.univ.filter fun x ↦ e₂ x ∈ B₂)
            (Finset.univ.filter fun x ↦ e₃ x ∈ B₃)) =
        (∑ A₃ ∈ Finset.powersetCard B₃.card Finset.univ,
          Φ (Finset.univ.filter fun x ↦ e₁ x ∈ B₁)
            (Finset.univ.filter fun x ↦ e₂ x ∈ B₂) A₃) /
          ((Fintype.card (C × Fin j₃)).choose B₃.card : ℝ) :=
      fun e₂ ↦ socketUniformExpect_equiv_preimage_finset hc₃ B₃ _
    simp_rw [h3, socketUniformExpect_div_const]
    rw [socketUniformExpect_equiv_preimage_finset hc₂ B₂
      (fun A₂ ↦ ∑ A₃ ∈ Finset.powersetCard B₃.card Finset.univ,
        Φ (Finset.univ.filter fun x ↦ e₁ x ∈ B₁) A₂ A₃)]
  simp_rw [hstep1, socketUniformExpect_div_const]
  rw [socketUniformExpect_equiv_preimage_finset hc₁ B₁
    (fun A₁ ↦ ∑ A₂ ∈ Finset.powersetCard B₂.card Finset.univ,
      ∑ A₃ ∈ Finset.powersetCard B₃.card Finset.univ, Φ A₁ A₂ A₃)]
  simp only [B₁, B₂, B₃, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    mul_comm _ k₁, mul_comm _ k₂, mul_comm _ k₃, Fintype.card_prod, div_div]
  congr 1
  unfold threePoolParFinset
  rw [← Finset.sum_boole, Finset.sum_product]
  refine Finset.sum_congr rfl fun A₁ _ ↦ ?_
  rw [Finset.sum_product]

/-- **Exact three-pool even column subset-parity enumerator**: probability over uniform
independent socket configurations `(π₁, π₂, π₃)` that
`H(π₁)ᵀ 1_{S₁} + H(π₂)ᵀ 1_{S₂} + H(π₃)ᵀ 1_{S₃} = 0`. -/
theorem socketUniformProb_threePool_add_eq_zero
    (hbal₁ : Fintype.card R₁ * k₁ = Fintype.card C * j₁)
    (hbal₂ : Fintype.card R₂ * k₂ = Fintype.card C * j₂)
    (hbal₃ : Fintype.card R₃ * k₃ = Fintype.card C * j₃)
    (S₁ : Finset R₁) (S₂ : Finset R₂) (S₃ : Finset R₃) :
    socketUniformProb {π : BipartiteSocketConfig R₁ C k₁ j₁ ×
        BipartiteSocketConfig R₂ C k₂ j₂ × BipartiteSocketConfig R₃ C k₃ j₃ |
      π.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ +
        π.2.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₂ +
        π.2.2.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₃ = 0} =
      threePoolEvenCoeff j₁ j₂ j₃ (Fintype.card C)
        (k₁ * S₁.card) (k₂ * S₂.card) (k₃ * S₃.card) /
        (((Fintype.card C * j₁).choose (k₁ * S₁.card) : ℝ) *
         ((Fintype.card C * j₂).choose (k₂ * S₂.card) : ℝ) *
         ((Fintype.card C * j₃).choose (k₃ * S₃.card) : ℝ)) := by
  have hev : {π : BipartiteSocketConfig R₁ C k₁ j₁ ×
        BipartiteSocketConfig R₂ C k₂ j₂ × BipartiteSocketConfig R₃ C k₃ j₃ |
      π.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ +
        π.2.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₂ +
        π.2.2.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₃ = 0} =
      {π | ∀ c : C, Even
        ((Finset.univ.filter fun b : Fin j₁ ↦ (π.1.toEquiv.symm (c, b)).1 ∈ S₁).card +
         (Finset.univ.filter fun b : Fin j₂ ↦ (π.2.1.toEquiv.symm (c, b)).1 ∈ S₂).card +
         (Finset.univ.filter fun b : Fin j₃ ↦ (π.2.2.toEquiv.symm (c, b)).1 ∈ S₃).card)} := by
    ext π; simp only [Set.mem_ofPred, funext_iff, Pi.add_apply, Pi.zero_apply,
      BipartiteSocketConfig.transpose_mulVec_socketIndicatorVec_apply, ← Nat.cast_add,
      natCast_zmod_two_eq_zero_iff]
  rw [hev, socketUniformProb_threePool_parity_aux hbal₁ hbal₂ hbal₃ S₁ S₂ S₃ Even,
    card_threePool_filter_eq_mvCoeff j₁ j₂ j₃ _ _ _ Even _ (threePoolEvenGenPoly_eq_sum j₁ j₂ j₃),
    threePoolEvenCoeff_def]

/-- **Exact three-pool odd-coset column subset-parity enumerator**: probability over uniform
independent socket configurations `(π₁, π₂, π₃)` that
`H(π₁)ᵀ 1_{S₁} + H(π₂)ᵀ 1_{S₂} + H(π₃)ᵀ 1_{S₃} = 1`. -/
theorem socketUniformProb_threePool_add_eq_ones
    (hbal₁ : Fintype.card R₁ * k₁ = Fintype.card C * j₁)
    (hbal₂ : Fintype.card R₂ * k₂ = Fintype.card C * j₂)
    (hbal₃ : Fintype.card R₃ * k₃ = Fintype.card C * j₃)
    (S₁ : Finset R₁) (S₂ : Finset R₂) (S₃ : Finset R₃) :
    socketUniformProb {π : BipartiteSocketConfig R₁ C k₁ j₁ ×
        BipartiteSocketConfig R₂ C k₂ j₂ × BipartiteSocketConfig R₃ C k₃ j₃ |
      π.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ +
        π.2.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₂ +
        π.2.2.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₃ = fun _ ↦ 1} =
      threePoolOddCoeff j₁ j₂ j₃ (Fintype.card C)
        (k₁ * S₁.card) (k₂ * S₂.card) (k₃ * S₃.card) /
        (((Fintype.card C * j₁).choose (k₁ * S₁.card) : ℝ) *
         ((Fintype.card C * j₂).choose (k₂ * S₂.card) : ℝ) *
         ((Fintype.card C * j₃).choose (k₃ * S₃.card) : ℝ)) := by
  have hev : {π : BipartiteSocketConfig R₁ C k₁ j₁ ×
        BipartiteSocketConfig R₂ C k₂ j₂ × BipartiteSocketConfig R₃ C k₃ j₃ |
      π.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ +
        π.2.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₂ +
        π.2.2.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₃ = fun _ ↦ 1} =
      {π | ∀ c : C, Odd
        ((Finset.univ.filter fun b : Fin j₁ ↦ (π.1.toEquiv.symm (c, b)).1 ∈ S₁).card +
         (Finset.univ.filter fun b : Fin j₂ ↦ (π.2.1.toEquiv.symm (c, b)).1 ∈ S₂).card +
         (Finset.univ.filter fun b : Fin j₃ ↦ (π.2.2.toEquiv.symm (c, b)).1 ∈ S₃).card)} := by
    ext π; simp only [Set.mem_ofPred, funext_iff, Pi.add_apply,
      BipartiteSocketConfig.transpose_mulVec_socketIndicatorVec_apply, ← Nat.cast_add,
      natCast_zmod_two_eq_one_iff]
  rw [hev, socketUniformProb_threePool_parity_aux hbal₁ hbal₂ hbal₃ S₁ S₂ S₃ Odd,
    card_threePool_filter_eq_mvCoeff j₁ j₂ j₃ _ _ _ Odd _ (threePoolOddGenPoly_eq_sum j₁ j₂ j₃),
    threePoolOddCoeff_def]

end ThreePoolProb

end ThreePool

/-! ### 4. Two-Point Clarkson Inequality and Concrete Witness -/

section ClarksonAndWitness

open MeasureTheory
open scoped ENNReal NNReal

/-- **Two-point Clarkson inequality** ([RU08, Lemma 3.27]): for every integer `k ≥ 2` and `t ≥ 0`,
`(1 + t)^k + |1 - t|^k ≤ 2 * (1 + t^{k / (k - 1)})^{k - 1}`. -/
theorem two_point_clarkson_ineq {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ k + |1 - t| ^ k ≤ 2 * (1 + t ^ ((k : ℝ) / ((k - 1 : ℕ) : ℝ))) ^ (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hexp : ((2 : ℕ) : ℝ) / ((2 - 1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_two, sq_abs]
    norm_num
    linarith [show (1 + t) ^ 2 + (1 - t) ^ 2 = 2 * (1 + t ^ 2) by ring]
  · let ν₁ : Measure (Fin 2) := Measure.count
    let ν₂ : Measure Unit := Measure.count
    let Tfun : SimpleFunc (Fin 2) ℂ → Fin 2 × Unit → ℂ :=
      fun g z ↦ g 0 + (-1 : ℂ) ^ z.1.1 * g 1
    have hTmeas : ∀ g : SimpleFunc (Fin 2) ℂ, AEStronglyMeasurable (Tfun g) (ν₁.prod ν₂) :=
      fun _ ↦ Measurable.of_discrete.aestronglyMeasurable
    let T : SimpleFunc (Fin 2) ℂ →ₗ[ℂ] (Fin 2 × Unit →ₘ[ν₁.prod ν₂] ℂ) :=
      { toFun := fun g ↦ AEEqFun.mk (Tfun g) (hTmeas g)
        map_add' := fun g₁ g₂ ↦ AEEqFun.ext (by
          filter_upwards [AEEqFun.coeFn_mk (Tfun (g₁ + g₂)) (hTmeas (g₁ + g₂)),
            AEEqFun.coeFn_add (AEEqFun.mk (Tfun g₁) (hTmeas g₁))
              (AEEqFun.mk (Tfun g₂) (hTmeas g₂)),
            AEEqFun.coeFn_mk (Tfun g₁) (hTmeas g₁),
            AEEqFun.coeFn_mk (Tfun g₂) (hTmeas g₂)] with z h1 h2 h3 h4
          rw [h2, Pi.add_apply, h1, h3, h4]
          dsimp only [Tfun]
          simp only [FunLike.coe_add, Pi.add_apply]
          ring)
        map_smul' := fun c g ↦ AEEqFun.ext (by
          filter_upwards [AEEqFun.coeFn_mk (Tfun (c • g)) (hTmeas (c • g)),
            AEEqFun.coeFn_smul c (AEEqFun.mk (Tfun g) (hTmeas g)),
            AEEqFun.coeFn_mk (Tfun g) (hTmeas g)] with z h1 h2 h3
          rw [RingHom.id_apply, h2, Pi.smul_apply, h1, h3]
          dsimp only [Tfun]
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          ring) }
    have hinner : ∀ c : ℂ, eLpNorm (fun _ : Unit ↦ c) 2 Measure.count = ‖c‖ₑ := by
      intro c
      rw [eLpNorm_count_eq_tsum (by norm_num) (by norm_num), tsum_fintype, Fintype.sum_unique]
      simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
      norm_num
    have hT_prod : ∀ (g : SimpleFunc (Fin 2) ℂ) (q : ℝ≥0∞),
        eProdLpNorm (T g) q 2 ν₁ ν₂ =
          eLpNorm (fun i : Fin 2 ↦ ‖g 0 + (-1 : ℂ) ^ i.1 * g 1‖ₑ) q Measure.count := by
      intro g q
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [eProdLpNorm_congr_ae (AEEqFun.coeFn_mk (Tfun g) (hTmeas g)), eProdLpNorm_def]
      congr 1; ext i
      exact hinner (g 0 + (-1 : ℂ) ^ i.1 * g 1)
    have h₀ : ∀ g : SimpleFunc (Fin 2) ℂ,
        eProdLpNorm (T g) ∞ 2 ν₁ ν₂ ≤ (1 : ℝ≥0) * eLpNorm g 1 ν₁ := by
      intro g
      rw [hT_prod, eLpNorm_count_top, eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
      simp only [ENNReal.coe_one, one_mul, eNorm_eq_self, ENNReal.toReal_one, div_one,
        ENNReal.rpow_one, tsum_fintype, Fin.sum_univ_two]
      refine iSup_le fun i ↦ ?_
      fin_cases i
      · simpa using eNorm_add_le (g 0) (g 1)
      · simpa [sub_eq_add_neg] using eNorm_sub_le (a := g 0) (b := g 1)
    have hpar : ∀ z w : ℂ,
        ‖z + w‖ₑ ^ (2 : ℝ) + ‖z - w‖ₑ ^ (2 : ℝ) =
          (2 : ℝ≥0∞) * (‖z‖ₑ ^ (2 : ℝ) + ‖w‖ₑ ^ (2 : ℝ)) := by
      intro z w
      have hr : ‖z + w‖ ^ (2 : ℝ) + ‖z - w‖ ^ (2 : ℝ) =
          2 * (‖z‖ ^ (2 : ℝ) + ‖w‖ ^ (2 : ℝ)) := by
        simp only [Real.rpow_two]
        have hns : Complex.normSq (z + w) + Complex.normSq (z - w) =
            2 * (Complex.normSq z + Complex.normSq w) := by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
            Complex.sub_im]
          ring
        simpa [Complex.normSq_eq_norm_sq] using hns
      simp only [← ofReal_norm]
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity), hr,
        ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num
    let M₁ : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩
    have h₁ : ∀ g : SimpleFunc (Fin 2) ℂ,
        eProdLpNorm (T g) 2 2 ν₁ ν₂ ≤ M₁ * eLpNorm g 2 ν₁ := by
      intro g
      rw [hT_prod, eLpNorm_count_eq_tsum (by norm_num) (by norm_num),
        eLpNorm_count_eq_tsum (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, eNorm_eq_self, tsum_fintype, Fin.sum_univ_two,
        Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, ← sub_eq_add_neg]
      rw [hpar, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      gcongr
      have hsqrt : (M₁ : ℝ≥0∞) = ENNReal.ofReal (2 ^ (1 / 2 : ℝ)) := by
        rw [← Real.sqrt_eq_rpow]
        exact ENNReal.ofReal_coe_nnreal.symm
      rw [hsqrt, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let θ : ℝ := 2 / (k : ℝ)
    have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_lt_one hk_pos).mpr ?_⟩
      exact_mod_cast hk3
    have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
    let p : ℝ≥0∞ := ENNReal.ofReal ((k : ℝ) / ((k - 1 : ℕ) : ℝ))
    let q : ℝ≥0∞ := (k : ℝ≥0∞)
    have hinv2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2eq, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), one_div]
    have hp : p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      have hinv1 : (1 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 1 := by simp
      have hdiv_pos : 0 < (k : ℝ) / ((k - 1 : ℕ) : ℝ) := div_pos hk_pos hkm1_pos
      dsimp only [p]
      rw [← ENNReal.ofReal_inv_of_pos hdiv_pos, hinv1, hinv2,
        ← ENNReal.ofReal_mul h1mθ, ← ENNReal.ofReal_mul hθ.1.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [θ]
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      field_simp
      ring
    have hq : q⁻¹ = ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      have hkeq : (q : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := (ENNReal.ofReal_natCast k).symm
      rw [ENNReal.inv_top, mul_zero, zero_add, hkeq,
        ← ENNReal.ofReal_inv_of_pos hk_pos, hinv2, ← ENNReal.ofReal_mul hθ.1.le]
      congr 1
      dsimp only [θ]
      field_simp
    have hr : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      rw [← add_mul, ← ENNReal.ofReal_add h1mθ hθ.1.le, sub_add_cancel, ENNReal.ofReal_one,
        one_mul]
    let f : SimpleFunc (Fin 2) ℂ :=
      (SimpleFunc.const (Fin 2) (1 : ℂ)).restrict {(0 : Fin 2)} +
        (SimpleFunc.const (Fin 2) (t : ℂ)).restrict {(1 : Fin 2)}
    have hf0 : f 0 = 1 := by simp [f, SimpleFunc.restrict_apply]
    have hf1 : f 1 = t := by simp [f, SimpleFunc.restrict_apply]
    have hinterp := eProdLpNorm_le_rpow_mul_rpow_mul_eLpNorm (μ := ν₁) (ν₁ := ν₁) (ν₂ := ν₂)
      (T := T) (p₀ := 1) (p₁ := 2) (p := p) (q₀ := ∞) (q₁ := 2) (q := q)
      (r₀ := 2) (r₁ := 2) (r := 2) le_top (by norm_num) (by norm_num) (by norm_num)
      hθ hp hq hr h₀ h₁ f
    have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqtop : q ≠ ∞ := ENNReal.natCast_ne_top k
    have hq_toReal : q.toReal = (k : ℝ) := ENNReal.toReal_natCast k
    have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hk_pos hkm1_pos)).ne'
    have hptop : p ≠ ∞ := ENNReal.ofReal_ne_top
    have hp_toReal : p.toReal = (k : ℝ) / ((k - 1 : ℕ) : ℝ) :=
      ENNReal.toReal_ofReal (div_pos hk_pos hkm1_pos).le
    have hLHS : eProdLpNorm (T f) q 2 ν₁ ν₂ =
        ENNReal.ofReal (((1 + t) ^ k + |1 - t| ^ k) ^ (1 / (k : ℝ))) := by
      rw [hT_prod, eLpNorm_count_eq_tsum hq0 hqtop]
      simp only [hq_toReal, eNorm_eq_self, tsum_fintype, Fin.sum_univ_two, Fin.val_zero,
        pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, ← sub_eq_add_neg, hf0, hf1]
      have hn1 : ‖(1 : ℂ) + (t : ℂ)‖ₑ = ENNReal.ofReal (1 + t) := by
        rw [← ofReal_norm, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hn2 : ‖(1 : ℂ) - (t : ℂ)‖ₑ = ENNReal.ofReal |1 - t| := by
        rw [← ofReal_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hn1, hn2, ENNReal.ofReal_rpow_of_nonneg (by positivity) hk_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hk_pos.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.rpow_natCast, Real.rpow_natCast]
    have hconst : (((1 : ℝ≥0) ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (2 ^ (1 / (k : ℝ))) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      simp only [NNReal.coe_mul, NNReal.coe_one, Real.one_rpow, one_mul, NNReal.coe_rpow]
      change (Real.sqrt 2) ^ θ = 2 ^ (1 / (k : ℝ))
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      dsimp only [θ]
      ring
    have hfp : eLpNorm f p ν₁ =
        ENNReal.ofReal ((1 + t ^ ((k : ℝ) / ((k - 1 : ℕ) : ℝ))) ^
          (((k - 1 : ℕ) : ℝ) / (k : ℝ))) := by
      rw [eLpNorm_count_eq_tsum hp0 hptop]
      simp only [hp_toReal, tsum_fintype, Fin.sum_univ_two, hf0, hf1, eNorm_one, ENNReal.one_rpow]
      have hnt : ‖(t : ℂ)‖ₑ = ENNReal.ofReal t := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ht]
      have h1_eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      have hpow_nonneg : 0 ≤ t ^ ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
        Real.rpow_nonneg ht _
      rw [hnt, ENNReal.ofReal_rpow_of_nonneg ht (div_pos hk_pos hkm1_pos).le, h1_eq,
        ← ENNReal.ofReal_add zero_le_one hpow_nonneg,
        ENNReal.ofReal_rpow_of_nonneg (add_nonneg zero_le_one hpow_nonneg) (by positivity)]
      congr 2
      field_simp
    rw [hLHS, hconst, hfp, ← ENNReal.ofReal_mul (by positivity)] at hinterp
    have hreal : ((1 + t) ^ k + |1 - t| ^ k) ^ (1 / (k : ℝ)) ≤
        2 ^ (1 / (k : ℝ)) *
          (1 + t ^ ((k : ℝ) / ((k - 1 : ℕ) : ℝ))) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hinterp
    have hpow := Real.rpow_le_rpow (by positivity) hreal hk_pos.le
    have hbase_nonneg : 0 ≤ 1 + t ^ ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
      add_nonneg zero_le_one (Real.rpow_nonneg ht _)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hk_pos.ne', Real.rpow_one, ← Real.rpow_mul hbase_nonneg,
      div_mul_cancel₀ _ hk_pos.ne', Real.rpow_natCast] at hpow
    exact hpow

/-- Two-point Clarkson inequality on `[0, 1]` without absolute values. -/
theorem add_pow_add_sub_pow_le_two_mul_one_add_rpow {k : ℕ} (hk : 2 ≤ k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ k + (1 - t) ^ k ≤ 2 * (1 + t ^ ((k : ℝ) / ((k - 1 : ℕ) : ℝ))) ^ (k - 1) := by
  have h := two_point_clarkson_ineq hk ht0
  rwa [abs_of_nonneg (sub_nonneg.mpr ht1)] at h

/-- Upper bound `(evenCheckPoly k).eval t ≤ (1 + t^{k/(k-1)})^{k-1}` on `t ∈ [0, 1]` for `k ≥ 2`.
-/
theorem eval_evenCheckPoly_le_one_add_rpow {k : ℕ} (hk : 2 ≤ k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (evenCheckPoly k).eval t ≤ (1 + t ^ ((k : ℝ) / ((k - 1 : ℕ) : ℝ))) ^ (k - 1) := by
  rw [eval_evenCheckPoly]
  linarith [add_pow_add_sub_pow_le_two_mul_one_add_rpow hk ht0 ht1]

/-- Concrete `(2, 2)`-regular bipartite socket enumerator witness on `Fin 2 × Fin 2` evaluating
`socketOuterAvgWeight` and `socketTransitionKernel` and matching the uniform syndrome-weight law.
-/
theorem exists_socketEnumerator_fin2_witness :
    socketOuterAvgWeight 2 2 2 2 1 = 2 / 3 ∧
    socketTransitionKernel 2 2 1 0 = 1 / 3 ∧
    socketTransitionKernel 2 2 1 1 = 0 ∧
    socketTransitionKernel 2 2 1 2 = 2 / 3 ∧
    ∃ u : Fin 2 → ZMod 2, hammingNorm u = 1 ∧
      socketUniformProb
        {π : BipartiteSocketConfig (Fin 2) (Fin 2) 2 2 |
          hammingNorm (π.parityCheckMatrix *ᵥ u) = 2} = 2 / 3 := by
  have h42 : (2 * 2).choose (2 * 1) = 6 := by decide
  have he2 : (evenCheckPoly 2 ^ 2).coeff 2 = 2 := by
    rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, coeff_evenCheckPoly]
    norm_num
  have hk0 : socketTransitionKernel 2 2 1 0 = 1 / 3 := by
    rw [socketTransitionKernel_of_le (by decide), h42]
    simpa [he2] using (by norm_num : (2 : ℝ) / 6 = 1 / 3)
  have hk1 : socketTransitionKernel 2 2 1 1 = 0 := by
    rw [socketTransitionKernel_of_le (by decide), pow_one, pow_one, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, coeff_oddCheckPoly, coeff_evenCheckPoly]
  have hk2 : socketTransitionKernel 2 2 1 2 = 2 / 3 := by
    rw [socketTransitionKernel_of_le (by decide), h42, pow_zero, mul_one, pow_two,
      Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, coeff_oddCheckPoly]
    norm_num
  have hw : socketOuterAvgWeight 2 2 2 2 1 = 2 / 3 := by
    rw [socketOuterAvgWeight_def, h42]
    simpa [he2] using (by norm_num : (2 : ℝ) * 2 / 6 = 2 / 3)
  refine ⟨hw, hk0, hk1, hk2, socketIndicatorVec ({0} : Finset (Fin 2)), ?_, ?_⟩
  · simp [hammingNorm_socketIndicatorVec]
  · rw [socketUniformProb_hammingNorm_mulVec_eq (s := 1) (Fintype.card_fin 2) (Fintype.card_fin 2)
      (by simp [hammingNorm_socketIndicatorVec]), hk2]

end ClarksonAndWitness

end InformationTheory
