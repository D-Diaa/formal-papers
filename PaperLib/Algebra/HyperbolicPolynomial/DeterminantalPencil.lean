module

public import PaperLib.Algebra.HyperbolicPolynomial.Extremal
public import PaperLib.Geometry.Convex.MixedVolume.MixedDiscriminant
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Set.Card

/-!
# Product and Hermitian Determinantal Polynomials

This module constructs the canonical matrix-indexed families of homogeneous H-stable polynomials:

* `Matrix.prodLinearPoly`: the product of row linear forms
  $\mathrm{Prod}_A(x) = \prod_{i \in \iota} \sum_{j \in \kappa} A_{i, j} x_j$, its permanent
  mixed-monomial identity, capacity bridge to `Matrix.capacity`, H-stability for nonnegative
  matrices without zero rows, doubly-stochastic specialization, and subset-degree / variable-degree
  row-support formulas.
* `Matrix.detLinearPoly` and `Matrix.realDetLinearPoly`: the determinantal polynomial
  $\mathrm{Det}_{\mathbf{A}}(t) = \det(\sum_{k \in \kappa} t_k A_k)$ and its real-coefficient
  counterpart for Hermitian tuples, together with `Matrix.permanentalMixedDiscriminant`, its
  bridge to `Matrix.mixedDiscriminant` and `Matrix.permanent`, H-stability and coefficient
  nonnegativity for positive semidefinite tuples with positive definite sum, doubly-stochastic
  normalization when $\sum_i A_i = I$ and $\mathrm{tr}(A_i) = 1$, and the subset-degree rank
  identity $\mathrm{Rank}_{\mathrm{Det}_{\mathbf{A}}}(S) = \mathrm{rank}(\sum_{k \in S} A_k)$.

## Main declarations

* `Matrix.prodLinearPoly`
* `Matrix.coeff_ones_prodLinearPoly`
* `Matrix.homogCapacity_prodLinearPoly`
* `Matrix.isHStable_prodLinearPoly`
* `Matrix.isDoublyStochasticHomog_prodLinearPoly`
* `Matrix.subsetDegree_prodLinearPoly_eq`
* `Matrix.degreeOf_prodLinearPoly_eq`
* `Matrix.detLinearPoly`
* `Matrix.permanentalMixedDiscriminant`
* `Matrix.coeff_ones_detLinearPoly`
* `Matrix.permanentalMixedDiscriminant_eq_factorial_mul_mixedDiscriminant`
* `Matrix.permanentalMixedDiscriminant_diagonal`
* `Matrix.isHStable_detLinearPoly_of_posSemidef`
* `Matrix.realDetLinearPoly`
* `Matrix.map_realDetLinearPoly_of_isHermitian`
* `Matrix.hasNonnegHomogCoeffs_realDetLinearPoly`
* `Matrix.isDoublyStochasticHomog_realDetLinearPoly`
* `Matrix.subsetDegree_realDetLinearPoly_eq_rank`
-/

public section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Matrix

/-! ### 1. Product of row linear forms (`Matrix.prodLinearPoly`) -/

/-- Product of row linear forms associated to a matrix `A : Matrix ι κ R`:
`prodLinearPoly A = ∏ i : ι, ∑ j : κ, C (A i j) * X j`. -/
noncomputable def prodLinearPoly {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    (A : Matrix ι κ R) : MvPolynomial κ R :=
  ∏ i : ι, ∑ j : κ, MvPolynomial.C (A i j) * MvPolynomial.X j

/-- Unfolding identity for `Matrix.prodLinearPoly`. -/
theorem prodLinearPoly_def {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    (A : Matrix ι κ R) :
    prodLinearPoly A = ∏ i : ι, ∑ j : κ, MvPolynomial.C (A i j) * MvPolynomial.X j := by
  rfl

/-- Evaluating `prodLinearPoly A` at `x` gives the product of entries of `A *ᵥ x`. -/
@[simp]
theorem eval_prodLinearPoly {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    (A : Matrix ι κ R) (x : κ → R) :
    MvPolynomial.eval x (prodLinearPoly A) = ∏ i : ι, (A *ᵥ x) i := by
  simp [prodLinearPoly_def, Matrix.mulVec, dotProduct]

/-- Mapping coefficients of `prodLinearPoly A` along a ring homomorphism `φ` equals
`prodLinearPoly (A.map φ)`. -/
theorem map_prodLinearPoly {ι κ R S : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) (A : Matrix ι κ R) :
    (prodLinearPoly A).map φ = prodLinearPoly (A.map φ) := by
  simp [prodLinearPoly_def, map_prod, map_sum]

/-- `prodLinearPoly A` is homogeneous of degree `Fintype.card ι`. -/
theorem isHomogeneous_prodLinearPoly {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    (A : Matrix ι κ R) :
    (prodLinearPoly A).IsHomogeneous (Fintype.card ι) := by
  rw [prodLinearPoly_def]
  have hlin : ∀ i ∈ (Finset.univ : Finset ι),
      (∑ j : κ, MvPolynomial.C (A i j) * MvPolynomial.X j).IsHomogeneous 1 := by
    intro i _
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    simpa using (MvPolynomial.isHomogeneous_C (σ := κ) (A i j)).mul
      (MvPolynomial.isHomogeneous_X (R := R) j)
  simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset ι)
    (fun i ↦ ∑ j : κ, MvPolynomial.C (A i j) * MvPolynomial.X j) (fun _ ↦ 1) hlin

private lemma prodLinearPoly_eq_sum_pi {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι κ R) :
    prodLinearPoly A =
      ∑ g : ι → κ,
        MvPolynomial.monomial (∑ i : ι, Finsupp.single (g i) 1) (∏ i : ι, A i (g i)) := by
  classical
  rw [prodLinearPoly_def, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hterm : ∀ s : Finset ι,
      (∏ i ∈ s, (MvPolynomial.C (A i (g i)) * MvPolynomial.X (g i))) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (g i) 1) (∏ i ∈ s, A i (g i)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons, ih, MvPolynomial.X,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, add_comm]
  exact hterm Finset.univ

/-- If `A` has nonnegative entries, `prodLinearPoly A` is homogeneous of degree `Fintype.card ι`
with nonnegative coefficients. -/
theorem hasNonnegHomogCoeffs_prodLinearPoly {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    (prodLinearPoly A).HasNonnegHomogCoeffs (Fintype.card ι) := by
  classical
  rw [MvPolynomial.hasNonnegHomogCoeffs_def]
  refine ⟨isHomogeneous_prodLinearPoly A, fun s ↦ ?_⟩
  rw [prodLinearPoly_eq_sum_pi, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun g _ ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact Finset.prod_nonneg fun i _ ↦ hA i (g i)
  · exact le_rfl

/-- Homogeneous polynomial capacity of `prodLinearPoly A` equals `A.capacity`. -/
theorem homogCapacity_prodLinearPoly {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (prodLinearPoly A).homogCapacity = A.capacity := by
  rw [MvPolynomial.homogCapacity_def, Matrix.capacity_def]
  congr 1
  ext v
  simp [eval_prodLinearPoly]

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (j : β) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]

private lemma sum_single_eq_ones_iff_bijective {ι : Type*} [Fintype ι]
    (g : ι → ι) :
    (∑ i : ι, Finsupp.single (g i) (1 : ℕ)) =
      (Finsupp.equivFunOnFinite.symm fun _ : ι ↦ (1 : ℕ)) ↔ Function.Bijective g := by
  classical
  constructor
  · intro h
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun j ↦ ?_, rfl⟩
    have hj := congrArg (fun f : ι →₀ ℕ ↦ f j) h
    rw [finsupp_sum_apply, Finsupp.coe_equivFunOnFinite_symm] at hj
    simp only [Finsupp.single_apply] at hj
    by_contra hnot
    push Not at hnot
    have h0 : (∑ x : ι, if g x = j then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hnot x]
    omega
  · intro hbij
    ext j
    rw [finsupp_sum_apply, Finsupp.coe_equivFunOnFinite_symm]
    simp only [Finsupp.single_apply]
    obtain ⟨i₀, hi₀⟩ := hbij.2 j
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hne
      have hng : g i ≠ j := fun hgi ↦ hne (hbij.1 (hgi.trans hi₀.symm))
      simp [hng]
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- The multilinear `[∏_j x_j]` coefficient of `prodLinearPoly A` equals `A.permanent`. -/
theorem coeff_ones_prodLinearPoly {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) :
    (prodLinearPoly A).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) = A.permanent := by
  rw [prodLinearPoly_eq_sum_pi, MvPolynomial.coeff_sum, Matrix.permanent]
  simp_rw [MvPolynomial.coeff_monomial, sum_single_eq_ones_iff_bijective]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ ↦ ⇑σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, σ⁻¹.bijective⟩
  · intro σ₁ _ σ₂ _ h
    have hinv : σ₁⁻¹ = σ₂⁻¹ := Equiv.ext (congrFun h)
    exact inv_injective hinv
  · intro g hg
    rw [Finset.mem_filter] at hg
    let e : Equiv.Perm ι := Equiv.ofBijective g hg.2
    refine ⟨e⁻¹, Finset.mem_univ _, ?_⟩
    ext i; simp [e]
  · intro σ _
    simpa using Equiv.prod_comp σ fun i ↦ A i (σ⁻¹ i)

/-- If `A` has nonnegative entries and every row contains a strictly positive entry, then the
complexification of `prodLinearPoly A` is H-stable. -/
theorem isHStable_prodLinearPoly {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∃ j, 0 < A i j) :
    ((prodLinearPoly A).map (algebraMap ℝ ℂ)).IsHStable := by
  rw [MvPolynomial.isHStable_iff]
  intro z hz
  rw [map_prodLinearPoly, eval_prodLinearPoly, Finset.prod_ne_zero_iff]
  intro i _
  obtain ⟨j₀, hj₀⟩ := hrow i
  intro hzero
  have hre0 : ((A.map (algebraMap ℝ ℂ) *ᵥ z) i).re = 0 := by rw [hzero, Complex.zero_re]
  have hre_sum : ((A.map (algebraMap ℝ ℂ) *ᵥ z) i).re = ∑ j : κ, A i j * (z j).re := by
    simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  rw [hre_sum] at hre0
  have hpos_j₀ : 0 < A i j₀ * (z j₀).re := mul_pos hj₀ (hz j₀)
  have hle_sum : A i j₀ * (z j₀).re ≤ ∑ j : κ, A i j * (z j).re :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA i j) (hz j).le) (Finset.mem_univ j₀)
  linarith

/-- If `A ∈ doublyStochastic ℝ ι`, then `prodLinearPoly A` is doubly-stochastic homogeneous. -/
theorem isDoublyStochasticHomog_prodLinearPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) :
    (prodLinearPoly A).IsDoublyStochasticHomog := by
  rw [MvPolynomial.isDoublyStochasticHomog_def]
  refine ⟨hasNonnegHomogCoeffs_prodLinearPoly fun i j ↦ nonneg_of_mem_doublyStochastic hA,
    fun j₀ ↦ ?_⟩
  let L : ι → MvPolynomial ι ℝ := fun i ↦ ∑ j : ι, MvPolynomial.C (A i j) * MvPolynomial.X j
  have hL_ev1 : ∀ i : ι, MvPolynomial.eval (fun _ ↦ 1) (L i) = 1 := fun i ↦ by
    simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one]
    exact sum_row_of_mem_doublyStochastic hA i
  have hL_pd : ∀ i : ι, MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv j₀ (L i)) = A i j₀ :=
    fun i ↦ by
      simp only [L, map_sum, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X, Pi.single_apply, mul_zero]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
  have hprod_der : ∀ s : Finset ι,
      MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv j₀ (∏ i ∈ s, L i)) =
        ∑ i ∈ s, A i j₀ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      have hprod1 : MvPolynomial.eval (fun _ ↦ 1) (∏ i ∈ s, L i) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one fun i _ ↦ hL_ev1 i
      rw [Finset.prod_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
        map_mul, hL_ev1 a, hprod1, hL_pd a, ih, Finset.sum_cons]
      ring
  change MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv j₀ (∏ i ∈ Finset.univ, L i)) = 1
  rw [hprod_der Finset.univ]
  exact sum_col_of_mem_doublyStochastic hA j₀

/-- For a nonnegative matrix `A` with no zero rows and any column subset `S`, the `S`-degree of
`prodLinearPoly A` equals the number of rows `i` containing a nonzero entry in `S`. -/
theorem subsetDegree_prodLinearPoly_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∃ j, 0 < A i j) (S : Finset κ) :
    (prodLinearPoly A).subsetDegree S = {i : ι | ∃ j ∈ S, A i j ≠ 0}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  set I_S : Finset ι := Finset.univ.filter fun i : ι ↦ ∃ j ∈ S, A i j ≠ 0
  have hsum_single : ∀ g : ι → κ,
      (∑ j ∈ S, (∑ i : ι, Finsupp.single (g i) (1 : ℕ)) j) =
        (Finset.univ.filter fun i : ι ↦ g i ∈ S).card := fun g ↦ by
    simp_rw [finsupp_sum_apply, Finsupp.single_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ i : ι, (∑ j ∈ S, if g i = j then (1 : ℕ) else 0) = if g i ∈ S then 1 else 0 :=
      fun i ↦ by
        by_cases hgi : g i ∈ S
        · rw [Finset.sum_eq_single (g i)]
          · simp [hgi]
          · intro j _ hne; simp [hne.symm]
          · intro h; exact absurd hgi h
        · simp only [hgi, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : g i ≠ j := fun heq ↦ hgi (heq ▸ hj)
          simp [hne]
    simp_rw [hinner]
    rw [Finset.sum_boole, Nat.cast_id]
  apply le_antisymm
  · rw [MvPolynomial.subsetDegree_def, Finset.sup_le_iff]
    intro s hs
    have hne : (prodLinearPoly A).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [prodLinearPoly_eq_sum_pi, MvPolynomial.coeff_sum] at hne
    obtain ⟨g, _, hg_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_monomial] at hg_ne
    split_ifs at hg_ne with hsg
    · subst hsg
      rw [hsum_single g]
      refine Finset.card_le_card fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi ⊢
      have hai_ne : A i (g i) ≠ 0 := fun h0 ↦
        hg_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      exact ⟨Finset.mem_univ i, g i, hi.2, hai_ne⟩
    · exact absurd rfl hg_ne
  · let g : ι → κ := fun i ↦
      if hi : i ∈ I_S then
        Classical.choose ((Finset.mem_filter.mp hi).2)
      else
        Classical.choose (hrow i)
    have hg_pos : ∀ i : ι, 0 < A i (g i) := fun i ↦ by
      by_cases hi : i ∈ I_S
      · simp only [g, hi, ↓reduceDIte]
        have hspec := Classical.choose_spec ((Finset.mem_filter.mp hi).2)
        exact lt_of_le_of_ne (hA i _) hspec.2.symm
      · simp only [g, hi, ↓reduceDIte]
        exact Classical.choose_spec (hrow i)
    have hg_mem_iff : ∀ i : ι, g i ∈ S ↔ i ∈ I_S := fun i ↦ by
      by_cases hi : i ∈ I_S
      · simp only [g, hi, ↓reduceDIte, iff_true]
        exact (Classical.choose_spec ((Finset.mem_filter.mp hi).2)).1
      · simp only [hi, iff_false]
        intro hmem
        have hpos : A i (g i) ≠ 0 := (hg_pos i).ne'
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, g i, hmem, hpos⟩)
    set s₀ : κ →₀ ℕ := ∑ i : ι, Finsupp.single (g i) 1
    have hc_pos : 0 < (prodLinearPoly A).coeff s₀ := by
      rw [prodLinearPoly_eq_sum_pi, MvPolynomial.coeff_sum]
      refine lt_of_lt_of_le (b := (MvPolynomial.monomial s₀ (∏ i : ι, A i (g i))).coeff s₀)
        (by
          rw [MvPolynomial.coeff_monomial]; simp only [↓reduceIte]
          exact Finset.prod_pos fun i _ ↦ hg_pos i)
        ?_
      refine Finset.single_le_sum (f := fun g' : ι → κ ↦
          (MvPolynomial.monomial (∑ i : ι, Finsupp.single (g' i) 1)
            (∏ i : ι, A i (g' i))).coeff s₀)
        (fun g' _ ↦ ?_) (Finset.mem_univ g)
      rw [MvPolynomial.coeff_monomial]
      split_ifs
      · exact Finset.prod_nonneg fun i _ ↦ hA i (g' i)
      · exact le_rfl
    have hs₀_mem : s₀ ∈ (prodLinearPoly A).support :=
      MvPolynomial.mem_support_iff.mpr hc_pos.ne'
    have hcard_eq : (Finset.univ.filter fun i : ι ↦ g i ∈ S) = I_S := by
      ext i; simp [hg_mem_iff]
    rw [MvPolynomial.subsetDegree_def, ← hcard_eq, ← hsum_single g]
    exact Finset.le_sup (f := fun s : κ →₀ ℕ ↦ ∑ j ∈ S, s j) hs₀_mem

/-- For a nonnegative matrix `A` with no zero rows, the individual variable degree of `j` in
`prodLinearPoly A` equals the number of nonzero entries in column `j` of `A`. -/
theorem degreeOf_prodLinearPoly_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∃ j, 0 < A i j) (j : κ) :
    (prodLinearPoly A).degreeOf j = {i : ι | A i j ≠ 0}.ncard := by
  classical
  rw [← MvPolynomial.subsetDegree_singleton, subsetDegree_prodLinearPoly_eq hA hrow {j}]
  congr 1
  ext i
  simp

/-! ### 2. Determinantal pencil (`detLinearPoly`), mixed discriminant, and Hermitian rank formula -/

/-- Multivariate determinantal pencil $\det(\sum_{k \in \kappa} X_k A_k)$ associated to a tuple of
square matrices `A : κ → Matrix ι ι R`. -/
noncomputable def detLinearPoly {κ ι R : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : κ → Matrix ι ι R) : MvPolynomial κ R :=
  (Matrix.of fun r c : ι ↦ ∑ k : κ, MvPolynomial.C (A k r c) * MvPolynomial.X k).det

/-- Unfolding identity for `Matrix.detLinearPoly`. -/
theorem detLinearPoly_def {κ ι R : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : κ → Matrix ι ι R) :
    detLinearPoly A =
      (Matrix.of fun r c : ι ↦ ∑ k : κ, MvPolynomial.C (A k r c) * MvPolynomial.X k).det := by
  rfl

/-- Evaluating `detLinearPoly A` at `x` yields `(∑ k, x k • A k).det`. -/
@[simp]
theorem eval_detLinearPoly {κ ι R : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : κ → Matrix ι ι R) (x : κ → R) :
    MvPolynomial.eval x (detLinearPoly A) = (∑ k : κ, x k • A k).det := by
  rw [detLinearPoly_def, RingHom.map_det (MvPolynomial.eval x)]
  congr 1
  ext r c
  simp [RingHom.mapMatrix_apply, Matrix.sum_apply, mul_comm]

/-- Mapping coefficients of `detLinearPoly A` along `φ` equals
`detLinearPoly (fun k ↦ (A k).map φ)`. -/
theorem map_detLinearPoly {κ ι R S : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (φ : R →+* S) (A : κ → Matrix ι ι R) :
    (detLinearPoly A).map φ = detLinearPoly (fun k ↦ (A k).map φ) := by
  rw [detLinearPoly_def, detLinearPoly_def, RingHom.map_det (MvPolynomial.map φ)]
  congr 1
  ext r c
  simp [RingHom.mapMatrix_apply, map_sum]

/-- `detLinearPoly A` is homogeneous of degree `Fintype.card ι`. -/
theorem isHomogeneous_detLinearPoly {κ ι R : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : κ → Matrix ι ι R) :
    (detLinearPoly A).IsHomogeneous (Fintype.card ι) := by
  rw [detLinearPoly_def, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hprod : (∏ c : ι, ∑ k : κ, MvPolynomial.C (A k (σ c) c) * MvPolynomial.X k).IsHomogeneous
      (Fintype.card ι) := by
    have hlin : ∀ c ∈ (Finset.univ : Finset ι),
        (∑ k : κ, MvPolynomial.C (A k (σ c) c) * MvPolynomial.X k).IsHomogeneous 1 := by
      intro c _
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
      simpa using (MvPolynomial.isHomogeneous_C (σ := κ) (A k (σ c) c)).mul
        (MvPolynomial.isHomogeneous_X (R := R) k)
    simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset ι)
      (fun c ↦ ∑ k : κ, MvPolynomial.C (A k (σ c) c) * MvPolynomial.X k) (fun _ ↦ 1) hlin
  rw [Units.smul_def, zsmul_eq_mul]
  simpa using (MvPolynomial.isHomogeneous_C (σ := κ) (σ.sign : R)).mul hprod

/-- Unnormalized mixed discriminant $D(A) = \sum_{\tau \in S_\iota} \det(A_{\tau(c)}(r, c))$ equal
to `[∏_{i ∈ ι} X_i] det(∑_i X_i A_i)`. -/
def permanentalMixedDiscriminant {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : ι → Matrix ι ι R) : R :=
  ∑ τ : Equiv.Perm ι, (Matrix.of fun r c : ι ↦ A (τ c) r c).det

/-- Unfolding identity for `Matrix.permanentalMixedDiscriminant`. -/
theorem permanentalMixedDiscriminant_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : ι → Matrix ι ι R) :
    permanentalMixedDiscriminant A =
      ∑ τ : Equiv.Perm ι, (Matrix.of fun r c : ι ↦ A (τ c) r c).det := by
  rfl

/-- Double-permutation expansion of `Matrix.permanentalMixedDiscriminant`. -/
theorem permanentalMixedDiscriminant_eq_sum_perm {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : ι → Matrix ι ι R) :
    permanentalMixedDiscriminant A =
      ∑ τ : Equiv.Perm ι, ∑ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : R) * ∏ c : ι, A (τ c) (σ c) c := by
  simp [permanentalMixedDiscriminant_def, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]

/-- On `Fin m` over `ℝ`, `permanentalMixedDiscriminant A = m! * Matrix.mixedDiscriminant A`. -/
theorem permanentalMixedDiscriminant_eq_factorial_mul_mixedDiscriminant {m : ℕ}
    (A : Fin m → Matrix (Fin m) (Fin m) ℝ) :
    permanentalMixedDiscriminant A = (m.factorial : ℝ) * Matrix.mixedDiscriminant A := by
  rw [Matrix.mixedDiscriminant_eq_sum_perm, permanentalMixedDiscriminant_eq_sum_perm, ← mul_assoc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'), one_mul]

/-- For diagonal matrices `diag(M i ·)`, `permanentalMixedDiscriminant` reduces to `M.permanent`. -/
theorem permanentalMixedDiscriminant_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) :
    permanentalMixedDiscriminant (fun i ↦ Matrix.diagonal fun j ↦ M i j) = M.permanent := by
  rw [permanentalMixedDiscriminant_def, Matrix.permanent]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hdiag : (Matrix.of fun r c : ι ↦ Matrix.diagonal (fun j ↦ M (τ c) j) r c) =
      Matrix.diagonal fun c : ι ↦ M (τ c) c := by
    ext r c
    by_cases hrc : r = c <;> simp [hrc, Matrix.diagonal]
  rw [hdiag, Matrix.det_diagonal]

/-- The multilinear `[∏_i X_i]` coefficient of `detLinearPoly A` equals
`permanentalMixedDiscriminant A`. -/
theorem coeff_ones_detLinearPoly {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : ι → Matrix ι ι R) :
    (detLinearPoly A).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
      permanentalMixedDiscriminant A := by
  rw [detLinearPoly_def, Matrix.det_apply, MvPolynomial.coeff_sum,
    permanentalMixedDiscriminant_eq_sum_perm]
  simp only [Matrix.of_apply]
  have hinner : ∀ σ : Equiv.Perm ι,
      (σ.sign • ∏ c : ι, ∑ k : ι, MvPolynomial.C (A k (σ c) c) * MvPolynomial.X k).coeff
        (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
        ∑ τ : Equiv.Perm ι, (Equiv.Perm.sign σ : R) * ∏ c : ι, A (τ c) (σ c) c := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul]
    have hcast : ((σ.sign : ℤ) : MvPolynomial ι R) = MvPolynomial.C (σ.sign : R) := by simp
    rw [hcast, MvPolynomial.coeff_C_mul]
    have hprod_eq :
        (∏ c : ι, ∑ k : ι, MvPolynomial.C (A k (σ c) c) * MvPolynomial.X k) =
          prodLinearPoly (Matrix.of fun c k : ι ↦ A k (σ c) c) := rfl
    rw [hprod_eq, prodLinearPoly_eq_sum_pi, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial, sum_single_eq_ones_iff_bijective]
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun g hg ↦ Equiv.ofBijective g (Finset.mem_filter.mp hg).2)
      (fun _ _ ↦ Finset.mem_univ _) (fun g₁ hg₁ g₂ hg₂ h ↦ funext fun c ↦ Equiv.congr_fun h c)
      (fun τ _ ↦ ⟨⇑τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.bijective⟩,
        Equiv.ext fun _ ↦ rfl⟩)
      (fun g _ ↦ by simp)
  simp_rw [hinner]
  exact Finset.sum_comm

/-- If each `A k` is positive semidefinite and `∑ k, A k` is positive definite, then
`detLinearPoly A` is H-stable. -/
theorem isHStable_detLinearPoly_of_posSemidef {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {A : κ → Matrix ι ι ℂ} (hpsd : ∀ k, (A k).PosSemidef) (hsum : (∑ k : κ, A k).PosDef) :
    (detLinearPoly A).IsHStable := by
  rw [MvPolynomial.isHStable_iff]
  intro z hz
  rw [eval_detLinearPoly]
  by_cases hι : Nonempty ι
  · have hκ : Nonempty κ := by
      by_contra hκ_emp
      rw [not_nonempty_iff] at hκ_emp
      have h0 : (∑ k : κ, A k) = 0 := Finset.sum_eq_zero fun k _ ↦ isEmptyElim k
      rw [h0] at hsum
      let v₀ : ι → ℂ := fun _ ↦ 1
      have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary ι))
      have hpos := hsum.re_dotProduct_pos hv₀
      simp [v₀] at hpos
    intro hdet0
    obtain ⟨v, hv_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hre0 : RCLike.re (star v ⬝ᵥ ((∑ k : κ, z k • A k) *ᵥ v)) = 0 := by
      rw [hmul0, dotProduct_zero, map_zero]
    have hterm_im : ∀ k : κ, (star v ⬝ᵥ (A k *ᵥ v)).im = 0 := fun k ↦ by
      simpa using (RCLike.nonneg_iff.mp ((hpsd k).dotProduct_mulVec_nonneg v)).2
    have hre_expand : RCLike.re (star v ⬝ᵥ ((∑ k : κ, z k • A k) *ᵥ v)) =
        ∑ k : κ, (z k).re * (star v ⬝ᵥ (A k *ᵥ v)).re := by
      rw [Matrix.sum_mulVec, dotProduct_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      change ((z k) * (star v ⬝ᵥ (A k *ᵥ v))).re = _
      rw [Complex.mul_re, hterm_im k, mul_zero, sub_zero]
    rw [hre_expand] at hre0
    set m_re : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k : κ ↦ (z k).re
    have hm_pos : 0 < m_re := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hz k
    have hsum_pos : 0 < RCLike.re (star v ⬝ᵥ ((∑ k : κ, A k) *ᵥ v)) :=
      hsum.re_dotProduct_pos hv_ne
    have hsum_expand : RCLike.re (star v ⬝ᵥ ((∑ k : κ, A k) *ᵥ v)) =
        ∑ k : κ, (star v ⬝ᵥ (A k *ᵥ v)).re := by
      rw [Matrix.sum_mulVec, dotProduct_sum, map_sum]
      rfl
    have hge : m_re * (∑ k : κ, (star v ⬝ᵥ (A k *ᵥ v)).re) ≤
        ∑ k : κ, (z k).re * (star v ⬝ᵥ (A k *ᵥ v)).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k))
        ((hpsd k).re_dotProduct_nonneg v)
    have : 0 < m_re * ∑ k : κ, (star v ⬝ᵥ (A k *ᵥ v)).re := by
      rw [← hsum_expand]; exact mul_pos hm_pos hsum_pos
    linarith
  · rw [not_nonempty_iff] at hι
    simp

/-- Real-coefficient determinantal polynomial obtained by taking real parts of the coefficients of
`detLinearPoly A`. For Hermitian matrices `A k`, its complexification equals `detLinearPoly A`. -/
noncomputable def realDetLinearPoly {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℂ) : MvPolynomial κ ℝ :=
  ∑ s ∈ (detLinearPoly A).support, MvPolynomial.monomial s ((detLinearPoly A).coeff s).re

/-- Unfolding identity for `Matrix.realDetLinearPoly`. -/
theorem realDetLinearPoly_def {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℂ) :
    realDetLinearPoly A =
      ∑ s ∈ (detLinearPoly A).support, MvPolynomial.monomial s ((detLinearPoly A).coeff s).re := by
  rfl

/-- Every coefficient of `realDetLinearPoly A` is the real part of the corresponding coefficient of
`detLinearPoly A`. -/
@[simp]
theorem coeff_realDetLinearPoly {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℂ) (s : κ →₀ ℕ) :
    (realDetLinearPoly A).coeff s = ((detLinearPoly A).coeff s).re := by
  classical
  rw [realDetLinearPoly_def, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ (detLinearPoly A).support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hne; simp [hne]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hs, Complex.zero_re]
    intro t ht
    have hne : t ≠ s := fun hts ↦ hs (hts ▸ ht)
    simp [hne]

/-- When all matrices `A k` are Hermitian, `(realDetLinearPoly A).map (algebraMap ℝ ℂ)` equals
`detLinearPoly A`. -/
theorem map_realDetLinearPoly_of_isHermitian {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {A : κ → Matrix ι ι ℂ} (hA : ∀ k, (A k).IsHermitian) :
    (realDetLinearPoly A).map (algebraMap ℝ ℂ) = detLinearPoly A := by
  classical
  set p := detLinearPoly A
  set g : MvPolynomial κ ℝ := ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s).im
  have hg_coeff : ∀ s : κ →₀ ℕ, g.coeff s = (p.coeff s).im := fun s ↦ by
    dsimp [g]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
    by_cases hs : s ∈ p.support
    · rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hne; simp [hne]
      · intro h; exact absurd hs h
    · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hs, Complex.zero_im]
      intro t ht
      have hne : t ≠ s := fun hts ↦ hs (hts ▸ ht)
      simp [hne]
  have hg_ev : ∀ x : κ → ℝ, MvPolynomial.eval x g = 0 := fun x ↦ by
    have him_ev : MvPolynomial.eval x g = (MvPolynomial.eval (fun k ↦ (x k : ℂ)) p).im := by
      dsimp [g]; rw [map_sum, MvPolynomial.eval_eq, Complex.im_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [MvPolynomial.eval_monomial]
      have hprod_real : (∏ k ∈ s.support, (x k : ℂ) ^ s k) =
          ((∏ k ∈ s.support, x k ^ s k : ℝ) : ℂ) := by push_cast; rfl
      rw [Finsupp.prod, hprod_real, mul_comm (p.coeff s), Complex.im_ofReal_mul, mul_comm]
    rw [him_ev]
    dsimp [p]
    rw [eval_detLinearPoly]
    have hHerm : (∑ k : κ, (x k : ℂ) • A k).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hA k).eq]
    have hconj_det : star ((∑ k : κ, (x k : ℂ) • A k).det) = (∑ k : κ, (x k : ℂ) • A k).det := by
      rw [← Matrix.det_conjTranspose, hHerm.eq]
    exact Complex.conj_eq_iff_im.mp hconj_det
  have hg0 : g = 0 := MvPolynomial.eq_zero_of_eval_real_eq_zero hg_ev
  ext s
  rw [MvPolynomial.coeff_map, coeff_realDetLinearPoly]
  have him0 : (p.coeff s).im = 0 := by rw [← hg_coeff s, hg0]; simp
  exact Complex.ext rfl him0.symm

/-- Evaluating `realDetLinearPoly A` on `ℝ` for Hermitian `A k` gives `Re det(∑ k, x k • A k)`. -/
@[simp]
theorem eval_realDetLinearPoly_of_isHermitian {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] {A : κ → Matrix ι ι ℂ} (hA : ∀ k, (A k).IsHermitian) (x : κ → ℝ) :
    MvPolynomial.eval x (realDetLinearPoly A) = ((∑ k : κ, (x k : ℂ) • A k).det).re := by
  have hev : ∀ f : MvPolynomial κ ℝ,
      MvPolynomial.eval (fun k ↦ (x k : ℂ)) (f.map (algebraMap ℝ ℂ)) =
        (MvPolynomial.eval x f : ℂ) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X f₁ k h₁ => simp [h₁]
  have h1 := hev (realDetLinearPoly A)
  rw [map_realDetLinearPoly_of_isHermitian hA, eval_detLinearPoly] at h1
  exact (congrArg Complex.re h1).symm

/-- For Hermitian matrices `A i`, the imaginary part of `permanentalMixedDiscriminant A` is zero,
and the `[∏_i X_i]` coefficient of `realDetLinearPoly A` equals
`(permanentalMixedDiscriminant A).re`. -/
theorem permanentalMixedDiscriminant_eq_ofReal_coeff_ones {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Matrix ι ι ℂ} (hA : ∀ i, (A i).IsHermitian) :
    permanentalMixedDiscriminant A =
      ((realDetLinearPoly A).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) : ℂ) := by
  rw [← coeff_ones_detLinearPoly, ← map_realDetLinearPoly_of_isHermitian hA,
    MvPolynomial.coeff_map]
  rfl

/-- If each `A k` is positive semidefinite and `∑ k, A k` is positive definite, then
`realDetLinearPoly A` is homogeneous of degree `Fintype.card ι` with nonnegative coefficients. -/
theorem hasNonnegHomogCoeffs_realDetLinearPoly {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] {A : κ → Matrix ι ι ℂ}
    (hpsd : ∀ k, (A k).PosSemidef) (hsum : (∑ k : κ, A k).PosDef) :
    (realDetLinearPoly A).HasNonnegHomogCoeffs (Fintype.card ι) := by
  have hmap := map_realDetLinearPoly_of_isHermitian fun k ↦ (hpsd k).1
  have hhom : (realDetLinearPoly A).IsHomogeneous (Fintype.card ι) := by
    intro s hs
    have hsC : (detLinearPoly A).coeff s ≠ 0 := by
      rw [← hmap, MvPolynomial.coeff_map]
      exact Complex.ofReal_ne_zero.mpr hs
    exact isHomogeneous_detLinearPoly A hsC
  rw [MvPolynomial.hasNonnegHomogCoeffs_def]
  refine ⟨hhom, fun s ↦ ?_⟩
  have hstab : (detLinearPoly A).IsHStable := isHStable_detLinearPoly_of_posSemidef hpsd hsum
  obtain ⟨q, _, hq_eq, hq_nn⟩ :=
    (isHomogeneous_detLinearPoly A).coeff_div_eval_nonneg_of_isHStable hstab
      (x := fun _ : κ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
  have hdet_pos_C : (0 : ℂ) < (∑ k : κ, A k).det := hsum.det_pos
  rw [Complex.lt_def] at hdet_pos_C
  have hdet_re_pos : 0 < ((∑ k : κ, A k).det).re := by simpa using hdet_pos_C.1
  have hdet_im_zero : ((∑ k : κ, A k).det).im = 0 := by simpa using hdet_pos_C.2.symm
  have hdet_eq_re : (∑ k : κ, A k).det = (((∑ k : κ, A k).det).re : ℂ) :=
    Complex.ext rfl hdet_im_zero
  have hev1 : MvPolynomial.eval (fun _ : κ ↦ ((1 : ℝ) : ℂ)) (detLinearPoly A) =
      (((∑ k : κ, A k).det).re : ℂ) := by
    rw [eval_detLinearPoly]
    simpa using hdet_eq_re
  have hc := congrArg (fun f : MvPolynomial κ ℂ ↦ f.coeff s) hq_eq
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hev1, ← hmap, MvPolynomial.coeff_map] at hc
  have hreal_eq : (((∑ k : κ, A k).det).re)⁻¹ * (realDetLinearPoly A).coeff s = q.coeff s := by
    apply Complex.ofReal_injective
    push_cast
    simpa using hc
  have hmul_eq : (realDetLinearPoly A).coeff s = ((∑ k : κ, A k).det).re * q.coeff s := by
    rw [← hreal_eq, ← mul_assoc, mul_inv_cancel₀ hdet_re_pos.ne', one_mul]
  rw [hmul_eq]
  exact mul_nonneg hdet_re_pos.le (hq_nn s)

private lemma coeff_one_det_one_add_X_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) :
    ((1 + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C :
      Matrix ι ι (Polynomial ℂ)).det).coeff 1 = B.trace := by
  set M : Matrix ι ι (Polynomial ℂ) := 1 + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  have hterm : ∀ σ : Equiv.Perm ι,
      (σ.sign • ∏ c : ι, M (σ c) c).coeff 1 = if σ = 1 then B.trace else 0 := by
    intro σ
    by_cases hσ1 : σ = 1
    · subst hσ1
      simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, ↓reduceIte]
      have hdiag : ∀ c : ι, M c c = 1 + Polynomial.C (B c c) * Polynomial.X := fun c ↦ by
        simp only [M, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul]
        rw [mul_comm]
      simp_rw [hdiag]
      have hprod_c1 : ∀ s : Finset ι,
          ((∏ c ∈ s, (1 + Polynomial.C (B c c) * Polynomial.X)).coeff 0 = 1) ∧
            ((∏ c ∈ s, (1 + Polynomial.C (B c c) * Polynomial.X)).coeff 1 = ∑ c ∈ s, B c c) := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          rw [Finset.prod_empty, Finset.sum_empty]
          exact ⟨AddMonoidAlgebra.coeff_one_zero,
            by rw [← Polynomial.C_1, Polynomial.coeff_C_of_ne_zero one_ne_zero]⟩
        | cons a s has ih =>
          rw [Finset.prod_cons, Finset.sum_cons]
          constructor
          · rw [Polynomial.mul_coeff_zero, ih.1]; simp
          · rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_mul, ih.1, ih.2, mul_one, add_comm]
      exact (hprod_c1 Finset.univ).2
    · simp only [hσ1, ↓reduceIte]
      have hcast : ((σ.sign : ℤ) : Polynomial ℂ) = Polynomial.C (σ.sign : ℂ) := by simp
      rw [Units.smul_def, zsmul_eq_mul, hcast, Polynomial.coeff_C_mul]
      suffices h0 : (∏ c : ι, M (σ c) c).coeff 1 = 0 by rw [h0, mul_zero]
      have hex1 : ∃ c₁ : ι, σ c₁ ≠ c₁ := by
        by_contra hall; push Not at hall
        exact hσ1 (Equiv.ext hall)
      obtain ⟨c₁, hc₁⟩ := hex1
      have hc₂_ne : σ (σ c₁) ≠ σ c₁ := fun h ↦ hc₁ (σ.injective h)
      set c₂ : ι := σ c₁
      have hc12 : c₁ ≠ c₂ := hc₁.symm
      have hoff : ∀ c : ι, σ c ≠ c → Polynomial.X ∣ M (σ c) c := fun c hc ↦
        ⟨Polynomial.C (B (σ c) c), by
          simp only [M, Matrix.add_apply, Matrix.one_apply_ne hc, zero_add, Matrix.smul_apply,
            Matrix.map_apply, smul_eq_mul]⟩
      have hdvd2 : Polynomial.X ^ 2 ∣ ∏ c : ι, M (σ c) c := by
        rw [← Finset.insert_erase (Finset.mem_univ c₁),
          Finset.prod_insert (Finset.notMem_erase _ _)]
        have hc₂_mem : c₂ ∈ Finset.univ.erase c₁ :=
          Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ c₂⟩
        rw [← Finset.insert_erase hc₂_mem, Finset.prod_insert (Finset.notMem_erase _ _),
          ← mul_assoc]
        exact dvd_mul_of_dvd_left (by simpa [sq] using mul_dvd_mul (hoff c₁ hc₁) (hoff c₂ hc₂_ne)) _
      rcases hdvd2 with ⟨R, hR⟩
      rw [hR, sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
  simp_rw [hterm]
  simp

/-- If `A : ι → Matrix ι ι ℂ` consists of positive semidefinite matrices with `∑ i, A i = 1` and
`(A i).trace = 1` for all `i`, then `realDetLinearPoly A` is doubly-stochastic homogeneous. -/
theorem isDoublyStochasticHomog_realDetLinearPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Matrix ι ι ℂ} (hpsd : ∀ i, (A i).PosSemidef)
    (hsum1 : ∑ i : ι, A i = 1) (htr : ∀ i, (A i).trace = 1) :
    (realDetLinearPoly A).IsDoublyStochasticHomog := by
  have hpos1 : (∑ i : ι, A i).PosDef := hsum1.symm ▸ Matrix.PosDef.one
  have hHerm : ∀ i, (A i).IsHermitian := fun i ↦ (hpsd i).1
  rw [MvPolynomial.isDoublyStochasticHomog_def]
  refine ⟨hasNonnegHomogCoeffs_realDetLinearPoly hpsd hpos1, fun i₀ ↦ ?_⟩
  set q := realDetLinearPoly A
  set Q : Polynomial ℝ :=
    MvPolynomial.aeval (fun i ↦ Polynomial.C (1 : ℝ) +
      (if i = i₀ then (Polynomial.X : Polynomial ℝ) else 0)) q
  have hQ_der0 : Q.derivative.eval 0 = MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv i₀ q) :=
    by
      have hder_all : ∀ f : MvPolynomial ι ℝ,
          (MvPolynomial.aeval (fun i ↦ Polynomial.C (1 : ℝ) +
            (if i = i₀ then (Polynomial.X : Polynomial ℝ) else 0)) f).derivative =
            MvPolynomial.aeval (fun i ↦ Polynomial.C (1 : ℝ) +
              (if i = i₀ then (Polynomial.X : Polynomial ℝ) else 0))
              (MvPolynomial.pderiv i₀ f) := fun f ↦ by
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.derivative_add, h₁, h₂, map_add, map_add]
        | mul_X f₁ j hj =>
          let ψ : MvPolynomial ι ℝ →ₐ[ℝ] Polynomial ℝ :=
            MvPolynomial.aeval fun i : ι ↦ Polynomial.C (1 : ℝ) +
              if i = i₀ then (Polynomial.X : Polynomial ℝ) else 0
          change (ψ (f₁ * MvPolynomial.X j)).derivative =
            ψ (MvPolynomial.pderiv i₀ (f₁ * MvPolynomial.X j))
          rw [map_mul ψ, Polynomial.derivative_mul, hj, Derivation.leibniz, smul_eq_mul,
            smul_eq_mul, map_add ψ, map_mul ψ, map_mul ψ]
          dsimp [ψ]
          rw [MvPolynomial.aeval_X]
          by_cases hji : j = i₀
          · subst j
            simp only [↓reduceIte, MvPolynomial.pderiv_X_self, map_one, Polynomial.derivative_add,
              Polynomial.derivative_one, Polynomial.derivative_X]
            ring
          · simp only [hji, ↓reduceIte, add_zero, MvPolynomial.pderiv_X_of_ne hji, map_zero,
              Polynomial.derivative_C, mul_zero]
            ring
      have hev0_all : ∀ f : MvPolynomial ι ℝ,
          (MvPolynomial.aeval (fun i ↦ Polynomial.C (1 : ℝ) +
            (if i = i₀ then (Polynomial.X : Polynomial ℝ) else 0)) f).eval 0 =
            MvPolynomial.eval (fun _ ↦ 1) f := fun f ↦ by
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, h₁, h₂, map_add]
        | mul_X f₁ j hj =>
          rw [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hj, map_mul,
            MvPolynomial.eval_X]
          by_cases hji : j = i₀ <;> simp [hji]
      dsimp [Q]
      rw [hder_all q, hev0_all (MvPolynomial.pderiv i₀ q)]
  have hQ_c1_der : Q.derivative.eval 0 = Q.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero (p := Q.derivative), Polynomial.coeff_derivative]
    simp
  rw [← hQ_der0, hQ_c1_der]
  -- Map Q to Polynomial ℂ and identify it with det(1 + X • (A i₀).map C):
  have hQC_eq : Q.map (algebraMap ℝ ℂ) =
      (1 + (Polynomial.X : Polynomial ℂ) • (A i₀).map Polynomial.C :
        Matrix ι ι (Polynomial ℂ)).det := by
    dsimp [Q]
    have hmap_aeval : ∀ f : MvPolynomial ι ℝ,
        (MvPolynomial.aeval (fun i ↦ Polynomial.C (1 : ℝ) +
          (if i = i₀ then (Polynomial.X : Polynomial ℝ) else 0)) f).map (algebraMap ℝ ℂ) =
          MvPolynomial.aeval (fun i ↦ (1 : Polynomial ℂ) +
            (if i = i₀ then (Polynomial.X : Polynomial ℂ) else 0))
            (f.map (algebraMap ℝ ℂ)) := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.map_add, h₁, h₂, map_add, map_add]
      | mul_X f₁ j hj =>
        rw [map_mul, MvPolynomial.aeval_X, Polynomial.map_mul, hj, map_mul, map_mul,
          MvPolynomial.map_X, MvPolynomial.aeval_X]
        congr 1; by_cases hji : j = i₀ <;> simp [hji]
    rw [hmap_aeval q, show q.map (algebraMap ℝ ℂ) = detLinearPoly A from
      map_realDetLinearPoly_of_isHermitian hHerm, detLinearPoly_def]
    let φ : MvPolynomial ι ℂ →+* Polynomial ℂ :=
      (MvPolynomial.aeval fun i : ι ↦ (1 : Polynomial ℂ) +
        if i = i₀ then Polynomial.X else 0).toRingHom
    change φ (Matrix.of _).det = _
    rw [RingHom.map_det φ]
    congr 1; refine Matrix.ext fun r c ↦ ?_
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.aeval_C, Polynomial.algebraMap_eq, MvPolynomial.aeval_X, mul_add]
    rw [Finset.sum_add_distrib]
    have hsum_C : (∑ x : ι, Polynomial.C (A x r c) * 1) = (1 : Matrix ι ι (Polynomial ℂ)) r c := by
      simp_rw [mul_one, ← map_sum Polynomial.C]
      have hrc := congrArg (fun M : Matrix ι ι ℂ ↦ M r c) hsum1
      simp only [Matrix.sum_apply] at hrc
      rw [hrc]
      by_cases heq : r = c
      · subst heq; simp
      · simp [heq]
    have hsum_X : (∑ x : ι, Polynomial.C (A x r c) *
        (if x = i₀ then (Polynomial.X : Polynomial ℂ) else 0)) =
        ((Polynomial.X : Polynomial ℂ) • (A i₀).map Polynomial.C :
          Matrix ι ι (Polynomial ℂ)) r c := by
      rw [Finset.sum_eq_single i₀]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        change Polynomial.C (A i₀ r c) * Polynomial.X = Polynomial.X * Polynomial.C (A i₀ r c)
        rw [mul_comm]
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum_C, hsum_X]; rfl
  have hc1_C := congrArg (fun P : Polynomial ℂ ↦ P.coeff 1) hQC_eq
  rw [Polynomial.coeff_map, coeff_one_det_one_add_X_smul, htr i₀] at hc1_C
  exact Complex.ofReal_injective (by simpa using hc1_C)

/-- On a nonempty finite index set `ι`, if `A i` are positive semidefinite with `∑ i, A i = 1` and
`(A i).trace = 1`, then `(realDetLinearPoly A).homogCapacity = 1`. -/
theorem homogCapacity_realDetLinearPoly_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : ι → Matrix ι ι ℂ} (hpsd : ∀ i, (A i).PosSemidef)
    (hsum1 : ∑ i : ι, A i = 1) (htr : ∀ i, (A i).trace = 1) :
    (realDetLinearPoly A).homogCapacity = 1 :=
  (isDoublyStochasticHomog_realDetLinearPoly hpsd hsum1 htr).homogCapacity_eq_one

private lemma subsetDegree_eq_natDegree_aeval_ite {κ : Type*} [DecidableEq κ]
    {q : MvPolynomial κ ℝ} (hq_nn : ∀ s, 0 ≤ q.coeff s) (hq_ne : q ≠ 0) (S : Finset κ) :
    q.subsetDegree S =
      (MvPolynomial.aeval (fun k ↦ if k ∈ S then (Polynomial.X : Polynomial ℝ) else 1)
        q).natDegree := by
  set g : Polynomial ℝ :=
    MvPolynomial.aeval (fun k ↦ if k ∈ S then (Polynomial.X : Polynomial ℝ) else 1) q
  have hg_sum : g = ∑ s ∈ q.support, Polynomial.C (q.coeff s) * Polynomial.X ^ (∑ k ∈ S, s k) := by
    dsimp [g]; conv_lhs => rw [q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
    congr 1
    have hpow_ite : ∀ k : κ, (if k ∈ S then (Polynomial.X : Polynomial ℝ) else 1) ^ s k =
        Polynomial.X ^ (if k ∈ S then s k else 0) := fun k ↦ by
      by_cases hk : k ∈ S <;> simp [hk]
    simp_rw [hpow_ite]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    calc ∑ k ∈ s.support, (if k ∈ S then s k else 0)
        = ∑ k ∈ s.support ∩ S, s k := by
          rw [← Finset.sum_filter]; congr 1
      _ = ∑ k ∈ S, s k := by
          refine Finset.sum_subset Finset.inter_subset_right fun k hk hnot ↦ ?_
          rw [Finset.mem_inter, not_and] at hnot
          by_cases hks : k ∈ s.support
          · exact absurd hk (hnot hks)
          · exact Finsupp.notMem_support_iff.mp hks
  apply le_antisymm
  · have hsup_ne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq_ne
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := Finset.exists_mem_eq_sup q.support hsup_ne
      (fun s : κ →₀ ℕ ↦ ∑ k ∈ S, s k)
    rw [MvPolynomial.subsetDegree_def]
    change (q.support.sup fun s ↦ ∑ k ∈ S, s k) ≤ g.natDegree
    rw [hs₀_eq]
    set d := ∑ k ∈ S, s₀ k
    refine Polynomial.le_natDegree_of_ne_zero ?_
    have hc_pos : 0 < g.coeff d := by
      rw [hg_sum, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      have hs₀_pos : 0 < q.coeff s₀ :=
        lt_of_le_of_ne (hq_nn s₀) (MvPolynomial.mem_support_iff.mp hs₀_mem).symm
      refine lt_of_lt_of_le (b := if d = ∑ k ∈ S, s₀ k then q.coeff s₀ else 0)
        (by simp [d, hs₀_pos]) ?_
      exact Finset.single_le_sum (f := fun s : κ →₀ ℕ ↦ if d = ∑ k ∈ S, s k then q.coeff s else 0)
        (fun s _ ↦ by by_cases hd : d = ∑ k ∈ S, s k <;> simp [hd, hq_nn s]) hs₀_mem
    exact hc_pos.ne'
  · rw [hg_sum, MvPolynomial.subsetDegree_def]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
    dsimp only [Function.comp_apply]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Finset.le_sup (f := fun m : κ →₀ ℕ ↦ ∑ k ∈ S, m k) hs

private lemma row_deg_X_smul_diagonal_add_le {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) (B : Matrix ι ι ℂ) (j c : ι) :
    (((Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun i : ι ↦ Polynomial.C (lam i : ℂ)) +
      B.map Polynomial.C : Matrix ι ι (Polynomial ℂ)) j c).natDegree ≤
      if lam j ≠ 0 then 1 else 0 := by
  set M : Matrix ι ι (Polynomial ℂ) :=
    (Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun i : ι ↦ Polynomial.C (lam i : ℂ)) +
      B.map Polynomial.C
  by_cases hj : lam j ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
    by_cases hjc : j = c
    · subst hjc
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Matrix.map_apply, smul_eq_mul]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      rw [mul_comm]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · simp [M, Matrix.diagonal_apply_ne _ hjc]
  · push Not at hj
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hj))]
    by_cases hjc : j = c
    · subst hjc; simp [M, hj]
    · simp [M, Matrix.diagonal_apply_ne _ hjc]

private lemma natDegree_det_X_smul_diagonal_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (B : Matrix ι ι ℂ) :
    (((Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun j : ι ↦ Polynomial.C (lam j : ℂ)) +
      B.map Polynomial.C : Matrix ι ι (Polynomial ℂ)).det).natDegree ≤
      Fintype.card {j : ι // lam j ≠ 0} := by
  classical
  set M : Matrix ι ι (Polynomial ℂ) :=
    (Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun j : ι ↦ Polynomial.C (lam j : ℂ)) +
      B.map Polynomial.C
  have hsum_ind : (∑ j : ι, if lam j ≠ 0 then 1 else 0) = Fintype.card {j : ι // lam j ≠ 0} := by
    rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype]
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [Units.smul_def, zsmul_eq_mul]
  have hcast : ((σ.sign : ℤ) : Polynomial ℂ) = Polynomial.C (σ.sign : ℂ) := by simp
  rw [hcast]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc (∑ c : ι, (M (σ c) c).natDegree)
      ≤ ∑ c : ι, (if lam (σ c) ≠ 0 then 1 else 0) :=
        Finset.sum_le_sum fun c _ ↦ row_deg_X_smul_diagonal_add_le lam B (σ c) c
    _ = ∑ j : ι, (if lam j ≠ 0 then 1 else 0) :=
        Equiv.sum_comp σ fun j ↦ if lam j ≠ 0 then 1 else 0
    _ = Fintype.card {j : ι // lam j ≠ 0} := hsum_ind

private lemma coeff_prod_X_smul_diagonal_add_of_fix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (B : Matrix ι ι ℂ) (σ : Equiv.Perm ι)
    (hfix : ∀ u : {j : ι // lam j ≠ 0}, σ u.1 = u.1) :
    (∏ c : ι,
      ((Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun j : ι ↦ Polynomial.C (lam j : ℂ)) +
        B.map Polynomial.C : Matrix ι ι (Polynomial ℂ)) (σ c) c).coeff
      (Fintype.card {j : ι // lam j ≠ 0}) =
      (∏ u : {j : ι // lam j ≠ 0}, (lam u.1 : ℂ)) *
        ∏ z : {j : ι // lam j = 0}, B (σ z.1) z.1 := by
  set M : Matrix ι ι (Polynomial ℂ) :=
    (Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun j : ι ↦ Polynomial.C (lam j : ℂ)) +
      B.map Polynomial.C
  let NZ := {j : ι // lam j ≠ 0}
  let Z := {j : ι // lam j = 0}
  let eSplit : Z ⊕ NZ ≃ ι := Equiv.sumCompl (fun j : ι ↦ lam j = 0)
  have hrow_deg0 : ∀ (j : ι), lam j = 0 → ∀ c : ι, M j c = Polynomial.C (B j c) := fun j hj0 c ↦ by
    by_cases hjc : j = c
    · subst hjc; simp [M, hj0]
    · simp [M, Matrix.diagonal_apply_ne _ hjc]
  have hsplit : (∏ c : ι, M (σ c) c) =
      (∏ u : NZ, M (σ u.1) u.1) * (∏ z : Z, M (σ z.1) z.1) := by
    rw [← Equiv.prod_comp eSplit (fun c ↦ M (σ c) c), Fintype.prod_sum_type, mul_comm]
    rfl
  rw [hsplit]
  have hz_map : ∀ z : Z, lam (σ z.1) = 0 := fun z ↦ by
    by_contra hnz
    have hfix_z := hfix ⟨σ z.1, hnz⟩
    have heq : z.1 = σ z.1 := σ.injective (by simpa using hfix_z.symm)
    exact hnz (heq ▸ z.2)
  have hZ_const : (∏ z : Z, M (σ z.1) z.1) = Polynomial.C (∏ z : Z, B (σ z.1) z.1) := by
    rw [map_prod Polynomial.C]
    exact Finset.prod_congr rfl fun z _ ↦ hrow_deg0 (σ z.1) (hz_map z) z.1
  rw [hZ_const, mul_comm, Polynomial.coeff_C_mul]
  have hNZ_top : ∀ s : Finset NZ,
      ((∏ u ∈ s,
        (Polynomial.C (lam u.1 : ℂ) * Polynomial.X + Polynomial.C (B u.1 u.1))).natDegree
        ≤ s.card) ∧
      ((∏ u ∈ s, (Polynomial.C (lam u.1 : ℂ) * Polynomial.X + Polynomial.C (B u.1 u.1))).coeff
        s.card = ∏ u ∈ s, (lam u.1 : ℂ)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      have h1 : (Polynomial.C (lam a.1 : ℂ) * Polynomial.X +
          Polynomial.C (B a.1 a.1)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      refine ⟨?_, ?_⟩
      · rw [Finset.prod_cons, Finset.card_cons]
        exact Polynomial.natDegree_mul_le.trans (by omega)
      · rw [Finset.prod_cons, Finset.card_cons, Finset.prod_cons, add_mul,
          Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1),
          mul_zero, add_zero, ih.2]
  have hNZ_eq : (∏ u : NZ, M (σ u.1) u.1) =
      ∏ u : NZ, (Polynomial.C (lam u.1 : ℂ) * Polynomial.X + Polynomial.C (B u.1 u.1)) :=
    Finset.prod_congr rfl fun u _ ↦ by
      rw [hfix u]
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Matrix.map_apply, smul_eq_mul]
      rw [mul_comm]
  rw [hNZ_eq, ← Finset.card_univ, (hNZ_top Finset.univ).2, mul_comm]

private lemma coeff_prod_X_smul_diagonal_add_of_not_fix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (B : Matrix ι ι ℂ) (σ : Equiv.Perm ι)
    (hfix : ¬ ∀ u : {j : ι // lam j ≠ 0}, σ u.1 = u.1) :
    (∏ c : ι,
      ((Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun j : ι ↦ Polynomial.C (lam j : ℂ)) +
        B.map Polynomial.C : Matrix ι ι (Polynomial ℂ)) (σ c) c).coeff
      (Fintype.card {j : ι // lam j ≠ 0}) = 0 := by
  classical
  set M : Matrix ι ι (Polynomial ℂ) :=
    (Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun j : ι ↦ Polynomial.C (lam j : ℂ)) +
      B.map Polynomial.C
  push Not at hfix
  obtain ⟨u₀, hu₀⟩ := hfix
  have hsum_ind : (∑ j : ι, if lam j ≠ 0 then 1 else 0) = Fintype.card {j : ι // lam j ≠ 0} := by
    rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype]
  have hbound_fix : ∀ c : ι,
      (M (σ c) c).natDegree ≤ if lam c ≠ 0 ∧ σ c = c then 1 else 0 := fun c ↦ by
    by_cases hc : lam c ≠ 0 ∧ σ c = c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), hc.2]
      have hle := row_deg_X_smul_diagonal_add_le lam B c c
      rwa [ite_eq_left_of_eq_true _ _ (eq_true hc.1)] at hle
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      by_cases hsc : σ c = c
      · have hl0 : lam c = 0 := not_not.mp fun h ↦ hc ⟨h, hsc⟩
        simp [M, hsc, hl0]
      · simp [M, Matrix.diagonal_apply_ne _ hsc]
  have hdeg_lt : (∏ c : ι, M (σ c) c).natDegree < Fintype.card {j : ι // lam j ≠ 0} := by
    refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum fun c _ ↦ hbound_fix c) ?_
    refine lt_of_lt_of_eq (Finset.sum_lt_sum
      (g := fun c : ι ↦ if lam c ≠ 0 then 1 else 0)
      (fun c _ ↦ by by_cases h1 : lam c ≠ 0 <;> by_cases h2 : σ c = c <;> simp [h1, h2])
      ⟨u₀.1, Finset.mem_univ _, by simp [u₀.2, hu₀]⟩) hsum_ind
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt

private lemma coeff_det_X_smul_diagonal_add_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (B : Matrix ι ι ℂ) :
    (((Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun j : ι ↦ Polynomial.C (lam j : ℂ)) +
      B.map Polynomial.C : Matrix ι ι (Polynomial ℂ)).det).coeff
      (Fintype.card {j : ι // lam j ≠ 0}) =
      (∏ u : {j : ι // lam j ≠ 0}, (lam u.1 : ℂ)) *
        (B.submatrix (Subtype.val : {j : ι // lam j = 0} → ι) Subtype.val).det := by
  set M : Matrix ι ι (Polynomial ℂ) :=
    (Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun j : ι ↦ Polynomial.C (lam j : ℂ)) +
      B.map Polynomial.C
  let NZ := {j : ι // lam j ≠ 0}
  let Z := {j : ι // lam j = 0}
  set r : ℕ := Fintype.card NZ
  let eSplit : Z ⊕ NZ ≃ ι := Equiv.sumCompl (fun j : ι ↦ lam j = 0)
  let liftPerm : Equiv.Perm Z → Equiv.Perm ι := fun τ ↦
    eSplit.permCongr (Equiv.Perm.sumCongr τ (Equiv.refl NZ))
  have hlift_Z : ∀ (τ : Equiv.Perm Z) (z : Z), liftPerm τ z.1 = (τ z).1 := fun τ z ↦ by
    change eSplit ((Equiv.Perm.sumCongr τ (Equiv.refl NZ)) (eSplit.symm z.1)) = (τ z).1
    have hsymm : eSplit.symm z.1 = Sum.inl z := eSplit.injective (eSplit.apply_symm_apply z.1)
    rw [hsymm]; rfl
  have hlift_NZ : ∀ (τ : Equiv.Perm Z) (u : NZ), liftPerm τ u.1 = u.1 := fun τ u ↦ by
    change eSplit ((Equiv.Perm.sumCongr τ (Equiv.refl NZ)) (eSplit.symm u.1)) = u.1
    have hsymm : eSplit.symm u.1 = Sum.inr u := eSplit.injective (eSplit.apply_symm_apply u.1)
    rw [hsymm]; rfl
  have hlift_sign : ∀ τ : Equiv.Perm Z, (liftPerm τ).sign = τ.sign := fun τ ↦ by
    dsimp [liftPerm]
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one]
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  have hterm_s : ∀ σ : Equiv.Perm ι,
      (σ.sign • ∏ c : ι, M (σ c) c).coeff r =
        if ∀ u : NZ, σ u.1 = u.1 then
          (σ.sign : ℂ) * ((∏ u : NZ, (lam u.1 : ℂ)) * ∏ z : Z, B (σ z.1) z.1)
        else 0 := fun σ ↦ by
    rw [Units.smul_def, zsmul_eq_mul]
    have hcast : ((σ.sign : ℤ) : Polynomial ℂ) = Polynomial.C (σ.sign : ℂ) := by simp
    rw [hcast, Polynomial.coeff_C_mul]
    by_cases hfix : ∀ u : NZ, σ u.1 = u.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfix),
        coeff_prod_X_smul_diagonal_add_of_fix lam B σ hfix]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfix),
        coeff_prod_X_smul_diagonal_add_of_not_fix lam B σ hfix, mul_zero]
  simp_rw [hterm_s, ← Finset.sum_filter]
  rw [Matrix.det_apply, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun τ _ ↦ liftPerm τ) ?_ ?_ ?_ ?_
  · intro τ _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hlift_NZ τ⟩
  · intro τ₁ _ τ₂ _ h
    ext z
    have hz := congrFun (congrArg DFunLike.coe h) z.1
    rwa [hlift_Z τ₁ z, hlift_Z τ₂ z] at hz
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hz_mem : ∀ z : Z, lam (σ z.1) = 0 := fun z ↦ by
      by_contra hnz
      have h1 : σ z.1 = z.1 := σ.injective (hσ.2 ⟨σ z.1, hnz⟩)
      exact hnz (by rw [h1, z.2])
    have hz_inv_mem : ∀ z : Z, lam (σ⁻¹ z.1) = 0 := fun z ↦ by
      by_contra hnz
      have hfix : σ (σ⁻¹ z.1) = σ⁻¹ z.1 := hσ.2 ⟨σ⁻¹ z.1, hnz⟩
      have hinv_z : σ (σ⁻¹ z.1) = z.1 := by simp
      rw [hinv_z] at hfix
      exact hnz (by rw [← hfix, z.2])
    let τ : Equiv.Perm Z :=
      { toFun := fun z ↦ ⟨σ z.1, hz_mem z⟩
        invFun := fun z ↦ ⟨σ⁻¹ z.1, hz_inv_mem z⟩
        left_inv := fun z ↦ Subtype.ext (σ.symm_apply_apply z.1)
        right_inv := fun z ↦ Subtype.ext (σ.apply_symm_apply z.1) }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext c
    by_cases hc : lam c = 0
    · exact hlift_Z τ ⟨c, hc⟩
    · exact (hlift_NZ τ ⟨c, hc⟩).trans (hσ.2 ⟨c, hc⟩).symm
  · intro τ _
    rw [hlift_sign τ, Units.smul_def, zsmul_eq_mul]
    simp_rw [Matrix.submatrix_apply, hlift_Z τ]
    ring

private lemma natDegree_det_X_smul_diagonal_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (B : Matrix ι ι ℂ)
    (hpos : (Matrix.diagonal (Complex.ofReal ∘ lam) + B).PosDef) :
    (((Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun j : ι ↦ Polynomial.C (lam j : ℂ)) +
      B.map Polynomial.C : Matrix ι ι (Polynomial ℂ)).det).natDegree =
      Fintype.card {j : ι // lam j ≠ 0} := by
  let NZ := {j : ι // lam j ≠ 0}
  let Z := {j : ι // lam j = 0}
  have hprod_nz : (∏ u : NZ, (lam u.1 : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ ↦ Complex.ofReal_ne_zero.mpr u.2
  have hBZ_pos : (B.submatrix (Subtype.val : Z → ι) Subtype.val).PosDef := by
    have hsub := hpos.submatrix (Subtype.val_injective (p := fun j : ι ↦ lam j = 0))
    have hsub_eq : (Matrix.diagonal (Complex.ofReal ∘ lam) + B).submatrix
        (Subtype.val : Z → ι) (Subtype.val : Z → ι) =
        B.submatrix (Subtype.val : Z → ι) (Subtype.val : Z → ι) := by
      ext z₁ z₂
      by_cases hz : z₁ = z₂
      · subst hz; simp [z₁.2]
      · have hval_ne : z₁.1 ≠ z₂.1 := fun h ↦ hz (Subtype.ext h)
        simp [hval_ne]
    rwa [hsub_eq] at hsub
  have hdet_BZ_ne : (B.submatrix (Subtype.val : Z → ι) Subtype.val).det ≠ 0 :=
    hBZ_pos.det_pos.ne'
  have hc_ne :
      (((Polynomial.X : Polynomial ℂ) • Matrix.diagonal (fun j : ι ↦ Polynomial.C (lam j : ℂ)) +
        B.map Polynomial.C : Matrix ι ι (Polynomial ℂ)).det).coeff (Fintype.card NZ) ≠ 0 := by
    rw [coeff_det_X_smul_diagonal_add_eq]
    exact mul_ne_zero hprod_nz hdet_BZ_ne
  exact le_antisymm (natDegree_det_X_smul_diagonal_add_le lam B)
    (Polynomial.le_natDegree_of_ne_zero hc_ne)

/-- **Subset-degree rank identity**: for positive semidefinite matrices `A k` whose sum is positive
definite, the `S`-degree of `realDetLinearPoly A` equals `(∑ k ∈ S, A k).rank`. -/
theorem subsetDegree_realDetLinearPoly_eq_rank {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] {A : κ → Matrix ι ι ℂ}
    (hpsd : ∀ k, (A k).PosSemidef) (hsum : (∑ k : κ, A k).PosDef) (S : Finset κ) :
    (realDetLinearPoly A).subsetDegree S = (∑ k ∈ S, A k).rank := by
  classical
  have hHerm : ∀ k, (A k).IsHermitian := fun k ↦ (hpsd k).1
  have hnn := ((MvPolynomial.hasNonnegHomogCoeffs_def _ _).mp
    (hasNonnegHomogCoeffs_realDetLinearPoly hpsd hsum)).2
  have hne : realDetLinearPoly A ≠ 0 := by
    intro h0
    have hev1 := eval_realDetLinearPoly_of_isHermitian hHerm (fun _ ↦ 1)
    rw [h0, map_zero] at hev1
    have hpos : (0 : ℂ) < (∑ k : κ, A k).det := hsum.det_pos
    rw [Complex.lt_def] at hpos
    simp only [Complex.zero_re] at hpos
    simp only [Complex.ofReal_one, one_smul] at hev1
    linarith [hpos.1]
  rw [subsetDegree_eq_natDegree_aeval_ite hnn hne S]
  set g : Polynomial ℝ :=
    MvPolynomial.aeval (fun k ↦ if k ∈ S then (Polynomial.X : Polynomial ℝ) else 1)
      (realDetLinearPoly A)
  rw [← Polynomial.natDegree_map_eq_of_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective g]
  set P : Matrix ι ι ℂ := ∑ k ∈ S, A k
  set Q : Matrix ι ι ℂ := ∑ k ∈ Sᶜ, A k
  have hPQ : P + Q = ∑ k : κ, A k := Finset.sum_add_sum_compl S A
  have hP_psd : P.PosSemidef := Matrix.posSemidef_sum S fun k _ ↦ hpsd k
  have hP_herm : P.IsHermitian := hP_psd.1
  -- Identify g.map (algebraMap ℝ ℂ) with det(X • P.map C + Q.map C):
  have hgC : g.map (algebraMap ℝ ℂ) =
      ((Polynomial.X : Polynomial ℂ) • P.map Polynomial.C + Q.map Polynomial.C :
        Matrix ι ι (Polynomial ℂ)).det := by
    dsimp [g]
    have hmap_aeval : ∀ f : MvPolynomial κ ℝ,
        (MvPolynomial.aeval (fun k ↦ if k ∈ S then (Polynomial.X : Polynomial ℝ) else 1) f).map
          (algebraMap ℝ ℂ) =
          MvPolynomial.aeval (fun k ↦ if k ∈ S then (Polynomial.X : Polynomial ℂ) else 1)
            (f.map (algebraMap ℝ ℂ)) := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.map_add, h₁, h₂, map_add, map_add]
      | mul_X f₁ k hk =>
        rw [map_mul, MvPolynomial.aeval_X, Polynomial.map_mul, hk, map_mul, map_mul,
          MvPolynomial.map_X, MvPolynomial.aeval_X]
        congr 1; by_cases hks : k ∈ S <;> simp [hks]
    rw [hmap_aeval, map_realDetLinearPoly_of_isHermitian hHerm, detLinearPoly_def]
    let φ : MvPolynomial κ ℂ →+* Polynomial ℂ :=
      (MvPolynomial.aeval fun k : κ ↦ if k ∈ S then (Polynomial.X : Polynomial ℂ) else 1).toRingHom
    change φ (Matrix.of _).det = _
    rw [RingHom.map_det φ]
    congr 1; refine Matrix.ext fun r c ↦ ?_
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.aeval_C, Polynomial.algebraMap_eq, MvPolynomial.aeval_X]
    rw [← Finset.sum_add_sum_compl S
      (fun k : κ ↦ Polynomial.C (A k r c) * if k ∈ S then (Polynomial.X : Polynomial ℂ) else 1),
      Matrix.add_apply]
    refine congrArg₂ ((· + ·) : Polynomial ℂ → Polynomial ℂ → Polynomial ℂ) ?_ ?_
    · have hPA : P r c = ∑ k ∈ S, A k r c := Matrix.sum_apply r c S A
      rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hPA,
        map_sum Polynomial.C (fun k ↦ A k r c) S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk), mul_comm]
    · have hQA : Q r c = ∑ k ∈ Sᶜ, A k r c := Matrix.sum_apply r c Sᶜ A
      rw [Matrix.map_apply, hQA, map_sum Polynomial.C (fun k ↦ A k r c) Sᶜ]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnot : k ∉ S := Finset.mem_compl.mp hk
      simp [hnot]
  rw [hgC]
  -- Conjugate by eigenvectorUnitary of P:
  set U : Matrix ι ι ℂ := (hP_herm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_star_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hP_herm.eigenvectorUnitary
  have hdiag_P : Uᴴ * P * U = Matrix.diagonal (Complex.ofReal ∘ hP_herm.eigenvalues) := by
    have hspec := hP_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      Matrix.star_eq_conjTranspose] at hspec
    simpa [U, Matrix.mul_assoc] using hspec
  set B : Matrix ι ι ℂ := Uᴴ * Q * U
  have hdet_conj :
      ((Polynomial.X : Polynomial ℂ) • P.map Polynomial.C + Q.map Polynomial.C :
        Matrix ι ι (Polynomial ℂ)).det =
        ((Polynomial.X : Polynomial ℂ) •
          Matrix.diagonal (fun j : ι ↦ Polynomial.C (hP_herm.eigenvalues j : ℂ)) +
          B.map Polynomial.C : Matrix ι ι (Polynomial ℂ)).det := by
    have hmat_eq :
        Uᴴ.map Polynomial.C *
          ((Polynomial.X : Polynomial ℂ) • P.map Polynomial.C + Q.map Polynomial.C) *
            U.map Polynomial.C =
          (Polynomial.X : Polynomial ℂ) •
            Matrix.diagonal (fun j : ι ↦ Polynomial.C (hP_herm.eigenvalues j : ℂ)) +
            B.map Polynomial.C := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      · rw [← Matrix.map_mul, ← Matrix.map_mul, hdiag_P]
        ext r c; by_cases hrc : r = c <;> simp [hrc]
      · rw [← Matrix.map_mul, ← Matrix.map_mul]
    rw [← hmat_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      ← Matrix.map_mul, hU_star_mul, Matrix.map_one Polynomial.C (map_zero _) (map_one _),
      Matrix.det_one, one_mul]
  rw [hdet_conj]
  have hU_inj : Function.Injective U.mulVec := by
    intro v₁ v₂ hv
    have h1 := congrArg Uᴴ.mulVec hv
    simpa [Matrix.mulVec_mulVec, hU_star_mul] using h1
  have hpos_sum_U : (Matrix.diagonal (Complex.ofReal ∘ hP_herm.eigenvalues) + B).PosDef := by
    have heq_sum : Matrix.diagonal (Complex.ofReal ∘ hP_herm.eigenvalues) + B =
        Uᴴ * (P + Q) * U := by
      rw [← hdiag_P]; dsimp [B]; noncomm_ring
    rw [heq_sum, hPQ]
    exact hsum.conjTranspose_mul_mul_same hU_inj
  rw [natDegree_det_X_smul_diagonal_add hP_herm.eigenvalues B hpos_sum_U,
    hP_herm.rank_eq_card_non_zero_eigs]

end Matrix
