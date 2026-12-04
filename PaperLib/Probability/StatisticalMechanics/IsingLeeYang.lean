module

public import PaperLib.Analysis.Complex.GraceWalshSzego.AsanoProduct
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Complex-Field Ising Partition Functions, Asano Factorization, and the Lee–Yang Circle Theorem

This module complexifies the finite-volume Ising Hamiltonian and partition function from
`PaperLib.Probability.StatisticalMechanics.IsingModel`, defines the Lee–Yang graph polynomial
via `MvPolynomial.asanoGraphProd`, proves unit-disk and exterior zero-freeness together with the
unit-circle zero localization theorem, derives the exact Ising–Asano identity for symmetric
ferromagnetic couplings, proves complex-field Lee–Yang zero-freeness in the right and left
half-planes, and exhibits both two-site ferromagnetic and antiferromagnetic witness theorems.

## Main declarations
- `ProbabilityTheory.complexIsingHamiltonian`, `ProbabilityTheory.complexIsingHamiltonian_def`,
  `ProbabilityTheory.complexIsingHamiltonian_ofReal`, `ProbabilityTheory.complexIsingPartition`,
  `ProbabilityTheory.complexIsingPartition_def`, `ProbabilityTheory.complexIsingPartition_ofReal`.
- `ProbabilityTheory.leeYangEdgeFactor`, `ProbabilityTheory.leeYangEdgeFactor_def`,
  `ProbabilityTheory.eval_leeYangEdgeFactor`, `ProbabilityTheory.leeYangEdgeFactor_isMultiaffine`,
  `ProbabilityTheory.leeYangEdgeFactor_vars_subset`,
  `ProbabilityTheory.leeYangEdgeFactor_ne_zero_unitBall`.
- `ProbabilityTheory.leeYangGraphPoly`, `ProbabilityTheory.leeYangGraphPoly_def`,
  `ProbabilityTheory.leeYangGraphPoly_isMultiaffine`,
  `ProbabilityTheory.coeff_leeYangGraphPoly_unitVec`,
  `ProbabilityTheory.leeYangGraphPoly_ne_zero_ball`, `ProbabilityTheory.leeYangGraphPoly_eval_inv`,
  `ProbabilityTheory.leeYangGraphPoly_ne_zero_exterior`,
  `ProbabilityTheory.leeYang_unitCircle_zero`.
- `ProbabilityTheory.complexIsingPartition_eq_exp_mul_leeYangGraphPoly`,
  `ProbabilityTheory.complexIsingPartition_ne_zero_of_re_pos`,
  `ProbabilityTheory.complexIsingPartition_ne_zero_of_re_neg`,
  `ProbabilityTheory.re_eq_zero_of_complexIsingPartition_uniform_eq_zero`.
- `ProbabilityTheory.exists_leeYang_twoSite_witness`,
  `ProbabilityTheory.exists_antiferromagnetic_leeYang_violation`.
-/

public section

namespace ProbabilityTheory

open Finset MvPolynomial

section ComplexIsing

/-- Complex-field finite-volume Ising Hamiltonian
$H_{J, h}(\omega) = -\frac{1}{2}\sum_{i, j \in V} J_{i, j} s(\omega_i) s(\omega_j) -
\sum_{i \in V} h_i s(\omega_i)$ for real couplings $J$ and complex external fields
$h : V \to \mathbb{C}$. -/
@[expose] noncomputable def complexIsingHamiltonian {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (h : V → ℂ) (ω : V → Bool) : ℂ :=
  -(1 / 2 : ℂ) *
      (∑ i : V, ∑ j : V, (J i j : ℂ) * (isingSpin (ω i) : ℂ) * (isingSpin (ω j) : ℂ)) -
    ∑ i : V, h i * (isingSpin (ω i) : ℂ)

/-- Definitional unfolding of `complexIsingHamiltonian`. -/
theorem complexIsingHamiltonian_def {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (h : V → ℂ) (ω : V → Bool) :
    complexIsingHamiltonian J h ω =
      -(1 / 2 : ℂ) *
          (∑ i : V, ∑ j : V, (J i j : ℂ) * (isingSpin (ω i) : ℂ) * (isingSpin (ω j) : ℂ)) -
        ∑ i : V, h i * (isingSpin (ω i) : ℂ) := rfl

/-- On real external fields, `complexIsingHamiltonian` agrees with `isingHamiltonian` coerced
to `ℂ`. -/
theorem complexIsingHamiltonian_ofReal {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (h : V → ℝ) (ω : V → Bool) :
    complexIsingHamiltonian J (fun i ↦ (h i : ℂ)) ω = (isingHamiltonian J h ω : ℂ) := by
  rw [complexIsingHamiltonian_def, isingHamiltonian_def]
  push_cast
  rfl

/-- Complex-field finite-volume Ising partition function
$Z_V(\beta, J, h) = \sum_{\omega \in \{0, 1\}^V} \exp(-\beta H_{J, h}(\omega))$. -/
@[expose] noncomputable def complexIsingPartition {V : Type*} [Fintype V] (β : ℂ) (J : Matrix V V ℝ)
    (h : V → ℂ) : ℂ :=
  @Finset.sum (V → Bool) ℂ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    (fun ω ↦ Complex.exp (-β * complexIsingHamiltonian J h ω))

/-- Definitional unfolding of `complexIsingPartition`. -/
theorem complexIsingPartition_def {V : Type*} [Fintype V] (β : ℂ) (J : Matrix V V ℝ)
    (h : V → ℂ) :
    complexIsingPartition β J h =
      @Finset.sum (V → Bool) ℂ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        (fun ω ↦ Complex.exp (-β * complexIsingHamiltonian J h ω)) := rfl

/-- Bridge identity: for real inverse temperature $\beta \in \mathbb{R}$ and real external field
$h : V \to \mathbb{R}$, `complexIsingPartition` equals the real `isingPartition` coerced to `ℂ`. -/
@[simp] theorem complexIsingPartition_ofReal {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) :
    complexIsingPartition (β : ℂ) J (fun i ↦ (h i : ℂ)) = (isingPartition β J h : ℂ) := by
  rw [complexIsingPartition_def, isingPartition_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [isingBoltzmannWeight_def, complexIsingHamiltonian_ofReal, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_exp]

end ComplexIsing

section LeeYangGraphPolynomial

private lemma sum_single_one_apply' {V : Type*} [DecidableEq V] (S : Finset V) (j : V) :
    (∑ v ∈ S, Finsupp.single v (1 : ℕ)) j = if j ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

private lemma sum_single_one_inj' {V : Type*} :
    Function.Injective (fun S : Finset V ↦ ∑ v ∈ S, Finsupp.single v (1 : ℕ)) := by
  classical
  intro S₁ S₂ h
  ext j
  have hj := congrArg (fun f : V →₀ ℕ ↦ f j) h
  rw [sum_single_one_apply', sum_single_one_apply'] at hj
  by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp_all

private lemma prod_X_eq_monomial' {V R : Type*} [CommSemiring R] (S : Finset V) :
    (∏ v ∈ S, (X v : MvPolynomial V R)) = monomial (∑ v ∈ S, Finsupp.single v 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]

private lemma coeff_prod_X_sum_single' {V R : Type*} [DecidableEq V] [CommSemiring R]
    (S T : Finset V) :
    (∏ v ∈ S, (X v : MvPolynomial V R)).coeff (∑ v ∈ T, Finsupp.single v 1) =
      if S = T then 1 else 0 := by
  simp [prod_X_eq_monomial', coeff_monomial, sum_single_one_inj'.eq_iff]

/-- Lee–Yang edge factor
$P_e(z) = 1 + a_e \sum_{v \in e} z_v + \prod_{v \in e} z_v$ associated to an unordered vertex pair
`e : Sym2 V` with edge weight `a e : ℝ`. -/
@[expose] noncomputable def leeYangEdgeFactor {V : Type*} [DecidableEq V]
    (a : Sym2 V → ℝ) (e : Sym2 V) : MvPolynomial V ℂ :=
  1 + C (a e : ℂ) * (∑ v ∈ e.toFinset, X v) + ∏ v ∈ e.toFinset, X v

/-- Definitional unfolding of `leeYangEdgeFactor`. -/
theorem leeYangEdgeFactor_def {V : Type*} [DecidableEq V]
    (a : Sym2 V → ℝ) (e : Sym2 V) :
    leeYangEdgeFactor a e =
      1 + C (a e : ℂ) * (∑ v ∈ e.toFinset, X v) + ∏ v ∈ e.toFinset, X v := rfl

/-- Evaluation formula for `leeYangEdgeFactor`. -/
@[simp] theorem eval_leeYangEdgeFactor {V : Type*} [DecidableEq V]
    (a : Sym2 V → ℝ) (e : Sym2 V) (z : V → ℂ) :
    (leeYangEdgeFactor a e).eval z =
      1 + (a e : ℂ) * (∑ v ∈ e.toFinset, z v) + ∏ v ∈ e.toFinset, z v := by
  simp [leeYangEdgeFactor_def]

/-- Every Lee–Yang edge factor `leeYangEdgeFactor a e` is multiaffine. -/
theorem leeYangEdgeFactor_isMultiaffine {V : Type*} [DecidableEq V]
    (a : Sym2 V → ℝ) (e : Sym2 V) : (leeYangEdgeFactor a e).IsMultiaffine := by
  rw [leeYangEdgeFactor_def]
  refine IsMultiaffine.add (isMultiaffine_one.add (IsMultiaffine.C_mul _ ?_)) ?_
  · rw [isMultiaffine_iff]; intro j
    refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun v _ ↦ ?_)
    exact (isMultiaffine_iff.mp (isMultiaffine_X v)) j
  · rw [isMultiaffine_iff]; intro j
    refine (degreeOf_prod_le j _ _).trans ?_
    rw [Finset.sum_congr rfl fun v _ ↦ degreeOf_X j v]
    by_cases hj : j ∈ e.toFinset <;> simp [hj]

/-- Every variable occurring in `leeYangEdgeFactor a e` belongs to `e.toFinset`. -/
theorem leeYangEdgeFactor_vars_subset {V : Type*} [DecidableEq V]
    (a : Sym2 V → ℝ) (e : Sym2 V) : (leeYangEdgeFactor a e).vars ⊆ e.toFinset := by
  rw [leeYangEdgeFactor_def]
  refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
  · refine (vars_add_subset _ _).trans (Finset.union_subset (by simp) ?_)
    refine (vars_mul _ _).trans (Finset.union_subset (by simp) ((vars_sum_subset _ _).trans ?_))
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨w, hw, hvw⟩
    simp only [vars_X, Finset.mem_singleton] at hvw
    exact hvw ▸ hw
  · refine (vars_prod _).trans ?_
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨w, hw, hvw⟩
    simp only [vars_X, Finset.mem_singleton] at hvw
    exact hvw ▸ hw

private lemma leeYang_pair_ne_zero_of_unitBall {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1)
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    1 + (c : ℂ) * (x + y) + x * y ≠ 0 := by
  by_cases hc_one : c = 1
  · subst hc_one
    rw [show 1 + ((1 : ℝ) : ℂ) * (x + y) + x * y = (1 + x) * (1 + y) by push_cast; ring]
    refine mul_ne_zero (fun h ↦ ?_) (fun h ↦ ?_)
    · rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hx; exact lt_irrefl 1 hx
    · rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hy; exact lt_irrefl 1 hy
  · by_cases hc_neg : c = -1
    · subst hc_neg
      rw [show 1 + ((-1 : ℝ) : ℂ) * (x + y) + x * y = (1 - x) * (1 - y) by push_cast; ring]
      refine mul_ne_zero (fun h ↦ ?_) (fun h ↦ ?_)
      · rw [(sub_eq_zero.mp h).symm, norm_one] at hx; exact lt_irrefl 1 hx
      · rw [(sub_eq_zero.mp h).symm, norm_one] at hy; exact lt_irrefl 1 hy
    · have hc_lt : c ^ 2 < 1 := by
        have hlt1 : -1 < c := lt_of_le_of_ne hc1 (Ne.symm hc_neg)
        have hlt2 : c < 1 := lt_of_le_of_ne hc2 hc_one
        nlinarith
      have hy_sq : Complex.normSq y < 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg y]
      have hdiff : Complex.normSq (1 + (c : ℂ) * y) - Complex.normSq (y + (c : ℂ)) =
          (1 - c ^ 2) * (1 - Complex.normSq y) := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
        ring
      have hns : Complex.normSq (y + (c : ℂ)) < Complex.normSq (1 + (c : ℂ) * y) := by
        rw [← sub_pos, hdiff]; exact mul_pos (sub_pos.mpr hc_lt) (sub_pos.mpr hy_sq)
      have hnorm_lt : ‖y + (c : ℂ)‖ < ‖1 + (c : ℂ) * y‖ := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hns
        nlinarith [norm_nonneg (y + (c : ℂ)), norm_nonneg (1 + (c : ℂ) * y)]
      intro h0
      have hnorm_eq : ‖1 + (c : ℂ) * y‖ = ‖x‖ * ‖y + (c : ℂ)‖ := by
        rw [show 1 + (c : ℂ) * y = -(x * (y + (c : ℂ))) by linear_combination h0,
          norm_neg, norm_mul]
      have hle : ‖x‖ * ‖y + (c : ℂ)‖ ≤ ‖y + (c : ℂ)‖ := by
        simpa using mul_le_mul_of_nonneg_right hx.le (norm_nonneg (y + (c : ℂ)))
      linarith

/-- For a non-diagonal pair `e` with weight `-1 ≤ a e ≤ 1`, the Lee–Yang edge factor
`leeYangEdgeFactor a e` never vanishes on the open unit bidisk `{z | ∀ v ∈ e, ‖z v‖ < 1}`. -/
theorem leeYangEdgeFactor_ne_zero_unitBall {V : Type*} [DecidableEq V]
    {a : Sym2 V → ℝ} {e : Sym2 V} (he : ¬ e.IsDiag) (ha₁ : -1 ≤ a e) (ha₂ : a e ≤ 1)
    {z : V → ℂ} (hz : ∀ v ∈ e.toFinset, ‖z v‖ < 1) :
    (leeYangEdgeFactor a e).eval z ≠ 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    rw [eval_leeYangEdgeFactor, Sym2.toFinset_mk_eq, Finset.sum_pair huv,
      Finset.prod_pair huv]
    exact leeYang_pair_ne_zero_of_unitBall ha₁ ha₂ (hz u (by simp)) (hz v (by simp))

/-- **Lee–Yang Graph Polynomial** on a finite simple graph `G` with edge weights `a`, defined as
the graph Asano product of the local edge factors `leeYangEdgeFactor a`. -/
@[expose] noncomputable def leeYangGraphPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : Sym2 V → ℝ) : MvPolynomial V ℂ :=
  asanoGraphProd G (leeYangEdgeFactor a)

/-- Definitional unfolding of `leeYangGraphPoly`. -/
theorem leeYangGraphPoly_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : Sym2 V → ℝ) :
    leeYangGraphPoly G a = asanoGraphProd G (leeYangEdgeFactor a) := rfl

/-- Every Lee–Yang graph polynomial `leeYangGraphPoly G a` is multiaffine. -/
theorem leeYangGraphPoly_isMultiaffine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : Sym2 V → ℝ) :
    (leeYangGraphPoly G a).IsMultiaffine := by
  rw [leeYangGraphPoly_def, asanoGraphProd_def, asanoLocalProd_def]
  exact isMultiaffine_asanoProd _ _

/-- Squarefree coefficient of `leeYangGraphPoly G a` at `T : Finset V`. -/
@[simp] theorem coeff_leeYangGraphPoly_unitVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : Sym2 V → ℝ) (T : Finset V) :
    (leeYangGraphPoly G a).coeff (∑ v ∈ T, Finsupp.single v 1) =
      ∏ e ∈ G.edgeFinset, (leeYangEdgeFactor a e).coeff (∑ v ∈ T ∩ e.toFinset,
        Finsupp.single v 1) :=
  coeff_asanoGraphProd_unitVec G (leeYangEdgeFactor a)
    (fun e _ ↦ leeYangEdgeFactor_isMultiaffine a e)
    (fun e _ ↦ leeYangEdgeFactor_vars_subset a e) T

/-- **Lee–Yang Open Unit-Polydisk Zero-Freeness**: if every edge weight `a e` of `G` satisfies
`-1 ≤ a e ≤ 1`, then `leeYangGraphPoly G a` is zero-free on the open unit polydisk
`{z | ∀ v, ‖z v‖ < 1}`. -/
theorem leeYangGraphPoly_ne_zero_ball {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : Sym2 V → ℝ}
    (ha : ∀ e ∈ G.edgeFinset, -1 ≤ a e ∧ a e ≤ 1)
    {z : V → ℂ} (hz : ∀ v, ‖z v‖ < 1) :
    (leeYangGraphPoly G a).eval z ≠ 0 := by
  rw [leeYangGraphPoly_def]
  refine asanoGraphProd_ne_zero_ball G zero_lt_one (leeYangEdgeFactor a)
    (fun e _ ↦ leeYangEdgeFactor_isMultiaffine a e)
    (fun e _ ↦ leeYangEdgeFactor_vars_subset a e)
    (fun e he w hw ↦ ?_) (fun v ↦ by simpa only [one_pow] using hz v)
  have hdiag : ¬ e.IsDiag := by
    induction e using Sym2.ind with
    | _ u v => rw [SimpleGraph.mem_edgeFinset] at he; simpa using G.ne_of_adj he
  exact leeYangEdgeFactor_ne_zero_unitBall hdiag (ha e he).1 (ha e he).2 hw

private lemma coeff_leeYangEdgeFactor_unitVec {V : Type*} [DecidableEq V]
    (a : Sym2 V → ℝ) {e : Sym2 V} (he : ¬ e.IsDiag) (T : Finset V) (hT : T ⊆ e.toFinset) :
    (leeYangEdgeFactor a e).coeff (∑ v ∈ T, Finsupp.single v 1) =
      if T.card = 1 then (a e : ℂ) else 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    have he_set : s(u, v).toFinset = {u, v} := Sym2.toFinset_mk_eq
    have hX_coeff : ∀ w : V,
        (X w : MvPolynomial V ℂ).coeff (∑ x ∈ T, Finsupp.single x 1) =
          if ({w} : Finset V) = T then 1 else 0 := fun w ↦ by
      rw [← Finset.prod_singleton (fun x ↦ (X x : MvPolynomial V ℂ)) w, coeff_prod_X_sum_single']
    rw [leeYangEdgeFactor_def]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp_rw [hX_coeff]
    rw [coeff_prod_X_sum_single' s(u, v).toFinset T, he_set, Finset.sum_pair huv]
    rw [he_set] at hT
    have hT_cases : T = ∅ ∨ T = {u} ∨ T = {v} ∨ T = {u, v} := by
      by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
      · refine Or.inr <| Or.inr <| Or.inr <| Finset.Subset.antisymm hT ?_
        exact Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
      · refine Or.inr <| Or.inl <| Finset.Subset.antisymm (fun x hx ↦ ?_)
          (Finset.singleton_subset_iff.mpr hu)
        rcases Finset.mem_insert.mp (hT hx) with rfl | hx'
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) hv
      · refine Or.inr <| Or.inr <| Or.inl <| Finset.Subset.antisymm (fun x hx ↦ ?_)
          (Finset.singleton_subset_iff.mpr hv)
        rcases Finset.mem_insert.mp (hT hx) with rfl | hx'
        · exact absurd hx hu
        · exact hx'
      · exact Or.inl <| Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          rcases Finset.mem_insert.mp (hT hx) with rfl | hx'
          · exact hu hx
          · exact hv (Finset.mem_singleton.mp hx' ▸ hx)
    have h0_iff : ∀ S : Finset V, (0 : V →₀ ℕ) = ∑ x ∈ S, Finsupp.single x 1 ↔ ∅ = S :=
      fun S ↦ by
        rw [← Finset.sum_empty (f := fun x : V ↦ Finsupp.single x (1 : ℕ)),
          sum_single_one_inj'.eq_iff]
    rcases hT_cases with rfl | rfl | rfl | rfl
    · have h00 : (0 : V →₀ ℕ) = ∑ x ∈ (∅ : Finset V), Finsupp.single x 1 := (h0_iff ∅).mpr rfl
      have hne_u : ({u} : Finset V) ≠ ∅ := Finset.singleton_ne_empty u
      have hne_v : ({v} : Finset V) ≠ ∅ := Finset.singleton_ne_empty v
      have hne_uv : ({u, v} : Finset V) ≠ ∅ := Finset.insert_ne_empty u {v}
      rw [← h00]
      simp [hne_u, hne_v, hne_uv]
    · have h0u : (0 : V →₀ ℕ) ≠ Finsupp.single u 1 := by
        have h' := (h0_iff {u}).not.mpr (Finset.empty_ne_singleton u)
        simpa [Finset.sum_singleton] using h'
      have hpu : ({u, v} : Finset V) ≠ {u} := fun h ↦ by
        have := Finset.card_pair huv; rw [h, Finset.card_singleton] at this; omega
      have hvu : ({v} : Finset V) ≠ {u} := fun h ↦ huv (Finset.singleton_injective h).symm
      simp [h0u, hvu, hpu]
    · have h0v : (0 : V →₀ ℕ) ≠ Finsupp.single v 1 := by
        have h' := (h0_iff {v}).not.mpr (Finset.empty_ne_singleton v)
        simpa [Finset.sum_singleton] using h'
      have hpv : ({u, v} : Finset V) ≠ {v} := fun h ↦ by
        have := Finset.card_pair huv; rw [h, Finset.card_singleton] at this; omega
      have huv_s : ({u} : Finset V) ≠ {v} := fun h ↦ huv (Finset.singleton_injective h)
      simp [h0v, huv_s, hpv]
    · have h0uv : (0 : V →₀ ℕ) ≠ ∑ x ∈ ({u, v} : Finset V), Finsupp.single x 1 :=
        (h0_iff {u, v}).not.mpr (Finset.insert_ne_empty u {v}).symm
      have hup : ({u} : Finset V) ≠ {u, v} := fun h ↦ by
        have := Finset.card_pair huv; rw [← h, Finset.card_singleton] at this; omega
      have hvp : ({v} : Finset V) ≠ {u, v} := fun h ↦ by
        have := Finset.card_pair huv; rw [← h, Finset.card_singleton] at this; omega
      simp [h0uv, hup, hvp, Finset.card_pair huv]

private lemma eq_sum_powerset_univ_of_isMultiaffine {V R : Type*} [Fintype V]
    [CommSemiring R] {P : MvPolynomial V R} (hP : P.IsMultiaffine) :
    P = ∑ S : Finset V, C (P.coeff (∑ v ∈ S, Finsupp.single v 1)) * ∏ v ∈ S, X v := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ S : Finset V,
      (C (P.coeff (∑ v ∈ S, Finsupp.single v 1)) * ∏ v ∈ S, X v).coeff m =
        if ∑ v ∈ S, Finsupp.single v 1 = m then P.coeff m else 0 := fun S ↦ by
    rw [MvPolynomial.coeff_C_mul, prod_X_eq_monomial', MvPolynomial.coeff_monomial]
    split_ifs with heq
    · rw [heq, mul_one]
    · simp
  simp_rw [hterm]
  by_cases hm : m ∈ P.support
  · have hm_eq : ∑ v ∈ m.support, Finsupp.single v (1 : ℕ) = m := by
      ext j
      rw [sum_single_one_apply']
      by_cases hj : j ∈ m.support
      · have hle : m j ≤ 1 := (monomial_le_degreeOf j hm).trans ((isMultiaffine_iff.mp hP) j)
        have hpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        simp [hj]; omega
      · simp [hj, Finsupp.notMem_support_iff.mp hj]
    rw [Finset.sum_eq_single m.support]
    · simp [hm_eq]
    · intro S _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd (sum_single_one_inj' (h.trans hm_eq.symm)) hne
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp [notMem_support_iff.mp hm]

private lemma coeff_leeYangGraphPoly_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : Sym2 V → ℝ) (S : Finset V) :
    (leeYangGraphPoly G a).coeff (∑ v ∈ Finset.univ \ S, Finsupp.single v 1) =
      (leeYangGraphPoly G a).coeff (∑ v ∈ S, Finsupp.single v 1) := by
  rw [coeff_leeYangGraphPoly_unitVec, coeff_leeYangGraphPoly_unitVec]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have hdiag : ¬ e.IsDiag := by
    induction e using Sym2.ind with
    | _ u v => rw [SimpleGraph.mem_edgeFinset] at he; simpa using G.ne_of_adj he
  rw [coeff_leeYangEdgeFactor_unitVec a hdiag _ Finset.inter_subset_right,
    coeff_leeYangEdgeFactor_unitVec a hdiag _ Finset.inter_subset_right]
  have he_card : e.toFinset.card = 2 := by
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hdiag
      rw [Sym2.toFinset_mk_eq, Finset.card_pair huv]
  have hcompl_eq : (Finset.univ \ S) ∩ e.toFinset = e.toFinset \ (S ∩ e.toFinset) := by
    ext v; simp [and_comm]
  rw [hcompl_eq, Finset.card_sdiff_of_subset Finset.inter_subset_right, he_card]
  have hle : (S ∩ e.toFinset).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans he_card.le
  have hiff : 2 - (S ∩ e.toFinset).card = 1 ↔ (S ∩ e.toFinset).card = 1 := by omega
  simp [hiff]

/-- **Lee–Yang Inversion Symmetry**: for any nonvanishing fugacity vector `z : V → ℂ`,
`P(z) = (∏ v, z v) * P(z⁻¹)`. -/
theorem leeYangGraphPoly_eval_inv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : Sym2 V → ℝ)
    {z : V → ℂ} (hz : ∀ v, z v ≠ 0) :
    (leeYangGraphPoly G a).eval z =
      (∏ v : V, z v) * (leeYangGraphPoly G a).eval (fun v ↦ (z v)⁻¹) := by
  let c : Finset V → ℂ := fun S ↦ (leeYangGraphPoly G a).coeff (∑ v ∈ S, Finsupp.single v 1)
  have hsum : leeYangGraphPoly G a = ∑ S : Finset V, C (c S) * ∏ v ∈ S, X v :=
    eq_sum_powerset_univ_of_isMultiaffine (leeYangGraphPoly_isMultiaffine G a)
  rw [hsum]
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X, Finset.mul_sum]
  refine Finset.sum_bij (fun S _ ↦ Finset.univ \ S) (fun _ _ ↦ Finset.mem_univ _)
    (fun S₁ _ S₂ _ h ↦ by
      ext v
      have hv := Finset.ext_iff.mp h v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
      tauto)
    (fun T _ ↦ ⟨Finset.univ \ T, Finset.mem_univ _, by ext v; simp⟩) (fun S _ ↦ ?_)
  have hc : c (Finset.univ \ S) = c S := coeff_leeYangGraphPoly_compl G a S
  have hprod_split : (∏ v : V, z v) = (∏ v ∈ Finset.univ \ S, z v) * (∏ v ∈ S, z v) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
  have hinv_prod : (∏ v ∈ Finset.univ \ S, (z v)⁻¹) * (∏ v ∈ Finset.univ \ S, z v) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ inv_mul_cancel₀ (hz v)
  rw [hc]
  calc
    c S * ∏ v ∈ S, z v
      = c S * (∏ v ∈ S, z v) *
          ((∏ v ∈ Finset.univ \ S, (z v)⁻¹) * (∏ v ∈ Finset.univ \ S, z v)) := by
        rw [hinv_prod, mul_one]
    _ = (∏ v : V, z v) * (c S * ∏ v ∈ Finset.univ \ S, (z v)⁻¹) := by
        rw [hprod_split]; ring

/-- **Lee–Yang Exterior Polydisk Zero-Freeness**: if every edge weight `a e` of `G` satisfies
`-1 ≤ a e ≤ 1`, then `leeYangGraphPoly G a` is zero-free on the exterior polydisk
`{z | ∀ v, 1 < ‖z v‖}`. -/
theorem leeYangGraphPoly_ne_zero_exterior {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : Sym2 V → ℝ}
    (ha : ∀ e ∈ G.edgeFinset, -1 ≤ a e ∧ a e ≤ 1)
    {z : V → ℂ} (hz : ∀ v, 1 < ‖z v‖) :
    (leeYangGraphPoly G a).eval z ≠ 0 := by
  have hzne : ∀ v, z v ≠ 0 := fun v ↦ norm_pos_iff.mp (zero_lt_one.trans (hz v))
  rw [leeYangGraphPoly_eval_inv G a hzne]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hzne v) ?_
  refine leeYangGraphPoly_ne_zero_ball G ha fun v ↦ ?_
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ (hz v)

/-- **Lee–Yang Unit-Circle Zero Localization Theorem**: for uniform fugacity `z : ℂ`, every
zero of `leeYangGraphPoly G a` at `fun _ ↦ z` lies on the unit circle `‖z‖ = 1` whenever
`-1 ≤ a e ≤ 1` on every edge of `G`. -/
theorem leeYang_unitCircle_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : Sym2 V → ℝ}
    (ha : ∀ e ∈ G.edgeFinset, -1 ≤ a e ∧ a e ≤ 1)
    {z : ℂ} (hz : (leeYangGraphPoly G a).eval (fun _ ↦ z) = 0) :
    ‖z‖ = 1 := by
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exact absurd hz (leeYangGraphPoly_ne_zero_ball G ha (fun _ ↦ hlt))
  · exact heq
  · exact absurd hz (leeYangGraphPoly_ne_zero_exterior G ha (fun _ ↦ hgt))

end LeeYangGraphPolynomial

section IsingAsanoBridge

private lemma sum_offDiag_sym_eq_two_mul_sum_top_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V → ℂ) (hf : ∀ i j, f i j = f j i) :
    ∑ p ∈ (Finset.univ : Finset V).offDiag, f p.1 p.2 =
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, 2 * Sym2.lift ⟨f, hf⟩ e := by
  let q : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag,
      q p ∈ (⊤ : SimpleGraph V).edgeFinset := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [SimpleGraph.mem_edgeFinset]
    exact (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.top_adj _ _).mpr hp.2.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ f p.1 p.2)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
    have hfilt : (Finset.univ : Finset V).offDiag.filter (fun p ↦ q p = s(u, v)) =
        {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, q, Sym2.eq_iff, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨he.symm, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hpair_ne : (u, v) ≠ (v, u) := fun h ↦ he (Prod.ext_iff.mp h).1
    rw [hfilt, Finset.sum_pair hpair_ne, Sym2.lift_mk, hf v u]
    ring

private lemma isingSpin_mul_sub_one_eq {b₁ b₂ : Bool} :
    (isingSpin b₁ : ℂ) * (isingSpin b₂ : ℂ) - 1 = if b₁ = b₂ then 0 else -2 := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- **Ising–Asano Partition Factorization Identity**: for symmetric real couplings `J` and
real inverse temperature `β`, the complex-field Ising partition function equals a nonzero
exponential prefactor times `leeYangGraphPoly (⊤ : SimpleGraph V) a` evaluated at the fugacity
`z v = Complex.exp (-2 * (β : ℂ) * h v)`, where `a s(u, v) = Real.exp (-2 * β * J u v)`. -/
theorem complexIsingPartition_eq_exp_mul_leeYangGraphPoly {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) {J : Matrix V V ℝ} (hJsym : ∀ i j, J i j = J j i) (h : V → ℂ) :
    let a : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ Real.exp (-2 * β * J u v),
      fun u v ↦ by dsimp only; rw [hJsym u v]⟩
    complexIsingPartition (β : ℂ) J h =
      Complex.exp ((β : ℂ) * ((1 / 2 : ℂ) * ∑ i : V, ∑ j : V, (J i j : ℂ) + ∑ i : V, h i)) *
        (leeYangGraphPoly (⊤ : SimpleGraph V) a).eval
          (fun v ↦ Complex.exp (-2 * (β : ℂ) * h v)) := by
  intro a
  let S_of : (V → Bool) → Finset V := fun ω ↦ Finset.univ.filter (fun v ↦ !ω v)
  let Jc : Sym2 V → ℂ := Sym2.lift ⟨fun u v ↦ (J u v : ℂ),
    fun u v ↦ by dsimp only; rw [hJsym u v]⟩
  let pairSpinProd (ω : V → Bool) : Sym2 V → ℂ :=
    Sym2.lift ⟨fun u v ↦ (isingSpin (ω u) : ℂ) * (isingSpin (ω v) : ℂ),
      fun u v ↦ mul_comm _ _⟩
  let z : V → ℂ := fun v ↦ Complex.exp (-2 * (β : ℂ) * h v)
  let C₀ : ℂ := (β : ℂ) * ((1 / 2 : ℂ) * ∑ i : V, ∑ j : V, (J i j : ℂ) + ∑ i : V, h i)
  have hcoeff_edge : ∀ (ω : V → Bool) (e : Sym2 V), e ∈ (⊤ : SimpleGraph V).edgeFinset →
      (leeYangEdgeFactor a e).coeff (∑ v ∈ S_of ω ∩ e.toFinset, Finsupp.single v 1) =
        Complex.exp ((β : ℂ) * Jc e * (pairSpinProd ω e - 1)) := by
    intro ω e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
      have hdiag : ¬ (s(u, v) : Sym2 V).IsDiag := by simpa using he
      rw [coeff_leeYangEdgeFactor_unitVec a hdiag _ Finset.inter_subset_right,
        Sym2.toFinset_mk_eq]
      simp only [pairSpinProd, Jc, a, Sym2.lift_mk]
      have hae : (Real.exp (-2 * β * J u v) : ℂ) =
          Complex.exp (-2 * (β : ℂ) * (J u v : ℂ)) := by
        rw [Complex.ofReal_exp]; push_cast; ring_nf
      rw [isingSpin_mul_sub_one_eq]
      cases h1 : ω u <;> cases h2 : ω v
      · have hinter : S_of ω ∩ {u, v} = {u, v} := Finset.inter_eq_right.mpr fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · simp [S_of, h1]
          · simp [S_of, Finset.mem_singleton.mp hw', h2]
        rw [hinter, Finset.card_pair he]; simp
      · have hinter : S_of ω ∩ {u, v} = {u} := by
          ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, S_of,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hw, h⟩ ↦ h.elim id fun h' ↦ absurd (h' ▸ hw) (by simp [h2]),
            fun h ↦ ⟨h ▸ by simp [h1], Or.inl h⟩⟩
        have hc1 : ({u} : Finset V).card = 1 := Finset.card_singleton u
        rw [hinter, hc1, hae]; simp; ring
      · have hinter : S_of ω ∩ {u, v} = {v} := by
          ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, S_of,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hw, h⟩ ↦ h.elim (fun h' ↦ absurd (h' ▸ hw) (by simp [h1])) id,
            fun h ↦ ⟨h ▸ by simp [h2], Or.inr h⟩⟩
        have hc1 : ({v} : Finset V).card = 1 := Finset.card_singleton v
        rw [hinter, hc1, hae]; simp; ring
      · have hinter : S_of ω ∩ {u, v} = ∅ := by
          ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, S_of,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hw, rfl | rfl⟩ <;> simp [h1, h2] at hw
        rw [hinter, Finset.card_empty]; simp
  have hterm : ∀ ω : V → Bool,
      Complex.exp (-(β : ℂ) * complexIsingHamiltonian J h ω) =
        Complex.exp C₀ *
          ((leeYangGraphPoly (⊤ : SimpleGraph V) a).coeff
            (∑ v ∈ S_of ω, Finsupp.single v 1)) * ∏ v ∈ S_of ω, z v := by
    intro ω
    rw [coeff_leeYangGraphPoly_unitVec, Finset.prod_congr rfl (fun e he ↦ hcoeff_edge ω e he)]
    have hprod_z : (∏ v ∈ S_of ω, z v) = Complex.exp (∑ v ∈ S_of ω, -2 * (β : ℂ) * h v) := by
      simp only [z]
      rw [← Complex.exp_sum]
    rw [← Complex.exp_sum, hprod_z, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hquad_split :
        (∑ i : V, ∑ j : V, (J i j : ℂ) * ((isingSpin (ω i) : ℂ) * (isingSpin (ω j) : ℂ) - 1)) =
          ∑ p ∈ (Finset.univ : Finset V).offDiag,
            (J p.1 p.2 : ℂ) * ((isingSpin (ω p.1) : ℂ) * (isingSpin (ω p.2) : ℂ) - 1) := by
      have hprod := Fintype.sum_prod_type (fun p : V × V ↦
        (J p.1 p.2 : ℂ) * ((isingSpin (ω p.1) : ℂ) * (isingSpin (ω p.2) : ℂ) - 1))
      rw [← hprod, ← Finset.univ_product_univ, ← Finset.diag_union_offDiag (Finset.univ : Finset V),
        Finset.sum_union (Finset.disjoint_diag_offDiag (Finset.univ : Finset V))]
      have hdiag0 : ∑ p ∈ (Finset.univ : Finset V).diag,
          (J p.1 p.2 : ℂ) * ((isingSpin (ω p.1) : ℂ) * (isingSpin (ω p.2) : ℂ) - 1) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [(Finset.mem_diag.mp hp).2, ← sq, ← Complex.ofReal_pow, isingSpin_sq,
          Complex.ofReal_one, sub_self, mul_zero]
      rw [hdiag0, zero_add]
    have hsym_edge :
        (∑ p ∈ (Finset.univ : Finset V).offDiag,
            (β : ℂ) * (J p.1 p.2 : ℂ) *
              ((isingSpin (ω p.1) : ℂ) * (isingSpin (ω p.2) : ℂ) - 1)) =
          ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
            2 * ((β : ℂ) * Jc e * (pairSpinProd ω e - 1)) := by
      let g : V → V → ℂ := fun u v ↦
        (β : ℂ) * (J u v : ℂ) * ((isingSpin (ω u) : ℂ) * (isingSpin (ω v) : ℂ) - 1)
      have hg : ∀ u v, g u v = g v u := fun u v ↦ by
        simp only [g, hJsym u v, mul_comm (isingSpin (ω u) : ℂ)]
      refine (sum_offDiag_sym_eq_two_mul_sum_top_edgeFinset g hg).trans
        (Finset.sum_congr rfl fun e _ ↦ ?_)
      induction e using Sym2.ind with | _ u v => simp [g, Jc, pairSpinProd]
    have hlin_split : (∑ i : V, (β : ℂ) * h i * ((isingSpin (ω i) : ℂ) - 1)) =
        ∑ i ∈ S_of ω, -2 * (β : ℂ) * h i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ !ω v)]
      have hnot : ∑ i ∈ Finset.univ.filter (fun v ↦ ¬ !ω v),
          (β : ℂ) * h i * ((isingSpin (ω i) : ℂ) - 1) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp [show ω i = true by simpa using (Finset.mem_filter.mp hi).2]
      rw [hnot, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [show ω i = false by simpa using (Finset.mem_filter.mp hi).2]; ring
    have hmain : -(β : ℂ) * complexIsingHamiltonian J h ω - C₀ =
        (1 / 2 : ℂ) * (∑ p ∈ (Finset.univ : Finset V).offDiag,
          (β : ℂ) * (J p.1 p.2 : ℂ) *
            ((isingSpin (ω p.1) : ℂ) * (isingSpin (ω p.2) : ℂ) - 1)) +
          ∑ i : V, (β : ℂ) * h i * ((isingSpin (ω i) : ℂ) - 1) := by
      have hquad_mul : (1 / 2 : ℂ) * (∑ p ∈ (Finset.univ : Finset V).offDiag,
          (β : ℂ) * (J p.1 p.2 : ℂ) *
            ((isingSpin (ω p.1) : ℂ) * (isingSpin (ω p.2) : ℂ) - 1)) =
          (1 / 2 : ℂ) * (β : ℂ) * (∑ i : V, ∑ j : V,
            (J i j : ℂ) * ((isingSpin (ω i) : ℂ) * (isingSpin (ω j) : ℂ) - 1)) := by
        rw [hquad_split, mul_assoc, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        ring
      rw [hquad_mul]
      simp only [complexIsingHamiltonian_def, C₀]
      have hquad_expand :
          (1 / 2 : ℂ) * (β : ℂ) * (∑ i : V, ∑ j : V,
            (J i j : ℂ) * ((isingSpin (ω i) : ℂ) * (isingSpin (ω j) : ℂ) - 1)) =
          -(β : ℂ) * (-(1 / 2 : ℂ) * (∑ i : V, ∑ j : V,
            (J i j : ℂ) * (isingSpin (ω i) : ℂ) * (isingSpin (ω j) : ℂ))) -
            (β : ℂ) * ((1 / 2 : ℂ) * ∑ i : V, ∑ j : V, (J i j : ℂ)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hlin_expand :
          (∑ i : V, (β : ℂ) * h i * ((isingSpin (ω i) : ℂ) - 1)) =
          -(β : ℂ) * (-(∑ i : V, h i * (isingSpin (ω i) : ℂ))) -
            (β : ℂ) * ∑ i : V, h i := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hquad_expand, hlin_expand]
      ring
    have hhalf : (1 / 2 : ℂ) * ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        2 * ((β : ℂ) * Jc e * (pairSpinProd ω e - 1)) =
        ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, (β : ℂ) * Jc e * (pairSpinProd ω e - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsym_edge, hhalf, hlin_split] at hmain
    linear_combination hmain
  rw [complexIsingPartition_def, Subsingleton.elim (Fintype.ofFinite (V → Bool)) inferInstance,
    Finset.sum_congr rfl (fun ω _ ↦ hterm ω)]
  let c : Finset V → ℂ := fun S ↦
    (leeYangGraphPoly (⊤ : SimpleGraph V) a).coeff (∑ v ∈ S, Finsupp.single v 1)
  have hpoly_eq : leeYangGraphPoly (⊤ : SimpleGraph V) a =
      ∑ S : Finset V, C (c S) * ∏ v ∈ S, X v :=
    eq_sum_powerset_univ_of_isMultiaffine (leeYangGraphPoly_isMultiaffine _ a)
  have hpoly : (leeYangGraphPoly (⊤ : SimpleGraph V) a).eval z =
      ∑ S : Finset V, c S * ∏ v ∈ S, z v := by
    rw [hpoly_eq]; simp [map_sum, map_mul, eval_C, map_prod, eval_X]
  rw [hpoly, Finset.mul_sum]
  refine Finset.sum_bij (fun ω _ ↦ S_of ω) (fun _ _ ↦ Finset.mem_univ _)
    (fun ω₁ _ ω₂ _ hS ↦ by
      ext v; have hv := Finset.ext_iff.mp hS v
      simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      cases h₁ : ω₁ v <;> cases h₂ : ω₂ v <;> simp_all)
    (fun S _ ↦ ⟨fun v ↦ decide (v ∉ S), Finset.mem_univ _, by ext v; simp [S_of]⟩)
    (fun ω _ ↦ by dsimp only [c]; ring)

private lemma sym2_lift_ferro_bounds {V : Type*} [Fintype V] [DecidableEq V] (β : ℝ) (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJsym : ∀ i j, J i j = J j i) (hJ : IsFerromagnetic J) :
    let a : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ Real.exp (-2 * β * J u v),
      fun u v ↦ by dsimp only; rw [hJsym u v]⟩
    ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, -1 ≤ a e ∧ a e ≤ 1 := by
  intro a e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
    simp only [a, Sym2.lift_mk]
    have hpos : 0 < Real.exp (-2 * β * J u v) := Real.exp_pos _
    have hle : Real.exp (-2 * β * J u v) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h0 : 0 ≤ 2 * β * J u v := mul_nonneg (mul_nonneg zero_le_two hβ) (hJ u v he)
      linarith
    exact ⟨by linarith, hle⟩

/-- **Lee–Yang Theorem for Ferromagnetic Ising Models (Right Half-Plane)**: if `0 ≤ β`, `J` is
symmetric and ferromagnetic, and `0 < ((β : ℂ) * h v).re` for every site `v`, then
`complexIsingPartition (β : ℂ) J h ≠ 0`. -/
theorem complexIsingPartition_ne_zero_of_re_pos {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJsym : ∀ i j, J i j = J j i) (hJ : IsFerromagnetic J)
    {h : V → ℂ} (hh : ∀ v, 0 < ((β : ℂ) * h v).re) :
    complexIsingPartition (β : ℂ) J h ≠ 0 := by
  classical
  rw [complexIsingPartition_eq_exp_mul_leeYangGraphPoly β hJsym h]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  refine leeYangGraphPoly_ne_zero_ball (⊤ : SimpleGraph V)
    (sym2_lift_ferro_bounds β hβ hJsym hJ) fun v ↦ ?_
  rw [Complex.norm_exp]
  have hre : (-2 * (β : ℂ) * h v).re = -2 * ((β : ℂ) * h v).re := by
    rw [mul_assoc]; simp [Complex.mul_re]
  rw [hre, Real.exp_lt_one_iff]
  linarith [hh v]

/-- **Lee–Yang Theorem for Ferromagnetic Ising Models (Left Half-Plane)**: if `0 ≤ β`, `J` is
symmetric and ferromagnetic, and `((β : ℂ) * h v).re < 0` for every site `v`, then
`complexIsingPartition (β : ℂ) J h ≠ 0`. -/
theorem complexIsingPartition_ne_zero_of_re_neg {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJsym : ∀ i j, J i j = J j i) (hJ : IsFerromagnetic J)
    {h : V → ℂ} (hh : ∀ v, ((β : ℂ) * h v).re < 0) :
    complexIsingPartition (β : ℂ) J h ≠ 0 := by
  classical
  rw [complexIsingPartition_eq_exp_mul_leeYangGraphPoly β hJsym h]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  refine leeYangGraphPoly_ne_zero_exterior (⊤ : SimpleGraph V)
    (sym2_lift_ferro_bounds β hβ hJsym hJ) fun v ↦ ?_
  rw [Complex.norm_exp]
  have hre : (-2 * (β : ℂ) * h v).re = -2 * ((β : ℂ) * h v).re := by
    rw [mul_assoc]; simp [Complex.mul_re]
  rw [hre, Real.one_lt_exp_iff]
  linarith [hh v]

/-- **Uniform-Field Lee–Yang Zero Localization**: in a symmetric ferromagnetic Ising model with
`0 ≤ β`, any uniform complex field `h₀ : ℂ` where `complexIsingPartition (β : ℂ) J (fun _ ↦ h₀)`
vanishes must satisfy `((β : ℂ) * h₀).re = 0`. -/
theorem re_eq_zero_of_complexIsingPartition_uniform_eq_zero {V : Type*} [Fintype V] {β : ℝ}
    (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJsym : ∀ i j, J i j = J j i) (hJ : IsFerromagnetic J)
    {h₀ : ℂ} (hz : complexIsingPartition (β : ℂ) J (fun _ ↦ h₀) = 0) :
    ((β : ℂ) * h₀).re = 0 := by
  rcases lt_trichotomy ((β : ℂ) * h₀).re 0 with hlt | heq | hgt
  · exact absurd hz (complexIsingPartition_ne_zero_of_re_neg hβ hJsym hJ (fun _ ↦ hlt))
  · exact heq
  · exact absurd hz (complexIsingPartition_ne_zero_of_re_pos hβ hJsym hJ (fun _ ↦ hgt))

end IsingAsanoBridge

section Witnesses

private lemma complexIsingPartition_finTwo_formula (c : ℝ) (h : ℂ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j ↦ if i = j then 0 else c)
    complexIsingPartition 1 J (fun _ ↦ h) =
      2 * Complex.exp (c : ℂ) * Complex.cosh (2 * h) + 2 * Complex.exp (-(c : ℂ)) := by
  intro J
  rw [complexIsingPartition_def, Subsingleton.elim (Fintype.ofFinite (Fin 2 → Bool)) inferInstance]
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    ⟨fun ω ↦ (ω 0, ω 1), fun p i ↦ if i = 0 then p.1 else p.2,
      fun ω ↦ by ext i; fin_cases i <;> rfl, fun p ↦ by ext <;> rfl⟩
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  have heval (b₀ b₁ : Bool) :
      complexIsingHamiltonian J (fun _ ↦ h) (e.symm (b₀, b₁)) =
        -(c : ℂ) * ((isingSpin b₀ : ℂ) * (isingSpin b₁ : ℂ)) -
          h * ((isingSpin b₀ : ℂ) + (isingSpin b₁ : ℂ)) := by
    simp only [complexIsingHamiltonian_def, Fin.sum_univ_two]
    have hs0 : e.symm (b₀, b₁) 0 = b₀ := by simp [e]
    have hs1 : e.symm (b₀, b₁) 1 = b₁ := by simp [e]
    rw [hs0, hs1]; simp [J]; ring
  simp only [heval, isingSpin_true, isingSpin_false, Complex.ofReal_one, Complex.ofReal_neg]
  have h1 : -(1 : ℂ) * (-(c : ℂ) * (1 * 1) - h * (1 + 1)) = (c : ℂ) + 2 * h := by ring
  have h2 : -(1 : ℂ) * (-(c : ℂ) * (1 * -1) - h * (1 + -1)) = -(c : ℂ) := by ring
  have h3 : -(1 : ℂ) * (-(c : ℂ) * (-1 * 1) - h * (-1 + 1)) = -(c : ℂ) := by ring
  have h4 : -(1 : ℂ) * (-(c : ℂ) * (-1 * -1) - h * (-1 + -1)) = (c : ℂ) - 2 * h := by ring
  rw [h1, h2, h3, h4, Complex.exp_add, Complex.exp_sub, Complex.cosh]
  have hexp : Complex.exp (2 * h) ≠ 0 := Complex.exp_ne_zero (2 * h)
  have hinv : Complex.exp (-(2 * h)) = (Complex.exp (2 * h))⁻¹ := Complex.exp_neg (2 * h)
  rw [hinv]
  field_simp
  ring

/-- **Positive Ferromagnetic Two-Site Lee–Yang Witness**: on `Fin 2` with the complete-graph
coupling `J = (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ` and `β = 1`, the partition function equals
`2 * exp 1 * cosh (2 * h) + 2 * exp (-1)`, is nonzero at `h = 1`, and vanishes at the explicit
purely imaginary field `h₀ = (Real.arccos (-Real.exp (-2)) / 2 : ℂ) * Complex.I`. -/
theorem exists_leeYang_twoSite_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ
    let h₀ : ℂ := ((Real.arccos (-Real.exp (-2)) / 2 : ℝ) : ℂ) * Complex.I
    IsFerromagnetic J ∧ (∀ i j, J i j = J j i) ∧
      (∀ h : ℂ, complexIsingPartition 1 J (fun _ ↦ h) =
        2 * Complex.exp 1 * Complex.cosh (2 * h) + 2 * Complex.exp (-1)) ∧
      complexIsingPartition 1 J (fun _ ↦ 1) ≠ 0 ∧
      h₀.re = 0 ∧ complexIsingPartition 1 J (fun _ ↦ h₀) = 0 := by
  intro J h₀
  have hJeq : J = Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) := by
    ext i j; by_cases hij : i = j <;> simp [J, hij]
  have hferro : IsFerromagnetic J := by rw [hJeq]; intro i j hij; simp [hij]
  have hsym : ∀ i j, J i j = J j i := by
    rw [hJeq]; intro i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hform : ∀ h : ℂ, complexIsingPartition 1 J (fun _ ↦ h) =
      2 * Complex.exp 1 * Complex.cosh (2 * h) + 2 * Complex.exp (-1) := fun h ↦ by
    rw [hJeq]; simpa using complexIsingPartition_finTwo_formula 1 h
  have hne : complexIsingPartition 1 J (fun _ ↦ 1) ≠ 0 :=
    complexIsingPartition_ne_zero_of_re_pos zero_le_one hsym hferro (fun _ ↦ by norm_num)
  have hzero : complexIsingPartition 1 J (fun _ ↦ h₀) = 0 := by
    rw [hform]
    have h2 : 2 * h₀ = ((Real.arccos (-Real.exp (-2)) : ℝ) : ℂ) * Complex.I := by
      simp only [h₀]; push_cast; ring
    have hbound1 : -1 ≤ -Real.exp (-2) := by
      have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num); linarith
    have hbound2 : -Real.exp (-2) ≤ 1 := by
      have : 0 < Real.exp (-2) := Real.exp_pos _; linarith
    rw [h2, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_arccos hbound1 hbound2]
    push_cast
    calc
      2 * Complex.exp 1 * -(Complex.exp (-2)) + 2 * Complex.exp (-1)
        = -(2 * (Complex.exp 1 * Complex.exp (-2))) + 2 * Complex.exp (-1) := by ring
      _ = -(2 * Complex.exp (1 + (-2))) + 2 * Complex.exp (-1) := by rw [← Complex.exp_add]
      _ = 0 := by norm_num
  exact ⟨hferro, hsym, hform, hne, by simp [h₀], hzero⟩

/-- **Antiferromagnetic Sharpness Counterexample**: on `Fin 2` with antiferromagnetic coupling
`J_af` (`J_af 0 1 = J_af 1 0 = -1`) and `β = 1`, there exists an explicit complex external field
`h₀ = Real.arcosh (Real.exp 2) / 2 + (Real.pi / 2) * Complex.I` strictly inside the right
half-plane `0 < h₀.re` at which `complexIsingPartition 1 J_af (fun _ ↦ h₀) = 0`. -/
theorem exists_antiferromagnetic_leeYang_violation :
    let J_af : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j ↦ if i = j then 0 else (-1 : ℝ))
    let h₀ : ℂ := ((Real.arcosh (Real.exp 2) / 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
    ¬ IsFerromagnetic J_af ∧ 0 < h₀.re ∧ complexIsingPartition 1 J_af (fun _ ↦ h₀) = 0 := by
  intro J_af h₀
  have hnot : ¬ IsFerromagnetic J_af := fun h ↦ by
    have h01 := h 0 1 (by decide); norm_num [J_af] at h01
  have hre : 0 < h₀.re := by
    have har : 0 < Real.arcosh (Real.exp 2) :=
      Real.arcosh_pos (Real.one_lt_exp_iff.mpr (by norm_num))
    have hre_eq : h₀.re = Real.arcosh (Real.exp 2) / 2 := by simp [h₀]
    linarith
  have hzero : complexIsingPartition 1 J_af (fun _ ↦ h₀) = 0 := by
    have hform := complexIsingPartition_finTwo_formula (-1) h₀
    dsimp only at hform
    rw [hform]
    have h2 : 2 * h₀ = (Real.arcosh (Real.exp 2) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      simp only [h₀]; push_cast; ring
    have h1le : 1 ≤ Real.exp 2 := (Real.one_lt_exp_iff.mpr (by norm_num)).le
    rw [h2, Complex.cosh_add_pi_mul_I, ← Complex.ofReal_cosh, Real.cosh_arcosh h1le]
    push_cast
    calc
      2 * Complex.exp (-1) * -(Complex.exp 2) + 2 * Complex.exp (- -1)
        = -(2 * (Complex.exp (-1) * Complex.exp 2)) + 2 * Complex.exp 1 := by
          rw [neg_neg]
          ring
      _ = -(2 * Complex.exp (-1 + 2)) + 2 * Complex.exp 1 := by rw [← Complex.exp_add]
      _ = 0 := by norm_num
  exact ⟨hnot, hre, hzero⟩

end Witnesses

end ProbabilityTheory
