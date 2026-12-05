module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Finite.Trace

/-!
# Subspace Polynomials, Quotient Parity-Check Polynomials, and Trace Repair for Reed–Solomon Codes

This module develops the algebraic and coding-theoretic machinery for trace-based linear repair of
Reed–Solomon evaluation codes over finite field extensions $K / B$ under standard Lean axioms:

1. **Subspace polynomial linear coefficient, quotient polynomials, and image subspace**:
   For a $B$-linear subspace $W \le K$, we define its linear coefficient
   `InformationTheory.subspacePolynomialLinearCoeff W` ($[X^1] P_W(X)$), prove the sign identity
   $(-1)^{|W| - 1} = 1$ in $K$ across all characteristics, identify the linear coefficient with
   the literal product $\prod_{w \in W \setminus \{0\}} w \neq 0$, introduce the quotient
   parity-check polynomials `InformationTheory.subspacePolynomialQuot W u β` satisfying
   $(X - \beta)\, Q_{W, u, \beta}(X) = P_W(u(X - \beta))$, and define the $B$-linear image
   subspace `InformationTheory.subspacePolynomialRange W` of dimension $[K : B] - \dim_B W$.
2. **Trace reconstruction and Reed–Solomon subspace-polynomial repair**:
   Using trace-dual bases (`InformationTheory.trace_eq_sum_traceDual`) and the barycentric
   Euler–Jacobi vanishing identity (`InformationTheory.grsNodalUnit_mul_eval_eq_neg_sum`), we
   establish the Guruswami–Wootters / Dau–Milenkovic subspace-polynomial trace repair identity
   (`InformationTheory.subspacePolynomialRepair_trace_identity`) and explicit evaluation recovery
   (`InformationTheory.subspacePolynomialRepair_reconstruction`).
3. **Linear repair evaluation matrices**:
   We define $B$-linear repair evaluation matrices (`InformationTheory.IsLinearRepairEvalMatrix`)
   and prove that subspace-polynomial repair produces valid evaluation matrices of bandwidth
   $(|I| - 1)([K : B] - \dim_B W)$ (`InformationTheory.isLinearRepairEvalMatrix_subspaceRepair`).
4. **Concrete witnesses**:
   Explicit verification over $\mathbb{F}_9 / \mathbb{F}_3$ (`GaloisField 3 2` over `ZMod 3`) for
   both $\perp$ and a $1$-dimensional subspace demonstrating the $+1$ sign in
   $\prod_{w \in W \setminus \{0\}} w$, and an explicit $[4, 2]_{\mathbb{F}_4}$ repair evaluation
   matrix over $\mathbb{F}_2$ (`GaloisField 2 2` over `ZMod 2`) achieving bandwidth $3$.

## Main declarations

* `InformationTheory.subspacePolynomialLinearCoeff`,
  `InformationTheory.neg_one_pow_card_sub_one_eq_one`,
  `InformationTheory.subspacePolynomialLinearCoeff_eq_prod`,
  `InformationTheory.subspacePolynomialLinearCoeff_ne_zero`
* `InformationTheory.subspacePolynomialQuot`,
  `InformationTheory.X_sub_C_mul_subspacePolynomialQuot`,
  `InformationTheory.eval_subspacePolynomialQuot_self`,
  `InformationTheory.mul_eval_subspacePolynomialQuot`,
  `InformationTheory.eval_subspacePolynomialQuot_of_ne`,
  `InformationTheory.natDegree_subspacePolynomialQuot`,
  `InformationTheory.degree_subspacePolynomialQuot_lt`
* `InformationTheory.subspacePolynomialRange`,
  `InformationTheory.mem_subspacePolynomialRange`,
  `InformationTheory.finrank_subspacePolynomialRange`
* `InformationTheory.trace_eq_sum_traceDual`,
  `InformationTheory.grsNodalUnit_mul_eval_eq_neg_sum`,
  `InformationTheory.subspacePolynomialRepair_trace_identity`,
  `InformationTheory.subspacePolynomialRepair_reconstruction`
* `InformationTheory.IsLinearRepairEvalMatrix`,
  `InformationTheory.isLinearRepairEvalMatrix_subspaceRepair`
* `InformationTheory.subspacePolynomialLinearCoeff_bot_galoisField_three_two`,
  `InformationTheory.finrank_span_one_galoisField_three_two`,
  `InformationTheory.subspacePolynomialLinearCoeff_span_one_galoisField_three_two`,
  `InformationTheory.exists_isLinearRepairEvalMatrix_galoisField_two_two`
-/

public section

open Polynomial TauCeti

namespace InformationTheory

/-! ### Subspace Polynomial Linear Coefficient, Quotient Polynomials, and Range Subspace -/

section SubspacePolynomialLinearCoeff

variable {B K : Type*} [Field B] [Finite B] [Field K] [Algebra B K]

/-- The linear coefficient $[X^1] P_W(X) \in K$ of the subspace polynomial $P_W$ of a
finite-dimensional $B$-linear subspace $W \le K$. -/
noncomputable def subspacePolynomialLinearCoeff (W : Submodule B K) [Module.Finite B W] : K :=
  W.subspacePolynomial.coeff 1

/-- Definitional unfolding of `subspacePolynomialLinearCoeff`. -/
theorem subspacePolynomialLinearCoeff_def (W : Submodule B K) [Module.Finite B W] :
    subspacePolynomialLinearCoeff W = W.subspacePolynomial.coeff 1 := by rfl

/-- Coefficient evaluation lemma for `subspacePolynomialLinearCoeff`. -/
@[simp, grind =]
theorem subspacePolynomialLinearCoeff_apply (W : Submodule B K) [Module.Finite B W] :
    subspacePolynomialLinearCoeff W = W.subspacePolynomial.coeff 1 := by rfl

/-- In any field extension $K / B$ over a finite field $B$, the sign $(-1)^{|W| - 1} \in K$
equals $1$ for every finite $B$-linear subspace $W \le K$. -/
theorem neg_one_pow_card_sub_one_eq_one (W : Submodule B K) [Fintype W] :
    (-1 : K) ^ (Fintype.card W - 1) = 1 := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  by_cases h2 : (2 : K) = 0
  · have hneg : (-1 : K) = 1 := by
      rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]
    rw [hneg, one_pow]
  · have h2B : (2 : B) ≠ 0 := fun h ↦
      h2 (by simpa only [map_ofNat, map_zero] using congrArg (algebraMap B K) h)
    have hcharB : ringChar B ≠ 2 := fun h ↦ by
      have hdvd : ringChar B ∣ 2 := h ▸ dvd_rfl
      exact h2B ((ringChar.spec B 2).mpr hdvd)
    have hoddB : Odd (Fintype.card B) := by
      rw [Nat.odd_iff]
      exact FiniteField.odd_card_of_char_ne_two hcharB
    have hoddW : Odd (Fintype.card W) := by
      rw [Module.card_eq_pow_finrank (K := B) (V := W)]
      exact hoddB.pow
    obtain ⟨m, hm⟩ := hoddW
    rw [hm, Nat.add_sub_cancel, pow_mul, neg_one_sq, one_pow]

/-- The linear coefficient $[X^1] P_W(X)$ equals the literal product
$\prod_{w \in W \setminus \{0\}} w$ of all nonzero elements of $W$ in $K$. -/
theorem subspacePolynomialLinearCoeff_eq_prod [DecidableEq K]
    (W : Submodule B K) [Fintype W] :
    subspacePolynomialLinearCoeff W = ∏ w : {w : W // (w : K) ≠ 0}, (w.1 : K) := by
  classical
  have hprod : W.subspacePolynomial =
      X * ∏ w ∈ (Finset.univ : Finset W).erase 0, (X - C (w : K)) := by
    rw [Submodule.subspacePolynomial_eq_prod W,
      ← Finset.mul_prod_erase Finset.univ (fun w : W ↦ X - C (w : K)) (Finset.mem_univ 0)]
    simp
  rw [subspacePolynomialLinearCoeff_def, hprod, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  rw [Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ (0 : W)), Finset.card_univ,
    neg_one_pow_card_sub_one_eq_one W, one_mul]
  let e : {w : W // w ∈ (Finset.univ : Finset W).erase 0} ≃ {w : W // (w : K) ≠ 0} :=
    { toFun := fun w ↦ ⟨w.1, Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase w.2)⟩
      invFun := fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mp w.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.prod_coe_sort ((Finset.univ : Finset W).erase 0)]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- The linear coefficient $[X^1] P_W(X)$ of the subspace polynomial of any finite-dimensional
$B$-subspace $W \le K$ is nonzero. -/
theorem subspacePolynomialLinearCoeff_ne_zero (W : Submodule B K) [Module.Finite B W] :
    subspacePolynomialLinearCoeff W ≠ 0 := by
  classical
  have : Finite W := Module.finite_of_finite B
  let _ : Fintype W := Fintype.ofFinite W
  rw [subspacePolynomialLinearCoeff_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun w _ ↦ w.2

private lemma X_mul_divX_subspacePolynomial (W : Submodule B K) [Module.Finite B W] :
    X * W.subspacePolynomial.divX = W.subspacePolynomial := by
  have h0 : W.subspacePolynomial.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, Submodule.eval_subspacePolynomial_eq_zero_iff]
    exact W.zero_mem
  have h := X_mul_divX_add W.subspacePolynomial
  rwa [h0, C_0, add_zero] at h

/-- The subspace quotient polynomial $Q_{W, u, \beta}(X) \in K[X]$ associated to a
finite-dimensional $B$-subspace $W \le K$ and parameters $u, \beta \in K$, satisfying
$(X - \beta)\, Q_{W, u, \beta}(X) = P_W(u(X - \beta))$. -/
noncomputable def subspacePolynomialQuot (W : Submodule B K) [Module.Finite B W]
    (u β : K) : K[X] :=
  C u * (W.subspacePolynomial.divX.comp (C u * (X - C β)))

/-- Definitional unfolding of `subspacePolynomialQuot`. -/
theorem subspacePolynomialQuot_def (W : Submodule B K) [Module.Finite B W] (u β : K) :
    subspacePolynomialQuot W u β =
      C u * (W.subspacePolynomial.divX.comp (C u * (X - C β))) := by rfl

/-- Fundamental polynomial identity $(X - \beta)\, Q_{W, u, \beta}(X) = P_W(u(X - \beta))$. -/
theorem X_sub_C_mul_subspacePolynomialQuot (W : Submodule B K) [Module.Finite B W] (u β : K) :
    (X - C β) * subspacePolynomialQuot W u β =
      W.subspacePolynomial.comp (C u * (X - C β)) := by
  have h1 : (X - C β) * subspacePolynomialQuot W u β =
      (X.comp (C u * (X - C β))) * (W.subspacePolynomial.divX.comp (C u * (X - C β))) := by
    rw [subspacePolynomialQuot_def, X_comp]
    ring
  rw [h1, ← mul_comp, X_mul_divX_subspacePolynomial]

/-- Evaluating the quotient polynomial $Q_{W, u, \beta}$ at $\beta$ yields $u \cdot l_0(W)$. -/
@[simp, grind =]
theorem eval_subspacePolynomialQuot_self (W : Submodule B K) [Module.Finite B W] (u β : K) :
    (subspacePolynomialQuot W u β).eval β = u * subspacePolynomialLinearCoeff W := by
  rw [subspacePolynomialQuot_def, eval_mul, eval_C, eval_comp]
  simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero]
  rw [← coeff_zero_eq_eval_zero, ← coeff_X_mul, X_mul_divX_subspacePolynomial,
    subspacePolynomialLinearCoeff_def]

/-- Product identity $(\alpha - \beta)\, Q_{W, u, \beta}(\alpha) = P_W(u(\alpha - \beta))$ for all
$\alpha, \beta \in K$. -/
theorem mul_eval_subspacePolynomialQuot (W : Submodule B K) [Module.Finite B W] (u α β : K) :
    (α - β) * (subspacePolynomialQuot W u β).eval α =
      W.subspacePolynomial.eval (u * (α - β)) := by
  have h := congrArg (Polynomial.eval α) (X_sub_C_mul_subspacePolynomialQuot W u β)
  simpa [eval_mul, eval_sub, eval_X, eval_C, eval_comp] using h

/-- Evaluating the quotient polynomial $Q_{W, u, \beta}$ at any $\alpha \neq \beta$ yields
$P_W(u(\alpha - \beta)) / (\alpha - \beta)$. -/
theorem eval_subspacePolynomialQuot_of_ne (W : Submodule B K) [Module.Finite B W]
    (u : K) {α β : K} (hαβ : α ≠ β) :
    (subspacePolynomialQuot W u β).eval α =
      W.subspacePolynomial.eval (u * (α - β)) / (α - β) := by
  have hne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  exact eq_div_of_mul_eq hne ((mul_comm _ _).trans (mul_eval_subspacePolynomialQuot W u α β))

end SubspacePolynomialLinearCoeff

section SubspacePolynomialQuotDegreeAndRange

variable {B K : Type*} [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]

/-- Whenever $u \neq 0$, the quotient polynomial $Q_{W, u, \beta}$ has natural degree
$|B|^{\dim_B W} - 1$. -/
theorem natDegree_subspacePolynomialQuot (W : Submodule B K) {u : K} (hu : u ≠ 0) (β : K) :
    (subspacePolynomialQuot W u β).natDegree = Fintype.card B ^ Module.finrank B W - 1 := by
  have hPmon : W.subspacePolynomial.Monic := Submodule.monic_subspacePolynomial W
  have hPne : W.subspacePolynomial ≠ 0 := hPmon.ne_zero
  have hPdeg : W.subspacePolynomial.natDegree = Fintype.card B ^ Module.finrank B W := by
    rw [Submodule.natDegree_subspacePolynomial W, Nat.card_eq_fintype_card]
  have hdivNe : W.subspacePolynomial.divX ≠ 0 := fun h ↦ by
    have h0 := X_mul_divX_subspacePolynomial W
    rw [h, mul_zero] at h0
    exact hPne h0.symm
  have hdivDeg : W.subspacePolynomial.divX.natDegree =
      Fintype.card B ^ Module.finrank B W - 1 := by
    have hmul : (X * W.subspacePolynomial.divX).natDegree =
        W.subspacePolynomial.divX.natDegree + 1 := natDegree_X_mul hdivNe
    rw [X_mul_divX_subspacePolynomial, hPdeg] at hmul
    omega
  have hlinDeg : (C u * (X - C β)).natDegree = 1 := by
    rw [natDegree_C_mul hu, natDegree_sub_C, natDegree_X]
  rw [subspacePolynomialQuot_def, natDegree_C_mul hu, natDegree_comp, hdivDeg, hlinDeg, mul_one]

/-- Whenever $u \neq 0$, the degree of $Q_{W, u, \beta}$ is strictly less than $|B|^{\dim_B W}$. -/
theorem degree_subspacePolynomialQuot_lt (W : Submodule B K) {u : K} (hu : u ≠ 0) (β : K) :
    (subspacePolynomialQuot W u β).degree < Fintype.card B ^ Module.finrank B W := by
  refine degree_le_natDegree.trans_lt ?_
  rw [natDegree_subspacePolynomialQuot W hu β, ← Nat.cast_pow, Nat.cast_lt]
  have hpos : 0 < Fintype.card B ^ Module.finrank B W := pow_pos Fintype.card_pos _
  omega

/-- The $B$-linear image subspace $\mathrm{Im}_B(P_W) = \{P_W(x) : x \in K\} \le K$. -/
noncomputable def subspacePolynomialRange (W : Submodule B K) : Submodule B K :=
  LinearMap.range (Submodule.isQLinearized_subspacePolynomial W).evalLinearMap

/-- Definitional unfolding of `subspacePolynomialRange`. -/
theorem subspacePolynomialRange_def (W : Submodule B K) :
    subspacePolynomialRange W =
      LinearMap.range (Submodule.isQLinearized_subspacePolynomial W).evalLinearMap := by rfl

/-- Membership characterization for `subspacePolynomialRange`. -/
@[simp, grind =]
theorem mem_subspacePolynomialRange (W : Submodule B K) {y : K} :
    y ∈ subspacePolynomialRange W ↔ ∃ x : K, W.subspacePolynomial.eval x = y := by
  rw [subspacePolynomialRange_def, LinearMap.mem_range]
  simp

/-- The $B$-dimension of $\mathrm{Im}_B(P_W)$ equals $[K : B] - \dim_B W$. -/
theorem finrank_subspacePolynomialRange (W : Submodule B K) :
    Module.finrank B (subspacePolynomialRange W) = Module.finrank B K - Module.finrank B W := by
  let T := (Submodule.isQLinearized_subspacePolynomial W).evalLinearMap
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hker : LinearMap.ker T = W := by
    rw [← IsQLinearized.rootSubmodule_def, Submodule.rootSubmodule_subspacePolynomial W]
  rw [← subspacePolynomialRange_def, hker] at hrk
  omega

end SubspacePolynomialQuotDegreeAndRange

/-! ### Trace Reconstruction and Reed–Solomon Subspace-Polynomial Repair -/

section TraceRepair

/-- Trace-dual basis reconstruction identity: for any finite separable field extension $K / B$ and
any $B$-basis $u$ of $K$, every $x \in K$ expands as
$x = \sum_i \mathrm{Tr}_{K / B}(u_i x)\, \widetilde{u}_i$. -/
theorem trace_eq_sum_traceDual {B K ιB : Type*} [Field B] [Field K] [Algebra B K]
    [FiniteDimensional B K] [Algebra.IsSeparable B K] [Fintype ιB] [DecidableEq ιB]
    (u : Module.Basis ιB B K) (x : K) :
    ∑ i : ιB, Algebra.trace B K (u i * x) • u.traceDual i = x := by
  have hsum : ∑ i : ιB, (u.traceDual).repr x i • u.traceDual i = x := by
    simpa [Finsupp.sum_fintype] using (u.traceDual).sum_repr x
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsum
  rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm]

/-- Barycentric Euler–Jacobi single-coordinate isolation identity for polynomials
$f \in K[X]_{< k}$ and $r \in K[X]_{< n - k}$. -/
theorem grsNodalUnit_mul_eval_eq_neg_sum {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α) (jStar : ι) {k : ℕ} {f r : K[X]}
    (hf : f ∈ Polynomial.degreeLT K k) (hr : r ∈ Polynomial.degreeLT K (Fintype.card ι - k)) :
    (grsNodalUnit hα jStar : K) * r.eval (α jStar) * f.eval (α jStar) =
      - ∑ j ∈ Finset.univ.erase jStar,
        (grsNodalUnit hα j : K) * r.eval (α j) * f.eval (α j) := by
  have hdeg : (r * f).degree < ↑(Fintype.card ι - 1) := by
    by_cases hrf : r * f = 0
    · rw [hrf, degree_zero]
      exact WithBot.bot_lt_coe _
    · have hr0 : r ≠ 0 := left_ne_zero_of_mul hrf
      have hf0 : f ≠ 0 := right_ne_zero_of_mul hrf
      have hdr : r.natDegree < Fintype.card ι - k :=
        (natDegree_lt_iff_degree_lt hr0).mpr (mem_degreeLT.mp hr)
      have hdf : f.natDegree < k :=
        (natDegree_lt_iff_degree_lt hf0).mpr (mem_degreeLT.mp hf)
      rw [degree_eq_natDegree hrf, natDegree_mul hr0 hf0]
      exact Nat.cast_lt.mpr (by omega)
  have hzero := sum_grsNodalUnit_mul_eval_eq_zero hα hdeg
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jStar)] at hzero
  have hsplit :
      (grsNodalUnit hα jStar : K) * (r * f).eval (α jStar) +
        ∑ j ∈ Finset.univ.erase jStar, (grsNodalUnit hα j : K) * (r * f).eval (α j) = 0 := hzero
  simp only [eval_mul, ← mul_assoc] at hsplit
  exact eq_neg_of_add_eq_zero_left hsplit

/-- **Subspace-polynomial trace repair identity**: for any $B$-subspace $W \le K$ with
$|B|^{\dim_B W} \le |I| - k$, basis $u$ of $K / B$, basis $\chi$ of $\mathrm{Im}_B(P_W)$, target
coordinate $j^*$, and message polynomial $f \in K[X]_{< k}$, the trace
$\mathrm{Tr}_{K/B}(u_i\, l_0(W)\, w_{j^*}(\alpha)\, f(\alpha(j^*)))$ equals an explicit
$B$-linear combination of the $(|I| - 1)([K : B] - \dim_B W)$ helper traces downloaded from
$I \setminus \{j^*\}$. -/
theorem subspacePolynomialRepair_trace_identity {B K ι ιB ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιV]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {k : ℕ}
    (hk : Fintype.card B ^ Module.finrank B W ≤ Fintype.card ι - k)
    (u : Module.Basis ιB B K)
    (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) {f : K[X]} (hf : f ∈ Polynomial.degreeLT K k) (i : ιB) :
    Algebra.trace B K
        (u i * subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) * f.eval (α jStar)) =
      - ∑ j ∈ Finset.univ.erase jStar, ∑ h : ιV,
        (χ.repr ⟨W.subspacePolynomial.eval (u i * (α j - α jStar)),
          (mem_subspacePolynomialRange W).mpr ⟨_, rfl⟩⟩) h *
          Algebra.trace B K
            (((χ h : K) * (grsNodalUnit hα j : K) / (α j - α jStar)) * f.eval (α j)) := by
  let r : K[X] := subspacePolynomialQuot W (u i) (α jStar)
  have hr_deg : r ∈ Polynomial.degreeLT K (Fintype.card ι - k) := by
    rw [mem_degreeLT]
    exact (degree_subspacePolynomialQuot_lt W (u.ne_zero i) (α jStar)).trans_le
      (Nat.cast_le.mpr hk)
  have hiso := grsNodalUnit_mul_eval_eq_neg_sum hα jStar hf hr_deg
  have hlhs :
      u i * subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) * f.eval (α jStar) =
        (grsNodalUnit hα jStar : K) * r.eval (α jStar) * f.eval (α jStar) := by
    dsimp [r]
    rw [eval_subspacePolynomialQuot_self]
    ring
  rw [hlhs, hiso, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjne : j ≠ jStar := Finset.ne_of_mem_erase hj
  have hrj : r.eval (α j) =
      W.subspacePolynomial.eval (u i * (α j - α jStar)) / (α j - α jStar) :=
    eval_subspacePolynomialQuot_of_ne W (u i) (hα.ne hjne)
  let y : subspacePolynomialRange W :=
    ⟨W.subspacePolynomial.eval (u i * (α j - α jStar)),
      (mem_subspacePolynomialRange W).mpr ⟨_, rfl⟩⟩
  have hy : W.subspacePolynomial.eval (u i * (α j - α jStar)) =
      ∑ h : ιV, (χ.repr y) h • (χ h : K) := by
    have hsum : ∑ h : ιV, (χ.repr y) h • χ h = y := by
      simp
    have hval : ((∑ h : ιV, (χ.repr y) h • χ h : subspacePolynomialRange W) : K) = (y : K) :=
      congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at hval
    exact hval.symm
  have hterm :
      (grsNodalUnit hα j : K) * r.eval (α j) * f.eval (α j) =
        ∑ h : ιV, (χ.repr y) h •
          (((χ h : K) * (grsNodalUnit hα j : K) / (α j - α jStar)) * f.eval (α j)) := by
    rw [hrj, hy, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, div_eq_mul_inv]
    ring
  rw [hterm, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul]

/-- **Subspace-polynomial trace repair reconstruction**: recovers the erased evaluation
$f(\alpha(j^*))$ explicitly from the $(|I| - 1)([K : B] - \dim_B W)$ downloaded helper traces via
the trace-dual basis of the rescaled basis $u$. -/
theorem subspacePolynomialRepair_reconstruction {B K ι ιB ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype ιV]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {k : ℕ}
    (hk : Fintype.card B ^ Module.finrank B W ≤ Fintype.card ι - k)
    (u : Module.Basis ιB B K)
    (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) {f : K[X]} (hf : f ∈ Polynomial.degreeLT K k) :
    f.eval (α jStar) =
      - ∑ i : ιB, ∑ j ∈ Finset.univ.erase jStar, ∑ h : ιV,
        ((χ.repr ⟨W.subspacePolynomial.eval (u i * (α j - α jStar)),
          (mem_subspacePolynomialRange W).mpr ⟨_, rfl⟩⟩) h *
          Algebra.trace B K
            (((χ h : K) * (grsNodalUnit hα j : K) / (α j - α jStar)) * f.eval (α j))) •
          (Units.mk0 (subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K))
            (mul_ne_zero (subspacePolynomialLinearCoeff_ne_zero W)
              (grsNodalUnit hα jStar).ne_zero) • u).traceDual i := by
  let cUnit : Kˣ := Units.mk0 (subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K))
    (mul_ne_zero (subspacePolynomialLinearCoeff_ne_zero W) (grsNodalUnit hα jStar).ne_zero)
  have hrec := trace_eq_sum_traceDual (cUnit • u) (f.eval (α jStar))
  rw [← hrec, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (cUnit • u) i * f.eval (α jStar) =
      u i * subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) * f.eval (α jStar) := by
    change cUnit • u i * f.eval (α jStar) = _
    rw [Units.smul_def, smul_eq_mul]
    dsimp [cUnit]
    ring
  rw [hmul, subspacePolynomialRepair_trace_identity hα W hk u χ jStar hf i, neg_smul]
  simp only [Finset.sum_smul]
  rfl

end TraceRepair

/-! ### Linear Repair Evaluation Matrices -/

section LinearRepairMatrix

/-- A matrix $M \in K^{I \times \kappa}$ is a **$B$-linear repair evaluation matrix** for coordinate
$j^* \in I$ of a linear code $C \le K^I$ with bandwidth $b \in \mathbb{N}$ if:
(1) every column of $M$ belongs to $C^\perp$;
(2) row $j^*$ spans $K$ over $B$ ($\dim_B \mathrm{span}_B \{M_{j^*, i} : i \in \kappa\} = [K : B]$);
(3) the helper row dimensions sum to $b$:
    $\sum_{j \in I \setminus \{j^*\}} \dim_B \mathrm{span}_B \{M_{j, i} : i \in \kappa\} = b$. -/
def IsLinearRepairEvalMatrix {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (C : LinearCode K ι) (B : Type*) [Field B] [Algebra B K] (jStar : ι)
    {κ : Type*} (M : Matrix ι κ K) (b : ℕ) : Prop :=
  (∀ i : κ, (fun j : ι ↦ M j i) ∈ Submodule.euclideanDual C) ∧
    Module.finrank B (Submodule.span B (Set.range (M jStar))) = Module.finrank B K ∧
    ∑ j ∈ Finset.univ.erase jStar,
      Module.finrank B (Submodule.span B (Set.range (M j))) = b

/-- Definitional unfolding of `IsLinearRepairEvalMatrix`. -/
theorem isLinearRepairEvalMatrix_def {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (C : LinearCode K ι) (B : Type*) [Field B] [Algebra B K] (jStar : ι)
    {κ : Type*} (M : Matrix ι κ K) (b : ℕ) :
    IsLinearRepairEvalMatrix C B jStar M b =
      ((∀ i : κ, (fun j : ι ↦ M j i) ∈ Submodule.euclideanDual C) ∧
        Module.finrank B (Submodule.span B (Set.range (M jStar))) = Module.finrank B K ∧
        ∑ j ∈ Finset.univ.erase jStar,
          Module.finrank B (Submodule.span B (Set.range (M j))) = b) := by rfl

/-- Equivalence characterization of `IsLinearRepairEvalMatrix`. -/
@[simp, grind =]
theorem isLinearRepairEvalMatrix_iff {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {C : LinearCode K ι} {B : Type*} [Field B] [Algebra B K] {jStar : ι}
    {κ : Type*} {M : Matrix ι κ K} {b : ℕ} :
    IsLinearRepairEvalMatrix C B jStar M b ↔
      (∀ i : κ, (fun j : ι ↦ M j i) ∈ Submodule.euclideanDual C) ∧
        Module.finrank B (Submodule.span B (Set.range (M jStar))) = Module.finrank B K ∧
        ∑ j ∈ Finset.univ.erase jStar,
          Module.finrank B (Submodule.span B (Set.range (M j))) = b := Iff.rfl

private noncomputable def mulScalarLinearEquiv (B K : Type*) [Field B] [Field K] [Algebra B K]
    {c : K} (hc : c ≠ 0) : K ≃ₗ[B] K where
  toFun x := c * x
  map_add' x y := mul_add c x y
  map_smul' r x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    ring
  invFun x := c⁻¹ * x
  left_inv x := by simp [hc]
  right_inv x := by simp [hc]

private lemma span_range_comp_linearEquiv {B K ιB : Type*} [Field B] [Field K] [Algebra B K]
    (u : ιB → K) (φ : K ≃ₗ[B] K) :
    Submodule.span B (Set.range (fun i ↦ φ (u i))) =
      (Submodule.span B (Set.range u)).map φ.toLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-- Subspace-polynomial trace repair constructs an explicit $B$-linear repair evaluation matrix for
$\mathrm{RS}(\alpha, k')$ of bandwidth $(|I| - 1)([K : B] - \dim_B W)$ whenever
$|B|^{\dim_B W} \le |I| - k'$. -/
theorem isLinearRepairEvalMatrix_subspaceRepair {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {k' : ℕ}
    (hk' : Fintype.card B ^ Module.finrank B W ≤ Fintype.card ι - k')
    (u : Module.Basis ιB B K) (jStar : ι) :
    IsLinearRepairEvalMatrix (reedSolomonCode α k') B jStar
      (Matrix.of fun j : ι ↦ fun i : ιB ↦
        (grsNodalUnit hα j : K) * (subspacePolynomialQuot W (u i) (α jStar)).eval (α j))
      ((Fintype.card ι - 1) * (Module.finrank B K - Module.finrank B W)) := by
  let M : Matrix ι ιB K := Matrix.of fun j : ι ↦ fun i : ιB ↦
    (grsNodalUnit hα j : K) * (subspacePolynomialQuot W (u i) (α jStar)).eval (α j)
  have hqpow : 1 ≤ Fintype.card B ^ Module.finrank B W :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have hk'le : k' ≤ Fintype.card ι := by omega
  change IsLinearRepairEvalMatrix (reedSolomonCode α k') B jStar M _
  rw [isLinearRepairEvalMatrix_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [euclideanDual_reedSolomonCode hα hk'le, mem_grsCode]
    refine ⟨subspacePolynomialQuot W (u i) (α jStar), ?_, fun j ↦ rfl⟩
    rw [mem_degreeLT]
    exact (degree_subspacePolynomialQuot_lt W (u.ne_zero i) (α jStar)).trans_le
      (Nat.cast_le.mpr hk')
  · let c : K := subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K)
    have hc : c ≠ 0 :=
      mul_ne_zero (subspacePolynomialLinearCoeff_ne_zero W) (grsNodalUnit hα jStar).ne_zero
    let φ := mulScalarLinearEquiv B K hc
    have hrow : Set.range (M jStar) = Set.range (fun i : ιB ↦ φ (u i)) := by
      ext x
      simp only [Set.mem_range, M, Matrix.of_apply, eval_subspacePolynomialQuot_self, φ,
        mulScalarLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, c]
      exact exists_congr fun i ↦ by ring_nf
    rw [hrow, span_range_comp_linearEquiv u φ, u.span_eq, Submodule.map_top,
      LinearEquiv.range, finrank_top]
  · have hrow_dim : ∀ j ∈ Finset.univ.erase jStar,
        Module.finrank B (Submodule.span B (Set.range (M j))) =
          Module.finrank B K - Module.finrank B W := by
      intro j hj
      have hjne : j ≠ jStar := Finset.ne_of_mem_erase hj
      have hdiff : α j - α jStar ≠ 0 := sub_ne_zero.mpr (hα.ne hjne)
      let γ : K := (grsNodalUnit hα j : K) / (α j - α jStar)
      have hγ : γ ≠ 0 := div_ne_zero (grsNodalUnit hα j).ne_zero hdiff
      let ψ := mulScalarLinearEquiv B K hγ
      let δ := mulScalarLinearEquiv B K hdiff
      have hrow : Set.range (M j) =
          Set.range (fun i : ιB ↦ ψ (W.subspacePolynomial.eval (δ (u i)))) := by
        ext x
        simp only [Set.mem_range, M, Matrix.of_apply, ψ, δ, γ, mulScalarLinearEquiv,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        refine exists_congr fun i ↦ ?_
        rw [eval_subspacePolynomialQuot_of_ne W (u i) (hα.ne hjne),
          mul_comm (u i) (α j - α jStar)]
        ring_nf
      have hspan_δ : Submodule.span B (Set.range (fun i : ιB ↦ δ (u i))) = ⊤ := by
        rw [span_range_comp_linearEquiv u δ, u.span_eq, Submodule.map_top, LinearEquiv.range]
      have hspan_W :
          Submodule.span B (Set.range (fun i : ιB ↦ W.subspacePolynomial.eval (δ (u i)))) =
            subspacePolynomialRange W := by
        let T := (Submodule.isQLinearized_subspacePolynomial W).evalLinearMap
        have hrange_T : Set.range (fun i : ιB ↦ W.subspacePolynomial.eval (δ (u i))) =
            T '' Set.range (fun i : ιB ↦ δ (u i)) := by
          ext x
          simp [T]
        rw [hrange_T, ← Submodule.map_span, hspan_δ, Submodule.map_top,
          ← subspacePolynomialRange_def]
      rw [hrow, span_range_comp_linearEquiv (fun i ↦ W.subspacePolynomial.eval (δ (u i))) ψ,
        hspan_W, ψ.finrank_map_eq, finrank_subspacePolynomialRange W]
    rw [Finset.sum_congr rfl hrow_dim, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ, smul_eq_mul]

end LinearRepairMatrix

/-! ### Concrete Witnesses over $\mathbb{F}_9 / \mathbb{F}_3$ and $\mathbb{F}_4 / \mathbb{F}_2$ -/

section ConcreteWitnesses

private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Over $\mathbb{F}_9 / \mathbb{F}_3$ (`GaloisField 3 2` over `ZMod 3`), the subspace polynomial of
the zero subspace $\perp$ is $X$, so its linear coefficient is $+1$. -/
theorem subspacePolynomialLinearCoeff_bot_galoisField_three_two :
    subspacePolynomialLinearCoeff (⊥ : Submodule (ZMod 3) (GaloisField 3 2)) = 1 := by
  classical
  have hsub : (⊥ : Submodule (ZMod 3) (GaloisField 3 2)).subspacePolynomial = X := by
    rw [Submodule.subspacePolynomial_eq_prod, Fintype.prod_unique,
      (Submodule.mem_bot (ZMod 3)).mp (default : (⊥ : Submodule (ZMod 3) (GaloisField 3 2))).2,
      C_0, sub_zero]
  rw [subspacePolynomialLinearCoeff_def, hsub, coeff_X_one]

/-- The prime subfield $W = \mathrm{span}_{\mathbb{F}_3}\{1\} \le \mathbb{F}_9$ has dimension $1$
over $\mathbb{F}_3$. -/
theorem finrank_span_one_galoisField_three_two :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) {(1 : GaloisField 3 2)}) = 1 :=
  finrank_span_singleton (one_ne_zero : (1 : GaloisField 3 2) ≠ 0)

/-- Over $\mathbb{F}_9 / \mathbb{F}_3$ (`GaloisField 3 2` over `ZMod 3`), the $1$-dimensional prime
subfield $W = \mathrm{span}_{\mathbb{F}_3}\{1\} = \{0, 1, 2\}$ has subspace polynomial
$P_W(X) = X(X - 1)(X - 2) = X^3 - X$, so its linear coefficient is $[X^1] P_W(X) = -1$, matching
$+\prod_{w \in W \setminus \{0\}} w = -1$ whereas $-1 \neq 1$. -/
theorem subspacePolynomialLinearCoeff_span_one_galoisField_three_two :
    subspacePolynomialLinearCoeff (Submodule.span (ZMod 3) {(1 : GaloisField 3 2)}) = -1 ∧
      (-1 : GaloisField 3 2) ≠ 1 := by
  classical
  let W : Submodule (ZMod 3) (GaloisField 3 2) := Submodule.span (ZMod 3) {(1 : GaloisField 3 2)}
  have : Finite W := Module.finite_of_finite (ZMod 3)
  let _ : Fintype W := Fintype.ofFinite W
  have hmem : ∀ x : GaloisField 3 2,
      x ∈ W ↔ ∃ c : ZMod 3, algebraMap (ZMod 3) (GaloisField 3 2) c = x := by
    intro x
    rw [Submodule.mem_span_singleton]
    simp [Algebra.smul_def, eq_comm]
  let f : ZMod 3 → W := fun c ↦
    ⟨algebraMap (ZMod 3) (GaloisField 3 2) c, (hmem _).mpr ⟨c, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · exact FaithfulSMul.algebraMap_injective (ZMod 3) (GaloisField 3 2)
        (congrArg Subtype.val h)
    · obtain ⟨c, rfl⟩ := (hmem x).mp hx
      exact ⟨c, rfl⟩
  let e : ZMod 3 ≃ W := Equiv.ofBijective f hf_bij
  have hprod : W.subspacePolynomial = X ^ 3 - X := by
    rw [Submodule.subspacePolynomial_eq_prod]
    have h1 : (∏ w : W, (X - C (w : GaloisField 3 2) : (GaloisField 3 2)[X])) =
        ∏ c : ZMod 3, (X - C (algebraMap (ZMod 3) (GaloisField 3 2) c)) :=
      (Fintype.prod_equiv e
        (fun c : ZMod 3 ↦ (X - C (algebraMap (ZMod 3) (GaloisField 3 2) c) :
          (GaloisField 3 2)[X]))
        (fun w : W ↦ (X - C (w : GaloisField 3 2) : (GaloisField 3 2)[X])) fun _ ↦ rfl).symm
    have h2' : (∏ c : ZMod 3, (X - C (algebraMap (ZMod 3) (GaloisField 3 2) c) :
          (GaloisField 3 2)[X])) =
        ∏ i : Fin 3, (X - C ((i : ℕ) : GaloisField 3 2)) :=
      (Fintype.prod_equiv (ZMod.finEquiv 3).toEquiv
        (fun i : Fin 3 ↦ (X - C ((i : ℕ) : GaloisField 3 2) : (GaloisField 3 2)[X]))
        (fun c : ZMod 3 ↦ (X - C (algebraMap (ZMod 3) (GaloisField 3 2) c) :
          (GaloisField 3 2)[X]))
        (fun i ↦ by fin_cases i <;> rfl)).symm
    rw [h1, h2', Fin.prod_univ_three]
    have h3 : ((3 : ℕ) : GaloisField 3 2) = 0 :=
      (CharP.cast_eq_zero_iff (GaloisField 3 2) 3 3).mpr dvd_rfl
    have h2 : ((2 : ℕ) : GaloisField 3 2) = -1 := by
      have hcast : ((3 : ℕ) : GaloisField 3 2) = ((2 : ℕ) : GaloisField 3 2) + 1 := by norm_num
      rw [hcast] at h3
      exact eq_neg_of_add_eq_zero_left h3
    simp only [Fin.val_zero, Nat.cast_zero, C_0, sub_zero, Fin.val_one, Nat.cast_one, C_1,
      Fin.val_two, h2, C_neg]
    ring
  have hcoeff : subspacePolynomialLinearCoeff W = -1 := by
    rw [subspacePolynomialLinearCoeff_def, hprod, coeff_sub, coeff_X_pow, coeff_X_one]
    norm_num
  have hne : (-1 : GaloisField 3 2) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField 3 2) = 0 := by
      have : (1 : GaloisField 3 2) + 1 = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField 3 2) 3 2).mp h2
    omega
  exact ⟨hcoeff, hne⟩

/-- Explicit non-vacuity witness for linear repair of a $[4, 2]_{\mathbb{F}_4}$ Reed–Solomon
code over $\mathbb{F}_2$: choosing a $1$-dimensional $\mathbb{F}_2$-subspace $W \le \mathbb{F}_4$
yields a $4 \times 2$ $\mathbb{F}_2$-linear repair evaluation matrix with helper bandwidth $3$. -/
theorem exists_isLinearRepairEvalMatrix_galoisField_two_two :
    ∃ (α : Fin 4 → GaloisField 2 2)
      (M : Matrix (Fin 4) (Fin 2) (GaloisField 2 2)),
      Function.Injective α ∧
        IsLinearRepairEvalMatrix (reedSolomonCode α 2) (ZMod 2) 0 M 3 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2), ZMod.card, hfin]
    norm_num
  let α : Fin 4 → GaloisField 2 2 := (Fintype.equivFinOfCardEq hcard).symm
  have hα : Function.Injective α := (Fintype.equivFinOfCardEq hcard).symm.injective
  let W : Submodule (ZMod 2) (GaloisField 2 2) := Submodule.span (ZMod 2) {(1 : GaloisField 2 2)}
  have hW : Module.finrank (ZMod 2) W = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 2) ≠ 0)
  let u : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2) hfin
  have hk : Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) W ≤ Fintype.card (Fin 4) - 2 := by
    rw [ZMod.card, hW, Fintype.card_fin]
    omega
  have hM := isLinearRepairEvalMatrix_subspaceRepair hα W hk u 0
  have hbw : (Fintype.card (Fin 4) - 1) *
      (Module.finrank (ZMod 2) (GaloisField 2 2) - Module.finrank (ZMod 2) W) = 3 := by
    rw [Fintype.card_fin, hfin, hW]
  rw [hbw] at hM
  exact ⟨α, _, hα, hM⟩

end ConcreteWitnesses

end InformationTheory
