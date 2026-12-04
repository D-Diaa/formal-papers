module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Order.Lattice.Submodular
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Optimization.Combinatorial.MultilinearExtension

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Correlation Gap, Cost-Sharing Schemes, and Submodular-Order Inequalities

This module builds on the independent product subset distribution (`Optimization.bernoulliSetDist`)
and multilinear extension (`Optimization.multilinearExtension`) from
`PaperLib.Optimization.Combinatorial.MultilinearExtension` to develop single-element
factorization, ray derivatives, correlation-gap bounds for monotone submodular and cross-monotone
cost-shareable functions, and submodular-order inequalities:

* **Single-element factorization and ray derivatives**: zero-vector point-mass formula
  (`Optimization.bernoulliSetDist_zero`), coordinate factorization identities
  (`Optimization.sum_bernoulliSetDist_mul_of_mem`,
  `Optimization.sum_bernoulliSetDist_mul_insert_of_mem`), nonnegativity
  (`Optimization.multilinearExtension_nonneg`), and the ray derivative along
  `t ↦ (i ↦ t * p i)` (`Optimization.hasDerivAt_multilinearExtension_smul`).
* **Correlation gap for monotone submodular functions** (Agrawal, Ding, Saberi, and Ye, 2012,
  *Operations Research* 60(1):150–162, Theorem 4(i); Calinescu, Chekuri, Pál, and Vondrák, 2011,
  *SIAM J. Comput.* 40(6):1740–1766): for monotone submodular `f : Finset E → ℝ` with `0 ≤ f ∅`
  and any probability distribution `μ` on `Finset E`,
  `(1 - Real.exp (-1)) * (∑ A, μ A * f A) ≤ multilinearExtension f (ProbabilityTheory.setMarginal
  μ)`.
* **Cross-monotone cost-sharing schemes** (Agrawal, Ding, Saberi, and Ye, 2012, Theorem 4(ii)):
  any monotone set function admitting a `β`-approximate cross-monotone cost-sharing scheme
  (`Optimization.IsCostSharingScheme`) has correlation gap at most `2 * β`
  (`Optimization.sum_mul_le_two_mul_beta_mul_multilinearExtension_of_costSharing`).
* **Submodular-order set functions and interleaved partitions** (Udwani, 2023, *ICML*,
  PMLR 202:34584–34614): defines `Optimization.SucceedsUnder` and `Optimization.IsSubmodularOrder`,
  proves the interleaved partition inequality (`Optimization.interleaved_partition_le`), constructs
  the prefix cost-sharing scheme (`Optimization.prefixCostShare`) with `β = 1`, and deduces a
  correlation gap bound of at most `2` for normalized monotone submodular-order functions.
* **Concrete witnesses**: a `Fin 2` coverage function and correlated distribution attaining
  correlation gap `4 / 3`, and a `Fin 3` monotone function satisfying `IsSubmodularOrder` while
  failing `TauCeti.IsSubmodular`.

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Optimization

/-! ### Factorization identities and ray derivative for `bernoulliSetDist` and
`multilinearExtension` -/

section BernoulliFactorization

variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma bernoulliSetDist_insert_eq (p : E → ℝ) (i : E) (S : Finset E) :
    bernoulliSetDist p (insert i S) =
      p i * ∏ k ∈ Finset.univ.erase i, if k ∈ S then p k else 1 - p k := by
  rw [bernoulliSetDist_eq_prod_ite, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Finset.mem_insert_self, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp [Finset.mem_insert, (Finset.mem_erase.mp hk).1]

private lemma bernoulliSetDist_of_notMem_eq (p : E → ℝ) (i : E) {S : Finset E} (hi : i ∉ S) :
    bernoulliSetDist p S =
      (1 - p i) * ∏ k ∈ Finset.univ.erase i, if k ∈ S then p k else 1 - p k := by
  rw [bernoulliSetDist_eq_prod_ite, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp [hi]

private lemma sum_finset_eq_powerset_erase (i : E) (g : Finset E → ℝ) :
    ∑ B : Finset E, g B =
      ∑ S ∈ (Finset.univ.erase i).powerset, (g (insert i S) + g S) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B : Finset E ↦ i ∈ B) g,
    Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_nbij (fun B ↦ B.erase i) ?_ ?_ ?_ ?_
    · intro B _
      rw [Finset.mem_powerset]
      exact fun k hk ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      dsimp only at heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hB₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hB₂).2, heq]
    · intro S hS
      have hiS : i ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      exact ⟨insert i S, by simp, Finset.erase_insert hiS⟩
    · intro B hB
      rw [Finset.insert_erase (Finset.mem_filter.mp hB).2]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    exact ⟨fun hiS k hk ↦ Finset.mem_erase.mpr ⟨fun hki ↦ hiS (hki ▸ hk), Finset.mem_univ k⟩,
      fun hsub hiS ↦ (Finset.mem_erase.mp (hsub hiS)).1 rfl⟩

/-- At the zero parameter vector, `bernoulliSetDist 0` is the point mass at `∅`. -/
theorem bernoulliSetDist_zero (A : Finset E) :
    bernoulliSetDist (0 : E → ℝ) A = if A = ∅ then 1 else 0 := by
  have h0 : (0 : E → ℝ) = fun i ↦ if i ∈ (∅ : Finset E) then (1 : ℝ) else 0 := by ext i; simp
  rw [h0, bernoulliSetDist_indicator]

/-- Single-element factorization (erased form): conditioning on `i ∈ B` factors out `p i` for any
function depending only on `B.erase i`. -/
theorem sum_bernoulliSetDist_mul_of_mem (p : E → ℝ) (i : E) (h : Finset E → ℝ) :
    (∑ B : Finset E, if i ∈ B then bernoulliSetDist p B * h (B.erase i) else 0) =
      p i * ∑ B : Finset E, bernoulliSetDist p B * h (B.erase i) := by
  rw [sum_finset_eq_powerset_erase i, sum_finset_eq_powerset_erase i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hiS : i ∉ S := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hi)).1 rfl
  simp only [Finset.erase_insert hiS, Finset.erase_eq_of_notMem hiS, Finset.mem_insert_self,
    ↓reduceIte, hiS, add_zero]
  rw [bernoulliSetDist_insert_eq p i S, bernoulliSetDist_of_notMem_eq p i hiS]
  ring

/-- Single-element factorization (inserted form): conditioning on `i ∈ B` in
`bernoulliSetDist p B * h B` equals `p i` times the expectation of `h (insert i B)`. -/
theorem sum_bernoulliSetDist_mul_insert_of_mem (p : E → ℝ) (i : E) (h : Finset E → ℝ) :
    (∑ B : Finset E, if i ∈ B then bernoulliSetDist p B * h B else 0) =
      p i * ∑ B : Finset E, bernoulliSetDist p B * h (insert i B) := by
  have h1 := sum_bernoulliSetDist_mul_of_mem p i (fun S ↦ h (insert i S))
  calc
    (∑ B : Finset E, if i ∈ B then bernoulliSetDist p B * h B else 0) =
        ∑ B : Finset E, if i ∈ B then bernoulliSetDist p B * h (insert i (B.erase i)) else 0 := by
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      split_ifs with hiB
      · rw [Finset.insert_erase hiB]
      · rfl
    _ = p i * ∑ B : Finset E, bernoulliSetDist p B * h (insert i (B.erase i)) := h1
    _ = p i * ∑ B : Finset E, bernoulliSetDist p B * h (insert i B) := by
      congr 1
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      have hins : insert i (B.erase i) = insert i B := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hins]

private lemma sum_mul_sum_ite_mem (μ w : Finset E → ℝ) (g : E → Finset E → ℝ) :
    (∑ A : Finset E, ∑ B : Finset E, μ A * w B * ∑ i : E, if i ∈ A then g i B else 0) =
      ∑ i : E, ProbabilityTheory.setMarginal μ i * ∑ B : Finset E, w B * g i B := by
  calc
    (∑ A : Finset E, ∑ B : Finset E, μ A * w B * ∑ i : E, if i ∈ A then g i B else 0) =
        ∑ A : Finset E, ∑ B : Finset E, ∑ i : E, (if i ∈ A then μ A else 0) * (w B * g i B) := by
      refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    _ = ∑ A : Finset E, ∑ i : E, ∑ B : Finset E, (if i ∈ A then μ A else 0) * (w B * g i B) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : E, ∑ A : Finset E, ∑ B : Finset E, (if i ∈ A then μ A else 0) * (w B * g i B) :=
      Finset.sum_comm
    _ = ∑ i : E, (∑ A : Finset E, if i ∈ A then μ A else 0) * ∑ B : Finset E, w B * g i B := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ i : E, ProbabilityTheory.setMarginal μ i * ∑ B : Finset E, w B * g i B := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← ProbabilityTheory.setMarginal_apply μ i]

end BernoulliFactorization

/-! ### Multilinear extension nonnegativity and ray derivative -/

section MultilinearExtensionRay

variable {E : Type*} [Fintype E]

/-- `multilinearExtension f p` is nonnegative whenever `f` is nonnegative and `p` lies in
`[0, 1]^E`. -/
theorem multilinearExtension_nonneg {f : Finset E → ℝ} (hf : ∀ A, 0 ≤ f A) {p : E → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) : 0 ≤ multilinearExtension f p :=
  forall_mem_Icc_multilinearExtension_nonneg_iff.mpr hf p
    ⟨fun i ↦ (hp i).1, fun i ↦ (hp i).2⟩

private lemma hasDerivAt_bernoulliSetDist_smul [DecidableEq E] (p : E → ℝ) (A : Finset E)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ bernoulliSetDist (fun k ↦ s * p k) A)
      (∑ i : E,
        (∏ j ∈ Finset.univ.erase i, if j ∈ A then t * p j else 1 - t * p j) *
          (if i ∈ A then p i else -p i)) t := by
  have hfun : (fun s : ℝ ↦ bernoulliSetDist (fun k ↦ s * p k) A) =
      fun s : ℝ ↦ ∏ k ∈ (Finset.univ : Finset E), if k ∈ A then s * p k else 1 - s * p k :=
    funext fun s ↦ bernoulliSetDist_eq_prod_ite (fun k ↦ s * p k) A
  rw [hfun]
  have hterm : ∀ k ∈ (Finset.univ : Finset E),
      HasDerivAt (fun s : ℝ ↦ if k ∈ A then s * p k else 1 - s * p k)
        (if k ∈ A then p k else -p k) t := fun k _ ↦ by
    by_cases hk : k ∈ A
    · simp only [hk, ↓reduceIte]
      exact hasDerivAt_mul_const (p k)
    · simp only [hk, ↓reduceIte]
      have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_mul_const (p k))
      simpa only [zero_sub] using hsub
  simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd hterm

/-- Ray derivative of the multilinear extension along `t ↦ (i ↦ t * p i)`. -/
theorem hasDerivAt_multilinearExtension_smul [DecidableEq E] (f : Finset E → ℝ) (p : E → ℝ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ multilinearExtension f (fun i ↦ s * p i))
      (∑ i : E, p i * ∑ B : Finset E,
        bernoulliSetDist (fun k ↦ t * p k) B * (f (insert i B) - f (B.erase i))) t := by
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ A : Finset E, f A * bernoulliSetDist (fun k ↦ s * p k) A)
      (∑ A : Finset E,
        f A * (∑ i : E,
          (∏ j ∈ Finset.univ.erase i, if j ∈ A then t * p j else 1 - t * p j) *
            (if i ∈ A then p i else -p i))) t :=
    HasDerivAt.fun_sum fun A _ ↦ (hasDerivAt_bernoulliSetDist_smul p A t).const_mul (f A)
  have hderiv_eq :
      (∑ A : Finset E,
        f A * (∑ i : E,
          (∏ j ∈ Finset.univ.erase i, if j ∈ A then t * p j else 1 - t * p j) *
            (if i ∈ A then p i else -p i))) =
      ∑ i : E, p i * ∑ B : Finset E,
        bernoulliSetDist (fun k ↦ t * p k) B * (f (insert i B) - f (B.erase i)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_finset_eq_powerset_erase i, sum_finset_eq_powerset_erase i]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hiS : i ∉ S := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hi)).1 rfl
    have hprod_eq : (∏ j ∈ Finset.univ.erase i,
        if j ∈ insert i S then t * p j else 1 - t * p j) =
        ∏ j ∈ Finset.univ.erase i, if j ∈ S then t * p j else 1 - t * p j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.mem_insert, (Finset.mem_erase.mp hj).1]
    simp only [hprod_eq, Finset.mem_insert_self, ↓reduceIte, hiS, Finset.insert_idem,
      Finset.erase_insert hiS, Finset.erase_eq_of_notMem hiS]
    rw [bernoulliSetDist_insert_eq (fun k ↦ t * p k) i S,
      bernoulliSetDist_of_notMem_eq (fun k ↦ t * p k) i hiS]
    ring
  rw [← hderiv_eq]
  simpa only [multilinearExtension_apply] using hsum

end MultilinearExtensionRay

/-! ### Agrawal–Ding–Saberi–Ye (2012), Theorem 4(i): monotone submodular correlation gap -/

section SubmodularCorrelationGap

variable {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] in
private lemma submodular_union_sub_le_sum {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (A B : Finset E) : f (A ∪ B) - f B ≤ ∑ i ∈ A, (f (insert i B) - f B) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.insert_union, Finset.sum_insert has]
    have hstep : f (insert a (s ∪ B)) - f (s ∪ B) ≤ f (insert a B) - f B := by
      by_cases haB : a ∈ B
      · rw [Finset.insert_eq_of_mem (Finset.mem_union_right s haB),
          Finset.insert_eq_of_mem haB, sub_self, sub_self]
      · have hsup : (s ∪ B) ⊔ insert a B = insert a (s ∪ B) := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        have hinf : (s ∪ B) ⊓ insert a B = B := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
          exact ⟨by rintro ⟨hx | hx, rfl | hxB⟩; exacts [absurd hx has, hxB, absurd hx haB, hxB],
            fun hxB ↦ ⟨Or.inr hxB, Or.inr hxB⟩⟩
        have hsub := hf.apply (s ∪ B) (insert a B)
        rw [hsup, hinf] at hsub
        linarith
    linarith

private lemma submodular_mono_sub_le_sum {f : Finset E → ℝ} (hmono : Monotone f)
    (hf : TauCeti.IsSubmodular f) (A B : Finset E) :
    f A - f B ≤ ∑ i : E, if i ∈ A then f (insert i B) - f (B.erase i) else 0 := by
  have h1 : f A ≤ f (A ∪ B) := hmono Finset.subset_union_left
  have h2 : f (A ∪ B) - f B ≤ ∑ i ∈ A, (f (insert i B) - f B) :=
    submodular_union_sub_le_sum hf A B
  have h3 : ∑ i ∈ A, (f (insert i B) - f B) ≤
      ∑ i ∈ A, (f (insert i B) - f (B.erase i)) :=
    Finset.sum_le_sum fun i _ ↦ by linarith [hmono (Finset.erase_subset i B)]
  have h4 : ∑ i ∈ A, (f (insert i B) - f (B.erase i)) =
      ∑ i : E, if i ∈ A then f (insert i B) - f (B.erase i) else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; simp) (fun _ _ ↦ rfl)
  linarith

/-- **Agrawal–Ding–Saberi–Ye (2012), Theorem 4(i)** (correlation gap for monotone submodular set
functions): if `f : Finset E → ℝ` is monotone, submodular, and satisfies `0 ≤ f ∅`, then for any
probability distribution `μ` on `Finset E`,
`(1 - Real.exp (-1)) * (∑ A, μ A * f A) ≤ multilinearExtension f (ProbabilityTheory.setMarginal
μ)`. -/
theorem one_sub_exp_neg_one_mul_le_multilinearExtension_setMarginal {f : Finset E → ℝ}
    (hf0 : 0 ≤ f ∅) (hmono : Monotone f) (hf : TauCeti.IsSubmodular f) {μ : Finset E → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) :
    (1 - Real.exp (-1)) * (∑ A : Finset E, μ A * f A) ≤
      multilinearExtension f (ProbabilityTheory.setMarginal μ) := by
  let p : E → ℝ := ProbabilityTheory.setMarginal μ
  let M : ℝ := ∑ A : Finset E, μ A * f A
  let φ : ℝ → ℝ := fun t ↦ multilinearExtension f (fun i ↦ t * p i)
  let φ' : ℝ → ℝ := fun t ↦ ∑ i : E, p i * ∑ B : Finset E,
    bernoulliSetDist (fun k ↦ t * p k) B * (f (insert i B) - f (B.erase i))
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    hasDerivAt_multilinearExtension_smul f p t
  have hdiff_ineq : ∀ t ∈ Set.Icc (0 : ℝ) 1, M - φ t ≤ φ' t := by
    intro t ht
    have htp : (fun k ↦ t * p k) ∈ Set.Icc (0 : E → ℝ) 1 :=
      ⟨fun k ↦ mul_nonneg ht.1 (hμ.setMarginal_nonneg k),
       fun k ↦ (mul_le_mul ht.2 (hμ.setMarginal_le_one k) (hμ.setMarginal_nonneg k)
         zero_le_one).trans_eq (one_mul 1)⟩
    have hstep : ∑ A : Finset E, ∑ B : Finset E,
        μ A * bernoulliSetDist (fun k ↦ t * p k) B * (f A - f B) ≤
        ∑ A : Finset E, ∑ B : Finset E,
          μ A * bernoulliSetDist (fun k ↦ t * p k) B *
            (∑ i : E, if i ∈ A then f (insert i B) - f (B.erase i) else 0) :=
      Finset.sum_le_sum fun A _ ↦ Finset.sum_le_sum fun B _ ↦
        mul_le_mul_of_nonneg_left (submodular_mono_sub_le_sum hmono hf A B)
          (mul_nonneg (hμ.nonneg A) (bernoulliSetDist_nonneg htp B))
    have hlhs : ∑ A : Finset E, ∑ B : Finset E,
        μ A * bernoulliSetDist (fun k ↦ t * p k) B * (f A - f B) = M - φ t := by
      calc
        ∑ A : Finset E, ∑ B : Finset E,
            μ A * bernoulliSetDist (fun k ↦ t * p k) B * (f A - f B) =
            (∑ A : Finset E, ∑ B : Finset E,
              (μ A * f A) * bernoulliSetDist (fun k ↦ t * p k) B) -
            (∑ A : Finset E, ∑ B : Finset E,
              μ A * (f B * bernoulliSetDist (fun k ↦ t * p k) B)) := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by ring
        _ = (∑ A : Finset E, (μ A * f A) *
                ∑ B : Finset E, bernoulliSetDist (fun k ↦ t * p k) B) -
            (∑ A : Finset E, μ A) *
              (∑ B : Finset E, f B * bernoulliSetDist (fun k ↦ t * p k) B) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = M - φ t := by
          rw [sum_bernoulliSetDist, hμ.sum_eq_one, one_mul]
          simp only [mul_one, M, φ, multilinearExtension_apply]
    have hrhs := sum_mul_sum_ite_mem μ (bernoulliSetDist (fun k ↦ t * p k))
      (fun i B ↦ f (insert i B) - f (B.erase i))
    linarith
  let g : ℝ → ℝ := fun t ↦ Real.exp t * (φ t - M)
  have hg : ∀ t : ℝ, HasDerivAt g (Real.exp t * (φ' t + φ t - M)) t := fun t ↦ by
    have h2 := (Real.hasDerivAt_exp t).mul ((hφ t).sub_const M)
    convert h2 using 1
    ring
  have hmono_g : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hg t).deriv]
    exact mul_nonneg (Real.exp_pos t).le (by linarith [hdiff_ineq t (interior_subset ht)])
  have h01 : g 0 ≤ g 1 := hmono_g ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg0 : g 0 = f ∅ - M := by
    simp only [g, Real.exp_zero, one_mul, φ]
    rw [show (fun i : E ↦ (0 : ℝ) * p i) = 0 from funext fun _ ↦ zero_mul _,
      multilinearExtension_zero_vec]
  have hg1 : g 1 = Real.exp 1 * (multilinearExtension f p - M) := by
    simp only [g, φ]
    rw [show (fun i : E ↦ (1 : ℝ) * p i) = p from funext fun _ ↦ one_mul _]
  rw [hg0, hg1] at h01
  have hstep : (Real.exp 1 - 1) * M ≤ Real.exp 1 * multilinearExtension f p := by linarith
  have hexp_cancel : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  calc
    (1 - Real.exp (-1)) * M = Real.exp (-1) * ((Real.exp 1 - 1) * M) := by
      rw [← mul_assoc, mul_sub, hexp_cancel]; ring
    _ ≤ Real.exp (-1) * (Real.exp 1 * multilinearExtension f p) :=
      mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-1)).le
    _ = multilinearExtension f p := by rw [← mul_assoc, hexp_cancel, one_mul]

/-- Multiplicative `e / (e - 1)` correlation-gap bound for monotone submodular set functions
(Agrawal–Ding–Saberi–Ye, 2012, Theorem 4(i)). -/
theorem sum_mul_le_exp_div_exp_sub_one_mul_multilinearExtension {f : Finset E → ℝ}
    (hf0 : 0 ≤ f ∅) (hmono : Monotone f) (hf : TauCeti.IsSubmodular f) {μ : Finset E → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) :
    ∑ A : Finset E, μ A * f A ≤
      (Real.exp 1 / (Real.exp 1 - 1)) *
        multilinearExtension f (ProbabilityTheory.setMarginal μ) := by
  have hmain := one_sub_exp_neg_one_mul_le_multilinearExtension_setMarginal hf0 hmono hf hμ
  have hpos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hcancel : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hmul : (Real.exp 1 - 1) * (∑ A : Finset E, μ A * f A) ≤
      Real.exp 1 * multilinearExtension f (ProbabilityTheory.setMarginal μ) := by
    have h1 := mul_le_mul_of_nonneg_left hmain (Real.exp_pos 1).le
    have heq : (Real.exp 1 - 1) * (∑ A : Finset E, μ A * f A) =
        Real.exp 1 * ((1 - Real.exp (-1)) * (∑ A : Finset E, μ A * f A)) := by
      rw [← mul_assoc, mul_sub, mul_one, hcancel]
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- Ratio form of the `e / (e - 1)` correlation-gap bound for monotone submodular set functions. -/
theorem div_multilinearExtension_le_exp_div_exp_sub_one {f : Finset E → ℝ}
    (hf0 : 0 ≤ f ∅) (hmono : Monotone f) (hf : TauCeti.IsSubmodular f) {μ : Finset E → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ)
    (hpos : 0 < multilinearExtension f (ProbabilityTheory.setMarginal μ)) :
    (∑ A : Finset E, μ A * f A) / multilinearExtension f (ProbabilityTheory.setMarginal μ) ≤
      Real.exp 1 / (Real.exp 1 - 1) :=
  (div_le_iff₀ hpos).mpr
    (sum_mul_le_exp_div_exp_sub_one_mul_multilinearExtension hf0 hmono hf hμ)

end SubmodularCorrelationGap

/-! ### Cost-sharing schemes and Agrawal–Ding–Saberi–Ye (2012), Theorem 4(ii) -/

section CostSharing

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A `β`-approximate cross-monotone cost-sharing scheme `χ : E → Finset E → ℝ` for a set function
`f : Finset E → ℝ` (Agrawal–Ding–Saberi–Ye, 2012): positive `β`, nonnegative shares, zero outside
the coalition, `β`-budget balance `f A / β ≤ ∑ i, χ i A ≤ f A`, and cross-monotonicity
`A ⊆ B → χ i (insert i B) ≤ χ i (insert i A)`. -/
def IsCostSharingScheme (f : Finset E → ℝ) (β : ℝ) (χ : E → Finset E → ℝ) : Prop :=
  0 < β ∧
    (∀ i A, 0 ≤ χ i A) ∧
    (∀ i A, i ∉ A → χ i A = 0) ∧
    (∀ A, f A / β ≤ ∑ i : E, χ i A ∧ ∑ i : E, χ i A ≤ f A) ∧
    (∀ i A B, A ⊆ B → χ i (insert i B) ≤ χ i (insert i A))

/-- Definitional formula for `Optimization.IsCostSharingScheme`. -/
theorem isCostSharingScheme_def (f : Finset E → ℝ) (β : ℝ) (χ : E → Finset E → ℝ) :
    IsCostSharingScheme f β χ =
      (0 < β ∧
        (∀ i A, 0 ≤ χ i A) ∧
        (∀ i A, i ∉ A → χ i A = 0) ∧
        (∀ A, f A / β ≤ ∑ i : E, χ i A ∧ ∑ i : E, χ i A ≤ f A) ∧
        (∀ i A B, A ⊆ B → χ i (insert i B) ≤ χ i (insert i A))) := by rfl

/-- Characterization of `Optimization.IsCostSharingScheme`. -/
@[simp]
theorem isCostSharingScheme_iff {f : Finset E → ℝ} {β : ℝ} {χ : E → Finset E → ℝ} :
    IsCostSharingScheme f β χ ↔
      0 < β ∧
        (∀ i A, 0 ≤ χ i A) ∧
        (∀ i A, i ∉ A → χ i A = 0) ∧
        (∀ A, f A / β ≤ ∑ i : E, χ i A ∧ ∑ i : E, χ i A ≤ f A) ∧
        (∀ i A B, A ⊆ B → χ i (insert i B) ≤ χ i (insert i A)) := Iff.rfl

/-- Approximation parameter positivity of a cost-sharing scheme. -/
theorem IsCostSharingScheme.beta_pos {f : Finset E → ℝ} {β : ℝ} {χ : E → Finset E → ℝ}
    (hχ : IsCostSharingScheme f β χ) : 0 < β := hχ.1

/-- Nonnegativity of every share in a cost-sharing scheme. -/
theorem IsCostSharingScheme.nonneg {f : Finset E → ℝ} {β : ℝ} {χ : E → Finset E → ℝ}
    (hχ : IsCostSharingScheme f β χ) (i : E) (A : Finset E) : 0 ≤ χ i A := hχ.2.1 i A

/-- Zero-share property for elements outside a coalition. -/
theorem IsCostSharingScheme.eq_zero_of_notMem {f : Finset E → ℝ} {β : ℝ} {χ : E → Finset E → ℝ}
    (hχ : IsCostSharingScheme f β χ) {i : E} {A : Finset E} (hi : i ∉ A) : χ i A = 0 :=
  hχ.2.2.1 i A hi

/-- Lower budget-balance inequality `f A / β ≤ ∑ i, χ i A`. -/
theorem IsCostSharingScheme.div_beta_le_sum {f : Finset E → ℝ} {β : ℝ} {χ : E → Finset E → ℝ}
    (hχ : IsCostSharingScheme f β χ) (A : Finset E) : f A / β ≤ ∑ i : E, χ i A :=
  (hχ.2.2.2.1 A).1

/-- Upper budget-balance inequality `∑ i, χ i A ≤ f A`. -/
theorem IsCostSharingScheme.sum_le {f : Finset E → ℝ} {β : ℝ} {χ : E → Finset E → ℝ}
    (hχ : IsCostSharingScheme f β χ) (A : Finset E) : ∑ i : E, χ i A ≤ f A :=
  (hχ.2.2.2.1 A).2

/-- Cross-monotonicity of a cost-sharing scheme. -/
theorem IsCostSharingScheme.cross_monotone {f : Finset E → ℝ} {β : ℝ} {χ : E → Finset E → ℝ}
    (hχ : IsCostSharingScheme f β χ) (i : E) {A B : Finset E} (hAB : A ⊆ B) :
    χ i (insert i B) ≤ χ i (insert i A) :=
  hχ.2.2.2.2 i A B hAB

/-- **Agrawal–Ding–Saberi–Ye (2012), Theorem 4(ii)** (correlation gap via cross-monotone
cost-sharing): if `f : Finset E → ℝ` is monotone and admits a `β`-approximate cross-monotone
cost-sharing scheme `χ`, then for any probability distribution `μ` on `Finset E`,
`∑ A, μ A * f A ≤ (2 * β) * multilinearExtension f (ProbabilityTheory.setMarginal μ)`. -/
theorem sum_mul_le_two_mul_beta_mul_multilinearExtension_of_costSharing {f : Finset E → ℝ}
    {β : ℝ} {χ : E → Finset E → ℝ} (hmono : Monotone f) (hχ : IsCostSharingScheme f β χ)
    {μ : Finset E → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) :
    ∑ A : Finset E, μ A * f A ≤
      (2 * β) * multilinearExtension f (ProbabilityTheory.setMarginal μ) := by
  let p : E → ℝ := ProbabilityTheory.setMarginal μ
  have hp : p ∈ Set.Icc (0 : E → ℝ) 1 :=
    ⟨fun i ↦ (hμ.setMarginal_mem_Icc i).1, fun i ↦ (hμ.setMarginal_mem_Icc i).2⟩
  have hpt : ∀ A B : Finset E,
      f A ≤ β * (f B + ∑ i : E, if i ∈ A then χ i (insert i B) else 0) := by
    intro A B
    have h1 : f A ≤ f (A ∪ B) := hmono Finset.subset_union_left
    have h2 : f (A ∪ B) ≤ β * ∑ i : E, χ i (A ∪ B) := by
      have hdiv := hχ.div_beta_le_sum (A ∪ B)
      rw [div_le_iff₀ hχ.beta_pos] at hdiv
      linarith
    have h3 : ∑ i : E, χ i (A ∪ B) ≤
        (∑ i : E, χ i B) + ∑ i : E, if i ∈ A then χ i (insert i B) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hiB : i ∈ B
      · have hcm := hχ.cross_monotone i (Finset.subset_union_right (s₁ := A) (s₂ := B))
        rw [Finset.insert_eq_of_mem (Finset.mem_union_right A hiB),
          Finset.insert_eq_of_mem hiB] at hcm
        have hnonneg : 0 ≤ if i ∈ A then χ i (insert i B) else 0 := by
          split_ifs
          · exact hχ.nonneg i (insert i B)
          · exact le_rfl
        linarith
      · by_cases hiA : i ∈ A
        · have hcm := hχ.cross_monotone i (Finset.subset_union_right (s₁ := A) (s₂ := B))
          rw [Finset.insert_eq_of_mem (Finset.mem_union_left B hiA)] at hcm
          simp only [hχ.eq_zero_of_notMem hiB, hiA, ↓reduceIte, zero_add]
          exact hcm
        · have hiAB : i ∉ A ∪ B := by simp [hiA, hiB]
          simp only [hχ.eq_zero_of_notMem hiAB, hχ.eq_zero_of_notMem hiB, hiA, ↓reduceIte,
            add_zero, le_rfl]
    have h5 : β * ∑ i : E, χ i (A ∪ B) ≤
        β * (f B + ∑ i : E, if i ∈ A then χ i (insert i B) else 0) :=
      mul_le_mul_of_nonneg_left (by linarith [hχ.sum_le B]) hχ.beta_pos.le
    linarith
  have havg : ∑ A : Finset E, ∑ B : Finset E, μ A * bernoulliSetDist p B * f A ≤
      ∑ A : Finset E, ∑ B : Finset E,
        μ A * bernoulliSetDist p B *
          (β * (f B + ∑ i : E, if i ∈ A then χ i (insert i B) else 0)) :=
    Finset.sum_le_sum fun A _ ↦ Finset.sum_le_sum fun B _ ↦
      mul_le_mul_of_nonneg_left (hpt A B) (mul_nonneg (hμ.nonneg A) (bernoulliSetDist_nonneg hp B))
  have hlhs : ∑ A : Finset E, ∑ B : Finset E, μ A * bernoulliSetDist p B * f A =
      ∑ A : Finset E, μ A * f A := by
    calc
      ∑ A : Finset E, ∑ B : Finset E, μ A * bernoulliSetDist p B * f A =
          ∑ A : Finset E, (μ A * f A) * ∑ B : Finset E, bernoulliSetDist p B := by
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ ↦ by ring
      _ = ∑ A : Finset E, μ A * f A := by simp_rw [sum_bernoulliSetDist, mul_one]
  have hterm2 : ∑ A : Finset E, ∑ B : Finset E,
      μ A * bernoulliSetDist p B * (∑ i : E, if i ∈ A then χ i (insert i B) else 0) ≤
      multilinearExtension f p := by
    rw [sum_mul_sum_ite_mem μ (bernoulliSetDist p) (fun i B ↦ χ i (insert i B))]
    calc
      ∑ i : E, p i * ∑ B : Finset E, bernoulliSetDist p B * χ i (insert i B) =
          ∑ i : E, ∑ B : Finset E, if i ∈ B then bernoulliSetDist p B * χ i B else 0 :=
        Finset.sum_congr rfl fun i _ ↦ (sum_bernoulliSetDist_mul_insert_of_mem p i (χ i)).symm
      _ = ∑ i : E, ∑ B : Finset E, bernoulliSetDist p B * χ i B :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun B _ ↦ by
          split_ifs with hiB
          · rfl
          · rw [hχ.eq_zero_of_notMem hiB, mul_zero]
      _ = ∑ B : Finset E, bernoulliSetDist p B * ∑ i : E, χ i B := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun B _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ B : Finset E, f B * bernoulliSetDist p B :=
        Finset.sum_le_sum fun B _ ↦ by
          rw [mul_comm (f B) (bernoulliSetDist p B)]
          exact mul_le_mul_of_nonneg_left (hχ.sum_le B) (bernoulliSetDist_nonneg hp B)
      _ = multilinearExtension f p := (multilinearExtension_apply f p).symm
  have hrhs : ∑ A : Finset E, ∑ B : Finset E,
      μ A * bernoulliSetDist p B * (β * (f B + ∑ i : E, if i ∈ A then χ i (insert i B) else 0)) =
      β * (multilinearExtension f p +
        ∑ A : Finset E, ∑ B : Finset E,
          μ A * bernoulliSetDist p B * (∑ i : E, if i ∈ A then χ i (insert i B) else 0)) := by
    have hsplit : ∑ A : Finset E, ∑ B : Finset E,
        μ A * bernoulliSetDist p B * (β * (f B + ∑ i : E, if i ∈ A then χ i (insert i B) else 0)) =
        β * ((∑ A : Finset E, ∑ B : Finset E, μ A * (f B * bernoulliSetDist p B)) +
          ∑ A : Finset E, ∑ B : Finset E,
            μ A * bernoulliSetDist p B * (∑ i : E, if i ∈ A then χ i (insert i B) else 0)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun B _ ↦ by ring
    have hfact : ∑ A : Finset E, ∑ B : Finset E, μ A * (f B * bernoulliSetDist p B) =
        multilinearExtension f p := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hμ.sum_eq_one, one_mul,
        multilinearExtension_apply]
    rw [hsplit, hfact]
  have hmul := mul_le_mul_of_nonneg_left hterm2 hχ.beta_pos.le
  linarith

end CostSharing

/-! ### Submodular-order set functions, interleaved partitions, and correlation gap ≤ 2 -/

section SubmodularOrder

/-- Under an ordering `σ : Fin n ≃ E`, every element of `C` strictly succeeds every element of
`B`. -/
def SucceedsUnder {E : Type*} {n : ℕ} (σ : Fin n ≃ E) (B C : Finset E) : Prop :=
  ∀ b ∈ B, ∀ c ∈ C, σ.symm b < σ.symm c

/-- Definitional formula for `Optimization.SucceedsUnder`. -/
theorem succeedsUnder_def {E : Type*} {n : ℕ} (σ : Fin n ≃ E) (B C : Finset E) :
    SucceedsUnder σ B C = (∀ b ∈ B, ∀ c ∈ C, σ.symm b < σ.symm c) := by rfl

/-- Characterization of `Optimization.SucceedsUnder`. -/
@[simp]
theorem succeedsUnder_iff {E : Type*} {n : ℕ} {σ : Fin n ≃ E} {B C : Finset E} :
    SucceedsUnder σ B C ↔ ∀ b ∈ B, ∀ c ∈ C, σ.symm b < σ.symm c := Iff.rfl

/-- A set function `f : Finset E → ℝ` has *submodular order* with respect to `σ : Fin n ≃ E`
(Udwani, 2023) if diminishing marginal returns hold whenever the added set `C` strictly succeeds
the larger base set `B` under `σ`. -/
def IsSubmodularOrder {E : Type*} [DecidableEq E] {n : ℕ} (σ : Fin n ≃ E)
    (f : Finset E → ℝ) : Prop :=
  ∀ A B C : Finset E, A ⊆ B → SucceedsUnder σ B C → f (B ∪ C) - f B ≤ f (A ∪ C) - f A

/-- Definitional formula for `Optimization.IsSubmodularOrder`. -/
theorem isSubmodularOrder_def {E : Type*} [DecidableEq E] {n : ℕ} (σ : Fin n ≃ E)
    (f : Finset E → ℝ) :
    IsSubmodularOrder σ f =
      (∀ A B C : Finset E, A ⊆ B → SucceedsUnder σ B C → f (B ∪ C) - f B ≤ f (A ∪ C) - f A) := by
  rfl

/-- Characterization of `Optimization.IsSubmodularOrder`. -/
@[simp]
theorem isSubmodularOrder_iff {E : Type*} [DecidableEq E] {n : ℕ} {σ : Fin n ≃ E}
    {f : Finset E → ℝ} :
    IsSubmodularOrder σ f ↔
      ∀ A B C : Finset E, A ⊆ B → SucceedsUnder σ B C → f (B ∪ C) - f B ≤ f (A ∪ C) - f A :=
  Iff.rfl

/-- Every submodular set function has submodular order under every bijection `σ : Fin n ≃ E`. -/
theorem isSubmodularOrder_of_isSubmodular {E : Type*} [DecidableEq E] {n : ℕ} (σ : Fin n ≃ E)
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) : IsSubmodularOrder σ f := by
  intro A B C hAB hBC
  have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC ↦
    lt_irrefl _ (hBC x hxB x hxC)
  have hsup : B ⊔ (A ∪ C) = B ∪ C := by
    ext x
    simp only [Finset.mem_union]
    exact ⟨by rintro (h | h | h); exacts [Or.inl h, Or.inl (hAB h), Or.inr h],
      by rintro (h | h); exacts [Or.inl h, Or.inr (Or.inr h)]⟩
  have hinf : B ⊓ (A ∪ C) = A := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨by rintro ⟨hxB, hxA | hxC⟩; exacts [hxA, absurd hxC (Finset.disjoint_left.mp hdisj hxB)],
      fun hxA ↦ ⟨hAB hxA, Or.inl hxA⟩⟩
  have hsub := hf.apply B (A ∪ C)
  rw [hsup, hinf] at hsub
  linarith

/-- **Interleaved partition inequality** (Udwani, 2023): for a submodular-order function `f` under
`σ` and ordered alternating blocks `O 0 < E_seq 0 < O 1 < E_seq 1 < ⋯ < O (k - 1) < E_seq (k - 1)`,
the value on the full union is bounded by `f (⋃ t, E_seq t)` plus the sum of marginal gains of
each `O t` over the preceding `E_seq` blocks. -/
theorem interleaved_partition_le {E : Type*} [DecidableEq E] {n k : ℕ} {σ : Fin n ≃ E}
    {f : Finset E → ℝ} (hf : IsSubmodularOrder σ f) (O E_seq : Fin k → Finset E)
    (hord : ∀ t₁ t₂ : Fin k, t₁ < t₂ → SucceedsUnder σ (O t₁ ∪ E_seq t₁) (O t₂ ∪ E_seq t₂))
    (hwithin : ∀ t : Fin k, SucceedsUnder σ (O t) (E_seq t)) :
    f (Finset.univ.biUnion (fun t ↦ O t ∪ E_seq t)) ≤
      f (Finset.univ.biUnion E_seq) +
        ∑ t : Fin k,
          (f (O t ∪ (Finset.Iio t).biUnion E_seq) - f ((Finset.Iio t).biUnion E_seq)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    let O' : Fin m → Finset E := fun t ↦ O t.castSucc
    let E' : Fin m → Finset E := fun t ↦ E_seq t.castSucc
    have hih := ih O' E'
      (fun t₁ t₂ hlt ↦ hord t₁.castSucc t₂.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hlt))
      (fun t ↦ hwithin t.castSucc)
    let Um : Finset E := Finset.univ.biUnion (fun t : Fin m ↦ O' t ∪ E' t)
    let Vm : Finset E := Finset.univ.biUnion E'
    have hsubUV : Vm ⊆ Um := fun x hx ↦ by
      rw [Finset.mem_biUnion] at hx ⊢
      obtain ⟨t, ht, hxt⟩ := hx
      exact ⟨t, ht, Finset.mem_union_right _ hxt⟩
    have hUsucc : Finset.univ.biUnion (fun t : Fin (m + 1) ↦ O t ∪ E_seq t) =
        (Um ∪ O (Fin.last m)) ∪ E_seq (Fin.last m) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Um, O', E']
      constructor
      · rintro ⟨t, ht⟩
        refine Fin.lastCases ?_ (fun j h ↦ Or.inl (Or.inl ⟨j, h⟩)) t ht
        rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((⟨j, hj⟩ | hO) | hE)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last m, Or.inl hO⟩
        · exact ⟨Fin.last m, Or.inr hE⟩
    have hVsucc : Finset.univ.biUnion E_seq = Vm ∪ E_seq (Fin.last m) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Vm, E']
      constructor
      · rintro ⟨t, ht⟩
        exact Fin.lastCases Or.inr (fun j h ↦ Or.inl ⟨j, h⟩) t ht
      · rintro (⟨j, hj⟩ | hE)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last m, hE⟩
    have hUmO : SucceedsUnder σ Um (O (Fin.last m)) := fun b hb c hc ↦ by
      obtain ⟨t, _, hbt⟩ := Finset.mem_biUnion.mp hb
      exact hord t.castSucc (Fin.last m) (Fin.castSucc_lt_last t) b hbt c
        (Finset.mem_union_left _ hc)
    have hUmOE : SucceedsUnder σ (Um ∪ O (Fin.last m)) (E_seq (Fin.last m)) := fun b hb c hc ↦ by
      rcases Finset.mem_union.mp hb with hbU | hbO
      · obtain ⟨t, _, hbt⟩ := Finset.mem_biUnion.mp hbU
        exact hord t.castSucc (Fin.last m) (Fin.castSucc_lt_last t) b hbt c
          (Finset.mem_union_right _ hc)
      · exact hwithin (Fin.last m) b hbO c hc
    have hstep1 := hf Vm (Um ∪ O (Fin.last m)) (E_seq (Fin.last m))
      (hsubUV.trans Finset.subset_union_left) hUmOE
    have hstep2 := hf Vm Um (O (Fin.last m)) hsubUV hUmO
    rw [Finset.union_comm Vm (O (Fin.last m))] at hstep2
    have hIio_last : (Finset.Iio (Fin.last m)).biUnion E_seq = Vm := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_Iio, Finset.mem_univ, true_and, Vm, E']
      exact ⟨fun ⟨t, hlt, hxt⟩ ↦ ⟨⟨t.val, hlt⟩, hxt⟩,
        fun ⟨j, hxj⟩ ↦ ⟨j.castSucc, Fin.castSucc_lt_last j, hxj⟩⟩
    have hIio_cast : ∀ j : Fin m,
        (Finset.Iio j.castSucc).biUnion E_seq = (Finset.Iio j).biUnion E' := fun j ↦ by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_Iio, E']
      exact ⟨fun ⟨t, hlt, hxt⟩ ↦ ⟨⟨t.val, lt_trans hlt j.isLt⟩, hlt, hxt⟩,
        fun ⟨t, hlt, hxt⟩ ↦ ⟨t.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hlt, hxt⟩⟩
    rw [hUsucc, hVsucc, Fin.sum_univ_castSucc, hIio_last]
    have hsum_eq : ∑ j : Fin m,
        (f (O j.castSucc ∪ (Finset.Iio j.castSucc).biUnion E_seq) -
          f ((Finset.Iio j.castSucc).biUnion E_seq)) =
        ∑ j : Fin m,
          (f (O' j ∪ (Finset.Iio j).biUnion E') - f ((Finset.Iio j).biUnion E')) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hIio_cast j]
    rw [hsum_eq]
    linarith

/-- Prefix marginal cost-sharing scheme induced by an ordering `σ : Fin n ≃ E` on a set function
`f : Finset E → ℝ`: each `i ∈ A` receives its marginal contribution upon joining the `σ`-prefix
of `A` preceding `i`. -/
noncomputable def prefixCostShare {E : Type*} [DecidableEq E] {n : ℕ} (σ : Fin n ≃ E)
    (f : Finset E → ℝ) (i : E) (A : Finset E) : ℝ :=
  if i ∈ A then
    f (A.filter (fun k ↦ σ.symm k ≤ σ.symm i)) - f (A.filter (fun k ↦ σ.symm k < σ.symm i))
  else 0

/-- Definitional formula for `Optimization.prefixCostShare`. -/
theorem prefixCostShare_def {E : Type*} [DecidableEq E] {n : ℕ} (σ : Fin n ≃ E)
    (f : Finset E → ℝ) :
    prefixCostShare σ f = fun i A ↦
      if i ∈ A then
        f (A.filter (fun k ↦ σ.symm k ≤ σ.symm i)) - f (A.filter (fun k ↦ σ.symm k < σ.symm i))
      else 0 := by rfl

/-- Pointwise evaluation of `Optimization.prefixCostShare`. -/
@[simp, grind =]
theorem prefixCostShare_apply {E : Type*} [DecidableEq E] {n : ℕ} (σ : Fin n ≃ E)
    (f : Finset E → ℝ) (i : E) (A : Finset E) :
    prefixCostShare σ f i A =
      if i ∈ A then
        f (A.filter (fun k ↦ σ.symm k ≤ σ.symm i)) - f (A.filter (fun k ↦ σ.symm k < σ.symm i))
      else 0 := by rfl

/-- The prefix cost shares telescope to `f A - f ∅`. -/
theorem sum_prefixCostShare {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ} (σ : Fin n ≃ E)
    (f : Finset E → ℝ) (A : Finset E) :
    ∑ i : E, prefixCostShare σ f i A = f A - f ∅ := by
  let P : ℕ → Finset E := fun m ↦ A.filter (fun k ↦ (σ.symm k : ℕ) < m)
  rw [(Equiv.sum_comp σ (fun i ↦ prefixCostShare σ f i A)).symm]
  have hterm : ∀ j : Fin n, prefixCostShare σ f (σ j) A = f (P (j.val + 1)) - f (P j.val) := by
    intro j
    rw [prefixCostShare_apply, σ.symm_apply_apply]
    by_cases hj : σ j ∈ A
    · simp only [hj, ↓reduceIte]
      have h1 : A.filter (fun k ↦ σ.symm k ≤ j) = P (j.val + 1) := by
        ext k; simp [P]
      have h2 : A.filter (fun k ↦ σ.symm k < j) = P j.val := by
        ext k; simp [P]
      rw [h1, h2]
    · simp only [hj, ↓reduceIte]
      have hPeq : P (j.val + 1) = P j.val := by
        ext k
        simp only [P, Finset.mem_filter, Nat.lt_succ_iff]
        exact ⟨fun ⟨hkA, hle⟩ ↦ ⟨hkA, lt_of_le_of_ne hle fun heq ↦ hj <| by
          have : k = σ j := by rw [← Fin.ext heq, σ.apply_symm_apply]
          exact this ▸ hkA⟩, fun ⟨hkA, hlt⟩ ↦ ⟨hkA, le_of_lt hlt⟩⟩
      rw [hPeq, sub_self]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ f (P (m + 1)) - f (P m)) n,
    Finset.sum_range_sub (fun m ↦ f (P m)) n]
  have hPn : P n = A := by ext k; simp [P]
  have hP0 : P 0 = ∅ := by ext k; simp [P]
  rw [hPn, hP0]

/-- Any normalized monotone submodular-order set function admits an exact (`β = 1`)
cross-monotone cost-sharing scheme given by `prefixCostShare σ f`. -/
theorem isCostSharingScheme_prefixCostShare {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {σ : Fin n ≃ E} {f : Finset E → ℝ} (hf0 : f ∅ = 0) (hmono : Monotone f)
    (hf : IsSubmodularOrder σ f) : IsCostSharingScheme f 1 (prefixCostShare σ f) := by
  rw [isCostSharingScheme_iff]
  refine ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro i A
    rw [prefixCostShare_apply]
    split_ifs
    · have hsub : A.filter (fun k ↦ σ.symm k < σ.symm i) ⊆
          A.filter (fun k ↦ σ.symm k ≤ σ.symm i) := fun k hk ↦ by
        simp only [Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, le_of_lt hk.2⟩
      exact sub_nonneg.mpr (hmono hsub)
    · exact le_rfl
  · intro i A hi
    simp [prefixCostShare_apply, hi]
  · intro A
    rw [sum_prefixCostShare, hf0, sub_zero, div_one]
    exact ⟨le_rfl, le_rfl⟩
  · intro i A B hAB
    simp only [prefixCostShare_apply, Finset.mem_insert_self, ↓reduceIte]
    let Alt := (insert i A).filter (fun k ↦ σ.symm k < σ.symm i)
    let Blt := (insert i B).filter (fun k ↦ σ.symm k < σ.symm i)
    have hsub : Alt ⊆ Blt := Finset.filter_subset_filter _ (Finset.insert_subset_insert i hAB)
    have hsucc : SucceedsUnder σ Blt {i} := fun b hb c hc ↦ by
      rw [Finset.mem_singleton.mp hc]
      exact (Finset.mem_filter.mp hb).2
    have hsplit : ∀ S : Finset E, (insert i S).filter (fun k ↦ σ.symm k ≤ σ.symm i) =
        ((insert i S).filter (fun k ↦ σ.symm k < σ.symm i)) ∪ {i} := fun S ↦ by
      ext k
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hk, hlt⟩
        · exact Or.inr (σ.symm.injective heq)
      · rintro (⟨hk, hlt⟩ | hki)
        · exact ⟨hk, le_of_lt hlt⟩
        · subst hki; exact ⟨Finset.mem_insert_self _ _, le_rfl⟩
    rw [hsplit A, hsplit B]
    exact hf Alt Blt {i} hsub hsucc

/-- Correlation gap at most `2` for normalized monotone submodular-order set functions:
if `f ∅ = 0`, `Monotone f`, `IsSubmodularOrder σ f`, and `ProbabilityTheory.IsProbDist μ`, then
`∑ A, μ A * f A ≤ 2 * multilinearExtension f (ProbabilityTheory.setMarginal μ)`. -/
theorem sum_mul_le_two_mul_multilinearExtension_of_isSubmodularOrder {E : Type*} [Fintype E]
    [DecidableEq E] {n : ℕ} {σ : Fin n ≃ E} {f : Finset E → ℝ} (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hf : IsSubmodularOrder σ f) {μ : Finset E → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) :
    ∑ A : Finset E, μ A * f A ≤
      2 * multilinearExtension f (ProbabilityTheory.setMarginal μ) := by
  simpa only [mul_one] using
    sum_mul_le_two_mul_beta_mul_multilinearExtension_of_costSharing hmono
      (isCostSharingScheme_prefixCostShare hf0 hmono hf) hμ

end SubmodularOrder

/-! ### Concrete non-vacuity and separation witnesses -/

section Witnesses

private noncomputable def pairSingletonDistFinTwo (S : Finset (Fin 2)) : ℝ :=
  if S = ({0} : Finset (Fin 2)) ∨ S = ({1} : Finset (Fin 2)) then 1 / 2 else 0

private lemma isProbDist_pairSingletonDistFinTwo :
    ProbabilityTheory.IsProbDist pairSingletonDistFinTwo := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun S ↦ by dsimp only [pairSingletonDistFinTwo]; split_ifs <;> norm_num, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ
    ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))))]
  · rw [Finset.sum_pair (by decide)]
    norm_num [pairSingletonDistFinTwo]
  · intro S _ hS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    simp [pairSingletonDistFinTwo, hS.1, hS.2]

private lemma setMarginal_pairSingletonDistFinTwo (i : Fin 2) :
    ProbabilityTheory.setMarginal pairSingletonDistFinTwo i = 1 / 2 := by
  rw [ProbabilityTheory.setMarginal_apply, ← Finset.sum_subset (Finset.subset_univ
    ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))))]
  · rw [Finset.sum_pair (by decide)]
    fin_cases i <;> norm_num [pairSingletonDistFinTwo]
  · intro S _ hS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    split_ifs <;> simp [pairSingletonDistFinTwo, hS.1, hS.2]

/-- Concrete `Fin 2` witness: the unit coverage function `f S = if S.Nonempty then 1 else 0` is
normalized, monotone, submodular, and admits a `1`-approximate cross-monotone cost-sharing scheme;
under the correlated distribution placing mass `1 / 2` on `{0}` and `{1}`, its correlated
expectation is `1` while its multilinear extension at the marginal vector `(1 / 2, 1 / 2)` is
`3 / 4`, yielding correlation gap `4 / 3`. -/
theorem exists_correlated_gap_four_thirds_fin_two :
    ∃ (f : Finset (Fin 2) → ℝ) (μ : Finset (Fin 2) → ℝ),
      f ∅ = 0 ∧ Monotone f ∧ TauCeti.IsSubmodular f ∧
        IsSubmodularOrder (Equiv.refl (Fin 2)) f ∧
        IsCostSharingScheme f 1 (prefixCostShare (Equiv.refl (Fin 2)) f) ∧
        ProbabilityTheory.IsProbDist μ ∧
        (∑ A : Finset (Fin 2), μ A * f A) = 1 ∧
        multilinearExtension f (ProbabilityTheory.setMarginal μ) = 3 / 4 ∧
        (∑ A : Finset (Fin 2), μ A * f A) /
          multilinearExtension f (ProbabilityTheory.setMarginal μ) = 4 / 3 := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ if S.Nonempty then 1 else 0
  have hf0 : f ∅ = 0 := by simp [f]
  have hmono : Monotone f := fun S T hST ↦ by
    dsimp only [f]
    split_ifs with hS hT
    · exact le_rfl
    · exact absurd (hS.mono hST) hT
    · exact zero_le_one
    · exact le_rfl
  have hfsub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    dsimp only [f]
    by_cases hS : S.Nonempty <;> by_cases hT : T.Nonempty
    · split_ifs <;> norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp [hS]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp [hT]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.not_nonempty_iff_eq_empty.mp hT]; simp
  have hso : IsSubmodularOrder (Equiv.refl (Fin 2)) f :=
    isSubmodularOrder_of_isSubmodular (Equiv.refl (Fin 2)) hfsub
  have hcs : IsCostSharingScheme f 1 (prefixCostShare (Equiv.refl (Fin 2)) f) :=
    isCostSharingScheme_prefixCostShare hf0 hmono hso
  have hcorr : ∑ A : Finset (Fin 2), pairSingletonDistFinTwo A * f A = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ
      ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))))]
    · rw [Finset.sum_pair (by decide)]
      norm_num [pairSingletonDistFinTwo, f]
    · intro S _ hS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      simp [pairSingletonDistFinTwo, hS.1, hS.2]
  have hmarg : ProbabilityTheory.setMarginal pairSingletonDistFinTwo =
      fun _ : Fin 2 ↦ (1 / 2 : ℝ) :=
    funext setMarginal_pairSingletonDistFinTwo
  have hml : multilinearExtension f (ProbabilityTheory.setMarginal pairSingletonDistFinTwo) =
      3 / 4 := by
    rw [hmarg, multilinearExtension_apply]
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
        {∅, ({0} : Finset (Fin 2)), ({1} : Finset (Fin 2)), Finset.univ} := by decide
    have hind : ∀ A : Finset (Fin 2),
        bernoulliSetDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) A = 1 / 4 := by
      intro A
      rw [bernoulliSetDist_apply]
      have hcard : A.card + Aᶜ.card = 2 := by simp
      simp only [Finset.prod_const]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, hcard]
      norm_num
    simp_rw [hind]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hne0 : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
    have hne1 : ({1} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 1
    have hneu : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
    simp only [f, Finset.not_nonempty_empty, hne0, hne1, hneu, ↓reduceIte]
    norm_num
  refine ⟨f, pairSingletonDistFinTwo, hf0, hmono, hfsub, hso, hcs,
    isProbDist_pairSingletonDistFinTwo, hcorr, hml, ?_⟩
  rw [hcorr, hml]
  norm_num

private def sepValFinThree (S : Finset (Fin 3)) : ℕ :=
  if S = Finset.univ then 3
  else if (2 : Fin 3) ∈ S ∨ S = {0, 1} then 2
  else if S.Nonempty then 1
  else 0

/-- Concrete `Fin 3` separation witness: there exists a normalized monotone set function on `Fin 3`
that has submodular order under `Equiv.refl (Fin 3)` (and thus admits an exact cross-monotone
cost-sharing scheme and correlation gap at most `2`) while failing `TauCeti.IsSubmodular`. -/
theorem exists_isSubmodularOrder_not_isSubmodular_fin_three :
    ∃ f : Finset (Fin 3) → ℝ,
      f ∅ = 0 ∧ Monotone f ∧ IsSubmodularOrder (Equiv.refl (Fin 3)) f ∧
        ¬ TauCeti.IsSubmodular f := by
  let f : Finset (Fin 3) → ℝ := fun S ↦ (sepValFinThree S : ℝ)
  have hf0 : f ∅ = 0 := by
    have h0 : sepValFinThree ∅ = 0 := by decide
    simp [f, h0]
  have hmono_nat : ∀ A B : Finset (Fin 3), A ⊆ B → sepValFinThree A ≤ sepValFinThree B := by
    decide
  have hmono : Monotone f := fun A B hAB ↦ Nat.cast_le.mpr (hmono_nat A B hAB)
  have hso_nat : ∀ A B C : Finset (Fin 3), A ⊆ B → (∀ b ∈ B, ∀ c ∈ C, b < c) →
      sepValFinThree (B ∪ C) + sepValFinThree A ≤ sepValFinThree B + sepValFinThree (A ∪ C) := by
    decide
  have hso : IsSubmodularOrder (Equiv.refl (Fin 3)) f := fun A B C hAB hBC ↦ by
    have hreal : (sepValFinThree (B ∪ C) : ℝ) + (sepValFinThree A : ℝ) ≤
        (sepValFinThree B : ℝ) + (sepValFinThree (A ∪ C) : ℝ) := by
      exact_mod_cast hso_nat A B C hAB hBC
    dsimp only [f]
    linarith
  have hnot_sub : ¬ TauCeti.IsSubmodular f := by
    intro hf
    have hbad := hf.apply ({0, 2} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
    have hu : ({0, 2} : Finset (Fin 3)) ⊔ {1, 2} = Finset.univ := by decide
    have hi : ({0, 2} : Finset (Fin 3)) ⊓ {1, 2} = {2} := by decide
    rw [hu, hi] at hbad
    have h1 : sepValFinThree (Finset.univ : Finset (Fin 3)) = 3 := by decide
    have h2 : sepValFinThree ({2} : Finset (Fin 3)) = 2 := by decide
    have h3 : sepValFinThree ({0, 2} : Finset (Fin 3)) = 2 := by decide
    have h4 : sepValFinThree ({1, 2} : Finset (Fin 3)) = 2 := by decide
    dsimp only [f] at hbad
    rw [h1, h2, h3, h4] at hbad
    norm_num at hbad
  exact ⟨f, hf0, hmono, hso, hnot_sub⟩

end Witnesses

end Optimization

end
