module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Factorial Localization and Integral Scaled Adams Weight Projectors

This module develops the Kratzer–Soulé factorial localization theory for polynomial Adams
operations over `ℤ[1/N!]` (`Localization.Away (N.factorial : ℤ)`). Evaluating a degree-`N`
polynomial Adams action `ψ^k(x) = ∑_{j = 0}^N k^j c_j` at the `N + 1` consecutive integer
multipliers `k = 1, 2, …, N + 1` produces nodal difference products equal to
`(-1)^(N - i) * i! * (N - i)!`, so scaling by `(-1)^(N - i) * Nat.choose N i` clears every
Lagrange denominator to `N!` already over `ℤ`. Inverting `N!` then yields mutually orthogonal
idempotent Adams weight projectors and an explicit direct-sum eigenspace decomposition.

## Main declarations

* `adamsNode`, `nodalQuotientPoly`, `scaledNodePoly`: consecutive positive integer nodes
  `k ↦ (k + 1 : ℤ)` and the `N!`-scaled Lagrange basis in `Polynomial ℤ`.
* `sum_coeff_scaledNodePoly_mul_pow`: exact integral Vandermonde coefficient-power inversion.
* `FactorialInvRing`, `isUnit_factorial_in_factorialInvRing`, `factorialInvRingLift`: universal
  ring `Localization.Away (N.factorial : ℤ)` in which `N!` is invertible.
* `PolynomialAdamsModule`, `weightSubmodule`, `integralScaledWeightProj`: degree-`≤ N` polynomial
  Adams modules, weight eigensubmodules, and pre-localized `N!`-scaled projectors.
* `factorialWeightProj`, `factorialAdamsSplittingEquiv`, `universalFactorialAdamsSplittingEquiv`:
  localized Adams weight projectors and direct-sum splitting `M ≃ₗ[R] ∀ j, M^(j)`.
* `unipotentFactorialAdamsModule`, `not_isUnit_three_in_factorialInvRing_two`,
  `diagParityElem_not_mem_iSup_weightSubmodule`, `modTwoAdamsModule_weightSubmodule_inf_ne_bot`:
  non-diagonal `(ℤ[1/2!])³` witness and three sharpness counterexamples.

## Source correspondence

* C. Kratzer, *Opérations d'Adams et représentations de groupes*, Comment. Math. Helv. 55 (1980),
  233–254, Sections 4–5 (`\label{sec:floc-main}`).
* C. Soulé, *Opérations en K-théorie algébrique*, Canad. J. Math. 37 (1985), 488–550, Section 1.4
  (`\label{thm:floc-splitting-equiv}`).
-/

public section

namespace PaperLib.KTheory.AdamsProjector.FactorialLocalization

open Polynomial

/-! ### Consecutive positive integer Adams nodes and exact factorial node differences -/

section ConsecutiveNodes

/-- The `k`-th positive integer Adams multiplier node `(k + 1 : ℤ)` corresponding to `ψ^(k + 1)`. -/
def adamsNode (k : ℕ) : ℤ := ((k + 1 : ℕ) : ℤ)

@[simp]
theorem adamsNode_eq_add_one (k : ℕ) : adamsNode k = (k : ℤ) + 1 := by
  unfold adamsNode
  push_cast
  rfl

theorem adamsNode_pos (k : ℕ) : (0 : ℤ) < adamsNode k := by
  rw [adamsNode_eq_add_one]
  omega

theorem adamsNode_sub_adamsNode (a b : ℕ) : adamsNode a - adamsNode b = (a : ℤ) - (b : ℤ) := by
  rw [adamsNode_eq_add_one, adamsNode_eq_add_one]
  ring

theorem adamsNode_injective : Function.Injective adamsNode := by
  intro a b hab
  have hsub : adamsNode a - adamsNode b = 0 := sub_eq_zero.mpr hab
  rw [adamsNode_sub_adamsNode] at hsub
  omega

theorem setInjOn_adamsNode_fin (N : ℕ) :
    Set.InjOn (fun i : Fin (N + 1) ↦ adamsNode i.val) (Finset.univ : Finset (Fin (N + 1))) :=
  fun _ _ _ _ hij ↦ Fin.ext (adamsNode_injective hij)

private lemma prod_range_sub_self_eq_factorial (i : ℕ) :
    (∏ r ∈ Finset.range i, ((i : ℤ) - (r : ℤ))) = (i.factorial : ℤ) := by
  induction i with
  | zero => simp
  | succ m ih =>
      have hshift :
          (∏ r ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℤ) - (r : ℤ))) =
            (((m + 1 : ℕ) : ℤ)) * ∏ r ∈ Finset.range m, ((m : ℤ) - (r : ℤ)) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, sub_zero]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        push_cast
        ring
      rw [hshift, ih, Nat.factorial_succ]
      push_cast
      rfl

/-- Erasing `i` from `Finset.range (M + 1)` for `i ≤ M` yields the exact signed two-factorial
product `(-1)^(M - i) * i! * (M - i)!` over `ℤ`. -/
theorem prod_sub_erase_range_eq_signed_factorials {i M : ℕ} (hiM : i ≤ M) :
    (∏ r ∈ (Finset.range (M + 1)).erase i, ((i : ℤ) - (r : ℤ))) =
      (-1 : ℤ) ^ (M - i) * (i.factorial : ℤ) * ((M - i).factorial : ℤ) := by
  refine Nat.le_induction ?_ ?_ M hiM
  · have herase : (Finset.range (i + 1)).erase i = Finset.range i := by
      rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
    rw [herase, Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact prod_range_sub_self_eq_factorial i
  · intro m him ih
    have hnotmem : m + 1 ∉ (Finset.range (m + 1)).erase i := fun hmem ↦
      Finset.notMem_range_self (Finset.mem_of_mem_erase hmem)
    have herase :
        (Finset.range (m + 2)).erase i = insert (m + 1) ((Finset.range (m + 1)).erase i) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
      omega
    have hsub_eq : m + 1 - i = (m - i) + 1 := by omega
    have hterm : ((i : ℤ) - ((m + 1 : ℕ) : ℤ)) = (-1 : ℤ) * (((m - i) + 1 : ℕ) : ℤ) := by
      push_cast
      omega
    rw [herase, Finset.prod_insert hnotmem, ih, hsub_eq, pow_succ, Nat.factorial_succ, hterm]
    push_cast
    ring

/-- Over the consecutive Adams nodes `{1, 2, …, N + 1}`, the product of `(i + 1) - (r + 1)` over
all `r ≠ i` in `Fin (N + 1)` equals `(-1)^(N - i) * i! * (N - i)!`. -/
theorem prod_adamsNode_sub_erase_eq (N : ℕ) (i : Fin (N + 1)) :
    (∏ r ∈ (Finset.univ : Finset (Fin (N + 1))).erase i, (adamsNode i.val - adamsNode r.val)) =
      (-1 : ℤ) ^ (N - i.val) * (i.val.factorial : ℤ) * ((N - i.val).factorial : ℤ) := by
  have hbij :
      (∏ r ∈ (Finset.univ : Finset (Fin (N + 1))).erase i, (adamsNode i.val - adamsNode r.val)) =
        ∏ r ∈ (Finset.range (N + 1)).erase i.val, ((i.val : ℤ) - (r : ℤ)) := by
    refine Finset.prod_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_erase.mp hr with ⟨hrne, _⟩
      exact Finset.mem_erase.mpr ⟨fun hv ↦ hrne (Fin.ext hv), Finset.mem_range.mpr r.isLt⟩
    · exact fun _ _ _ _ hval ↦ Fin.ext hval
    · intro m hm
      rcases Finset.mem_erase.mp hm with ⟨hmne, hmrange⟩
      refine ⟨⟨m, Finset.mem_range.mp hmrange⟩, ?_, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun hfin ↦ hmne (congrArg Fin.val hfin), Finset.mem_univ _⟩
    · exact fun r _ ↦ adamsNode_sub_adamsNode i.val r.val
  rw [hbij]
  exact prod_sub_erase_range_eq_signed_factorials (Nat.le_of_lt_succ i.isLt)

/-- The signed binomial scaling factor `(-1)^(N - i) * Nat.choose N i` in `ℤ` that clears the
`i`-th consecutive-node Lagrange denominator to `N!`. -/
def scaledNodeSignChoose (N : ℕ) (i : Fin (N + 1)) : ℤ :=
  (-1 : ℤ) ^ (N - i.val) * (Nat.choose N i.val : ℤ)

theorem scaledNodeSignChoose_ne_zero (N : ℕ) (i : Fin (N + 1)) :
    scaledNodeSignChoose N i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_of_lt_succ i.isLt))))

/-- Multiplying the `i`-th node-difference product by `scaledNodeSignChoose N i` yields `N!`
over `ℤ` with zero denominators. -/
theorem scaledNodeSignChoose_mul_prod_adamsNode_sub (N : ℕ) (i : Fin (N + 1)) :
    scaledNodeSignChoose N i *
        (∏ r ∈ (Finset.univ : Finset (Fin (N + 1))).erase i, (adamsNode i.val - adamsNode r.val)) =
      (N.factorial : ℤ) := by
  rw [prod_adamsNode_sub_erase_eq, scaledNodeSignChoose]
  have hsign : ((-1 : ℤ) ^ (N - i.val)) * ((-1 : ℤ) ^ (N - i.val)) = 1 := by
    rw [← mul_pow]
    norm_num
  have hchoose :
      (Nat.choose N i.val : ℤ) * (i.val.factorial : ℤ) * ((N - i.val).factorial : ℤ) =
        (N.factorial : ℤ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.isLt)
  calc
    ((-1 : ℤ) ^ (N - i.val) * (Nat.choose N i.val : ℤ)) *
        ((-1 : ℤ) ^ (N - i.val) * (i.val.factorial : ℤ) * ((N - i.val).factorial : ℤ))
      = ((-1 : ℤ) ^ (N - i.val) * (-1 : ℤ) ^ (N - i.val)) *
          ((Nat.choose N i.val : ℤ) * (i.val.factorial : ℤ) * ((N - i.val).factorial : ℤ)) := by
          ring
    _ = 1 * (N.factorial : ℤ) := by rw [hsign, hchoose]
    _ = (N.factorial : ℤ) := one_mul _

end ConsecutiveNodes

/-! ### Integral `N!`-scaled consecutive-node Lagrange polynomials and coefficient inversion -/

section ScaledLagrangeBasis

/-- The monic nodal quotient polynomial `∏_{r ≠ i} (X - C (r + 1))` in `Polynomial ℤ` associated
with the `i`-th consecutive positive integer node. -/
noncomputable def nodalQuotientPoly (N : ℕ) (i : Fin (N + 1)) : Polynomial ℤ :=
  ∏ r ∈ (Finset.univ : Finset (Fin (N + 1))).erase i, (X - C (((r.val + 1 : ℕ) : ℤ)))

theorem monic_nodalQuotientPoly (N : ℕ) (i : Fin (N + 1)) : (nodalQuotientPoly N i).Monic :=
  monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)

theorem degree_nodalQuotientPoly (N : ℕ) (i : Fin (N + 1)) :
    (nodalQuotientPoly N i).degree = (N : WithBot ℕ) := by
  unfold nodalQuotientPoly
  rw [degree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  have hsum : (∑ r ∈ (Finset.univ : Finset (Fin (N + 1))).erase i,
      (X - C (((r.val + 1 : ℕ) : ℤ))).degree) =
      ∑ _r ∈ (Finset.univ : Finset (Fin (N + 1))).erase i, (1 : WithBot ℕ) :=
    Finset.sum_congr rfl (fun _ _ ↦ degree_X_sub_C _)
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  simp

theorem eval_nodalQuotientPoly_self (N : ℕ) (i : Fin (N + 1)) :
    (nodalQuotientPoly N i).eval (((i.val + 1 : ℕ) : ℤ)) =
      (-1 : ℤ) ^ (N - i.val) * (i.val.factorial : ℤ) * ((N - i.val).factorial : ℤ) := by
  unfold nodalQuotientPoly
  rw [eval_prod]
  have hcongr : (∏ r ∈ (Finset.univ : Finset (Fin (N + 1))).erase i,
      (X - C (((r.val + 1 : ℕ) : ℤ))).eval (((i.val + 1 : ℕ) : ℤ))) =
      ∏ r ∈ (Finset.univ : Finset (Fin (N + 1))).erase i, (adamsNode i.val - adamsNode r.val) :=
    Finset.prod_congr rfl fun _ _ ↦ by simp [adamsNode]
  rw [hcongr]
  exact prod_adamsNode_sub_erase_eq N i

theorem eval_nodalQuotientPoly_of_ne (N : ℕ) {i r : Fin (N + 1)} (hri : r ≠ i) :
    (nodalQuotientPoly N i).eval (((r.val + 1 : ℕ) : ℤ)) = 0 := by
  unfold nodalQuotientPoly
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩) (by simp)

/-- The integral `N!`-scaled Lagrange basis polynomial in `Polynomial ℤ` for the consecutive
positive integer nodes `{1, 2, …, N + 1}`. -/
noncomputable def scaledNodePoly (N : ℕ) (i : Fin (N + 1)) : Polynomial ℤ :=
  C ((-1 : ℤ) ^ (N - i.val) * (Nat.choose N i.val : ℤ)) *
    ∏ r ∈ (Finset.univ : Finset (Fin (N + 1))).erase i, (X - C (((r.val + 1 : ℕ) : ℤ)))

theorem scaledNodePoly_eq_C_mul_nodalQuotientPoly (N : ℕ) (i : Fin (N + 1)) :
    scaledNodePoly N i = C (scaledNodeSignChoose N i) * nodalQuotientPoly N i := by rfl

theorem eval_scaledNodePoly_self (N : ℕ) (i : Fin (N + 1)) :
    (scaledNodePoly N i).eval (((i.val + 1 : ℕ) : ℤ)) = (N.factorial : ℤ) := by
  rw [scaledNodePoly_eq_C_mul_nodalQuotientPoly, eval_mul, eval_C, eval_nodalQuotientPoly_self,
    ← prod_adamsNode_sub_erase_eq N i]
  exact scaledNodeSignChoose_mul_prod_adamsNode_sub N i

theorem eval_scaledNodePoly_of_ne (N : ℕ) {i r : Fin (N + 1)} (hri : r ≠ i) :
    (scaledNodePoly N i).eval (((r.val + 1 : ℕ) : ℤ)) = 0 := by
  rw [scaledNodePoly_eq_C_mul_nodalQuotientPoly, eval_mul, eval_nodalQuotientPoly_of_ne N hri,
    mul_zero]

theorem eval_scaledNodePoly (N : ℕ) (i r : Fin (N + 1)) :
    (scaledNodePoly N i).eval (((r.val + 1 : ℕ) : ℤ)) =
      if r = i then (N.factorial : ℤ) else 0 := by
  split_ifs with hri
  · exact hri ▸ eval_scaledNodePoly_self N r
  · exact eval_scaledNodePoly_of_ne N hri

theorem degree_scaledNodePoly (N : ℕ) (i : Fin (N + 1)) :
    (scaledNodePoly N i).degree = (N : WithBot ℕ) := by
  rw [scaledNodePoly_eq_C_mul_nodalQuotientPoly, degree_C_mul (scaledNodeSignChoose_ne_zero N i)]
  exact degree_nodalQuotientPoly N i

theorem scaledNodePoly_ne_zero (N : ℕ) (i : Fin (N + 1)) : scaledNodePoly N i ≠ 0 := fun hzero ↦ by
  have hdeg := degree_scaledNodePoly N i
  rw [hzero, degree_zero] at hdeg
  exact WithBot.bot_ne_coe hdeg

theorem coeff_scaledNodePoly_eq_zero_of_gt (N : ℕ) (i : Fin (N + 1)) {m : ℕ} (hm : N < m) :
    (scaledNodePoly N i).coeff m = 0 :=
  coeff_eq_zero_of_degree_lt ((degree_scaledNodePoly N i).trans_lt (WithBot.coe_lt_coe.mpr hm))

theorem coeff_scaledNodePoly_top (N : ℕ) (i : Fin (N + 1)) :
    (scaledNodePoly N i).coeff N = (-1 : ℤ) ^ (N - i.val) * (Nat.choose N i.val : ℤ) := by
  rw [scaledNodePoly_eq_C_mul_nodalQuotientPoly, coeff_C_mul]
  have hdeg := natDegree_eq_of_degree_eq_some (degree_nodalQuotientPoly N i)
  have hlead : (nodalQuotientPoly N i).coeff (nodalQuotientPoly N i).natDegree = 1 :=
    (monic_nodalQuotientPoly N i).leadingCoeff
  rw [hdeg] at hlead
  rw [hlead, mul_one]
  rfl

/-- Integral Lagrange interpolation over `ℤ`: every integer polynomial `P` of degree strictly
less than `N + 1` satisfies `∑_i C (P.eval (i + 1)) * scaledNodePoly N i = C (N!) * P`. -/
theorem sum_eval_mul_scaledNodePoly (N : ℕ) (P : Polynomial ℤ)
    (hdeg : P.degree < ((N + 1 : ℕ) : WithBot ℕ)) :
    (∑ i : Fin (N + 1), C (P.eval (((i.val + 1 : ℕ) : ℤ))) * scaledNodePoly N i) =
      C (N.factorial : ℤ) * P := by
  have hcard : (((Finset.univ : Finset (Fin (N + 1))).card : ℕ) : WithBot ℕ) =
      ((N + 1 : ℕ) : WithBot ℕ) := by rw [Finset.card_fin]
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq
    (Finset.univ : Finset (Fin (N + 1))) (setInjOn_adamsNode_fin N) ?_ ?_ ?_
  · rw [hcard]
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (by simp)).mpr fun i _ ↦ ?_)
    refine lt_of_le_of_lt (degree_mul_le _ _)
      (lt_of_le_of_lt (add_le_add degree_C_le (le_of_eq (degree_scaledNodePoly N i))) ?_)
    rw [zero_add]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N)
  · rw [hcard]
    refine lt_of_le_of_lt (degree_mul_le _ _)
      (lt_of_le_of_lt (add_le_add degree_C_le (le_refl P.degree)) ?_)
    simpa only [zero_add] using hdeg
  · intro r _
    rw [eval_finsetSum, eval_mul, eval_C]
    change (∑ i : Fin (N + 1),
        (C (P.eval (((i.val + 1 : ℕ) : ℤ))) * scaledNodePoly N i).eval (((r.val + 1 : ℕ) : ℤ))) =
      (N.factorial : ℤ) * P.eval (((r.val + 1 : ℕ) : ℤ))
    have hterm : ∀ i : Fin (N + 1),
        (C (P.eval (((i.val + 1 : ℕ) : ℤ))) * scaledNodePoly N i).eval (((r.val + 1 : ℕ) : ℤ)) =
          if i = r then P.eval (((r.val + 1 : ℕ) : ℤ)) * (N.factorial : ℤ) else 0 := fun i ↦ by
      by_cases hir : i = r
      · subst hir
        rw [eval_mul, eval_C, eval_scaledNodePoly_self]
        simp only [↓reduceIte]
      · rw [eval_mul, eval_C, eval_scaledNodePoly_of_ne N (fun h ↦ hir h.symm), mul_zero]
        simp only [hir, ↓reduceIte]
    simp_rw [hterm]
    simp [mul_comm]

/-- Monomial interpolation identity in `Polynomial ℤ`: for every exponent `r : Fin (N + 1)`,
summing `(i + 1)^r * scaledNodePoly N i` over `i : Fin (N + 1)` recovers `(N!) * X^r`. -/
theorem sum_pow_mul_scaledNodePoly (N : ℕ) (r : Fin (N + 1)) :
    (∑ i : Fin (N + 1), C ((((i.val + 1 : ℕ) : ℤ)) ^ r.val) * scaledNodePoly N i) =
      C (N.factorial : ℤ) * X ^ r.val := by
  have hdeg : (X ^ r.val : Polynomial ℤ).degree < ((N + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr r.isLt
  simpa only [eval_pow, eval_X] using sum_eval_mul_scaledNodePoly N (X ^ r.val) hdeg

/-- Integral coefficient-power inversion identity over `ℤ`: the `(N + 1) × (N + 1)` matrix of
coefficients of `scaledNodePoly N` multiplies the consecutive-node Vandermonde matrix
`((i + 1)^r)` to `(N!) * I`. -/
theorem sum_coeff_scaledNodePoly_mul_pow (N : ℕ) (j r : Fin (N + 1)) :
    (∑ i : Fin (N + 1), (scaledNodePoly N i).coeff j.val * (((i.val + 1 : ℕ) : ℤ)) ^ r.val) =
      if j = r then (N.factorial : ℤ) else 0 := by
  have hpoly := congrArg (fun p : Polynomial ℤ ↦ p.coeff j.val) (sum_pow_mul_scaledNodePoly N r)
  rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at hpoly
  have hcongr :
      (∑ i : Fin (N + 1), (C ((((i.val + 1 : ℕ) : ℤ)) ^ r.val) * scaledNodePoly N i).coeff j.val) =
        ∑ i : Fin (N + 1), (scaledNodePoly N i).coeff j.val * (((i.val + 1 : ℕ) : ℤ)) ^ r.val :=
    Finset.sum_congr rfl fun i _ ↦ by rw [coeff_C_mul, mul_comm]
  rw [hcongr] at hpoly
  rw [hpoly]
  by_cases hjr : j = r
  · subst hjr
    simp
  · simp [hjr, show j.val ≠ r.val from fun hv ↦ hjr (Fin.ext hv)]

/-- Diagonal specialization (`j = r`) of `sum_coeff_scaledNodePoly_mul_pow`. -/
theorem sum_coeff_scaledNodePoly_mul_pow_self (N : ℕ) (j : Fin (N + 1)) :
    (∑ i : Fin (N + 1), (scaledNodePoly N i).coeff j.val * (((i.val + 1 : ℕ) : ℤ)) ^ j.val) =
      (N.factorial : ℤ) := by
  rw [sum_coeff_scaledNodePoly_mul_pow]
  simp

/-- Off-diagonal specialization (`j ≠ r`) of `sum_coeff_scaledNodePoly_mul_pow`. -/
theorem sum_coeff_scaledNodePoly_mul_pow_of_ne (N : ℕ) {j r : Fin (N + 1)} (hjr : j ≠ r) :
    (∑ i : Fin (N + 1),
        (scaledNodePoly N i).coeff j.val * (((i.val + 1 : ℕ) : ℤ)) ^ r.val) = 0 := by
  rw [sum_coeff_scaledNodePoly_mul_pow]
  simp [hjr]

/-- Ring-cast form of `sum_coeff_scaledNodePoly_mul_pow` in an arbitrary commutative ring `R`. -/
theorem sum_cast_coeff_scaledNodePoly_mul_pow {R : Type*} [CommRing R]
    (N : ℕ) (j r : Fin (N + 1)) :
    (∑ i : Fin (N + 1), (((scaledNodePoly N i).coeff j.val : ℤ) : R) * ((i.val + 1 : R) ^ r.val)) =
      if j = r then (N.factorial : R) else 0 := by
  have h := congrArg (Int.castRingHom R) (sum_coeff_scaledNodePoly_mul_pow N j r)
  simp only [map_sum, map_mul, map_pow, eq_intCast] at h
  have hcast :
      (∑ x : Fin (N + 1),
          (((scaledNodePoly N x).coeff j.val : ℤ) : R) * ((((x.val + 1 : ℕ) : ℤ) : R) ^ r.val)) =
        ∑ i : Fin (N + 1),
          (((scaledNodePoly N i).coeff j.val : ℤ) : R) * ((i.val + 1 : R) ^ r.val) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      congr 2
      push_cast
      rfl
  rw [← hcast, h]
  split_ifs
  · exact Int.cast_natCast N.factorial
  · exact Int.cast_zero

/-- Summing all degree-`≤ N` coefficients of `scaledNodePoly N i` evaluates `scaledNodePoly N i`
at node `1` (`i = 0`), yielding `N!` when `i = 0` and `0` when `i ≠ 0`. -/
theorem sum_coeff_scaledNodePoly (N : ℕ) (i : Fin (N + 1)) :
    (∑ j : Fin (N + 1), (scaledNodePoly N i).coeff j.val) =
      if i = 0 then (N.factorial : ℤ) else 0 := by
  have heval1 : (scaledNodePoly N i).eval 1 =
      ∑ m ∈ Finset.range (N + 1), (scaledNodePoly N i).coeff m := by
    rw [eval_eq_sum_range' (lt_of_le_of_lt
      (natDegree_le_of_degree_le (le_of_eq (degree_scaledNodePoly N i))) (Nat.lt_succ_self N))]
    simp
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ (scaledNodePoly N i).coeff m) (N + 1), ← heval1]
  change (scaledNodePoly N i).eval (((0 : Fin (N + 1)).val + 1 : ℕ) : ℤ) = _
  rw [eval_scaledNodePoly N i 0]
  by_cases hi0 : i = 0
  · subst hi0
    simp
  · simp [hi0, show (0 : Fin (N + 1)) ≠ i from fun h ↦ hi0 h.symm]

end ScaledLagrangeBasis

/-! ### Explicit closed-form scaled Lagrange polynomials for `N = 0`, `N = 1`, and `N = 2` -/

section ExplicitLowDegreeTables

private lemma scaledNodePoly_one_eq_of_eval (i : Fin 2) (q : Polynomial ℤ)
    (hq : q.degree < ((2 : ℕ) : WithBot ℕ)) (h0 : (scaledNodePoly 1 i).eval 1 = q.eval 1)
    (h1 : (scaledNodePoly 1 i).eval 2 = q.eval 2) : scaledNodePoly 1 i = q :=
  Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset (Fin 2))
    (setInjOn_adamsNode_fin 1)
    (by
      rw [degree_scaledNodePoly]
      decide) (by simpa using hq)
    fun r _ ↦ by
      fin_cases r
      · exact h0
      · exact h1

private lemma scaledNodePoly_two_eq_of_eval (i : Fin 3) (q : Polynomial ℤ)
    (hq : q.degree < ((3 : ℕ) : WithBot ℕ)) (h0 : (scaledNodePoly 2 i).eval 1 = q.eval 1)
    (h1 : (scaledNodePoly 2 i).eval 2 = q.eval 2) (h2 : (scaledNodePoly 2 i).eval 3 = q.eval 3) :
    scaledNodePoly 2 i = q :=
  Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset (Fin 3))
    (setInjOn_adamsNode_fin 2)
    (by
      rw [degree_scaledNodePoly]
      decide)
    (by simpa using hq) fun r _ ↦ by
      fin_cases r
      · exact h0
      · exact h1
      · exact h2

/-- For `N = 0`, the unique scaled Lagrange polynomial at `i = 0` is the constant polynomial `1`. -/
@[simp]
theorem scaledNodePoly_zero (i : Fin 1) : scaledNodePoly 0 i = 1 := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  unfold scaledNodePoly
  simp

/-- For `N = 1` (nodes `1, 2`), the `i = 0` scaled Lagrange polynomial is `2 - X`. -/
theorem scaledNodePoly_one_zero : scaledNodePoly 1 0 = C 2 - X :=
  scaledNodePoly_one_eq_of_eval 0 (C 2 - X) (by compute_degree!)
    (by simpa using eval_scaledNodePoly 1 0 0) (by simpa using eval_scaledNodePoly 1 0 1)

/-- For `N = 1` (nodes `1, 2`), the `i = 1` scaled Lagrange polynomial is `X - C 1`. -/
theorem scaledNodePoly_one_one : scaledNodePoly 1 1 = X - C 1 :=
  scaledNodePoly_one_eq_of_eval 1 (X - C 1) (by compute_degree!)
    (by simpa using eval_scaledNodePoly 1 1 0) (by simpa using eval_scaledNodePoly 1 1 1)

private lemma eval_scaledNodePoly_two_val (i r : Fin 3) :
    (scaledNodePoly 2 i).eval (((r.val + 1 : ℕ) : ℤ)) = if r = i then 2 else 0 :=
  eval_scaledNodePoly 2 i r

/-- For `N = 2` (nodes `1, 2, 3`), the `i = 0` scaled Lagrange polynomial is `X^2 - 5X + 6`. -/
theorem scaledNodePoly_two_zero : scaledNodePoly 2 0 = X ^ 2 - C 5 * X + C 6 :=
  scaledNodePoly_two_eq_of_eval 0 _ (by compute_degree!)
    (by simpa using eval_scaledNodePoly_two_val 0 0)
    (by simpa using eval_scaledNodePoly_two_val 0 1)
    (by simpa using eval_scaledNodePoly_two_val 0 2)

/-- For `N = 2` (nodes `1, 2, 3`), the `i = 1` scaled Lagrange polynomial is `-2X^2 + 8X - 6`. -/
theorem scaledNodePoly_two_one : scaledNodePoly 2 1 = C (-2) * X ^ 2 + C 8 * X - C 6 :=
  scaledNodePoly_two_eq_of_eval 1 _ (by compute_degree!)
    (by simpa using eval_scaledNodePoly_two_val 1 0)
    (by simpa using eval_scaledNodePoly_two_val 1 1)
    (by simpa using eval_scaledNodePoly_two_val 1 2)

/-- For `N = 2` (nodes `1, 2, 3`), the `i = 2` scaled Lagrange polynomial is `X^2 - 3X + 2`. -/
theorem scaledNodePoly_two_two : scaledNodePoly 2 2 = X ^ 2 - C 3 * X + C 2 :=
  scaledNodePoly_two_eq_of_eval 2 _ (by compute_degree!)
    (by simpa using eval_scaledNodePoly_two_val 2 0)
    (by simpa using eval_scaledNodePoly_two_val 2 1)
    (by simpa using eval_scaledNodePoly_two_val 2 2)

end ExplicitLowDegreeTables

/-! ### Factorial localization ring `ℤ[1/N!]` and universal unit hierarchy -/

section FactorialLocalizationRing

/-- The universal ring `ℤ[1/N!]` obtained by localizing `ℤ` away from `(N.factorial : ℤ)`. -/
abbrev FactorialInvRing (N : ℕ) : Type := Localization.Away (N.factorial : ℤ)

/-- In `FactorialInvRing N = Localization.Away (N.factorial : ℤ)`, the cast of `N!` is a unit. -/
theorem isUnit_factorial_in_factorialInvRing (N : ℕ) :
    IsUnit ((N.factorial : FactorialInvRing N)) := by
  have hunit : IsUnit (algebraMap ℤ (FactorialInvRing N) (N.factorial : ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit (N.factorial : ℤ)
  simpa only [map_natCast] using hunit

/-- If `N!` is invertible in a commutative ring `R`, then `m!` is also invertible in `R` for
every `m ≤ N`. -/
theorem isUnit_factorial_of_le {R : Type*} [CommRing R] {m N : ℕ} (hmN : m ≤ N)
    (hUnit : IsUnit ((N.factorial : R))) : IsUnit ((m.factorial : R)) :=
  isUnit_of_dvd_unit
    (by simpa only [eq_natCast] using map_dvd (Nat.castRingHom R) (Nat.factorial_dvd_factorial hmN))
    hUnit

/-- If `N!` is invertible in a commutative ring `R`, then every positive integer `m` with
`1 ≤ m ≤ N` is invertible in `R`. -/
theorem isUnit_natCast_of_le_factorial {R : Type*} [CommRing R] {m N : ℕ}
    (hmPos : 1 ≤ m) (hmLe : m ≤ N) (hUnit : IsUnit ((N.factorial : R))) : IsUnit ((m : R)) :=
  isUnit_of_dvd_unit
    (by simpa only [eq_natCast] using map_dvd (Nat.castRingHom R) (Nat.dvd_factorial hmPos hmLe))
    hUnit

/-- Every integer `m` with `1 ≤ m ≤ N` becomes a unit in `FactorialInvRing N`. -/
theorem isUnit_in_factorialInvRing_of_pos_of_le {m N : ℕ} (hmPos : 1 ≤ m) (hmLe : m ≤ N) :
    IsUnit ((m : FactorialInvRing N)) :=
  isUnit_natCast_of_le_factorial hmPos hmLe (isUnit_factorial_in_factorialInvRing N)

/-- Universal ring homomorphism `FactorialInvRing N →+* R` into any commutative ring `R` in
which `N!` is invertible. -/
noncomputable def factorialInvRingLift {R : Type*} [CommRing R] (N : ℕ)
    (hUnit : IsUnit ((N.factorial : R))) : FactorialInvRing N →+* R :=
  Localization.awayLift (Int.castRingHom R) (N.factorial : ℤ)
    (by simpa only [eq_intCast, Int.cast_natCast] using hUnit)

theorem factorialInvRingLift_algebraMap {R : Type*} [CommRing R] (N : ℕ)
    (hUnit : IsUnit ((N.factorial : R))) (z : ℤ) :
    factorialInvRingLift N hUnit (algebraMap ℤ (FactorialInvRing N) z) = (z : R) := by
  unfold factorialInvRingLift Localization.awayLift
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem factorialInvRingLift_intCast {R : Type*} [CommRing R] (N : ℕ)
    (hUnit : IsUnit ((N.factorial : R))) (z : ℤ) :
    factorialInvRingLift N hUnit (z : FactorialInvRing N) = (z : R) :=
  map_intCast (factorialInvRingLift N hUnit) z

end FactorialLocalizationRing

/-! ### Polynomial Adams modules, weight submodules, and pre-localized integral projectors -/

section IntegralScaledProjectors

/-- An `R`-module `M` equipped with multiplicative Adams operations of polynomial degree at
most `N` for positive multipliers `k ≥ 1`. -/
structure PolynomialAdamsModule (R : Type*) [CommRing R] (N : ℕ)
    (M : Type*) [AddCommGroup M] [Module R M] where
  /-- The family of `R`-linear Adams endomorphisms indexed by `k : ℕ`. -/
  psi : ℕ → (M →ₗ[R] M)
  /-- Normalization of the first Adams operation: `ψ¹ = id`. -/
  psi_one : psi 1 = LinearMap.id
  /-- Multiplicativity of Adams operations for positive multipliers: `ψᵏ ∘ ψᵐ = ψ^(k * m)`. -/
  psi_mul : ∀ {k m : ℕ}, 1 ≤ k → 1 ≤ m → (psi k).comp (psi m) = psi (k * m)
  /-- Existence of a degree-`≤ N` polynomial expansion of `ψᵏ(x)` for all `k ≥ 1`. -/
  poly_sum : ∀ x : M, ∃ c : Fin (N + 1) → M,
    ∀ {k : ℕ}, 1 ≤ k → psi k x = ∑ j : Fin (N + 1), ((k : R) ^ j.val) • c j

section BasicAdamsLaws

variable {R : Type*} [CommRing R] {N : ℕ} {M : Type*} [AddCommGroup M] [Module R M]

@[simp]
theorem PolynomialAdamsModule.psi_one_apply (A : PolynomialAdamsModule R N M) (x : M) :
    A.psi 1 x = x := by
  rw [A.psi_one]
  rfl

theorem PolynomialAdamsModule.psi_mul_apply (A : PolynomialAdamsModule R N M)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (x : M) : A.psi k (A.psi m x) = A.psi (k * m) x :=
  LinearMap.congr_fun (A.psi_mul hk hm) x

theorem PolynomialAdamsModule.psi_comm_apply (A : PolynomialAdamsModule R N M)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (x : M) : A.psi k (A.psi m x) = A.psi m (A.psi k x) := by
  rw [A.psi_mul_apply hk hm, A.psi_mul_apply hm hk, mul_comm]

/-- The simultaneous weight-`w` Adams eigensubmodule
`{x ∈ M | ∀ k ≥ 1, ψᵏ(x) = (k^w : R) • x}`. -/
@[expose]
def weightSubmodule (psi : ℕ → (M →ₗ[R] M)) (w : ℕ) : Submodule R M where
  carrier := {x : M | ∀ k : ℕ, 1 ≤ k → psi k x = ((k : R) ^ w) • x}
  zero_mem' k _ := by simp
  add_mem' {x y} hx hy k hk := by rw [map_add, hx k hk, hy k hk, smul_add]
  smul_mem' r {x} hx k hk := by rw [map_smul, hx k hk, smul_comm]

/-- Membership characterization for `weightSubmodule`. -/
theorem mem_weightSubmodule_iff (psi : ℕ → (M →ₗ[R] M)) (w : ℕ) (x : M) :
    x ∈ weightSubmodule psi w ↔ ∀ k : ℕ, 1 ≤ k → psi k x = ((k : R) ^ w) • x := by exact Iff.rfl

/-- Pre-localized `N!`-scaled Adams weight endomorphism
`∑_{i = 0}^N coeff (scaledNodePoly N i) j • ψ^(i + 1)` defined over any commutative ring `R`
without requiring `N!` to be invertible. -/
noncomputable def integralScaledWeightProj (A : PolynomialAdamsModule R N M)
    (j : Fin (N + 1)) : M →ₗ[R] M :=
  ∑ i : Fin (N + 1), (((scaledNodePoly N i).coeff j.val : ℤ) : R) • A.psi (i.val + 1)

theorem integralScaledWeightProj_apply (A : PolynomialAdamsModule R N M)
    (j : Fin (N + 1)) (x : M) :
    integralScaledWeightProj A j x =
      ∑ i : Fin (N + 1), (((scaledNodePoly N i).coeff j.val : ℤ) : R) • A.psi (i.val + 1) x := by
  unfold integralScaledWeightProj
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]

/-- Over any commutative ring `R`, applying `integralScaledWeightProj A j` to an element `x`
with polynomial expansion `ψᵏ(x) = ∑_r k^r • c_r` recovers `(N! : R) • c_j`. -/
theorem integralScaledWeightProj_of_poly_sum (A : PolynomialAdamsModule R N M)
    {x : M} {c : Fin (N + 1) → M}
    (hc : ∀ {k : ℕ}, 1 ≤ k → A.psi k x = ∑ r : Fin (N + 1), ((k : R) ^ r.val) • c r)
    (j : Fin (N + 1)) : integralScaledWeightProj A j x = (N.factorial : R) • c j := by
  rw [integralScaledWeightProj_apply]
  have hexpand :
      (∑ i : Fin (N + 1), (((scaledNodePoly N i).coeff j.val : ℤ) : R) • A.psi (i.val + 1) x) =
        ∑ i : Fin (N + 1), ∑ r : Fin (N + 1),
          ((((scaledNodePoly N i).coeff j.val : ℤ) : R) * ((i.val + 1 : R) ^ r.val)) • c r := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc (Nat.succ_le_succ (Nat.zero_le i.val)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast
    rw [smul_smul]
  rw [hexpand, Finset.sum_comm]
  have hinner : ∀ r : Fin (N + 1),
      (∑ i : Fin (N + 1),
          ((((scaledNodePoly N i).coeff j.val : ℤ) : R) * ((i.val + 1 : R) ^ r.val)) • c r) =
        if r = j then (N.factorial : R) • c j else 0 := fun r ↦ by
    rw [← Finset.sum_smul, sum_cast_coeff_scaledNodePoly_mul_pow N j r]
    by_cases hrj : r = j
    · subst hrj
      simp
    · simp [hrj, show j ≠ r from fun h ↦ hrj h.symm]
  simp_rw [hinner]
  simp

/-- Summing all `N + 1` integral scaled weight projectors yields `(N! : R) • id` unconditionally
over any commutative ring `R`. -/
theorem sum_integralScaledWeightProj (A : PolynomialAdamsModule R N M) :
    (∑ j : Fin (N + 1), integralScaledWeightProj A j) =
      (N.factorial : R) • (LinearMap.id : M →ₗ[R] M) := by
  ext x
  simp only [LinearMap.sum_apply, integralScaledWeightProj_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  rw [Finset.sum_comm]
  have hcol : ∀ i : Fin (N + 1),
      (∑ j : Fin (N + 1), (((scaledNodePoly N i).coeff j.val : ℤ) : R) • A.psi (i.val + 1) x) =
        if i = 0 then (N.factorial : R) • x else 0 := fun i ↦ by
    rw [← Finset.sum_smul]
    have hsum := congrArg (Int.castRingHom R) (sum_coeff_scaledNodePoly N i)
    simp only [map_sum, eq_intCast] at hsum
    rw [hsum]
    split_ifs with hi0
    · subst hi0
      simp [Int.cast_natCast, A.psi_one_apply]
    · simp
  simp_rw [hcol]
  simp

/-- Pre-localized torsion annihilation identity: for every element `x : M`, `(N! : R) • x`
decomposes as the sum of its integral scaled weight components. -/
theorem factorial_smul_eq_sum_integralScaledWeightProj
    (A : PolynomialAdamsModule R N M) (x : M) :
    (N.factorial : R) • x = ∑ j : Fin (N + 1), integralScaledWeightProj A j x := by
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply] using
    (LinearMap.congr_fun (sum_integralScaledWeightProj A) x).symm

/-- Even before inverting `N!`, every integral scaled weight projector lands inside the
simultaneous Adams weight-`j` eigensubmodule. -/
theorem psi_integralScaledWeightProj_apply (A : PolynomialAdamsModule R N M)
    (j : Fin (N + 1)) {k : ℕ} (hk : 1 ≤ k) (x : M) :
    A.psi k (integralScaledWeightProj A j x) =
      ((k : R) ^ j.val) • integralScaledWeightProj A j x := by
  obtain ⟨c, hc⟩ := A.poly_sum x
  have hcomm : A.psi k (integralScaledWeightProj A j x) =
      integralScaledWeightProj A j (A.psi k x) := by
    rw [integralScaledWeightProj_apply, integralScaledWeightProj_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, A.psi_comm_apply hk (Nat.succ_le_succ (Nat.zero_le i.val))]
  have hc_shift : ∀ {m : ℕ}, 1 ≤ m →
      A.psi m (A.psi k x) = ∑ r : Fin (N + 1), ((m : R) ^ r.val) • (((k : R) ^ r.val) • c r) := by
    intro m hm
    rw [A.psi_mul_apply hm hk, hc (Nat.mul_pos hm hk)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Nat.cast_mul, mul_pow, smul_smul]
  rw [hcomm, integralScaledWeightProj_of_poly_sum A hc_shift j,
    integralScaledWeightProj_of_poly_sum A hc j, smul_comm]

theorem integralScaledWeightProj_mem_weightSubmodule (A : PolynomialAdamsModule R N M)
    (j : Fin (N + 1)) (x : M) : integralScaledWeightProj A j x ∈ weightSubmodule A.psi j.val :=
  fun _ hk ↦ psi_integralScaledWeightProj_apply A j hk x

/-- Pre-localized scaled orthogonality and idempotence: `P̃_i ∘ P̃_j = δ_{i, j} (N! : R) • P̃_j`. -/
theorem integralScaledWeightProj_comp (A : PolynomialAdamsModule R N M) (i j : Fin (N + 1)) :
    (integralScaledWeightProj A i).comp (integralScaledWeightProj A j) =
      if i = j then (N.factorial : R) • integralScaledWeightProj A j else 0 := by
  ext x
  simp only [LinearMap.comp_apply]
  let y : M := integralScaledWeightProj A j x
  have hy_poly : ∀ {k : ℕ}, 1 ≤ k →
      A.psi k y = ∑ r : Fin (N + 1), ((k : R) ^ r.val) • (if r = j then y else 0) :=
    fun {k} hk ↦ by
      have hterm : ∀ r : Fin (N + 1),
          ((k : R) ^ r.val) • (if r = j then y else (0 : M)) =
            if r = j then ((k : R) ^ j.val) • y else 0 := fun r ↦ by
        split_ifs with hrj
        · subst hrj
          rfl
        · exact smul_zero _
      simp_rw [hterm]
      simpa using psi_integralScaledWeightProj_apply A j hk x
  change integralScaledWeightProj A i y = _
  rw [integralScaledWeightProj_of_poly_sum A hy_poly i]
  split_ifs
  · rfl
  · simp

end BasicAdamsLaws

section ExplicitLowDegreeProjectors

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

private lemma integralScaledWeightProj_one_eq (A : PolynomialAdamsModule R 1 M) (j : Fin 2)
    (c0 c1 : ℤ) (hc0 : (C (2 : ℤ) - X).coeff j.val = c0)
    (hc1 : (X - C (1 : ℤ)).coeff j.val = c1) :
    integralScaledWeightProj A j = (c0 : R) • A.psi 1 + (c1 : R) • A.psi 2 := by
  unfold integralScaledWeightProj
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  rw [scaledNodePoly_one_zero, scaledNodePoly_one_one, hc0, hc1]

private lemma integralScaledWeightProj_two_eq (A : PolynomialAdamsModule R 2 M) (j : Fin 3)
    (c0 c1 c2 : ℤ) (hc0 : (X ^ 2 - C (5 : ℤ) * X + C 6).coeff j.val = c0)
    (hc1 : (C (-2 : ℤ) * X ^ 2 + C 8 * X - C 6).coeff j.val = c1)
    (hc2 : (X ^ 2 - C (3 : ℤ) * X + C 2).coeff j.val = c2) :
    integralScaledWeightProj A j =
      (c0 : R) • A.psi 1 + (c1 : R) • A.psi 2 + (c2 : R) • A.psi 3 := by
  unfold integralScaledWeightProj
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [scaledNodePoly_two_zero, scaledNodePoly_two_one, scaledNodePoly_two_two, hc0, hc1, hc2]

private lemma eq_linear_comb_of_module {α β : Type*} [CommRing α] [AddCommGroup β] [Module α β]
    {f g : β →ₗ[α] β} (h : ∀ x : β, f x = g x) : f = g := LinearMap.ext h

/-- Explicit closed-form `N = 1` integral scaled weight-`0` projector: `2 • ψ¹ - ψ²`. -/
theorem integralScaledWeightProj_one_zero (A : PolynomialAdamsModule R 1 M) :
    integralScaledWeightProj A 0 = (2 : R) • A.psi 1 - A.psi 2 := by
  rw [integralScaledWeightProj_one_eq A 0 2 (-1) (by simp [coeff_X]) (by simp [coeff_X])]
  refine eq_linear_comb_of_module fun x ↦ by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    push_cast
    module

/-- Explicit closed-form `N = 1` integral scaled weight-`1` projector: `ψ² - ψ¹`. -/
theorem integralScaledWeightProj_one_one (A : PolynomialAdamsModule R 1 M) :
    integralScaledWeightProj A 1 = A.psi 2 - A.psi 1 := by
  rw [integralScaledWeightProj_one_eq A 1 (-1) 1 (by simp [coeff_X]) (by simp [coeff_one])]
  refine eq_linear_comb_of_module fun x ↦ by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    push_cast
    module

/-- Explicit closed-form `N = 2` integral scaled weight-`0` projector:
`2 • ψ³ - 6 • ψ² + 6 • ψ¹`. -/
theorem integralScaledWeightProj_two_zero (A : PolynomialAdamsModule R 2 M) :
    integralScaledWeightProj A 0 = (2 : R) • A.psi 3 - (6 : R) • A.psi 2 + (6 : R) • A.psi 1 := by
  rw [integralScaledWeightProj_two_eq A 0 6 (-6) 2 (by simp [coeff_X]) (by simp [coeff_X])
    (by simp [coeff_X])]
  refine eq_linear_comb_of_module fun x ↦ by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    push_cast
    module

/-- Explicit closed-form `N = 2` integral scaled weight-`1` projector:
`(-3) • ψ³ + 8 • ψ² - 5 • ψ¹`. -/
theorem integralScaledWeightProj_two_one (A : PolynomialAdamsModule R 2 M) :
    integralScaledWeightProj A 1 = (-3 : R) • A.psi 3 + (8 : R) • A.psi 2 - (5 : R) • A.psi 1 := by
  rw [integralScaledWeightProj_two_eq A 1 (-5) 8 (-3) (by simp [coeff_X]) (by simp [coeff_X])
    (by simp [coeff_X])]
  refine eq_linear_comb_of_module fun x ↦ by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    push_cast
    module

/-- Explicit closed-form `N = 2` integral scaled weight-`2` projector: `ψ³ - 2 • ψ² + ψ¹`. -/
theorem integralScaledWeightProj_two_two (A : PolynomialAdamsModule R 2 M) :
    integralScaledWeightProj A 2 = A.psi 3 - (2 : R) • A.psi 2 + A.psi 1 := by
  rw [integralScaledWeightProj_two_eq A 2 1 (-2) 1 (by simp [coeff_X]) (by simp [coeff_X])
    (by simp [coeff_X])]
  refine eq_linear_comb_of_module fun x ↦ by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    push_cast
    module

end ExplicitLowDegreeProjectors

end IntegralScaledProjectors

/-! ### Localized Adams weight projectors and internal direct-sum splitting -/

section LocalizedAdamsSplitting

variable {R : Type*} [CommRing R] {N : ℕ} {M : Type*} [AddCommGroup M] [Module R M]

/-- Explicit `R`-linear Kratzer–Soulé Adams weight projector obtained by scaling the integral
consecutive-node combination by the inverse of `(N.factorial : R)`. -/
noncomputable def factorialWeightProj (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (j : Fin (N + 1)) : M →ₗ[R] M :=
  (↑hUnit.unit⁻¹ : R) •
    ∑ i : Fin (N + 1), (((scaledNodePoly N i).coeff j.val : ℤ) : R) • A.psi (i.val + 1)

theorem factorialWeightProj_eq_inv_smul_integralScaledWeightProj
    (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (j : Fin (N + 1)) :
    factorialWeightProj hUnit A j = (↑hUnit.unit⁻¹ : R) • integralScaledWeightProj A j := by rfl

/-- Unique recovery of polynomial Adams coefficients: if `ψᵏ(x) = ∑_r k^r • c_r` for all
`k ≥ 1`, then `factorialWeightProj hUnit A j x = c j`. -/
theorem factorialWeightProj_of_poly_sum (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) {x : M} {c : Fin (N + 1) → M}
    (hc : ∀ {k : ℕ}, 1 ≤ k → A.psi k x = ∑ r : Fin (N + 1), ((k : R) ^ r.val) • c r)
    (j : Fin (N + 1)) :
    factorialWeightProj hUnit A j x = c j := by
  rw [factorialWeightProj_eq_inv_smul_integralScaledWeightProj, LinearMap.smul_apply]
  rw [integralScaledWeightProj_of_poly_sum A hc j, smul_smul, hUnit.val_inv_mul, one_smul]

/-- When `(N.factorial : R)` is invertible, the weight-coefficient tuple in `A.poly_sum x` is
uniquely determined by `x`. -/
theorem poly_sum_unique (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) {x : M} {c₁ c₂ : Fin (N + 1) → M}
    (hc₁ : ∀ {k : ℕ}, 1 ≤ k → A.psi k x = ∑ r : Fin (N + 1), ((k : R) ^ r.val) • c₁ r)
    (hc₂ : ∀ {k : ℕ}, 1 ≤ k → A.psi k x = ∑ r : Fin (N + 1), ((k : R) ^ r.val) • c₂ r) :
    c₁ = c₂ := by
  ext j
  rw [← factorialWeightProj_of_poly_sum hUnit A hc₁ j,
    ← factorialWeightProj_of_poly_sum hUnit A hc₂ j]

/-- Canonical Adams polynomial expansion in terms of `factorialWeightProj`: for every `k ≥ 1`,
`ψᵏ(x) = ∑_{j = 0}^N k^j • P_j(x)`. -/
theorem psi_eq_sum_pow_smul_factorialWeightProj (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) {k : ℕ} (hk : 1 ≤ k) (x : M) :
    A.psi k x = ∑ j : Fin (N + 1), ((k : R) ^ j.val) • factorialWeightProj hUnit A j x := by
  obtain ⟨c, hc⟩ := A.poly_sum x
  rw [hc hk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [factorialWeightProj_of_poly_sum hUnit A hc j]

/-- Partition of unity: the `N + 1` Adams weight projectors sum to the identity map on `M`. -/
theorem sum_factorialWeightProj (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) :
    (∑ j : Fin (N + 1), factorialWeightProj hUnit A j) = LinearMap.id := by
  simp_rw [factorialWeightProj_eq_inv_smul_integralScaledWeightProj]
  rw [← Finset.smul_sum, sum_integralScaledWeightProj A, smul_smul, hUnit.val_inv_mul, one_smul]

@[scoped simp]
theorem sum_factorialWeightProj_apply (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (x : M) :
    (∑ j : Fin (N + 1), factorialWeightProj hUnit A j x) = x := by
  have h := LinearMap.congr_fun (sum_factorialWeightProj hUnit A) x
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using h

/-- Mutual orthogonality and idempotence of the localized Adams weight projectors:
`P_i ∘ P_j = δ_{i, j} P_j`. -/
theorem factorialWeightProj_comp (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (i j : Fin (N + 1)) :
    (factorialWeightProj hUnit A i).comp (factorialWeightProj hUnit A j) =
      if i = j then factorialWeightProj hUnit A j else 0 := by
  rw [factorialWeightProj_eq_inv_smul_integralScaledWeightProj,
    factorialWeightProj_eq_inv_smul_integralScaledWeightProj]
  rw [LinearMap.smul_comp, LinearMap.comp_smul, integralScaledWeightProj_comp A i j]
  split_ifs with hij
  · subst hij
    rw [smul_comm (↑hUnit.unit⁻¹ : R) (N.factorial : R),
      smul_smul (↑hUnit.unit⁻¹ : R) (N.factorial : R), hUnit.val_inv_mul, one_smul]
  · rw [smul_zero, smul_zero]

@[simp]
theorem factorialWeightProj_comp_self (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (j : Fin (N + 1)) :
    (factorialWeightProj hUnit A j).comp (factorialWeightProj hUnit A j) =
      factorialWeightProj hUnit A j := by
  rw [factorialWeightProj_comp]
  simp

theorem isIdempotentElem_factorialWeightProj (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (j : Fin (N + 1)) :
    IsIdempotentElem (factorialWeightProj hUnit A j) :=
  factorialWeightProj_comp_self hUnit A j

theorem factorialWeightProj_comp_of_ne (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) {i j : Fin (N + 1)} (hij : i ≠ j) :
    (factorialWeightProj hUnit A i).comp (factorialWeightProj hUnit A j) = 0 := by
  rw [factorialWeightProj_comp]
  simp [hij]

/-- Simultaneous Adams eigenvalue law: for every `k ≥ 1` and `j : Fin (N + 1)`, `ψᵏ` acts on
`factorialWeightProj hUnit A j x` as multiplication by `(k : R) ^ j.val`. -/
theorem psi_factorialWeightProj_apply (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (j : Fin (N + 1)) {k : ℕ} (hk : 1 ≤ k) (x : M) :
    A.psi k (factorialWeightProj hUnit A j x) =
      ((k : R) ^ j.val) • factorialWeightProj hUnit A j x := by
  rw [factorialWeightProj_eq_inv_smul_integralScaledWeightProj, LinearMap.smul_apply, map_smul]
  rw [psi_integralScaledWeightProj_apply A j hk x, smul_comm]

theorem psi_comp_factorialWeightProj (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (j : Fin (N + 1)) {k : ℕ} (hk : 1 ≤ k) :
    (A.psi k).comp (factorialWeightProj hUnit A j) =
      ((k : R) ^ j.val) • factorialWeightProj hUnit A j :=
  LinearMap.ext (psi_factorialWeightProj_apply hUnit A j hk)

theorem factorialWeightProj_mem_weightSubmodule (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (j : Fin (N + 1)) (x : M) :
    factorialWeightProj hUnit A j x ∈ weightSubmodule A.psi j.val :=
  fun _ hk ↦ psi_factorialWeightProj_apply hUnit A j hk x

/-- Action of `factorialWeightProj hUnit A i` on an element `x` belonging to the `j`-th Adams
weight eigensubmodule: equals `x` if `i = j` and `0` otherwise. -/
theorem factorialWeightProj_of_mem_weightSubmodule (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (i j : Fin (N + 1))
    {x : M} (hx : x ∈ weightSubmodule A.psi j.val) :
    factorialWeightProj hUnit A i x = if i = j then x else 0 := by
  have hc : ∀ {k : ℕ}, 1 ≤ k →
      A.psi k x = ∑ r : Fin (N + 1), ((k : R) ^ r.val) • (if r = j then x else 0) :=
    fun {k} hk ↦ by
      have hterm : ∀ r : Fin (N + 1),
          ((k : R) ^ r.val) • (if r = j then x else (0 : M)) =
            if r = j then ((k : R) ^ j.val) • x else 0 := fun r ↦ by
        split_ifs with hrj
        · subst hrj
          rfl
        · exact smul_zero _
      simp_rw [hterm]
      simp [hx k hk]
  exact factorialWeightProj_of_poly_sum hUnit A hc i

theorem range_factorialWeightProj_eq_weightSubmodule (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (j : Fin (N + 1)) :
    LinearMap.range (factorialWeightProj hUnit A j) = weightSubmodule A.psi j.val := by
  ext x
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ factorialWeightProj_mem_weightSubmodule hUnit A j y, fun hx ↦ ⟨x, ?_⟩⟩
  rw [factorialWeightProj_of_mem_weightSubmodule hUnit A j j hx]
  simp

/-- Bundled `R`-linear projection from `M` onto the `j`-th Adams weight eigensubmodule. -/
noncomputable def factorialWeightSubmoduleProj (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (j : Fin (N + 1)) :
    M →ₗ[R] weightSubmodule A.psi j.val :=
  (factorialWeightProj hUnit A j).codRestrict (weightSubmodule A.psi j.val)
    (factorialWeightProj_mem_weightSubmodule hUnit A j)

@[simp]
theorem coe_factorialWeightSubmoduleProj_apply (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (j : Fin (N + 1)) (x : M) :
    (factorialWeightSubmoduleProj hUnit A j x : M) = factorialWeightProj hUnit A j x := by rfl

/-- Canonical `R`-linear summation map from `∀ j : Fin (N + 1), weightSubmodule psi j.val`
into the ambient module `M`. -/
def weightSubmoduleSumMap (psi : ℕ → (M →ₗ[R] M)) :
    (∀ j : Fin (N + 1), weightSubmodule psi j.val) →ₗ[R] M where
  toFun w := ∑ j : Fin (N + 1), (w j : M)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

@[simp]
theorem weightSubmoduleSumMap_apply (psi : ℕ → (M →ₗ[R] M))
    (w : ∀ j : Fin (N + 1), weightSubmodule psi j.val) :
    weightSubmoduleSumMap psi w = ∑ j : Fin (N + 1), (w j : M) := by rfl

/-- Kratzer–Soulé internal direct-sum Adams weight splitting equivalence over any commutative
ring `R` in which `N!` is invertible:
`M ≃ₗ[R] ∀ j : Fin (N + 1), weightSubmodule A.psi j.val`. -/
noncomputable def factorialAdamsSplittingEquiv (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) :
    M ≃ₗ[R] ∀ j : Fin (N + 1), weightSubmodule A.psi j.val where
  toFun x j := factorialWeightSubmoduleProj hUnit A j x
  map_add' _ _ := funext fun _ ↦ Subtype.ext (by simp)
  map_smul' _ _ := funext fun _ ↦ Subtype.ext (by simp)
  invFun w := weightSubmoduleSumMap A.psi w
  left_inv x := by simp [sum_factorialWeightProj_apply]
  right_inv w := funext fun i ↦ Subtype.ext <| by
    dsimp only
    rw [coe_factorialWeightSubmoduleProj_apply, weightSubmoduleSumMap_apply, map_sum]
    have hterm : ∀ j : Fin (N + 1),
        factorialWeightProj hUnit A i (w j : M) = if j = i then (w i : M) else 0 := fun j ↦ by
      rw [factorialWeightProj_of_mem_weightSubmodule hUnit A i j (w j).2]
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji, show i ≠ j from fun h ↦ hji h.symm]
    simp_rw [hterm]
    simp

@[simp]
theorem coe_factorialAdamsSplittingEquiv_apply (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (x : M) (j : Fin (N + 1)) :
    (factorialAdamsSplittingEquiv hUnit A x j : M) = factorialWeightProj hUnit A j x := by rfl

@[simp]
theorem factorialAdamsSplittingEquiv_symm_apply (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) (w : ∀ j : Fin (N + 1), weightSubmodule A.psi j.val) :
    (factorialAdamsSplittingEquiv hUnit A).symm w = ∑ j : Fin (N + 1), (w j : M) := by rfl

/-- Equivariant diagonalization of `ψᵏ` across `factorialAdamsSplittingEquiv`: under the
splitting equivalence, `ψᵏ` acts on the `j`-th weight coordinate as scalar multiplication by
`(k : R) ^ j.val` for every `k ≥ 1`. -/
theorem factorialAdamsSplittingEquiv_psi (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) {k : ℕ} (hk : 1 ≤ k) (x : M) (j : Fin (N + 1)) :
    (factorialAdamsSplittingEquiv hUnit A (A.psi k x) j : M) =
      ((k : R) ^ j.val) • (factorialAdamsSplittingEquiv hUnit A x j : M) := by
  simp only [coe_factorialAdamsSplittingEquiv_apply]
  rw [factorialWeightProj_eq_inv_smul_integralScaledWeightProj, LinearMap.smul_apply,
    LinearMap.smul_apply]
  have hcomm :
      integralScaledWeightProj A j (A.psi k x) =
        A.psi k (integralScaledWeightProj A j x) := by
    rw [integralScaledWeightProj_apply, integralScaledWeightProj_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, A.psi_comm_apply (Nat.succ_le_succ (Nat.zero_le i.val)) hk]
  rw [hcomm, psi_integralScaledWeightProj_apply A j hk x, smul_comm]

end LocalizedAdamsSplitting

/-- Universal unconditional Adams weight splitting for any `FactorialInvRing N`-module `M`
equipped with a degree-`≤ N` polynomial Adams action. -/
noncomputable def universalFactorialAdamsSplittingEquiv {N : ℕ}
    {M : Type*} [AddCommGroup M] [Module (FactorialInvRing N) M]
    (A : PolynomialAdamsModule (FactorialInvRing N) N M) :
    M ≃ₗ[FactorialInvRing N] ∀ j : Fin (N + 1), weightSubmodule A.psi j.val :=
  factorialAdamsSplittingEquiv (isUnit_factorial_in_factorialInvRing N) A

/-! ### Concrete non-diagonal witness on `(ℤ[1/2!])³` and sharpness counterexamples -/

section WitnessesAndSharpness

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ d ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      rcases d with _ | m
      · rfl
      · simp only [Nat.add_sub_cancel]
        ring

private lemma choose_two_mul_identity (k m : ℕ) :
    k * Nat.choose m 2 + Nat.choose k 2 * m ^ 2 = Nat.choose (k * m) 2 := by
  refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
  have hlhs :
      2 * (k * Nat.choose m 2 + Nat.choose k 2 * m ^ 2) =
        k * (m * (m - 1)) + (k * (k - 1)) * m ^ 2 := by
    calc
      2 * (k * Nat.choose m 2 + Nat.choose k 2 * m ^ 2)
        = k * (2 * Nat.choose m 2) + (2 * Nat.choose k 2) * m ^ 2 := by ring
      _ = k * (m * (m - 1)) + (k * (k - 1)) * m ^ 2 := by
          rw [two_mul_choose_two m, two_mul_choose_two k]
  rw [hlhs, two_mul_choose_two (k * m)]
  rcases k with _ | a
  · simp
  · rcases m with _ | b
    · simp
    · have hprod : (a + 1) * (b + 1) - 1 = a * b + a + b := by
        have hexp : (a + 1) * (b + 1) = (a * b + a + b) + 1 := by ring
        rw [hexp, Nat.add_sub_cancel]
      simp only [Nat.add_sub_cancel, hprod]
      ring

/-- Non-diagonal unipotent degree-`2` Adams endomorphism on `Fin 3 → R` sending
`(v₀, v₁, v₂)` to `(v₀, k v₁ + C(k, 2) v₂, k^2 v₂)`, modelling the Adams operations on the
Chern filtration of `K₀(ℙ²)`. -/
def unipotentAdamsMap (R : Type*) [CommRing R] (k : ℕ) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun v idx :=
    if idx = 0 then v 0
    else if idx = 1 then (k : R) * v 1 + (Nat.choose k 2 : R) * v 2
    else (((k ^ 2 : ℕ) : R)) * v 2
  map_add' v w := funext fun idx ↦ by
    fin_cases idx
    · simp
    · simp [mul_add, add_add_add_comm]
    · simp [mul_add]
  map_smul' r v := funext fun idx ↦ by
    fin_cases idx
    · simp
    · simp [mul_add, mul_left_comm]
    · simp [mul_left_comm]

@[simp]
theorem unipotentAdamsMap_one (R : Type*) [CommRing R] : unipotentAdamsMap R 1 = LinearMap.id :=
  LinearMap.ext fun _ ↦ funext fun idx ↦ by
    fin_cases idx
    · simp [unipotentAdamsMap]
    · simp [unipotentAdamsMap]
    · simp [unipotentAdamsMap]

theorem unipotentAdamsMap_comp (R : Type*) [CommRing R] (k m : ℕ) :
    (unipotentAdamsMap R k).comp (unipotentAdamsMap R m) = unipotentAdamsMap R (k * m) :=
  LinearMap.ext fun v ↦ funext fun idx ↦ by
    have hchoose : (k : R) * (Nat.choose m 2 : R) + (Nat.choose k 2 : R) * (((m ^ 2 : ℕ) : R)) =
        (Nat.choose (k * m) 2 : R) := by
      simpa only [map_add, map_mul, eq_natCast] using
        congrArg (Nat.castRingHom R) (choose_two_mul_identity k m)
    fin_cases idx
    · simp [unipotentAdamsMap]
    · simp only [LinearMap.comp_apply, unipotentAdamsMap, LinearMap.coe_mk, AddHom.coe_mk]
      change (k : R) * ((m : R) * v 1 + (Nat.choose m 2 : R) * v 2) +
          (Nat.choose k 2 : R) * ((((m ^ 2 : ℕ) : R)) * v 2) =
        ((k * m : ℕ) : R) * v 1 + (Nat.choose (k * m) 2 : R) * v 2
      rw [show (k : R) * ((m : R) * v 1 + (Nat.choose m 2 : R) * v 2) +
          (Nat.choose k 2 : R) * ((((m ^ 2 : ℕ) : R)) * v 2) =
        ((k : R) * (m : R)) * v 1 +
          ((k : R) * (Nat.choose m 2 : R) +
            (Nat.choose k 2 : R) * (((m ^ 2 : ℕ) : R))) * v 2 by ring,
        hchoose, Nat.cast_mul]
    · simp [unipotentAdamsMap]
      ring

/-- Whenever `(2 : R)` is invertible, `unipotentAdamsMap R` equips `Fin 3 → R` with a genuine
non-diagonal `PolynomialAdamsModule R 2 (Fin 3 → R)` structure. -/
noncomputable def unipotentPolynomialAdamsModule {R : Type*} [CommRing R]
    (h2 : IsUnit ((2 : R))) : PolynomialAdamsModule R 2 (Fin 3 → R) where
  psi := unipotentAdamsMap R
  psi_one := unipotentAdamsMap_one R
  psi_mul := fun _ _ ↦ unipotentAdamsMap_comp R _ _
  poly_sum v := by
    let inv2 : R := ↑h2.unit⁻¹
    refine ⟨fun j idx ↦
      if j = 0 then (if idx = 0 then v 0 else 0)
      else if j = 1 then (if idx = 1 then v 1 - inv2 * v 2 else 0)
      else (if idx = 1 then inv2 * v 2 else if idx = 2 then v 2 else 0), fun {k} hk ↦ ?_⟩
    have hk_choose : (2 : R) * (Nat.choose k 2 : R) = (k : R) ^ 2 - (k : R) := by
      rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
      have hcast := congrArg (Nat.castRingHom R) (two_mul_choose_two (1 + d))
      simp only [map_mul, eq_natCast, Nat.cast_ofNat, Nat.add_sub_cancel_left] at hcast
      rw [hcast]
      push_cast
      ring
    have hinv_choose : (Nat.choose k 2 : R) = inv2 * (k : R) ^ 2 - inv2 * (k : R) := by
      calc (Nat.choose k 2 : R) = (inv2 * (2 : R)) * (Nat.choose k 2 : R) := by
            rw [h2.val_inv_mul, one_mul]
        _ = inv2 * ((2 : R) * (Nat.choose k 2 : R)) := by ring
        _ = inv2 * (k : R) ^ 2 - inv2 * (k : R) := by
            rw [hk_choose]
            ring
    funext idx
    rw [Fin.sum_univ_three]
    fin_cases idx
    · simp [unipotentAdamsMap]
    · simp [unipotentAdamsMap, hinv_choose]
      ring
    · simp [unipotentAdamsMap]

/-- Concrete non-diagonal `PolynomialAdamsModule` witness on `Fin 3 → FactorialInvRing 2`. -/
noncomputable def unipotentFactorialAdamsModule :
    PolynomialAdamsModule (FactorialInvRing 2) 2 (Fin 3 → FactorialInvRing 2) :=
  unipotentPolynomialAdamsModule (isUnit_factorial_in_factorialInvRing 2)

/-- Ring homomorphism from `FactorialInvRing 2 = Localization.Away (2 : ℤ)` to `ZMod 3` sending
`2` to the unit `(2 : ZMod 3)`. -/
noncomputable def factorialInvRingTwoToZModThree : FactorialInvRing 2 →+* ZMod 3 :=
  factorialInvRingLift 2
    (show IsUnit ((Nat.factorial 2 : ZMod 3)) from
      isUnit_iff_exists_inv.mpr ⟨(2 : ZMod 3), by decide⟩)

/-- Non-degeneracy witness: `unipotentFactorialAdamsModule.psi 2` has a nonzero off-diagonal
coupling entry `(0, 0, 1) ↦ (0, 1, 4)` in `FactorialInvRing 2`. -/
theorem unipotentFactorialAdamsModule_offDiagonal_ne_zero :
    unipotentFactorialAdamsModule.psi 2
        (fun idx : Fin 3 ↦ if idx = 2 then (1 : FactorialInvRing 2) else 0) 1 ≠ 0 := by
  have heval : unipotentFactorialAdamsModule.psi 2
      (fun idx : Fin 3 ↦ if idx = 2 then (1 : FactorialInvRing 2) else 0) 1 = 1 := by
    simp [unipotentFactorialAdamsModule, unipotentPolynomialAdamsModule, unipotentAdamsMap]
  rw [heval]
  intro h10
  have hmod3 := congrArg factorialInvRingTwoToZModThree h10
  rw [map_one, map_zero] at hmod3
  exact one_ne_zero hmod3

/-- Sharpness of multi-node consecutive evaluation: `(3 : FactorialInvRing 2)` is not invertible
in `FactorialInvRing 2 = Localization.Away (2 : ℤ)`. -/
theorem not_isUnit_three_in_factorialInvRing_two :
    ¬ IsUnit ((3 : FactorialInvRing 2)) := fun h3 ↦ by
  have himg := h3.map factorialInvRingTwoToZModThree
  have hzero : factorialInvRingTwoToZModThree (3 : FactorialInvRing 2) = 0 := by
    rw [show ((3 : FactorialInvRing 2)) = ((3 : ℤ) : FactorialInvRing 2) by norm_num,
      factorialInvRingTwoToZModThree, factorialInvRingLift_intCast]
    decide
  exact not_isUnit_zero (hzero ▸ himg)

/-- For `N = 2`, the single-multiplier Adams Vandermonde factor `2^2 - 2^0` fails to be a unit
in `FactorialInvRing 2`, showing why single-multiplier `ψ²` interpolation cannot split degree-`2`
polynomial Adams modules over `ℤ[1/2!]`, whereas Kratzer–Soulé's consecutive nodes `{1, 2, 3}`
succeed. -/
theorem not_isUnit_singleMultiplierFactor_two :
    ¬ IsUnit (((2 ^ 2 - 2 ^ 0 : ℕ) : FactorialInvRing 2)) := by
  rw [show ((2 ^ 2 - 2 ^ 0 : ℕ) : FactorialInvRing 2) = (3 : FactorialInvRing 2) by norm_num]
  exact not_isUnit_three_in_factorialInvRing_two

private lemma two_dvd_cube_sub_self (k : ℤ) : (2 : ℤ) ∣ k ^ 3 - k := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨4 * m ^ 3 - m, by ring⟩
  · exact ⟨4 * m ^ 3 + 6 * m ^ 2 + 2 * m, by ring⟩

/-- The index-`2` parity sublattice `{(a, b) ∈ ℤ × ℤ | 2 ∣ a - b}` of `ℤ × ℤ`. -/
def paritySublattice : Submodule ℤ (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | (2 : ℤ) ∣ p.1 - p.2}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change (2 : ℤ) ∣ (p.1 + q.1) - (p.2 + q.2)
    rw [show (p.1 + q.1) - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2) by ring]
    exact dvd_add hp hq
  smul_mem' c {p} hp := by
    change (2 : ℤ) ∣ c * p.1 - c * p.2
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hp c

@[simp]
theorem mem_paritySublattice_iff (p : ℤ × ℤ) : p ∈ paritySublattice ↔ (2 : ℤ) ∣ p.1 - p.2 := by
  exact Iff.rfl

/-- Multiplicative Adams operations `ψᵏ(a, b) = (k a, k^3 b)` of polynomial degree `3` restricted
to `paritySublattice`; well-defined for all `k : ℕ` because `k^3 ≡ k (mod 2)`. -/
def paritySublatticeAdamsMap (k : ℕ) : paritySublattice →ₗ[ℤ] paritySublattice where
  toFun p := ⟨((k : ℤ) * p.1.1, ((k : ℤ) ^ 3) * p.1.2), by
    rw [mem_paritySublattice_iff, show (k : ℤ) * p.1.1 - ((k : ℤ) ^ 3) * p.1.2 =
        (k : ℤ) * (p.1.1 - p.1.2) - (((k : ℤ) ^ 3) - (k : ℤ)) * p.1.2 by ring]
    exact dvd_sub (dvd_mul_of_dvd_right p.2 (k : ℤ))
      (dvd_mul_of_dvd_left (two_dvd_cube_sub_self (k : ℤ)) p.1.2)⟩
  map_add' _ _ := Subtype.ext (Prod.ext (by simp [mul_add]) (by simp [mul_add]))
  map_smul' _ _ := Subtype.ext (Prod.ext (by simp [mul_left_comm]) (by simp [mul_left_comm]))

@[simp]
theorem paritySublatticeAdamsMap_one : paritySublatticeAdamsMap 1 = LinearMap.id :=
  LinearMap.ext fun _ ↦ Subtype.ext
    (Prod.ext (by simp [paritySublatticeAdamsMap]) (by simp [paritySublatticeAdamsMap]))

theorem paritySublatticeAdamsMap_comp (k m : ℕ) :
    (paritySublatticeAdamsMap k).comp (paritySublatticeAdamsMap m) =
      paritySublatticeAdamsMap (k * m) :=
  LinearMap.ext fun _ ↦ Subtype.ext <| Prod.ext
    (by
      simp [paritySublatticeAdamsMap]
      ring)
    (by
      simp [paritySublatticeAdamsMap]
      ring)

/-- The diagonal odd vector `(1, 1)` inside `paritySublattice`. -/
def diagParityElem : paritySublattice := ⟨(1, 1), by simp⟩

/-- Every element in every weight-`w` eigensubmodule of `paritySublattice` has both coordinates
divisible by `2`. -/
theorem even_coords_of_mem_paritySublattice_weightSubmodule (w : ℕ)
    {p : paritySublattice} (hp : p ∈ weightSubmodule paritySublatticeAdamsMap w) :
    (2 : ℤ) ∣ p.1.1 ∧ (2 : ℤ) ∣ p.1.2 := by
  have h2 := hp 2 (by decide)
  have hfst : (2 : ℤ) * p.1.1 = ((2 : ℤ) ^ w) * p.1.1 := by
    simpa [paritySublatticeAdamsMap] using congrArg (fun q : paritySublattice ↦ q.1.1) h2
  have hsnd : (8 : ℤ) * p.1.2 = ((2 : ℤ) ^ w) * p.1.2 := by
    simpa [paritySublatticeAdamsMap] using congrArg (fun q : paritySublattice ↦ q.1.2) h2
  rcases w with _ | _ | u
  · have ha : p.1.1 = 0 := by omega
    have hb : p.1.2 = 0 := by omega
    exact ⟨ha ▸ dvd_zero 2, hb ▸ dvd_zero 2⟩
  · have hb : p.1.2 = 0 := by omega
    have hp_mem : (2 : ℤ) ∣ p.1.1 - p.1.2 := p.2
    rw [hb, sub_zero] at hp_mem
    exact ⟨hp_mem, hb ▸ dvd_zero 2⟩
  · have hpow_ge : (4 : ℤ) ≤ (2 : ℤ) ^ (u + 2) := by
      have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ u := one_le_pow₀ (by norm_num)
      calc (4 : ℤ) = 1 * 4 := by norm_num
        _ ≤ ((2 : ℤ) ^ u) * 4 := mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ = (2 : ℤ) ^ (u + 2) := by ring
    have hdiff : ((2 : ℤ) ^ (u + 2) - 2) * p.1.1 = 0 := by linarith
    have ha : p.1.1 = 0 := (mul_eq_zero.mp hdiff).resolve_left (by omega)
    have hp_mem : (2 : ℤ) ∣ p.1.1 - p.1.2 := p.2
    rw [ha, zero_sub] at hp_mem
    exact ⟨ha ▸ dvd_zero 2, dvd_neg.mp hp_mem⟩

/-- Sharpness over unlocalized `ℤ`: `(1, 1) ∈ paritySublattice` does not lie in the join of all
Adams weight eigensubmodules `⨆ w : ℕ, weightSubmodule paritySublatticeAdamsMap w`, whereas
`(3! : ℤ) • (1, 1) = (6, 6)` splits cleanly into `(6, 0) + (0, 6)`. -/
theorem diagParityElem_not_mem_iSup_weightSubmodule :
    diagParityElem ∉ (⨆ w : ℕ, weightSubmodule paritySublatticeAdamsMap w) := by
  let evenSub : Submodule ℤ paritySublattice :=
    { carrier := {p : paritySublattice | (2 : ℤ) ∣ p.1.1 ∧ (2 : ℤ) ∣ p.1.2}
      zero_mem' := ⟨dvd_zero 2, dvd_zero 2⟩
      add_mem' := fun hp hq ↦ ⟨dvd_add hp.1 hq.1, dvd_add hp.2 hq.2⟩
      smul_mem' := fun c _ hp ↦ ⟨dvd_mul_of_dvd_right hp.1 c, dvd_mul_of_dvd_right hp.2 c⟩ }
  have hle : (⨆ w : ℕ, weightSubmodule paritySublatticeAdamsMap w) ≤ evenSub :=
    iSup_le fun w _ hp ↦ even_coords_of_mem_paritySublattice_weightSubmodule w hp
  intro hmem
  have heven : (2 : ℤ) ∣ diagParityElem.1.1 := (hle hmem).1
  have h1 : diagParityElem.1.1 = 1 := rfl
  rw [h1] at heven
  omega

/-- After multiplying by `3! = 6`, `diagParityElem` decomposes into a sum of weight-`1` and
weight-`3` eigenvectors inside `paritySublattice`. -/
theorem factorial_three_smul_diagParityElem_mem_sup_weightSubmodule :
    ((Nat.factorial 3 : ℤ) • diagParityElem) ∈
      weightSubmodule paritySublatticeAdamsMap 1 ⊔
        weightSubmodule paritySublatticeAdamsMap 3 := by
  let u1 : paritySublattice := ⟨(6, 0), ⟨3, rfl⟩⟩
  let u3 : paritySublattice := ⟨(0, 6), ⟨-3, rfl⟩⟩
  have hu1 : u1 ∈ weightSubmodule paritySublatticeAdamsMap 1 := fun k _ ↦
    Subtype.ext (Prod.ext (by simp [u1, paritySublatticeAdamsMap])
      (by simp [u1, paritySublatticeAdamsMap]))
  have hu3 : u3 ∈ weightSubmodule paritySublatticeAdamsMap 3 := fun k _ ↦
    Subtype.ext (Prod.ext (by simp [u3, paritySublatticeAdamsMap])
      (by simp [u3, paritySublatticeAdamsMap]))
  have hsum : ((Nat.factorial 3 : ℤ) • diagParityElem) = u1 + u3 :=
    Subtype.ext (Prod.ext (by decide) (by decide))
  rw [hsum]
  exact Submodule.add_mem_sup hu1 hu3

private lemma zmod_two_sq_eq_self : ∀ x : ZMod 2, x ^ 2 = x := by decide

/-- Degree-`2` polynomial Adams module on `Fin 2 → ZMod 2` where every defining property of
`PolynomialAdamsModule (ZMod 2) 2 (Fin 2 → ZMod 2)` holds, but `(2! : ZMod 2) = 0` is non-unit. -/
def modTwoAdamsModule : PolynomialAdamsModule (ZMod 2) 2 (Fin 2 → ZMod 2) where
  psi k :=
    { toFun := fun v idx ↦ if idx = 0 then (k : ZMod 2) * v 0 else ((k : ZMod 2) ^ 2) * v 1
      map_add' := fun _ _ ↦ funext fun idx ↦ by
        fin_cases idx
        · simp [mul_add]
        · simp [mul_add]
      map_smul' := fun _ _ ↦ funext fun idx ↦ by
        fin_cases idx
        · simp [mul_left_comm]
        · simp [mul_left_comm] }
  psi_one := LinearMap.ext fun _ ↦ funext fun idx ↦ by
    fin_cases idx
    · simp
    · simp
  psi_mul {k m} _ _ := LinearMap.ext fun _ ↦ funext fun idx ↦ by
    fin_cases idx
    · simp [mul_assoc]
    · simp
      ring
  poly_sum v := ⟨fun j idx ↦
      if j = 1 then (if idx = 0 then v 0 else 0)
      else if j = 2 then (if idx = 1 then v 1 else 0) else 0,
    fun _ ↦ funext fun idx ↦ by
      rw [Fin.sum_univ_three]
      fin_cases idx
      · simp
      · simp⟩

/-- Sharpness of `hUnit : IsUnit ((N.factorial : R))` in `PolynomialAdamsModule`: for
`modTwoAdamsModule` (`2! = 0` in `ZMod 2`), the weight-`1` and weight-`2` eigensubmodules have
nontrivial intersection, refuting direct-sum orthogonality without `hUnit`. -/
theorem modTwoAdamsModule_weightSubmodule_inf_ne_bot :
    weightSubmodule modTwoAdamsModule.psi 1 ⊓
      weightSubmodule modTwoAdamsModule.psi 2 ≠ ⊥ := by
  let e0 : Fin 2 → ZMod 2 := fun idx ↦ if idx = 0 then 1 else 0
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by simpa [e0] using congrFun h0 0
  have he0_w1 : e0 ∈ weightSubmodule modTwoAdamsModule.psi 1 := fun k _ ↦ funext fun idx ↦ by
    fin_cases idx
    · simp [modTwoAdamsModule, e0]
    · simp [modTwoAdamsModule, e0]
  have he0_w2 : e0 ∈ weightSubmodule modTwoAdamsModule.psi 2 := fun k _ ↦ funext fun idx ↦ by
    fin_cases idx
    · simp [modTwoAdamsModule, e0, zmod_two_sq_eq_self]
    · simp [modTwoAdamsModule, e0]
  intro hbot
  have hmem : e0 ∈ (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) := hbot ▸ ⟨he0_w1, he0_w2⟩
  exact he0_ne ((Submodule.mem_bot (R := ZMod 2)).mp hmem)

end WitnessesAndSharpness

end PaperLib.KTheory.AdamsProjector.FactorialLocalization
