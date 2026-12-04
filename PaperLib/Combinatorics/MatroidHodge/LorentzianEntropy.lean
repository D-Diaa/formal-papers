module

public import PaperLib.Combinatorics.MatroidHodge.LorentzianLogConcave
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exchangeable Occupation Polynomials and Lorentzian Entropy Contraction

Develops the Lee–Seo entropy contraction theory for exchangeable probability laws on finite tuples
`Fin N → α` whose occupation generating polynomial is Lorentzian (equivalently strongly
log-concave):
1. **Exchangeable laws, marginals, conditioning, and occupation polynomials**
   (`PMF.IsExchangeable`, `PMF.prefixMarginal`, `PMF.coordMarginal`, `PMF.iidPower`,
   `PMF.tailCond`, `PMF.occupationGenPoly`): partial and directional differentiation formulas
   showing that prefix marginalization and last-coordinate conditioning preserve both
   exchangeability and Lorentzianity (strong log-concavity) of the occupation generating
   polynomial.
2. **Product-moment upper bound and $1$-entropic independence**
   (`PMF.expected_prod_le_pow_sum_coordMarginal`,
   `InformationTheory.mul_discreteKLDiv_coordMarginal_le`):
   linearizing root concavity of the occupation polynomial yields the i.i.d. upper bound on
   nonnegative product moments and the $1$-entropic independence inequality
   $m\, D(\nu \Vert \mu) \le D(q \Vert p)$.
3. **Strengthened Han inequality and quadratic KL contraction**
   (`InformationTheory.strengthened_han_pmfShannonEntropyReal`,
   `InformationTheory.mul_discreteKLDiv_prefixMarginal_pred_le`,
   `InformationTheory.discreteKLDiv_prefixMarginal_le_of_isLorentzian`,
   `InformationTheory.discreteKLDiv_prefixMarginal_le_of_isStronglyLogConcave`,
   `InformationTheory.klDiv_toMeasure_prefixMarginal_le_of_isStronglyLogConcave`):
   inductive entropy contraction yielding
   $D(p_k \Vert \mu^{\otimes k}) \le \frac{k(k - 1)}{N(N - 1)} D(p \Vert \mu^{\otimes N})$
   for all $1 \le k \le N$ with $N \ge 2$.

## Main declarations

- `PMF.IsExchangeable`, `PMF.isExchangeable_def`, `PMF.isExchangeable_iff`,
  `PMF.prefixMarginal`, `PMF.coordMarginal`, `PMF.iidPower`, `PMF.tailCond`,
  `PMF.occupationGenPoly`, `PMF.eval_occupationGenPoly`, `PMF.isHomogeneous_occupationGenPoly`,
  `PMF.eval_one_occupationGenPoly`.
- `PMF.pderiv_occupationGenPoly_of_isExchangeable`,
  `PMF.pderiv_occupationGenPoly_eq_zero_of_coordMarginal_eq_zero`,
  `PMF.dirDeriv_one_occupationGenPoly_of_isExchangeable`,
  `PMF.isLorentzian_occupationGenPoly_tailCond`,
  `PMF.isLorentzian_occupationGenPoly_prefixMarginal`.
- `PMF.expected_prod_le_pow_sum_coordMarginal`,
  `InformationTheory.mul_discreteKLDiv_coordMarginal_le`.
- `InformationTheory.discreteKLDiv_iidPower_eq_sub_pmfShannonEntropyReal`,
  `InformationTheory.strengthened_han_pmfShannonEntropyReal`,
  `InformationTheory.mul_discreteKLDiv_prefixMarginal_pred_le`,
  `InformationTheory.discreteKLDiv_prefixMarginal_le_of_isLorentzian`,
  `InformationTheory.discreteKLDiv_prefixMarginal_le_of_isStronglyLogConcave`,
  `InformationTheory.klDiv_toMeasure_prefixMarginal_le_of_isLorentzian`,
  `InformationTheory.klDiv_toMeasure_prefixMarginal_le_of_isStronglyLogConcave`.
- `PMF.exists_nontrivial_isExchangeable`, `PMF.exists_nontrivial_not_isExchangeable`.
-/

@[expose] public section

open Finset MvPolynomial MeasureTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### 1. Exchangeable Laws, Marginals, Conditioning, and Occupation Polynomials -/

namespace PMF

section ExchangeableAndMarginals

/-- A probability mass function $p$ on $\mathrm{Fin}\, N \to \alpha$ is *exchangeable* if it is
invariant under every coordinate permutation $\sigma \in S_N$. -/
def IsExchangeable {N : ℕ} {α : Type*} (p : PMF (Fin N → α)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → α), p (x ∘ σ) = p x

/-- Definitional unfolding of `PMF.IsExchangeable`. -/
lemma isExchangeable_def {N : ℕ} {α : Type*} (p : PMF (Fin N → α)) :
    p.IsExchangeable = (∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → α), p (x ∘ σ) = p x) := rfl

/-- Characterization of `PMF.IsExchangeable`. -/
lemma isExchangeable_iff {N : ℕ} {α : Type*} {p : PMF (Fin N → α)} :
    p.IsExchangeable ↔ ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → α), p (x ∘ σ) = p x := Iff.rfl

/-- Prefix marginal of a `PMF` on `Fin N → α` onto the first $k \le N$ coordinates. -/
noncomputable def prefixMarginal {N k : ℕ} (hk : k ≤ N) {α : Type*} (p : PMF (Fin N → α)) :
    PMF (Fin k → α) :=
  p.map fun x r ↦ x ⟨r.1, lt_of_lt_of_le r.2 hk⟩

/-- Definitional unfolding of `PMF.prefixMarginal`. -/
lemma prefixMarginal_def {N k : ℕ} (hk : k ≤ N) {α : Type*} (p : PMF (Fin N → α)) :
    p.prefixMarginal hk = p.map fun x r ↦ x ⟨r.1, lt_of_lt_of_le r.2 hk⟩ := rfl

/-- Taking all $N$ coordinates as a prefix marginal recovers `p`. -/
@[simp]
theorem prefixMarginal_self {N : ℕ} {α : Type*} (p : PMF (Fin N → α)) :
    p.prefixMarginal le_rfl = p := by
  rw [prefixMarginal_def]
  exact p.map_id

/-- Prefix marginalization composes transitively. -/
theorem prefixMarginal_prefixMarginal {m k N : ℕ} (hmk : m ≤ k) (hkN : k ≤ N) {α : Type*}
    (p : PMF (Fin N → α)) :
    (p.prefixMarginal hkN).prefixMarginal hmk = p.prefixMarginal (hmk.trans hkN) := by
  rw [prefixMarginal_def, prefixMarginal_def, prefixMarginal_def, PMF.map_comp]; rfl

/-- Single-coordinate marginal of a `PMF` on `Fin N → α` at coordinate $r$. -/
noncomputable def coordMarginal {N : ℕ} {α : Type*} (p : PMF (Fin N → α)) (r : Fin N) : PMF α :=
  p.map fun x ↦ x r

/-- Definitional unfolding of `PMF.coordMarginal`. -/
lemma coordMarginal_def {N : ℕ} {α : Type*} (p : PMF (Fin N → α)) (r : Fin N) :
    p.coordMarginal r = p.map fun x ↦ x r := rfl

/-- Single-coordinate marginal of a prefix marginal equals the original coordinate marginal. -/
theorem coordMarginal_prefixMarginal {N k : ℕ} (hk : k ≤ N) {α : Type*} (p : PMF (Fin N → α))
    (r : Fin k) :
    (p.prefixMarginal hk).coordMarginal r = p.coordMarginal ⟨r.1, lt_of_lt_of_le r.2 hk⟩ := by
  rw [coordMarginal_def, prefixMarginal_def, coordMarginal_def, PMF.map_comp]; rfl

private def permCompEquiv {N : ℕ} {α : Type*} (σ : Equiv.Perm (Fin N)) :
    (Fin N → α) ≃ (Fin N → α) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

private def snocEquiv (m : ℕ) (α : Type*) : ((Fin m → α) × α) ≃ (Fin (m + 1) → α) where
  toFun q := Fin.snoc q.1 q.2
  invFun x := (fun r ↦ x r.castSucc, x (Fin.last m))
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun r ↦ by simp) (by simp)
  right_inv x := by ext i; refine Fin.lastCases (by simp) (fun r ↦ by simp) i

private lemma snoc_castLE {m : ℕ} {α : Type*} (y : Fin m → α) (a : α) (r : Fin m) :
    (Fin.snoc y a : Fin (m + 1) → α) ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_succ m)⟩ = y r := by
  change (Fin.snoc y a : Fin (m + 1) → α) r.castSucc = y r; simp

/-- Prefix marginalization preserves exchangeability. -/
theorem IsExchangeable.prefixMarginal {N k : ℕ} (hk : k ≤ N) {α : Type*} {p : PMF (Fin N → α)}
    (hp : p.IsExchangeable) : (p.prefixMarginal hk).IsExchangeable := by
  intro τ y
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fun i ↦ if hi : i.1 < k then
          ⟨(τ ⟨i.1, hi⟩).1, lt_of_lt_of_le (τ ⟨i.1, hi⟩).2 hk⟩
        else i
      invFun := fun i ↦ if hi : i.1 < k then
          ⟨(τ.symm ⟨i.1, hi⟩).1, lt_of_lt_of_le (τ.symm ⟨i.1, hi⟩).2 hk⟩
        else i
      left_inv := fun i ↦ by
        by_cases hi : i.1 < k
        · simp [hi, (τ ⟨i.1, hi⟩).2]
        · simp [hi]
      right_inv := fun i ↦ by
        by_cases hi : i.1 < k
        · simp [hi, (τ.symm ⟨i.1, hi⟩).2]
        · simp [hi] }
  rw [prefixMarginal_def, PMF.map_apply, PMF.map_apply, ← (permCompEquiv σ).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have hproj : (fun r : Fin k ↦ (x ∘ σ) ⟨r.1, lt_of_lt_of_le r.2 hk⟩) =
      (fun r : Fin k ↦ x ⟨r.1, lt_of_lt_of_le r.2 hk⟩) ∘ τ := by
    ext r; simp [σ, r.2]
  have heq_iff : (y ∘ τ = (fun r : Fin k ↦ x ⟨r.1, lt_of_lt_of_le r.2 hk⟩) ∘ τ) ↔
      (y = fun r : Fin k ↦ x ⟨r.1, lt_of_lt_of_le r.2 hk⟩) :=
    ⟨fun h ↦ funext fun r ↦ by
      have := congrFun h (τ.symm r)
      simpa using this, fun h ↦ by rw [h]⟩
  by_cases h : y = fun r : Fin k ↦ x ⟨r.1, lt_of_lt_of_le r.2 hk⟩
  · have h1 : y ∘ τ = fun r : Fin k ↦ permCompEquiv σ x ⟨r.1, lt_of_lt_of_le r.2 hk⟩ :=
      (heq_iff.mpr h).trans hproj.symm
    rw [ite_eq_left h1, ite_eq_left h]
    exact hp σ x
  · have h1 : y ∘ τ ≠ fun r : Fin k ↦ permCompEquiv σ x ⟨r.1, lt_of_lt_of_le r.2 hk⟩ :=
      fun heq ↦ mt heq_iff.mp h (heq.trans hproj)
    rw [ite_eq_right h1, ite_eq_right h]

/-- All single-coordinate marginals of an exchangeable law coincide. -/
theorem IsExchangeable.coordMarginal_eq {N : ℕ} {α : Type*} {p : PMF (Fin N → α)}
    (hp : p.IsExchangeable) (r s : Fin N) : p.coordMarginal r = p.coordMarginal s := by
  ext a
  rw [coordMarginal_def, coordMarginal_def, PMF.map_apply, PMF.map_apply,
    ← (permCompEquiv (Equiv.swap r s)).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have hx : permCompEquiv (Equiv.swap r s) x r = x s := by simp [permCompEquiv]
  by_cases h : a = x s
  · rw [ite_eq_left (hx.symm ▸ h), ite_eq_left h]
    exact hp (Equiv.swap r s) x
  · rw [ite_eq_right (fun h' ↦ h (hx ▸ h')), ite_eq_right h]

/-- The $N$-fold i.i.d. product probability mass function $\mu^{\otimes N}$ on `Fin N → α`. -/
noncomputable def iidPower (N : ℕ) {α : Type*} [Fintype α] (μ : PMF α) : PMF (Fin N → α) :=
  PMF.ofFintype (fun x : Fin N → α ↦ ∏ r : Fin N, μ (x r)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ ↦ (tsum_fintype fun a ↦ μ a).symm.trans μ.tsum_coe)

/-- Definitional unfolding of `PMF.iidPower`. -/
lemma iidPower_def (N : ℕ) {α : Type*} [Fintype α] (μ : PMF α) :
    iidPower N μ = PMF.ofFintype (fun x : Fin N → α ↦ ∏ r : Fin N, μ (x r)) (by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ ↦ (tsum_fintype fun a ↦ μ a).symm.trans μ.tsum_coe) := rfl

/-- Pointwise evaluation of `PMF.iidPower`. -/
@[simp, grind =]
theorem iidPower_apply (N : ℕ) {α : Type*} [Fintype α] (μ : PMF α) (x : Fin N → α) :
    iidPower N μ x = ∏ r : Fin N, μ (x r) := rfl

/-- Real-valued pointwise evaluation of `PMF.iidPower`. -/
theorem iidPower_apply_toReal (N : ℕ) {α : Type*} [Fintype α] (μ : PMF α) (x : Fin N → α) :
    (iidPower N μ x).toReal = ∏ r : Fin N, (μ (x r)).toReal := by
  rw [iidPower_apply, ENNReal.toReal_prod]

/-- Every i.i.d. product law `PMF.iidPower N μ` is exchangeable. -/
theorem iidPower_isExchangeable (N : ℕ) {α : Type*} [Fintype α] (μ : PMF α) :
    (iidPower N μ).IsExchangeable := fun σ x ↦ by
  simp only [iidPower_apply, Function.comp_apply]
  exact Equiv.prod_comp (σ : Fin N ≃ Fin N) fun r ↦ μ (x r)

/-- An exchangeable law is supported inside the support of the $N$-fold i.i.d. power of its
one-coordinate marginal. -/
theorem IsExchangeable.support_subset_iidPower {N : ℕ} (hN : 0 < N) {α : Type*} [Fintype α]
    {p : PMF (Fin N → α)} (hp : p.IsExchangeable) :
    p.support ⊆ (iidPower N (p.coordMarginal ⟨0, hN⟩)).support := by
  intro x hx
  rw [PMF.mem_support_iff, iidPower_apply, Finset.prod_ne_zero_iff]
  intro r _
  rw [hp.coordMarginal_eq ⟨0, hN⟩ r, coordMarginal_def]
  exact ((p.map fun y ↦ y r).mem_support_iff (x r)).1
    ((PMF.mem_support_map_iff (fun y : Fin N → α ↦ y r) p (x r)).2 ⟨x, hx, rfl⟩)

/-- Conditional law of the first $m$ coordinates given the last coordinate equals $a$. -/
noncomputable def tailCond {m : ℕ} {α : Type*} (p : PMF (Fin (m + 1) → α)) (a : α)
    (ha : p.coordMarginal (Fin.last m) a ≠ 0) : PMF (Fin m → α) :=
  (p.fiberCond (fun x ↦ x (Fin.last m)) a ha).map fun x r ↦ x r.castSucc

/-- Definitional unfolding of `PMF.tailCond`. -/
lemma tailCond_def {m : ℕ} {α : Type*} (p : PMF (Fin (m + 1) → α)) (a : α)
    (ha : p.coordMarginal (Fin.last m) a ≠ 0) :
    p.tailCond a ha =
      (p.fiberCond (fun x ↦ x (Fin.last m)) a ha).map fun x r ↦ x r.castSucc := rfl

/-- Pointwise evaluation of `PMF.tailCond` in terms of `Fin.snoc`. -/
@[simp, grind =]
theorem tailCond_apply {m : ℕ} {α : Type*} (p : PMF (Fin (m + 1) → α)) (a : α)
    (ha : p.coordMarginal (Fin.last m) a ≠ 0) (y : Fin m → α) :
    p.tailCond a ha y = p (Fin.snoc y a) * (p.coordMarginal (Fin.last m) a)⁻¹ := by
  have ha' : (p.map fun x ↦ x (Fin.last m)) a ≠ 0 := ha
  rw [tailCond_def, PMF.map_apply]
  rw [tsum_eq_single (Fin.snoc y a)]
  · have hcast : y = fun r : Fin m ↦ (Fin.snoc y a : Fin (m + 1) → α) r.castSucc := by
      ext r; simp
    rw [ite_eq_left hcast]
    have hfc := PMF.fiberCond_apply p (fun x ↦ x (Fin.last m)) a ha' (Fin.snoc y a)
    have hmem : Fin.snoc y a ∈ (fun x : Fin (m + 1) → α ↦ x (Fin.last m)) ⁻¹' {a} := by
      simp
    rw [Set.indicator_of_mem hmem] at hfc
    exact hfc
  · intro x hx
    by_cases hcast : y = fun r : Fin m ↦ x r.castSucc
    · have hlast : x (Fin.last m) ≠ a := fun hlast ↦ hx <| by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [hlast]
        · intro r; simp [congrFun hcast r]
      rw [ite_eq_left hcast]
      have hfc := PMF.fiberCond_apply p (fun x ↦ x (Fin.last m)) a ha' x
      have hnotmem : x ∉ (fun x : Fin (m + 1) → α ↦ x (Fin.last m)) ⁻¹' {a} := by
        simpa using hlast
      rw [Set.indicator_of_notMem hnotmem, zero_mul] at hfc
      exact hfc
    · rw [ite_eq_right hcast]

/-- Conditioning an exchangeable law on its last coordinate preserves exchangeability. -/
theorem IsExchangeable.tailCond {m : ℕ} {α : Type*} {p : PMF (Fin (m + 1) → α)}
    (hp : p.IsExchangeable) (a : α) (ha : p.coordMarginal (Fin.last m) a ≠ 0) :
    (p.tailCond a ha).IsExchangeable := by
  intro τ y
  let σ : Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun i ↦ if hi : i.1 < m then (τ ⟨i.1, hi⟩).castSucc else Fin.last m
      invFun := fun i ↦ if hi : i.1 < m then (τ.symm ⟨i.1, hi⟩).castSucc else Fin.last m
      left_inv := fun i ↦ by
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.last]
        · intro r; simp [r.2, (τ r).2]
      right_inv := fun i ↦ by
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.last]
        · intro r; simp [r.2, (τ.symm r).2] }
  have hσ_last : σ (Fin.last m) = Fin.last m := by
    change (if hi : (Fin.last m).1 < m then _ else Fin.last m) = Fin.last m
    exact dite_eq_right (by simp)
  have hsnoc : Fin.snoc (y ∘ τ) a = Fin.snoc y a ∘ σ := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · rw [Function.comp_apply, hσ_last, Fin.snoc_last, Fin.snoc_last]
    · intro r; simp [σ, r.2]
  rw [tailCond_apply, tailCond_apply, hsnoc, hp σ (Fin.snoc y a)]

/-- Conditioning on the last coordinate is supported inside the prefix marginal. -/
theorem support_tailCond_subset_prefixMarginal {m : ℕ} {α : Type*} (p : PMF (Fin (m + 1) → α))
    (a : α) (ha : p.coordMarginal (Fin.last m) a ≠ 0) :
    (p.tailCond a ha).support ⊆ (p.prefixMarginal (Nat.le_succ m)).support := by
  intro y hy
  rw [PMF.mem_support_iff, tailCond_apply, mul_ne_zero_iff] at hy
  rw [prefixMarginal_def]
  refine ((p.map _).mem_support_iff y).1
    ((PMF.mem_support_map_iff _ p y).2 ⟨Fin.snoc y a, hy.1, ?_⟩)
  ext r; exact snoc_castLE y a r

private lemma prefixMarginal_apply_snoc_sum {m : ℕ} {α : Type*} [Fintype α]
    (p : PMF (Fin (m + 1) → α)) (y : Fin m → α) :
    p.prefixMarginal (Nat.le_succ m) y = ∑ a : α, p (Fin.snoc y a) := by
  classical
  rw [prefixMarginal_def, PMF.map_apply, tsum_fintype, ← (snocEquiv m α).sum_comp,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcast : (fun r : Fin m ↦
        (Fin.snoc y a : Fin (m + 1) → α) ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_succ m)⟩) = y :=
      funext fun r ↦ snoc_castLE y a r
    simp [snocEquiv, hcast]
  · intro z _ hzy
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hcast : (fun r : Fin m ↦
        (Fin.snoc z a : Fin (m + 1) → α) ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_succ m)⟩) = z :=
      funext fun r ↦ snoc_castLE z a r
    simp [snocEquiv, hcast, Ne.symm hzy]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- For an exchangeable law, taking a prefix marginal commutes with conditioning on the last
coordinate. -/
theorem IsExchangeable.prefixMarginal_tailCond {m k : ℕ} (hk : k ≤ m) {α : Type*} [Finite α]
    {p : PMF (Fin (m + 1) → α)} (hp : p.IsExchangeable) (a : α)
    (ha : p.coordMarginal (Fin.last m) a ≠ 0) :
    (p.tailCond a ha).prefixMarginal hk =
      (p.prefixMarginal (Nat.succ_le_succ hk)).tailCond a (by
        rwa [coordMarginal_prefixMarginal, hp.coordMarginal_eq _ (Fin.last m)]) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hmarg_eq : (p.prefixMarginal (Nat.succ_le_succ hk)).coordMarginal (Fin.last k) a =
      p.coordMarginal (Fin.last m) a := by
    rw [coordMarginal_prefixMarginal, hp.coordMarginal_eq _ (Fin.last m)]
  ext y
  rw [tailCond_apply, hmarg_eq, prefixMarginal_def, PMF.map_apply, tsum_fintype]
  simp_rw [tailCond_apply]
  have hpull : (∑ z : Fin m → α, if y = (fun r : Fin k ↦ z ⟨r.1, lt_of_lt_of_le r.2 hk⟩) then
        p (Fin.snoc z a) * (p.coordMarginal (Fin.last m) a)⁻¹ else 0) =
      (∑ z : Fin m → α, if y = (fun r : Fin k ↦ z ⟨r.1, lt_of_lt_of_le r.2 hk⟩) then
        p (Fin.snoc z a) else 0) * (p.coordMarginal (Fin.last m) a)⁻¹ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
  rw [hpull]
  congr 1
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨k, Nat.lt_succ_of_le hk⟩ (Fin.last m)
  have hσ_k : σ ⟨k, Nat.lt_succ_of_le hk⟩ = Fin.last m := Equiv.swap_apply_left _ _
  have hσ_lt : ∀ j : Fin k,
      σ ⟨j.1, lt_of_lt_of_le j.castSucc.2 (Nat.succ_le_succ hk)⟩ =
        (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin m).castSucc := fun j ↦ by
    have hne1 : (⟨j.1, lt_of_lt_of_le j.castSucc.2 (Nat.succ_le_succ hk)⟩ : Fin (m + 1)) ≠
        ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    have hne2 : (⟨j.1, lt_of_lt_of_le j.castSucc.2 (Nat.succ_le_succ hk)⟩ : Fin (m + 1)) ≠
        Fin.last m := by
      intro heq; have := congrArg Fin.val heq; simp [Fin.last] at this; omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  rw [prefixMarginal_def, PMF.map_apply, tsum_fintype, ← (permCompEquiv σ).sum_comp,
    ← (snocEquiv m α).sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ z : Fin m → α,
      (∑ b : α, if Fin.snoc y a =
          (fun r : Fin (k + 1) ↦
            (Fin.snoc z b ∘ σ) ⟨r.1, lt_of_lt_of_le r.2 (Nat.succ_le_succ hk)⟩)
        then p (Fin.snoc z b ∘ σ) else 0) =
      if y = (fun r : Fin k ↦ z ⟨r.1, lt_of_lt_of_le r.2 hk⟩) then p (Fin.snoc z a) else 0 := by
    intro z
    rw [Finset.sum_eq_single a]
    · have hcond : (Fin.snoc y a = fun r : Fin (k + 1) ↦
          (Fin.snoc z a ∘ σ) ⟨r.1, lt_of_lt_of_le r.2 (Nat.succ_le_succ hk)⟩) ↔
          (y = fun r : Fin k ↦ z ⟨r.1, lt_of_lt_of_le r.2 hk⟩) := by
        constructor
        · intro h; ext j
          have hj := congrFun h j.castSucc
          rw [Fin.snoc_castSucc, Function.comp_apply] at hj
          simp only [Fin.val_castSucc] at hj
          rw [hσ_lt j, Fin.snoc_castSucc] at hj
          exact hj
        · intro h; ext r
          refine Fin.lastCases ?_ ?_ r
          · rw [Fin.snoc_last, Function.comp_apply]
            change a = (Fin.snoc z a : Fin (m + 1) → α) (σ ⟨k, Nat.lt_succ_of_le hk⟩)
            rw [hσ_k, Fin.snoc_last]
          · intro j
            rw [Fin.snoc_castSucc, Function.comp_apply]
            simp only [Fin.val_castSucc]
            rw [hσ_lt j, Fin.snoc_castSucc]
            exact congrFun h j
      rw [hp σ (Fin.snoc z a)]
      by_cases hy : y = fun r : Fin k ↦ z ⟨r.1, lt_of_lt_of_le r.2 hk⟩
      · rw [ite_eq_left (hcond.mpr hy), ite_eq_left hy]
      · rw [ite_eq_right (mt hcond.mp hy), ite_eq_right hy]
    · intro b _ hba
      by_cases h : Fin.snoc y a = fun r : Fin (k + 1) ↦
          (Fin.snoc z b ∘ σ) ⟨r.1, lt_of_lt_of_le r.2 (Nat.succ_le_succ hk)⟩
      · exfalso
        have hlast := congrFun h (Fin.last k)
        rw [Fin.snoc_last, Function.comp_apply] at hlast
        change a = (Fin.snoc z b : Fin (m + 1) → α) (σ ⟨k, Nat.lt_succ_of_le hk⟩) at hlast
        rw [hσ_k, Fin.snoc_last] at hlast
        exact hba hlast.symm
      · rw [ite_eq_right h]
    · intro h; exact absurd (Finset.mem_univ a) h
  refine (Finset.sum_congr rfl fun z _ ↦ ?_).symm
  refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (hinner z)
  by_cases h : Fin.snoc y a = fun r : Fin (k + 1) ↦
      (Fin.snoc z b ∘ σ) ⟨r.1, lt_of_lt_of_le r.2 (Nat.succ_le_succ hk)⟩
  · have h1 : Fin.snoc y a = fun r : Fin (k + 1) ↦
        permCompEquiv σ (snocEquiv m α (z, b)) ⟨r.1, lt_of_lt_of_le r.2 (Nat.succ_le_succ hk)⟩ := h
    rw [ite_eq_left h1, ite_eq_left h]; rfl
  · have h1 : Fin.snoc y a ≠ fun r : Fin (k + 1) ↦
        permCompEquiv σ (snocEquiv m α (z, b)) ⟨r.1, lt_of_lt_of_le r.2 (Nat.succ_le_succ hk)⟩ := h
    rw [ite_eq_right h1, ite_eq_right h]

end ExchangeableAndMarginals

/-! ### 2. Occupation Generating Polynomials and Preservation of Lorentzianity -/

section OccupationGenPoly

/-- The occupation generating polynomial
$f_p(z) = \sum_{x \in \alpha^N} p(x) \prod_{r = 0}^{N - 1} z_{x_r} \in \mathbb{R}[z_a]$
of a probability mass function $p$ on `Fin N → α`. -/
noncomputable def occupationGenPoly {N : ℕ} {α : Type*} [Fintype α] (p : PMF (Fin N → α)) :
    MvPolynomial α ℝ :=
  ∑ x : Fin N → α, C (p x).toReal * ∏ r : Fin N, X (x r)

/-- Definitional unfolding of `PMF.occupationGenPoly`. -/
lemma occupationGenPoly_def {N : ℕ} {α : Type*} [Fintype α] (p : PMF (Fin N → α)) :
    p.occupationGenPoly = ∑ x : Fin N → α, C (p x).toReal * ∏ r : Fin N, X (x r) := rfl

/-- Evaluation of `PMF.occupationGenPoly p` at $z : \alpha \to \mathbb{R}$. -/
@[simp, grind =]
theorem eval_occupationGenPoly {N : ℕ} {α : Type*} [Fintype α] (p : PMF (Fin N → α))
    (z : α → ℝ) :
    eval z p.occupationGenPoly = ∑ x : Fin N → α, (p x).toReal * ∏ r : Fin N, z (x r) := by
  simp [occupationGenPoly_def, map_sum, map_mul, map_prod]

/-- The occupation generating polynomial of a law on `Fin N → α` is homogeneous of degree $N$. -/
theorem isHomogeneous_occupationGenPoly {N : ℕ} {α : Type*} [Fintype α] (p : PMF (Fin N → α)) :
    p.occupationGenPoly.IsHomogeneous N := by
  rw [occupationGenPoly_def, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun x _ ↦ (mem_homogeneousSubmodule N _).mpr ?_
  have hprod : (∏ r : Fin N, (X (x r) : MvPolynomial α ℝ)).IsHomogeneous N := by
    have h := MvPolynomial.IsHomogeneous.prod (s := (Finset.univ : Finset (Fin N)))
      (fun r ↦ (X (x r) : MvPolynomial α ℝ)) (fun _ ↦ 1) (fun r _ ↦ isHomogeneous_X ℝ (x r))
    simpa using h
  rw [← smul_eq_C_mul]
  exact (homogeneousSubmodule α ℝ N).smul_mem _ hprod

/-- Evaluating `PMF.occupationGenPoly p` at the all-ones vector gives $1$. -/
@[grind =]
theorem eval_one_occupationGenPoly {N : ℕ} {α : Type*} [Fintype α] (p : PMF (Fin N → α)) :
    eval (fun _ ↦ (1 : ℝ)) p.occupationGenPoly = 1 := by
  simp [eval_occupationGenPoly, p.sum_toReal_eq_one]

private lemma pderiv_prod_X {N : ℕ} {α : Type*} [DecidableEq α] (a : α) (x : Fin N → α) :
    MvPolynomial.pderiv a (∏ r : Fin N, (X (x r) : MvPolynomial α ℝ)) =
      ∑ j : Fin N, if x j = a then ∏ r ∈ Finset.univ.erase j, X (x r) else 0 := by
  have h : ∀ s : Finset (Fin N),
      MvPolynomial.pderiv a (∏ r ∈ s, (X (x r) : MvPolynomial α ℝ)) =
        ∑ j ∈ s, if x j = a then ∏ r ∈ s.erase j, X (x r) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k t hkt ih =>
      rw [Finset.prod_insert hkt, pderiv_mul, ih, Finset.sum_insert hkt, Finset.erase_insert hkt,
        Finset.mul_sum]
      have hrest : ∀ j ∈ t,
          (X (x k) : MvPolynomial α ℝ) *
            (if x j = a then ∏ r ∈ t.erase j, X (x r) else 0) =
          if x j = a then ∏ r ∈ (insert k t).erase j, X (x r) else 0 := fun j hj ↦ by
        have hjk : j ≠ k := fun h ↦ hkt (h ▸ hj)
        have hnot : k ∉ t.erase j := fun hmem ↦ hkt (Finset.mem_of_mem_erase hmem)
        rw [Finset.erase_insert_of_ne hjk.symm, Finset.prod_insert hnot]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hrest]
      by_cases hxk : x k = a
      · rw [hxk, pderiv_X_self, one_mul, ite_eq_left rfl, add_comm]
      · simp [pderiv_X_of_ne hxk, hxk]
  exact h Finset.univ

private lemma pderiv_occupationGenPoly_sum_snoc {m : ℕ} {α : Type*} [Fintype α]
    {p : PMF (Fin (m + 1) → α)} (hp : p.IsExchangeable) (a : α) :
    MvPolynomial.pderiv a p.occupationGenPoly =
      ((m + 1 : ℝ)) • ∑ y : Fin m → α, C (p (Fin.snoc y a)).toReal * ∏ r : Fin m, X (y r) := by
  classical
  rw [occupationGenPoly_def, map_sum]
  simp_rw [pderiv_C_mul, pderiv_prod_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ j : Fin (m + 1),
      (∑ x : Fin (m + 1) → α, C (p x).toReal *
          if x j = a then ∏ r ∈ Finset.univ.erase j, (X (x r) : MvPolynomial α ℝ) else 0) =
        ∑ y : Fin m → α, C (p (Fin.snoc y a)).toReal * ∏ r : Fin m, X (y r) := fun j ↦ by
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
    rw [← (permCompEquiv σ).sum_comp]
    have hreidx : ∀ x : Fin (m + 1) → α,
        C (p (x ∘ σ)).toReal *
          (if (x ∘ σ) j = a then ∏ r ∈ Finset.univ.erase j, (X ((x ∘ σ) r) : MvPolynomial α ℝ)
            else 0) =
        C (p x).toReal *
          (if x (Fin.last m) = a then ∏ r : Fin m, (X (x r.castSucc) : MvPolynomial α ℝ)
            else 0) := fun x ↦ by
      rw [hp σ x, Function.comp_apply, Equiv.swap_apply_left]
      split_ifs with hlast
      · congr 1
        have hbij : ∏ r ∈ Finset.univ.erase j, (X ((x ∘ σ) r) : MvPolynomial α ℝ) =
            ∏ r ∈ Finset.univ.erase (Fin.last m), X (x r) := by
          refine Finset.prod_nbij (fun r ↦ σ r) ?_ ?_ ?_ ?_
          · intro r hr
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro heq
            have : r = j := σ.injective (heq.trans (Equiv.swap_apply_left j (Fin.last m)).symm)
            exact (Finset.mem_erase.mp hr).1 this
          · intro r₁ _ r₂ _ h; exact σ.injective h
          · intro s hs
            refine ⟨σ.symm s, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, σ.apply_symm_apply s⟩
            intro heq
            have : s = Fin.last m := by
              rw [← σ.apply_symm_apply s, heq]; exact Equiv.swap_apply_left j (Fin.last m)
            exact (Finset.mem_erase.mp hs).1 this
          · intro _ _; rfl
        rw [hbij]
        refine (Finset.prod_nbij Fin.castSucc ?_ ?_ ?_ ?_).symm
        · intro r _; exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last r, Finset.mem_univ _⟩
        · exact fun _ _ _ _ h ↦ Fin.castSucc_injective m h
        · intro s hs
          refine Fin.lastCases (fun h ↦ absurd rfl (Finset.mem_erase.mp h).1)
            (fun r _ ↦ ⟨r, Finset.mem_univ r, rfl⟩) s hs
        · intro _ _; rfl
      · rfl
    simp_rw [permCompEquiv, Equiv.coe_fn_mk, hreidx]
    rw [← (snocEquiv m α).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [snocEquiv]
    · intro b _ hba; simp [snocEquiv, hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((m + 1 : ℕ) : MvPolynomial α ℝ) = C (m + 1 : ℝ) by simp, ← smul_eq_C_mul]

/-- **Partial Derivative Formula for Exchangeable Occupation Polynomials**: when the marginal mass
at $a$ is positive, $\partial_a f_p = (m + 1)\, \mu(a)\, f_{p_{\cdot \mid x_m = a}}$. -/
theorem pderiv_occupationGenPoly_of_isExchangeable {m : ℕ} {α : Type*} [Fintype α]
    {p : PMF (Fin (m + 1) → α)} (hp : p.IsExchangeable) (a : α)
    (ha : p.coordMarginal (Fin.last m) a ≠ 0) :
    MvPolynomial.pderiv a p.occupationGenPoly =
      ((m + 1 : ℝ) * (p.coordMarginal (Fin.last m) a).toReal) •
        (p.tailCond a ha).occupationGenPoly := by
  rw [pderiv_occupationGenPoly_sum_snoc hp a, occupationGenPoly_def, mul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hmul : (p (Fin.snoc y a)).toReal =
      (p.coordMarginal (Fin.last m) a).toReal * (p.tailCond a ha y).toReal := by
    have h : p (Fin.snoc y a) = p.coordMarginal (Fin.last m) a * p.tailCond a ha y := by
      rw [tailCond_apply, mul_comm (p (Fin.snoc y a)), ← mul_assoc,
        ENNReal.mul_inv_cancel ha ((p.coordMarginal (Fin.last m)).apply_ne_top a), one_mul]
    rw [h, ENNReal.toReal_mul]
  rw [smul_eq_C_mul, ← mul_assoc, ← map_mul, hmul]

/-- If the marginal mass at $a$ vanishes, then $\partial_a f_p = 0$. -/
theorem pderiv_occupationGenPoly_eq_zero_of_coordMarginal_eq_zero {m : ℕ} {α : Type*} [Fintype α]
    {p : PMF (Fin (m + 1) → α)} (hp : p.IsExchangeable) {a : α}
    (ha : p.coordMarginal (Fin.last m) a = 0) :
    MvPolynomial.pderiv a p.occupationGenPoly = 0 := by
  rw [pderiv_occupationGenPoly_sum_snoc hp a]
  suffices h : ∀ y : Fin m → α, p (Fin.snoc y a) = 0 by simp [h]
  intro y
  have hle : p (Fin.snoc y a) ≤ p.coordMarginal (Fin.last m) a := by
    rw [coordMarginal_def, PMF.map_apply, tsum_fintype]
    exact le_trans (by simp)
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ (Fin.snoc y a)))
  exact le_antisymm (hle.trans_eq ha) zero_le

/-- **All-Ones Directional Derivative Formula**: for an exchangeable law $p$ on `Fin (m + 1) → α`,
$D_{\mathbf{1}} f_p = (m + 1)\, f_{p_m}$. -/
theorem dirDeriv_one_occupationGenPoly_of_isExchangeable {m : ℕ} {α : Type*} [Fintype α]
    {p : PMF (Fin (m + 1) → α)} (hp : p.IsExchangeable) :
    MvPolynomial.dirDeriv (fun _ ↦ (1 : ℝ)) p.occupationGenPoly =
      ((m + 1 : ℝ)) • (p.prefixMarginal (Nat.le_succ m)).occupationGenPoly := by
  rw [dirDeriv_def]
  simp_rw [map_one, one_mul, pderiv_occupationGenPoly_sum_snoc hp, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm, occupationGenPoly_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum, prefixMarginal_apply_snoc_sum,
    ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top _]

/-- Evaluating $\partial_a f_p$ at $\mathbf{1}$ equals $N \cdot \mu(a)$ for exchangeable $p$. -/
theorem eval_one_pderiv_occupationGenPoly_of_isExchangeable {N : ℕ} (hN : 0 < N) {α : Type*}
    [Fintype α] {p : PMF (Fin N → α)} (hp : p.IsExchangeable) (a : α) :
    eval (fun _ ↦ (1 : ℝ)) (MvPolynomial.pderiv a p.occupationGenPoly) =
      (N : ℝ) * (p.coordMarginal ⟨0, hN⟩ a).toReal := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [hp.coordMarginal_eq ⟨0, hN⟩ (Fin.last m)]
  by_cases ha : p.coordMarginal (Fin.last m) a = 0
  · rw [pderiv_occupationGenPoly_eq_zero_of_coordMarginal_eq_zero hp ha, map_zero, ha]
    simp
  · rw [pderiv_occupationGenPoly_of_isExchangeable hp a ha, smul_eq_C_mul, map_mul, eval_C,
      eval_one_occupationGenPoly, mul_one]; push_cast; rfl

/-- **Preservation of Lorentzianity under Last-Coordinate Conditioning** (Lee–Seo): if $p$ is
exchangeable and $f_p$ is Lorentzian of degree $m + 1$, then $f_{p_{\cdot \mid x_m = a}}$ is
Lorentzian of degree $m$. -/
theorem isLorentzian_occupationGenPoly_tailCond {m : ℕ} {α : Type*} [Fintype α]
    {p : PMF (Fin (m + 1) → α)} (hp : p.IsExchangeable)
    (hlor : p.occupationGenPoly.IsLorentzian (m + 1)) (a : α)
    (ha : p.coordMarginal (Fin.last m) a ≠ 0) :
    (p.tailCond a ha).occupationGenPoly.IsLorentzian m := by
  have hpd : (MvPolynomial.pderiv a p.occupationGenPoly).IsLorentzian m := hlor.pderiv a
  rw [pderiv_occupationGenPoly_of_isExchangeable hp a ha] at hpd
  have hc_pos : 0 < (m + 1 : ℝ) * (p.coordMarginal (Fin.last m) a).toReal :=
    mul_pos (by positivity) (ENNReal.toReal_pos ha ((p.coordMarginal (Fin.last m)).apply_ne_top a))
  have hsmul := hpd.smul_of_nonneg (inv_pos.mpr hc_pos).le
  rwa [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at hsmul

/-- **Preservation of Lorentzianity under Prefix Marginalization** (Lee–Seo): if $p$ is
exchangeable and $f_p$ is Lorentzian of degree $N$, then for every $k \le N$ the prefix marginal
occupation polynomial $f_{p_k}$ is Lorentzian of degree $k$. -/
theorem isLorentzian_occupationGenPoly_prefixMarginal {N k : ℕ} (hk : k ≤ N) {α : Type*} [Fintype α]
    {p : PMF (Fin N → α)} (hp : p.IsExchangeable) (hlor : p.occupationGenPoly.IsLorentzian N) :
    (p.prefixMarginal hk).occupationGenPoly.IsLorentzian k := by
  suffices h : ∀ d : ℕ, ∀ (N : ℕ) (hk : k ≤ N), N - k = d →
      ∀ (p : PMF (Fin N → α)), p.IsExchangeable → p.occupationGenPoly.IsLorentzian N →
        (p.prefixMarginal hk).occupationGenPoly.IsLorentzian k from h (N - k) N hk rfl p hp hlor
  intro d; induction d with
  | zero =>
    intro N hk hd p _ hlor
    obtain rfl : k = N := by omega
    rwa [prefixMarginal_self]
  | succ d ih =>
    intro N hk hd p hp hlor
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hkm : k ≤ m := by omega
    have hdir : (MvPolynomial.dirDeriv (fun _ ↦ (1 : ℝ)) p.occupationGenPoly).IsLorentzian m :=
      hlor.dirDeriv fun _ ↦ zero_le_one
    rw [dirDeriv_one_occupationGenPoly_of_isExchangeable hp] at hdir
    have hc_pos : (0 : ℝ) < m + 1 := by positivity
    have hlor_m : (p.prefixMarginal (Nat.le_succ m)).occupationGenPoly.IsLorentzian m := by
      have hsmul := hdir.smul_of_nonneg (inv_pos.mpr hc_pos).le
      rwa [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at hsmul
    rw [← prefixMarginal_prefixMarginal hkm (Nat.le_succ m) p]
    exact ih m hkm (by omega) (p.prefixMarginal (Nat.le_succ m)) (hp.prefixMarginal _) hlor_m

/-- **Product-Moment Upper Bound** (Lee–Seo): if $p$ is exchangeable on `Fin N → α` ($N > 0$) with
Lorentzian occupation polynomial, then for every $z : \alpha \to \mathbb{R}_{\ge 0}$,
$\mathbb{E}_p[\prod_r z(X_r)] \le (\mathbb{E}_\mu[z])^N$. -/
theorem expected_prod_le_pow_sum_coordMarginal {N : ℕ} (hN : 0 < N) {α : Type*} [Fintype α]
    {p : PMF (Fin N → α)} (hp : p.IsExchangeable) (hlor : p.occupationGenPoly.IsLorentzian N)
    {z : α → ℝ} (hz : ∀ a : α, 0 ≤ z a) :
    ∑ x : Fin N → α, (p x).toReal * ∏ r : Fin N, z (x r) ≤
      (∑ a : α, (p.coordMarginal ⟨0, hN⟩ a).toReal * z a) ^ N := by
  have hbound := hlor.isStronglyLogConcave.eval_le_pow_sum_pderiv_one hN
    (isHomogeneous_occupationGenPoly p) (eval_one_occupationGenPoly p) hz
  rw [eval_occupationGenPoly] at hbound
  refine hbound.trans_eq ?_
  congr 1
  simp_rw [eval_one_pderiv_occupationGenPoly_of_isExchangeable hN hp, mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

end OccupationGenPoly

section Examples

/-- The uniform distribution on `Fin 2 → Bool` is a nontrivial exchangeable law. -/
theorem exists_nontrivial_isExchangeable :
    ∃ p : PMF (Fin 2 → Bool), Nontrivial (Fin 2 → Bool) ∧ p.IsExchangeable :=
  ⟨iidPower 2 (PMF.uniformFintype Bool), inferInstance, iidPower_isExchangeable 2 _⟩

/-- The point mass at `![true, false]` is a nontrivial non-exchangeable law. -/
theorem exists_nontrivial_not_isExchangeable :
    ∃ p : PMF (Fin 2 → Bool), Nontrivial (Fin 2 → Bool) ∧ ¬ p.IsExchangeable := by
  refine ⟨PMF.pure ![true, false], inferInstance, fun hexch ↦ ?_⟩
  have h := hexch (Equiv.swap (0 : Fin 2) 1) ![true, false]
  have hne : (![true, false] ∘ Equiv.swap (0 : Fin 2) 1) ≠ ![true, false] := fun heq ↦ by
    have := congrFun heq 0; simp at this
  simp only [PMF.pure_apply, hne, ↓reduceIte] at h
  exact zero_ne_one h

end Examples

end PMF

/-! ### 3. Entropic Independence, Strengthened Han Inequality, and KL Contraction -/

namespace InformationTheory

section EntropicIndependence

private lemma sum_coord_apply_eq_coordMarginal {N : ℕ} {α : Type*} [Fintype α]
    (p : PMF (Fin N → α)) (r : Fin N) (g : α → ℝ) :
    ∑ x : Fin N → α, (p x).toReal * g (x r) =
      ∑ a : α, (p.coordMarginal r a).toReal * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin N → α ↦ x r)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin N → α ↦ x r = a), (p x).toReal * g (x r) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin N → α ↦ x r = a), (p x).toReal) * g a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [h1]; congr 1
  rw [PMF.coordMarginal_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ by
    split_ifs <;> [exact p.apply_ne_top _; exact ENNReal.zero_ne_top], Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ by
    by_cases hxr : x r = a <;> [simp [hxr]; simp [hxr, Ne.symm hxr]]

/-- **$1$-Entropic Independence** (Lee–Seo): if $p, q$ are exchangeable on `Fin m → α` ($m > 0$)
with $\mathrm{supp}(q) \subseteq \mathrm{supp}(p)$ and $f_p$ Lorentzian of degree $m$, then
$m\, D(\nu \Vert \mu) \le D(q \Vert p)$, where $\mu, \nu$ are the one-coordinate marginals. -/
theorem mul_discreteKLDiv_coordMarginal_le {m : ℕ} (hm : 0 < m) {α : Type*} [Fintype α]
    {p q : PMF (Fin m → α)} (hp : p.IsExchangeable) (hq : q.IsExchangeable)
    (hlor : p.occupationGenPoly.IsLorentzian m) (hsupp : q.support ⊆ p.support) :
    (m : ℝ) * discreteKLDiv (fun a ↦ (q.coordMarginal ⟨0, hm⟩ a).toReal)
        (fun a ↦ (p.coordMarginal ⟨0, hm⟩ a).toReal) ≤
      discreteKLDiv (fun x ↦ (q x).toReal) (fun x ↦ (p x).toReal) := by
  classical
  let μ : PMF α := p.coordMarginal ⟨0, hm⟩
  let ν : PMF α := q.coordMarginal ⟨0, hm⟩
  have hsupp_marg : ν.support ⊆ μ.support := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := (PMF.mem_support_map_iff (fun y : Fin m → α ↦ y ⟨0, hm⟩) q a).1 ha
    exact (PMF.mem_support_map_iff (fun y : Fin m → α ↦ y ⟨0, hm⟩) p a).2 ⟨x, hsupp hx, hxa⟩
  let z : α → ℝ := fun a ↦ if μ a = 0 then 0 else (ν a).toReal / (μ a).toReal
  have hz_nn : ∀ a : α, 0 ≤ z a := fun a ↦ by
    dsimp only [z]; split_ifs
    · exact le_rfl
    · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsum_z : ∑ a : α, (μ a).toReal * z a = 1 := by
    have hterm : ∀ a : α, (μ a).toReal * z a = (ν a).toReal := fun a ↦ by
      dsimp only [z]; split_ifs with hμ0
      · have hν0 : ν a = 0 := by
          by_contra hne
          exact ((μ.mem_support_iff a).1 (hsupp_marg ((ν.mem_support_iff a).2 hne))) hμ0
        simp [hμ0, hν0]
      · exact mul_div_cancel₀ _ (ENNReal.toReal_pos hμ0 (μ.apply_ne_top a)).ne'
    simp_rw [hterm]
    exact ν.sum_toReal_eq_one
  have hprod_le : ∑ x : Fin m → α, (p x).toReal * ∏ r : Fin m, z (x r) ≤ 1 := by
    have h := PMF.expected_prod_le_pow_sum_coordMarginal hm hp hlor hz_nn
    simpa [μ, hsum_z] using h
  have hpoint : ∀ x : Fin m → α,
      (q x).toReal * Real.log ((p x).toReal / (q x).toReal) +
        (q x).toReal * ∑ r : Fin m, Real.log ((ν (x r)).toReal / (μ (x r)).toReal) ≤
      (p x).toReal * (∏ r : Fin m, z (x r)) - (q x).toReal := fun x ↦ by
    by_cases hqx : q x = 0
    · simp only [hqx, ENNReal.toReal_zero, zero_mul, add_zero, sub_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun r _ ↦ hz_nn (x r))
    · have hpx : p x ≠ 0 := (p.mem_support_iff x).1 (hsupp ((q.mem_support_iff x).2 hqx))
      have hqx_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have hνr : ∀ r : Fin m, ν (x r) ≠ 0 := fun r ↦ by
        have : q.coordMarginal r (x r) ≠ 0 :=
          ((q.coordMarginal r).mem_support_iff (x r)).1
            ((PMF.mem_support_map_iff _ q (x r)).2 ⟨x, (q.mem_support_iff x).2 hqx, rfl⟩)
        rwa [← hq.coordMarginal_eq ⟨0, hm⟩ r] at this
      have hμr : ∀ r : Fin m, μ (x r) ≠ 0 := fun r ↦
        (μ.mem_support_iff (x r)).1 (hsupp_marg ((ν.mem_support_iff (x r)).2 (hνr r)))
      have hzr_eq : ∀ r : Fin m, z (x r) = (ν (x r)).toReal / (μ (x r)).toReal := fun r ↦ by
        simp [z, hμr r]
      have hzr_pos : ∀ r : Fin m, 0 < z (x r) := fun r ↦ by
        rw [hzr_eq r]
        exact div_pos (ENNReal.toReal_pos (hνr r) (ν.apply_ne_top _))
          (ENNReal.toReal_pos (hμr r) (μ.apply_ne_top _))
      have hprod_pos : 0 < ∏ r : Fin m, z (x r) := Finset.prod_pos fun r _ ↦ hzr_pos r
      have hw_pos : 0 < (p x).toReal * (∏ r : Fin m, z (x r)) / (q x).toReal :=
        div_pos (mul_pos hpx_pos hprod_pos) hqx_pos
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hw_pos) hqx_pos.le
      have hrhs_eq : (q x).toReal * ((p x).toReal * (∏ r : Fin m, z (x r)) / (q x).toReal - 1) =
          (p x).toReal * (∏ r : Fin m, z (x r)) - (q x).toReal := by
        have := hqx_pos.ne'; field_simp
      have hlhs_eq : Real.log ((p x).toReal * (∏ r : Fin m, z (x r)) / (q x).toReal) =
          Real.log ((p x).toReal / (q x).toReal) +
            ∑ r : Fin m, Real.log ((ν (x r)).toReal / (μ (x r)).toReal) := by
        rw [mul_div_right_comm, Real.log_mul (div_pos hpx_pos hqx_pos).ne' hprod_pos.ne',
          Real.log_prod fun r _ ↦ (hzr_pos r).ne']
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [hzr_eq r]
      rw [hlhs_eq, mul_add, hrhs_eq] at hlog
      exact hlog
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpoint x
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, q.sum_toReal_eq_one] at hsum
  have hfirst : ∑ x : Fin m → α, (q x).toReal * Real.log ((p x).toReal / (q x).toReal) =
      -discreteKLDiv (fun x ↦ (q x).toReal) (fun x ↦ (p x).toReal) := by
    rw [discreteKLDiv_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hqx : q x = 0
    · simp [hqx]
    · have hpx : p x ≠ 0 := (p.mem_support_iff x).1 (hsupp ((q.mem_support_iff x).2 hqx))
      have hqx_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      rw [show (p x).toReal / (q x).toReal = ((q x).toReal / (p x).toReal)⁻¹ by rw [inv_div],
        Real.log_inv]; ring
  have hsecond : ∑ x : Fin m → α,
        (q x).toReal * ∑ r : Fin m, Real.log ((ν (x r)).toReal / (μ (x r)).toReal) =
      (m : ℝ) * discreteKLDiv (fun a ↦ (ν a).toReal) (fun a ↦ (μ a).toReal) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin m,
        ∑ x : Fin m → α, (q x).toReal * Real.log ((ν (x r)).toReal / (μ (x r)).toReal) =
          discreteKLDiv (fun a ↦ (ν a).toReal) (fun a ↦ (μ a).toReal) := fun r ↦ by
      rw [sum_coord_apply_eq_coordMarginal q r (fun a ↦ Real.log ((ν a).toReal / (μ a).toReal)),
        ← hq.coordMarginal_eq ⟨0, hm⟩ r, discreteKLDiv_eq_sum]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hfirst, hsecond] at hsum
  linarith

/-- For an exchangeable law $p$ on `Fin m → α` ($m > 0$) with one-coordinate marginal $\mu$,
$D(p \Vert \mu^{\otimes m}) = m\, H_{\mathbb{R}}(\mu) - H_{\mathbb{R}}(p)$. -/
theorem discreteKLDiv_iidPower_eq_sub_pmfShannonEntropyReal {m : ℕ} (hm : 0 < m) {α : Type*}
    [Fintype α] {p : PMF (Fin m → α)} (hp : p.IsExchangeable) :
    discreteKLDiv (fun x ↦ (p x).toReal)
        (fun x ↦ (PMF.iidPower m (p.coordMarginal ⟨0, hm⟩) x).toReal) =
      (m : ℝ) * pmfShannonEntropyReal (p.coordMarginal ⟨0, hm⟩) - pmfShannonEntropyReal p := by
  let μ : PMF α := p.coordMarginal ⟨0, hm⟩
  rw [discreteKLDiv_eq_sum]
  have hsplit : ∀ x : Fin m → α,
      (p x).toReal * Real.log ((p x).toReal / (PMF.iidPower m μ x).toReal) =
        -Real.negMulLog (p x).toReal +
          ∑ r : Fin m, (p x).toReal * (-Real.log (μ (x r)).toReal) := fun x ↦ by
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have hμr : ∀ r : Fin m, μ (x r) ≠ 0 := fun r ↦ by
        have h := hp.support_subset_iidPower hm ((p.mem_support_iff x).2 hpx)
        rw [PMF.mem_support_iff, PMF.iidPower_apply, Finset.prod_ne_zero_iff] at h
        exact h r (Finset.mem_univ r)
      have hμr_pos : ∀ r : Fin m, 0 < (μ (x r)).toReal := fun r ↦
        ENNReal.toReal_pos (hμr r) (μ.apply_ne_top _)
      rw [PMF.iidPower_apply_toReal,
        Real.log_div hpx_pos.ne' (Finset.prod_pos fun r _ ↦ hμr_pos r).ne',
        Real.log_prod fun r _ ↦ (hμr_pos r).ne', Real.negMulLog]
      simp only [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  dsimp only [μ] at hsplit
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← pmfShannonEntropyReal_def, Finset.sum_comm]
  have hinner : ∀ r : Fin m,
      ∑ x : Fin m → α, (p x).toReal * (-Real.log (μ (x r)).toReal) = pmfShannonEntropyReal μ :=
    fun r ↦ by
      rw [sum_coord_apply_eq_coordMarginal p r (fun a ↦ -Real.log (μ a).toReal),
        ← hp.coordMarginal_eq ⟨0, hm⟩ r, pmfShannonEntropyReal_def]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [Real.negMulLog]; ring
  dsimp only [μ] at hinner
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end EntropicIndependence

/-! ### 4. Strengthened Han Inequality and Quadratic KL Contraction -/

section StrengthenedHanAndContraction

private lemma pmfShannonEntropyReal_prefixMarginal_one {N : ℕ} (hN : 0 < N) {α : Type*} [Fintype α]
    (p : PMF (Fin N → α)) :
    pmfShannonEntropyReal (p.prefixMarginal (Nat.succ_le_of_lt hN)) =
      pmfShannonEntropyReal (p.coordMarginal ⟨0, hN⟩) := by
  have heq : p.coordMarginal ⟨0, hN⟩ =
      (p.prefixMarginal (Nat.succ_le_of_lt hN)).map (fun y ↦ y 0) := by
    rw [PMF.coordMarginal_def, PMF.prefixMarginal_def, PMF.map_comp]; rfl
  rw [heq]
  refine (pmfShannonEntropyReal_map_of_injective _ fun y₁ y₂ h ↦ ?_).symm
  ext i; fin_cases i; exact h

private lemma pmfShannonEntropyReal_tailCond_avg {m : ℕ} {α : Type*} [Fintype α]
    (p : PMF (Fin (m + 1) → α)) :
    pmfShannonEntropyReal p =
      pmfShannonEntropyReal (p.coordMarginal (Fin.last m)) +
        ∑ a : α, if ha : p.coordMarginal (Fin.last m) a ≠ 0 then
          (p.coordMarginal (Fin.last m) a).toReal * pmfShannonEntropyReal (p.tailCond a ha)
        else 0 := by
  rw [pmfShannonEntropyReal_grouping p (fun x ↦ x (Fin.last m))]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p.coordMarginal (Fin.last m) a = 0
  · have ha' : p.map (fun x ↦ x (Fin.last m)) a = 0 := ha
    simp only [ha, ha', ne_eq, not_true_eq_false, ↓reduceDIte]
  · have ha' : p.map (fun x ↦ x (Fin.last m)) a ≠ 0 := ha
    simp only [ha, ha', ne_eq, not_false_eq_true, ↓reduceDIte]
    congr 1
    rw [PMF.tailCond_def]
    refine ((pmfShannonEntropyReal_map_eq_iff _ _).2 ?_).symm
    intro x₁ hx₁ x₂ hx₂ heq
    rw [PMF.support_fiberCond] at hx₁ hx₂
    ext i; refine Fin.lastCases ?_ ?_ i
    · exact hx₁.1.trans hx₂.1.symm
    · intro r; exact congrFun heq r

private lemma avg_discreteKLDiv_tailCond_prefixMarginal {m : ℕ} {α : Type*} [Fintype α]
    (p : PMF (Fin (m + 1) → α)) :
    (∑ a : α, if ha : p.coordMarginal (Fin.last m) a ≠ 0 then
        (p.coordMarginal (Fin.last m) a).toReal *
          discreteKLDiv (fun y ↦ (p.tailCond a ha y).toReal)
            (fun y ↦ (p.prefixMarginal (Nat.le_succ m) y).toReal)
      else 0) =
      pmfShannonEntropyReal (p.coordMarginal (Fin.last m)) +
        pmfShannonEntropyReal (p.prefixMarginal (Nat.le_succ m)) - pmfShannonEntropyReal p := by
  classical
  let μ : PMF α := p.coordMarginal (Fin.last m)
  let pm : PMF (Fin m → α) := p.prefixMarginal (Nat.le_succ m)
  have hterm : ∀ a : α,
      (if ha : μ a ≠ 0 then (μ a).toReal *
          discreteKLDiv (fun y ↦ (p.tailCond a ha y).toReal) (fun y ↦ (pm y).toReal) else 0) =
        ∑ y : Fin m → α,
          ((p (Fin.snoc y a)).toReal * Real.log (p (Fin.snoc y a)).toReal -
            (p (Fin.snoc y a)).toReal * Real.log (μ a).toReal -
            (p (Fin.snoc y a)).toReal * Real.log (pm y).toReal) := fun a ↦ by
    by_cases ha : μ a = 0
    · simp only [ha, ne_eq, not_true_eq_false, ↓reduceDIte]
      refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
      have hp0 : p (Fin.snoc y a) = 0 := by
        have hle : p (Fin.snoc y a) ≤ μ a := by
          dsimp only [μ]
          rw [PMF.coordMarginal_def, PMF.map_apply, tsum_fintype]
          exact le_trans (by simp)
            (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ (Fin.snoc y a)))
        exact le_antisymm (hle.trans_eq ha) zero_le
      simp [hp0]
    · simp only [ha, ne_eq, not_false_eq_true, ↓reduceDIte, discreteKLDiv_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hp0 : p (Fin.snoc y a) = 0
      · have hq0 : p.tailCond a ha y = 0 := by rw [PMF.tailCond_apply, hp0, zero_mul]
        simp [hp0, hq0]
      · have hμ_pos : 0 < (μ a).toReal := ENNReal.toReal_pos ha (μ.apply_ne_top a)
        have hp_pos : 0 < (p (Fin.snoc y a)).toReal := ENNReal.toReal_pos hp0 (p.apply_ne_top _)
        have hq_ne : p.tailCond a ha y ≠ 0 := by
          rw [PMF.tailCond_apply]
          exact mul_ne_zero hp0 (ENNReal.inv_ne_zero.mpr (μ.apply_ne_top a))
        have hpm_ne : pm y ≠ 0 :=
          (pm.mem_support_iff y).1 (PMF.support_tailCond_subset_prefixMarginal p a ha
            ((p.tailCond a ha).mem_support_iff y |>.2 hq_ne))
        have hpm_pos : 0 < (pm y).toReal := ENNReal.toReal_pos hpm_ne (pm.apply_ne_top y)
        have hq_eq : (p.tailCond a ha y).toReal = (p (Fin.snoc y a)).toReal / (μ a).toReal := by
          rw [PMF.tailCond_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
        have hmul_eq : (μ a).toReal * (p.tailCond a ha y).toReal = (p (Fin.snoc y a)).toReal := by
          rw [hq_eq, mul_div_cancel₀ _ hμ_pos.ne']
        rw [← mul_assoc, hmul_eq, hq_eq, div_div,
          Real.log_div hp_pos.ne' (mul_pos hμ_pos hpm_pos).ne',
          Real.log_mul hμ_pos.ne' hpm_pos.ne']
        ring
  dsimp only [μ, pm] at hterm
  simp_rw [hterm]
  simp_rw [Finset.sum_sub_distrib]
  have h1 : ∑ a : α, ∑ y : Fin m → α,
        (p (Fin.snoc y a)).toReal * Real.log (p (Fin.snoc y a)).toReal =
      -pmfShannonEntropyReal p := by
    rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib, ← (PMF.snocEquiv m α).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp [PMF.snocEquiv, Real.negMulLog]
  have h2 : ∑ a : α, ∑ y : Fin m → α, (p (Fin.snoc y a)).toReal * Real.log (μ a).toReal =
      -pmfShannonEntropyReal μ := by
    rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, Real.negMulLog, neg_mul, neg_neg]
    congr 1
    dsimp only [μ]
    rw [PMF.coordMarginal_def, PMF.map_apply, tsum_fintype, ← (PMF.snocEquiv m α).sum_comp,
      Fintype.sum_prod_type]
    have hinner : ∀ y : Fin m → α,
        (∑ b : α, if a = (Fin.snoc y b : Fin (m + 1) → α) (Fin.last m) then p (Fin.snoc y b)
          else 0) = p (Fin.snoc y a) := fun y ↦ by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp only [Fin.snoc_last, Ne.symm hba, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsum_eq : (∑ y : Fin m → α, ∑ b : α,
          if a = PMF.snocEquiv m α (y, b) (Fin.last m) then p (PMF.snocEquiv m α (y, b)) else 0) =
        ∑ y : Fin m → α, p (Fin.snoc y a) :=
      Finset.sum_congr rfl fun y _ ↦ hinner y
    rw [hsum_eq, ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
  have h3 : ∑ a : α, ∑ y : Fin m → α, (p (Fin.snoc y a)).toReal * Real.log (pm y).toReal =
      -pmfShannonEntropyReal pm := by
    rw [Finset.sum_comm, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, Real.negMulLog, neg_mul, neg_neg]
    congr 1
    dsimp only [pm]
    rw [PMF.prefixMarginal_apply_snoc_sum p y, ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
  rw [h1, h2, h3]; dsimp only [μ, pm]; ring

/-- **Strengthened Han Inequality for Exchangeable Lorentzian Laws** (Lee–Seo): for every $m \ge 2$
and every exchangeable `p : PMF (Fin m → α)` whose occupation generating polynomial is Lorentzian
of degree $m$,
$(m - 2) H_{\mathbb{R}}(p) + m H_{\mathbb{R}}(\mu) \le m H_{\mathbb{R}}(p_{m - 1})$. -/
theorem strengthened_han_pmfShannonEntropyReal {m : ℕ} (hm : 2 ≤ m) {α : Type*} [Fintype α]
    {p : PMF (Fin m → α)} (hp : p.IsExchangeable) (hlor : p.occupationGenPoly.IsLorentzian m) :
    ((m : ℝ) - 2) * pmfShannonEntropyReal p +
        (m : ℝ) * pmfShannonEntropyReal (p.coordMarginal ⟨0, by omega⟩) ≤
      (m : ℝ) * pmfShannonEntropyReal (p.prefixMarginal (Nat.sub_le m 1)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  change (((k + 2 : ℕ) : ℝ) - 2) * pmfShannonEntropyReal p +
      ((k + 2 : ℕ) : ℝ) * pmfShannonEntropyReal (p.coordMarginal ⟨0, Nat.succ_pos _⟩) ≤
    ((k + 2 : ℕ) : ℝ) * pmfShannonEntropyReal (p.prefixMarginal (Nat.sub_le (k + 2) 1))
  clear hm
  induction k with
  | zero =>
    have h1 := pmfShannonEntropyReal_prefixMarginal_one (by omega : 0 < 2) p
    simp only [zero_add, Nat.cast_ofNat, sub_self, zero_mul, zero_add]
    exact le_of_eq (congrArg (2 * ·) h1.symm)
  | succ k ih =>
    let n : ℕ := k + 2
    have hn_pos : 0 < n := by omega
    let μ : PMF α := p.coordMarginal (Fin.last n)
    let pn : PMF (Fin n → α) := p.prefixMarginal (Nat.le_succ n)
    let p2 : PMF (Fin 2 → α) := p.prefixMarginal (show 2 ≤ n + 1 by omega)
    have hμ_eq0 : p.coordMarginal ⟨0, Nat.succ_pos _⟩ = μ := hp.coordMarginal_eq _ _
    have hpn_exch : pn.IsExchangeable := hp.prefixMarginal _
    have hpn_lor : pn.occupationGenPoly.IsLorentzian n :=
      PMF.isLorentzian_occupationGenPoly_prefixMarginal _ hp hlor
    have hcond_ih : ∀ (a : α) (ha : μ a ≠ 0),
        ((n : ℝ) - 2) * pmfShannonEntropyReal (p.tailCond a ha) +
          (n : ℝ) * pmfShannonEntropyReal ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩) ≤
        (n : ℝ) * pmfShannonEntropyReal ((p.tailCond a ha).prefixMarginal (Nat.sub_le n 1)) :=
      fun a ha ↦ ih (hp.tailCond a ha) (PMF.isLorentzian_occupationGenPoly_tailCond hp hlor a ha)
    have hcond_ei : ∀ (a : α) (ha : μ a ≠ 0),
        (n : ℝ) * discreteKLDiv (fun b ↦ ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩ b).toReal)
            (fun b ↦ (pn.coordMarginal ⟨0, hn_pos⟩ b).toReal) ≤
          discreteKLDiv (fun y ↦ (p.tailCond a ha y).toReal) (fun y ↦ (pn y).toReal) :=
      fun a ha ↦ mul_discreteKLDiv_coordMarginal_le hn_pos hpn_exch (hp.tailCond a ha) hpn_lor
        (PMF.support_tailCond_subset_prefixMarginal p a ha)
    have havg_ih : ((n : ℝ) - 2) * (pmfShannonEntropyReal p - pmfShannonEntropyReal μ) +
        (n : ℝ) * (pmfShannonEntropyReal p2 - pmfShannonEntropyReal μ) ≤
        (n : ℝ) * (pmfShannonEntropyReal pn - pmfShannonEntropyReal μ) := by
      have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
        (show (if ha : μ a ≠ 0 then (μ a).toReal *
            (((n : ℝ) - 2) * pmfShannonEntropyReal (p.tailCond a ha) +
              (n : ℝ) * pmfShannonEntropyReal ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩))
          else 0) ≤
          (if ha : μ a ≠ 0 then (μ a).toReal *
            ((n : ℝ) * pmfShannonEntropyReal ((p.tailCond a ha).prefixMarginal (Nat.sub_le n 1)))
          else 0) by
          split_ifs with ha
          · exact mul_le_mul_of_nonneg_left (hcond_ih a ha) ENNReal.toReal_nonneg
          · exact le_rfl)
      have hL1 : ∑ a : α, (if ha : μ a ≠ 0 then (μ a).toReal *
            pmfShannonEntropyReal (p.tailCond a ha) else 0) =
          pmfShannonEntropyReal p - pmfShannonEntropyReal μ := by
        have h := pmfShannonEntropyReal_tailCond_avg p
        change pmfShannonEntropyReal p = pmfShannonEntropyReal μ +
          ∑ a : α, if ha : μ a ≠ 0 then (μ a).toReal * pmfShannonEntropyReal (p.tailCond a ha)
            else 0 at h
        linarith
      have hL2 : ∑ a : α, (if ha : μ a ≠ 0 then (μ a).toReal *
            pmfShannonEntropyReal ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩) else 0) =
          pmfShannonEntropyReal p2 - pmfShannonEntropyReal μ := by
        have h := pmfShannonEntropyReal_tailCond_avg p2
        have hμ2 : p2.coordMarginal (Fin.last 1) = μ := by
          rw [PMF.coordMarginal_prefixMarginal, hp.coordMarginal_eq _ (Fin.last n)]
        have hsum_eq : (∑ a : α, if ha : μ a ≠ 0 then (μ a).toReal *
              pmfShannonEntropyReal ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩) else 0) =
            ∑ a : α, if ha : p2.coordMarginal (Fin.last 1) a ≠ 0 then
              (p2.coordMarginal (Fin.last 1) a).toReal * pmfShannonEntropyReal (p2.tailCond a ha)
            else 0 := Finset.sum_congr rfl fun a _ ↦ by
          by_cases ha : μ a = 0
          · have ha2 : p2.coordMarginal (Fin.last 1) a = 0 := by rw [hμ2, ha]
            simp only [ha, ha2, ne_eq, not_true_eq_false, ↓reduceDIte]
          · simp only [ha, ne_eq, not_false_eq_true, ↓reduceDIte, hμ2]
            congr 1
            have h1 := pmfShannonEntropyReal_prefixMarginal_one hn_pos (p.tailCond a ha)
            rw [← h1, hp.prefixMarginal_tailCond (show 1 ≤ n by omega) a ha]
        rw [hsum_eq, ← hμ2]; linarith
      have hR : ∑ a : α, (if ha : μ a ≠ 0 then (μ a).toReal *
            pmfShannonEntropyReal ((p.tailCond a ha).prefixMarginal (Nat.sub_le n 1)) else 0) =
          pmfShannonEntropyReal pn - pmfShannonEntropyReal μ := by
        have h := pmfShannonEntropyReal_tailCond_avg (m := k + 1) pn
        have hμn : pn.coordMarginal (Fin.last (k + 1)) = μ := by
          rw [PMF.coordMarginal_prefixMarginal, hp.coordMarginal_eq _ (Fin.last n)]
        have hsum_eq : (∑ a : α, if ha : μ a ≠ 0 then (μ a).toReal *
              pmfShannonEntropyReal ((p.tailCond a ha).prefixMarginal (Nat.sub_le n 1)) else 0) =
            ∑ a : α, if ha : pn.coordMarginal (Fin.last (k + 1)) a ≠ 0 then
              (pn.coordMarginal (Fin.last (k + 1)) a).toReal *
                pmfShannonEntropyReal (pn.tailCond a ha)
            else 0 := Finset.sum_congr rfl fun a _ ↦ by
          by_cases ha : μ a = 0
          · have han : pn.coordMarginal (Fin.last (k + 1)) a = 0 := by rw [hμn, ha]
            simp only [ha, han, ne_eq, not_true_eq_false, ↓reduceDIte]
          · simp only [ha, ne_eq, not_false_eq_true, ↓reduceDIte, hμn]
            congr 1
            exact congrArg pmfShannonEntropyReal
              (hp.prefixMarginal_tailCond (Nat.le_succ (k + 1)) a ha)
        rw [hsum_eq, ← hμn]; linarith
      have hL_split : (∑ a : α, if ha : μ a ≠ 0 then (μ a).toReal *
            (((n : ℝ) - 2) * pmfShannonEntropyReal (p.tailCond a ha) +
              (n : ℝ) * pmfShannonEntropyReal ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩))
          else 0) =
          ((n : ℝ) - 2) * (pmfShannonEntropyReal p - pmfShannonEntropyReal μ) +
            (n : ℝ) * (pmfShannonEntropyReal p2 - pmfShannonEntropyReal μ) := by
        rw [← hL1, ← hL2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
      have hR_split : (∑ a : α, if ha : μ a ≠ 0 then (μ a).toReal *
            ((n : ℝ) * pmfShannonEntropyReal ((p.tailCond a ha).prefixMarginal (Nat.sub_le n 1)))
          else 0) = (n : ℝ) * (pmfShannonEntropyReal pn - pmfShannonEntropyReal μ) := by
        rw [← hR, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
      rwa [hL_split, hR_split] at hsum_le
    have havg_ei : (n : ℝ) * (2 * pmfShannonEntropyReal μ - pmfShannonEntropyReal p2) ≤
        pmfShannonEntropyReal μ + pmfShannonEntropyReal pn - pmfShannonEntropyReal p := by
      have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
        (show (if ha : μ a ≠ 0 then (μ a).toReal *
            ((n : ℝ) * discreteKLDiv
              (fun b ↦ ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩ b).toReal)
              (fun b ↦ (pn.coordMarginal ⟨0, hn_pos⟩ b).toReal)) else 0) ≤
          (if ha : μ a ≠ 0 then (μ a).toReal *
            discreteKLDiv (fun y ↦ (p.tailCond a ha y).toReal) (fun y ↦ (pn y).toReal) else 0) by
          split_ifs with ha
          · exact mul_le_mul_of_nonneg_left (hcond_ei a ha) ENNReal.toReal_nonneg
          · exact le_rfl)
      have hR_ei : (∑ a : α, if ha : μ a ≠ 0 then (μ a).toReal *
            discreteKLDiv (fun y ↦ (p.tailCond a ha y).toReal) (fun y ↦ (pn y).toReal) else 0) =
          pmfShannonEntropyReal μ + pmfShannonEntropyReal pn - pmfShannonEntropyReal p :=
        avg_discreteKLDiv_tailCond_prefixMarginal p
      have hL_ei : (∑ a : α, if ha : μ a ≠ 0 then (μ a).toReal *
            discreteKLDiv (fun b ↦ ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩ b).toReal)
              (fun b ↦ (pn.coordMarginal ⟨0, hn_pos⟩ b).toReal) else 0) =
          2 * pmfShannonEntropyReal μ - pmfShannonEntropyReal p2 := by
        have h2 := avg_discreteKLDiv_tailCond_prefixMarginal p2
        have hμ2 : p2.coordMarginal (Fin.last 1) = μ := by
          rw [PMF.coordMarginal_prefixMarginal, hp.coordMarginal_eq _ (Fin.last n)]
        have hpn_m : pn.coordMarginal ⟨0, hn_pos⟩ = μ := by
          rw [PMF.coordMarginal_prefixMarginal, hp.coordMarginal_eq _ (Fin.last n)]
        have hH1 : pmfShannonEntropyReal (p2.prefixMarginal (Nat.le_succ 1)) =
            pmfShannonEntropyReal μ := by
          rw [pmfShannonEntropyReal_prefixMarginal_one (by omega : 0 < 2) p2,
            PMF.coordMarginal_prefixMarginal, hp.coordMarginal_eq _ (Fin.last n)]
        have hkl_eq : ∀ (a : α) (ha : μ a ≠ 0) (ha2 : p2.coordMarginal (Fin.last 1) a ≠ 0),
            discreteKLDiv (fun b ↦ ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩ b).toReal)
              (fun b ↦ (μ b).toReal) =
            discreteKLDiv (fun y : Fin 1 → α ↦ (p2.tailCond a ha2 y).toReal)
              (fun y : Fin 1 → α ↦ (p2.prefixMarginal (Nat.le_succ 1) y).toReal) := by
          intro a ha ha2
          let e1 : (Fin 1 → α) ≃ α := Equiv.funUnique (Fin 1) α
          rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← e1.sum_comp]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hq_pt : (p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩ (y 0) = p2.tailCond a ha2 y := by
            have hpt := hp.prefixMarginal_tailCond (show 1 ≤ n by omega) a ha
            have hc : (p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩ =
                ((p.tailCond a ha).prefixMarginal (show 1 ≤ n by omega)).map (fun z ↦ z 0) := by
              rw [PMF.coordMarginal_def, PMF.prefixMarginal_def, PMF.map_comp]; rfl
            rw [hc, hpt, PMF.map_apply, tsum_eq_single y]
            · simp [p2]
            · intro z hz
              have hne : y 0 ≠ z 0 := fun heq ↦ hz (funext fun i ↦ by fin_cases i; exact heq.symm)
              simp only [hne, ↓reduceIte]
          have hμ_pt : μ (y 0) = p2.prefixMarginal (Nat.le_succ 1) y := by
            have h1 : μ = (p2.prefixMarginal (Nat.le_succ 1)).map (fun z ↦ z 0) := by
              rw [← hμ2, PMF.coordMarginal_def, PMF.prefixMarginal_def, PMF.map_comp]
              exact (hp.prefixMarginal _).coordMarginal_eq (Fin.last 1) 0
            rw [h1, PMF.map_apply, tsum_eq_single y]
            · simp
            · intro z hz
              have hne : y 0 ≠ z 0 := fun heq ↦ hz (funext fun i ↦ by fin_cases i; exact heq.symm)
              simp only [hne, ↓reduceIte]
          change ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩ (y 0)).toReal *
              Real.log (((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩ (y 0)).toReal /
                (μ (y 0)).toReal) = _
          rw [hq_pt, hμ_pt]
        have hsum_eq : (∑ a : α, if ha : μ a ≠ 0 then (μ a).toReal *
              discreteKLDiv (fun b ↦ ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩ b).toReal)
                (fun b ↦ (pn.coordMarginal ⟨0, hn_pos⟩ b).toReal) else 0) =
            ∑ a : α, if ha : p2.coordMarginal (Fin.last 1) a ≠ 0 then
              (p2.coordMarginal (Fin.last 1) a).toReal *
                discreteKLDiv (fun y ↦ (p2.tailCond a ha y).toReal)
                  (fun y ↦ (p2.prefixMarginal (Nat.le_succ 1) y).toReal)
            else 0 := Finset.sum_congr rfl fun a _ ↦ by
          by_cases ha : μ a = 0
          · have ha2 : p2.coordMarginal (Fin.last 1) a = 0 := by rw [hμ2, ha]
            simp only [ha, ha2, ne_eq, not_true_eq_false, ↓reduceDIte]
          · have ha2 : p2.coordMarginal (Fin.last 1) a ≠ 0 := by rwa [hμ2]
            simp only [ha, ne_eq, not_false_eq_true, ↓reduceDIte, hμ2, hpn_m, hkl_eq a ha ha2]
        rw [hsum_eq, h2, hμ2, hH1]; ring
      have hL_pull : (∑ a : α, if ha : μ a ≠ 0 then (μ a).toReal *
            ((n : ℝ) * discreteKLDiv
              (fun b ↦ ((p.tailCond a ha).coordMarginal ⟨0, hn_pos⟩ b).toReal)
              (fun b ↦ (pn.coordMarginal ⟨0, hn_pos⟩ b).toReal)) else 0) =
          (n : ℝ) * (2 * pmfShannonEntropyReal μ - pmfShannonEntropyReal p2) := by
        rw [← hL_ei, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
      rwa [hL_pull, hR_ei] at hsum_le
    rw [hμ_eq0]
    have hcast : (((k + 1) + 2 : ℕ) : ℝ) = (n : ℝ) + 1 := by dsimp only [n]; push_cast; ring
    rw [hcast]
    change ((n : ℝ) + 1 - 2) * pmfShannonEntropyReal p +
        ((n : ℝ) + 1) * pmfShannonEntropyReal μ ≤
      ((n : ℝ) + 1) * pmfShannonEntropyReal pn
    linarith

/-- **One-Step KL Contraction** (Lee–Seo): for $m \ge 2$ and an exchangeable law $p$ on
`Fin m → α` with Lorentzian occupation polynomial,
$m\, D(p_{m - 1} \Vert \mu^{\otimes (m - 1)}) \le (m - 2)\, D(p \Vert \mu^{\otimes m})$. -/
theorem mul_discreteKLDiv_prefixMarginal_pred_le {m : ℕ} (hm : 2 ≤ m) {α : Type*} [Fintype α]
    {p : PMF (Fin m → α)} (hp : p.IsExchangeable) (hlor : p.occupationGenPoly.IsLorentzian m) :
    (m : ℝ) * discreteKLDiv (fun x ↦ (p.prefixMarginal (Nat.sub_le m 1) x).toReal)
        (fun x ↦ (PMF.iidPower (m - 1) (p.coordMarginal ⟨0, by omega⟩) x).toReal) ≤
      ((m : ℝ) - 2) * discreteKLDiv (fun x ↦ (p x).toReal)
        (fun x ↦ (PMF.iidPower m (p.coordMarginal ⟨0, by omega⟩) x).toReal) := by
  have hm1 : 0 < m - 1 := by omega
  have hmarg : (p.prefixMarginal (Nat.sub_le m 1)).coordMarginal ⟨0, hm1⟩ =
      p.coordMarginal ⟨0, by omega⟩ := by
    rw [PMF.coordMarginal_prefixMarginal]
  rw [← hmarg,
    discreteKLDiv_iidPower_eq_sub_pmfShannonEntropyReal hm1 (hp.prefixMarginal _),
    hmarg,
    discreteKLDiv_iidPower_eq_sub_pmfShannonEntropyReal (by omega) hp]
  have hhan := strengthened_han_pmfShannonEntropyReal hm hp hlor
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hcast]
  nlinarith

/-- **Lee–Seo Quadratic KL Contraction** (Lorentzian form): for $1 \le k \le N$ with $N \ge 2$ and
any exchangeable law $p$ on `Fin N → α` with Lorentzian occupation polynomial,
$D(p_k \Vert \mu^{\otimes k}) \le \frac{k (k - 1)}{N (N - 1)} D(p \Vert \mu^{\otimes N})$. -/
theorem discreteKLDiv_prefixMarginal_le_of_isLorentzian {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hN : 2 ≤ N) {α : Type*} [Fintype α] {p : PMF (Fin N → α)} (hp : p.IsExchangeable)
    (hlor : p.occupationGenPoly.IsLorentzian N) :
    discreteKLDiv (fun x ↦ (p.prefixMarginal hkN x).toReal)
        (fun x ↦ (PMF.iidPower k (p.coordMarginal ⟨0, by omega⟩) x).toReal) ≤
      ((k : ℝ) * ((k : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) *
        discreteKLDiv (fun x ↦ (p x).toReal)
          (fun x ↦ (PMF.iidPower N (p.coordMarginal ⟨0, by omega⟩) x).toReal) := by
  have hcleared : ∀ (M : ℕ) (hkM : k ≤ M) (q : PMF (Fin M → α)),
      q.IsExchangeable → q.occupationGenPoly.IsLorentzian M →
      ((M : ℝ) * ((M : ℝ) - 1)) *
          discreteKLDiv (fun x ↦ (q.prefixMarginal hkM x).toReal)
            (fun x ↦ (PMF.iidPower k (q.coordMarginal ⟨0, by omega⟩) x).toReal) ≤
        ((k : ℝ) * ((k : ℝ) - 1)) *
          discreteKLDiv (fun x ↦ (q x).toReal)
            (fun x ↦ (PMF.iidPower M (q.coordMarginal ⟨0, by omega⟩) x).toReal) := by
    intro M
    induction M with
    | zero => intro hkM; omega
    | succ M ih =>
      intro hkM q hq hq_lor
      by_cases hkeq : k = M + 1
      · subst hkeq; rw [PMF.prefixMarginal_self]
      · have hkM' : k ≤ M := by omega
        by_cases hM1 : M = 1
        · subst hM1
          obtain rfl : k = 1 := by omega
          have hkl0 : discreteKLDiv (fun x ↦ (q.prefixMarginal hkM x).toReal)
              (fun x ↦ (PMF.iidPower 1 (q.coordMarginal ⟨0, by omega⟩) x).toReal) = 0 := by
            have hmarg : (q.prefixMarginal hkM).coordMarginal ⟨0, by omega⟩ =
                q.coordMarginal ⟨0, by omega⟩ := by rw [PMF.coordMarginal_prefixMarginal]
            rw [← hmarg,
              discreteKLDiv_iidPower_eq_sub_pmfShannonEntropyReal (by omega) (hq.prefixMarginal _),
              hmarg, pmfShannonEntropyReal_prefixMarginal_one (by omega) q]; ring
          rw [hkl0, mul_zero]
          simp
        · have hM2 : 2 ≤ M := by omega
          let qM : PMF (Fin M → α) := q.prefixMarginal (Nat.le_succ M)
          have hqM_exch : qM.IsExchangeable := hq.prefixMarginal _
          have hqM_lor : qM.occupationGenPoly.IsLorentzian M :=
            PMF.isLorentzian_occupationGenPoly_prefixMarginal _ hq hq_lor
          have hih := ih hkM' qM hqM_exch hqM_lor
          have hstep := mul_discreteKLDiv_prefixMarginal_pred_le (by omega : 2 ≤ M + 1) hq hq_lor
          have hmarg_eq : qM.coordMarginal ⟨0, by omega⟩ = q.coordMarginal ⟨0, by omega⟩ := by
            rw [PMF.coordMarginal_prefixMarginal]
          have hpref_eq : qM.prefixMarginal hkM' = q.prefixMarginal hkM :=
            PMF.prefixMarginal_prefixMarginal hkM' (Nat.le_succ M) q
          rw [hmarg_eq, hpref_eq] at hih
          have hsub : M + 1 - 1 = M := by omega
          have hstep' : ((M + 1 : ℕ) : ℝ) *
              discreteKLDiv (fun x ↦ (qM x).toReal)
                (fun x ↦ (PMF.iidPower M (q.coordMarginal ⟨0, by omega⟩) x).toReal) ≤
              (((M + 1 : ℕ) : ℝ) - 2) *
                discreteKLDiv (fun x ↦ (q x).toReal)
                  (fun x ↦ (PMF.iidPower (M + 1) (q.coordMarginal ⟨0, by omega⟩) x).toReal) := by
            simpa [qM, hsub] using hstep
          have hMsub_pos : (0 : ℝ) < (M : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
            linarith
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith
          have hM1_nn : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hih hM1_nn
          have h2 := mul_le_mul_of_nonneg_left hstep' hk_nn
          have hcast1 : (((M + 1 : ℕ) : ℝ) - 2) = (M : ℝ) - 1 := by push_cast; ring
          have hcast2 : (((M + 1 : ℕ) : ℝ) - 1) = (M : ℝ) := by push_cast; ring
          rw [hcast1] at h2
          rw [hcast2]
          refine le_of_mul_le_mul_left ?_ hMsub_pos
          calc ((M : ℝ) - 1) * (((M + 1 : ℕ) : ℝ) * (M : ℝ) *
                discreteKLDiv (fun x ↦ (q.prefixMarginal hkM x).toReal)
                  (fun x ↦ (PMF.iidPower k (q.coordMarginal ⟨0, by omega⟩) x).toReal))
              = ((M + 1 : ℕ) : ℝ) * ((M : ℝ) * ((M : ℝ) - 1) *
                  discreteKLDiv (fun x ↦ (q.prefixMarginal hkM x).toReal)
                    (fun x ↦ (PMF.iidPower k (q.coordMarginal ⟨0, by omega⟩) x).toReal)) := by ring
            _ ≤ ((M + 1 : ℕ) : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) *
                  discreteKLDiv (fun x ↦ (qM x).toReal)
                    (fun x ↦ (PMF.iidPower M (q.coordMarginal ⟨0, by omega⟩) x).toReal)) := h1
            _ = (k : ℝ) * ((k : ℝ) - 1) * (((M + 1 : ℕ) : ℝ) *
                  discreteKLDiv (fun x ↦ (qM x).toReal)
                    (fun x ↦ (PMF.iidPower M (q.coordMarginal ⟨0, by omega⟩) x).toReal)) := by ring
            _ ≤ (k : ℝ) * ((k : ℝ) - 1) * (((M : ℝ) - 1) *
                  discreteKLDiv (fun x ↦ (q x).toReal)
                    (fun x ↦ (PMF.iidPower (M + 1) (q.coordMarginal ⟨0, by omega⟩) x).toReal)) := h2
            _ = ((M : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 1) *
                  discreteKLDiv (fun x ↦ (q x).toReal)
                    (fun x ↦ (PMF.iidPower (M + 1) (q.coordMarginal ⟨0, by omega⟩) x).toReal)) := by
                  ring
  have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hmain := hcleared N hkN p hp hlor
  rw [div_mul_eq_mul_div, le_div_iff₀' hden_pos]
  exact hmain

/-- **Lee–Seo Quadratic KL Contraction** (strongly log-concave form): for $1 \le k \le N$ with
$N \ge 2$ and any exchangeable law $p$ on `Fin N → α` whose occupation generating polynomial is
strongly log-concave,
$D(p_k \Vert \mu^{\otimes k}) \le \frac{k (k - 1)}{N (N - 1)} D(p \Vert \mu^{\otimes N})$. -/
theorem discreteKLDiv_prefixMarginal_le_of_isStronglyLogConcave {N k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ N) (hN : 2 ≤ N) {α : Type*} [Fintype α] {p : PMF (Fin N → α)}
    (hp : p.IsExchangeable) (hslc : p.occupationGenPoly.IsStronglyLogConcave) :
    discreteKLDiv (fun x ↦ (p.prefixMarginal hkN x).toReal)
        (fun x ↦ (PMF.iidPower k (p.coordMarginal ⟨0, by omega⟩) x).toReal) ≤
      ((k : ℝ) * ((k : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) *
        discreteKLDiv (fun x ↦ (p x).toReal)
          (fun x ↦ (PMF.iidPower N (p.coordMarginal ⟨0, by omega⟩) x).toReal) :=
  discreteKLDiv_prefixMarginal_le_of_isLorentzian hk1 hkN hN hp
    (hslc.isLorentzian (PMF.isHomogeneous_occupationGenPoly p))

private lemma klDiv_pmf_toMeasure_eq_ofReal_discreteKLDiv {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {r m : PMF X} (hsub : r.support ⊆ m.support) :
    klDiv r.toMeasure m.toMeasure =
      ENNReal.ofReal (discreteKLDiv (fun x ↦ (r x).toReal) (fun x ↦ (m x).toReal)) := by
  have hac : r.toMeasure ≪ m.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hms ↦ ?_
    rw [r.toMeasure_apply hs]
    rw [m.toMeasure_apply hs, tsum_eq_zero_iff] at hms
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hmx : m x = 0 := by simpa [hxs] using hms x
      have hrx : r x = 0 := by by_contra hne; exact (hsub ((r.mem_support_iff x).2 hne)) hmx
      simp [hxs, hrx]
    · simp [hxs]
  have hfin : klDiv r.toMeasure m.toMeasure ≠ ∞ := klDiv_ne_top hac Integrable.of_finite
  have htoReal : (klDiv r.toMeasure m.toMeasure).toReal =
      discreteKLDiv (fun x ↦ (r x).toReal) (fun x ↦ (m x).toReal) := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), PMF.integral_eq_sum, discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_eq_mul]
    by_cases hrx : r x = 0
    · simp [hrx]
    · have hm_meas : m.toMeasure {x} ≠ 0 := by
        rw [m.toMeasure_apply_singleton x (measurableSet_singleton x)]
        exact hsub ((r.mem_support_iff x).2 hrx)
      rw [Measure.llr_eq_log_real_div_real_singleton _ _ x hm_meas (measure_ne_top _ _),
        measureReal_def, measureReal_def,
        r.toMeasure_apply_singleton x (measurableSet_singleton x),
        m.toMeasure_apply_singleton x (measurableSet_singleton x)]
  rw [← htoReal, ENNReal.ofReal_toReal hfin]

/-- **Measure-Theoretic Quadratic KL Contraction** (Lorentzian form): in `ℝ≥0∞`,
`klDiv (p.prefixMarginal hkN).toMeasure (PMF.iidPower k μ).toMeasure` is bounded by
`ENNReal.ofReal ((k * (k - 1)) / (N * (N - 1)))` times
`klDiv p.toMeasure (PMF.iidPower N μ).toMeasure`. -/
theorem klDiv_toMeasure_prefixMarginal_le_of_isLorentzian {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hN : 2 ≤ N) {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : PMF (Fin N → α)} (hp : p.IsExchangeable) (hlor : p.occupationGenPoly.IsLorentzian N) :
    klDiv (p.prefixMarginal hkN).toMeasure
        (PMF.iidPower k (p.coordMarginal ⟨0, by omega⟩)).toMeasure ≤
      ENNReal.ofReal (((k : ℝ) * ((k : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) *
        klDiv p.toMeasure (PMF.iidPower N (p.coordMarginal ⟨0, by omega⟩)).toMeasure := by
  have hmarg : (p.prefixMarginal hkN).coordMarginal ⟨0, by omega⟩ =
      p.coordMarginal ⟨0, by omega⟩ := by rw [PMF.coordMarginal_prefixMarginal]
  have hsub_k : (p.prefixMarginal hkN).support ⊆
      (PMF.iidPower k (p.coordMarginal ⟨0, by omega⟩)).support :=
    hmarg ▸ (hp.prefixMarginal hkN).support_subset_iidPower (by omega)
  have hsub_N : p.support ⊆ (PMF.iidPower N (p.coordMarginal ⟨0, by omega⟩)).support :=
    hp.support_subset_iidPower (by omega)
  rw [klDiv_pmf_toMeasure_eq_ofReal_discreteKLDiv hsub_k,
    klDiv_pmf_toMeasure_eq_ofReal_discreteKLDiv hsub_N]
  have hcoeff_nn : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_nonneg (by nlinarith) (by nlinarith)
  rw [← ENNReal.ofReal_mul hcoeff_nn]
  exact ENNReal.ofReal_le_ofReal
    (discreteKLDiv_prefixMarginal_le_of_isLorentzian hk1 hkN hN hp hlor)

/-- **Measure-Theoretic Quadratic KL Contraction** (strongly log-concave form): in `ℝ≥0∞`,
`klDiv (p.prefixMarginal hkN).toMeasure (PMF.iidPower k μ).toMeasure` is bounded by
`ENNReal.ofReal ((k * (k - 1)) / (N * (N - 1)))` times
`klDiv p.toMeasure (PMF.iidPower N μ).toMeasure`. -/
theorem klDiv_toMeasure_prefixMarginal_le_of_isStronglyLogConcave {N k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ N) (hN : 2 ≤ N) {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : PMF (Fin N → α)} (hp : p.IsExchangeable)
    (hslc : p.occupationGenPoly.IsStronglyLogConcave) :
    klDiv (p.prefixMarginal hkN).toMeasure
        (PMF.iidPower k (p.coordMarginal ⟨0, by omega⟩)).toMeasure ≤
      ENNReal.ofReal (((k : ℝ) * ((k : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) *
        klDiv p.toMeasure (PMF.iidPower N (p.coordMarginal ⟨0, by omega⟩)).toMeasure :=
  klDiv_toMeasure_prefixMarginal_le_of_isLorentzian hk1 hkN hN hp
    (hslc.isLorentzian (PMF.isHomogeneous_occupationGenPoly p))

end StrengthenedHanAndContraction

end InformationTheory
