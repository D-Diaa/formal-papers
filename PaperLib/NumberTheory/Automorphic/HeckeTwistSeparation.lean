module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible

/-!
# Hecke Character Twist Separation and Self-Twist Subgroups

Let $\pi$ be an automorphic representation of $\mathrm{GL}_n(\mathbb{A}_F)$ unramified outside a
finite set of places $S_0$, with local Satake polynomial
$P(\alpha_v, X) = \prod_{i=0}^{n-1} (1 - \alpha_{v,i} X) \in \mathbb{C}[X]$ at each $v \notin S_0$.
Twisting $\pi$ by an unramified character $\chi$ rescales $\alpha_v \mapsto \chi(v)\,\alpha_v$,
corresponding to $X \mapsto \chi(v) X$. Following H. Jacquet and J. A. Shalika (1981), *On Euler
products and the classification of automorphic forms II*, Amer. J. Math. **103**, 777–815,
D. Ramakrishnan (2000), *Modularity of the Rankin–Selberg $L$-function, and multiplicity one for
$\mathrm{SL}(2)$*, Ann. of Math. **152**, 45–111, and E. Lapid and O. Offen (2007), *Compact
unitary periods*, Compos. Math. **143**, 323–338, this module develops the all-rank ($n \ge 1$)
algebraic, Rankin–Selberg inner-product, and Dirichlet-density theory of self-twist subgroups and
Hecke-character twist separation.

## Main declarations

- `satakePoly`, `twistedSatakePoly`, `contragredientSatake`, `satakePowerTrace`,
  `satakePoly_eq_iff_multiset_eq`, `orderOf_pos_and_dvd_of_twistedSatakePoly_eq`.
- `UnramifiedSatakeFamily`, `CofiniteSatakeEquiv`, `twistSatake`, `selfTwistSubgroup`,
  `pow_eq_one_of_mem_selfTwistSubgroup`, `finite_and_card_selfTwistSubgroup_dvd`.
- `rankinSelbergTrace`, `rankinSelbergTwistSum`, `norm_rankinSelbergTwistSum_eq_iff`,
  `eq_of_cofiniteSatakeEquiv_of_hasDirichletDensity`.
- `dirichletSelfTwistSubgroup`, `idealNormSatakeFamily`, `genericRankTwoFamily`,
  `dihedralRankTwoFamily`, `exists_ne_dirichletChar_cofiniteSatakeEquiv_rank_two`,
  `exists_nontrivial_dirichletChar_eq_one_on_finset`.
-/

@[expose] public section

namespace NumberTheory.Automorphic.HeckeTwistSeparation

open IsDedekindDomain NumberField Polynomial
open scoped NumberField symmDiff

/-! ### Rank-`n` Satake Polynomials, Character Twists, and Cyclic Orbit Divisibility -/

section SatakePolynomials

/-- The unramified rank-`n` Satake polynomial `∏ i : Fin n, (1 - C (α i) * X)` over `ℂ`. -/
noncomputable def satakePoly {n : ℕ} (α : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (1 - C (α i) * X)

/-- The `c`-twisted rank-`n` Satake polynomial `∏ i : Fin n, (1 - C (c * α i) * X)` over `ℂ`. -/
noncomputable def twistedSatakePoly {n : ℕ} (c : ℂ) (α : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (1 - C (c * α i) * X)

/-- The complex-conjugate contragredient Satake parameter tuple `fun i ↦ conj (α i)`. -/
noncomputable def contragredientSatake {n : ℕ} (α : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ starRingEnd ℂ (α i)

/-- The `k`-th Newton power trace `∑ i : Fin n, (α i) ^ k` of a Satake parameter tuple. -/
noncomputable def satakePowerTrace {n : ℕ} (k : ℕ) (α : Fin n → ℂ) : ℂ := ∑ i : Fin n, (α i) ^ k

/-- Twisting `satakePoly` by `c` equals `satakePoly` applied to `c • α`. -/
theorem twistedSatakePoly_eq_satakePoly_smul {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    twistedSatakePoly c α = satakePoly (c • α) := rfl

/-- Polynomial composition law `twistedSatakePoly c α = (satakePoly α).comp (C c * X)`. -/
theorem twistedSatakePoly_eq_comp {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    twistedSatakePoly c α = (satakePoly α).comp (C c * X) := by
  rw [satakePoly, twistedSatakePoly, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, ← mul_assoc, ← map_mul, mul_comm (α i) c]

/-- Twisting a Satake polynomial by `1` is the identity. -/
@[scoped simp] theorem twistedSatakePoly_one {n : ℕ} (α : Fin n → ℂ) :
    twistedSatakePoly 1 α = satakePoly α := by simp [twistedSatakePoly, satakePoly]

/-- Multiplicative associativity of scalar twisting on Satake polynomials. -/
theorem twistedSatakePoly_mul {n : ℕ} (c₁ c₂ : ℂ) (α : Fin n → ℂ) :
    twistedSatakePoly (c₁ * c₂) α = twistedSatakePoly c₁ (c₂ • α) := by
  simp [twistedSatakePoly, mul_assoc]

/-- Every Satake polynomial evaluates to `1` at `X = 0`. -/
@[scoped simp]
theorem satakePoly_eval_zero {n : ℕ} (α : Fin n → ℂ) : (satakePoly α).eval 0 = 1 := by
  simp [satakePoly, Polynomial.eval_prod]

/-- The constant coefficient of `satakePoly α` is `1`. -/
@[scoped simp] theorem satakePoly_coeff_zero {n : ℕ} (α : Fin n → ℂ) : (satakePoly α).coeff 0 = 1 :=
  (Polynomial.coeff_zero_eq_eval_zero _).trans (satakePoly_eval_zero α)

/-- Every Satake polynomial is nonzero in `ℂ[X]`. -/
theorem satakePoly_ne_zero {n : ℕ} (α : Fin n → ℂ) : satakePoly α ≠ 0 := fun h ↦
  one_ne_zero ((satakePoly_coeff_zero α).symm.trans (by rw [h, Polynomial.coeff_zero]))

private lemma natDegree_one_sub_C_mul_X_le (a : ℂ) : (1 - C a * X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le 1 (C a * X)).trans ?_
  simp only [Polynomial.natDegree_one, zero_le, sup_of_le_right]
  exact Polynomial.natDegree_mul_le.trans (by simp)

/-- The degree of a rank-`n` Satake polynomial is at most `n`. -/
theorem satakePoly_natDegree_le {n : ℕ} (α : Fin n → ℂ) : (satakePoly α).natDegree ≤ n :=
  (Polynomial.natDegree_prod_le Finset.univ fun i ↦ 1 - C (α i) * X).trans
    ((Finset.sum_le_sum fun i _ ↦ natDegree_one_sub_C_mul_X_le (α i)).trans (by simp))

private lemma coeff_mul_one_sub_C_mul_X_succ (P : Polynomial ℂ) (a : ℂ) (k : ℕ) :
    (P * (1 - C a * X)).coeff (k + 1) = P.coeff (k + 1) - a * P.coeff k := by
  have hexp : P * (1 - C a * X) = P - C a * (P * X) := by ring
  rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]

/-- The linear coefficient of `satakePoly α` equals `- ∑ i, α i`. -/
theorem satakePoly_coeff_one {n : ℕ} (α : Fin n → ℂ) :
    (satakePoly α).coeff 1 = - ∑ i : Fin n, α i := by
  induction n with
  | zero => simp [satakePoly, Polynomial.coeff_one]
  | succ m ih =>
    rw [satakePoly, Fin.prod_univ_castSucc]
    change ((satakePoly (α ∘ Fin.castSucc)) * (1 - C (α (Fin.last m)) * X)).coeff 1 = _
    rw [coeff_mul_one_sub_C_mul_X_succ _ _ 0, ih (α ∘ Fin.castSucc), satakePoly_coeff_zero,
      mul_one, Fin.sum_univ_castSucc]
    dsimp only [Function.comp_apply]
    ring

/-- Twisting scales the linear trace coefficient of `satakePoly` by `c`. -/
theorem twistedSatakePoly_coeff_one {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    (twistedSatakePoly c α).coeff 1 = c * (satakePoly α).coeff 1 := by
  rw [twistedSatakePoly_eq_satakePoly_smul, satakePoly_coeff_one, satakePoly_coeff_one]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The top degree-`n` coefficient of `satakePoly α` is `(-1) ^ n * ∏ i, α i`. -/
theorem satakePoly_coeff_top {n : ℕ} (α : Fin n → ℂ) :
    (satakePoly α).coeff n = (-1) ^ n * ∏ i : Fin n, α i := by
  induction n with
  | zero => simp [satakePoly]
  | succ m ih =>
    rw [satakePoly, Fin.prod_univ_castSucc]
    change ((satakePoly (α ∘ Fin.castSucc)) * (1 - C (α (Fin.last m)) * X)).coeff (m + 1) = _
    rw [coeff_mul_one_sub_C_mul_X_succ _ _ m, Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (satakePoly_natDegree_le (α ∘ Fin.castSucc))),
      ih (α ∘ Fin.castSucc), Fin.prod_univ_castSucc, pow_succ]
    dsimp only [Function.comp_apply]
    ring

/-- Twisting scales the degree-`n` determinant coefficient of `satakePoly` by `c ^ n`. -/
theorem twistedSatakePoly_coeff_top {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    (twistedSatakePoly c α).coeff n = c ^ n * (satakePoly α).coeff n := by
  rw [twistedSatakePoly_eq_satakePoly_smul, satakePoly_coeff_top, satakePoly_coeff_top]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

/-- When all Satake parameters are nonzero, `satakePoly α` has exact degree `n`. -/
theorem satakePoly_natDegree_eq {n : ℕ} {α : Fin n → ℂ} (hα : ∀ i : Fin n, α i ≠ 0) :
    (satakePoly α).natDegree = n := by
  refine le_antisymm (satakePoly_natDegree_le α) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [satakePoly_coeff_top]
  exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα i)

/-- Forming `satakePoly` commutes with complex conjugation of coefficients and parameters. -/
theorem satakePoly_contragredientSatake {n : ℕ} (α : Fin n → ℂ) :
    satakePoly (contragredientSatake α) = Polynomial.map (starRingEnd ℂ) (satakePoly α) := by
  rw [satakePoly, satakePoly, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [contragredientSatake]

/-- Twisting and contragredient conjugation commute on Satake polynomials. -/
theorem twistedSatakePoly_contragredientSatake {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    twistedSatakePoly (starRingEnd ℂ c) (contragredientSatake α) =
      Polynomial.map (starRingEnd ℂ) (twistedSatakePoly c α) := by
  have hsmul : (starRingEnd ℂ c) • contragredientSatake α = contragredientSatake (c • α) :=
    funext fun i ↦ by simp [contragredientSatake]
  rw [twistedSatakePoly_eq_satakePoly_smul, hsmul, satakePoly_contragredientSatake,
    ← twistedSatakePoly_eq_satakePoly_smul]

/-- Twisting scales the `k`-th Newton power trace by `c ^ k`. -/
theorem satakePowerTrace_smul {n : ℕ} (k : ℕ) (c : ℂ) (α : Fin n → ℂ) :
    satakePowerTrace k (c • α) = c ^ k * satakePowerTrace k α := by
  rw [satakePowerTrace, satakePowerTrace, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_pow]

private noncomputable def multisetSatakePoly (s : Multiset ℂ) : Polynomial ℂ :=
  (s.map fun a ↦ 1 - C a * X).prod

private noncomputable def multisetMonicPoly (s : Multiset ℂ) : Polynomial ℂ :=
  (s.map fun a ↦ X - C a).prod

private lemma multisetSatakePoly_natDegree_le (s : Multiset ℂ) :
    (multisetSatakePoly s).natDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetSatakePoly]
  | cons a s ih =>
    rw [multisetSatakePoly, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      ← multisetSatakePoly]
    have h1 : (1 - C a * X).natDegree ≤ 1 := natDegree_one_sub_C_mul_X_le a
    have hm : ((1 - C a * X) * multisetSatakePoly s).natDegree ≤
        (1 - C a * X).natDegree + (multisetSatakePoly s).natDegree := Polynomial.natDegree_mul_le
    omega

private lemma multisetMonicPoly_coeff_eq_multisetSatakePoly (s : Multiset ℂ) :
    ∀ k ≤ s.card, (multisetMonicPoly s).coeff (s.card - k) = (multisetSatakePoly s).coeff k := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [multisetMonicPoly, multisetSatakePoly]
  | cons a s ih =>
    intro k hk
    rw [Multiset.card_cons] at hk ⊢
    rw [multisetMonicPoly, Multiset.map_cons, Multiset.prod_cons, ← multisetMonicPoly,
      multisetSatakePoly, Multiset.map_cons, Multiset.prod_cons, ← multisetSatakePoly]
    have hQ : (X - C a) * multisetMonicPoly s =
        X * multisetMonicPoly s - C a * multisetMonicPoly s := sub_mul X (C a) _
    have hP : (1 - C a * X) * multisetSatakePoly s =
        multisetSatakePoly s - C a * (X * multisetSatakePoly s) := by ring
    cases k with
    | zero =>
      have hdegQ : (multisetMonicPoly s).natDegree < s.card + 1 := by
        rw [multisetMonicPoly, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
        exact Nat.lt_succ_self s.card
      have ih0 := ih 0 (Nat.zero_le s.card)
      rw [Nat.sub_zero] at ih0
      rw [Nat.sub_zero, hQ, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hdegQ, mul_zero, sub_zero, ih0, hP,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero,
        sub_zero]
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub]
      by_cases hj : j = s.card
      · subst hj
        have ihs := ih s.card le_rfl
        rw [Nat.sub_self] at ihs
        have hdegP := Nat.lt_succ_of_le (multisetSatakePoly_natDegree_le s)
        rw [Nat.sub_self, hQ, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_C_mul, zero_sub, ihs, hP, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdegP, zero_sub]
      · have hjlt : j < s.card := by omega
        have hsub : s.card - j = (s.card - (j + 1)) + 1 := by omega
        rw [hsub, hQ, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
          ← hsub, ih (j + 1) hjlt, ih j (le_of_lt hjlt), hP, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]

/-- Two rank-`n` Satake polynomials coincide if and only if their parameter multisets coincide. -/
theorem satakePoly_eq_iff_multiset_eq {n : ℕ} {α β : Fin n → ℂ} :
    satakePoly α = satakePoly β ↔
      Multiset.map α Finset.univ.val = Multiset.map β Finset.univ.val := by
  let s := Multiset.map α Finset.univ.val
  let t := Multiset.map β Finset.univ.val
  have hsP : satakePoly α = multisetSatakePoly s := by
    simp [satakePoly, Finset.prod_eq_multiset_prod, multisetSatakePoly, s, Function.comp_def]
  have htP : satakePoly β = multisetSatakePoly t := by
    simp [satakePoly, Finset.prod_eq_multiset_prod, multisetSatakePoly, t, Function.comp_def]
  rw [hsP, htP]
  refine ⟨fun hEq ↦ ?_, fun hst ↦ congrArg multisetSatakePoly hst⟩
  have hcard : s.card = t.card := by simp [s, t]
  have hQeq : multisetMonicPoly s = multisetMonicPoly t := by
    ext m
    by_cases hm : m ≤ s.card
    · have hm' : m ≤ t.card := hcard ▸ hm
      have hms := multisetMonicPoly_coeff_eq_multisetSatakePoly s (s.card - m) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hm] at hms
      have hmt := multisetMonicPoly_coeff_eq_multisetSatakePoly t (t.card - m) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hm'] at hmt
      rw [hms, hmt, hcard, hEq]
    · have hgt_s : (multisetMonicPoly s).natDegree < m :=
        (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card _).trans_lt (Nat.lt_of_not_ge hm)
      have hgt_t : (multisetMonicPoly t).natDegree < m :=
        (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card _).trans_lt
          (hcard ▸ Nat.lt_of_not_ge hm)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt_s,
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt_t]
  simpa only [multisetMonicPoly, Polynomial.roots_multiset_prod_X_sub_C] using
    congrArg Polynomial.roots hQeq

/-- A `c`-twist preserves `satakePoly α` iff multiplication by `c` fixes the parameter multiset. -/
theorem twistedSatakePoly_eq_iff_multiset_map_eq {n : ℕ} {c : ℂ} {α : Fin n → ℂ} :
    twistedSatakePoly c α = satakePoly α ↔
      Multiset.map (c * ·) (Multiset.map α Finset.univ.val) = Multiset.map α Finset.univ.val := by
  rw [twistedSatakePoly_eq_satakePoly_smul, satakePoly_eq_iff_multiset_eq, Multiset.map_map]
  rfl

/-- Equality of rank-`n` Satake polynomials implies equality of all `k`-th Newton power traces. -/
theorem satakePowerTrace_eq_of_satakePoly_eq {n : ℕ} {α β : Fin n → ℂ}
    (h : satakePoly α = satakePoly β) (k : ℕ) : satakePowerTrace k α = satakePowerTrace k β := by
  simpa [satakePowerTrace, Finset.sum_eq_multiset_sum, Function.comp_def] using
    congrArg (fun m : Multiset ℂ ↦ (m.map (· ^ k)).sum) (satakePoly_eq_iff_multiset_eq.mp h)

/-- If `twistedSatakePoly c α = satakePoly α` and `satakePowerTrace k α ≠ 0`, then `c ^ k = 1`. -/
theorem pow_eq_one_of_twistedSatakePoly_eq_of_satakePowerTrace_ne_zero {n k : ℕ} {c : ℂ}
    {α : Fin n → ℂ} (hpoly : twistedSatakePoly c α = satakePoly α)
    (htr : satakePowerTrace k α ≠ 0) : c ^ k = 1 := by
  have heq : satakePowerTrace k (c • α) = satakePowerTrace k α :=
    satakePowerTrace_eq_of_satakePoly_eq hpoly k
  rw [satakePowerTrace_smul] at heq
  exact mul_right_cancel₀ htr (heq.trans (one_mul (satakePowerTrace k α)).symm)

/-- Nonvanishing trace `∑ i, α i ≠ 0` and self-twist equality force `c = 1`. -/
theorem eq_one_of_twistedSatakePoly_eq_of_sum_ne_zero {n : ℕ} {c : ℂ} {α : Fin n → ℂ}
    (hpoly : twistedSatakePoly c α = satakePoly α) (hsum : ∑ i : Fin n, α i ≠ 0) : c = 1 := by
  have htr : satakePowerTrace 1 α ≠ 0 := by simpa [satakePowerTrace] using hsum
  simpa using pow_eq_one_of_twistedSatakePoly_eq_of_satakePowerTrace_ne_zero hpoly htr

/-- Nonvanishing Satake parameters and `twistedSatakePoly c α = satakePoly α` force `c ^ n = 1`. -/
theorem pow_eq_one_of_twistedSatakePoly_eq {n : ℕ} {c : ℂ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) (hpoly : twistedSatakePoly c α = satakePoly α) : c ^ n = 1 := by
  have hcoeff := congrArg (fun P : Polynomial ℂ ↦ P.coeff n) hpoly
  rw [twistedSatakePoly_coeff_top] at hcoeff
  have htop : (satakePoly α).coeff n ≠ 0 := by
    rw [satakePoly_coeff_top]
    exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα i)
  exact mul_right_cancel₀ htop (hcoeff.trans (one_mul ((satakePoly α).coeff n)).symm)

/-- Free cyclic orbit decomposition: if `c : ℂ` has positive finite multiplicative order and fixes
a finite multiset `s` of nonzero complex numbers under `a ↦ c * a`, then `orderOf c ∣ s.card`. -/
theorem orderOf_dvd_card_of_multiset_map_mul_eq {c : ℂ} {s : Multiset ℂ}
    (hs0 : ∀ a ∈ s, a ≠ 0) (hc_pos : 0 < orderOf c) (hmap : Multiset.map (c * ·) s = s) :
    orderOf c ∣ s.card := by
  classical
  have hmain : ∀ M : ℕ, ∀ t : Multiset ℂ, t.card = M →
      (∀ a ∈ t, a ≠ 0) → Multiset.map (c * ·) t = t → orderOf c ∣ M := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro t ht_card ht0 ht_map
      by_cases ht_empty : t = 0
      · subst ht_empty
        simp only [Multiset.card_zero] at ht_card
        exact ht_card ▸ dvd_zero (orderOf c)
      · obtain ⟨a, ha_mem⟩ := Multiset.exists_mem_of_ne_zero ht_empty
        have ha0 : a ≠ 0 := ht0 a ha_mem
        have hc0 : c ≠ 0 := by
          intro hcz
          rw [hcz, orderOf_zero] at hc_pos
          exact lt_irrefl 0 hc_pos
        let m := orderOf c
        let O : Finset ℂ := (Finset.range m).image (fun j ↦ c ^ j * a)
        have hinj : Set.InjOn (fun j : ℕ ↦ c ^ j * a) (Finset.range m) := fun i hi j hj hij ↦
          pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
            (mul_right_cancel₀ ha0 hij)
        have hO_card : O.card = m :=
          (Finset.card_image_of_injOn hinj).trans (Finset.card_range m)
        have hpow_mem : ∀ j : ℕ, c ^ j * a ∈ t := fun j ↦ by
          induction j with
          | zero => simpa using ha_mem
          | succ j ihj =>
            rw [pow_succ', mul_assoc, ← ht_map]
            exact Multiset.mem_map_of_mem (c * ·) ihj
        have hO_le : O.val ≤ t := by
          rw [Multiset.le_iff_subset O.nodup]
          rintro x hx
          rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨j, _, rfl⟩
          exact hpow_mem j
        have hmul_inj : Function.Injective (c * · : ℂ → ℂ) := mul_right_injective₀ hc0
        have hO_sub : O.image (c * ·) ⊆ O := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hxO, rfl⟩
          rcases Finset.mem_image.mp hxO with ⟨j, hj_r, rfl⟩
          have hj_lt : j < m := Finset.mem_range.mp hj_r
          by_cases hjm : j + 1 < m
          · refine Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hjm, ?_⟩
            rw [pow_succ', mul_assoc]
          · have hjeq : j + 1 = orderOf c := by omega
            refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hc_pos, ?_⟩
            rw [pow_zero, one_mul, ← mul_assoc, ← pow_succ', hjeq, pow_orderOf_eq_one, one_mul]
        have hO_map : Multiset.map (c * ·) O.val = O.val := by
          have hval := congrArg Finset.val (Finset.eq_of_subset_of_card_le hO_sub
            (le_of_eq (Finset.card_image_of_injective O hmul_inj).symm))
          rwa [Finset.image_val_of_injOn hmul_inj.injOn] at hval
        let t' := t - O.val
        have ht_decomp : O.val + t' = t := add_tsub_cancel_of_le hO_le
        have ht'_card : t'.card + m = M := by
          have hc_eq := congrArg Multiset.card ht_decomp
          rw [Multiset.card_add, ht_card] at hc_eq
          change O.card + t'.card = M at hc_eq
          omega
        have ht'0 : ∀ x ∈ t', x ≠ 0 :=
          fun x hx ↦ ht0 x (Multiset.mem_of_le (Multiset.sub_le_self t O.val) hx)
        have ht'_map : Multiset.map (c * ·) t' = t' := add_left_cancel (a := O.val)
          (by rw [← hO_map, ← Multiset.map_add, ht_decomp, ht_map, ← ht_decomp, hO_map])
        have hdvd_sum : m ∣ t'.card + m :=
          dvd_add (ih t'.card (by omega) t' rfl ht'0 ht'_map) (dvd_refl m)
        rwa [ht'_card] at hdvd_sum
  exact hmain s.card s rfl hs0 hmap

/-- In positive rank `n ≥ 1`, any scalar `c` preserving `satakePoly α` on nonzero parameters has
positive finite multiplicative order dividing `n`. -/
theorem orderOf_pos_and_dvd_of_twistedSatakePoly_eq {n : ℕ} {c : ℂ} {α : Fin n → ℂ}
    (hn : 0 < n) (hα : ∀ i : Fin n, α i ≠ 0) (hpoly : twistedSatakePoly c α = satakePoly α) :
    0 < orderOf c ∧ orderOf c ∣ n := by
  have hc_pos : 0 < orderOf c := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, pow_eq_one_of_twistedSatakePoly_eq hα hpoly⟩)
  have hs0 : ∀ a ∈ Multiset.map α Finset.univ.val, a ≠ 0 := by
    intro a ha
    rcases Multiset.mem_map.mp ha with ⟨i, _, rfl⟩
    exact hα i
  have hdvd := orderOf_dvd_card_of_multiset_map_mul_eq hs0 hc_pos
    (twistedSatakePoly_eq_iff_multiset_map_eq.mp hpoly)
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hdvd
  exact ⟨hc_pos, hdvd⟩

end SatakePolynomials

/-! ### Cofinite Satake Equivalence and the Self-Twist Subgroup -/

section SelfTwistSubgroup

/-- An unramified rank-`n` Satake parameter family on `V`, carrying finite ramified locus `ramified`
and dual-torus parameter tuples `torusParams : V → Fin n → ℂˣ`. -/
structure UnramifiedSatakeFamily (V : Type*) (n : ℕ) where
  /-- Finite set of ramified places. -/
  ramified : Finset V
  /-- Local dual-torus Satake parameter tuples indexed by places `v : V`. -/
  torusParams : V → Fin n → ℂˣ

/-- Complex Satake parameter tuples `v ↦ i ↦ (π.torusParams v i : ℂ)` of `π`. -/
def UnramifiedSatakeFamily.params {V : Type*} {n : ℕ} (π : UnramifiedSatakeFamily V n) (v : V)
    (i : Fin n) : ℂ :=
  (π.torusParams v i : ℂ)

/-- Nonvanishing of all local Satake parameters of `π`. -/
theorem UnramifiedSatakeFamily.params_ne_zero {V : Type*} {n : ℕ} (π : UnramifiedSatakeFamily V n)
    (v : V) (i : Fin n) : π.params v i ≠ 0 :=
  Units.ne_zero (π.torusParams v i)

/-- Cofinite Satake equivalence relative to `S₀`: agreement of `satakePoly` outside `S ⊇ S₀`. -/
def CofiniteSatakeEquiv {V : Type*} {n : ℕ} (S₀ : Finset V) (α β : V → Fin n → ℂ) : Prop :=
  ∃ S : Finset V, S₀ ⊆ S ∧ ∀ v ∉ S, satakePoly (α v) = satakePoly (β v)

/-- Character twist `(χ ⋆ α) v i = χ (frob v) * α v i` along `frob : V → G`. -/
def twistSatake {V G : Type*} {n : ℕ} [Monoid G] (frob : V → G) (χ : G →* ℂˣ)
    (α : V → Fin n → ℂ) : V → Fin n → ℂ := fun v i ↦ ((χ (frob v) : ℂˣ) : ℂ) * α v i

/-- Twisting by `1` acts as the identity on parameter families. -/
@[scoped simp] theorem twistSatake_one {V G : Type*} {n : ℕ} [Monoid G] (frob : V → G)
    (α : V → Fin n → ℂ) : twistSatake frob 1 α = α :=
  funext fun _ ↦ funext fun _ ↦ by simp [twistSatake]

/-- Multiplicative associativity `(χ₁ * χ₂) ⋆ α = χ₁ ⋆ (χ₂ ⋆ α)`. -/
theorem twistSatake_mul {V G : Type*} {n : ℕ} [Monoid G] (frob : V → G) (χ₁ χ₂ : G →* ℂˣ)
    (α : V → Fin n → ℂ) :
    twistSatake frob (χ₁ * χ₂) α = twistSatake frob χ₁ (twistSatake frob χ₂ α) :=
  funext fun _ ↦ funext fun _ ↦ by simp [twistSatake, mul_assoc]

/-- Reflexivity of `CofiniteSatakeEquiv`. -/
theorem CofiniteSatakeEquiv.refl {V : Type*} {n : ℕ} (S₀ : Finset V) (α : V → Fin n → ℂ) :
    CofiniteSatakeEquiv S₀ α α := ⟨S₀, Finset.Subset.refl S₀, fun _ _ ↦ rfl⟩

/-- Symmetry of `CofiniteSatakeEquiv`. -/
theorem CofiniteSatakeEquiv.symm {V : Type*} {n : ℕ} {S₀ : Finset V} {α β : V → Fin n → ℂ}
    (h : CofiniteSatakeEquiv S₀ α β) : CofiniteSatakeEquiv S₀ β α :=
  let ⟨S, hS₀, hS⟩ := h
  ⟨S, hS₀, fun v hv ↦ (hS v hv).symm⟩

/-- `CofiniteSatakeEquiv S₀ α β` is equivalent to agreement in `Filter.cofinite`. -/
theorem cofiniteSatakeEquiv_iff_eventually_cofinite {V : Type*} {n : ℕ} (S₀ : Finset V)
    (α β : V → Fin n → ℂ) :
    CofiniteSatakeEquiv S₀ α β ↔ ∀ᶠ v in Filter.cofinite, satakePoly (α v) = satakePoly (β v) := by
  classical
  rw [Filter.eventually_cofinite]
  refine ⟨fun ⟨S, _, hS⟩ ↦ S.finite_toSet.subset fun v hv ↦ by_contra fun hnS ↦ hv (hS v hnS),
    fun hfin ↦ ⟨S₀ ∪ hfin.toFinset, Finset.subset_union_left, fun v hv ↦ ?_⟩⟩
  by_contra hne
  exact hv (Finset.mem_union_right S₀ (hfin.mem_toFinset.mpr hne))

/-- Transitivity of `CofiniteSatakeEquiv`. -/
theorem CofiniteSatakeEquiv.trans {V : Type*} {n : ℕ} {S₀ : Finset V} {α β γ : V → Fin n → ℂ}
    (h₁ : CofiniteSatakeEquiv S₀ α β) (h₂ : CofiniteSatakeEquiv S₀ β γ) :
    CofiniteSatakeEquiv S₀ α γ := by
  rw [cofiniteSatakeEquiv_iff_eventually_cofinite] at h₁ h₂ ⊢
  exact h₁.mp (h₂.mono fun _ hβγ hαβ ↦ hαβ.trans hβγ)

/-- `CofiniteSatakeEquiv S₀` is an equivalence relation on `V → Fin n → ℂ`. -/
theorem equivalence_cofiniteSatakeEquiv {V : Type*} {n : ℕ} (S₀ : Finset V) :
    Equivalence (CofiniteSatakeEquiv (V := V) (n := n) S₀) :=
  ⟨CofiniteSatakeEquiv.refl S₀, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private lemma satakePoly_twistSatake_apply {V G : Type*} {n : ℕ} [Monoid G] (frob : V → G)
    (χ : G →* ℂˣ) (α : V → Fin n → ℂ) (v : V) :
    satakePoly (twistSatake frob χ α v) =
      (satakePoly (α v)).comp (C ((χ (frob v) : ℂˣ) : ℂ) * X) :=
  twistedSatakePoly_eq_comp ((χ (frob v) : ℂˣ) : ℂ) (α v)

/-- Twisting by `χ : G →* ℂˣ` preserves and reflects `CofiniteSatakeEquiv`. -/
theorem cofiniteSatakeEquiv_twistSatake_congr {V G : Type*} {n : ℕ} [Monoid G] (frob : V → G)
    (S₀ : Finset V) (χ : G →* ℂˣ) (α β : V → Fin n → ℂ) :
    CofiniteSatakeEquiv S₀ α β ↔
      CofiniteSatakeEquiv S₀ (twistSatake frob χ α) (twistSatake frob χ β) := by
  rw [cofiniteSatakeEquiv_iff_eventually_cofinite, cofiniteSatakeEquiv_iff_eventually_cofinite]
  refine ⟨fun h ↦ h.mono fun v hv ↦ by
      rw [satakePoly_twistSatake_apply, satakePoly_twistSatake_apply, hv],
    fun h ↦ h.mono fun v hv ↦ ?_⟩
  have hcomp := congrArg (fun P : Polynomial ℂ ↦ P.comp (C ((χ⁻¹ (frob v) : ℂˣ) : ℂ) * X)) hv
  have hinv : χ⁻¹ * χ = 1 := MonoidHom.ext fun g ↦ inv_mul_cancel (χ g)
  rwa [← satakePoly_twistSatake_apply, ← satakePoly_twistSatake_apply, ← twistSatake_mul,
    ← twistSatake_mul, hinv, twistSatake_one, twistSatake_one] at hcomp

/-- The self-twist subgroup `{χ : G →* ℂˣ | CofiniteSatakeEquiv S₀ (twistSatake frob χ α) α}`. -/
def selfTwistSubgroup {V G : Type*} {n : ℕ} [Monoid G] (frob : V → G) (S₀ : Finset V)
    (α : V → Fin n → ℂ) : Subgroup (G →* ℂˣ) :=
  ⟨⟨⟨{χ : G →* ℂˣ | CofiniteSatakeEquiv S₀ (twistSatake frob χ α) α},
    fun {χ₁ χ₂} h₁ h₂ ↦ by
      simpa [twistSatake_mul] using
        ((cofiniteSatakeEquiv_twistSatake_congr frob S₀ χ₁ _ α).mp h₂).trans h₁⟩,
    by simpa [twistSatake_one] using CofiniteSatakeEquiv.refl S₀ α⟩,
    fun {χ} h ↦ by
      have hc := (cofiniteSatakeEquiv_twistSatake_congr frob S₀ χ⁻¹ (twistSatake frob χ α) α).mp h
      have hinv : χ⁻¹ * χ = 1 := MonoidHom.ext fun g ↦ inv_mul_cancel (χ g)
      rw [← twistSatake_mul, hinv, twistSatake_one] at hc
      exact hc.symm⟩

/-- Membership in `selfTwistSubgroup` is cofinite Satake equivalence of `χ ⋆ α` and `α`. -/
@[scoped simp] theorem mem_selfTwistSubgroup_iff {V G : Type*} {n : ℕ} [Monoid G] {frob : V → G}
    {S₀ : Finset V} {α : V → Fin n → ℂ} {χ : G →* ℂˣ} :
    χ ∈ selfTwistSubgroup frob S₀ α ↔ CofiniteSatakeEquiv S₀ (twistSatake frob χ α) α := Iff.rfl

/-- The nonvanishing-trace place support `{v : V | ∑ i : Fin n, α v i ≠ 0}` of `α`. -/
def traceSupport {V : Type*} {n : ℕ} (α : V → Fin n → ℂ) : Set V :=
  {v : V | ∑ i : Fin n, α v i ≠ 0}

/-- Membership in `traceSupport α` holds iff `∑ i, α v i ≠ 0`. -/
@[scoped simp] theorem mem_traceSupport_iff {V : Type*} {n : ℕ} {α : V → Fin n → ℂ} {v : V} :
    v ∈ traceSupport α ↔ ∑ i : Fin n, α v i ≠ 0 := Iff.rfl

/-- Coset separation criterion: `χ₁ ⋆ α ≃_{S₀} χ₂ ⋆ α` iff `χ₁⁻¹ * χ₂ ∈ selfTwistSubgroup`. -/
theorem cofiniteSatakeEquiv_twistSatake_iff {V G : Type*} {n : ℕ} [Monoid G] (frob : V → G)
    (S₀ : Finset V) (α : V → Fin n → ℂ) (χ₁ χ₂ : G →* ℂˣ) :
    CofiniteSatakeEquiv S₀ (twistSatake frob χ₁ α) (twistSatake frob χ₂ α) ↔
      χ₁⁻¹ * χ₂ ∈ selfTwistSubgroup frob S₀ α := by
  have hinv : χ₁⁻¹ * χ₁ = 1 := MonoidHom.ext fun g ↦ inv_mul_cancel (χ₁ g)
  rw [mem_selfTwistSubgroup_iff,
    cofiniteSatakeEquiv_twistSatake_congr frob S₀ χ₁⁻¹ (twistSatake frob χ₁ α)
      (twistSatake frob χ₂ α),
    ← twistSatake_mul, ← twistSatake_mul, hinv, twistSatake_one]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Quotient-group formulation of twist separation modulo `selfTwistSubgroup`. -/
theorem cofiniteSatakeEquiv_twistSatake_iff_quotient_eq {V G : Type*} {n : ℕ} [Monoid G]
    (frob : V → G) (S₀ : Finset V) (α : V → Fin n → ℂ) (χ₁ χ₂ : G →* ℂˣ) :
    CofiniteSatakeEquiv S₀ (twistSatake frob χ₁ α) (twistSatake frob χ₂ α) ↔
      (QuotientGroup.mk χ₁ : (G →* ℂˣ) ⧸ selfTwistSubgroup frob S₀ α) = QuotientGroup.mk χ₂ := by
  rw [cofiniteSatakeEquiv_twistSatake_iff, QuotientGroup.eq]

/-- Pointwise exponent-`n` torsion: under infinite Frobenius fibers, `(χ g) ^ n = 1`. -/
theorem apply_pow_eq_one_of_mem_selfTwistSubgroup {V G : Type*} {n : ℕ} [Monoid G]
    {frob : V → G} (π : UnramifiedSatakeFamily V n) (hfrob : ∀ g : G, {v : V | frob v = g}.Infinite)
    {χ : G →* ℂˣ} (hχ : χ ∈ selfTwistSubgroup frob π.ramified π.params) (g : G) :
    (χ g) ^ n = 1 := by
  rcases hχ with ⟨S, _, hS⟩
  obtain ⟨v, hfg, hvS⟩ := (hfrob g).exists_notMem_finset S
  have hpoly : twistedSatakePoly ((χ g : ℂˣ) : ℂ) (π.params v) = satakePoly (π.params v) :=
    hfg ▸ hS v hvS
  exact Units.ext (by simpa using pow_eq_one_of_twistedSatakePoly_eq (π.params_ne_zero v) hpoly)

/-- Exponent-`n` torsion theorem: under infinite Frobenius fibers, `χ ^ n = 1`. -/
theorem pow_eq_one_of_mem_selfTwistSubgroup {V G : Type*} {n : ℕ} [Monoid G]
    {frob : V → G} (π : UnramifiedSatakeFamily V n) (hfrob : ∀ g : G, {v : V | frob v = g}.Infinite)
    {χ : G →* ℂˣ} (hχ : χ ∈ selfTwistSubgroup frob π.ramified π.params) : χ ^ n = 1 :=
  MonoidHom.ext fun g ↦ by simp [apply_pow_eq_one_of_mem_selfTwistSubgroup π hfrob hχ g]

/-- In positive rank `n ≥ 1`, under infinite Frobenius fibers, `orderOf (χ g : ℂ) ∣ n`. -/
theorem orderOf_apply_dvd_of_mem_selfTwistSubgroup {V G : Type*} {n : ℕ} [Monoid G]
    {frob : V → G} (π : UnramifiedSatakeFamily V n) (hn : 0 < n)
    (hfrob : ∀ g : G, {v : V | frob v = g}.Infinite)
    {χ : G →* ℂˣ} (hχ : χ ∈ selfTwistSubgroup frob π.ramified π.params) (g : G) :
    orderOf ((χ g : ℂˣ) : ℂ) ∣ n := by
  rcases hχ with ⟨S, _, hS⟩
  obtain ⟨v, hfg, hvS⟩ := (hfrob g).exists_notMem_finset S
  exact (orderOf_pos_and_dvd_of_twistedSatakePoly_eq hn (π.params_ne_zero v) (hfg ▸ hS v hvS)).2

/-- Every `χ ∈ selfTwistSubgroup` under infinite Frobenius fibers satisfies `orderOf χ ∣ n`. -/
theorem orderOf_dvd_of_mem_selfTwistSubgroup {V G : Type*} {n : ℕ} [Monoid G]
    {frob : V → G} (π : UnramifiedSatakeFamily V n) (hfrob : ∀ g : G, {v : V | frob v = g}.Infinite)
    {χ : G →* ℂˣ} (hχ : χ ∈ selfTwistSubgroup frob π.ramified π.params) : orderOf χ ∣ n :=
  orderOf_dvd_of_pow_eq_one (pow_eq_one_of_mem_selfTwistSubgroup π hfrob hχ)

/-- The group exponent of `selfTwistSubgroup` divides the rank `n`. -/
theorem exponent_selfTwistSubgroup_dvd {V G : Type*} {n : ℕ} [Monoid G]
    {frob : V → G} (π : UnramifiedSatakeFamily V n)
    (hfrob : ∀ g : G, {v : V | frob v = g}.Infinite) :
    Monoid.exponent (selfTwistSubgroup frob π.ramified π.params) ∣ n :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun χ ↦ Subtype.ext
    (by simpa using pow_eq_one_of_mem_selfTwistSubgroup π hfrob χ.prop)

/-- In rank `n = 1`, `selfTwistSubgroup` is trivial under infinite Frobenius fibers. -/
theorem selfTwistSubgroup_eq_bot_of_rank_one {V G : Type*} [Monoid G]
    {frob : V → G} (π : UnramifiedSatakeFamily V 1)
    (hfrob : ∀ g : G, {v : V | frob v = g}.Infinite) :
    selfTwistSubgroup frob π.ramified π.params = ⊥ :=
  eq_bot_iff.mpr fun χ hχ ↦ Subgroup.mem_bot.mpr
    ((pow_one χ).symm.trans (pow_eq_one_of_mem_selfTwistSubgroup π hfrob hχ))

private lemma hasEnoughRootsOfUnity_complex_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    HasEnoughRootsOfUnity ℂ m := by
  have hm_nz : NeZero m := ⟨hm⟩
  exact ⟨⟨_, Complex.isPrimitiveRoot_exp m hm⟩, rootsOfUnity.isCyclic ℂ m⟩

private lemma card_dual_eq_fintype_card (G : Type*) [CommGroup G] [Fintype G] :
    Finite (G →* ℂˣ) ∧ Nat.card (G →* ℂˣ) = Fintype.card G := by
  have hexp_pos : 0 < Monoid.exponent G :=
    Monoid.exponent_pos_of_exists (Fintype.card G) Fintype.card_pos (fun _ ↦ pow_card_eq_one)
  have hroots := hasEnoughRootsOfUnity_complex_of_ne_zero hexp_pos.ne'
  exact ⟨by infer_instance,
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ).trans Nat.card_eq_fintype_card⟩

/-- When `G` is a finite commutative group, `selfTwistSubgroup frob S₀ α` is finite and its
cardinality divides `Fintype.card G`. -/
theorem finite_and_card_selfTwistSubgroup_dvd {V G : Type*} {n : ℕ} [CommGroup G] [Fintype G]
    (frob : V → G) (S₀ : Finset V) (α : V → Fin n → ℂ) :
    (selfTwistSubgroup frob S₀ α : Set (G →* ℂˣ)).Finite ∧
      Nat.card (selfTwistSubgroup frob S₀ α) ∣ Fintype.card G := by
  obtain ⟨hfin, hcard_dual⟩ := card_dual_eq_fintype_card G
  exact ⟨Set.toFinite _, hcard_dual ▸ Subgroup.card_subgroup_dvd_card _⟩

/-- If `G` is a finite commutative group whose order is coprime to `n`, and Frobenius fibers are
infinite, then `selfTwistSubgroup` is trivial. -/
theorem selfTwistSubgroup_eq_bot_of_coprime_card {V G : Type*} {n : ℕ} [CommGroup G] [Fintype G]
    {frob : V → G} (π : UnramifiedSatakeFamily V n)
    (hfrob : ∀ g : G, {v : V | frob v = g}.Infinite) (hcop : Nat.Coprime (Fintype.card G) n) :
    selfTwistSubgroup frob π.ramified π.params = ⊥ := by
  obtain ⟨hfin, hcard_dual⟩ := card_dual_eq_fintype_card G
  refine eq_bot_iff.mpr fun χ hχ ↦ Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp ?_)
  exact Nat.eq_one_of_dvd_coprimes hcop (hcard_dual ▸ orderOf_dvd_natCard χ)
    (orderOf_dvd_of_mem_selfTwistSubgroup π hfrob hχ)

end SelfTwistSubgroup

/-! ### Rankin–Selberg Inner-Product Saturation and Dirichlet-Density Twist Separation -/

section RankinSelberg

/-- Local unramified Rankin–Selberg trace coefficient `∑ i, ∑ j, α i * conj (β j)`. -/
noncomputable def rankinSelbergTrace {n : ℕ} (α β : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, α i * starRingEnd ℂ (β j)

/-- Weighted finite-place Rankin–Selberg twist sum over `T : Finset V`. -/
noncomputable def rankinSelbergTwistSum {V : Type*} {n : ℕ} (T : Finset V) (w : V → ℝ)
    (α β : V → Fin n → ℂ) : ℂ :=
  ∑ v ∈ T, (w v : ℂ) * rankinSelbergTrace (α v) (β v)

/-- Factorization `rankinSelbergTrace α β = (∑ i, α i) * conj (∑ j, β j)`. -/
theorem rankinSelbergTrace_eq_sum_mul_conj {n : ℕ} (α β : Fin n → ℂ) :
    rankinSelbergTrace α β = (∑ i : Fin n, α i) * starRingEnd ℂ (∑ j : Fin n, β j) := by
  rw [rankinSelbergTrace, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Self-Rankin–Selberg trace equals the squared norm `‖∑ i, α i‖ ^ 2`. -/
theorem rankinSelbergTrace_self {n : ℕ} (α : Fin n → ℂ) :
    rankinSelbergTrace α α = ((‖∑ i : Fin n, α i‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankinSelbergTrace_eq_sum_mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Nonnegativity of the real part of `rankinSelbergTrace α α`. -/
theorem rankinSelbergTrace_self_re_nonneg {n : ℕ} (α : Fin n → ℂ) :
    0 ≤ (rankinSelbergTrace α α).re := by
  rw [rankinSelbergTrace_self, Complex.ofReal_re]
  exact sq_nonneg _

/-- Left twist scaling `rankinSelbergTrace (c • α) α = c * ‖∑ i, α i‖ ^ 2`. -/
theorem rankinSelbergTrace_smul_left_self {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    rankinSelbergTrace (c • α) α = c * ((‖∑ i : Fin n, α i‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankinSelbergTrace_eq_sum_mul_conj]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_assoc]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Bilinear twist scaling of `rankinSelbergTrace` under `(c₁ • α, c₂ • α)`. -/
theorem rankinSelbergTrace_smul_smul {n : ℕ} (c₁ c₂ : ℂ) (α : Fin n → ℂ) :
    rankinSelbergTrace (c₁ • α) (c₂ • α) =
      (c₁ * starRingEnd ℂ c₂) * rankinSelbergTrace α α := by
  rw [rankinSelbergTrace_eq_sum_mul_conj, rankinSelbergTrace_eq_sum_mul_conj]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, map_mul]
  ring

/-- Norm bound on `rankinSelbergTrace (c₁ • α) (c₂ • α)` for unitary scalars `‖c₁‖ = ‖c₂‖ = 1`. -/
theorem norm_rankinSelbergTrace_le {n : ℕ} {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (α : Fin n → ℂ) :
    ‖rankinSelbergTrace (c₁ • α) (c₂ • α)‖ ≤ (rankinSelbergTrace α α).re := by
  rw [rankinSelbergTrace_smul_smul, rankinSelbergTrace_self, norm_mul, norm_mul,
    Complex.norm_conj, hc₁, hc₂, mul_one, one_mul, Complex.ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

/-- Real-part Cauchy–Schwarz bound for unitary twists of `rankinSelbergTrace`. -/
theorem re_rankinSelbergTrace_le {n : ℕ} {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (α : Fin n → ℂ) :
    (rankinSelbergTrace (c₁ • α) (c₂ • α)).re ≤ (rankinSelbergTrace α α).re :=
  (Complex.re_le_norm _).trans (norm_rankinSelbergTrace_le hc₁ hc₂ α)

private lemma eq_of_unit_mul_conj_re_eq_one {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (hre : (c₁ * starRingEnd ℂ c₂).re = 1) : c₁ = c₂ := by
  let u := c₁ * starRingEnd ℂ c₂
  have hu_norm : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, hc₁, hc₂, mul_one, one_pow]
  have him0 : u.im = 0 := by
    have hsq : u.re * u.re + u.im * u.im = 1 := by simpa [Complex.normSq_apply] using hu_norm
    have him2 : u.im ^ 2 = 0 := by
      change u.re = 1 at hre
      nlinarith
    exact sq_eq_zero_iff.mp him2
  have hu1 : c₁ * starRingEnd ℂ c₂ = 1 := Complex.ext hre him0
  have hc₂_conj : c₂ * starRingEnd ℂ c₂ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc₂, one_pow, Complex.ofReal_one]
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hc₂_conj) (hu1.trans hc₂_conj.symm)

/-- Local Cauchy–Schwarz saturation: at a place with `∑ i, α i ≠ 0`, two unitary scalars saturate
`re (rankinSelbergTrace (c₁ • α) (c₂ • α)) = re (rankinSelbergTrace α α)` iff `c₁ = c₂`. -/
theorem re_rankinSelbergTrace_eq_iff {n : ℕ} {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    {α : Fin n → ℂ} (hsum : ∑ i : Fin n, α i ≠ 0) :
    (rankinSelbergTrace (c₁ • α) (c₂ • α)).re = (rankinSelbergTrace α α).re ↔ c₁ = c₂ := by
  have hmul_re : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r ↦ by
    simp [Complex.mul_re]
  rw [rankinSelbergTrace_smul_smul, rankinSelbergTrace_self, hmul_re, Complex.ofReal_re]
  have hpos : 0 < ‖∑ i : Fin n, α i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum)
  refine ⟨fun hEq ↦ eq_of_unit_mul_conj_re_eq_one hc₁ hc₂
    (mul_right_cancel₀ hpos.ne' (hEq.trans (one_mul _).symm)), fun hEq ↦ ?_⟩
  subst hEq
  have hc₁_conj : c₁ * starRingEnd ℂ c₁ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc₁, one_pow, Complex.ofReal_one]
  rw [hc₁_conj, Complex.one_re, one_mul]

/-- Every complex character of a finite group takes values on the complex unit circle. -/
theorem norm_apply_eq_one_of_finite {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    ‖((χ g : ℂˣ) : ℂ)‖ = 1 := by
  cases nonempty_fintype G
  have hu : (χ g) ^ Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  have hpow : (((χ g : ℂˣ) : ℂ)) ^ Fintype.card G = 1 := congrArg Units.val hu
  have hnorm_pow : ‖((χ g : ℂˣ) : ℂ)‖ ^ Fintype.card G = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm_pow

/-- Global Cauchy–Schwarz bound on weighted finite-place Rankin–Selberg twist sums. -/
theorem norm_rankinSelbergTwistSum_le {V G : Type*} {n : ℕ} [Monoid G] (frob : V → G)
    {T : Finset V} {w : V → ℝ} (hw : ∀ v ∈ T, 0 ≤ w v) {χ₁ χ₂ : G →* ℂˣ}
    (hχ₁ : ∀ g : G, ‖((χ₁ g : ℂˣ) : ℂ)‖ = 1) (hχ₂ : ∀ g : G, ‖((χ₂ g : ℂˣ) : ℂ)‖ = 1)
    (α : V → Fin n → ℂ) :
    ‖rankinSelbergTwistSum T w (twistSatake frob χ₁ α) (twistSatake frob χ₂ α)‖ ≤
      (rankinSelbergTwistSum T w α α).re := by
  rw [rankinSelbergTwistSum, rankinSelbergTwistSum, Complex.re_sum]
  refine (norm_sum_le T _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
  rw [norm_mul, Complex.norm_of_nonneg (hw v hv)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left
    (norm_rankinSelbergTrace_le (hχ₁ (frob v)) (hχ₂ (frob v)) (α v)) (hw v hv)

/-- Strict Cauchy–Schwarz saturation on weighted Rankin–Selberg sums: if `w > 0` on `T` and `T`
contains an identity-Frobenius place in `traceSupport α`, norm equality holds iff `χ₁` and `χ₂`
agree at `frob v` on every `v ∈ T ∩ traceSupport α`. -/
theorem norm_rankinSelbergTwistSum_eq_iff {V G : Type*} {n : ℕ} [Monoid G] (frob : V → G)
    {T : Finset V} {w : V → ℝ} (hw : ∀ v ∈ T, 0 < w v) {χ₁ χ₂ : G →* ℂˣ}
    (hχ₁ : ∀ g : G, ‖((χ₁ g : ℂˣ) : ℂ)‖ = 1) (hχ₂ : ∀ g : G, ‖((χ₂ g : ℂˣ) : ℂ)‖ = 1)
    (α : V → Fin n → ℂ) (hv₀ : ∃ v₀ ∈ T, frob v₀ = 1 ∧ v₀ ∈ traceSupport α) :
    ‖rankinSelbergTwistSum T w (twistSatake frob χ₁ α) (twistSatake frob χ₂ α)‖ =
        (rankinSelbergTwistSum T w α α).re ↔
      ∀ v ∈ T, v ∈ traceSupport α → χ₁ (frob v) = χ₂ (frob v) := by
  classical
  let a : V → ℝ := fun v ↦ w v * ‖∑ i : Fin n, α v i‖ ^ 2
  let u : V → ℂ := fun v ↦ ((χ₁ (frob v) : ℂˣ) : ℂ) * starRingEnd ℂ ((χ₂ (frob v) : ℂˣ) : ℂ)
  have hu_norm : ∀ v : V, ‖u v‖ = 1 := fun v ↦ by simp [u, hχ₁ (frob v), hχ₂ (frob v)]
  have ha_nonneg : ∀ v ∈ T, 0 ≤ a v := fun v hv ↦ mul_nonneg (hw v hv).le (sq_nonneg _)
  have hZ_eq : rankinSelbergTwistSum T w (twistSatake frob χ₁ α) (twistSatake frob χ₂ α) =
      ∑ v ∈ T, (a v : ℂ) * u v := Finset.sum_congr rfl fun v _ ↦ by
    change (w v : ℂ) * rankinSelbergTrace ((((χ₁ (frob v) : ℂˣ) : ℂ)) • α v)
        ((((χ₂ (frob v) : ℂˣ) : ℂ)) • α v) = (a v : ℂ) * u v
    rw [rankinSelbergTrace_smul_smul, rankinSelbergTrace_self]
    simp [a, u]
    ring
  have hA_eq : (rankinSelbergTwistSum T w α α).re = ∑ v ∈ T, a v := by
    rw [rankinSelbergTwistSum, Complex.re_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [rankinSelbergTrace_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hZ_eq, hA_eq]
  refine ⟨fun hEq v hvT hv_tr ↦ ?_, fun hAgree ↦ ?_⟩
  · rcases hv₀ with ⟨v₀, hv₀T, hf₀, hv₀_tr⟩
    have hu₀ : u v₀ = 1 := by simp [u, hf₀]
    have ha₀_pos : 0 < a v₀ := mul_pos (hw v₀ hv₀T) (sq_pos_of_pos (norm_pos_iff.mpr hv₀_tr))
    let Z' : ℂ := ∑ x ∈ T.erase v₀, (a x : ℂ) * u x
    let A' : ℝ := ∑ x ∈ T.erase v₀, a x
    have hZ_split : (∑ x ∈ T, (a x : ℂ) * u x) = (a v₀ : ℂ) + Z' := by
      rw [← Finset.add_sum_erase T _ hv₀T, hu₀, mul_one]
    have hA_split : (∑ x ∈ T, a x) = a v₀ + A' := (Finset.add_sum_erase T a hv₀T).symm
    have hZ'_norm : ‖Z'‖ ≤ A' := (norm_sum_le (T.erase v₀) _).trans_eq <|
      Finset.sum_congr rfl fun x hx ↦ by
        rw [norm_mul, hu_norm x, mul_one,
          Complex.norm_of_nonneg (ha_nonneg x (Finset.mem_of_mem_erase hx))]
    have hsq_eq : ‖(a v₀ : ℂ) + Z'‖ ^ 2 = (a v₀ + A') ^ 2 := by rw [← hZ_split, ← hA_split, hEq]
    have hnorm_expand : ‖(a v₀ : ℂ) + Z'‖ ^ 2 = a v₀ ^ 2 + 2 * a v₀ * Z'.re + ‖Z'‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    have hZ'_sq : ‖Z'‖ ^ 2 ≤ A' ^ 2 := pow_le_pow_left₀ (norm_nonneg Z') hZ'_norm 2
    have hA'_le_re : A' ≤ Z'.re := by nlinarith [hsq_eq, hnorm_expand, hZ'_sq, ha₀_pos]
    have hre_sum : ∑ x ∈ T, a x * (1 - (u x).re) ≤ 0 := by
      have hreZ' : Z'.re = ∑ x ∈ T.erase v₀, a x * (u x).re := by
        simp [Z', Complex.re_sum, Complex.mul_re]
      have hterm0 : a v₀ * (1 - (u v₀).re) = 0 := by simp [hu₀]
      rw [← Finset.add_sum_erase T _ hv₀T, hterm0, zero_add]
      have hsub : ∑ x ∈ T.erase v₀, a x * (1 - (u x).re) = A' - Z'.re := by
        rw [hreZ', ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      linarith
    have hterm_nonneg : ∀ x ∈ T, 0 ≤ a x * (1 - (u x).re) := fun x hx ↦
      mul_nonneg (ha_nonneg x hx) (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hu_norm x)))
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp
      (le_antisymm hre_sum (Finset.sum_nonneg hterm_nonneg))
    have hav_pos : 0 < a v := mul_pos (hw v hvT) (sq_pos_of_pos (norm_pos_iff.mpr hv_tr))
    have hre_one : (u v).re = 1 := by
      have h1 : 1 - (u v).re = 0 := (mul_eq_zero.mp (hall_zero v hvT)).resolve_left hav_pos.ne'
      linarith
    exact Units.ext (eq_of_unit_mul_conj_re_eq_one (hχ₁ (frob v)) (hχ₂ (frob v)) hre_one)
  · have hsum_eq : (∑ v ∈ T, (a v : ℂ) * u v) = ((∑ v ∈ T, a v : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v hvT ↦ ?_
      by_cases hv_tr : v ∈ traceSupport α
      · have hceq : u v = 1 := by
          simp only [u, hAgree v hvT hv_tr]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ₂ (frob v), one_pow,
            Complex.ofReal_one]
        rw [hceq, mul_one]
      · simp [a, not_not.mp hv_tr]
    rw [hsum_eq, Complex.norm_of_nonneg (Finset.sum_nonneg ha_nonneg)]

/-- If every Frobenius fiber meets `traceSupport α` infinitely often, `selfTwistSubgroup = ⊥`. -/
theorem selfTwistSubgroup_eq_bot_of_infinite_traceSupport {V G : Type*} {n : ℕ} [Monoid G]
    (frob : V → G) (S₀ : Finset V) (α : V → Fin n → ℂ)
    (htrace : ∀ g : G, {v : V | frob v = g ∧ v ∈ traceSupport α}.Infinite) :
    selfTwistSubgroup frob S₀ α = ⊥ :=
  eq_bot_iff.mpr fun χ ⟨S, _, hS⟩ ↦ Subgroup.mem_bot.mpr <| MonoidHom.ext fun g ↦ by
    obtain ⟨v, ⟨hfg, hv_tr⟩, hvS⟩ := (htrace g).exists_notMem_finset S
    exact Units.ext (eq_one_of_twistedSatakePoly_eq_of_sum_ne_zero (hfg ▸ hS v hvS) hv_tr)

/-- Global twist injectivity under cofinal nonvanishing-trace Frobenius fibers. -/
theorem eq_of_cofiniteSatakeEquiv_twistSatake {V G : Type*} {n : ℕ} [Monoid G]
    {frob : V → G} {S₀ : Finset V} {α : V → Fin n → ℂ}
    (htrace : ∀ g : G, {v : V | frob v = g ∧ v ∈ traceSupport α}.Infinite) {χ₁ χ₂ : G →* ℂˣ}
    (heq : CofiniteSatakeEquiv S₀ (twistSatake frob χ₁ α) (twistSatake frob χ₂ α)) : χ₁ = χ₂ :=
  inv_mul_eq_one.mp <| Subgroup.mem_bot.mp <|
    selfTwistSubgroup_eq_bot_of_infinite_traceSupport frob S₀ α htrace ▸
      (cofiniteSatakeEquiv_twistSatake_iff frob S₀ α χ₁ χ₂).mp heq

/-- Over a number field `F`, intersecting a prime-ideal set of Dirichlet density `δ` with a
density-`1` `traceSupport α` preserves Dirichlet density `δ`. -/
theorem hasDirichletDensity_inter_traceSupport {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {P : Set (HeightOneSpectrum (𝓞 F))} {δ : ℝ} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ}
    (hP : NumberField.Set.HasDirichletDensity P δ)
    (htr : NumberField.Set.HasDirichletDensity (traceSupport α) 1) :
    NumberField.Set.HasDirichletDensity (P ∩ traceSupport α) δ := by
  have hcompl0 : NumberField.Set.HasDirichletDensity (traceSupport α)ᶜ 0 := by simpa using htr.compl
  have hsub : ((P ∩ traceSupport α) ∆ P) ⊆ (traceSupport α)ᶜ := by
    rintro 𝔭 (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact False.elim (h2 h1.1)
    · exact fun hmem ↦ h2 ⟨h1, hmem⟩
  exact (NumberField.Set.hasDirichletDensity_iff_of_symmDiff
    (NumberField.Set.hasDirichletDensity_of_subset_of_subset (Set.empty_subset _) hsub
      NumberField.Set.hasDirichletDensity_empty hcompl0)).mpr hP

/-- Number-field Dirichlet-density self-twist triviality under positive-density Frobenius fibers
and density-`1` trace support. -/
theorem selfTwistSubgroup_eq_bot_of_hasDirichletDensity {F G : Type*} [Field F] [NumberField F]
    [Monoid G] {n : ℕ} (frob : HeightOneSpectrum (𝓞 F) → G)
    (S₀ : Finset (HeightOneSpectrum (𝓞 F))) (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (hfrob : ∀ g : G, ∃ δ > 0,
      NumberField.Set.HasDirichletDensity {𝔭 : HeightOneSpectrum (𝓞 F) | frob 𝔭 = g} δ)
    (htr : NumberField.Set.HasDirichletDensity (traceSupport α) 1) :
    selfTwistSubgroup frob S₀ α = ⊥ := by
  refine selfTwistSubgroup_eq_bot_of_infinite_traceSupport frob S₀ α fun g hfin ↦ ?_
  obtain ⟨δ, hδ_pos, hFg⟩ := hfrob g
  exact hδ_pos.ne ((NumberField.Set.hasDirichletDensity_of_finite hfin).unique
    (hasDirichletDensity_inter_traceSupport hFg htr))

/-- Number-field Dirichlet-density twist separation theorem: positive-density Frobenius fibers
and density-`1` trace support uniquely determine any character twist `χ : G →* ℂˣ`. -/
theorem eq_of_cofiniteSatakeEquiv_of_hasDirichletDensity {F G : Type*} [Field F] [NumberField F]
    [Monoid G] {n : ℕ} {frob : HeightOneSpectrum (𝓞 F) → G}
    {S₀ : Finset (HeightOneSpectrum (𝓞 F))} {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ}
    (hfrob : ∀ g : G, ∃ δ > 0,
      NumberField.Set.HasDirichletDensity {𝔭 : HeightOneSpectrum (𝓞 F) | frob 𝔭 = g} δ)
    (htr : NumberField.Set.HasDirichletDensity (traceSupport α) 1) {χ₁ χ₂ : G →* ℂˣ}
    (heq : CofiniteSatakeEquiv S₀ (twistSatake frob χ₁ α) (twistSatake frob χ₂ α)) : χ₁ = χ₂ :=
  inv_mul_eq_one.mp <| Subgroup.mem_bot.mp <|
    selfTwistSubgroup_eq_bot_of_hasDirichletDensity frob S₀ α hfrob htr ▸
      (cofiniteSatakeEquiv_twistSatake_iff frob S₀ α χ₁ χ₂).mp heq

end RankinSelberg

/-! ### Dirichlet Self-Twist Subgroups Over `ℚ` and Number-Field Norm Families -/

section DirichletAndNumberField

/-- Twist `(χ ⋆_Dir α) p i = χ (p : ZMod N) * α p i` by `χ : DirichletCharacter ℂ N`. -/
def dirichletTwistSatake {N n : ℕ} (χ : DirichletCharacter ℂ N) (α : Nat.Primes → Fin n → ℂ) :
    Nat.Primes → Fin n → ℂ := fun p i ↦ χ (p.val : ZMod N) * α p i

/-- The Dirichlet self-twist subgroup `{χ : DirichletCharacter ℂ N | (χ ⋆_Dir α) ≃_{S₀} α}`. -/
noncomputable def dirichletSelfTwistSubgroup {N n : ℕ} [NeZero N] (S₀ : Finset Nat.Primes)
    (α : Nat.Primes → Fin n → ℂ) : Subgroup (DirichletCharacter ℂ N) :=
  ⟨⟨⟨{χ : DirichletCharacter ℂ N | CofiniteSatakeEquiv S₀ (dirichletTwistSatake χ α) α},
    fun {χ₁ χ₂} h₁ h₂ ↦ by
      have h₁' := (cofiniteSatakeEquiv_iff_eventually_cofinite S₀ _ _).mp h₁
      have h₂' := (cofiniteSatakeEquiv_iff_eventually_cofinite S₀ _ _).mp h₂
      refine (cofiniteSatakeEquiv_iff_eventually_cofinite S₀ _ _).mpr ((h₁'.and h₂').mono ?_)
      rintro p ⟨hp₁, hp₂⟩
      have hmul : dirichletTwistSatake (χ₁ * χ₂) α p =
          (χ₁ (p.val : ZMod N)) • dirichletTwistSatake χ₂ α p :=
        funext fun _ ↦ by simp [dirichletTwistSatake, mul_assoc]
      rw [hmul, ← twistedSatakePoly_eq_satakePoly_smul, twistedSatakePoly_eq_comp, hp₂,
        ← twistedSatakePoly_eq_comp]
      exact hp₁⟩,
    (cofiniteSatakeEquiv_iff_eventually_cofinite S₀ _ _).mpr <|
      Filter.eventually_cofinite.mpr <|
        ((Set.finite_Iic N).preimage Subtype.val_injective.injOn).subset fun p hp ↦
          Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) <| by_contra fun hndvd ↦ by
            have hu := (ZMod.isUnit_iff_coprime p.val N).mpr (p.prop.coprime_iff_not_dvd.mpr hndvd)
            exact hp (congrArg satakePoly
              (funext fun i ↦ by simp [dirichletTwistSatake, MulChar.one_apply hu]))⟩,
    fun {χ} h ↦ by
      have h' := (cofiniteSatakeEquiv_iff_eventually_cofinite S₀ _ _).mp h
      have huv : ∀ᶠ p : Nat.Primes in Filter.cofinite, IsUnit (p.val : ZMod N) :=
        Filter.eventually_cofinite.mpr <|
          ((Set.finite_Iic N).preimage Subtype.val_injective.injOn).subset fun p hp ↦
            Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) <| by_contra fun hndvd ↦
              hp ((ZMod.isUnit_iff_coprime p.val N).mpr (p.prop.coprime_iff_not_dvd.mpr hndvd))
      refine (cofiniteSatakeEquiv_iff_eventually_cofinite S₀ _ _).mpr ((h'.and huv).mono ?_)
      rintro p ⟨hp, hu⟩
      have hcomp := congrArg (fun P : Polynomial ℂ ↦ P.comp (C (χ⁻¹ (p.val : ZMod N)) * X)) hp
      rw [← twistedSatakePoly_eq_comp, ← twistedSatakePoly_eq_comp] at hcomp
      have hprod : χ⁻¹ (p.val : ZMod N) * χ (p.val : ZMod N) = 1 := by
        rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply hu]
      have hcancel : (χ⁻¹ (p.val : ZMod N)) • dirichletTwistSatake χ α p = α p :=
        funext fun _ ↦ by simp [dirichletTwistSatake, ← mul_assoc, hprod]
      rw [twistedSatakePoly_eq_satakePoly_smul, hcancel] at hcomp
      exact hcomp.symm⟩

/-- Membership in `dirichletSelfTwistSubgroup` is cofinite equivalence of `χ ⋆_Dir α` and `α`. -/
@[scoped simp]
theorem mem_dirichletSelfTwistSubgroup_iff {N n : ℕ} [NeZero N] {S₀ : Finset Nat.Primes}
    {α : Nat.Primes → Fin n → ℂ} {χ : DirichletCharacter ℂ N} :
    χ ∈ dirichletSelfTwistSubgroup S₀ α ↔ CofiniteSatakeEquiv S₀ (dirichletTwistSatake χ α) α :=
  Iff.rfl

/-- Canonical embedding of `ℤ`-valued multiplicative characters into `ℂ`-valued characters. -/
def intToComplexMulChar {R : Type*} [CommMonoid R] (χ : MulChar R ℤ) : MulChar R ℂ where
  toFun a := (χ a : ℂ)
  map_one' := by simp
  map_mul' a b := by simp
  map_nonunit' a ha := by simp [MulChar.map_nonunit χ ha]

/-- Pointwise evaluation of `intToComplexMulChar`. -/
@[scoped simp]
theorem intToComplexMulChar_apply {R : Type*} [CommMonoid R] (χ : MulChar R ℤ) (a : R) :
    intToComplexMulChar χ a = (χ a : ℂ) := rfl

/-- Unramified rank-`n` ideal-norm Satake family `𝔭 ↦ (N(𝔭)^0, …, N(𝔭)^(n-1))` over `F`. -/
noncomputable def idealNormSatakeFamily (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    UnramifiedSatakeFamily (HeightOneSpectrum (𝓞 F)) n where
  ramified := ∅
  torusParams 𝔭 i := Units.mk0 (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℂ) ^ (i : ℕ))
    (pow_ne_zero (i : ℕ) (Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)))

/-- Canonical Artin Frobenius evaluation map `Spec₁(𝓞 F) → Gal(L/F)`. -/
noncomputable def abelianFrobMap (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] (𝔭 : HeightOneSpectrum (𝓞 F)) : L ≃ₐ[F] L := by
  classical
  exact if h : ∃ σ : L ≃ₐ[F] L,
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet F L (ConjClasses.mk σ)
    then Classical.choose h else 1

private lemma eventually_isUnit_zmod (N : ℕ) [NeZero N] :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, IsUnit (p.val : ZMod N) :=
  Filter.eventually_cofinite.mpr <|
    ((Set.finite_Iic N).preimage Subtype.val_injective.injOn).subset fun p hp ↦
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) <| by_contra fun hndvd ↦
        hp ((ZMod.isUnit_iff_coprime p.val N).mpr (p.prop.coprime_iff_not_dvd.mpr hndvd))

/-- Coset separation for Dirichlet character twists modulo `dirichletSelfTwistSubgroup`. -/
theorem cofiniteSatakeEquiv_dirichletTwistSatake_iff {N n : ℕ} [NeZero N] (S₀ : Finset Nat.Primes)
    (α : Nat.Primes → Fin n → ℂ) (χ₁ χ₂ : DirichletCharacter ℂ N) :
    CofiniteSatakeEquiv S₀ (dirichletTwistSatake χ₁ α) (dirichletTwistSatake χ₂ α) ↔
      χ₁⁻¹ * χ₂ ∈ dirichletSelfTwistSubgroup S₀ α := by
  rw [mem_dirichletSelfTwistSubgroup_iff, cofiniteSatakeEquiv_iff_eventually_cofinite,
    cofiniteSatakeEquiv_iff_eventually_cofinite]
  refine ⟨fun h ↦ (h.and (eventually_isUnit_zmod N)).mono fun p ⟨hp, hu⟩ ↦ ?_,
    fun h ↦ (h.and (eventually_isUnit_zmod N)).mono fun p ⟨hp, hu⟩ ↦ ?_⟩
  · have hcomp := congrArg (fun P : Polynomial ℂ ↦ P.comp (C (χ₁⁻¹ (p.val : ZMod N)) * X)) hp
    rw [← twistedSatakePoly_eq_comp, ← twistedSatakePoly_eq_comp] at hcomp
    have hprod : χ₁⁻¹ (p.val : ZMod N) * χ₁ (p.val : ZMod N) = 1 := by
      rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply hu]
    have hl : (χ₁⁻¹ (p.val : ZMod N)) • dirichletTwistSatake χ₁ α p = α p :=
      funext fun _ ↦ by simp [dirichletTwistSatake, ← mul_assoc, hprod]
    have hr : (χ₁⁻¹ (p.val : ZMod N)) • dirichletTwistSatake χ₂ α p =
        dirichletTwistSatake (χ₁⁻¹ * χ₂) α p :=
      funext fun _ ↦ by simp [dirichletTwistSatake, mul_assoc]
    rw [twistedSatakePoly_eq_satakePoly_smul, twistedSatakePoly_eq_satakePoly_smul, hl, hr] at hcomp
    exact hcomp.symm
  · have hcomp := congrArg (fun P : Polynomial ℂ ↦ P.comp (C (χ₁ (p.val : ZMod N)) * X)) hp
    rw [← twistedSatakePoly_eq_comp, ← twistedSatakePoly_eq_comp] at hcomp
    have hprod : χ₁ (p.val : ZMod N) * (χ₁⁻¹ (p.val : ZMod N) * χ₂ (p.val : ZMod N)) =
        χ₂ (p.val : ZMod N) := by
      rw [← mul_assoc, mul_comm (χ₁ (p.val : ZMod N)), ← MulChar.mul_apply, MulChar.inv_mul,
        MulChar.one_apply hu, one_mul]
    have hl : (χ₁ (p.val : ZMod N)) • dirichletTwistSatake (χ₁⁻¹ * χ₂) α p =
        dirichletTwistSatake χ₂ α p :=
      funext fun _ ↦ by simp [dirichletTwistSatake, ← mul_assoc, hprod]
    rw [twistedSatakePoly_eq_satakePoly_smul, twistedSatakePoly_eq_satakePoly_smul, hl] at hcomp
    exact hcomp.symm

private lemma infinite_primes_eq_unit_mod {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    {p : Nat.Primes | (p.val : ZMod N) = (u : ZMod N)}.Infinite := by
  have hinf := (Nat.infinite_setOfPred_prime_and_eq_mod u.isUnit).to_subtype
  exact Set.infinite_coe_iff.mp <| Infinite.of_injective
    (fun x : {p : ℕ | p.Prime ∧ (p : ZMod N) = (u : ZMod N)} ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩)
    fun _ _ hxy ↦ Subtype.ext (congrArg (fun z ↦ z.1.val) hxy)

/-- Every Dirichlet self-twist of an unramified rank-`n` Satake family satisfies `χ ^ n = 1`. -/
theorem pow_eq_one_of_mem_dirichletSelfTwistSubgroup {N n : ℕ} [NeZero N]
    (π : UnramifiedSatakeFamily Nat.Primes n) {χ : DirichletCharacter ℂ N}
    (hχ : χ ∈ dirichletSelfTwistSubgroup π.ramified π.params) : χ ^ n = 1 := by
  rcases hχ with ⟨S, _, hS⟩
  ext u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  obtain ⟨p, hp_mod, hpS⟩ := (infinite_primes_eq_unit_mod u).exists_notMem_finset S
  exact pow_eq_one_of_twistedSatakePoly_eq (π.params_ne_zero p) (hp_mod ▸ hS p hpS)

/-- The cardinality of `dirichletSelfTwistSubgroup S₀ α` divides `N.totient`. -/
theorem card_dirichletSelfTwistSubgroup_dvd_totient {N n : ℕ} [NeZero N] (S₀ : Finset Nat.Primes)
    (α : Nat.Primes → Fin n → ℂ) :
    Nat.card (dirichletSelfTwistSubgroup (N := N) S₀ α) ∣ N.totient := by
  have hexp_pos : 0 < Monoid.exponent (ZMod N)ˣ :=
    Monoid.exponent_pos_of_exists (Fintype.card (ZMod N)ˣ) Fintype.card_pos
      (fun _ ↦ pow_card_eq_one)
  have hroots : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod N)ˣ) :=
    hasEnoughRootsOfUnity_complex_of_ne_zero hexp_pos.ne'
  rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N]
  exact Subgroup.card_subgroup_dvd_card (dirichletSelfTwistSubgroup (N := N) S₀ α)

/-- Nonvanishing Satake trace outside `S₀` forces `dirichletSelfTwistSubgroup S₀ α = ⊥`. -/
theorem dirichletSelfTwistSubgroup_eq_bot_of_traceSupport {N n : ℕ} [NeZero N]
    (S₀ : Finset Nat.Primes) (α : Nat.Primes → Fin n → ℂ)
    (htr : ∀ p ∉ S₀, p ∈ traceSupport α) :
    dirichletSelfTwistSubgroup (N := N) S₀ α = ⊥ := by
  refine eq_bot_iff.mpr fun χ ⟨S, hS₀, hS⟩ ↦ Subgroup.mem_bot.mpr ?_
  ext u
  rw [MulChar.one_apply_coe]
  obtain ⟨p, hp_mod, hpS⟩ := (infinite_primes_eq_unit_mod u).exists_notMem_finset S
  exact eq_one_of_twistedSatakePoly_eq_of_sum_ne_zero (hp_mod ▸ hS p hpS)
    (htr p fun hr ↦ hpS (hS₀ hr))

/-- Full Dirichlet-character twist separation under nonvanishing trace outside `S₀`. -/
theorem eq_of_cofiniteSatakeEquiv_dirichletTwistSatake {N n : ℕ} [NeZero N]
    {S₀ : Finset Nat.Primes} {α : Nat.Primes → Fin n → ℂ}
    (htr : ∀ p ∉ S₀, p ∈ traceSupport α) {χ₁ χ₂ : DirichletCharacter ℂ N}
    (heq : CofiniteSatakeEquiv S₀ (dirichletTwistSatake χ₁ α) (dirichletTwistSatake χ₂ α)) :
    χ₁ = χ₂ :=
  inv_mul_eq_one.mp <| Subgroup.mem_bot.mp <|
    dirichletSelfTwistSubgroup_eq_bot_of_traceSupport (N := N) S₀ α htr ▸
      (cofiniteSatakeEquiv_dirichletTwistSatake_iff S₀ α χ₁ χ₂).mp heq

/-- In positive rank `n ≥ 1`, `idealNormSatakeFamily F n` has full trace support `Set.univ`. -/
theorem traceSupport_idealNormSatakeFamily_eq_univ {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (hn : 0 < n) : traceSupport (idealNormSatakeFamily F n).params = Set.univ := by
  ext 𝔭
  simp only [mem_traceSupport_iff, Set.mem_univ, iff_true]
  have hpos_sum : 0 < ∑ i : Fin n, ((Ideal.absNorm 𝔭.asIdeal : ℝ)) ^ (i : ℕ) := by
    have hnorm_pos : 0 < (Ideal.absNorm 𝔭.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot))
    have h0 : (0 : ℝ) < ((Ideal.absNorm 𝔭.asIdeal : ℝ)) ^ ((⟨0, hn⟩ : Fin n) : ℕ) := by simp
    exact h0.trans_le (Finset.single_le_sum
      (f := fun i : Fin n ↦ ((Ideal.absNorm 𝔭.asIdeal : ℝ)) ^ (i : ℕ))
      (fun i _ ↦ pow_nonneg hnorm_pos.le (i : ℕ)) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  intro hzero
  have hre := congrArg Complex.re hzero
  simp only [idealNormSatakeFamily, UnramifiedSatakeFamily.params, Units.val_mk0, Complex.re_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre
  exact hpos_sum.ne' hre

/-- In positive rank `n ≥ 1`, `traceSupport (idealNormSatakeFamily F n).params` has density `1`. -/
theorem hasDirichletDensity_traceSupport_idealNormSatakeFamily {F : Type*} [Field F]
    [NumberField F] {n : ℕ} (hn : 0 < n) :
    NumberField.Set.HasDirichletDensity (traceSupport (idealNormSatakeFamily F n).params) 1 := by
  rw [traceSupport_idealNormSatakeFamily_eq_univ hn]
  exact NumberField.Set.hasDirichletDensity_univ

/-- For any finite abelian Galois extension `L / F` of number fields and `n ≥ 1`, the self-twist
subgroup of `idealNormSatakeFamily F n` along `abelianFrobMap F L` is trivial. -/
theorem selfTwistSubgroup_idealNormSatakeFamily_abelianGalois_eq_bot (F L : Type*) [Field F]
    [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (hab : ∀ σ τ : L ≃ₐ[F] L, σ * τ = τ * σ) {n : ℕ} (hn : 0 < n) :
    selfTwistSubgroup (abelianFrobMap F L) (idealNormSatakeFamily F n).ramified
      (idealNormSatakeFamily F n).params = ⊥ := by
  refine selfTwistSubgroup_eq_bot_of_infinite_traceSupport (abelianFrobMap F L)
    (idealNormSatakeFamily F n).ramified (idealNormSatakeFamily F n).params fun σ ↦ ?_
  rw [traceSupport_idealNormSatakeFamily_eq_univ hn]
  refine (NumberField.Chebotarev.infinite_frobeniusPrimeSet F L (ConjClasses.mk σ)).mono ?_
  intro 𝔭 h𝔭
  refine ⟨?_, trivial⟩
  rw [abelianFrobMap]
  split_ifs with hex
  · have hconj_eq : ConjClasses.mk (Classical.choose hex) = ConjClasses.mk σ := by
      by_contra hne
      exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne)
        (Classical.choose_spec hex) h𝔭
    rcases ConjClasses.mk_eq_mk_iff_isConj.mp hconj_eq with ⟨g, hg⟩
    exact mul_right_cancel ((hab (Classical.choose hex) (g : L ≃ₐ[F] L)).trans hg)
  · exact False.elim (hex ⟨σ, h𝔭⟩)

end DirichletAndNumberField

/-! ### Rank-`2` Non-CM vs. Dihedral Self-Twist Families and Sharpness Counterexamples -/

section ProducersAndSharpness

/-- The rational prime `2 : Nat.Primes`. -/
def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The complex quadratic Dirichlet character modulo `4` attached to `ℚ(i) / ℚ`. -/
def complexChiFour : DirichletCharacter ℂ 4 := intToComplexMulChar ZMod.χ₄

/-- The even complex quadratic Dirichlet character modulo `8` attached to `ℚ(√2) / ℚ`. -/
def complexChiEight : DirichletCharacter ℂ 8 := intToComplexMulChar ZMod.χ₈

/-- Concrete rank-`2` non-CM Satake family `p ↦ ![p, 1]` with ramified locus `{2}`. -/
noncomputable def genericRankTwoFamily : UnramifiedSatakeFamily Nat.Primes 2 where
  ramified := {primeTwo}
  torusParams p := ![Units.mk0 (p.val : ℂ) (Nat.cast_ne_zero.mpr p.prop.ne_zero), 1]

/-- Concrete rank-`2` dihedral/CM Satake family `p ↦ ![p, 1]` on split primes `p ≡ 1 (mod 4)` and
`p ↦ ![p, -p]` on primes `p ≢ 1 (mod 4)`, with ramified locus `{2}`. -/
noncomputable def dihedralRankTwoFamily : UnramifiedSatakeFamily Nat.Primes 2 where
  ramified := {primeTwo}
  torusParams p :=
    let up : ℂˣ := Units.mk0 (p.val : ℂ) (Nat.cast_ne_zero.mpr p.prop.ne_zero)
    if (p.val : ZMod 4) = 1 then ![up, 1] else ![up, -up]

/-- `complexChiFour` is a nontrivial Dirichlet character modulo `4`. -/
theorem complexChiFour_ne_one : complexChiFour ≠ 1 := fun h ↦ by
  have hval := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ 3) h
  have h1 : (1 : DirichletCharacter ℂ 4) 3 = 1 :=
    MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
  have hz : ZMod.χ₄ 3 = -1 := by decide
  change (ZMod.χ₄ 3 : ℂ) = (1 : DirichletCharacter ℂ 4) 3 at hval
  rw [hz, Int.cast_neg, Int.cast_one, h1] at hval
  exact (by norm_num : (-1 : ℂ) ≠ 1) hval

/-- `complexChiFour` satisfies `complexChiFour ^ 2 = 1`. -/
theorem complexChiFour_sq : complexChiFour ^ 2 = 1 := by
  ext u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  change (ZMod.χ₄ (u : ZMod 4) : ℂ) ^ 2 = 1
  have hsq : ZMod.χ₄ (u : ZMod 4) ^ 2 = 1 := by
    revert u
    decide
  exact mod_cast hsq

private lemma prime_add_one_ne_zero (p : Nat.Primes) : (p.val : ℂ) + 1 ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  have hp_pos : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  linarith

/-- For every modulus `N ≥ 1`, `genericRankTwoFamily` has trivial Dirichlet self-twist subgroup. -/
theorem dirichletSelfTwistSubgroup_genericRankTwoFamily {N : ℕ} [NeZero N] :
    dirichletSelfTwistSubgroup (N := N) genericRankTwoFamily.ramified
      genericRankTwoFamily.params = ⊥ :=
  dirichletSelfTwistSubgroup_eq_bot_of_traceSupport _ _ fun p _ ↦ by
    simpa [mem_traceSupport_iff, Fin.sum_univ_two, genericRankTwoFamily,
      UnramifiedSatakeFamily.params] using prime_add_one_ne_zero p

/-- For every `N ≥ 1`, `dirichletSelfTwistSubgroup` of `genericRankTwoFamily` has size `1`. -/
theorem card_dirichletSelfTwistSubgroup_genericRankTwoFamily {N : ℕ} [NeZero N] :
    Nat.card (dirichletSelfTwistSubgroup (N := N) genericRankTwoFamily.ramified
      genericRankTwoFamily.params) = 1 :=
  dirichletSelfTwistSubgroup_genericRankTwoFamily (N := N) ▸ Subgroup.card_bot

/-- `complexChiFour` does not preserve `genericRankTwoFamily` up to cofinite Satake equivalence. -/
theorem not_cofiniteSatakeEquiv_genericRankTwo_chiFour :
    ¬ CofiniteSatakeEquiv genericRankTwoFamily.ramified
        (dirichletTwistSatake complexChiFour genericRankTwoFamily.params)
        genericRankTwoFamily.params := fun h ↦
  complexChiFour_ne_one <| Subgroup.mem_bot.mp <|
    dirichletSelfTwistSubgroup_genericRankTwoFamily (N := 4) ▸ h

private lemma satakePoly_dihedralRankTwo_chiFour_of_ne_two {p : Nat.Primes} (hp : p ≠ primeTwo) :
    satakePoly (dirichletTwistSatake complexChiFour dihedralRankTwoFamily.params p) =
      satakePoly (dihedralRankTwoFamily.params p) := by
  have hp2 : p.val ≠ 2 := fun h2 ↦ hp (Subtype.ext h2)
  have hodd : p.val % 2 = 1 := (Nat.Prime.eq_two_or_odd p.prop).resolve_left hp2
  by_cases hmod1 : p.val % 4 = 1
  · have hchi1 : complexChiFour (p.val : ZMod 4) = 1 := by
      change (ZMod.χ₄ (p.val : ℕ) : ℂ) = 1
      rw [ZMod.χ₄_nat_one_mod_four hmod1, Int.cast_one]
    exact congrArg satakePoly (funext fun _ ↦ by simp [dirichletTwistSatake, hchi1])
  · have hmod3 : p.val % 4 = 3 := by omega
    have hz_ne1 : (p.val : ZMod 4) ≠ 1 := by
      rw [← ZMod.natCast_mod p.val 4, hmod3]
      decide
    have hchi_neg1 : complexChiFour (p.val : ZMod 4) = -1 := by
      change (ZMod.χ₄ (p.val : ℕ) : ℂ) = -1
      rw [ZMod.χ₄_nat_mod_four, hmod3, Nat.cast_ofNat, (by decide : ZMod.χ₄ 3 = -1)]
      norm_num
    simp only [satakePoly, Fin.prod_univ_two, dirichletTwistSatake, dihedralRankTwoFamily,
      UnramifiedSatakeFamily.params, hz_ne1, ↓reduceIte, hchi_neg1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Units.val_neg, Units.val_mk0]
    simp only [neg_one_mul, neg_neg, map_neg]
    ring

/-- `complexChiFour` is a genuine nontrivial cofinite self-twist of `dihedralRankTwoFamily`. -/
theorem cofiniteSatakeEquiv_dihedralRankTwo_chiFour :
    CofiniteSatakeEquiv dihedralRankTwoFamily.ramified
      (dirichletTwistSatake complexChiFour dihedralRankTwoFamily.params)
      dihedralRankTwoFamily.params :=
  ⟨{primeTwo}, Finset.Subset.refl _, fun _ hp ↦
    satakePoly_dihedralRankTwo_chiFour_of_ne_two (Finset.notMem_singleton.mp hp)⟩

/-- At modulus `4`, `dirichletSelfTwistSubgroup` of `dihedralRankTwoFamily` has cardinality `2`. -/
theorem card_dirichletSelfTwistSubgroup_dihedralRankTwo_mod_four :
    Nat.card (dirichletSelfTwistSubgroup (N := 4) dihedralRankTwoFamily.ramified
      dihedralRankTwoFamily.params) = 2 := by
  let H := dirichletSelfTwistSubgroup (N := 4) dihedralRankTwoFamily.ramified
    dihedralRankTwoFamily.params
  have htot : (4 : ℕ).totient = 2 := by decide
  have hdvd : Nat.card H ∣ 2 := htot ▸ card_dirichletSelfTwistSubgroup_dvd_totient (N := 4)
    dihedralRankTwoFamily.ramified dihedralRankTwoFamily.params
  have hnt : Nontrivial H := ⟨⟨1, H.one_mem⟩, ⟨complexChiFour,
    cofiniteSatakeEquiv_dihedralRankTwo_chiFour⟩,
    fun h ↦ complexChiFour_ne_one (congrArg Subtype.val h).symm⟩
  exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) Finite.one_lt_card

/-- At modulus `8` (`φ(8) = 4`), `dirichletSelfTwistSubgroup` of `dihedralRankTwoFamily` is a
strictly proper nontrivial subgroup of exact cardinality `2`. -/
theorem proper_nontrivial_dirichletSelfTwistSubgroup_dihedralRankTwo_mod_eight :
    ⊥ < dirichletSelfTwistSubgroup (N := 8) dihedralRankTwoFamily.ramified
        dihedralRankTwoFamily.params ∧
      dirichletSelfTwistSubgroup (N := 8) dihedralRankTwoFamily.ramified
        dihedralRankTwoFamily.params < ⊤ ∧
      Nat.card (dirichletSelfTwistSubgroup (N := 8) dihedralRankTwoFamily.ramified
        dihedralRankTwoFamily.params) = 2 := by
  let H := dirichletSelfTwistSubgroup (N := 8) dihedralRankTwoFamily.ramified
    dihedralRankTwoFamily.params
  have hdvd4 : (4 : ℕ) ∣ 8 := by decide
  let ψ48 : DirichletCharacter ℂ 8 := DirichletCharacter.changeLevel hdvd4 complexChiFour
  have hψ_ne1 : ψ48 ≠ 1 :=
    (DirichletCharacter.changeLevel_eq_one_iff hdvd4).not.mpr complexChiFour_ne_one
  have hψ_mem : ψ48 ∈ H := by
    refine ⟨{primeTwo}, Finset.Subset.refl _, fun p hp ↦ ?_⟩
    have hp_ne : p ≠ primeTwo := Finset.notMem_singleton.mp hp
    have hp2 : p.val ≠ 2 := fun h2 ↦ hp_ne (Subtype.ext h2)
    have hcop8 : IsCoprime (p.val : ℤ) 8 := by
      rw [show (8 : ℤ) = 2 ^ 3 by norm_num]
      refine (Nat.isCoprime_iff_coprime.mpr
        (p.prop.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_)).pow_right
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left p.prop.ne_one)
    have heval : ψ48 (p.val : ZMod 8) = complexChiFour (p.val : ZMod 4) := by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' complexChiFour hdvd4 hcop8
    have htw_eq : dirichletTwistSatake ψ48 dihedralRankTwoFamily.params p =
        dirichletTwistSatake complexChiFour dihedralRankTwoFamily.params p :=
      funext fun _ ↦ by simp [dirichletTwistSatake, heval]
    exact htw_eq.symm ▸ satakePoly_dihedralRankTwo_chiFour_of_ne_two hp_ne
  have hbot_lt : ⊥ < H :=
    bot_lt_iff_ne_bot.mpr fun hbot ↦ hψ_ne1 (Subgroup.mem_bot.mp (hbot ▸ hψ_mem))
  have hnot_mem8 : complexChiEight ∉ H := by
    rintro ⟨S, _, hS⟩
    let u5 : (ZMod 8)ˣ := Units.mkOfMulEqOne 5 5 (by decide)
    obtain ⟨p, hp5, hpS⟩ := (infinite_primes_eq_unit_mod u5).exists_notMem_finset S
    have hp_mod8 : p.val % 8 = 5 := by
      have h5 : (5 : ZMod 8).val = 5 := by decide
      simpa [ZMod.val_natCast, u5, h5] using congrArg ZMod.val hp5
    have hz1 : (p.val : ZMod 4) = 1 := by
      have hp_mod4 : p.val % 4 = 1 := by omega
      rw [← ZMod.natCast_mod p.val 4, hp_mod4, Nat.cast_one]
    have hsum_ne : ∑ i : Fin 2, dihedralRankTwoFamily.params p i ≠ 0 := by
      rw [Fin.sum_univ_two]
      simpa [dihedralRankTwoFamily, UnramifiedSatakeFamily.params, hz1] using
        prime_add_one_ne_zero p
    have hpoly : twistedSatakePoly (complexChiEight (5 : ZMod 8))
        (dihedralRankTwoFamily.params p) = satakePoly (dihedralRankTwoFamily.params p) := by
      have hp5' : (p.val : ZMod 8) = 5 := hp5
      rw [← hp5']
      exact hS p hpS
    have hc1 := eq_one_of_twistedSatakePoly_eq_of_sum_ne_zero hpoly hsum_ne
    have h85 : ZMod.χ₈ 5 = -1 := by decide
    have hc_neg1 : complexChiEight (5 : ZMod 8) = -1 := by
      change (ZMod.χ₈ 5 : ℂ) = -1
      rw [h85, Int.cast_neg, Int.cast_one]
    exact (by norm_num : (-1 : ℂ) ≠ 1) (hc_neg1 ▸ hc1)
  have hlt_top : H < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hnot_mem8 (htop ▸ Subgroup.mem_top complexChiEight)
  have htot8 : (8 : ℕ).totient = 4 := by decide
  have hdvd : Nat.card H ∣ 4 := htot8 ▸ card_dirichletSelfTwistSubgroup_dvd_totient (N := 8)
    dihedralRankTwoFamily.ramified dihedralRankTwoFamily.params
  have hnt : Nontrivial H :=
    ⟨⟨1, H.one_mem⟩, ⟨ψ48, hψ_mem⟩, fun h ↦ hψ_ne1 (congrArg Subtype.val h).symm⟩
  have hgt1 : 1 < Nat.card H := Finite.one_lt_card
  have hexp_pos : 0 < Monoid.exponent (ZMod 8)ˣ :=
    Monoid.exponent_pos_of_exists (Fintype.card (ZMod 8)ˣ) Fintype.card_pos
      (fun _ ↦ pow_card_eq_one)
  have hroots := hasEnoughRootsOfUnity_complex_of_ne_zero hexp_pos.ne'
  have htot : Nat.card (DirichletCharacter ℂ 8) = 4 := by
    rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 8]
    decide
  have hmul_idx : H.index * Nat.card H = 4 := htot ▸ Subgroup.index_mul_card H
  have hidx_ne1 : H.index ≠ 1 := Subgroup.index_eq_one.not.mpr hlt_top.ne
  have hidx0 : H.index ≠ 0 := left_ne_zero_of_mul (hmul_idx.trans_ne (by decide))
  have hidx_ge2 : 2 ≤ H.index := by omega
  have hcard2 : Nat.card H = 2 := by nlinarith
  exact ⟨hbot_lt, hlt_top, hcard2⟩

/-- Sharpness 1 (Dirichlet form): in rank `2`, without nonvanishing trace on Frobenius fibers,
distinct Dirichlet characters (`1 ≠ complexChiFour`) produce cofinitely Satake-equivalent twists. -/
theorem exists_ne_dirichletChar_cofiniteSatakeEquiv_rank_two :
    ∃ χ₁ χ₂ : DirichletCharacter ℂ 4, χ₁ ≠ χ₂ ∧
      CofiniteSatakeEquiv dihedralRankTwoFamily.ramified
        (dirichletTwistSatake χ₁ dihedralRankTwoFamily.params)
        (dirichletTwistSatake χ₂ dihedralRankTwoFamily.params) :=
  ⟨1, complexChiFour, complexChiFour_ne_one.symm,
    (cofiniteSatakeEquiv_dirichletTwistSatake_iff _ _ _ _).mpr
      (by simpa using cofiniteSatakeEquiv_dihedralRankTwo_chiFour)⟩

/-- Sharpness 1 (Unit-character form): distinct characters `(ZMod 4)ˣ →* ℂˣ` yield cofinitely
Satake-equivalent twists on `dihedralRankTwoFamily`. -/
theorem exists_ne_unitHom_cofiniteSatakeEquiv_rank_two :
    ∃ (frob : Nat.Primes → (ZMod 4)ˣ) (χ₁ χ₂ : (ZMod 4)ˣ →* ℂˣ), χ₁ ≠ χ₂ ∧
      CofiniteSatakeEquiv dihedralRankTwoFamily.ramified
        (twistSatake frob χ₁ dihedralRankTwoFamily.params)
        (twistSatake frob χ₂ dihedralRankTwoFamily.params) := by
  classical
  let frob : Nat.Primes → (ZMod 4)ˣ := fun p ↦
    if hu : IsUnit (p.val : ZMod 4) then hu.unit else 1
  refine ⟨frob, 1, complexChiFour.toUnitHom, fun hEq ↦ complexChiFour_ne_one ?_,
    ⟨{primeTwo}, Finset.Subset.refl _, fun p hp ↦ ?_⟩⟩
  · refine (DirichletCharacter.toUnitHom_inj complexChiFour 1).mp (hEq.symm.trans ?_)
    exact MonoidHom.ext fun u ↦ Units.ext
      (by rw [MonoidHom.one_apply, Units.val_one, MulChar.coe_toUnitHom, MulChar.one_apply_coe])
  · have hp_ne : p ≠ primeTwo := Finset.notMem_singleton.mp hp
    have hp2 : p.val ≠ 2 := fun h2 ↦ hp_ne (Subtype.ext h2)
    have hcop : p.val.Coprime 4 := by
      rw [show 4 = 2 ^ 2 by decide, Nat.coprime_pow_right_iff (by decide : 0 < 2)]
      exact p.prop.coprime_iff_not_dvd.mpr fun hdvd ↦
        hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left p.prop.ne_one)
    have hu : IsUnit (p.val : ZMod 4) := (ZMod.isUnit_iff_coprime p.val 4).mpr hcop
    have htw2 : twistSatake frob complexChiFour.toUnitHom dihedralRankTwoFamily.params p =
        dirichletTwistSatake complexChiFour dihedralRankTwoFamily.params p :=
      funext fun _ ↦ by simp [twistSatake, dirichletTwistSatake, frob, hu]
    rw [twistSatake_one, htw2]
    exact (satakePoly_dihedralRankTwo_chiFour_of_ne_two hp_ne).symm

/-- Sharpness 2 (Character construction): for every finite set of rational primes `S`, there exist
an odd prime `q` and a nontrivial quadratic Dirichlet character `χ` mod `q` (`χ ≠ 1`, `χ ^ 2 = 1`)
that is unramified and equal to `1` at every prime `p ∈ S`. -/
theorem exists_nontrivial_dirichletChar_eq_one_on_finset (S : Finset Nat.Primes) :
    ∃ q : ℕ, q.Prime ∧ ∃ χ : DirichletCharacter ℂ q,
      χ ≠ 1 ∧ χ ^ 2 = 1 ∧ (∀ p ∈ S, IsUnit (p.val : ZMod q)) ∧
        ∀ p ∈ S, χ (p.val : ZMod q) = 1 := by
  let P : ℕ := ∏ p ∈ S, p.val
  have hP_pos : 0 < P := Finset.prod_pos fun p _ ↦ p.prop.pos
  let M : ℕ := 8 * P
  have hM_ne : M ≠ 0 := by positivity
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq M hM_ne (Nat.coprime_one_left M)
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  have hq_ne2 : q ≠ 2 := by
    have h8_le : 8 ≤ M := Nat.le_mul_of_pos_right 8 hP_pos
    omega
  let χ : DirichletCharacter ℂ q := intToComplexMulChar (quadraticChar (ZMod q))
  have hchar_ne2 : ringChar (ZMod q) ≠ 2 := (ZMod.ringChar_zmod_n q).trans_ne hq_ne2
  have hχ_ne1 : χ ≠ 1 := by
    obtain ⟨u, hu_neg⟩ := quadraticChar_exists_neg_one' (F := ZMod q) hchar_ne2
    intro h1
    have hval := congrArg (fun ψ : DirichletCharacter ℂ q ↦ ψ (u : ZMod q)) h1
    rw [MulChar.one_apply_coe] at hval
    change (quadraticChar (ZMod q) (u : ZMod q) : ℂ) = 1 at hval
    rw [hu_neg, Int.cast_neg, Int.cast_one] at hval
    exact (by norm_num : (-1 : ℂ) ≠ 1) hval
  have hχ_sq : χ ^ 2 = 1 := by
    ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change (quadraticChar (ZMod q) (u : ZMod q) : ℂ) ^ 2 = 1
    have hsq := quadraticChar_sq_one (Units.ne_zero u)
    norm_cast
  have hunit_on_S : ∀ p ∈ S, IsUnit (p.val : ZMod q) := by
    intro p hpS
    have hp_le_P : p.val ≤ P :=
      Nat.le_of_dvd hP_pos (Finset.dvd_prod_of_mem (fun r : Nat.Primes ↦ r.val) hpS)
    have hP_le_M : P ≤ M := Nat.le_mul_of_pos_left P (by decide : 0 < 8)
    have hp_lt_q : p.val < q := by omega
    refine Ne.isUnit fun hz ↦ Nat.not_lt.mpr ?_ hp_lt_q
    exact Nat.le_of_dvd p.prop.pos ((ZMod.natCast_eq_zero_iff p.val q).mp hz)
  have hval_on_S : ∀ p ∈ S, χ (p.val : ZMod q) = 1 := by
    rintro ⟨p₀, hp₀⟩ hpS
    have hp_fact : Fact p₀.Prime := ⟨hp₀⟩
    have hnz : (p₀ : ZMod q) ≠ 0 := IsUnit.ne_zero (hunit_on_S ⟨p₀, hp₀⟩ hpS)
    change (quadraticChar (ZMod q) (p₀ : ZMod q) : ℂ) = 1
    have hsq_p : IsSquare (p₀ : ZMod q) := by
      by_cases hp2 : p₀ = 2
      · rw [hp2, Nat.cast_ofNat]
        have hm8 : q ≡ 1 [MOD 8] := hq_mod.of_dvd (dvd_mul_right 8 P)
        exact (ZMod.exists_sq_eq_two_iff hq_ne2).mpr (Or.inl (by simpa [Nat.ModEq] using hm8))
      · have hq4 : q % 4 = 1 := by
          have hm4 : q ≡ 1 [MOD 4] :=
            hq_mod.of_dvd (dvd_trans (by decide : 4 ∣ 8) (dvd_mul_right 8 P))
          simpa [Nat.ModEq] using hm4
        have hqp : q ≡ 1 [MOD p₀] :=
          hq_mod.of_dvd (dvd_trans
            (Finset.dvd_prod_of_mem (fun r : Nat.Primes ↦ r.val) hpS) (dvd_mul_left P 8))
        have hcast_q : (q : ZMod p₀) = 1 := by
          rw [← ZMod.natCast_mod q p₀, hqp, Nat.mod_eq_of_lt hp₀.one_lt, Nat.cast_one]
        rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq4 hp2, hcast_q]
        exact IsSquare.one
    rw [(quadraticChar_one_iff_isSquare hnz).mpr hsq_p, Int.cast_one]
  exact ⟨q, hq_prime, χ, hχ_ne1, hχ_sq, hunit_on_S, hval_on_S⟩

/-- Sharpness 2 (Satake-polynomial form in rank `1`): matching unramified twisted Satake
polynomials on any prescribed finite set of primes `S` fails to separate distinct Dirichlet twists
even in rank `1`. -/
theorem exists_ne_dirichletChar_satakePoly_eq_on_finset_rank_one (S : Finset Nat.Primes)
    (α : Nat.Primes → Fin 1 → ℂ) :
    ∃ q : ℕ, q.Prime ∧ ∃ χ₁ χ₂ : DirichletCharacter ℂ q, χ₁ ≠ χ₂ ∧
      (∀ p ∈ S, IsUnit (p.val : ZMod q)) ∧
        ∀ p ∈ S, satakePoly (dirichletTwistSatake χ₁ α p) =
          satakePoly (dirichletTwistSatake χ₂ α p) := by
  obtain ⟨q, hq_prime, χ, hχ_ne1, _, hunit, hval1⟩ :=
    exists_nontrivial_dirichletChar_eq_one_on_finset S
  exact ⟨q, hq_prime, 1, χ, hχ_ne1.symm, hunit, fun p hpS ↦ congrArg satakePoly
    (funext fun _ ↦ by simp [dirichletTwistSatake, MulChar.one_apply (hunit p hpS), hval1 p hpS])⟩

end ProducersAndSharpness

end NumberTheory.Automorphic.HeckeTwistSeparation
