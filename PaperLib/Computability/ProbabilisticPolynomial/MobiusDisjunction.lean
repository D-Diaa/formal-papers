module

public import PaperLib.Computability.ProbabilisticPolynomial.ThresholdSymmetric
public import PaperLib.Computability.ProbabilisticPolynomial.RectPolyEval

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Disjunction, Sign-Free Möbius Inversion, and Binomial Absorption over $\mathbb{F}_2$

This module develops Boolean cube Hamming distance, block-disjunction predicates,
random-subset parity disjunction over $\mathbb{Z}/2\mathbb{Z}$, sign-free Möbius inversion
recovering multilinear $\mathbb{Z}/2\mathbb{Z}$ coefficients on downward-closed subset families, and
binomial absorption and subquadratic exponent bounds.

## Main declarations

- `Computability.hammingCubeDist`, `Computability.BlockVar`, `Computability.metricBlockDisjBool`,
  `Computability.hammingBlockDisjBool`: Boolean cube Hamming distance and block-disjunction
  predicates.
- `Computability.zmodTwoDisjPoly`, `Computability.card_bad_zmodTwoDisjPoly`: random-subset parity
  disjunction over $\mathbb{Z}/2\mathbb{Z}$ with $2^{-t}$ error.
- `Computability.IsDownwardClosed`, `Computability.zmodTwo_mobius_coeff`: sign-free Boolean Möbius
  coefficient inversion on downward-closed subset families.
- `Computability.sum_choose_four_mul_le_choose_two_mul`,
  `Computability.subquadratic_binom_exponent_eq`,
  `Computability.exists_subquadratic_binom_param`: binomial tail-sum reduction, subquadratic
  exponent identity, and parameter selection.
-/

@[expose] public section

namespace Computability

/-! ### Hamming Cube Metric and Metric Block-Disjunction Predicates -/

/-- Exact Hamming distance between two Boolean hypercube points `u, v : ι → Bool`. -/
def hammingCubeDist {ι : Type*} [Fintype ι] (u v : ι → Bool) : ℕ :=
  BooleanCircuit.hammingWeight (fun a ↦ xor (u a) (v a))

/-- `hammingCubeDist u v` counts the coordinates where `u` and `v` differ. -/
lemma hammingCubeDist_eq_card_filter {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    hammingCubeDist u v = (Finset.univ.filter fun a : ι ↦ u a ≠ v a).card := by
  rw [hammingCubeDist, BooleanCircuit.hammingWeight_def]
  congr 1

/-- `hammingCubeDist u u = 0`. -/
@[simp] lemma hammingCubeDist_self {ι : Type*} [Fintype ι] (u : ι → Bool) :
    hammingCubeDist u u = 0 := by
  rw [hammingCubeDist_eq_card_filter]
  simp

/-- `hammingCubeDist` vanishes iff the two points are equal. -/
lemma hammingCubeDist_eq_zero_iff {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    hammingCubeDist u v = 0 ↔ u = v := by
  rw [hammingCubeDist_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext a
    by_contra hne
    exact h (Finset.mem_univ a) hne
  · rintro rfl _ _ hne
    exact hne rfl

/-- `hammingCubeDist` is symmetric. -/
lemma hammingCubeDist_comm {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    hammingCubeDist u v = hammingCubeDist v u := by
  simp only [hammingCubeDist_eq_card_filter]
  congr 1
  ext a
  simp [ne_comm]

/-- `hammingCubeDist` satisfies the triangle inequality. -/
lemma hammingCubeDist_triangle {ι : Type*} [Fintype ι] (u v w : ι → Bool) :
    hammingCubeDist u w ≤ hammingCubeDist u v + hammingCubeDist v w := by
  classical
  simp only [hammingCubeDist_eq_card_filter]
  have hsub : (Finset.univ.filter fun a : ι ↦ u a ≠ w a) ⊆
      (Finset.univ.filter fun a : ι ↦ u a ≠ v a) ∪
        (Finset.univ.filter fun a : ι ↦ v a ≠ w a) := by
    intro a ha
    have hne : u a ≠ w a := (Finset.mem_filter.mp ha).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases huv : u a = v a
    · exact Or.inr ⟨Finset.mem_univ a, fun hvw ↦ hne (huv.trans hvw)⟩
    · exact Or.inl ⟨Finset.mem_univ a, huv⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- `hammingCubeDist u v` never exceeds `Fintype.card ι`. -/
lemma hammingCubeDist_le_card {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    hammingCubeDist u v ≤ Fintype.card ι :=
  BooleanCircuit.hammingWeight_le_card _

/-- General metric block-disjunction predicate: returns `true` iff some pair `(i, j)` has
`dist (x i) (y j) ≤ k`. -/
def metricBlockDisjBool {α : Type*} (dist : α → α → ℕ) (k s₁ s₂ : ℕ)
    (x : Fin s₁ → α) (y : Fin s₂ → α) : Bool :=
  decide (∃ i : Fin s₁, ∃ j : Fin s₂, dist (x i) (y j) ≤ k)

/-- `metricBlockDisjBool` evaluates to `true` iff a close pair exists. -/
@[simp] lemma metricBlockDisjBool_eq_true_iff {α : Type*} (dist : α → α → ℕ) (k s₁ s₂ : ℕ)
    (x : Fin s₁ → α) (y : Fin s₂ → α) :
    metricBlockDisjBool dist k s₁ s₂ x y = true ↔
      ∃ i : Fin s₁, ∃ j : Fin s₂, dist (x i) (y j) ≤ k := by
  simp [metricBlockDisjBool]

/-- Variable index type `(Fin s₁ × Fin d) ⊕ (Fin s₂ × Fin d)` for `(s₁, s₂)` hypercube blocks in
dimension $d$. -/
abbrev BlockVar (s₁ s₂ d : ℕ) : Type :=
  (Fin s₁ × Fin d) ⊕ (Fin s₂ × Fin d)

/-- Asymmetric Hamming block-disjunction predicate on `(s₁ + s₂) * d` Boolean variables. -/
def hammingBlockDisjBool (d k s₁ s₂ : ℕ) (z : BlockVar s₁ s₂ d → Bool) : Bool :=
  metricBlockDisjBool hammingCubeDist k s₁ s₂
    (fun i u ↦ z (Sum.inl (i, u))) (fun j u ↦ z (Sum.inr (j, u)))

/-- Symmetric Hamming block-disjunction predicate on $2 s d$ Boolean variables. -/
def hammingSymmBlockDisjBool (d k s : ℕ) (z : BlockVar s s d → Bool) : Bool :=
  hammingBlockDisjBool d k s s z

/-- `hammingSymmBlockDisjBool` equals `hammingBlockDisjBool` with equal block sizes $(s, s)$. -/
@[simp] lemma hammingSymmBlockDisjBool_eq (d k s : ℕ) (z : BlockVar s s d → Bool) :
    hammingSymmBlockDisjBool d k s z = hammingBlockDisjBool d k s s z := rfl

/-- `hammingBlockDisjBool` evaluates to `true` iff some left block `i` and right block `j` have
Hamming distance at most $k$. -/
@[simp] lemma hammingBlockDisjBool_eq_true_iff (d k s₁ s₂ : ℕ) (z : BlockVar s₁ s₂ d → Bool) :
    hammingBlockDisjBool d k s₁ s₂ z = true ↔
      ∃ i : Fin s₁, ∃ j : Fin s₂,
        hammingCubeDist (fun u ↦ z (Sum.inl (i, u))) (fun u ↦ z (Sum.inr (j, u))) ≤ k := by
  simp [hammingBlockDisjBool]

/-! ### Polynomial Disjunction over $\mathbb{Z}/2\mathbb{Z}$ -/

/-- Random-subset polynomial disjunction over $\mathbb{Z}/2\mathbb{Z}$ with $t$ independent subset
selectors `R : Fin t → κ → Bool`:
$1 - \prod_{r < t} \left(1 - \sum_{a \in \kappa} [R_{r, a}] P_a\right)$. -/
noncomputable def zmodTwoDisjPoly {κ σ : Type*} [Fintype κ] {t : ℕ}
    (P : κ → MvPolynomial σ (ZMod 2)) (R : Fin t → κ → Bool) :
    MvPolynomial σ (ZMod 2) :=
  1 - ∏ r : Fin t, (1 - ∑ a : κ, if R r a then P a else 0)

/-- Definitional unfolding of `Computability.zmodTwoDisjPoly`. -/
lemma zmodTwoDisjPoly_def {κ σ : Type*} [Fintype κ] {t : ℕ}
    (P : κ → MvPolynomial σ (ZMod 2)) (R : Fin t → κ → Bool) :
    zmodTwoDisjPoly P R = 1 - ∏ r : Fin t, (1 - ∑ a : κ, if R r a then P a else 0) := rfl

/-- Total degree of a finite product of multivariate polynomials is at most the sum of their total
degrees. -/
lemma totalDegree_finset_prod_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Total degree of `zmodTwoDisjPoly P R` is at most $t \cdot D$ when every `P a` has total degree
at most $D$. -/
lemma totalDegree_zmodTwoDisjPoly_le {κ σ : Type*} [Fintype κ] {t D : ℕ}
    (P : κ → MvPolynomial σ (ZMod 2)) (hD : ∀ a : κ, (P a).totalDegree ≤ D)
    (R : Fin t → κ → Bool) :
    (zmodTwoDisjPoly P R).totalDegree ≤ t * D := by
  dsimp only [zmodTwoDisjPoly]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finset_prod_le _ _).trans ?_
  calc ∑ r : Fin t, (1 - ∑ a : κ, if R r a then P a else 0).totalDegree
      ≤ ∑ _r : Fin t, D := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
        refine MvPolynomial.totalDegree_finsetSum_le fun a _ ↦ ?_
        by_cases h : R r a
        · simp only [h, ↓reduceIte]; exact hD a
        · simp [h]
    _ = t * D := by simp

/-- Zero false-positive property: if `evalCube (P a) x = 0` for all `a : κ`, then
`evalCube (zmodTwoDisjPoly P R) x = 0` for every selector tuple `R`. -/
lemma evalCube_zmodTwoDisjPoly_eq_zero {κ σ : Type*} [Fintype κ] {t : ℕ}
    (P : κ → MvPolynomial σ (ZMod 2)) (R : Fin t → κ → Bool) (x : σ → Bool)
    (hzero : ∀ a : κ, evalCube (P a) x = 0) :
    evalCube (zmodTwoDisjPoly P R) x = 0 := by
  dsimp only [zmodTwoDisjPoly]
  rw [evalCube_sub, evalCube_one, evalCube_finset_prod]
  have hall1 : ∀ r : Fin t,
      evalCube (1 - ∑ a : κ, if R r a then P a else 0) x = 1 := by
    intro r
    rw [evalCube_sub, evalCube_one, evalCube_finset_sum]
    have hs0 : (∑ a : κ, evalCube (if R r a then P a else 0) x) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases h : R r a <;> simp [h, hzero a]
    rw [hs0, sub_zero]
  rw [Finset.prod_eq_one fun r _ ↦ hall1 r, sub_self]

private lemma card_filter_sub_dot_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : κ → ZMod 2) {a₀ : κ} (ha₀ : v a₀ = 1) :
    2 * (Finset.univ.filter fun r : κ → Bool ↦
      (∑ a : κ, if r a then v a else 0) = 0).card = Fintype.card (κ → Bool) := by
  let S₀ := Finset.univ.filter fun r : κ → Bool ↦ (∑ a : κ, if r a then v a else 0) = 0
  let S₁ := Finset.univ.filter fun r : κ → Bool ↦ (∑ a : κ, if r a then v a else 0) = 1
  have hpart : S₀.card + S₁.card = Fintype.card (κ → Bool) := by
    have hdisj : Disjoint S₀ S₁ := by
      refine Finset.disjoint_left.mpr fun r hr0 hr1 ↦ ?_
      have h0 := (Finset.mem_filter.mp hr0).2
      have h1 := (Finset.mem_filter.mp hr1).2
      rw [h0] at h1
      exact zero_ne_one h1
    have hunion : S₀ ∪ S₁ = Finset.univ := by
      ext r
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
        intro z; fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hz _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  let flip (r : κ → Bool) : κ → Bool := fun a ↦ if a = a₀ then !r a else r a
  have hflip_sum : ∀ r : κ → Bool,
      (∑ a : κ, if flip r a then v a else 0) = (∑ a : κ, if r a then v a else 0) + 1 := by
    intro r
    have h1 := Finset.add_sum_erase Finset.univ (fun a ↦ if flip r a then v a else 0)
      (Finset.mem_univ a₀)
    have h2 := Finset.add_sum_erase Finset.univ (fun a ↦ if r a then v a else 0)
      (Finset.mem_univ a₀)
    have herase : (∑ a ∈ Finset.univ.erase a₀, if flip r a then v a else 0) =
        ∑ a ∈ Finset.univ.erase a₀, if r a then v a else 0 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hne : a ≠ a₀ := Finset.ne_of_mem_erase ha
      simp [flip, hne]
    rw [← h1, ← h2, herase]
    dsimp only [flip]
    simp only [↓reduceIte, ha₀]
    cases hb : r a₀
    · simp; abel
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := CharP.cast_eq_zero (ZMod 2) 2
      calc (∑ a ∈ Finset.univ.erase a₀, if r a = true then v a else 0)
          = (∑ a ∈ Finset.univ.erase a₀, if r a = true then v a else 0) + ((1 : ZMod 2) + 1) := by
            rw [h11, add_zero]
        _ = (1 + ∑ a ∈ Finset.univ.erase a₀, if r a = true then v a else 0) + 1 := by abel
  have hbij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun r _ ↦ flip r) ?_ ?_ ?_
    · intro r hr
      have h0 := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hflip_sum, h0, zero_add]⟩
    · intro r₁ _ r₂ _ heq
      ext a
      have ha := congrFun heq a
      dsimp only [flip] at ha
      by_cases h : a = a₀
      · simp only [h, ↓reduceIte, Bool.not_inj_iff] at ha
        rwa [h]
      · simpa [h] using ha
    · intro r hr1
      have h1 := (Finset.mem_filter.mp hr1).2
      refine ⟨flip r, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hflip_sum, h1]
        exact CharP.cast_eq_zero (ZMod 2) 2
      · ext a
        dsimp only [flip]
        by_cases h : a = a₀ <;> simp [h]
  change 2 * S₀.card = _
  omega

/-- Exact false-negative count: if at least one `P a₀` evaluates to $1$ at `x`, then exactly a
$2^{-t}$ fraction of selector tuples `R : Fin t → κ → Bool` fail to evaluate `zmodTwoDisjPoly P R`
to $1$ at `x`. -/
lemma card_bad_zmodTwoDisjPoly {κ σ : Type*} [Fintype κ] [DecidableEq κ] {t : ℕ}
    (P : κ → MvPolynomial σ (ZMod 2)) (x : σ → Bool)
    {a₀ : κ} (ha₀ : evalCube (P a₀) x = 1) :
    2 ^ t * (Finset.univ.filter fun R : Fin t → κ → Bool ↦
      evalCube (zmodTwoDisjPoly P R) x ≠ 1).card = Fintype.card (Fin t → κ → Bool) := by
  let v : κ → ZMod 2 := fun a ↦ evalCube (P a) x
  let S₀ := Finset.univ.filter fun r : κ → Bool ↦ (∑ a : κ, if r a then v a else 0) = 0
  have hbad_eq : (Finset.univ.filter fun R : Fin t → κ → Bool ↦
      evalCube (zmodTwoDisjPoly P R) x ≠ 1) = Fintype.piFinset (fun _ : Fin t ↦ S₀) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S₀]
    dsimp only [zmodTwoDisjPoly]
    rw [evalCube_sub, evalCube_one, evalCube_finset_prod]
    have hprod_iff : (1 - ∏ r : Fin t, evalCube (1 - ∑ a : κ, if R r a then P a else 0) x) ≠ 1 ↔
        ∀ r : Fin t, evalCube (1 - ∑ a : κ, if R r a then P a else 0) x = 1 := by
      have hz : ∀ z : ZMod 2, 1 - z ≠ 1 ↔ z = 1 := by
        intro z
        rw [ne_eq, sub_eq_self]
        fin_cases z
        · dsimp; exact ⟨fun h ↦ False.elim (h rfl), fun h01 _ ↦ zero_ne_one h01⟩
        · dsimp; exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩
      rw [hz]
      constructor
      · intro hprod r
        by_contra hne
        have hz0 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by
          intro z h
          fin_cases z
          · rfl
          · exact False.elim (h rfl)
        have h0 : (∏ i : Fin t, evalCube (1 - ∑ a : κ, if R i a then P a else 0) x) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (hz0 _ hne)
        rw [hprod] at h0
        exact one_ne_zero h0
      · exact fun hall ↦ Finset.prod_eq_one fun r _ ↦ hall r
    rw [hprod_iff]
    refine forall_congr' fun r ↦ ?_
    rw [evalCube_sub, evalCube_one, evalCube_finset_sum]
    have hsum_v : (∑ a : κ, evalCube (if R r a then P a else 0) x) =
        ∑ a : κ, if R r a then v a else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : R r a <;> simp [h, v]
    rw [hsum_v]
    exact sub_eq_self
  rw [hbad_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hone := card_filter_sub_dot_eq_zero v ha₀
  calc 2 ^ t * S₀.card ^ t = (2 * S₀.card) ^ t := (mul_pow 2 S₀.card t).symm
    _ = (Fintype.card (κ → Bool)) ^ t := by rw [hone]
    _ = Fintype.card (Fin t → κ → Bool) := by
        conv_rhs => rw [Fintype.card_fun, Fintype.card_fin]

/-! ### Sign-Free Möbius Inversion over $\mathbb{Z}/2\mathbb{Z}$ -/

/-- A subset family `U : Finset (Finset V)` is downward-closed if every subset of a member of `U`
belongs to `U`. -/
def IsDownwardClosed {V : Type*} (U : Finset (Finset V)) : Prop :=
  ∀ ⦃S T : Finset V⦄, T ⊆ S → S ∈ U → T ∈ U

/-- Over $\mathbb{Z}/2\mathbb{Z}$, for any multilinear polynomial `q` whose exponent supports lie in
a downward-closed family `U`, the coefficient of `setMonomial S` ($S \in U$) equals the sum of
`evalCube q (1_T)` over all $T \in U$ with $T \subseteq S$. -/
theorem zmodTwo_mobius_coeff {V : Type*} [DecidableEq V]
    {U : Finset (Finset V)} (hdown : IsDownwardClosed U)
    (q : MvPolynomial V (ZMod 2)) (hml : HasMultilinearSupport q)
    (hsupp : ∀ m ∈ q.support, m.support ∈ U)
    {S : Finset V} (hS : S ∈ U) :
    q.coeff (setMonomial S) =
      ∑ T ∈ U.filter (fun T ↦ T ⊆ S), evalCube q (fun v ↦ decide (v ∈ T)) := by
  rw [hasMultilinearSupport_def] at hml
  have hm_eq : ∀ m ∈ q.support, setMonomial m.support = m := by
    intro m hm
    ext v
    rw [setMonomial_apply]
    by_cases hv : v ∈ m.support
    · have hne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hle : m v ≤ 1 := hml m hm v
      simp [hv]; omega
    · simp [hv, Finsupp.notMem_support_iff.mp hv]
  have heval : ∀ T ∈ U,
      evalCube q (fun v ↦ decide (v ∈ T)) =
        ∑ R ∈ U.filter (fun R ↦ R ⊆ T), q.coeff (setMonomial R) := by
    intro T _
    conv_lhs => rw [q.as_sum]
    rw [evalCube_finset_sum]
    have hterm : ∀ m ∈ q.support,
        evalCube (MvPolynomial.monomial m (q.coeff m)) (fun v ↦ decide (v ∈ T)) =
          if m.support ⊆ T then q.coeff m else 0 := by
      intro m _
      rw [evalCube_monomial]
      have hcond : (∀ i ∈ m.support, decide (i ∈ T) = true) ↔ m.support ⊆ T := by
        simp [Finset.subset_iff]
      exact ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    let smEmb : Finset V ↪ (V →₀ ℕ) :=
      ⟨setMonomial, fun S₁ S₂ h ↦ by
        rw [← support_setMonomial S₁, ← support_setMonomial S₂, h]⟩
    have hsub_map : (q.support.filter fun m ↦ m.support ⊆ T) ⊆
        (U.filter fun R ↦ R ⊆ T).map smEmb := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmq, hmT⟩
      exact Finset.mem_map.mpr ⟨m.support, Finset.mem_filter.mpr ⟨hsupp m hmq, hmT⟩,
        hm_eq m hmq⟩
    rw [Finset.sum_subset hsub_map]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun R _ ↦ rfl
    · intro m hm hnot
      rcases Finset.mem_map.mp hm with ⟨R, hRU, rfl⟩
      have hRT : R ⊆ T := (Finset.mem_filter.mp hRU).2
      have hms : (smEmb R).support ⊆ T := by
        change (setMonomial R).support ⊆ T
        rwa [support_setMonomial]
      have hnot_supp : smEmb R ∉ q.support := fun hq ↦
        hnot (Finset.mem_filter.mpr ⟨hq, hms⟩)
      exact MvPolynomial.notMem_support_iff.mp hnot_supp
  have hstep1 :
      (∑ T ∈ U.filter (fun T ↦ T ⊆ S), evalCube q (fun v ↦ decide (v ∈ T))) =
        ∑ T ∈ U.filter (fun T ↦ T ⊆ S),
          ∑ R ∈ U.filter (fun R ↦ R ⊆ S),
            if R ⊆ T then q.coeff (setMonomial R) else 0 := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rcases Finset.mem_filter.mp hT with ⟨hTU, hTS⟩
    rw [heval T hTU]
    have hsub_R : U.filter (fun R ↦ R ⊆ T) =
        (U.filter (fun R ↦ R ⊆ S)).filter (fun R ↦ R ⊆ T) := by
      ext R
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hTS⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hsub_R, Finset.sum_filter]
  rw [hstep1, Finset.sum_comm]
  have hinter : ∀ R ∈ U.filter (fun R ↦ R ⊆ S),
      (∑ T ∈ U.filter (fun T ↦ T ⊆ S), if R ⊆ T then q.coeff (setMonomial R) else 0) =
        if R = S then q.coeff (setMonomial S) else 0 := by
    intro R hR
    rcases Finset.mem_filter.mp hR with ⟨_, hRS⟩
    rw [← Finset.sum_filter]
    have hfilt_eq : (U.filter (fun T ↦ T ⊆ S)).filter (fun T ↦ R ⊆ T) =
        S.powerset.filter (fun T ↦ R ⊆ T) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨⟨_, hTS⟩, hRT⟩ ↦ ⟨hTS, hRT⟩,
        fun ⟨hTS, hRT⟩ ↦ ⟨⟨hdown hTS hS, hTS⟩, hRT⟩⟩
    have hcard_interval : (S.powerset.filter (fun T ↦ R ⊆ T)).card = 2 ^ (S \ R).card := by
      rw [← Finset.card_powerset (S \ R)]
      refine (Finset.card_bij (fun D _ ↦ R ∪ D) ?_ ?_ ?_).symm
      · intro D hD
        have hDS : D ⊆ S \ R := Finset.mem_powerset.mp hD
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
        exact Finset.union_subset hRS (hDS.trans Finset.sdiff_subset)
      · intro D₁ hD₁ D₂ hD₂ heq
        have hd1 : Disjoint R D₁ := Finset.disjoint_left.mpr fun x hxR hxD ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hD₁ hxD)).2 hxR
        have hd2 : Disjoint R D₂ := Finset.disjoint_left.mpr fun x hxR hxD ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hD₂ hxD)).2 hxR
        have hs1 : (R ∪ D₁) \ R = D₁ := Finset.union_sdiff_cancel_left hd1
        have hs2 : (R ∪ D₂) \ R = D₂ := Finset.union_sdiff_cancel_left hd2
        rw [← hs1, ← hs2, heq]
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTS_p, hRT⟩
        have hTS' : T ⊆ S := Finset.mem_powerset.mp hTS_p
        refine ⟨T \ R, Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff hTS' (Finset.Subset.refl R)), ?_⟩
        exact Finset.union_sdiff_of_subset hRT
    rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, hcard_interval]
    by_cases hReq : R = S
    · subst hReq
      simp
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hReq]
      have hne_empty : (S \ R).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hReq (Finset.Subset.antisymm hRS hempty)
      have hpos : 0 < (S \ R).card := Finset.card_pos.mpr hne_empty
      have h2zero : ((2 ^ (S \ R).card : ℕ) : ZMod 2) = 0 := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
        rw [h2, zero_pow hpos.ne']
      rw [h2zero, zero_mul]
  rw [Finset.sum_congr rfl hinter, Finset.sum_ite_eq']
  have hmemS : S ∈ U.filter (fun R ↦ R ⊆ S) :=
    Finset.mem_filter.mpr ⟨hS, Finset.Subset.refl S⟩
  simp [hmemS]

/-! ### Binomial Absorption and Subquadratic Exponent Bounds -/

private lemma pow_sub_le_choose_mul_pow (m k : ℕ) (hkm : k ≤ m) :
    (m - k) ^ k ≤ m.choose k * k ^ k := by
  have haux : ∀ j ≤ k, (m - k) ^ j * j.factorial ≤ m.descFactorial j * k ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hjk
      have hprev := ih (by omega)
      have hstep : (m - k) * (j + 1) ≤ (m - j) * k := by
        have hjm : j ≤ m := by omega
        zify [hkm, hjm]
        nlinarith
      calc (m - k) ^ (j + 1) * (j + 1).factorial
          = ((m - k) ^ j * j.factorial) * ((m - k) * (j + 1)) := by
            rw [pow_succ, Nat.factorial_succ]; ring
        _ ≤ (m.descFactorial j * k ^ j) * ((m - j) * k) := Nat.mul_le_mul hprev hstep
        _ = ((m - j) * m.descFactorial j) * (k ^ j * k) := by ring
        _ = m.descFactorial (j + 1) * k ^ (j + 1) := by rw [Nat.descFactorial_succ, pow_succ]
  have hk := haux k le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hk
  have hrearrange :
      k.factorial * m.choose k * k ^ k = (m.choose k * k ^ k) * k.factorial := by ring
  rw [hrearrange] at hk
  exact Nat.le_of_mul_le_mul_right hk (Nat.factorial_pos k)

private lemma pow_le_three_pow_mul_factorial (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  have hdiv : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hexp : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
    have hk_eq : (k : ℝ) = (k : ℕ) * (1 : ℝ) := by simp
    rw [hk_eq, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hreal : (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp (hdiv.trans hexp)
  exact_mod_cast hreal

/-- Elementary upper bound $\binom{m}{k} k^k \le (3 m)^k$ for all $m, k \in \mathbb{N}$. -/
lemma choose_mul_pow_le_three_mul_pow (m k : ℕ) :
    m.choose k * k ^ k ≤ (3 * m) ^ k := by
  have h1 : m.choose k * k.factorial ≤ m ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m k
  have h2 := pow_le_three_pow_mul_factorial k
  have hmul : (m.choose k * k ^ k) * k.factorial ≤ (3 * m) ^ k * k.factorial := by
    calc (m.choose k * k ^ k) * k.factorial
        = (m.choose k * k.factorial) * k ^ k := by ring
      _ ≤ m ^ k * (3 ^ k * k.factorial) := Nat.mul_le_mul h1 h2
      _ = (3 * m) ^ k * k.factorial := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)

private lemma choose_mono_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ n) :
    n.choose a ≤ n.choose b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := Nat.choose_succ_right_eq n (a + k)
    have hineq : a + k + 1 ≤ n - (a + k) := by omega
    have hmul : n.choose (a + k) * (a + k + 1) ≤ n.choose (a + k + 1) * (a + k + 1) := by
      calc n.choose (a + k) * (a + k + 1)
          ≤ n.choose (a + k) * (n - (a + k)) := Nat.mul_le_mul_left _ hineq
        _ = n.choose (a + k + 1) * (a + k + 1) := hstep.symm
    have hle := Nat.le_of_mul_le_mul_right hmul (by omega : 0 < a + k + 1)
    exact hprev.trans (by simpa [Nat.add_assoc] using hle)

/-- Binomial absorption bound: whenever $26 r \le d$, the sum of $\binom{4 d}{j}$ for
$0 \le j \le r$ is bounded by $\binom{2 d}{3 r}$. -/
theorem sum_choose_four_mul_le_choose_two_mul (d r : ℕ) (hrd : 26 * r ≤ d) :
    (∑ j ∈ Finset.range (r + 1), (4 * d).choose j) ≤ (2 * d).choose (3 * r) := by
  cases r with
  | zero => simp
  | succ r' =>
    let r := r' + 1
    have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le r')
    have hsum_le : (∑ j ∈ Finset.range (r + 1), (4 * d).choose j) ≤
        (r + 1) * (4 * d).choose r := by
      calc ∑ j ∈ Finset.range (r + 1), (4 * d).choose j
          ≤ ∑ _j ∈ Finset.range (r + 1), (4 * d).choose r := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact choose_mono_of_le_half hjr (by dsimp only [r] at hrd ⊢; omega)
        _ = (r + 1) * (4 * d).choose r := by simp
    have hr_pow2 : r + 1 ≤ 2 ^ r := Nat.lt_pow_self (by norm_num : 1 < 2)
    have hup : ((r + 1) * (4 * d).choose r) * r ^ r ≤ (24 * d) ^ r := by
      calc ((r + 1) * (4 * d).choose r) * r ^ r
          = (r + 1) * ((4 * d).choose r * r ^ r) := by ring
        _ ≤ 2 ^ r * (3 * (4 * d)) ^ r :=
            Nat.mul_le_mul hr_pow2 (choose_mul_pow_le_three_mul_pow (4 * d) r)
        _ = (24 * d) ^ r := by rw [← mul_pow]; ring_nf
    have hlo : d ^ (3 * r) ≤ (2 * d).choose (3 * r) * (3 * r) ^ (3 * r) := by
      have hd_sub : d ≤ 2 * d - 3 * r := by dsimp only [r] at hrd ⊢; omega
      have h3le : 3 * r ≤ 2 * d := by dsimp only [r] at hrd ⊢; omega
      exact (Nat.pow_le_pow_left hd_sub (3 * r)).trans
        (pow_sub_le_choose_mul_pow (2 * d) (3 * r) h3le)
    have h648 : (24 * d) ^ r * (3 * r) ^ (3 * r) ≤ d ^ (3 * r) * r ^ r := by
      have hsq : 648 * r ^ 2 ≤ d ^ 2 := by
        have h26 : 676 * r ^ 2 ≤ d ^ 2 := by
          have h := Nat.pow_le_pow_left hrd 2
          simpa [r, mul_pow] using h
        omega
      have hpow_r : (648 * r ^ 2) ^ r ≤ (d ^ 2) ^ r := Nat.pow_le_pow_left hsq r
      calc (24 * d) ^ r * (3 * r) ^ (3 * r)
          = (24 * d) ^ r * ((3 * r) ^ 3) ^ r := by rw [pow_mul]
        _ = (648 * r ^ 2) ^ r * (d ^ r * r ^ r) := by
            have h24 : (24 * d) ^ r = 24 ^ r * d ^ r := mul_pow 24 d r
            have h27 : ((3 * r) ^ 3) ^ r = 27 ^ r * (r ^ 2) ^ r * r ^ r := by
              rw [show (3 * r) ^ 3 = 27 * r ^ 2 * r by ring, mul_pow, mul_pow]
            have h648_pow : 24 ^ r * 27 ^ r = 648 ^ r := by rw [← mul_pow]; norm_num
            rw [h24, h27, mul_pow 648 (r ^ 2) r, ← h648_pow]
            ring
        _ ≤ (d ^ 2) ^ r * (d ^ r * r ^ r) := Nat.mul_le_mul_right _ hpow_r
        _ = d ^ (3 * r) * r ^ r := by ring
    have hcomb : ((r + 1) * (4 * d).choose r) * (r ^ r * (3 * r) ^ (3 * r)) ≤
        (2 * d).choose (3 * r) * (r ^ r * (3 * r) ^ (3 * r)) := by
      calc ((r + 1) * (4 * d).choose r) * (r ^ r * (3 * r) ^ (3 * r))
          = (((r + 1) * (4 * d).choose r) * r ^ r) * (3 * r) ^ (3 * r) := by ring
        _ ≤ (24 * d) ^ r * (3 * r) ^ (3 * r) := Nat.mul_le_mul_right _ hup
        _ ≤ d ^ (3 * r) * r ^ r := h648
        _ ≤ ((2 * d).choose (3 * r) * (3 * r) ^ (3 * r)) * r ^ r := Nat.mul_le_mul_right _ hlo
        _ = (2 * d).choose (3 * r) * (r ^ r * (3 * r) ^ (3 * r)) := by ring
    have hpos : 0 < r ^ r * (3 * r) ^ (3 * r) := by positivity
    exact hsum_le.trans (Nat.le_of_mul_le_mul_right hcomb hpos)

/-- Exact identity for the subquadratic binomial exponent: with $\delta = a / (\sqrt{u} \log c)$,
$\delta \log(2 c e / \delta) = \frac{a \log(2 c e \sqrt{u} \log c / a)}{\sqrt{u} \log c}$. -/
theorem subquadratic_binom_exponent_eq {a u c : ℝ} (ha : 0 < a) (hu : 0 < u) (hc : 1 < c) :
    let δ := a / (Real.sqrt u * Real.log c)
    δ * Real.log (2 * c * Real.exp 1 / δ) =
      a * Real.log (2 * c * Real.exp 1 * Real.sqrt u * Real.log c / a) /
        (Real.sqrt u * Real.log c) := by
  intro δ
  have hlogc : 0 < Real.log c := Real.log_pos hc
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  dsimp only [δ]
  have harg : 2 * c * Real.exp 1 / (a / (Real.sqrt u * Real.log c)) =
      2 * c * Real.exp 1 * Real.sqrt u * Real.log c / a := by
    field_simp [ha.ne', hsu.ne', hlogc.ne']
  rw [harg]
  ring

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos hsx]
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

/-- Uniform subquadratic parameter selection: for every constant $a > 0$ and target exponent
$\eta > 0$, there exists $u_0 \ge 1$ such that for all $u \ge u_0$ and all $c \ge 2$, setting
$\delta = a / (\sqrt{u} \log c)$ satisfies both $\delta \log(6 c / \delta) \le \eta$ and the
dimension requirement $a^2 / (u c \log^2 c) < c$. -/
theorem exists_subquadratic_binom_param (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ ⦃u c : ℝ⦄, u₀ ≤ u → 2 ≤ c →
      let δ := a / (Real.sqrt u * Real.log c)
      δ * Real.log (6 * c / δ) ≤ η ∧ a ^ 2 / (u * c * (Real.log c) ^ 2) < c := by
  let K := max 1 (6 * Real.exp 1 / a)
  let B_num := a * (4 * Real.sqrt K / Real.log 2 + 4)
  let u₀ := max 1 (max ((B_num / η) ^ 4 + 1) (2 * a ^ 2 + 1))
  refine ⟨u₀, le_max_left _ _, ?_⟩
  intro u c hu hc
  have hu1 : 1 ≤ u := (le_max_left 1 _).trans hu
  have hu_pos : 0 < u := by linarith
  have hc1 : 1 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc_ge : Real.log 2 ≤ Real.log c := Real.log_le_log (by norm_num) hc
  have hlogc_pos : 0 < Real.log c := lt_of_lt_of_le hlog2_pos hlogc_ge
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsu1 : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1
  have hssu_pos : 0 < Real.sqrt (Real.sqrt u) := Real.sqrt_pos.mpr hsu_pos
  dsimp only
  constructor
  · let δ := a / (Real.sqrt u * Real.log c)
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    have h6_le : 6 * c / δ ≤ (K * Real.sqrt u) * (c * Real.log c) := by
      have hrew : 6 * c / δ = (6 / a * Real.sqrt u) * (c * Real.log c) := by
        dsimp only [δ]; field_simp [ha.ne', hsu_pos.ne', hlogc_pos.ne']
      rw [hrew]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hsu_pos.le) (by positivity)
      have h6a : 6 / a ≤ 6 * Real.exp 1 / a := by
        refine div_le_div_of_nonneg_right ?_ ha.le
        have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        linarith
      exact h6a.trans (le_max_right 1 _)
    have hlog_c_logc : Real.log (c * Real.log c) ≤ 2 * Real.log c := by
      rw [Real.log_mul (by positivity) hlogc_pos.ne']
      have hll : Real.log (Real.log c) ≤ Real.log c := by
        linarith [Real.log_le_sub_one_of_pos hlogc_pos]
      linarith
    have hlog_Ku : Real.log (K * Real.sqrt u) ≤ 2 * Real.sqrt K * Real.sqrt (Real.sqrt u) := by
      have h := log_le_two_sqrt (mul_pos hK_pos hsu_pos)
      rwa [Real.sqrt_mul hK_pos.le, ← mul_assoc] at h
    have hlog_tot : Real.log (6 * c / δ) ≤
        2 * Real.sqrt K * Real.sqrt (Real.sqrt u) + 2 * Real.log c := by
      have hpos_lhs : 0 < 6 * c / δ := by dsimp only [δ]; positivity
      have h1 := Real.log_le_log hpos_lhs h6_le
      rw [Real.log_mul (mul_pos hK_pos hsu_pos).ne' (mul_pos (by positivity) hlogc_pos).ne'] at h1
      linarith
    have hsu_eq : Real.sqrt u = Real.sqrt (Real.sqrt u) * Real.sqrt (Real.sqrt u) :=
      (Real.mul_self_sqrt hsu_pos.le).symm
    have hssu_le_su : Real.sqrt (Real.sqrt u) ≤ Real.sqrt u := by
      have hssu1 : 1 ≤ Real.sqrt (Real.sqrt u) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsu1
      nlinarith
    have hprod_le : δ * Real.log (6 * c / δ) ≤ B_num / Real.sqrt (Real.sqrt u) := by
      by_cases hlog_nn : 0 ≤ Real.log (6 * c / δ)
      · calc δ * Real.log (6 * c / δ)
            ≤ δ * (2 * Real.sqrt K * Real.sqrt (Real.sqrt u) + 2 * Real.log c) :=
              mul_le_mul_of_nonneg_left hlog_tot (by dsimp only [δ]; positivity)
          _ = a * (2 * Real.sqrt K) * (Real.sqrt (Real.sqrt u) / Real.sqrt u) / Real.log c +
                2 * a / Real.sqrt u := by
              dsimp only [δ]; field_simp [hsu_pos.ne', hlogc_pos.ne']
          _ ≤ a * (2 * Real.sqrt K) * (1 / Real.sqrt (Real.sqrt u)) / Real.log 2 +
                2 * a / Real.sqrt (Real.sqrt u) := by
              have hdiv_s :
                  Real.sqrt (Real.sqrt u) / Real.sqrt u = 1 / Real.sqrt (Real.sqrt u) := by
                rw [div_eq_div_iff hsu_pos.ne' hssu_pos.ne']
                linarith [hsu_eq]
              rw [hdiv_s]
              refine add_le_add ?_ ?_
              · exact div_le_div_of_nonneg_left (by positivity) hlog2_pos hlogc_ge
              · exact div_le_div_of_nonneg_left (by positivity) hssu_pos hssu_le_su
          _ ≤ B_num / Real.sqrt (Real.sqrt u) := by
              dsimp only [B_num]
              field_simp [hlog2_pos.ne', hssu_pos.ne']
              nlinarith [Real.sqrt_nonneg K, hlog2_pos]
      · push Not at hlog_nn
        have hneg : δ * Real.log (6 * c / δ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by dsimp only [δ]; positivity) hlog_nn.le
        exact hneg.trans (by dsimp only [B_num]; positivity)
    have hu_b : (B_num / η) ^ 4 < u := by
      have h1 : (B_num / η) ^ 4 + 1 ≤ u₀ :=
        (le_max_left _ _).trans (le_max_right 1 _)
      linarith
    have hB_pos : 0 < B_num / η := by dsimp only [B_num]; positivity
    have hssu_gt : B_num / η < Real.sqrt (Real.sqrt u) := by
      have h1 : ((B_num / η) ^ 2) < Real.sqrt u := by
        have hsq : Real.sqrt (((B_num / η) ^ 2) ^ 2) < Real.sqrt u :=
          Real.sqrt_lt_sqrt (by positivity) (by convert hu_b using 1; ring)
        rwa [Real.sqrt_sq (by positivity)] at hsq
      have h2 : Real.sqrt ((B_num / η) ^ 2) < Real.sqrt (Real.sqrt u) :=
        Real.sqrt_lt_sqrt (by positivity) h1
      rwa [Real.sqrt_sq hB_pos.le] at h2
    have hdiv_lt : B_num / Real.sqrt (Real.sqrt u) ≤ η := by
      rw [div_le_iff₀ hssu_pos]
      have h := (div_lt_iff₀ hη).mp hssu_gt
      linarith
    exact hprod_le.trans hdiv_lt
  · have hu_a : 2 * a ^ 2 + 1 ≤ u :=
      ((le_max_right _ _).trans (le_max_right 1 _)).trans hu
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [le_iff_lt_or_eq]; left
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have he1 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2)]
    have hdenom : (1 / 2 : ℝ) ≤ c * (Real.log c) ^ 2 := by
      have hlogc_sq : (1 / 4 : ℝ) ≤ (Real.log c) ^ 2 := by nlinarith
      nlinarith
    have hden_pos : 0 < u * c * (Real.log c) ^ 2 := by positivity
    rw [div_lt_iff₀ hden_pos]
    have h1 : a ^ 2 < u * (1 / 2 : ℝ) := by linarith
    have h2 : u * (1 / 2 : ℝ) ≤ u * (c * (Real.log c) ^ 2) :=
      mul_le_mul_of_nonneg_left hdenom hu_pos.le
    have hden2_pos : 0 < u * (c * (Real.log c) ^ 2) := by positivity
    have h3 : u * (c * (Real.log c) ^ 2) < u * (c * (Real.log c) ^ 2) * c := by
      nlinarith
    linarith

end Computability
