module

public import PaperLib.NumericalAnalysis.Quadrature.SimplexDirichlet
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum

/-!
# Grundmann–Möller Invariant Cubature on the Standard $n$-Simplex

Dimension-general construction, exactness theory, and Lebesgue error constant of the
Grundmann–Möller symmetric quadrature rules of arbitrary index $s \in \mathbb{N}$ (polynomial
degree $d = 2s + 1$) on the standard $n$-simplex $\Delta^n$.

## Main declarations

* `Quadrature.WeakComp`: weak compositions $\gamma \in \mathbb{N}^{n+1}$ with
  $\sum_{j=0}^n \gamma_j = k$, together with `Fintype (WeakComp n k)`, `card_weakComp`,
  `SortedWeakComp`, `permSum`, and `sum_sortedPartitions_permSum_eq_sum_weakComp`.
* `Quadrature.grundmannMollerWeight`, `Quadrature.grundmannMollerNode`,
  `Quadrature.grundmannMollerQuad`: weights, barycentric interior nodes, and quadrature functional
  of index $s$ on $\Delta^n$, with `barycentricLift_grundmannMollerNode`,
  `grundmannMollerNode_mem_stdSimplexSet`, and the unreduced shell-pair count
  `grundmannMollerNodeCount_eq_choose`.
* `Quadrature.grundmannMollerQuad_eq_setIntegral_of_totalDegree_le`: exactness of the index-$s$
  Grundmann–Möller rule for every multivariate polynomial $p \in \mathbb{R}[x_0, \dots, x_{n-1}]$
  of total degree at most $2s + 1$.
* `Quadrature.grundmannMollerWeightAbsSum`, `Quadrature.grundmannMollerLebesgueConst`: unreduced
  shell absolute weight sum and Lebesgue error factor $1 + n!\sum_{i,\gamma} |w_{n,s,i}|$ (for
  $s \ge 2$, distinct shell pairs $(i, \gamma)$ can coincide in $\Delta^n$), with
  `grundmannMollerLebesgueConst_eq_node_sum`, `grundmannMollerLebesgueConst_eq_closed_sum`,
  and concrete evaluations `grundmannMollerLebesgueConst_one_one` ($8/3$) and
  `grundmannMollerLebesgueConst_two_one` ($25/8$).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Nat Polynomial

namespace Quadrature

/-! ### Weak Compositions and Sorted-Partition Permutation Sums -/

/-- Weak compositions of $k$ into $n + 1$ nonnegative integer parts:
$\gamma \in \mathbb{N}^{n+1}$ with $\sum_{j=0}^n \gamma_j = k$. -/
@[expose] def WeakComp (n k : ℕ) : Type :=
  {γ : Fin (n + 1) → ℕ // ∑ j : Fin (n + 1), γ j = k}

private def weakCompZeroEquiv (k : ℕ) : WeakComp 0 k ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ ↦ k, by simp⟩
  left_inv γ := by
    refine Subtype.ext (funext fun j ↦ ?_)
    fin_cases j
    simpa using γ.2.symm
  right_inv _ := rfl

private def weakCompSuccEquiv (m k : ℕ) :
    WeakComp (m + 1) k ≃ Σ r : Fin (k + 1), WeakComp m (k - r) where
  toFun γ :=
    ⟨⟨γ.1 0, by
      have h0 : γ.1 0 ≤ ∑ j : Fin (m + 2), γ.1 j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      have hsum : ∑ j : Fin (m + 2), γ.1 j = k := γ.2
      exact Nat.lt_succ_of_le (by omega)⟩,
     ⟨fun i ↦ γ.1 i.succ, by
      have h : γ.1 0 + ∑ j : Fin (m + 1), (fun i ↦ γ.1 i.succ) j = k := by
        simpa [Fin.sum_univ_succ] using γ.2
      change ∑ j : Fin (m + 1), (fun i ↦ γ.1 i.succ) j = k - γ.1 0
      omega⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.1 p.2.1, by
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, p.2.2]; omega⟩
  left_inv γ := by
    refine Subtype.ext (funext fun j ↦ ?_)
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl
  right_inv := by rintro ⟨⟨r, hr⟩, ⟨γ', hγ'⟩⟩; rfl

/-- `Fintype` instance on weak compositions `WeakComp n k`. -/
@[instance_reducible] def instFintypeWeakComp : ∀ (n k : ℕ), Fintype (WeakComp n k)
  | 0, k => Fintype.ofEquiv Unit (weakCompZeroEquiv k).symm
  | m + 1, k =>
      let _ : ∀ r : Fin (k + 1), Fintype (WeakComp m (k - r)) :=
        fun r ↦ instFintypeWeakComp m (k - r)
      Fintype.ofEquiv _ (weakCompSuccEquiv m k).symm

attribute [instance] instFintypeWeakComp

private lemma sum_range_choose_add (m k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), Nat.choose (m + j) m) = Nat.choose (m + k + 1) (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + (k + 1) = m + k + 1 := by omega
    rw [h1, Nat.choose_succ_succ (m + k + 1) m, add_comm]

/-- The number of weak compositions of $k$ into $n + 1$ nonnegative parts is $\binom{n + k}{n}$.
-/
theorem card_weakComp (n k : ℕ) : Fintype.card (WeakComp n k) = Nat.choose (n + k) n := by
  induction n generalizing k with
  | zero => rw [Fintype.card_congr (weakCompZeroEquiv k)]; simp
  | succ m ih =>
    rw [Fintype.card_congr (weakCompSuccEquiv m k), Fintype.card_sigma]
    simp_rw [ih]
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ Nat.choose (m + (k - r)) m)]
    have href : (∑ r ∈ Finset.range (k + 1), Nat.choose (m + (k - r)) m) =
        ∑ j ∈ Finset.range (k + 1), Nat.choose (m + j) m := by
      rw [← Finset.sum_range_reflect (fun j ↦ Nat.choose (m + j) m) (k + 1)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 2
    have hmk : m + k + 1 = m + 1 + k := by omega
    rw [href, sum_range_choose_add, hmk]

/-- Nonincreasing (sorted) weak compositions $\beta_0 \ge \beta_1 \ge \dots \ge \beta_n$ of $k$.
-/
@[expose] def SortedWeakComp (n k : ℕ) : Type :=
  {β : WeakComp n k // Antitone β.1}

/-- `Fintype` instance on sorted weak compositions `SortedWeakComp n k`. -/
@[instance_reducible] def instFintypeSortedWeakComp (n k : ℕ) : Fintype (SortedWeakComp n k) :=
  Subtype.fintype (fun β : WeakComp n k ↦ Antitone β.1)

attribute [instance] instFintypeSortedWeakComp

/-- Sum of $g(\delta)$ over all distinct coordinate permutations $\delta = \beta \circ \sigma$ of
a tuple $\beta : \mathrm{Fin}\,(n + 1) \to \mathbb{N}$. -/
@[expose] def permSum {n : ℕ} (β : Fin (n + 1) → ℕ) (g : (Fin (n + 1) → ℕ) → ℝ) : ℝ :=
  ∑ δ ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin (n + 1)) ↦ β ∘ σ), g δ

theorem permSum_def {n : ℕ} (β : Fin (n + 1) → ℕ) (g : (Fin (n + 1) → ℕ) → ℝ) :
    permSum β g =
      ∑ δ ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin (n + 1)) ↦ β ∘ σ), g δ := rfl

/-- Partitioning weak compositions into permutation orbits of sorted partitions equates
$\sum_{\beta_0 \ge \dots \ge \beta_n} \mathrm{permSum}(\beta, g)$ with
$\sum_{\gamma \in \mathrm{WeakComp}(n, k)} g(\gamma)$. -/
theorem sum_sortedPartitions_permSum_eq_sum_weakComp (n k : ℕ)
    (g : (Fin (n + 1) → ℕ) → ℝ) :
    ∑ β : SortedWeakComp n k, permSum β.1.1 g = ∑ γ : WeakComp n k, g γ.1 := by
  classical
  let orb (β : SortedWeakComp n k) : Finset (WeakComp n k) :=
    Finset.univ.image (fun σ : Equiv.Perm (Fin (n + 1)) ↦
      ⟨β.1.1 ∘ σ, by
        have hsum : ∑ j, β.1.1 j = k := β.1.2
        simp only [Function.comp_apply, Equiv.sum_comp]; exact hsum⟩)
  have horb_val : ∀ β : SortedWeakComp n k, permSum β.1.1 g = ∑ γ ∈ orb β, g γ.1 := by
    intro β
    rw [permSum_def]
    refine Finset.sum_bij
      (fun δ hδ ↦ (⟨δ, by
        rcases Finset.mem_image.mp hδ with ⟨σ, _, rfl⟩
        have hsum : ∑ j, β.1.1 j = k := β.1.2
        simp only [Function.comp_apply, Equiv.sum_comp]; exact hsum⟩ : WeakComp n k))
      ?_ ?_ ?_ ?_
    · intro δ hδ
      rcases Finset.mem_image.mp hδ with ⟨σ, _, rfl⟩
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro γ hγ; dsimp only [orb] at hγ; rcases Finset.mem_image.mp hγ with ⟨σ, _, rfl⟩
      exact ⟨β.1.1 ∘ σ, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩, rfl⟩
    · intro δ _; rfl
  simp_rw [horb_val]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (SortedWeakComp n k))) orb := by
    intro β₁ _ β₂ _ hne
    change Disjoint (orb β₁) (orb β₂)
    rw [Finset.disjoint_left]
    intro γ hγ₁ hγ₂
    rcases Finset.mem_image.mp hγ₁ with ⟨σ₁, _, h1⟩
    rcases Finset.mem_image.mp hγ₂ with ⟨σ₂, _, h2⟩
    have hcomp : β₁.1.1 = β₂.1.1 ∘ (σ₂ * σ₁⁻¹) := by
      ext j; have h := congrFun (congrArg Subtype.val (h1.trans h2.symm)) (σ₁⁻¹ j); simpa using h
    have hant : Antitone (β₂.1.1 ∘ (σ₂ * σ₁⁻¹)) := by rw [← hcomp]; exact β₁.2
    have hant2 : Antitone (β₂.1.1 ∘ Equiv.refl (Fin (n + 1))) := β₂.2
    have heq : β₁.1.1 = β₂.1.1 := hcomp.trans (Tuple.unique_antitone hant hant2)
    exact hne (Subtype.ext (Subtype.ext heq))
  have huniv : (Finset.univ : Finset (SortedWeakComp n k)).biUnion orb = Finset.univ := by
    ext γ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    let σ := Tuple.sortDesc γ.1
    let β : SortedWeakComp n k :=
      ⟨⟨γ.1 ∘ σ, by
        have hγ2 : ∑ j, γ.1 j = k := γ.2
        simp only [Function.comp_apply, Equiv.sum_comp]; exact hγ2⟩, Tuple.antitone_sortDesc γ.1⟩
    refine ⟨β, Finset.mem_image.mpr ⟨σ⁻¹, Finset.mem_univ _, ?_⟩⟩
    refine Subtype.ext (funext fun j ↦ ?_)
    simp [β]
  rw [← Finset.sum_biUnion hdisj, huniv]

/-! ### Grundmann–Möller Weights, Nodes, and Quadrature Functional -/

/-- The $i$-th shell weight $w_{n, s, i}$ of the index-$s$ Grundmann–Möller quadrature rule on
$\Delta^n$:
\[
  w_{n, s, i} = (-1)^i\, 2^{-2s}\, \frac{(2s + 1 + n - 2i)^{2s + 1}}{i!\,(2s + 1 + n - i)!}.
\] -/
@[expose] def grundmannMollerWeight (n s i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (2 : ℝ) ^ (-(2 * (s : ℤ))) *
    (((2 * s + 1 + n - 2 * i : ℕ) : ℝ) ^ (2 * s + 1)) /
    (((i.factorial * (2 * s + 1 + n - i).factorial : ℕ) : ℝ))

theorem grundmannMollerWeight_def (n s i : ℕ) :
    grundmannMollerWeight n s i =
      (-1 : ℝ) ^ i * (2 : ℝ) ^ (-(2 * (s : ℤ))) *
        (((2 * s + 1 + n - 2 * i : ℕ) : ℝ) ^ (2 * s + 1)) /
        (((i.factorial * (2 * s + 1 + n - i).factorial : ℕ) : ℝ)) := rfl

/-- The $(i, \gamma)$-th Grundmann–Möller quadrature node in $\mathbb{R}^n$ for
$\gamma \in \mathrm{WeakComp}(n, s - i)$. -/
@[expose] def grundmannMollerNode {n : ℕ} (s i : ℕ) (γ : WeakComp n (s - i)) : Fin n → ℝ :=
  fun k ↦ (2 * (γ.1 k.succ : ℝ) + 1) / ((2 * s + 1 + n - 2 * i : ℕ) : ℝ)

theorem grundmannMollerNode_def {n : ℕ} (s i : ℕ) (γ : WeakComp n (s - i)) :
    grundmannMollerNode s i γ =
      fun k ↦ (2 * (γ.1 k.succ : ℝ) + 1) / ((2 * s + 1 + n - 2 * i : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem grundmannMollerNode_apply {n : ℕ} (s i : ℕ) (γ : WeakComp n (s - i)) (k : Fin n) :
    grundmannMollerNode s i γ k =
      (2 * (γ.1 k.succ : ℝ) + 1) / ((2 * s + 1 + n - 2 * i : ℕ) : ℝ) := rfl

/-- The index-$s$ Grundmann–Möller quadrature functional on $\Delta^n$ (exact of degree
$2s + 1$). -/
@[expose] def grundmannMollerQuad (n s : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (s + 1), grundmannMollerWeight n s i *
    ∑ γ : WeakComp n (s - i), f (grundmannMollerNode s i γ)

theorem grundmannMollerQuad_def (n s : ℕ) (f : (Fin n → ℝ) → ℝ) :
    grundmannMollerQuad n s f =
      ∑ i ∈ Finset.range (s + 1), grundmannMollerWeight n s i *
        ∑ γ : WeakComp n (s - i), f (grundmannMollerNode s i γ) := rfl

/-- Every barycentric coordinate of a Grundmann–Möller node $(i, \gamma)$ ($i \le s$) equals
$(2\gamma_j + 1) / (2s + 1 + n - 2i)$. -/
theorem barycentricLift_grundmannMollerNode {n s i : ℕ} (hi : i ≤ s)
    (γ : WeakComp n (s - i)) (j : Fin (n + 1)) :
    barycentricLift (grundmannMollerNode s i γ) j =
      (2 * (γ.1 j : ℝ) + 1) / ((2 * s + 1 + n - 2 * i : ℕ) : ℝ) := by
  refine Fin.cases ?_ (fun k ↦ rfl) j
  simp only [barycentricLift_zero, grundmannMollerNode_apply, ← Finset.sum_div]
  have hD_pos : 0 < ((2 * s + 1 + n - 2 * i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hsum_nat : γ.1 0 + ∑ k : Fin n, γ.1 k.succ = s - i := by
    have h := γ.2; rw [Fin.sum_univ_succ] at h; exact h
  have hnat : (2 * s + 1 + n - 2 * i : ℕ) =
      (2 * γ.1 0 + 1) + ∑ k : Fin n, (2 * γ.1 k.succ + 1) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ← Finset.mul_sum]
    omega
  have hreal : ((2 * s + 1 + n - 2 * i : ℕ) : ℝ) =
      (2 * (γ.1 0 : ℝ) + 1) + ∑ k : Fin n, (2 * (γ.1 k.succ : ℝ) + 1) := by exact_mod_cast hnat
  rw [one_sub_div hD_pos.ne']
  congr 1; linarith

/-- Every Grundmann–Möller node $(i, \gamma)$ with $i \le s$ lies in the standard $n$-simplex
$\Delta^n$. -/
theorem grundmannMollerNode_mem_stdSimplexSet {n s i : ℕ} (hi : i ≤ s)
    (γ : WeakComp n (s - i)) :
    grundmannMollerNode s i γ ∈ stdSimplexSet n := by
  rw [mem_stdSimplexSet_iff_nonneg_barycentricLift]
  intro j
  rw [barycentricLift_grundmannMollerNode hi]
  have hD_pos : 0 < ((2 * s + 1 + n - 2 * i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- The total number of shell-indexed node evaluations $(i, \gamma)$ ($0 \le i \le s$,
$\gamma \in \mathrm{WeakComp}(n, s - i)$) in the unreduced index-$s$ Grundmann–Möller rule on
$\Delta^n$ is $\binom{n + s + 1}{s}$. For $s \ge 2$, distinct shell pairs $(i, \gamma)$ can map
to the same point in $\Delta^n$ (e.g., barycentric coordinates $(1/2, 1/2)$ for $n = 1, s = 2$,
or $(1/3, 1/3, 1/3)$ for $n = 2, s = 3$), so this counts the unreduced shell expansion. -/
theorem grundmannMollerNodeCount_eq_choose (n s : ℕ) :
    (∑ i ∈ Finset.range (s + 1), Nat.choose (n + (s - i)) n) = Nat.choose (n + s + 1) s := by
  have href : (∑ i ∈ Finset.range (s + 1), Nat.choose (n + (s - i)) n) =
      ∑ r ∈ Finset.range (s + 1), Nat.choose (n + r) n := by
    rw [← Finset.sum_range_reflect (fun r ↦ Nat.choose (n + r) n) (s + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    congr 2
  have hsym : Nat.choose (n + s + 1) (n + 1) = Nat.choose (n + s + 1) s := by
    have h : n + s + 1 = (n + 1) + s := by omega
    rw [h, Nat.choose_symm_add]
  rw [href, sum_range_choose_add, hsym]

/-! ### Polynomial Continuation, Forward Differences, and Exactness -/

private lemma poly_eq_of_nat_eval_eq {P Q : ℝ[X]}
    (h : ∀ m : ℕ, P.eval (m : ℝ) = Q.eval (m : ℝ)) : P = Q := by
  by_contra hne
  have hinf : Set.Infinite {y : ℝ | (P - Q).IsRoot y} := by
    refine Set.infinite_of_injective_forall_mem
      (fun (a b : ℕ) hab ↦ Nat.cast_injective hab)
      (fun m : ℕ ↦ by simp [Polynomial.IsRoot, h m])
  exact sub_ne_zero.mpr hne ((P - Q).eq_zero_of_infinite_isRoot hinf)

private lemma coeff_X_add_one_pow (k m : ℕ) :
    ((Polynomial.X + 1 : ℝ[X]) ^ k).coeff m = (Nat.choose k m : ℝ) := by
  have h : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 := by simp
  rw [h, Polynomial.coeff_X_add_C_pow]; simp

private lemma natDegree_X_add_one_pow (k : ℕ) :
    ((Polynomial.X + 1 : ℝ[X]) ^ k).natDegree = k := by
  have h : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 := by simp
  rw [h, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private def powerSumPoly : ℕ → ℝ[X]
  | 0 => Polynomial.X + 1
  | p + 1 =>
      Polynomial.C (1 / ((p + 2 : ℕ) : ℝ)) *
        ((Polynomial.X + 1) ^ (p + 2) -
          ∑ u : Fin (p + 1), Polynomial.C ((Nat.choose (p + 2) u.1 : ℝ)) * powerSumPoly u.1)
decreasing_by exact Fin.is_lt _

private lemma powerSumPoly_spec (p : ℕ) :
    (∀ m : ℕ, (powerSumPoly p).eval (m : ℝ) = ∑ r ∈ Finset.range (m + 1), (r : ℝ) ^ p) ∧
    (powerSumPoly p).natDegree ≤ p + 1 ∧
    (powerSumPoly p).coeff (p + 1) = 1 / ((p + 1 : ℕ) : ℝ) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    cases p with
    | zero =>
      rw [powerSumPoly]
      refine ⟨fun m ↦ by simp, ?_, by simp [Polynomial.coeff_one]⟩
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    | succ q =>
      rw [powerSumPoly]
      set S : ℝ[X] := ∑ u : Fin (q + 1),
        Polynomial.C ((Nat.choose (q + 1 + 1) u.1 : ℝ)) * powerSumPoly u.1
      have hS_deg : S.natDegree ≤ q + 1 :=
        (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun u _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans (by have := (ih u.1 u.2).2.1; omega))
      refine ⟨fun m ↦ ?_, ?_, ?_⟩
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        rw [eval_finset_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        have htele : ((m : ℝ) + 1) ^ (q + 2) =
            ∑ r ∈ Finset.range (m + 1), (((r + 1 : ℕ) : ℝ) ^ (q + 2) - (r : ℝ) ^ (q + 2)) := by
          rw [Finset.sum_range_sub (fun r : ℕ ↦ (r : ℝ) ^ (q + 2)) (m + 1)]; simp
        have hbin : ∀ r : ℕ, (((r + 1 : ℕ) : ℝ) ^ (q + 2) - (r : ℝ) ^ (q + 2)) =
            ((Nat.choose (q + 2) (q + 1) : ℝ)) * (r : ℝ) ^ (q + 1) +
              ∑ u : Fin (q + 1), (Nat.choose (q + 2) u.1 : ℝ) * (r : ℝ) ^ u.1 := by
          intro r
          have ha := add_pow (r : ℝ) (1 : ℝ) (q + 2)
          simp only [one_pow, mul_one] at ha
          push_cast
          rw [ha, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
            add_sub_cancel_right, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
          simp only [mul_comm ((r : ℝ) ^ _)]
          ring
        have hch : (Nat.choose (q + 2) (q + 1) : ℝ) = ((q + 1 + 1 : ℕ) : ℝ) := by
          have : Nat.choose (q + 2) (q + 1) = q + 2 := Nat.choose_succ_self_right (q + 1)
          exact_mod_cast this
        have hc_ne : ((q + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [htele, Finset.sum_congr rfl fun r _ ↦ hbin r, Finset.sum_add_distrib, ← Finset.mul_sum,
          hch]
        have hS_eval : (∑ r ∈ Finset.range (m + 1), ∑ u : Fin (q + 1),
            (Nat.choose (q + 2) u.1 : ℝ) * (r : ℝ) ^ u.1) =
            ∑ u : Fin (q + 1), (Nat.choose (q + 2) u.1 : ℝ) *
              (powerSumPoly u.1).eval (m : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, (ih u.1 u.2).1 m]
        have hq12 : q + 1 + 1 = q + 2 := by omega
        rw [hq12, hS_eval]; field_simp [hc_ne]; ring
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_sub_le _ _).trans
            (max_le ((natDegree_X_add_one_pow (q + 1 + 1)).le) (hS_deg.trans (by omega))))
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_X_add_one_pow,
          Nat.choose_self, Nat.cast_one]
        have hS0 : (∑ u : Fin (q + 1),
            Polynomial.C ((Nat.choose (q + 1 + 1) u.1 : ℝ)) * powerSumPoly u.1).coeff
              (q + 1 + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : S.natDegree < q + 1 + 1)
        rw [hS0, sub_zero, mul_one]

private lemma powerSumPoly_eval_neg_one : ∀ (p : ℕ), (powerSumPoly p).eval (-1 : ℝ) = 0
  | 0 => by simp [powerSumPoly]
  | q + 1 => by
    rw [powerSumPoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      neg_add_cancel]
    rw [eval_finset_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    have hsum : (∑ u : Fin (q + 1),
        (Nat.choose (q + 1 + 1) u.1 : ℝ) * (powerSumPoly u.1).eval (-1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [powerSumPoly_eval_neg_one u.1, mul_zero]
    rw [hsum]; simp
decreasing_by exact Fin.is_lt _

private lemma powerSumPoly_step (p : ℕ) (x : ℝ) :
    (powerSumPoly p).eval x - (powerSumPoly p).eval (x - 1) = x ^ p := by
  have hpoly : (powerSumPoly p) - (powerSumPoly p).comp (Polynomial.X - 1) = Polynomial.X ^ p := by
    refine poly_eq_of_nat_eval_eq fun m ↦ ?_
    cases m with
    | zero =>
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_pow, Nat.cast_zero, zero_sub, powerSumPoly_eval_neg_one p, sub_zero]
      simpa using (powerSumPoly_spec p).1 0
    | succ m =>
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_pow, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hm1 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hm1, (powerSumPoly_spec p).1, (powerSumPoly_spec p).1, Finset.sum_range_succ]; ring
  have hx := congrArg (fun q : ℝ[X] ↦ q.eval x) hpoly
  simpa using hx

private lemma powerSumPoly_neg_nat (p M : ℕ) (hM : 1 ≤ M) :
    (powerSumPoly p).eval (-(M : ℝ)) = -∑ r ∈ Finset.Ico 1 M, (-(r : ℝ)) ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero => simp [powerSumPoly_eval_neg_one p]
  | succ k ih =>
    have hstep := powerSumPoly_step p (-((1 + k : ℕ) : ℝ))
    have hsub : -((1 + k : ℕ) : ℝ) - 1 = -((1 + (k + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [hsub] at hstep
    have h1k : 1 + (k + 1) = (1 + k) + 1 := by omega
    rw [h1k] at hstep ⊢
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hk := ih (by omega); linarith

private lemma alternating_choose_div_eq_beta (K a : ℕ) :
    (∑ l ∈ Finset.range (K + 1),
      (-1 : ℝ) ^ (K - l) * (Nat.choose K l : ℝ) / ((K - l + a + 1 : ℕ) : ℝ)) =
      ((a.factorial * K.factorial : ℕ) : ℝ) / (((a + K + 1).factorial : ℕ) : ℝ) := by
  have hint : ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ K =
      ∑ l ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ (K - l) * (Nat.choose K l : ℝ) / ((K - l + a + 1 : ℕ) : ℝ) := by
    have hbin : (fun t : ℝ ↦ t ^ a * (1 - t) ^ K) =
        fun t ↦ ∑ l ∈ Finset.range (K + 1),
          ((-1 : ℝ) ^ (K - l) * (Nat.choose K l : ℝ)) * t ^ (K - l + a) := by
      ext t
      have h1t : 1 - t = 1 + -t := sub_eq_add_neg 1 t
      rw [h1t, add_pow]; simp only [one_pow, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [neg_pow, pow_add]; ring
    rw [hbin, intervalIntegral.integral_finsetSum fun l _ ↦
      ((by fun_prop : Continuous fun t : ℝ ↦
        ((-1 : ℝ) ^ (K - l) * (Nat.choose K l : ℝ)) * t ^ (K - l + a)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpow0 : ∫ t in (0 : ℝ)..1, t ^ (K - l + a) = 1 / ((K - l + a + 1 : ℕ) : ℝ) := by
      have hb := intervalIntegral_pow_mul_one_sub_pow (K - l + a) 0
      simp only [pow_zero, mul_one, Nat.factorial_zero, add_zero] at hb
      rw [hb, Nat.factorial_succ]
      have hne : (((K - l + a).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast; field_simp [hne]
    rw [intervalIntegral.integral_const_mul, hpow0]; ring
  rw [← hint, intervalIntegral_pow_mul_one_sub_pow a K]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma comp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

private lemma sum_weakComp_succ (n m : ℕ) (f : WeakComp (n + 1) m → ℝ) :
    (∑ γ : WeakComp (n + 1) m, f γ) =
      ∑ r ∈ (Finset.range (m + 1)).attach,
        ∑ γ' : WeakComp n (m - r.1),
          f ⟨Fin.cons r.1 γ'.1, by
            have hr_le : r.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2)
            rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, γ'.2]; omega⟩ := by
  let head (γ : WeakComp (n + 1) m) : ℕ := γ.1 0
  have hmaps : ∀ γ ∈ (Finset.univ : Finset (WeakComp (n + 1) m)),
      head γ ∈ Finset.range (m + 1) := by
    intro γ _
    rw [Finset.mem_range, Nat.lt_succ_iff, ← γ.2]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr_le : r.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2)
  symm
  refine Finset.sum_bij
    (fun (γ' : WeakComp n (m - r.1)) _ ↦
      (⟨Fin.cons r.1 γ'.1, by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, γ'.2]; omega⟩ :
        WeakComp (n + 1) m))
    ?_ ?_ ?_ ?_
  · intro γ' _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · intro γ₁' _ γ₂' _ h
    refine Subtype.ext (funext fun i ↦ ?_)
    have h1 := congrFun (congrArg Subtype.val h) i.succ
    simpa using h1
  · intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨_, hr_eq⟩
    dsimp only [head] at hr_eq
    refine ⟨⟨fun i ↦ γ.1 i.succ, by
      have h : γ.1 0 + ∑ j : Fin (n + 1), (fun i ↦ γ.1 i.succ) j = m := by
        simpa [Fin.sum_univ_succ] using γ.2
      rw [hr_eq] at h
      change ∑ j : Fin (n + 1), (fun i ↦ γ.1 i.succ) j = m - r.1
      omega⟩, Finset.mem_univ _, ?_⟩
    refine Subtype.ext (funext fun j ↦ ?_)
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [hr_eq]
    · rfl
  · intro γ' _; rfl

private structure WeakCompPolyData (n : ℕ) (α : Fin (n + 1) → ℕ) where
  poly : ℝ[X]
  eval_nat : ∀ m : ℕ, poly.eval (m : ℝ) =
    ∑ γ : WeakComp n m, ∏ j : Fin (n + 1), (2 * (γ.1 j : ℝ) + 1) ^ (α j)
  deg_le : poly.natDegree ≤ n + ∑ j : Fin (n + 1), α j
  lead_coeff : poly.coeff (n + ∑ j : Fin (n + 1), α j) =
    (2 : ℝ) ^ (∑ j : Fin (n + 1), α j) * ((∏ j : Fin (n + 1), (α j).factorial : ℕ) : ℝ) /
      (((n + ∑ j : Fin (n + 1), α j).factorial : ℕ) : ℝ)
  vanish_neg : ∀ q : ℕ, 1 ≤ q → q ≤ n → poly.eval (-(q : ℝ)) = 0
  reflect_symm : ∀ x : ℝ, poly.eval (-(n : ℝ) - 1 - x) =
    (-1 : ℝ) ^ (n + ∑ j : Fin (n + 1), α j) * poly.eval x

private def buildWeakCompPoly : ∀ (n : ℕ) (α : Fin (n + 1) → ℕ),
    WeakCompPolyData n α
  | 0, α =>
    { poly := (2 * Polynomial.X + 1) ^ (α 0)
      eval_nat := fun m ↦ by
        rw [Fintype.sum_equiv (weakCompZeroEquiv m) _ (fun _ ↦ (2 * (m : ℝ) + 1) ^ (α 0))
          (fun γ ↦ by
            have h0 : γ.1 0 = m := by simpa using γ.2
            simp [h0])]
        simp
      deg_le := by
        simp only [zero_add]
        have h1 : (2 * Polynomial.X + 1 : ℝ[X]).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp)
        exact Polynomial.natDegree_pow_le.trans
          ((Nat.mul_le_mul_left (α 0) h1).trans (by simp))
      lead_coeff := by
        have hsum0 : 0 + ∑ j : Fin (0 + 1), α j = α 0 := by simp
        rw [hsum0, add_pow, Finset.sum_range_succ]
        have hzero : (∑ x ∈ Finset.range (α 0),
            (2 * Polynomial.X) ^ x * 1 ^ (α 0 - x) *
              (Nat.choose (α 0) x : ℝ[X])).coeff (α 0) = 0 := by
          rw [coeff_finset_sum]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx_lt : x < α 0 := Finset.mem_range.mp hx
          refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          have hdeg1 : (2 * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
            (Polynomial.natDegree_mul_le).trans (by simp)
          have hdeg2 : ((2 * Polynomial.X : ℝ[X]) ^ x).natDegree ≤ x :=
            Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left x hdeg1).trans (by simp))
          have hdeg3 : ((2 * Polynomial.X : ℝ[X]) ^ x * 1 ^ (α 0 - x) *
              (Nat.choose (α 0) x : ℝ[X])).natDegree ≤ x := by
            have h1 : ((2 * Polynomial.X : ℝ[X]) ^ x * 1 ^ (α 0 - x)).natDegree ≤ x :=
              (Polynomial.natDegree_mul_le).trans (by
                have h10 : (1 ^ (α 0 - x) : ℝ[X]).natDegree ≤ 0 := by simp
                omega)
            have h2 : ((Nat.choose (α 0) x : ℝ[X])).natDegree ≤ 0 := by simp
            exact (Polynomial.natDegree_mul_le).trans (by omega)
          exact hdeg3.trans_lt hx_lt
        simp only [tsub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
          Polynomial.coeff_add, hzero, zero_add]
        have h2X : ((2 * Polynomial.X : ℝ[X]) ^ (α 0)).coeff (α 0) = (2 : ℝ) ^ (α 0) := by
          have h2 : (2 * Polynomial.X : ℝ[X]) = Polynomial.C 2 * Polynomial.X := by
            simp [Polynomial.C_ofNat]
          rw [h2, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
            mul_one]
        rw [h2X]
        have hf : ((α 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        simp
        field_simp [hf]
      vanish_neg := fun q hq1 hq0 ↦ by omega
      reflect_symm := fun x ↦ by
        have hsum0 : ∑ j : Fin (0 + 1), α j = α 0 := by simp
        rw [hsum0]
        simp only [Nat.cast_zero, zero_add, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
          Polynomial.eval_one]
        have harg : 2 * (-(0 : ℝ) - 1 - x) + 1 = -(2 * x + 1) := by ring
        rw [harg, neg_pow] }
  | n + 1, α =>
    let α' : Fin (n + 1) → ℕ := fun i ↦ α i.succ
    let ih := buildWeakCompPoly n α'
    let A' : ℕ := ∑ i : Fin (n + 1), α' i
    let K : ℕ := n + A'
    let P : ℝ[X] := ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1),
      ∑ u ∈ Finset.range (α 0 + 1),
        Polynomial.C (ih.poly.coeff k * (-1 : ℝ) ^ (k - l) *
          (Nat.choose k l : ℝ) * (Nat.choose (α 0) u : ℝ) * (2 : ℝ) ^ u) *
          (Polynomial.X ^ l * powerSumPoly (k - l + u))
    have hP_def : P = ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1),
        ∑ u ∈ Finset.range (α 0 + 1),
          Polynomial.C (ih.poly.coeff k * (-1 : ℝ) ^ (k - l) *
            (Nat.choose k l : ℝ) * (Nat.choose (α 0) u : ℝ) * (2 : ℝ) ^ u) *
            (Polynomial.X ^ l * powerSumPoly (k - l + u)) := rfl
    have hP_eval : ∀ x : ℝ, P.eval x =
        ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1),
          ih.poly.coeff k * (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * x ^ l *
            ∑ u ∈ Finset.range (α 0 + 1),
              (Nat.choose (α 0) u : ℝ) * (2 : ℝ) ^ u * (powerSumPoly (k - l + u)).eval x := by
      intro x
      rw [hP_def]
      simp_rw [eval_finset_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by simp; ring
    have hP_nat : ∀ m : ℕ, P.eval (m : ℝ) =
        ∑ γ : WeakComp (n + 1) m, ∏ j : Fin (n + 2), (2 * (γ.1 j : ℝ) + 1) ^ (α j) := by
      intro m
      rw [hP_eval]
      have hbin_inner : ∀ k l : ℕ,
          (∑ u ∈ Finset.range (α 0 + 1),
            (Nat.choose (α 0) u : ℝ) * (2 : ℝ) ^ u * (powerSumPoly (k - l + u)).eval (m : ℝ)) =
            ∑ r ∈ Finset.range (m + 1), (2 * (r : ℝ) + 1) ^ (α 0) * (r : ℝ) ^ (k - l) := by
        intro k l
        simp_rw [(powerSumPoly_spec _).1 m, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h2r : (2 * (r : ℝ) + 1) ^ (α 0) =
            ∑ u ∈ Finset.range (α 0 + 1), (Nat.choose (α 0) u : ℝ) * (2 : ℝ) ^ u * (r : ℝ) ^ u := by
          rw [add_pow]; refine Finset.sum_congr rfl fun u _ ↦ by simp [mul_pow]; ring
        rw [h2r, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ by rw [pow_add]; ring
      simp_rw [hbin_inner]
      have hstep : (∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1),
          ih.poly.coeff k * (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * (m : ℝ) ^ l *
            ∑ r ∈ Finset.range (m + 1), (2 * (r : ℝ) + 1) ^ (α 0) * (r : ℝ) ^ (k - l)) =
          ∑ r ∈ Finset.range (m + 1),
            (2 * (r : ℝ) + 1) ^ (α 0) * ih.poly.eval ((m - r : ℕ) : ℝ) := by
        simp_rw [Finset.mul_sum]
        have hcomm : (∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1),
            ∑ r ∈ Finset.range (m + 1),
              ih.poly.coeff k * (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * (m : ℝ) ^ l *
                ((2 * (r : ℝ) + 1) ^ (α 0) * (r : ℝ) ^ (k - l))) =
            ∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1),
              ih.poly.coeff k * (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * (m : ℝ) ^ l *
                ((2 * (r : ℝ) + 1) ^ (α 0) * (r : ℝ) ^ (k - l)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        rw [hcomm]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hswap : (∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1),
            ih.poly.coeff k * (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * (m : ℝ) ^ l *
              ((2 * (r : ℝ) + 1) ^ (α 0) * (r : ℝ) ^ (k - l))) =
            (2 * (r : ℝ) + 1) ^ (α 0) *
              ∑ k ∈ Finset.range (K + 1), ih.poly.coeff k *
                ∑ l ∈ Finset.range (k + 1),
                  (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * (m : ℝ) ^ l * (r : ℝ) ^ (k - l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hswap]
        congr 1
        rw [Polynomial.eval_eq_sum_range' (n := K + 1) (Nat.lt_succ_of_le ih.deg_le)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [Nat.cast_sub hr_le, sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [neg_pow]; ring
      rw [hstep, sum_weakComp_succ, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ih.eval_nat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ' _ ↦ ?_
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, α']
    have hP_neg : ∀ M : ℕ, 1 ≤ M → P.eval (-(M : ℝ)) =
        (-1 : ℝ) ^ (α 0 + 1) * ∑ j ∈ Finset.range (M - 1),
          (2 * (j : ℝ) + 1) ^ (α 0) * ih.poly.eval (-((M - 1 - j : ℕ) : ℝ)) := by
      intro M hM
      rw [hP_eval]
      have hinner : ∀ k l : ℕ,
          (∑ u ∈ Finset.range (α 0 + 1),
            (Nat.choose (α 0) u : ℝ) * (2 : ℝ) ^ u * (powerSumPoly (k - l + u)).eval (-(M : ℝ))) =
            -∑ r ∈ Finset.Ico 1 M,
              (-(2 * (r : ℝ)) + 1) ^ (α 0) * (-(r : ℝ)) ^ (k - l) := by
        intro k l
        simp_rw [powerSumPoly_neg_nat _ M hM, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        have hcomm : ∀ (f : ℕ → ℕ → ℝ),
            (∑ u ∈ Finset.range (α 0 + 1), ∑ r ∈ Finset.Ico 1 M, f u r) =
              ∑ r ∈ Finset.Ico 1 M, ∑ u ∈ Finset.range (α 0 + 1), f u r :=
          fun _ ↦ Finset.sum_comm
        rw [hcomm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h2r : (-(2 * (r : ℝ)) + 1) ^ (α 0) =
            ∑ u ∈ Finset.range (α 0 + 1),
              (Nat.choose (α 0) u : ℝ) * (2 : ℝ) ^ u * (-(r : ℝ)) ^ u := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hneg2 : -(2 * (r : ℝ)) = (-1 : ℝ) * 2 * (r : ℝ) := by ring
          rw [hneg2, mul_pow, mul_pow]; ring
        rw [h2r, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ by rw [pow_add]; ring
      simp_rw [hinner, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      have hcomm2 : ∀ (f : ℕ → ℕ → ℕ → ℝ),
          (∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1), ∑ r ∈ Finset.Ico 1 M, f k l r) =
            ∑ r ∈ Finset.Ico 1 M, ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1), f k l r :=
        fun _ ↦ by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      rw [hcomm2]
      have hreidx : (∑ r ∈ Finset.Ico 1 M, ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1),
          ih.poly.coeff k * (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * (-(M : ℝ)) ^ l *
            ((-(2 * (r : ℝ)) + 1) ^ (α 0) * (-(r : ℝ)) ^ (k - l))) =
          ∑ j ∈ Finset.range (M - 1),
            (-(2 * ((j + 1 : ℕ) : ℝ)) + 1) ^ (α 0) * ih.poly.eval (-((M - 1 - j : ℕ) : ℝ)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < M - 1 := Finset.mem_range.mp hj
        have h1j : 1 + j = j + 1 := Nat.add_comm 1 j
        rw [h1j]
        have hswap : (∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1),
            ih.poly.coeff k * (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * (-(M : ℝ)) ^ l *
              ((-(2 * ((j + 1 : ℕ) : ℝ)) + 1) ^ (α 0) * (-((j + 1 : ℕ) : ℝ)) ^ (k - l))) =
            (-(2 * ((j + 1 : ℕ) : ℝ)) + 1) ^ (α 0) *
              ∑ k ∈ Finset.range (K + 1), ih.poly.coeff k *
                ∑ l ∈ Finset.range (k + 1),
                  (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * (-(M : ℝ)) ^ l *
                    (-((j + 1 : ℕ) : ℝ)) ^ (k - l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hswap]
        congr 1
        rw [Polynomial.eval_eq_sum_range' (n := K + 1) (Nat.lt_succ_of_le ih.deg_le)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        have harg : (-((M - 1 - j : ℕ) : ℝ)) = (-(M : ℝ)) + ((j + 1 : ℕ) : ℝ) := by
          have hsub_nat : M - 1 - j = M - (j + 1) := by omega
          rw [hsub_nat, Nat.cast_sub (by omega : j + 1 ≤ M)]; push_cast; ring
        rw [harg, add_pow]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have h1 : (-(M : ℝ)) ^ l = (-1 : ℝ) ^ l * (M : ℝ) ^ l := neg_pow (M : ℝ) l
        have h2 : (-((j + 1 : ℕ) : ℝ)) ^ (k - l) =
            (-1 : ℝ) ^ (k - l) * ((j + 1 : ℕ) : ℝ) ^ (k - l) := neg_pow _ (k - l)
        have hsq : (-1 : ℝ) ^ (k - l) * (-1 : ℝ) ^ (k - l) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [h1, h2]
        linear_combination (Nat.choose k l : ℝ) * (M : ℝ) ^ l * ((j + 1 : ℕ) : ℝ) ^ (k - l) *
          (-1 : ℝ) ^ l * hsq
      rw [hreidx, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsign : (-(2 * ((j + 1 : ℕ) : ℝ)) + 1) ^ (α 0) =
          (-1 : ℝ) ^ (α 0) * (2 * (j : ℝ) + 1) ^ (α 0) := by
        have : -(2 * ((j + 1 : ℕ) : ℝ)) + 1 = -(2 * (j : ℝ) + 1) := by push_cast; ring
        rw [this, neg_pow]
      rw [hsign, pow_succ]; ring
    { poly := P
      eval_nat := hP_nat
      deg_le := by
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun l hl ↦ ?_)
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun u hu ↦ ?_)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hu_le : u ≤ α 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have hS := (powerSumPoly_spec (k - l + u)).2.1
        have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X ^ l)
          (q := powerSumPoly (k - l + u))
        have hsum : n + 1 + ∑ j : Fin (n + 2), α j = K + α 0 + 1 := by
          dsimp only [K, A', α']; rw [Fin.sum_univ_succ]; omega
        rw [hsum]
        exact hmul.trans (by
          have : (Polynomial.X ^ l : ℝ[X]).natDegree ≤ l := Polynomial.natDegree_X_pow_le l; omega)
      lead_coeff := by
        have hsum : n + 1 + ∑ j : Fin (n + 2), α j = K + α 0 + 1 := by
          dsimp only [K, A', α']; rw [Fin.sum_univ_succ]; omega
        rw [hsum, hP_def]
        simp_rw [coeff_finset_sum, Polynomial.coeff_C_mul]
        have hterm : ∀ k ∈ Finset.range (K + 1), ∀ l ∈ Finset.range (k + 1),
            ∀ u ∈ Finset.range (α 0 + 1),
              (Polynomial.X ^ l * powerSumPoly (k - l + u)).coeff (K + α 0 + 1) =
                if k = K ∧ u = α 0 then 1 / ((K - l + α 0 + 1 : ℕ) : ℝ) else 0 := by
          intro k hk l hl u hu
          have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have hu_le : u ≤ α 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          by_cases hku : k = K ∧ u = α 0
          · rcases hku with ⟨rfl, rfl⟩
            have hidx : K + α 0 + 1 = l + (K - l + α 0 + 1) := by omega
            rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨rfl, rfl⟩).elim), hidx,
              Polynomial.coeff_X_pow_mul',
              ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_right l _)).elim),
              Nat.add_sub_cancel_left, (powerSumPoly_spec (K - l + α 0)).2.2]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hku h).elim)]
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X ^ l)
              (q := powerSumPoly (k - l + u))
            have hS := (powerSumPoly_spec (k - l + u)).2.1
            have : (Polynomial.X ^ l : ℝ[X]).natDegree ≤ l := Polynomial.natDegree_X_pow_le l; omega
        have hsum_collapse : (∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (k + 1),
            ∑ u ∈ Finset.range (α 0 + 1),
              ih.poly.coeff k * (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) *
                (Nat.choose (α 0) u : ℝ) * (2 : ℝ) ^ u *
                (Polynomial.X ^ l * powerSumPoly (k - l + u)).coeff (K + α 0 + 1)) =
            ih.poly.coeff K * (2 : ℝ) ^ (α 0) *
              ∑ l ∈ Finset.range (K + 1),
                (-1 : ℝ) ^ (K - l) * (Nat.choose K l : ℝ) / ((K - l + α 0 + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_eq_single K]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [Finset.sum_eq_single (α 0)]
            · rw [hterm K (Finset.mem_range.mpr (Nat.lt_succ_self K)) l hl (α 0)
                (Finset.mem_range.mpr (Nat.lt_succ_self (α 0)))]
              split_ifs with h
              · rw [Nat.choose_self, Nat.cast_one]; ring
              · exact (h ⟨rfl, rfl⟩).elim
            · intro u hu hne
              rw [hterm K (Finset.mem_range.mpr (Nat.lt_succ_self K)) l hl u hu]
              split_ifs with h
              · exact (hne h.2).elim
              · ring
            · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self (α 0)))).elim
          · intro k hk hne
            refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun u hu ↦ ?_
            rw [hterm k hk l hl u hu]
            split_ifs with h
            · exact (hne h.1).elim
            · ring
          · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self K))).elim
        rw [hsum_collapse, alternating_choose_div_eq_beta, ih.lead_coeff]
        have hK_ne : ((K.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
        have hA_eq : ∑ j : Fin (n + 2), α j = α 0 + A' := by
          dsimp only [A', α']; rw [Fin.sum_univ_succ]
        have hprod_eq : (α 0).factorial * (∏ i : Fin (n + 1), (α' i).factorial) =
            ∏ j : Fin (n + 2), (α j).factorial :=
          (Fin.prod_univ_succ (fun j : Fin (n + 2) ↦ (α j).factorial)).symm
        have hidx_eq : α 0 + K + 1 = K + α 0 + 1 := by omega
        have hKA : K = n + ∑ j : Fin (n + 1), α' j := rfl
        have hA' : A' = ∑ j : Fin (n + 1), α' j := rfl
        rw [hA_eq, pow_add, ← hprod_eq, hidx_eq, ← hKA, ← hA']
        push_cast; field_simp [hK_ne]
      vanish_neg := fun q hq1 hq2 ↦ by
        rw [hP_neg q hq1]
        have hzero : ∀ j ∈ Finset.range (q - 1),
            (2 * (j : ℝ) + 1) ^ (α 0) * ih.poly.eval (-((q - 1 - j : ℕ) : ℝ)) = 0 := by
          intro j hj; have hj_lt : j < q - 1 := Finset.mem_range.mp hj
          rw [ih.vanish_neg (q - 1 - j) (by omega) (by omega), mul_zero]
        rw [Finset.sum_eq_zero hzero, mul_zero]
      reflect_symm := fun x ↦ by
        let Q1 : ℝ[X] := P.comp (Polynomial.C (-((n + 1 : ℕ) : ℝ) - 1) - Polynomial.X)
        let Q2 : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ (n + 1 + ∑ j : Fin (n + 2), α j)) * P
        have hQ : Q1 = Q2 := by
          refine poly_eq_of_nat_eval_eq fun m ↦ ?_
          have harg : -((n + 1 : ℕ) : ℝ) - 1 - (m : ℝ) = -((m + n + 2 : ℕ) : ℝ) := by
            push_cast; ring
          simp only [Q1, Q2, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_mul, harg]
          rw [hP_neg (m + n + 2) (by omega)]
          have hsplit : (∑ j ∈ Finset.range (m + n + 2 - 1),
              (2 * (j : ℝ) + 1) ^ (α 0) * ih.poly.eval (-((m + n + 2 - 1 - j : ℕ) : ℝ))) =
              ∑ j ∈ Finset.range (m + 1),
                (2 * (j : ℝ) + 1) ^ (α 0) * ih.poly.eval (-((m + n + 1 - j : ℕ) : ℝ)) := by
            have hrange : m + n + 2 - 1 = (m + 1) + n := by omega
            rw [hrange, Finset.sum_range_add]
            have hhead : (∑ j ∈ Finset.range (m + 1),
                (2 * (j : ℝ) + 1) ^ (α 0) *
                  ih.poly.eval (-((m + 1 + n - j : ℕ) : ℝ))) =
                ∑ j ∈ Finset.range (m + 1),
                  (2 * (j : ℝ) + 1) ^ (α 0) * ih.poly.eval (-((m + n + 1 - j : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hidx1 : m + 1 + n - j = m + n + 1 - j := by omega
              rw [hidx1]
            have htail : (∑ r ∈ Finset.range n,
                (2 * ((m + 1 + r : ℕ) : ℝ) + 1) ^ (α 0) *
                  ih.poly.eval (-((m + 1 + n - (m + 1 + r) : ℕ) : ℝ))) = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hr_lt : r < n := Finset.mem_range.mp hr
              have hidx2 : m + 1 + n - (m + 1 + r) = n - r := by omega
              rw [hidx2, ih.vanish_neg (n - r) (by omega) (by omega), mul_zero]
            rw [hhead, htail, add_zero]
          rw [hsplit]
          have hrefl_terms : ∀ j ∈ Finset.range (m + 1),
              (2 * (j : ℝ) + 1) ^ (α 0) * ih.poly.eval (-((m + n + 1 - j : ℕ) : ℝ)) =
                (-1 : ℝ) ^ (n + A') *
                  ((2 * (j : ℝ) + 1) ^ (α 0) * ih.poly.eval (((m - j : ℕ) : ℝ))) := by
            intro j hj
            have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have harg2 : -((m + n + 1 - j : ℕ) : ℝ) = -(n : ℝ) - 1 - (((m - j : ℕ) : ℝ)) := by
              rw [Nat.cast_sub (by omega : j ≤ m + n + 1), Nat.cast_sub hj_le]; push_cast; ring
            rw [harg2, ih.reflect_symm]; ring
          have hP_nat_rec : P.eval (m : ℝ) =
              ∑ j ∈ Finset.range (m + 1),
                (2 * (j : ℝ) + 1) ^ (α 0) * ih.poly.eval (((m - j : ℕ) : ℝ)) := by
            rw [hP_nat m, sum_weakComp_succ,
              ← Finset.sum_attach (Finset.range (m + 1))
                (fun j ↦ (2 * (j : ℝ) + 1) ^ (α 0) * ih.poly.eval (((m - j : ℕ) : ℝ)))]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [ih.eval_nat, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ' _ ↦ ?_
            conv_lhs => rw [Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, α']
          rw [Finset.sum_congr rfl hrefl_terms, ← Finset.mul_sum, ← hP_nat_rec, ← mul_assoc]
          congr 1
          have hsum_pow : n + 1 + ∑ j : Fin (n + 2), α j = (α 0 + 1) + (n + A') := by
            dsimp only [A', α']; rw [Fin.sum_univ_succ]; omega
          rw [hsum_pow, pow_add, pow_add]; ring
        have hx := congrArg (fun q : ℝ[X] ↦ q.eval x) hQ
        simpa [Q1, Q2] using hx }

private lemma forward_diff_eval_eq_factorial_mul_coeff :
    ∀ (N : ℕ) (a : ℝ) (P : ℝ[X]), P.natDegree ≤ N →
      (∑ k ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ (N - k) * (Nat.choose N k : ℝ) * P.eval ((k : ℝ) + a)) =
        (N.factorial : ℝ) * P.coeff N
  | 0, a, P, hP => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_self, pow_zero,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_zero, zero_add, Nat.factorial_zero]
    rw [Polynomial.eq_C_of_natDegree_le_zero hP]; simp
  | N + 1, a, P, hP => by
    let ΔP : ℝ[X] := P.comp (Polynomial.X + 1) - P
    have hcomp_coeff : ∀ m : ℕ, (P.comp (Polynomial.X + 1)).coeff m =
        ∑ k ∈ Finset.range (N + 2), P.coeff k * (Nat.choose k m : ℝ) := by
      intro m
      conv_lhs => rw [Polynomial.as_sum_range' P (N + 2) (Nat.lt_succ_of_le hP)]
      rw [comp_finset_sum, coeff_finset_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.monomial_comp, Polynomial.coeff_C_mul, coeff_X_add_one_pow]
    have hΔ_deg : ΔP.natDegree ≤ N := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      simp only [ΔP, Polynomial.coeff_sub, hcomp_coeff]
      by_cases hm1 : m = N + 1
      · subst hm1
        rw [Finset.sum_eq_single (N + 1)]
        · simp
        · intro k hk hne
          have hk_lt : k < N + 1 := by have := Finset.mem_range.mp hk; omega
          rw [Nat.choose_eq_zero_of_lt hk_lt, Nat.cast_zero, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)))).elim
      · have hm_gt : N + 1 < m := by omega
        rw [Finset.sum_eq_zero fun k hk ↦ ?_, Polynomial.coeff_eq_zero_of_natDegree_lt
          (hP.trans_lt hm_gt), sub_zero]
        have hk_lt : k < m := by have := Finset.mem_range.mp hk; omega
        rw [Nat.choose_eq_zero_of_lt hk_lt, Nat.cast_zero, mul_zero]
    have hΔ_coeff : ΔP.coeff N = ((N + 1 : ℕ) : ℝ) * P.coeff (N + 1) := by
      simp only [ΔP, Polynomial.coeff_sub, hcomp_coeff]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hzero : (∑ k ∈ Finset.range N, P.coeff k * (Nat.choose k N : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero]
      rw [hzero, zero_add, Nat.choose_self, Nat.cast_one, mul_one, Nat.choose_succ_self_right]
      push_cast; ring
    have hsum_split : (∑ k ∈ Finset.range (N + 2),
        (-1 : ℝ) ^ (N + 1 - k) * (Nat.choose (N + 1) k : ℝ) * P.eval ((k : ℝ) + a)) =
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ (N - k) * (Nat.choose N k : ℝ) * ΔP.eval ((k : ℝ) + a) := by
      have hS1 : (∑ k ∈ Finset.range (N + 2),
          (-1 : ℝ) ^ (N + 1 - k) * (Nat.choose (N + 1) k : ℝ) * P.eval ((k : ℝ) + a)) =
          (-1 : ℝ) ^ (N + 1) * P.eval a +
            ∑ k ∈ Finset.range N,
              (-1 : ℝ) ^ (N - k) * ((Nat.choose N k : ℝ) + (Nat.choose N (k + 1) : ℝ)) *
                P.eval (((k + 1 : ℕ) : ℝ) + a) +
            P.eval (((N + 1 : ℕ) : ℝ) + a) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
          zero_add, tsub_self, pow_zero, Nat.choose_self, one_mul]
        have hmid : ∀ k ∈ Finset.range N,
            (-1 : ℝ) ^ (N + 1 - (k + 1)) * (Nat.choose (N + 1) (k + 1) : ℝ) *
              P.eval (((k + 1 : ℕ) : ℝ) + a) =
              (-1 : ℝ) ^ (N - k) * ((Nat.choose N k : ℝ) + (Nat.choose N (k + 1) : ℝ)) *
                P.eval (((k + 1 : ℕ) : ℝ) + a) := by
          intro k _
          have hsub : N + 1 - (k + 1) = N - k := by omega
          rw [hsub, Nat.choose_succ_succ, Nat.cast_add, add_comm]
        rw [Finset.sum_congr rfl hmid]; ring
      have hS2 : (∑ k ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ (N - k) * (Nat.choose N k : ℝ) * ΔP.eval ((k : ℝ) + a)) =
          (∑ k ∈ Finset.range N,
            (-1 : ℝ) ^ (N - k) * (Nat.choose N k : ℝ) * P.eval (((k + 1 : ℕ) : ℝ) + a) +
            P.eval (((N + 1 : ℕ) : ℝ) + a)) -
          ((-1 : ℝ) ^ N * P.eval a +
            ∑ k ∈ Finset.range N,
              (-1 : ℝ) ^ (N - (k + 1)) * (Nat.choose N (k + 1) : ℝ) *
                P.eval (((k + 1 : ℕ) : ℝ) + a)) := by
        have hΔev : ∀ k : ℕ, ΔP.eval ((k : ℝ) + a) =
            P.eval (((k + 1 : ℕ) : ℝ) + a) - P.eval ((k : ℝ) + a) := by
          intro k
          simp only [ΔP, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_one]
          congr 2; push_cast; ring
        simp_rw [hΔev, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_range_succ]; simp [tsub_self]
        · rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
            zero_add]
          ring
      rw [hS1, hS2]
      have hneg : ∀ k ∈ Finset.range N,
          (-1 : ℝ) ^ (N - (k + 1)) = -((-1 : ℝ) ^ (N - k)) := by
        intro k hk; have hk_lt : k < N := Finset.mem_range.mp hk
        have hsub : N - k = (N - (k + 1)) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have hsum_neg : (∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ (N - (k + 1)) * (Nat.choose N (k + 1) : ℝ) *
            P.eval (((k + 1 : ℕ) : ℝ) + a)) =
          -∑ k ∈ Finset.range N,
            (-1 : ℝ) ^ (N - k) * (Nat.choose N (k + 1) : ℝ) *
              P.eval (((k + 1 : ℕ) : ℝ) + a) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hneg k hk]; ring
      rw [hsum_neg, pow_succ]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]; ring
    rw [hsum_split, forward_diff_eval_eq_factorial_mul_coeff N a ΔP hΔ_deg, hΔ_coeff,
      Nat.factorial_succ]
    push_cast; ring

private lemma grundmannMollerQuad_barycentric_homog (n s : ℕ) (α : Fin (n + 1) → ℕ)
    (hα : ∑ j : Fin (n + 1), α j = 2 * s + 1) :
    grundmannMollerQuad n s
      (fun x ↦ ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α j)) =
      ∫ x in stdSimplexSet n, ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α j) := by
  rw [setIntegral_stdSimplexSet_barycentric_prod, hα]
  have hdata := buildWeakCompPoly n α
  have hdeg : hdata.poly.natDegree ≤ 2 * s + 1 + n := by
    have := hdata.deg_le; omega
  have hdiff := forward_diff_eval_eq_factorial_mul_coeff (2 * s + 1 + n)
    (-((s + n + 1 : ℕ) : ℝ)) hdata.poly hdeg
  have hrhs_diff : (((2 * s + 1 + n).factorial : ℕ) : ℝ) * hdata.poly.coeff (2 * s + 1 + n) =
      (2 : ℝ) ^ (2 * s + 1) * ((∏ j : Fin (n + 1), (α j).factorial : ℕ) : ℝ) := by
    have hlc := hdata.lead_coeff
    have hidx : n + ∑ j : Fin (n + 1), α j = 2 * s + 1 + n := by omega
    rw [hidx, hα] at hlc
    rw [hlc]
    have hden : (((2 * s + 1 + n).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hden]
  have hsplit_range : (∑ k ∈ Finset.range (2 * s + 1 + n + 1),
      (-1 : ℝ) ^ (2 * s + 1 + n - k) * (Nat.choose (2 * s + 1 + n) k : ℝ) *
        hdata.poly.eval ((k : ℝ) + (-((s + n + 1 : ℕ) : ℝ)))) =
      2 * ∑ i ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ i * (Nat.choose (2 * s + 1 + n) i : ℝ) *
          hdata.poly.eval (((s - i : ℕ) : ℝ)) := by
    have hlen : 2 * s + 1 + n + 1 = (s + 1) + n + (s + 1) := by omega
    rw [hlen, Finset.sum_range_add, Finset.sum_range_add]
    have hmid : (∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ (2 * s + 1 + n - (s + 1 + k)) *
          (Nat.choose (2 * s + 1 + n) (s + 1 + k) : ℝ) *
          hdata.poly.eval (((s + 1 + k : ℕ) : ℝ) + (-((s + n + 1 : ℕ) : ℝ)))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have harg : ((s + 1 + k : ℕ) : ℝ) + (-((s + n + 1 : ℕ) : ℝ)) = -((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk_lt.le]; push_cast; ring
      rw [harg, hdata.vanish_neg (n - k) (by omega) (by omega), mul_zero]
    have hlow : (∑ k ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ (2 * s + 1 + n - k) * (Nat.choose (2 * s + 1 + n) k : ℝ) *
          hdata.poly.eval ((k : ℝ) + (-((s + n + 1 : ℕ) : ℝ)))) =
        ∑ i ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ i * (Nat.choose (2 * s + 1 + n) i : ℝ) *
            hdata.poly.eval (((s - i : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have harg : (i : ℝ) + (-((s + n + 1 : ℕ) : ℝ)) = -(n : ℝ) - 1 - (((s - i : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hi_le]; push_cast; ring
      rw [harg, hdata.reflect_symm, hα]
      have hpow : (-1 : ℝ) ^ (2 * s + 1 + n - i) * (-1 : ℝ) ^ (n + (2 * s + 1)) = (-1 : ℝ) ^ i := by
        have h1 : 2 * s + 1 + n - i + (n + (2 * s + 1)) = 2 * (2 * s + 1 + n - i) + i := by omega
        rw [← pow_add, h1, pow_add, pow_mul]; norm_num
      calc (-1 : ℝ) ^ (2 * s + 1 + n - i) * (Nat.choose (2 * s + 1 + n) i : ℝ) *
              ((-1 : ℝ) ^ (n + (2 * s + 1)) * hdata.poly.eval (((s - i : ℕ) : ℝ)))
          = ((-1 : ℝ) ^ (2 * s + 1 + n - i) * (-1 : ℝ) ^ (n + (2 * s + 1))) *
              (Nat.choose (2 * s + 1 + n) i : ℝ) * hdata.poly.eval (((s - i : ℕ) : ℝ)) := by ring
        _ = (-1 : ℝ) ^ i * (Nat.choose (2 * s + 1 + n) i : ℝ) *
              hdata.poly.eval (((s - i : ℕ) : ℝ)) := by rw [hpow]
    have hhigh : (∑ k ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ (2 * s + 1 + n - (s + 1 + n + k)) *
          (Nat.choose (2 * s + 1 + n) (s + 1 + n + k) : ℝ) *
          hdata.poly.eval (((s + 1 + n + k : ℕ) : ℝ) + (-((s + n + 1 : ℕ) : ℝ)))) =
        ∑ i ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ i * (Nat.choose (2 * s + 1 + n) i : ℝ) *
            hdata.poly.eval (((s - i : ℕ) : ℝ)) := by
      rw [← Finset.sum_range_reflect (fun i ↦
        (-1 : ℝ) ^ i * (Nat.choose (2 * s + 1 + n) i : ℝ) *
          hdata.poly.eval (((s - i : ℕ) : ℝ))) (s + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsk : s + 1 - 1 - k = s - k := by omega
      have hsub1 : 2 * s + 1 + n - (s + 1 + n + k) = s - k := by omega
      have hch : Nat.choose (2 * s + 1 + n) (s + 1 + n + k) =
          Nat.choose (2 * s + 1 + n) (s - k) := by
        rw [← Nat.choose_symm (by omega : s + 1 + n + k ≤ 2 * s + 1 + n), hsub1]
      have harg : ((s + 1 + n + k : ℕ) : ℝ) + (-((s + n + 1 : ℕ) : ℝ)) =
          (((s - (s - k) : ℕ) : ℝ)) := by
        have : s - (s - k) = k := by omega
        rw [this]; push_cast; ring
      rw [hsk, hsub1, hch, harg]
    rw [hlow, hmid, add_zero, hhigh, ← two_mul]
  have hcomb : (∑ i ∈ Finset.range (s + 1),
      (-1 : ℝ) ^ i * (Nat.choose (2 * s + 1 + n) i : ℝ) * hdata.poly.eval (((s - i : ℕ) : ℝ))) =
      (2 : ℝ) ^ (2 * s) * ((∏ j : Fin (n + 1), (α j).factorial : ℕ) : ℝ) := by
    have h2 : 2 * ∑ i ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ i * (Nat.choose (2 * s + 1 + n) i : ℝ) * hdata.poly.eval (((s - i : ℕ) : ℝ)) =
        2 * ((2 : ℝ) ^ (2 * s) * ((∏ j : Fin (n + 1), (α j).factorial : ℕ) : ℝ)) := by
      rw [← hsplit_range, hdiff, hrhs_diff, pow_succ']; ring
    linarith
  rw [grundmannMollerQuad_def]
  have hshell : ∀ i ∈ Finset.range (s + 1),
      grundmannMollerWeight n s i *
        (∑ γ : WeakComp n (s - i),
          ∏ j : Fin (n + 1), (barycentricLift (grundmannMollerNode s i γ) j) ^ (α j)) =
        ((2 : ℝ) ^ (-(2 * (s : ℤ))) / (((2 * s + 1 + n).factorial : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ i * (Nat.choose (2 * s + 1 + n) i : ℝ) *
            hdata.poly.eval (((s - i : ℕ) : ℝ))) := by
    intro i hi
    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hbl : ∀ (γ : WeakComp n (s - i)) (j : Fin (n + 1)),
        barycentricLift (grundmannMollerNode s i γ) j =
          (2 * (γ.1 j : ℝ) + 1) / ((2 * s + 1 + n - 2 * i : ℕ) : ℝ) :=
      fun γ j ↦ barycentricLift_grundmannMollerNode hi_le γ j
    have hnode_prod : ∀ γ : WeakComp n (s - i),
        (∏ j : Fin (n + 1), (barycentricLift (grundmannMollerNode s i γ) j) ^ (α j)) =
          (∏ j : Fin (n + 1), (2 * (γ.1 j : ℝ) + 1) ^ (α j)) /
            (((2 * s + 1 + n - 2 * i : ℕ) : ℝ) ^ (2 * s + 1)) := by
      intro γ
      simp_rw [hbl, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hα]
    simp_rw [hnode_prod, ← Finset.sum_div, ← hdata.eval_nat (s - i), grundmannMollerWeight_def]
    have hD_ne : (((2 * s + 1 + n - 2 * i : ℕ) : ℝ) ^ (2 * s + 1)) ≠ 0 := by
      have : 0 < 2 * s + 1 + n - 2 * i := by omega
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr this.ne')
    have hch_fac : (Nat.choose (2 * s + 1 + n) i : ℝ) * (i.factorial : ℝ) *
        (((2 * s + 1 + n - i).factorial : ℕ) : ℝ) =
        (((2 * s + 1 + n).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ 2 * s + 1 + n)
    have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hni_ne : (((2 * s + 1 + n - i).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have htot_ne : (((2 * s + 1 + n).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hD_ne, hi_ne, hni_ne, htot_ne]
    rw [← hch_fac]; ring
  rw [Finset.sum_congr rfl hshell, ← Finset.mul_sum, hcomb]
  have hpow2 : (2 : ℝ) ^ (-(2 * (s : ℤ))) * (2 : ℝ) ^ (2 * s) = 1 := by
    have : (2 : ℝ) ^ (2 * s) = (2 : ℝ) ^ (2 * (s : ℤ)) := by norm_cast
    rw [this, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  rw [div_mul_eq_mul_div, ← mul_assoc, hpow2, one_mul]

private lemma grundmannMollerQuad_finsetSum {ι : Type*} (n s : ℕ) (S : Finset ι)
    (c : ι → ℝ) (g : ι → (Fin n → ℝ) → ℝ) :
    grundmannMollerQuad n s (fun x ↦ ∑ m ∈ S, c m * g m x) =
      ∑ m ∈ S, c m * grundmannMollerQuad n s (g m) := by
  simp only [grundmannMollerQuad_def]
  have hinner : ∀ i ∈ Finset.range (s + 1),
      grundmannMollerWeight n s i *
        (∑ γ : WeakComp n (s - i), ∑ m ∈ S, c m * g m (grundmannMollerNode s i γ)) =
      ∑ m ∈ S, c m * (grundmannMollerWeight n s i *
        ∑ γ : WeakComp n (s - i), g m (grundmannMollerNode s i γ)) := by
    intro i _
    have hcomm : (∑ γ : WeakComp n (s - i), ∑ m ∈ S, c m * g m (grundmannMollerNode s i γ)) =
        ∑ m ∈ S, ∑ γ : WeakComp n (s - i), c m * g m (grundmannMollerNode s i γ) :=
      Finset.sum_comm
    rw [hcomm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm

private lemma grundmannMollerQuad_barycentric_of_sum_le (n s : ℕ) :
    ∀ (r : ℕ) (α : Fin (n + 1) → ℕ),
      ∑ j : Fin (n + 1), α j + r = 2 * s + 1 →
      grundmannMollerQuad n s (fun x ↦ ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α j)) =
        ∫ x in stdSimplexSet n, ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α j)
  | 0, α, hα => grundmannMollerQuad_barycentric_homog n s α (by omega)
  | r + 1, α, hα => by
    let α' (j₀ : Fin (n + 1)) : Fin (n + 1) → ℕ := Function.update α j₀ (α j₀ + 1)
    have hdecomp : ∀ x : Fin n → ℝ,
        (∏ j : Fin (n + 1), (barycentricLift x j) ^ (α j)) =
          ∑ j₀ : Fin (n + 1), ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α' j₀ j) := by
      intro x
      have h1 : ∑ j₀ : Fin (n + 1), barycentricLift x j₀ = 1 := sum_barycentricLift x
      calc (∏ j : Fin (n + 1), (barycentricLift x j) ^ (α j))
          = (∑ j₀ : Fin (n + 1), barycentricLift x j₀) *
              ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α j) := by rw [h1, one_mul]
        _ = ∑ j₀ : Fin (n + 1), barycentricLift x j₀ *
              ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α j) := Finset.sum_mul _ _ _
        _ = ∑ j₀ : Fin (n + 1), ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α' j₀ j) := by
            refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
            rw [← Finset.mul_prod_erase Finset.univ
                  (fun j ↦ (barycentricLift x j) ^ (α j)) (Finset.mem_univ j₀),
                ← Finset.mul_prod_erase Finset.univ
                  (fun j ↦ (barycentricLift x j) ^ (α' j₀ j)) (Finset.mem_univ j₀)]
            simp only [α', Function.update_self, pow_succ', ← mul_assoc]
            congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
            simp [hne]
    simp_rw [hdecomp]
    have hcont : ∀ j₀ : Fin (n + 1),
        Continuous fun x : Fin n → ℝ ↦ ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α' j₀ j) := by
      intro j₀
      have hcb : Continuous (barycentricLift (n := n)) := by
        refine continuous_pi fun j ↦ ?_
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp only [barycentricLift_zero]; fun_prop
        · simp only [barycentricLift_succ]; fun_prop
      fun_prop
    have hquad_one : (fun x : Fin n → ℝ ↦
        ∑ j₀ : Fin (n + 1), ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α' j₀ j)) =
        fun x ↦ ∑ j₀ ∈ (Finset.univ : Finset (Fin (n + 1))),
          (1 : ℝ) * ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α' j₀ j) := by
      ext x; simp only [one_mul]
    have hint_eq : (∫ x in stdSimplexSet n,
        ∑ j₀ ∈ (Finset.univ : Finset (Fin (n + 1))),
          (1 : ℝ) * ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α' j₀ j)) =
        ∑ j₀ ∈ (Finset.univ : Finset (Fin (n + 1))),
          ∫ x in stdSimplexSet n,
            (1 : ℝ) * ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α' j₀ j) :=
      integral_finsetSum _ fun j₀ _ ↦
        (continuous_const.mul (hcont j₀)).continuousOn.integrableOn_compact
          (isCompact_stdSimplexSet n)
    rw [hquad_one, grundmannMollerQuad_finsetSum, hint_eq]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    simp only [one_mul]
    refine grundmannMollerQuad_barycentric_of_sum_le n s r (α' j₀) ?_
    have hsum' : ∑ j : Fin (n + 1), α' j₀ j = (∑ j : Fin (n + 1), α j) + 1 := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1))) (α' j₀) (Finset.mem_univ j₀),
        ← Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1))) α (Finset.mem_univ j₀)]
      simp only [α', Function.update_self]
      have herase : ∑ j ∈ Finset.univ.erase j₀, Function.update α j₀ (α j₀ + 1) j =
          ∑ j ∈ Finset.univ.erase j₀, α j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [hne]
      rw [herase]; ring
    omega

private def evalMonomial {n : ℕ} (d : Fin n →₀ ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, x k ^ d k

private lemma continuous_evalMonomial {n : ℕ} (d : Fin n →₀ ℕ) :
    Continuous (evalMonomial d) := by
  unfold evalMonomial
  fun_prop

private lemma finsupp_sum_le_totalDegree {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {d : Fin n →₀ ℕ} (hd : d ∈ p.support) :
    ∑ k : Fin n, d k ≤ p.totalDegree := by
  have hsum : d.sum (fun _ e ↦ e) = ∑ k : Fin n, d k :=
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
  rw [← hsum]
  exact Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m.sum fun _ e ↦ e) hd

/-- **Exactness of Grundmann–Möller cubature on the standard $n$-simplex**: for every
$n, s \in \mathbb{N}$ and every multivariate polynomial
$p \in \mathrm{MvPolynomial}\,(\mathrm{Fin}\,n)\,\mathbb{R}$ of total degree at most $2s + 1$,
\[
  Q^{\mathrm{GM}}_{n, s}(p) = \int_{\Delta^n} p(x)\,\mathrm{d}x.
\] -/
theorem grundmannMollerQuad_eq_setIntegral_of_totalDegree_le (n s : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ 2 * s + 1) :
    grundmannMollerQuad n s (fun x ↦ MvPolynomial.eval x p) =
      ∫ x in stdSimplexSet n, MvPolynomial.eval x p := by
  have heval : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) =
      fun x ↦ ∑ d ∈ p.support, p.coeff d * evalMonomial d x := by
    ext x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
  have hint_eq : (∫ x in stdSimplexSet n, ∑ d ∈ p.support, p.coeff d * evalMonomial d x) =
      ∑ d ∈ p.support, ∫ x in stdSimplexSet n, p.coeff d * evalMonomial d x :=
    integral_finsetSum _ fun d _ ↦
      (continuous_const.mul (continuous_evalMonomial d)).continuousOn.integrableOn_compact
        (isCompact_stdSimplexSet n)
  rw [heval, grundmannMollerQuad_finsetSum, hint_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hdeg_d : ∑ k : Fin n, d k ≤ 2 * s + 1 :=
    (finsupp_sum_le_totalDegree p hd).trans hp
  let α : Fin (n + 1) → ℕ := Fin.cons 0 d
  have hmon : evalMonomial d = fun x ↦ ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α j) := by
    ext x; dsimp only [evalMonomial, α]; rw [Fin.prod_univ_succ]; simp
  rw [hmon]
  refine grundmannMollerQuad_barycentric_of_sum_le n s (2 * s + 1 - ∑ k : Fin n, d k) α ?_
  have hsum_α : ∑ j : Fin (n + 1), α j = ∑ k : Fin n, d k := by simp [α, Fin.sum_univ_succ]
  omega

/-! ### Lebesgue Constant / Error Factor and Concrete Witnesses -/

/-- Sum of absolute quadrature weights across all shells of the index-$s$ Grundmann–Möller rule:
$\sum_{i=0}^s |w_{n, s, i}| \binom{n + s - i}{n}$. -/
@[expose] def grundmannMollerWeightAbsSum (n s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (s + 1),
    |grundmannMollerWeight n s i| * (Nat.choose (n + (s - i)) n : ℝ)

theorem grundmannMollerWeightAbsSum_def (n s : ℕ) :
    grundmannMollerWeightAbsSum n s =
      ∑ i ∈ Finset.range (s + 1),
        |grundmannMollerWeight n s i| * (Nat.choose (n + (s - i)) n : ℝ) := rfl

/-- Lebesgue error constant $1 + n!\sum_{x_k} |w_k|$ of the index-$s$ Grundmann–Möller rule on
$\Delta^n$. -/
@[expose] def grundmannMollerLebesgueConst (n s : ℕ) : ℝ :=
  1 + (n.factorial : ℝ) * grundmannMollerWeightAbsSum n s

theorem grundmannMollerLebesgueConst_def (n s : ℕ) :
    grundmannMollerLebesgueConst n s =
      1 + (n.factorial : ℝ) * grundmannMollerWeightAbsSum n s := rfl

/-- Node-wise expansion of `grundmannMollerLebesgueConst` as
$1 + n! \sum_{i=0}^s \sum_{\gamma \in \mathrm{WeakComp}(n, s - i)} |w_{n, s, i}|$. -/
theorem grundmannMollerLebesgueConst_eq_node_sum (n s : ℕ) :
    grundmannMollerLebesgueConst n s =
      1 + (n.factorial : ℝ) * ∑ i ∈ Finset.range (s + 1),
        ∑ _γ : WeakComp n (s - i), |grundmannMollerWeight n s i| := by
  simp only [grundmannMollerLebesgueConst_def, grundmannMollerWeightAbsSum_def,
    Finset.sum_const, Finset.card_univ, card_weakComp, nsmul_eq_mul, mul_comm]

/-- Closed-form expression for `grundmannMollerLebesgueConst`:
\[
  1 + n! \sum_{i=0}^s \frac{2^{1 - (2s + 1)} (2s + 1 - 2i + n)^{2s + 1}}
    {i!\,(2s + 1 - i + n)!} \binom{n + s - i}{n}.
\] -/
theorem grundmannMollerLebesgueConst_eq_closed_sum (n s : ℕ) :
    grundmannMollerLebesgueConst n s =
      1 + (n.factorial : ℝ) * ∑ i ∈ Finset.range (s + 1),
        (2 : ℝ) ^ (1 - (2 * (s : ℤ) + 1)) *
          (((2 * s + 1 - 2 * i + n : ℕ) : ℝ) ^ (2 * s + 1)) /
          (((i.factorial * (2 * s + 1 - i + n).factorial : ℕ) : ℝ)) *
          (Nat.choose (n + s - i) n : ℝ) := by
  simp only [grundmannMollerLebesgueConst_def, grundmannMollerWeightAbsSum_def]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have habs : |grundmannMollerWeight n s i| =
      (2 : ℝ) ^ (1 - (2 * (s : ℤ) + 1)) *
        (((2 * s + 1 - 2 * i + n : ℕ) : ℝ) ^ (2 * s + 1)) /
        (((i.factorial * (2 * s + 1 - i + n).factorial : ℕ) : ℝ)) := by
    rw [grundmannMollerWeight_def, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (zpow_pos two_pos _), abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    have hexp : -(2 * (s : ℤ)) = 1 - (2 * (s : ℤ) + 1) := by ring
    have hidx1 : 2 * s + 1 + n - 2 * i = 2 * s + 1 - 2 * i + n := by omega
    have hidx2 : 2 * s + 1 + n - i = 2 * s + 1 - i + n := by omega
    rw [hexp, hidx1, hidx2]
  have hch : n + (s - i) = n + s - i := by omega
  rw [habs, hch]

/-- Concrete witness: for $n = 1, s = 1$ (degree-$3$ rule on $[0, 1]$), the Lebesgue constant is
$8 / 3$. -/
theorem grundmannMollerLebesgueConst_one_one :
    grundmannMollerLebesgueConst 1 1 = 8 / 3 := by
  rw [grundmannMollerLebesgueConst_eq_closed_sum, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]

/-- Concrete witness: for $n = 2, s = 1$ (degree-$3$ rule on the unit triangle $\Delta^2$), the
Lebesgue constant is $25 / 8$. -/
theorem grundmannMollerLebesgueConst_two_one :
    grundmannMollerLebesgueConst 2 1 = 25 / 8 := by
  rw [grundmannMollerLebesgueConst_eq_closed_sum, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]

end Quadrature
