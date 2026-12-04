module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Computability.Complexity.SetCoverHardness.ParallelRepetition

open scoped BigOperators

/-! ## Section 1: 2-Prover 1-Round Games, Projection Games, and Parallel Repetition -/

/-- A 2-prover 1-round (2P1R) game over finite question sets `Q₁, Q₂` and finite answer
alphabets `A₁, A₂`, equipped with a joint probability distribution `dist` on question pairs
and a Boolean verification predicate `accept`. -/
structure Game (Q₁ Q₂ A₁ A₂ : Type*) [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] where
  /-- Joint probability distribution on question pairs. -/
  dist : Q₁ × Q₂ → ℝ
  /-- Question probabilities are nonnegative. -/
  dist_nonneg : ∀ q, 0 ≤ dist q
  /-- Question probabilities sum to `1`. -/
  dist_sum_eq_one : ∑ q : Q₁ × Q₂, dist q = 1
  /-- Acceptance predicate on questions and prover answers. -/
  accept : Q₁ → Q₂ → A₁ → A₂ → Bool

/-- Acceptance probability of a deterministic strategy pair `(f, g)` in a 2P1R game `G`. -/
def winProb {Q₁ Q₂ A₁ A₂ : Type*} [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (G : Game Q₁ Q₂ A₁ A₂) (f : Q₁ → A₁) (g : Q₂ → A₂) : ℝ :=
  ∑ q : Q₁ × Q₂, if G.accept q.1 q.2 (f q.1) (g q.2) then G.dist q else 0

/-- The classical value of a 2P1R game `G`, defined as the supremum of acceptance probabilities
over all deterministic strategy pairs. -/
noncomputable def val {Q₁ Q₂ A₁ A₂ : Type*} [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (G : Game Q₁ Q₂ A₁ A₂) : ℝ :=
  sSup (Set.range fun s : (Q₁ → A₁) × (Q₂ → A₂) => winProb G s.1 s.2)

private lemma winProb_nonneg_le_one {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (G : Game Q₁ Q₂ A₁ A₂) (f : Q₁ → A₁) (g : Q₂ → A₂) :
    0 ≤ winProb G f g ∧ winProb G f g ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro q _
    split_ifs
    · exact G.dist_nonneg q
    · exact le_rfl
  · calc
      winProb G f g ≤ ∑ q : Q₁ × Q₂, G.dist q := by
        apply Finset.sum_le_sum
        intro q _
        split_ifs
        · exact le_rfl
        · exact G.dist_nonneg q
      _ = 1 := G.dist_sum_eq_one

private lemma val_le_one {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (G : Game Q₁ Q₂ A₁ A₂) : val G ≤ 1 := by
  unfold val
  by_cases h : (Set.range fun s : (Q₁ → A₁) × (Q₂ → A₂) => winProb G s.1 s.2).Nonempty
  · apply csSup_le h
    rintro _ ⟨s, rfl⟩
    exact (winProb_nonneg_le_one G s.1 s.2).2
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    norm_num

/-- A 2P1R game has value `1` if and only if there exists a deterministic strategy pair that
is accepted on every question pair in the support of `G.dist`. -/
theorem val_eq_one_iff {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (G : Game Q₁ Q₂ A₁ A₂) :
    val G = 1 ↔
      ∃ (f : Q₁ → A₁) (g : Q₂ → A₂),
        ∀ q : Q₁ × Q₂, 0 < G.dist q → G.accept q.1 q.2 (f q.1) (g q.2) = true := by
  constructor
  · intro hval
    set S := Set.range (fun s : (Q₁ → A₁) × (Q₂ → A₂) => winProb G s.1 s.2)
    have hfin : S.Finite := Set.finite_range _
    have hne : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have : val G = 0 := by simp [val, S, h]
      linarith
    have hmem : val G ∈ S := hfin.isClosed.csSup_mem hne hfin.bddAbove
    rw [hval] at hmem
    rcases hmem with ⟨⟨f, g⟩, hfg⟩
    refine ⟨f, g, fun q hq => ?_⟩
    have hsum :
        ∑ q' : Q₁ × Q₂,
          (G.dist q' - if G.accept q'.1 q'.2 (f q'.1) (g q'.2) then G.dist q' else 0) = 0 := by
      rw [Finset.sum_sub_distrib, G.dist_sum_eq_one]
      change 1 - winProb G f g = 0
      linarith
    have hnonneg : ∀ q' ∈ (Finset.univ : Finset (Q₁ × Q₂)),
        0 ≤ G.dist q' - if G.accept q'.1 q'.2 (f q'.1) (g q'.2) then G.dist q' else 0 := by
      intro q' _
      split_ifs <;> linarith [G.dist_nonneg q']
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum q (Finset.mem_univ q)
    cases hacc : G.accept q.1 q.2 (f q.1) (g q.2)
    · simp [hacc] at hzero
      linarith
    · rfl
  · rintro ⟨f, g, hfg⟩
    have hwin : winProb G f g = 1 := by
      rw [winProb, ← G.dist_sum_eq_one]
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases eq_or_lt_of_le (G.dist_nonneg q) with hq | hq
      · simp [← hq]
      · simp [hfg q hq]
    refine le_antisymm (val_le_one G) ?_
    rw [← hwin]
    exact le_csSup (Set.finite_range _).bddAbove ⟨(f, g), rfl⟩

/-- A projection (Label Cover) 2P1R game: for every question pair `(q₁, q₂)`, Prover 1's answer
`a₁` determines a unique accepting answer `proj q₁ q₂ a₁` for Prover 2. -/
structure ProjectionGame (Q₁ Q₂ A₁ A₂ : Type*)
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] where
  /-- Joint probability distribution on question pairs. -/
  dist : Q₁ × Q₂ → ℝ
  /-- Question probabilities are nonnegative. -/
  dist_nonneg : ∀ q, 0 ≤ dist q
  /-- Question probabilities sum to `1`. -/
  dist_sum_eq_one : ∑ q : Q₁ × Q₂, dist q = 1
  /-- Projection constraint map from Prover 1's answer to Prover 2's answer. -/
  proj : Q₁ → Q₂ → A₁ → A₂

/-- Underlying 2P1R game of a projection game. -/
def ProjectionGame.toGame {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [DecidableEq A₂]
    (P : ProjectionGame Q₁ Q₂ A₁ A₂) : Game Q₁ Q₂ A₁ A₂ where
  dist := P.dist
  dist_nonneg := P.dist_nonneg
  dist_sum_eq_one := P.dist_sum_eq_one
  accept q₁ q₂ a₁ a₂ := decide (P.proj q₁ q₂ a₁ = a₂)

/-- The `k`-fold parallel repetition `G^k` of a 2P1R game `G`, where `k` independent question
pairs are drawn and all `k` coordinates must be simultaneously accepted. -/
def parallelRep {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (G : Game Q₁ Q₂ A₁ A₂) (k : ℕ) :
    Game (Fin k → Q₁) (Fin k → Q₂) (Fin k → A₁) (Fin k → A₂) where
  dist q := ∏ i : Fin k, G.dist (q.1 i, q.2 i)
  dist_nonneg q := Finset.prod_nonneg (fun i _ => G.dist_nonneg (q.1 i, q.2 i))
  dist_sum_eq_one := by
    let e : ((Fin k → Q₁) × (Fin k → Q₂)) ≃ (Fin k → Q₁ × Q₂) :=
      ⟨fun q i => (q.1 i, q.2 i), fun q => (fun i => (q i).1, fun i => (q i).2),
        fun _ => rfl, fun _ => rfl⟩
    have h := e.sum_comp (fun q : Fin k → Q₁ × Q₂ => ∏ i : Fin k, G.dist (q i))
    have hprod := Fintype.prod_sum (fun (_ : Fin k) (q : Q₁ × Q₂) => G.dist q)
    simpa [e, G.dist_sum_eq_one] using h.trans hprod.symm
  accept q₁ q₂ a₁ a₂ := decide (∀ i : Fin k, G.accept (q₁ i) (q₂ i) (a₁ i) (a₂ i) = true)

/-- The `k`-fold parallel repetition of a projection game, preserving the projection property
coordinatewise. -/
def projParallelRep {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (P : ProjectionGame Q₁ Q₂ A₁ A₂) (k : ℕ) :
    ProjectionGame (Fin k → Q₁) (Fin k → Q₂) (Fin k → A₁) (Fin k → A₂) where
  dist q := ∏ i : Fin k, P.dist (q.1 i, q.2 i)
  dist_nonneg q := Finset.prod_nonneg (fun i _ => P.dist_nonneg (q.1 i, q.2 i))
  dist_sum_eq_one := by
    let e : ((Fin k → Q₁) × (Fin k → Q₂)) ≃ (Fin k → Q₁ × Q₂) :=
      ⟨fun q i => (q.1 i, q.2 i), fun q => (fun i => (q i).1, fun i => (q i).2),
        fun _ => rfl, fun _ => rfl⟩
    have h := e.sum_comp (fun q : Fin k → Q₁ × Q₂ => ∏ i : Fin k, P.dist (q i))
    have hprod := Fintype.prod_sum (fun (_ : Fin k) (q : Q₁ × Q₂) => P.dist q)
    simpa [e, P.dist_sum_eq_one] using h.trans hprod.symm
  proj q₁ q₂ a₁ i := P.proj (q₁ i) (q₂ i) (a₁ i)

private lemma projParallelRep_toGame {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [DecidableEq A₂]
    (P : ProjectionGame Q₁ Q₂ A₁ A₂) (k : ℕ) :
    (projParallelRep P k).toGame = parallelRep P.toGame k := by
  cases P
  simp only [projParallelRep, ProjectionGame.toGame, parallelRep, Game.mk.injEq, true_and]
  funext q₁ q₂ a₁ a₂
  simp [funext_iff]

private lemma winProb_parallelRep_prodStrat {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (G : Game Q₁ Q₂ A₁ A₂) (f : Q₁ → A₁) (g : Q₂ → A₂) (k : ℕ) :
    winProb (parallelRep G k) (fun q₁ i => f (q₁ i)) (fun q₂ i => g (q₂ i)) =
      (winProb G f g) ^ k := by
  let F : Q₁ × Q₂ → ℝ := fun q => if G.accept q.1 q.2 (f q.1) (g q.2) then G.dist q else 0
  let e : ((Fin k → Q₁) × (Fin k → Q₂)) ≃ (Fin k → Q₁ × Q₂) :=
    ⟨fun q i => (q.1 i, q.2 i), fun q => (fun i => (q i).1, fun i => (q i).2),
      fun _ => rfl, fun _ => rfl⟩
  have hterm :
      ∀ q : (Fin k → Q₁) × (Fin k → Q₂),
        (if (parallelRep G k).accept q.1 q.2 (fun i => f (q.1 i)) (fun i => g (q.2 i)) then
          (parallelRep G k).dist q else 0) = ∏ i : Fin k, F (e q i) := by
    intro q
    simp only [parallelRep, F, e, decide_eq_true_eq]
    split_ifs with h
    · symm
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [h i]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hsum :
      winProb (parallelRep G k) (fun q₁ i => f (q₁ i)) (fun q₂ i => g (q₂ i)) =
        ∑ q : (Fin k → Q₁) × (Fin k → Q₂), ∏ i : Fin k, F (e q i) := by
    unfold winProb
    exact Finset.sum_congr rfl fun q _ => hterm q
  have h := e.sum_comp (fun q : Fin k → Q₁ × Q₂ => ∏ i : Fin k, F (q i))
  have hprod := Fintype.prod_sum (fun (_ : Fin k) (q : Q₁ × Q₂) => F q)
  rw [hsum, h, ← hprod]
  simp [F, winProb]

/-- Supermultiplicativity of game value under parallel repetition: `(val G)^k ≤ val (G^k)`. -/
theorem val_pow_le_val_parallelRep {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (G : Game Q₁ Q₂ A₁ A₂) (k : ℕ) :
    (val G) ^ k ≤ val (parallelRep G k) := by
  by_cases hne : Nonempty ((Q₁ → A₁) × (Q₂ → A₂))
  · classical
    have := hne
    obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ
      (fun s : (Q₁ → A₁) × (Q₂ → A₂) => winProb G s.1 s.2) Finset.univ_nonempty
    have hval : val G = winProb G s.1 s.2 := by
      apply le_antisymm
      · apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨t, rfl⟩
        exact hs t (Finset.mem_univ t)
      · exact le_csSup (Set.finite_range _).bddAbove ⟨s, rfl⟩
    rw [hval, ← winProb_parallelRep_prodStrat]
    exact le_csSup (Set.finite_range _).bddAbove
      ⟨(fun q₁ i => s.1 (q₁ i), fun q₂ i => s.2 (q₂ i)), rfl⟩
  · cases k with
    | zero =>
      simp only [pow_zero]
      have hwin : winProb (parallelRep G 0)
          (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) = 1 := by
        simp [winProb, parallelRep]
      exact hwin ▸ le_csSup (Set.finite_range _).bddAbove
        ⟨(fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i), rfl⟩
    | succ m =>
      have hval0 : val G = 0 := by
        have hempty : Set.range (fun s : (Q₁ → A₁) × (Q₂ → A₂) => winProb G s.1 s.2) = ∅ := by
          rw [Set.range_eq_empty_iff]
          exact not_nonempty_iff.mp hne
        simp [val, hempty]
      rw [hval0, zero_pow (Nat.succ_ne_zero m)]
      refine Real.sSup_nonneg ?_
      rintro _ ⟨s, rfl⟩
      exact (winProb_nonneg_le_one _ s.1 s.2).1

/-! ## Section 2: Spectral Operator Norm and Parallel Repetition Bounds -/

/-- A finite real matrix `M` has Euclidean (`L² → L²`) operator norm bounded by `c ≥ 0` if
`‖M x‖₂² ≤ c² ‖x‖₂²` for all vectors `x`. -/
def HasOpNormBound {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ x : J → ℝ, ∑ i : I, (∑ j : J, M i j * x j) ^ 2 ≤ c ^ 2 * ∑ j : J, (x j) ^ 2

/-- Coordinatewise tensor product of a `k`-tuple of real matrices. -/
def tensorProd {I J : Type*} {k : ℕ} (M : Fin k → Matrix I J ℝ) :
    Matrix (Fin k → I) (Fin k → J) ℝ :=
  fun i j => ∏ t : Fin k, M t (i t) (j t)

private lemma hasOpNormBound_kronecker {I₁ J₁ I₂ J₂ : Type*}
    [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    {A : Matrix I₁ J₁ ℝ} {B : Matrix I₂ J₂ ℝ} {c₁ c₂ : ℝ}
    (hA : HasOpNormBound A c₁) (hB : HasOpNormBound B c₂) :
    HasOpNormBound (Matrix.kroneckerMap (· * ·) A B) (c₁ * c₂) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun x => ?_⟩
  let y : J₁ → I₂ → ℝ := fun j₁ i₂ => ∑ j₂ : J₂, B i₂ j₂ * x (j₁, j₂)
  have hinner : ∀ (i₁ : I₁) (i₂ : I₂),
      ∑ j : J₁ × J₂, Matrix.kroneckerMap (· * ·) A B (i₁, i₂) j * x j =
        ∑ j₁ : J₁, A i₁ j₁ * y j₁ i₂ := by
    intro i₁ i₂
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    simp only [y, Matrix.kroneckerMap_apply, Finset.mul_sum, mul_assoc]
  calc
    ∑ i : I₁ × I₂, (∑ j : J₁ × J₂, Matrix.kroneckerMap (· * ·) A B i j * x j) ^ 2
        = ∑ i₁ : I₁, ∑ i₂ : I₂, (∑ j₁ : J₁, A i₁ j₁ * y j₁ i₂) ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
          rw [hinner i₁ i₂]
    _ = ∑ i₂ : I₂, ∑ i₁ : I₁, (∑ j₁ : J₁, A i₁ j₁ * y j₁ i₂) ^ 2 := Finset.sum_comm
    _ ≤ ∑ i₂ : I₂, c₁ ^ 2 * ∑ j₁ : J₁, (y j₁ i₂) ^ 2 :=
          Finset.sum_le_sum fun i₂ _ => hA.2 (fun j₁ => y j₁ i₂)
    _ = c₁ ^ 2 * ∑ i₂ : I₂, ∑ j₁ : J₁, (y j₁ i₂) ^ 2 := (Finset.mul_sum ..).symm
    _ = c₁ ^ 2 * ∑ j₁ : J₁, ∑ i₂ : I₂, (y j₁ i₂) ^ 2 := by rw [Finset.sum_comm]
    _ ≤ c₁ ^ 2 * ∑ j₁ : J₁, c₂ ^ 2 * ∑ j₂ : J₂, (x (j₁, j₂)) ^ 2 := by
          gcongr with j₁ _
          exact hB.2 (fun j₂ => x (j₁, j₂))
    _ = (c₁ * c₂) ^ 2 * ∑ j : J₁ × J₂, (x j) ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
          ring


private def finConsEquiv (α : Type*) (k : ℕ) : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun t => f t.succ)
  left_inv := fun ⟨a, b⟩ => by
    ext <;> simp
  right_inv f := by
    ext t
    exact Fin.cases (by simp) (fun _ => by simp) t

private lemma hasOpNormBound_of_equiv {I J I' J' : Type*}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {M : Matrix I J ℝ} {N : Matrix I' J' ℝ} {c : ℝ}
    (eI : I' ≃ I) (eJ : J' ≃ J)
    (hMN : ∀ i' j', M (eI i') (eJ j') = N i' j')
    (hN : HasOpNormBound N c) :
    HasOpNormBound M c := by
  refine ⟨hN.1, fun x => ?_⟩
  have h_lhs :
      ∑ i : I, (∑ j : J, M i j * x j) ^ 2 =
      ∑ i' : I', (∑ j' : J', N i' j' * x (eJ j')) ^ 2 := by
    rw [← eI.sum_comp]
    refine Finset.sum_congr rfl fun i' _ => ?_
    congr 1
    rw [← eJ.sum_comp]
    exact Finset.sum_congr rfl fun j' _ => by rw [hMN i' j']
  have h_rhs : ∑ j' : J', (x (eJ j')) ^ 2 = ∑ j : J, (x j) ^ 2 :=
    eJ.sum_comp (fun j => (x j) ^ 2)
  rw [h_lhs, ← h_rhs]
  exact hN.2 (fun j' => x (eJ j'))

/-- Submultiplicativity of the Euclidean operator norm under `k`-fold tensor products. -/
lemma HasOpNormBound.tensorProd {I J : Type*} [Fintype I] [Fintype J] {k : ℕ}
    {M : Fin k → Matrix I J ℝ} {c : Fin k → ℝ}
    (hM : ∀ t : Fin k, HasOpNormBound (M t) (c t)) :
    HasOpNormBound (tensorProd M) (∏ t : Fin k, c t) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun x => ?_⟩
    simp [ParallelRepetition.tensorProd]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    refine hasOpNormBound_of_equiv (finConsEquiv I k) (finConsEquiv J k) ?_
      (hasOpNormBound_kronecker (hM 0) (ih (fun t => hM t.succ)))
    intro p q
    simp [ParallelRepetition.tensorProd, Fin.prod_univ_succ, finConsEquiv,
      Matrix.kroneckerMap_apply]

private lemma hasOpNormBound_bilinear_le {I J : Type*} [Fintype I] [Fintype J]
    {M : Matrix I J ℝ} {c : ℝ} (hM : HasOpNormBound M c)
    (u : I → ℝ) (v : J → ℝ)
    (hu : ∑ i : I, (u i) ^ 2 ≤ 1) (hv : ∑ j : J, (v j) ^ 2 ≤ 1) :
    ∑ i : I, ∑ j : J, u i * M i j * v j ≤ c := by
  have hrew : ∑ i : I, ∑ j : J, u i * M i j * v j =
      ∑ i : I, u i * ∑ j : J, M i j * v j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => ∑ j : J, M i j * v j)
  have hMv : ∑ i : I, (∑ j : J, M i j * v j) ^ 2 ≤ c ^ 2 := by
    calc ∑ i : I, (∑ j : J, M i j * v j) ^ 2
        ≤ c ^ 2 * ∑ j : J, (v j) ^ 2 := hM.2 v
      _ ≤ c ^ 2 * 1 := by gcongr
      _ = c ^ 2 := mul_one _
  have hMv_nonneg : 0 ≤ ∑ i : I, (∑ j : J, M i j * v j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ i : I, ∑ j : J, u i * M i j * v j) ^ 2 ≤ c ^ 2 := by
    rw [hrew]
    calc (∑ i : I, u i * ∑ j : J, M i j * v j) ^ 2
        ≤ (∑ i : I, (u i) ^ 2) * ∑ i : I, (∑ j : J, M i j * v j) ^ 2 := hcs
      _ ≤ 1 * c ^ 2 := mul_le_mul hu hMv hMv_nonneg zero_le_one
      _ = c ^ 2 := one_mul _
  nlinarith [hM.1, hsq]

/-- Normalized bipartite game operator `M_G` of a 2P1R game `G`, indexed by `(Q₁ × A₁)` and
`(Q₂ × A₂)`. -/
noncomputable def normGameMatrix {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (G : Game Q₁ Q₂ A₁ A₂) : Matrix (Q₁ × A₁) (Q₂ × A₂) ℝ :=
  fun p q =>
    if G.accept p.1 q.1 p.2 q.2 then
      G.dist (p.1, q.1) /
        Real.sqrt ((∑ q₂ : Q₂, G.dist (p.1, q₂)) * (∑ q₁ : Q₁, G.dist (q₁, q.1)))
    else 0

private lemma val_le_of_hasOpNormBound {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    {G : Game Q₁ Q₂ A₁ A₂} {c : ℝ} (hG : HasOpNormBound (normGameMatrix G) c) :
    val G ≤ c := by
  classical
  unfold val
  rcases (Set.range fun s : (Q₁ → A₁) × (Q₂ → A₂) => winProb G s.1 s.2).eq_empty_or_nonempty with
    he | hne
  · simp [he, hG.1]
  · refine csSup_le hne ?_
    rintro _ ⟨⟨f, g⟩, rfl⟩
    dsimp only
    let m₁ : Q₁ → ℝ := fun q₁ => ∑ q₂ : Q₂, G.dist (q₁, q₂)
    let m₂ : Q₂ → ℝ := fun q₂ => ∑ q₁ : Q₁, G.dist (q₁, q₂)
    have hm₁ : ∀ q₁, 0 ≤ m₁ q₁ := fun q₁ => Finset.sum_nonneg fun q₂ _ => G.dist_nonneg (q₁, q₂)
    have hm₂ : ∀ q₂, 0 ≤ m₂ q₂ := fun q₂ => Finset.sum_nonneg fun q₁ _ => G.dist_nonneg (q₁, q₂)
    let u : Q₁ × A₁ → ℝ := fun p => if p.2 = f p.1 then Real.sqrt (m₁ p.1) else 0
    let v : Q₂ × A₂ → ℝ := fun q => if q.2 = g q.1 then Real.sqrt (m₂ q.1) else 0
    have hu : ∑ p : Q₁ × A₁, (u p) ^ 2 ≤ 1 := by
      have hsum : ∑ p : Q₁ × A₁, (u p) ^ 2 = 1 := by
        rw [Fintype.sum_prod_type]
        calc
          ∑ q₁ : Q₁, ∑ a₁ : A₁, (u (q₁, a₁)) ^ 2
              = ∑ q₁ : Q₁, (Real.sqrt (m₁ q₁)) ^ 2 := by
                refine Finset.sum_congr rfl fun q₁ _ => ?_
                simp [u]
          _ = ∑ q₁ : Q₁, m₁ q₁ := by
                refine Finset.sum_congr rfl fun q₁ _ => Real.sq_sqrt (hm₁ q₁)
          _ = ∑ q : Q₁ × Q₂, G.dist q := by
                rw [Fintype.sum_prod_type]
          _ = 1 := G.dist_sum_eq_one
      linarith
    have hv : ∑ q : Q₂ × A₂, (v q) ^ 2 ≤ 1 := by
      have hsum : ∑ q : Q₂ × A₂, (v q) ^ 2 = 1 := by
        rw [Fintype.sum_prod_type]
        calc
          ∑ q₂ : Q₂, ∑ a₂ : A₂, (v (q₂, a₂)) ^ 2
              = ∑ q₂ : Q₂, (Real.sqrt (m₂ q₂)) ^ 2 := by
                refine Finset.sum_congr rfl fun q₂ _ => ?_
                simp [v]
          _ = ∑ q₂ : Q₂, m₂ q₂ := by
                refine Finset.sum_congr rfl fun q₂ _ => Real.sq_sqrt (hm₂ q₂)
          _ = ∑ q₁ : Q₁, ∑ q₂ : Q₂, G.dist (q₁, q₂) := Finset.sum_comm
          _ = ∑ q : Q₁ × Q₂, G.dist q := (Fintype.sum_prod_type _).symm
          _ = 1 := G.dist_sum_eq_one
      linarith
    have hbilin :
        winProb G f g = ∑ p : Q₁ × A₁, ∑ q : Q₂ × A₂, u p * normGameMatrix G p q * v q := by
      unfold winProb
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      have hinner :
          ∑ a₁ : A₁, ∑ q : Q₂ × A₂, u (q₁, a₁) * normGameMatrix G (q₁, a₁) q * v q =
            ∑ q₂ : Q₂,
              Real.sqrt (m₁ q₁) * normGameMatrix G (q₁, f q₁) (q₂, g q₂) * Real.sqrt (m₂ q₂) := by
        calc
          ∑ a₁ : A₁, ∑ q : Q₂ × A₂, u (q₁, a₁) * normGameMatrix G (q₁, a₁) q * v q
              = ∑ q : Q₂ × A₂,
                  Real.sqrt (m₁ q₁) * normGameMatrix G (q₁, f q₁) q * v q := by
                rw [Finset.sum_eq_single (f q₁)]
                · simp [u]
                · intro a₁ _ ha₁
                  simp [u, ha₁]
                · intro h
                  exact (h (Finset.mem_univ _)).elim
          _ = ∑ q₂ : Q₂, ∑ a₂ : A₂,
                Real.sqrt (m₁ q₁) * normGameMatrix G (q₁, f q₁) (q₂, a₂) * v (q₂, a₂) :=
                Fintype.sum_prod_type _
          _ = ∑ q₂ : Q₂,
                Real.sqrt (m₁ q₁) * normGameMatrix G (q₁, f q₁) (q₂, g q₂) *
                  Real.sqrt (m₂ q₂) := by
                refine Finset.sum_congr rfl fun q₂ _ => ?_
                rw [Finset.sum_eq_single (g q₂)]
                · simp [v]
                · intro a₂ _ ha₂
                  simp [v, ha₂]
                · intro h
                  exact (h (Finset.mem_univ _)).elim
      rw [hinner]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      unfold normGameMatrix
      split_ifs with hacc
      · by_cases hm₁0 : m₁ q₁ = 0
        · have hle : G.dist (q₁, q₂) ≤ m₁ q₁ :=
            Finset.single_le_sum (fun x _ => G.dist_nonneg (q₁, x)) (Finset.mem_univ q₂)
          have hd0 : G.dist (q₁, q₂) = 0 := by linarith [G.dist_nonneg (q₁, q₂)]
          simp [hd0, hm₁0]
        · by_cases hm₂0 : m₂ q₂ = 0
          · have hle : G.dist (q₁, q₂) ≤ m₂ q₂ :=
              Finset.single_le_sum (fun x _ => G.dist_nonneg (x, q₂)) (Finset.mem_univ q₁)
            have hd0 : G.dist (q₁, q₂) = 0 := by linarith [G.dist_nonneg (q₁, q₂)]
            simp [hd0, hm₂0]
          · have hs₁ : Real.sqrt (m₁ q₁) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hm₁ q₁) (Ne.symm hm₁0)))
            have hs₂ : Real.sqrt (m₂ q₂) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hm₂ q₂) (Ne.symm hm₂0)))
            change G.dist (q₁, q₂) =
              Real.sqrt (m₁ q₁) * (G.dist (q₁, q₂) / Real.sqrt (m₁ q₁ * m₂ q₂)) *
                Real.sqrt (m₂ q₂)
            rw [Real.sqrt_mul (hm₁ q₁)]
            field_simp [hs₁, hs₂]
      · simp
    rw [hbilin]
    exact hasOpNormBound_bilinear_le hG u v hu hv

/-- Spectral parallel repetition theorem: if the normalized game operator of `G` has operator
norm at most `1 - ε`, then the `k`-fold parallel repetition satisfies
`val (G^k) ≤ (1 - ε)^k`. -/
theorem spectral_parallel_repetition {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (G : Game Q₁ Q₂ A₁ A₂) (ε : ℝ) (k : ℕ)
    (hG : HasOpNormBound (normGameMatrix G) (1 - ε)) :
    val (parallelRep G k) ≤ (1 - ε) ^ k := by
  apply val_le_of_hasOpNormBound
  have hT : HasOpNormBound (tensorProd (fun _ : Fin k => normGameMatrix G)) ((1 - ε) ^ k) := by
    have h := HasOpNormBound.tensorProd (M := fun _ : Fin k => normGameMatrix G)
      (c := fun _ : Fin k => 1 - ε) (fun _ => hG)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  let e₁ : (Fin k → Q₁) × (Fin k → A₁) ≃ (Fin k → Q₁ × A₁) :=
    ⟨fun p i => (p.1 i, p.2 i), fun p => (fun i => (p i).1, fun i => (p i).2),
      fun _ => rfl, fun _ => rfl⟩
  let e₂ : (Fin k → Q₂) × (Fin k → A₂) ≃ (Fin k → Q₂ × A₂) :=
    ⟨fun q i => (q.1 i, q.2 i), fun q => (fun i => (q i).1, fun i => (q i).2),
      fun _ => rfl, fun _ => rfl⟩
  have hEq : ∀ p q, normGameMatrix (parallelRep G k) p q =
      tensorProd (fun _ : Fin k => normGameMatrix G) (e₁ p) (e₂ q) := by
    intro p q
    by_cases hacc : ∀ i : Fin k, G.accept (p.1 i) (q.1 i) (p.2 i) (q.2 i) = true
    · simp only [normGameMatrix, parallelRep, tensorProd, e₁, e₂, Equiv.coe_fn_mk,
        hacc, implies_true, decide_true, ↓reduceIte]
      rw [Finset.prod_div_distrib]
      congr 1
      have hnonneg : ∀ i : Fin k,
          0 ≤ (∑ q₂ : Q₂, G.dist (p.1 i, q₂)) * (∑ q₁ : Q₁, G.dist (q₁, q.1 i)) :=
        fun i => mul_nonneg (Finset.sum_nonneg fun _ _ => G.dist_nonneg _)
          (Finset.sum_nonneg fun _ _ => G.dist_nonneg _)
      rw [← Fintype.prod_sum (fun (i : Fin k) (q₂ : Q₂) => G.dist (p.1 i, q₂)),
        ← Fintype.prod_sum (fun (i : Fin k) (q₁ : Q₁) => G.dist (q₁, q.1 i)),
        ← Finset.prod_mul_distrib,
        Real.sqrt_eq_iff_eq_sq (Finset.prod_nonneg fun i _ => hnonneg i)
          (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _),
        ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (Real.sq_sqrt (hnonneg i)).symm
    · obtain ⟨i, hi⟩ := not_forall.mp hacc
      simp only [normGameMatrix, parallelRep, tensorProd, e₁, e₂, Equiv.coe_fn_mk,
        hacc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  refine ⟨hT.1, fun x => ?_⟩
  have hbound := hT.2 (x ∘ e₂.symm)
  rw [← e₁.sum_comp, ← e₂.sum_comp] at hbound
  simpa only [← e₂.sum_comp, Function.comp_apply, Equiv.symm_apply_apply, ← hEq] using hbound

/-- A 2-prover XOR game over finite question sets `Q₁, Q₂`, where both provers output a bit and
win if the XOR of their answers equals `target q₁ q₂`. -/
structure XorGame (Q₁ Q₂ : Type*) [Fintype Q₁] [Fintype Q₂] where
  /-- Joint probability distribution on question pairs. -/
  dist : Q₁ × Q₂ → ℝ
  /-- Question probabilities are nonnegative. -/
  dist_nonneg : ∀ q, 0 ≤ dist q
  /-- Question probabilities sum to `1`. -/
  dist_sum_eq_one : ∑ q : Q₁ × Q₂, dist q = 1
  /-- Target XOR bit for each question pair. -/
  target : Q₁ → Q₂ → Bool

/-- Underlying 2P1R game of an XOR game. -/
def XorGame.toGame {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (X : XorGame Q₁ Q₂) : Game Q₁ Q₂ Bool Bool where
  dist := X.dist
  dist_nonneg := X.dist_nonneg
  dist_sum_eq_one := X.dist_sum_eq_one
  accept q₁ q₂ a₁ a₂ := decide (xor a₁ a₂ = X.target q₁ q₂)

private noncomputable def questionMatrix {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (X : XorGame Q₁ Q₂) : Matrix Q₁ Q₂ ℝ :=
  fun q₁ q₂ =>
    X.dist (q₁, q₂) /
      Real.sqrt ((∑ y : Q₂, X.dist (q₁, y)) * (∑ x : Q₁, X.dist (x, q₂)))

/-- Normalized signed bias matrix of an XOR game. -/
noncomputable def XorGame.biasMatrix {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (X : XorGame Q₁ Q₂) : Matrix Q₁ Q₂ ℝ :=
  fun q₁ q₂ =>
    (if X.target q₁ q₂ then (-1 : ℝ) else 1) *
      (X.dist (q₁, q₂) /
        Real.sqrt ((∑ y : Q₂, X.dist (q₁, y)) * (∑ x : Q₁, X.dist (x, q₂))))

private lemma hasOpNormBound_questionMatrix_one {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (X : XorGame Q₁ Q₂) : HasOpNormBound (questionMatrix X) 1 := by
  refine ⟨zero_le_one, fun x => ?_⟩
  rw [one_pow, one_mul]
  let m₁ : Q₁ → ℝ := fun q₁ => ∑ y : Q₂, X.dist (q₁, y)
  let m₂ : Q₂ → ℝ := fun q₂ => ∑ y : Q₁, X.dist (y, q₂)
  have hm₁ : ∀ q₁, 0 ≤ m₁ q₁ := fun q₁ => Finset.sum_nonneg fun y _ => X.dist_nonneg _
  have hm₂ : ∀ q₂, 0 ≤ m₂ q₂ := fun q₂ => Finset.sum_nonneg fun y _ => X.dist_nonneg _
  have hfactor : ∀ q₁ q₂,
      questionMatrix X q₁ q₂ * x q₂ =
        Real.sqrt (X.dist (q₁, q₂) / m₁ q₁) *
          (Real.sqrt (X.dist (q₁, q₂) / m₂ q₂) * x q₂) := by
    intro q₁ q₂
    have h1 : 0 ≤ X.dist (q₁, q₂) / m₁ q₁ := div_nonneg (X.dist_nonneg _) (hm₁ q₁)
    rw [← mul_assoc, ← Real.sqrt_mul h1, div_mul_div_comm,
      Real.sqrt_div (mul_self_nonneg _), Real.sqrt_mul_self (X.dist_nonneg _)]
    rfl
  calc
    ∑ q₁ : Q₁, (∑ q₂ : Q₂, questionMatrix X q₁ q₂ * x q₂) ^ 2
        = ∑ q₁ : Q₁, (∑ q₂ : Q₂, Real.sqrt (X.dist (q₁, q₂) / m₁ q₁) *
            (Real.sqrt (X.dist (q₁, q₂) / m₂ q₂) * x q₂)) ^ 2 := by
          simp_rw [hfactor]
    _ ≤ ∑ q₁ : Q₁, (∑ q₂ : Q₂, Real.sqrt (X.dist (q₁, q₂) / m₁ q₁) ^ 2) *
          (∑ q₂ : Q₂, (Real.sqrt (X.dist (q₁, q₂) / m₂ q₂) * x q₂) ^ 2) := by
          refine Finset.sum_le_sum fun q₁ _ => ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ ∑ q₁ : Q₁, 1 * ∑ q₂ : Q₂, (X.dist (q₁, q₂) / m₂ q₂) * x q₂ ^ 2 := by
          refine Finset.sum_le_sum fun q₁ _ => ?_
          have hsum1 : ∑ q₂ : Q₂, Real.sqrt (X.dist (q₁, q₂) / m₁ q₁) ^ 2 ≤ 1 := by
            simp_rw [Real.sq_sqrt (div_nonneg (X.dist_nonneg _) (hm₁ q₁))]
            rw [← Finset.sum_div]
            change m₁ q₁ / m₁ q₁ ≤ 1
            by_cases h : m₁ q₁ = 0 <;> simp [h]
          have hsum2 : ∑ q₂ : Q₂, (Real.sqrt (X.dist (q₁, q₂) / m₂ q₂) * x q₂) ^ 2 =
              ∑ q₂ : Q₂, (X.dist (q₁, q₂) / m₂ q₂) * x q₂ ^ 2 := by
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            rw [mul_pow, Real.sq_sqrt (div_nonneg (X.dist_nonneg _) (hm₂ q₂))]
          rw [hsum2]
          exact mul_le_mul_of_nonneg_right hsum1
            (Finset.sum_nonneg fun q₂ _ =>
              mul_nonneg (div_nonneg (X.dist_nonneg _) (hm₂ q₂)) (sq_nonneg _))
    _ = ∑ q₂ : Q₂, (∑ q₁ : Q₁, X.dist (q₁, q₂) / m₂ q₂) * x q₂ ^ 2 := by
          simp_rw [one_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [Finset.sum_mul]
    _ ≤ ∑ q₂ : Q₂, 1 * x q₂ ^ 2 := by
          refine Finset.sum_le_sum fun q₂ _ => ?_
          have hsum2 : ∑ q₁ : Q₁, X.dist (q₁, q₂) / m₂ q₂ ≤ 1 := by
            rw [← Finset.sum_div]
            change m₂ q₂ / m₂ q₂ ≤ 1
            by_cases h : m₂ q₂ = 0 <;> simp [h]
          exact mul_le_mul_of_nonneg_right hsum2 (sq_nonneg _)
    _ = ∑ q₂ : Q₂, x q₂ ^ 2 := by simp_rw [one_mul]

private lemma xor_fourier_term_le {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (X : XorGame Q₁ Q₂) {β : ℝ} (hβ : HasOpNormBound X.biasMatrix β)
    (k : ℕ) (S : Finset (Fin k))
    (f : (Fin k → Q₁) → (Fin k → Bool)) (g : (Fin k → Q₂) → (Fin k → Bool)) :
    ∑ q : (Fin k → Q₁) × (Fin k → Q₂),
      (∏ i : Fin k, X.dist (q.1 i, q.2 i)) *
        (∏ i ∈ S,
          (if f q.1 i then (-1 : ℝ) else 1) *
          (if g q.2 i then (-1 : ℝ) else 1) *
          (if X.target (q.1 i) (q.2 i) then (-1 : ℝ) else 1)) ≤
      β ^ S.card := by
  let p₁ : Q₁ → ℝ := fun x => ∑ y : Q₂, X.dist (x, y)
  let p₂ : Q₂ → ℝ := fun y => ∑ x : Q₁, X.dist (x, y)
  have hp₁_nonneg : ∀ x : Q₁, 0 ≤ p₁ x :=
    fun x => Finset.sum_nonneg fun y _ => X.dist_nonneg (x, y)
  have hp₂_nonneg : ∀ y : Q₂, 0 ≤ p₂ y :=
    fun y => Finset.sum_nonneg fun x _ => X.dist_nonneg (x, y)
  have hp₁_sum : ∑ x : Q₁, p₁ x = 1 := by
    simpa [p₁, Fintype.sum_prod_type] using X.dist_sum_eq_one
  have hp₂_sum : ∑ y : Q₂, p₂ y = 1 := by
    simpa [p₂, Fintype.sum_prod_type_right] using X.dist_sum_eq_one
  let M : Fin k → Matrix Q₁ Q₂ ℝ := fun i => if i ∈ S then X.biasMatrix else questionMatrix X
  let c : Fin k → ℝ := fun i => if i ∈ S then β else 1
  have hM : HasOpNormBound (tensorProd M) (∏ i : Fin k, c i) := by
    apply HasOpNormBound.tensorProd
    intro i
    by_cases hi : i ∈ S
    · simpa [M, c, hi] using hβ
    · simpa [M, c, hi] using hasOpNormBound_questionMatrix_one X
  have hc_prod : (∏ i : Fin k, c i) = β ^ S.card := by
    simp [c]
  rw [hc_prod] at hM
  let u : (Fin k → Q₁) → ℝ := fun q₁ =>
    (∏ i ∈ S, if f q₁ i then (-1 : ℝ) else 1) * ∏ i : Fin k, Real.sqrt (p₁ (q₁ i))
  let v : (Fin k → Q₂) → ℝ := fun q₂ =>
    (∏ i ∈ S, if g q₂ i then (-1 : ℝ) else 1) * ∏ i : Fin k, Real.sqrt (p₂ (q₂ i))
  have hu : ∑ q₁ : Fin k → Q₁, (u q₁) ^ 2 ≤ 1 := by
    have hsq : ∀ q₁ : Fin k → Q₁, (u q₁) ^ 2 = ∏ i : Fin k, p₁ (q₁ i) := by
      intro q₁
      simp only [u, mul_pow, ← Finset.prod_pow]
      have h1 : ∏ i ∈ S, (if f q₁ i = true then (-1 : ℝ) else 1) ^ 2 = 1 :=
        Finset.prod_eq_one fun i _ => by cases f q₁ i <;> norm_num
      have h2 : ∀ i : Fin k, (Real.sqrt (p₁ (q₁ i))) ^ 2 = p₁ (q₁ i) :=
        fun i => Real.sq_sqrt (hp₁_nonneg (q₁ i))
      simp [h2]
    simp_rw [hsq]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (x : Q₁) => p₁ x)]
    simp [hp₁_sum]
  have hv : ∑ q₂ : Fin k → Q₂, (v q₂) ^ 2 ≤ 1 := by
    have hsq : ∀ q₂ : Fin k → Q₂, (v q₂) ^ 2 = ∏ i : Fin k, p₂ (q₂ i) := by
      intro q₂
      simp only [v, mul_pow, ← Finset.prod_pow]
      have h1 : ∏ i ∈ S, (if g q₂ i = true then (-1 : ℝ) else 1) ^ 2 = 1 :=
        Finset.prod_eq_one fun i _ => by cases g q₂ i <;> norm_num
      have h2 : ∀ i : Fin k, (Real.sqrt (p₂ (q₂ i))) ^ 2 = p₂ (q₂ i) :=
        fun i => Real.sq_sqrt (hp₂_nonneg (q₂ i))
      simp [h2]
    simp_rw [hsq]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (y : Q₂) => p₂ y)]
    simp [hp₂_sum]
  have hcancel : ∀ (x : Q₁) (y : Q₂),
      Real.sqrt (p₁ x) * (X.dist (x, y) / Real.sqrt (p₁ x * p₂ y)) * Real.sqrt (p₂ y) =
        X.dist (x, y) := by
    intro x y
    by_cases h0 : X.dist (x, y) = 0
    · simp [h0]
    · have hpos : 0 < X.dist (x, y) := lt_of_le_of_ne (X.dist_nonneg (x, y)) (Ne.symm h0)
      have h1 : 0 < p₁ x := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun b _ => X.dist_nonneg (x, b)) (Finset.mem_univ y))
      have h2 : 0 < p₂ y := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun a _ => X.dist_nonneg (a, y)) (Finset.mem_univ x))
      rw [Real.sqrt_mul (le_of_lt h1)]
      have hs1 : Real.sqrt (p₁ x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
      have hs2 : Real.sqrt (p₂ y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2)
      field_simp
  have hterm : ∀ (q₁ : Fin k → Q₁) (q₂ : Fin k → Q₂),
      (∏ i : Fin k, X.dist (q₁ i, q₂ i)) *
        (∏ i ∈ S,
          (if f q₁ i then (-1 : ℝ) else 1) *
          (if g q₂ i then (-1 : ℝ) else 1) *
          (if X.target (q₁ i) (q₂ i) then (-1 : ℝ) else 1)) =
      u q₁ * tensorProd M q₁ q₂ * v q₂ := by
    intro q₁ q₂
    have hcoord : ∀ i : Fin k,
        Real.sqrt (p₁ (q₁ i)) * M i (q₁ i) (q₂ i) * Real.sqrt (p₂ (q₂ i)) =
          (if i ∈ S then (if X.target (q₁ i) (q₂ i) then (-1 : ℝ) else 1) else 1) *
            X.dist (q₁ i, q₂ i) := by
      intro i
      by_cases hi : i ∈ S
      · simp only [M, hi, ↓reduceIte, XorGame.biasMatrix]
        calc
          Real.sqrt (p₁ (q₁ i)) *
              ((if X.target (q₁ i) (q₂ i) then (-1 : ℝ) else 1) *
                (X.dist (q₁ i, q₂ i) / Real.sqrt (p₁ (q₁ i) * p₂ (q₂ i)))) *
              Real.sqrt (p₂ (q₂ i))
            = (if X.target (q₁ i) (q₂ i) then (-1 : ℝ) else 1) *
              (Real.sqrt (p₁ (q₁ i)) *
                (X.dist (q₁ i, q₂ i) / Real.sqrt (p₁ (q₁ i) * p₂ (q₂ i))) *
                Real.sqrt (p₂ (q₂ i))) := by ring
          _ = (if X.target (q₁ i) (q₂ i) then (-1 : ℝ) else 1) * X.dist (q₁ i, q₂ i) := by
              rw [hcancel]
      · simp only [M, hi, ↓reduceIte, questionMatrix, one_mul]
        exact hcancel (q₁ i) (q₂ i)
    have hprod_eq :
        (∏ i : Fin k, Real.sqrt (p₁ (q₁ i))) * tensorProd M q₁ q₂ *
          (∏ i : Fin k, Real.sqrt (p₂ (q₂ i))) =
        (∏ i ∈ S, if X.target (q₁ i) (q₂ i) then (-1 : ℝ) else 1) *
          (∏ i : Fin k, X.dist (q₁ i, q₂ i)) := by
      simp only [tensorProd, ← Finset.prod_mul_distrib, hcoord]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter]
      simp
    simp only [Finset.prod_mul_distrib, u, v]
    linear_combination -((∏ i ∈ S, if f q₁ i = true then (-1 : ℝ) else 1) *
      (∏ i ∈ S, if g q₂ i = true then (-1 : ℝ) else 1)) * hprod_eq
  rw [Fintype.sum_prod_type]
  simp_rw [hterm]
  exact hasOpNormBound_bilinear_le hM u v hu hv

/-- Spectral parallel repetition theorem for XOR games: if the normalized bias matrix of `X` has
operator norm at most `β`, then `val (X^k) ≤ ((1 + β) / 2)^k`. -/
theorem xor_parallel_repetition {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (X : XorGame Q₁ Q₂) (β : ℝ) (k : ℕ)
    (hβ : HasOpNormBound X.biasMatrix β) :
    val (parallelRep X.toGame k) ≤ ((1 + β) / 2) ^ k := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨f, g⟩, rfl⟩
  let t : ((Fin k → Q₁) × (Fin k → Q₂)) → Fin k → ℝ := fun q i =>
    (if f q.1 i then (-1 : ℝ) else 1) *
    (if g q.2 i then (-1 : ℝ) else 1) *
    (if X.target (q.1 i) (q.2 i) then (-1 : ℝ) else 1)
  have h_ind : ∀ (a b c : Bool),
      (if xor a b = c then (1 : ℝ) else 0) =
        ((if a then (-1 : ℝ) else 1) * (if b then (-1 : ℝ) else 1) *
          (if c then (-1 : ℝ) else 1) + 1) / 2 := by
    intro a b c
    cases a <;> cases b <;> cases c <;> norm_num
  have h_term : ∀ q : (Fin k → Q₁) × (Fin k → Q₂),
      (if (parallelRep X.toGame k).accept q.1 q.2 (f q.1) (g q.2) then
        (parallelRep X.toGame k).dist q else 0) =
      (1 / 2 ^ k) * ∑ S : Finset (Fin k),
        (∏ i : Fin k, X.dist (q.1 i, q.2 i)) * (∏ i ∈ S, t q i) := by
    intro q
    have hprod_ind :
        (if (parallelRep X.toGame k).accept q.1 q.2 (f q.1) (g q.2) then (1 : ℝ) else 0) =
          ∏ i : Fin k,
            (if xor (f q.1 i) (g q.2 i) = X.target (q.1 i) (q.2 i) then (1 : ℝ) else 0) := by
      by_cases h : ∀ i : Fin k, xor (f q.1 i) (g q.2 i) = X.target (q.1 i) (q.2 i)
      · simp [parallelRep, XorGame.toGame, h]
      · push Not at h
        rcases h with ⟨i₀, hi₀⟩
        have hacc : (parallelRep X.toGame k).accept q.1 q.2 (f q.1) (g q.2) = false := by
          simp only [parallelRep, XorGame.toGame, decide_eq_true_eq, decide_eq_false_iff_not,
              not_forall]
          exact ⟨i₀, hi₀⟩
        rw [hacc]
        simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    have h1 :
        (if (parallelRep X.toGame k).accept q.1 q.2 (f q.1) (g q.2) then
          (parallelRep X.toGame k).dist q else 0) =
        (∏ i : Fin k, X.dist (q.1 i, q.2 i)) *
          (if (parallelRep X.toGame k).accept q.1 q.2 (f q.1) (g q.2) then (1 : ℝ) else 0) := by
      split_ifs <;> simp [parallelRep, XorGame.toGame]
    rw [h1, hprod_ind]
    have h2 :
        (∏ i : Fin k,
          (if xor (f q.1 i) (g q.2 i) = X.target (q.1 i) (q.2 i) then (1 : ℝ) else 0)) =
        (1 / 2 ^ k) * ∑ S : Finset (Fin k), ∏ i ∈ S, t q i := by
      simp_rw [h_ind, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [div_eq_mul_inv, mul_comm, one_div]
      congr 1
      have h_prod : (∏ i : Fin k, (t q i + 1)) = ∑ S : Finset (Fin k), ∏ i ∈ S, t q i := by
        simpa [Finset.powerset_univ] using
          (Finset.prod_add (fun i : Fin k => t q i) (fun _ : Fin k => (1 : ℝ)) Finset.univ)
      exact h_prod
    rw [h2, ← mul_assoc, mul_comm (∏ i : Fin k, X.dist (q.1 i, q.2 i)) (1 / 2 ^ k),
      mul_assoc, Finset.mul_sum]
  calc
    winProb (parallelRep X.toGame k) f g
        = ∑ q : (Fin k → Q₁) × (Fin k → Q₂),
            (1 / 2 ^ k) * ∑ S : Finset (Fin k),
              (∏ i : Fin k, X.dist (q.1 i, q.2 i)) * (∏ i ∈ S, t q i) := by
          simp only [winProb, h_term]
    _ = (1 / 2 ^ k) * ∑ S : Finset (Fin k),
          ∑ q : (Fin k → Q₁) × (Fin k → Q₂),
            (∏ i : Fin k, X.dist (q.1 i, q.2 i)) * (∏ i ∈ S, t q i) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / 2 ^ k) * ∑ S : Finset (Fin k), β ^ S.card := by
          gcongr with S
          exact xor_fourier_term_le X hβ k S f g
    _ = (1 / 2 ^ k) * (1 + β) ^ k := by
          congr 1
          have hsum : ∑ S : Finset (Fin k), β ^ S.card = ∏ _ : Fin k, (β + 1) := by
            simpa [Finset.powerset_univ] using
              (Finset.prod_add (fun _ : Fin k => β) (fun _ : Fin k => (1 : ℝ)) Finset.univ).symm
          rw [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_comm]
    _ = ((1 + β) / 2) ^ k := by
          rw [div_pow]
          ring

/-- The CHSH XOR game: uniform question pairs in `Bool × Bool` with target `q₁ && q₂`. -/
noncomputable def chshGame : XorGame Bool Bool where
  dist _ := (1 : ℝ) / 4
  dist_nonneg _ := by norm_num
  dist_sum_eq_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
  target q₁ q₂ := q₁ && q₂

private lemma hasOpNormBound_biasMatrix_chsh :
    HasOpNormBound chshGame.biasMatrix (1 / Real.sqrt 2) := by
  refine ⟨by positivity, fun x => ?_⟩
  have hsqrt : Real.sqrt (((1 : ℝ) / 4 + 1 / 4) * (1 / 4 + 1 / 4)) = 1 / 2 := by
    have h : ((1 : ℝ) / 4 + 1 / 4) * (1 / 4 + 1 / 4) = (1 / 2) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  have hsq : ((1 : ℝ) / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  simp only [Fintype.sum_bool, XorGame.biasMatrix, chshGame, Bool.and_self, Bool.and_false,
    Bool.false_and, ↓reduceIte, Bool.false_eq_true, hsqrt, hsq]
  exact le_of_eq (by ring)

/-- Concrete exponential decay under parallel repetition for the CHSH game:
`val (CHSH^k) ≤ ((1 + 1 / √2) / 2)^k`. -/
theorem val_parallelRep_chsh_le (k : ℕ) :
    val (parallelRep chshGame.toGame k) ≤ ((1 + 1 / Real.sqrt 2) / 2) ^ k :=
  xor_parallel_repetition chshGame (1 / Real.sqrt 2) k hasOpNormBound_biasMatrix_chsh

/-! ## Section 3: Gap-Amplified Label Cover Reduction from 3SAT -/

/-- A 3-CNF formula on `n` Boolean variables and `m` clauses, where each clause contains three
distinct variables paired with literal signs. -/
structure DistinctCNF3 (n m : ℕ) where
  /-- Each clause specifies three `(variable, sign)` literals. -/
  clauses : Fin m → Fin 3 → Fin n × Bool
  /-- The three variables occurring in each clause are pairwise distinct. -/
  distinct_vars : ∀ j : Fin m, Function.Injective (fun t : Fin 3 => (clauses j t).1)

/-- Normalization of the Clause-Variable question distribution for any non-empty 3-CNF formula
with distinct variables per clause. -/
lemma clauseVarGame_dist_sum {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m) :
    ∑ p : Fin m × Fin n,
      (if ∃ t : Fin 3, (φ.clauses p.1 t).1 = p.2 then (1 : ℝ) / (3 * m) else 0) = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ j : Fin m,
      (∑ v : Fin n, if ∃ t : Fin 3, (φ.clauses j t).1 = v then (1 : ℝ) / (3 * m) else 0) =
        3 * ((1 : ℝ) / (3 * m)) := by
    intro j
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun v : Fin n => ∃ t : Fin 3, (φ.clauses j t).1 = v) =
        Finset.univ.image (fun t : Fin 3 => (φ.clauses j t).1) := by
      ext v
      simp
    rw [hset, Finset.sum_const, Finset.card_image_of_injective _ (φ.distinct_vars j)]
    simp
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  field_simp

/-- The canonical Clause-Variable Label Cover projection game associated with a 3-CNF formula:
Prover 1 receives a clause `j` and outputs a satisfying local literal assignment
`a : { a : Fin 3 → Bool // ∃ t, a t = true }`; Prover 2 receives one of the three variables `v`
in clause `j` and outputs a Boolean assignment consistent with Prover 1's projection. -/
noncomputable def clauseVarGame {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m) :
    ProjectionGame (Fin m) (Fin n) { a : Fin 3 → Bool // ∃ t : Fin 3, a t = true } Bool where
  dist p := if ∃ t : Fin 3, (φ.clauses p.1 t).1 = p.2 then (1 : ℝ) / (3 * m) else 0
  dist_nonneg p := by
    split_ifs
    · positivity
    · exact le_rfl
  dist_sum_eq_one := clauseVarGame_dist_sum hm φ
  proj j v a :=
    if h : ∃ t : Fin 3, (φ.clauses j t).1 = v then
      (a.1 h.choose == (φ.clauses j h.choose).2)
    else false

/-- Completeness of the 3SAT-to-Label-Cover reduction: every satisfiable 3-CNF formula yields a
Clause-Variable projection game of value `1`. -/
theorem clauseVarGame_completeness {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m)
    (hsat : ∃ σ : Fin n → Bool, ∀ j : Fin m, ∃ t : Fin 3, σ (φ.clauses j t).1 = (φ.clauses j t).2) :
    val (clauseVarGame hm φ).toGame = 1 := by
  rw [val_eq_one_iff]
  rcases hsat with ⟨σ, hσ⟩
  refine ⟨fun j => ⟨fun t => (σ (φ.clauses j t).1 == (φ.clauses j t).2), ?_⟩, σ, ?_⟩
  · rcases hσ j with ⟨t, ht⟩
    exact ⟨t, by simp [ht]⟩
  · rintro ⟨j, v⟩ hq
    have h : ∃ t : Fin 3, (φ.clauses j t).1 = v := by
      by_contra hne
      simp [ProjectionGame.toGame, clauseVarGame, hne] at hq
    simp only [ProjectionGame.toGame, clauseVarGame, dite_eq_left h, decide_eq_true_eq]
    rw [h.choose_spec]
    cases σ v <;> cases (φ.clauses j h.choose).2 <;> rfl

/-- Soundness of the 3SAT-to-Label-Cover reduction: if every assignment satisfies at most a
`1 - δ` fraction of the clauses of `φ`, then the Clause-Variable projection game has value at
most `1 - δ / 3`. -/
theorem clauseVarGame_soundness {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m) (δ : ℝ)
    (hunsat : ∀ σ : Fin n → Bool,
      ((Finset.univ.filter fun j : Fin m =>
        decide (∃ t : Fin 3, σ (φ.clauses j t).1 = (φ.clauses j t).2) = true).card : ℝ) / m ≤
        1 - δ) :
    val (clauseVarGame hm φ).toGame ≤ 1 - δ / 3 := by
  apply csSup_le
  · exact ⟨_, ⟨(fun _ => ⟨fun _ => true, ⟨0, rfl⟩⟩, fun _ => false), rfl⟩⟩
  rintro _ ⟨⟨f, g⟩, rfl⟩
  have hdiff : 1 - winProb (clauseVarGame hm φ).toGame f g =
      ∑ j : Fin m, ∑ v : Fin n,
        if (clauseVarGame hm φ).toGame.accept j v (f j) (g v) then 0
        else (clauseVarGame hm φ).toGame.dist (j, v) := by
    rw [← (clauseVarGame hm φ).toGame.dist_sum_eq_one, winProb, ← Finset.sum_sub_distrib,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  let S : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m =>
      decide (∃ t : Fin 3, g (φ.clauses j t).1 = (φ.clauses j t).2) = true
  have hloss : ∀ j ∈ Sᶜ,
      (1 : ℝ) / (3 * m) ≤
        ∑ v : Fin n,
          if (clauseVarGame hm φ).toGame.accept j v (f j) (g v) then 0
          else (clauseVarGame hm φ).toGame.dist (j, v) := by
    intro j hj
    have hj' : ¬ ∃ t : Fin 3, g (φ.clauses j t).1 = (φ.clauses j t).2 := by
      simpa [S] using hj
    obtain ⟨t₀, ht₀⟩ := (f j).2
    let v₀ : Fin n := (φ.clauses j t₀).1
    have hex : ∃ t : Fin 3, (φ.clauses j t).1 = v₀ := ⟨t₀, rfl⟩
    have hchoose : hex.choose = t₀ := φ.distinct_vars j hex.choose_spec
    have hacc : (clauseVarGame hm φ).toGame.accept j v₀ (f j) (g v₀) = false := by
      simp only [ProjectionGame.toGame, clauseVarGame, one_div, mul_inv_rev, hex, ↓reduceDIte,
          hchoose, ht₀, Bool.true_beq, decide_eq_false_iff_not]
      intro heq
      exact hj' ⟨t₀, heq.symm⟩
    have hdist : (clauseVarGame hm φ).toGame.dist (j, v₀) = (1 : ℝ) / (3 * m) := by
      simp [ProjectionGame.toGame, clauseVarGame, hex]
    have hle := Finset.single_le_sum
      (f := fun v : Fin n =>
        if (clauseVarGame hm φ).toGame.accept j v (f j) (g v) then (0 : ℝ)
        else (clauseVarGame hm φ).toGame.dist (j, v))
      (fun v _ => by
        split_ifs
        · exact le_rfl
        · exact (clauseVarGame hm φ).toGame.dist_nonneg (j, v))
      (Finset.mem_univ v₀)
    simpa [hacc, hdist] using hle
  have hsum_ge : (Sᶜ.card : ℝ) * ((1 : ℝ) / (3 * m)) ≤
      1 - winProb (clauseVarGame hm φ).toGame f g := by
    rw [hdiff]
    calc
      (Sᶜ.card : ℝ) * ((1 : ℝ) / (3 * m))
          = ∑ _j ∈ Sᶜ, (1 : ℝ) / (3 * m) := by simp
      _ ≤ ∑ j ∈ Sᶜ, ∑ v : Fin n,
            if (clauseVarGame hm φ).toGame.accept j v (f j) (g v) then 0
            else (clauseVarGame hm φ).toGame.dist (j, v) :=
          Finset.sum_le_sum hloss
      _ ≤ ∑ j : Fin m, ∑ v : Fin n,
            if (clauseVarGame hm φ).toGame.accept j v (f j) (g v) then 0
            else (clauseVarGame hm φ).toGame.dist (j, v) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
          refine Finset.sum_nonneg fun v _ => ?_
          split_ifs
          · exact le_rfl
          · exact (clauseVarGame hm φ).toGame.dist_nonneg (j, v)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcard : (S.card : ℝ) + (Sᶜ.card : ℝ) = (m : ℝ) := by
    have h := Finset.card_add_card_compl S
    simp only [Fintype.card_fin] at h
    exact_mod_cast h
  have hS : (S.card : ℝ) ≤ (1 - δ) * m := (div_le_iff₀ hm_pos).mp (hunsat g)
  have hcompl : δ * m ≤ (Sᶜ.card : ℝ) := by linarith
  have hδ : δ / 3 ≤ (Sᶜ.card : ℝ) * ((1 : ℝ) / (3 * m)) := by
    have hmul := mul_le_mul_of_nonneg_right hcompl (by positivity : (0 : ℝ) ≤ 1 / (3 * m))
    have heq : δ * m * (1 / (3 * m)) = δ / 3 := by
      field_simp [hm_pos.ne']
    linarith
  linarith

/-- Completeness preservation under `k`-fold parallel repetition of the Clause-Variable Label
Cover reduction from 3SAT. -/
theorem gapAmplifiedLabelCover_completeness {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m)
    (k : ℕ)
    (hsat : ∃ σ : Fin n → Bool, ∀ j : Fin m, ∃ t : Fin 3, σ (φ.clauses j t).1 = (φ.clauses j t).2) :
    val (projParallelRep (clauseVarGame hm φ) k).toGame = 1 := by
  rw [projParallelRep_toGame]
  have h1 : val (clauseVarGame hm φ).toGame = 1 := clauseVarGame_completeness hm φ hsat
  have hge : 1 ≤ val (parallelRep (clauseVarGame hm φ).toGame k) := by
    have hpow := val_pow_le_val_parallelRep (clauseVarGame hm φ).toGame k
    rw [h1, one_pow] at hpow
    exact hpow
  exact le_antisymm (val_le_one _) hge

/-! ## Section 4: Low-Degree Testing Foundations -/

/-- Univariate polynomial agreement bound over a finite field: two distinct polynomials of degree
at most `d` agree on at most a `d / |F|` fraction of `F`. -/
theorem univariate_agreement_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p q : Polynomial F) (d : ℕ) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hne : p ≠ q) :
    ((Finset.univ.filter fun x : F => p.eval x = q.eval x).card : ℝ) / Fintype.card F ≤
      (d : ℝ) / Fintype.card F := by
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsubset :
      (Finset.univ.filter fun x : F => p.eval x = q.eval x) ⊆ (p - q).roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub]
    exact sub_eq_zero.mpr hx.2
  have hcard : (Finset.univ.filter fun x : F => p.eval x = q.eval x).card ≤ d := by
    calc
      (Finset.univ.filter fun x : F => p.eval x = q.eval x).card
          ≤ (p - q).roots.toFinset.card := Finset.card_le_card hsubset
      _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - q).natDegree := Polynomial.card_roots' _
      _ ≤ max p.natDegree q.natDegree := Polynomial.natDegree_sub_le p q
      _ ≤ d := max_le hp hq
  gcongr

private noncomputable def lineRestriction {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x h : Fin m → F) : Polynomial F :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.C (h i) * Polynomial.X) P

private lemma lineRestriction_eval {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x h : Fin m → F) (t : F) :
    (lineRestriction P x h).eval t = MvPolynomial.eval (fun i => x i + h i * t) P := by
  unfold lineRestriction
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma lineRestriction_natDegree_le {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x h : Fin m → F) :
    (lineRestriction P x h).natDegree ≤ P.totalDegree := by
  unfold lineRestriction
  rw [MvPolynomial.eval₂_eq]
  have hlin : ∀ i, (Polynomial.C (x i) + Polynomial.C (h i) * Polynomial.X).natDegree ≤ 1 := by
    intro i
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · calc (Polynomial.C (h i) * Polynomial.X).natDegree
          ≤ (Polynomial.C (h i)).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by
            rw [Polynomial.natDegree_C]
            exact Nat.add_le_add_left Polynomial.natDegree_X_le 0
        _ = 1 := rfl
  have hterm : ∀ d ∈ P.support,
      (Polynomial.C (P.coeff d) *
        ∏ i ∈ d.support, (Polynomial.C (x i) + Polynomial.C (h i) * Polynomial.X) ^ d i).natDegree ≤
        P.totalDegree := by
    intro d hd
    calc (Polynomial.C (P.coeff d) *
            ∏ i ∈ d.support, (Polynomial.C (x i)
                + Polynomial.C (h i) * Polynomial.X) ^ d i).natDegree
        ≤ (Polynomial.C (P.coeff d)).natDegree +
            (∏ i ∈ d.support, (Polynomial.C (x i)
                + Polynomial.C (h i) * Polynomial.X) ^ d i).natDegree :=
          Polynomial.natDegree_mul_le
      _ = (∏ i ∈ d.support, (Polynomial.C (x i)
          + Polynomial.C (h i) * Polynomial.X) ^ d i).natDegree := by
          rw [Polynomial.natDegree_C, zero_add]
      _ ≤ ∑ i ∈ d.support, ((Polynomial.C (x i)
          + Polynomial.C (h i) * Polynomial.X) ^ d i).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i ∈ d.support, d i := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc ((Polynomial.C (x i) + Polynomial.C (h i) * Polynomial.X) ^ d i).natDegree
              ≤ d i * (Polynomial.C (x i) + Polynomial.C (h i) * Polynomial.X).natDegree :=
                Polynomial.natDegree_pow_le
            _ ≤ d i * 1 := Nat.mul_le_mul_left _ (hlin i)
            _ = d i := mul_one _
      _ ≤ P.totalDegree := by
          simpa [MvPolynomial.totalDegree, Finsupp.sum] using
            Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hd
  have hsum : ∀ (s : Finset (Fin m →₀ ℕ)) (g : (Fin m →₀ ℕ) → Polynomial F),
      (∀ d ∈ s, (g d).natDegree ≤ P.totalDegree) → (∑ d ∈ s, g d).natDegree ≤ P.totalDegree := by
    intro s g hg
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (hg a (Finset.mem_cons_self a s))
          (ih fun d hd => hg d (Finset.mem_cons_of_mem hd)))
  exact hsum P.support _ hterm

/-- Normalization of the Point-vs-Line question distribution over a finite field. -/
lemma linePointGame_dist_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 0 < m) :
    ∑ p : ((Fin m → F) × { h : Fin m → F // h ≠ 0 }) × (Fin m → F),
      (if ∃ t : F, p.2 = fun i => p.1.1 i + p.1.2.1 i * t then
        (1 : ℝ) / ((Fintype.card ((Fin m → F) × { h : Fin m → F // h ≠ 0 }) : ℝ) * Fintype.card F)
      else 0) = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner :
      ∀ l : (Fin m → F) × { h : Fin m → F // h ≠ 0 },
        (∑ y : Fin m → F,
          if ∃ t : F, y = fun i => l.1 i + l.2.1 i * t then
            (1 : ℝ) / ((Fintype.card ((Fin m → F) × { h : Fin m → F // h ≠ 0 }) : ℝ) *
              Fintype.card F)
          else 0) =
        (Fintype.card F : ℝ) *
          ((1 : ℝ) / ((Fintype.card ((Fin m → F) × { h : Fin m → F // h ≠ 0 }) : ℝ) *
            Fintype.card F)) := by
    intro l
    have hne_coord : ∃ i : Fin m, l.2.1 i ≠ 0 := by
      by_contra h
      push Not at h
      exact l.2.2 (funext h)
    rcases hne_coord with ⟨i₀, hi₀⟩
    have hf : Function.Injective (fun t : F => fun i : Fin m => l.1 i + l.2.1 i * t) := by
      intro t₁ t₂ ht
      have hi := congr_fun ht i₀
      have hmul : l.2.1 i₀ * t₁ = l.2.1 i₀ * t₂ := add_left_cancel hi
      exact mul_left_cancel₀ hi₀ hmul
    have hfilter :
        (Finset.univ.filter fun y : Fin m → F =>
          ∃ t : F, y = fun i => l.1 i + l.2.1 i * t) =
        Finset.univ.image (fun t : F => fun i : Fin m => l.1 i + l.2.1 i * t) := by
      ext y
      simp [eq_comm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hfilter, Finset.card_image_of_injective _ hf, Finset.card_univ]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : Nonempty ((Fin m → F) × { h : Fin m → F // h ≠ 0 }) :=
    ⟨(fun _ => 0, ⟨fun _ => 1, fun h0 => one_ne_zero (congr_fun h0 ⟨0, hm⟩)⟩)⟩
  have hL_ne : (Fintype.card ((Fin m → F) × { h : Fin m → F // h ≠ 0 }) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hF_ne : (Fintype.card F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- The Point-vs-Line low-degree test as a projection game over `F^m`: Prover 1 receives a
nondegenerate affine line `(x, h)` (`h ≠ 0`) and responds with the coefficients of a univariate
polynomial of degree at most `d`; Prover 2 receives a point `y = x + t • h` on the line and
responds with a field value checked against the polynomial evaluation at `t`. -/
noncomputable def linePointGame (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m d : ℕ) (hm : 0 < m) :
    ProjectionGame ((Fin m → F) × { h : Fin m → F // h ≠ 0 }) (Fin m → F)
      (Fin (d + 1) → F) F where
  dist p :=
    if ∃ t : F, p.2 = fun i => p.1.1 i + p.1.2.1 i * t then
      (1 : ℝ) / ((Fintype.card ((Fin m → F) × { h : Fin m → F // h ≠ 0 }) : ℝ) * Fintype.card F)
    else 0
  dist_nonneg p := by
    split_ifs
    · positivity
    · exact le_rfl
  dist_sum_eq_one := linePointGame_dist_sum m hm
  proj L y c :=
    if ht : ∃ t : F, y = fun i => L.1 i + L.2.1 i * t then
      ∑ k : Fin (d + 1), c k * ht.choose ^ (k : ℕ)
    else 0

/-- Completeness of the Point-vs-Line low-degree test: any `m`-variate polynomial of total
degree at most `d` induces a deterministic strategy pair with value `1`. -/
theorem linePointGame_completeness (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m d : ℕ) (hm : 0 < m) (P : MvPolynomial (Fin m) F) (hdeg : P.totalDegree ≤ d) :
    val (linePointGame F m d hm).toGame = 1 := by
  rw [val_eq_one_iff]
  refine ⟨fun L k => (lineRestriction P L.1 L.2.1).coeff k, fun y => MvPolynomial.eval y P, ?_⟩
  intro q hpos
  have ht : ∃ t : F, q.2 = fun i => q.1.1 i + q.1.2.1 i * t := by
    by_contra h
    simp [ProjectionGame.toGame, linePointGame, h] at hpos
  simp only [ProjectionGame.toGame, linePointGame, dite_eq_left ht, decide_eq_true_eq]
  have hlt : (lineRestriction P q.1.1 q.1.2.1).natDegree < d + 1 :=
    Nat.lt_succ_of_le ((lineRestriction_natDegree_le P q.1.1 q.1.2.1).trans hdeg)
  rw [Fin.sum_univ_eq_sum_range
      (fun k => (lineRestriction P q.1.1 q.1.2.1).coeff k * ht.choose ^ k),
    ← Polynomial.eval_eq_sum_range' hlt, lineRestriction_eval, ← ht.choose_spec]

end PaperLib.Computability.Complexity.SetCoverHardness.ParallelRepetition
