module

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import TauCeti.Topology.MetricSpace.Ultra.Prod

/-!
# Chain Ultrametrization, Cloud $1$-Lipschitzness, and Fair Product Metrics

This module develops the Carlsson–Mémoli minimax chain ultrametric $u_X$ on an arbitrary
pseudometric space `X`, the resulting ultrametric space `Metric.Ultrametrization X` obtained via
`SeparationQuotient`, the unconditional $1$-Lipschitz property of ultrametrization with respect
to extended Gromov–Hausdorff distance on arbitrary (not necessarily bounded) metric spaces, the
induced $1$-Lipschitz cloud maps on `Metric.GHCloud` and `Metric.BoundedGHCloud`, idempotence on
ultrametric spaces, and Mikhailov's fair product theorem
$\mathbf{U}(X \times_\rho Y) \simeq_{\mathrm{isom}} \mathbf{U}(X) \times_{\ell^\infty}
\mathbf{U}(Y)$.

## Main declarations

- `Metric.chainMaxStep`, `Metric.chainUltraDist`: minimax chain step length over nonempty finite
  chains `Fin (k + 2) → X` and the maximal sub-dominant ultrametric $u_X$, with strong triangle
  inequality `Metric.chainUltraDist_le_max`, maximal sub-ultrametricity
  `Metric.le_chainUltraDist`, and `Metric.chainUltraDist_eq_dist_of_isUltrametricDist`.
- `Metric.ChainUltrametric`, `Metric.instIsUltrametricDistSeparationQuotient`,
  `Metric.Ultrametrization`, `Metric.Ultrametrization.instIsUltrametricDist`: type copy $(X, u_X)$,
  scoped separation-quotient permanence of `IsUltrametricDist`, and the genuine ultrametric space
  $\mathbf{U}(X) = (X, u_X) / {\approx}$.
- `Metric.correspondenceEGHDist_ultrametrization_le`,
  `Metric.realizationEGHDist_ultrametrization_le`, `Metric.GHCloud.ultrametrizationMap`,
  `Metric.GHCloud.isometryEquivOfIsometryEquiv`, `Metric.ultrametrizationIsometryEquivOfUltra`:
  unconditional $1$-Lipschitzness of $\mathbf{U}$ across arbitrary spaces, induced cloud maps, and
  idempotence $\mathbf{U}(Y) \simeq_{\mathrm{isom}} Y$ on ultrametric spaces.
- `Metric.WithPseudoMetric`, `Metric.IsFairProductMetric`,
  `Metric.chainUltraDist_withPseudoMetric_prod_eq`,
  `Metric.ultrametrizationProdWithPseudoMetricIsometryEquiv`,
  `Metric.ultrametrizationProdL1IsometryEquiv`: fair product pseudometrics (instantiated on
  $\ell^\infty$, $\ell^1$, and $\ell^2$ products) and the product ultrametrization isometry
  $\mathbf{U}(X \times_\rho Y) \simeq_{\mathrm{isom}} \mathbf{U}(X) \times \mathbf{U}(Y)$.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal

universe u v

namespace Metric

/-! ### Minimax Chain Ultrametric Distance -/

section ChainUltraDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Maximum step distance along a nonempty finite chain `c : Fin (k + 2) → X`. -/
def chainMaxStep {k : ℕ} (c : Fin (k + 2) → X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (k + 1) ↦ dist (c i.castSucc) (c i.succ)

/-- Equational unfolding of `Metric.chainMaxStep`. -/
theorem chainMaxStep_def {k : ℕ} (c : Fin (k + 2) → X) :
    chainMaxStep c =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (k + 1) ↦ dist (c i.castSucc) (c i.succ) :=
  rfl

/-- Every adjacent step distance along `c` is bounded by `chainMaxStep c`. -/
theorem dist_step_le_chainMaxStep {k : ℕ} (c : Fin (k + 2) → X) (i : Fin (k + 1)) :
    dist (c i.castSucc) (c i.succ) ≤ chainMaxStep c :=
  Finset.le_sup' (fun j : Fin (k + 1) ↦ dist (c j.castSucc) (c j.succ)) (Finset.mem_univ i)

/-- `chainMaxStep c` is always nonnegative. -/
theorem chainMaxStep_nonneg {k : ℕ} (c : Fin (k + 2) → X) : 0 ≤ chainMaxStep c :=
  dist_nonneg.trans (dist_step_le_chainMaxStep c 0)

/-- Universal upper bound characterization of `chainMaxStep`. -/
theorem chainMaxStep_le_iff {k : ℕ} {c : Fin (k + 2) → X} {r : ℝ} :
    chainMaxStep c ≤ r ↔ ∀ i : Fin (k + 1), dist (c i.castSucc) (c i.succ) ≤ r := by
  simp only [chainMaxStep_def, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

private lemma chainMaxStep_pair (c : Fin 2 → X) : chainMaxStep c = dist (c 0) (c 1) := by
  refine le_antisymm (chainMaxStep_le_iff.mpr fun i ↦ ?_) (dist_step_le_chainMaxStep c 0)
  rw [Fin.eq_zero i]
  rfl

private lemma chainMaxStep_rev {k : ℕ} (c : Fin (k + 2) → X) :
    chainMaxStep (c ∘ Fin.rev) = chainMaxStep c := by
  refine le_antisymm (chainMaxStep_le_iff.mpr fun i ↦ ?_) (chainMaxStep_le_iff.mpr fun i ↦ ?_)
  · simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, dist_comm]
    exact dist_step_le_chainMaxStep c i.rev
  · have h := dist_step_le_chainMaxStep (c ∘ Fin.rev) i.rev
    simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev, dist_comm]
      using h

private def concatChain {X : Type*} {k₁ k₂ : ℕ} (c₁ : Fin (k₁ + 2) → X)
    (c₂ : Fin (k₂ + 2) → X) : Fin (k₁ + k₂ + 1 + 2) → X :=
  fun j ↦ if hj : j.val ≤ k₁ + 1 then c₁ ⟨j.val, by omega⟩
    else c₂ ⟨j.val - (k₁ + 1), by omega⟩

private lemma concatChain_zero {X : Type*} {k₁ k₂ : ℕ} (c₁ : Fin (k₁ + 2) → X)
    (c₂ : Fin (k₂ + 2) → X) : concatChain c₁ c₂ 0 = c₁ 0 := by
  dsimp only [concatChain]
  split_ifs with h
  · rfl
  · simp at h

private lemma concatChain_last {X : Type*} {k₁ k₂ : ℕ} (c₁ : Fin (k₁ + 2) → X)
    (c₂ : Fin (k₂ + 2) → X) :
    concatChain c₁ c₂ (Fin.last (k₁ + k₂ + 2)) = c₂ (Fin.last (k₂ + 1)) := by
  dsimp only [concatChain]
  split_ifs with h
  · simp [Fin.val_last] at h
  · congr 1; ext; simp [Fin.val_last]; omega

private lemma chainMaxStep_concatChain_le {k₁ k₂ : ℕ} {c₁ : Fin (k₁ + 2) → X}
    {c₂ : Fin (k₂ + 2) → X} (hmid : c₁ (Fin.last (k₁ + 1)) = c₂ 0) :
    chainMaxStep (concatChain c₁ c₂) ≤ max (chainMaxStep c₁) (chainMaxStep c₂) := by
  refine chainMaxStep_le_iff.mpr fun i ↦ ?_
  by_cases hi : i.val < k₁ + 1
  · let i₁ : Fin (k₁ + 1) := ⟨i.val, hi⟩
    have hL : concatChain c₁ c₂ i.castSucc = c₁ i₁.castSucc := by
      dsimp only [concatChain]
      split_ifs with h
      · rfl
      · simp at h; omega
    have hR : concatChain c₁ c₂ i.succ = c₁ i₁.succ := by
      dsimp only [concatChain]
      split_ifs with h
      · rfl
      · simp at h; omega
    rw [hL, hR]
    exact (dist_step_le_chainMaxStep c₁ i₁).trans (le_max_left _ _)
  · let i₂ : Fin (k₂ + 1) := ⟨i.val - (k₁ + 1), by omega⟩
    have hR : concatChain c₁ c₂ i.succ = c₂ i₂.succ := by
      dsimp only [concatChain]
      split_ifs with h
      · simp at h; omega
      · congr 1; ext; simp [i₂]; omega
    have hL : concatChain c₁ c₂ i.castSucc = c₂ i₂.castSucc := by
      dsimp only [concatChain]
      by_cases heq : i.val = k₁ + 1
      · split_ifs with h
        · have h1 : (⟨i.castSucc.val, by simp [heq]⟩ : Fin (k₁ + 2)) = Fin.last (k₁ + 1) := by
            ext; simp [heq, Fin.val_last]
          have h2 : i₂.castSucc = 0 := by ext; simp [i₂, heq]
          rw [h1, h2, hmid]
        · simp [heq] at h
      · split_ifs with h
        · simp at h; omega
        · rfl
    rw [hL, hR]
    exact (dist_step_le_chainMaxStep c₂ i₂).trans (le_max_right _ _)

/-- Minimax chain ultrametric distance $u_X(x, x')$ on a pseudometric space `X`: the infimum over
all finite chains joining $x$ to $x'$ of the largest step distance along the chain. -/
def chainUltraDist (x x' : X) : ℝ :=
  sInf {r : ℝ | ∃ (k : ℕ) (c : Fin (k + 2) → X),
    c 0 = x ∧ c (Fin.last (k + 1)) = x' ∧ chainMaxStep c = r}

/-- Equational unfolding of `Metric.chainUltraDist`. -/
theorem chainUltraDist_def (x x' : X) :
    chainUltraDist x x' =
      sInf {r : ℝ | ∃ (k : ℕ) (c : Fin (k + 2) → X),
        c 0 = x ∧ c (Fin.last (k + 1)) = x' ∧ chainMaxStep c = r} :=
  rfl

private def pairChain (x x' : X) : Fin 2 → X := fun i ↦ if i = 0 then x else x'

omit [PseudoMetricSpace X] in
private lemma pairChain_zero (x x' : X) : pairChain x x' 0 = x := rfl

omit [PseudoMetricSpace X] in
private lemma pairChain_last (x x' : X) : pairChain x x' (Fin.last 1) = x' := rfl

private lemma chainSet_nonempty (x x' : X) :
    ({r : ℝ | ∃ (k : ℕ) (c : Fin (k + 2) → X),
      c 0 = x ∧ c (Fin.last (k + 1)) = x' ∧ chainMaxStep c = r}).Nonempty :=
  ⟨dist x x', 0, pairChain x x', pairChain_zero x x', pairChain_last x x',
    by rw [chainMaxStep_pair, pairChain_zero]; rfl⟩

private lemma chainSet_bddBelow (x x' : X) :
    BddBelow {r : ℝ | ∃ (k : ℕ) (c : Fin (k + 2) → X),
      c 0 = x ∧ c (Fin.last (k + 1)) = x' ∧ chainMaxStep c = r} :=
  ⟨0, fun _ ⟨_, c, _, _, hr⟩ ↦ hr ▸ chainMaxStep_nonneg c⟩

/-- Every finite chain joining `x` to `x'` gives an upper bound on `chainUltraDist x x'`. -/
theorem chainUltraDist_le_of_chain {k : ℕ} {c : Fin (k + 2) → X} {x x' : X} (h0 : c 0 = x)
    (hlast : c (Fin.last (k + 1)) = x') : chainUltraDist x x' ≤ chainMaxStep c :=
  csInf_le (chainSet_bddBelow x x') ⟨k, c, h0, hlast, rfl⟩

/-- `chainUltraDist x x'` is always nonnegative. -/
theorem chainUltraDist_nonneg (x x' : X) : 0 ≤ chainUltraDist x x' := by
  rw [chainUltraDist_def]
  exact le_csInf (chainSet_nonempty x x') fun _ ⟨_, c, _, _, hr⟩ ↦ hr ▸ chainMaxStep_nonneg c

/-- The minimax chain distance is bounded above by the original distance:
$u_X(x, x') \le \mathrm{dist}(x, x')$. -/
theorem chainUltraDist_le_dist (x x' : X) : chainUltraDist x x' ≤ dist x x' := by
  have h := chainUltraDist_le_of_chain (pairChain_zero x x') (pairChain_last x x')
  rwa [chainMaxStep_pair] at h

/-- Self-distance vanishes: $u_X(x, x) = 0$. -/
@[simp, grind =] theorem chainUltraDist_self (x : X) : chainUltraDist x x = 0 :=
  le_antisymm ((chainUltraDist_le_dist x x).trans_eq (dist_self x)) (chainUltraDist_nonneg x x)

/-- Symmetry of the minimax chain distance: $u_X(x, x') = u_X(x', x)$. -/
theorem chainUltraDist_comm (x x' : X) : chainUltraDist x x' = chainUltraDist x' x := by
  refine le_antisymm ?_ ?_ <;>
    refine le_csInf (chainSet_nonempty _ _) fun r ⟨k, c, h0, hlast, hr⟩ ↦ ?_
  · rw [← hr, ← chainMaxStep_rev c]
    exact chainUltraDist_le_of_chain
      (by simp [Function.comp_apply, Fin.rev_zero, hlast])
      (by simp [Function.comp_apply, Fin.rev_last, h0])
  · rw [← hr, ← chainMaxStep_rev c]
    exact chainUltraDist_le_of_chain
      (by simp [Function.comp_apply, Fin.rev_zero, hlast])
      (by simp [Function.comp_apply, Fin.rev_last, h0])

/-- If `chainUltraDist x x' < r`, there exists a finite chain from `x` to `x'` whose maximum step
distance is strictly less than `r`. -/
theorem exists_chain_lt_of_chainUltraDist_lt {x x' : X} {r : ℝ}
    (h : chainUltraDist x x' < r) :
    ∃ (k : ℕ) (c : Fin (k + 2) → X),
      c 0 = x ∧ c (Fin.last (k + 1)) = x' ∧ chainMaxStep c < r := by
  obtain ⟨s, ⟨k, c, h0, hlast, rfl⟩, hs⟩ :=
    exists_lt_of_csInf_lt (chainSet_nonempty x x') h
  exact ⟨k, c, h0, hlast, hs⟩

/-- Epsilon characterization of upper bounds on `chainUltraDist`. -/
theorem chainUltraDist_le_iff {x x' : X} {r : ℝ} :
    chainUltraDist x x' ≤ r ↔
      ∀ ε > 0, ∃ (k : ℕ) (c : Fin (k + 2) → X),
        c 0 = x ∧ c (Fin.last (k + 1)) = x' ∧ chainMaxStep c < r + ε := by
  refine ⟨fun h ε hε ↦ exists_chain_lt_of_chainUltraDist_lt (lt_add_of_le_of_pos h hε),
    fun h ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  obtain ⟨k, c, h0, hlast, hc⟩ := h ε hε
  exact (chainUltraDist_le_of_chain h0 hlast).trans_lt hc

/-- Strong ultrametric inequality for `chainUltraDist` proved by concatenating finite chains. -/
theorem chainUltraDist_le_max (x y z : X) :
    chainUltraDist x z ≤ max (chainUltraDist x y) (chainUltraDist y z) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨k₁, c₁, h₁0, h₁last, hc₁⟩ := exists_chain_lt_of_chainUltraDist_lt
    (lt_add_of_le_of_pos (le_max_left (chainUltraDist x y) (chainUltraDist y z)) hε)
  obtain ⟨k₂, c₂, h₂0, h₂last, hc₂⟩ := exists_chain_lt_of_chainUltraDist_lt
    (lt_add_of_le_of_pos (le_max_right (chainUltraDist x y) (chainUltraDist y z)) hε)
  have hmid : c₁ (Fin.last (k₁ + 1)) = c₂ 0 := h₁last.trans h₂0.symm
  calc
    chainUltraDist x z ≤ chainMaxStep (concatChain c₁ c₂) :=
      chainUltraDist_le_of_chain ((concatChain_zero c₁ c₂).trans h₁0)
        ((concatChain_last c₁ c₂).trans h₂last)
    _ ≤ max (chainMaxStep c₁) (chainMaxStep c₂) := chainMaxStep_concatChain_le hmid
    _ < max (chainUltraDist x y) (chainUltraDist y z) + ε := max_lt hc₁ hc₂

/-- Ordinary triangle inequality for `chainUltraDist`. -/
theorem chainUltraDist_triangle (x y z : X) :
    chainUltraDist x z ≤ chainUltraDist x y + chainUltraDist y z :=
  (chainUltraDist_le_max x y z).trans
    (max_le (le_add_of_nonneg_right (chainUltraDist_nonneg y z))
      (le_add_of_nonneg_left (chainUltraDist_nonneg x y)))

private lemma le_chainMaxStep_of_sub_ultra (u : X → X → ℝ)
    (hle : ∀ a b : X, u a b ≤ dist a b)
    (hul : ∀ a b c : X, u a c ≤ max (u a b) (u b c)) :
    ∀ (k : ℕ) (c : Fin (k + 2) → X), u (c 0) (c (Fin.last (k + 1))) ≤ chainMaxStep c
  | 0, c => by
      rw [chainMaxStep_pair]
      exact hle (c 0) (c 1)
  | k + 1, c => by
      let c' : Fin (k + 2) → X := fun i ↦ c i.castSucc
      have hsub : chainMaxStep c' ≤ chainMaxStep c := chainMaxStep_le_iff.mpr fun i ↦ by
        have hL : c' i.castSucc = c i.castSucc.castSucc := rfl
        have hR : c' i.succ = c i.castSucc.succ := by apply congrArg c; ext; simp
        rw [hL, hR]
        exact dist_step_le_chainMaxStep c i.castSucc
      have hih : u (c 0) (c (Fin.last (k + 1)).castSucc) ≤ chainMaxStep c :=
        (le_chainMaxStep_of_sub_ultra u hle hul k c').trans hsub
      have hlast : u (c (Fin.last (k + 1)).castSucc) (c (Fin.last (k + 1)).succ) ≤
          chainMaxStep c :=
        (hle _ _).trans (dist_step_le_chainMaxStep c (Fin.last (k + 1)))
      have hfin : (Fin.last (k + 1)).succ = Fin.last (k + 2) := by
        ext; simp [Fin.val_last]
      rw [← hfin]
      exact (hul _ _ _).trans (max_le hih hlast)

/-- Maximal sub-ultrametricity of `chainUltraDist`: any function `u : X → X → ℝ` bounded above by
`dist` and satisfying the strong ultrametric inequality is bounded above by `chainUltraDist`. -/
theorem le_chainUltraDist (u : X → X → ℝ) (hle : ∀ a b : X, u a b ≤ dist a b)
    (hul : ∀ a b c : X, u a c ≤ max (u a b) (u b c)) (x x' : X) :
    u x x' ≤ chainUltraDist x x' := by
  rw [chainUltraDist_def]
  refine le_csInf (chainSet_nonempty x x') fun r ⟨k, c, h0, hlast, hr⟩ ↦ ?_
  rw [← hr, ← h0, ← hlast]
  exact le_chainMaxStep_of_sub_ultra u hle hul k c

/-- On an ultrametric pseudometric space `Y`, `chainUltraDist` coincides with `dist`. -/
theorem chainUltraDist_eq_dist_of_isUltrametricDist {Y : Type*} [PseudoMetricSpace Y]
    [IsUltrametricDist Y] (y y' : Y) : chainUltraDist y y' = dist y y' :=
  le_antisymm (chainUltraDist_le_dist y y')
    (le_chainUltraDist dist (fun _ _ ↦ le_rfl) dist_triangle_max y y')

end ChainUltraDist

/-! ### `ChainUltrametric`, Separation Quotients, and `Ultrametrization` -/

/-- Type copy of `X` equipped with the minimax chain ultrametric `Metric.chainUltraDist`. -/
@[ext] structure ChainUltrametric (X : Type*) where
  /-- Underlying element of `X`. -/
  val : X

namespace ChainUltrametric

/-- Canonical wrapper sending `x : X` to `ChainUltrametric X`. -/
def ofVal {X : Type*} (x : X) : ChainUltrametric X := ⟨x⟩

/-- Equational unfolding of `Metric.ChainUltrametric.ofVal`. -/
theorem ofVal_def {X : Type*} (x : X) : ofVal x = ⟨x⟩ := rfl

@[simp, grind =] theorem ofVal_val {X : Type*} (x : X) : (ofVal x).val = x := rfl

@[simp, grind =] theorem val_ofVal {X : Type*} (x : ChainUltrametric X) : ofVal x.val = x := rfl

/-- Canonical bijection between `ChainUltrametric X` and `X`. -/
def equivVal (X : Type*) : ChainUltrametric X ≃ X :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivVal_apply {X : Type*} (x : ChainUltrametric X) :
    equivVal X x = x.val := rfl

@[simp, grind =] theorem equivVal_symm_apply {X : Type*} (x : X) :
    (equivVal X).symm x = ofVal x := rfl

/-- `ChainUltrametric X` inherits nonemptiness from `X`. -/
instance instNonempty {X : Type*} [Nonempty X] : Nonempty (ChainUltrametric X) :=
  (equivVal X).nonempty

/-- `ChainUltrametric X` inherits a default element from `X`. -/
instance instInhabited {X : Type*} [Inhabited X] : Inhabited (ChainUltrametric X) :=
  ⟨⟨default⟩⟩

/-- `ChainUltrametric X` is a subsingleton whenever `X` is. -/
instance instSubsingleton {X : Type*} [Subsingleton X] : Subsingleton (ChainUltrametric X) :=
  (equivVal X).subsingleton

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- Pseudometric space structure on `ChainUltrametric X` given by `chainUltraDist`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (ChainUltrametric X) where
  dist x y := chainUltraDist x.val y.val
  dist_self x := chainUltraDist_self x.val
  dist_comm x y := chainUltraDist_comm x.val y.val
  dist_triangle x y z := chainUltraDist_triangle x.val y.val z.val

@[simp, grind =] theorem dist_eq (x y : ChainUltrametric X) :
    dist x y = chainUltraDist x.val y.val := rfl

/-- Distance between two constructor elements of `ChainUltrametric X`. -/
theorem dist_mk (x y : X) : dist (⟨x⟩ : ChainUltrametric X) ⟨y⟩ = chainUltraDist x y := rfl

/-- `ChainUltrametric X` satisfies the strong ultrametric inequality. -/
instance instIsUltrametricDist : IsUltrametricDist (ChainUltrametric X) where
  dist_triangle_max x y z := chainUltraDist_le_max x.val y.val z.val

/-- `ChainUltrametric X` is bounded whenever `X` is bounded. -/
instance instBoundedSpace [BoundedSpace X] : BoundedSpace (ChainUltrametric X) where
  bounded_univ := by
    obtain ⟨C, hC⟩ := isBounded_iff.mp (BoundedSpace.bounded_univ (α := X))
    exact isBounded_iff.mpr ⟨C, fun _ _ _ _ ↦
      (chainUltraDist_le_dist _ _).trans (hC trivial trivial)⟩

end PseudoMetricSpace

end ChainUltrametric

/-- The metric separation quotient of an ultrametric pseudometric space is ultrametric (scoped to
`Metric` to avoid global instance pollution on pure Mathlib types). -/
scoped instance instIsUltrametricDistSeparationQuotient {Y : Type*} [PseudoMetricSpace Y]
    [IsUltrametricDist Y] : IsUltrametricDist (SeparationQuotient Y) where
  dist_triangle_max := SeparationQuotient.surjective_mk.forall₃.mpr fun x y z ↦ by
    simpa only [SeparationQuotient.dist_mk] using IsUltrametricDist.dist_triangle_max x y z

/-- Canonical ultrametrization $\mathbf{U}(X)$ of a pseudometric space `X`, defined as the metric
separation quotient of `ChainUltrametric X`. -/
abbrev Ultrametrization (X : Type*) [PseudoMetricSpace X] : Type _ :=
  SeparationQuotient (ChainUltrametric X)

namespace Ultrametrization

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- `Ultrametrization X` is an ultrametric space. -/
instance instIsUltrametricDist : IsUltrametricDist (Ultrametrization X) :=
  instIsUltrametricDistSeparationQuotient

/-- Canonical projection $X \to \mathbf{U}(X)$ sending each point to its chain-zero equivalence
class. -/
def mk (x : X) : Ultrametrization X := SeparationQuotient.mk (ChainUltrametric.ofVal x)

/-- Equational unfolding of `Metric.Ultrametrization.mk`. -/
theorem mk_def (x : X) :
    mk x = (SeparationQuotient.mk (ChainUltrametric.ofVal x) : Ultrametrization X) := rfl

/-- The canonical projection `Ultrametrization.mk : X → Ultrametrization X` is surjective. -/
theorem surjective_mk : Function.Surjective (mk : X → Ultrametrization X) := fun q ↦ by
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
  exact ⟨x.val, rfl⟩

/-- Distance in `Ultrametrization X` between projected points equals `chainUltraDist`. -/
@[simp, grind =] theorem dist_mk (x x' : X) :
    dist (mk x) (mk x') = chainUltraDist x x' := rfl

/-- Equality of projected points in `Ultrametrization X` characterizes vanishing `chainUltraDist`.
-/
@[simp, grind =] theorem mk_eq_iff (x x' : X) :
    mk x = mk x' ↔ chainUltraDist x x' = 0 := by
  rw [← dist_eq_zero, dist_mk]

/-- `Ultrametrization X` is bounded whenever `X` is bounded. -/
instance instBoundedSpace [BoundedSpace X] : BoundedSpace (Ultrametrization X) :=
  inferInstance

end PseudoMetricSpace

end Ultrametrization

/-- `ChainUltrametric X` lies at zero correspondence Gromov–Hausdorff distance from
`Ultrametrization X`. -/
@[simp] theorem correspondenceEGHDist_chainUltrametric_ultrametrization (X : Type*)
    [PseudoMetricSpace X] :
    correspondenceEGHDist (ChainUltrametric X) (Ultrametrization X) = 0 := by
  rw [correspondenceEGHDist_comm]
  exact correspondenceEGHDist_separationQuotient (ChainUltrametric X)

/-! ### Gromov–Hausdorff $1$-Lipschitzness, Cloud Maps, and Idempotence -/

private lemma chainUltraDist_le_add_distortion {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {R : Set (X × Y)} (hR : IsCorrespondence R)
    (hfin : edistortion R ≠ ⊤) {x x' : X} {y y' : Y} (hxy : (x, y) ∈ R)
    (hxy' : (x', y') ∈ R) :
    chainUltraDist y y' ≤ chainUltraDist x x' + distortion R := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨k, c, h0, hlast, hc⟩ := exists_chain_lt_of_chainUltraDist_lt
    (lt_add_of_le_of_pos (le_refl (chainUltraDist x x')) hε)
  let c' : Fin (k + 2) → Y := fun j ↦
    if j = 0 then y else if j = Fin.last (k + 1) then y' else (hR.1 (c j)).choose
  have hc'0 : c' 0 = y := by simp [c']
  have hc'last : c' (Fin.last (k + 1)) = y' := by
    have hne : (Fin.last (k + 1) : Fin (k + 2)) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp [Fin.val_last] at hv
    simp [c', hne]
  have hmem : ∀ j : Fin (k + 2), (c j, c' j) ∈ R := fun j ↦ by
    dsimp only [c']
    split_ifs with hj0 hjlast
    · simpa only [hj0, h0] using hxy
    · simpa only [hjlast, hlast] using hxy'
    · exact (hR.1 (c j)).choose_spec
  have hmax : chainMaxStep c' < chainUltraDist x x' + distortion R + ε := by
    rw [chainMaxStep_def, Finset.sup'_lt_iff]
    refine fun i _ ↦ ?_
    have hsub := abs_dist_sub_le_distortion hfin (hmem i.castSucc) (hmem i.succ)
    have hstep : dist (c i.castSucc) (c i.succ) ≤ chainMaxStep c :=
      dist_step_le_chainMaxStep c i
    have hd : dist (c' i.castSucc) (c' i.succ) ≤
        dist (c i.castSucc) (c i.succ) + distortion R := by
      linarith [(abs_le.mp hsub).1]
    linarith [hd, hstep, hc]
  exact (chainUltraDist_le_of_chain hc'0 hc'last).trans_lt hmax

/-- Assigning `(X, u_X)` to each pseudometric space `X` is $1$-Lipschitz with respect to
`correspondenceEGHDist` on arbitrary (not necessarily bounded) pseudometric spaces. -/
theorem correspondenceEGHDist_chainUltrametric_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] :
    correspondenceEGHDist (ChainUltrametric X) (ChainUltrametric Y) ≤
      correspondenceEGHDist X Y := by
  rw [correspondenceEGHDist_def, correspondenceEGHDist_def]
  gcongr
  refine le_iInf₂ fun R hR ↦ ?_
  by_cases hfin : edistortion R = ⊤
  · rw [hfin]; exact le_top
  let R' : Set (ChainUltrametric X × ChainUltrametric Y) := {p | (p.1.val, p.2.val) ∈ R}
  have hR' : IsCorrespondence R' :=
    ⟨fun x ↦ let ⟨y, hy⟩ := hR.1 x.val; ⟨⟨y⟩, hy⟩,
     fun y ↦ let ⟨x, hx⟩ := hR.2 y.val; ⟨⟨x⟩, hx⟩⟩
  refine iInf₂_le_of_le R' hR' ?_
  rw [← ofReal_distortion hfin, edistortion_le_iff]
  rintro ⟨⟨x⟩, ⟨y⟩⟩ hxy ⟨⟨x'⟩, ⟨y'⟩⟩ hxy'
  have h1 : chainUltraDist y y' ≤ chainUltraDist x x' + distortion R :=
    chainUltraDist_le_add_distortion hR hfin hxy hxy'
  have h2 : chainUltraDist x x' ≤ chainUltraDist y y' + distortion R := by
    rw [← distortion_inv R]
    exact chainUltraDist_le_add_distortion hR.inv
      (by simpa only [edistortion_inv] using hfin) hxy hxy'
  rw [edist_dist, Real.dist_eq, ChainUltrametric.dist_mk, ChainUltrametric.dist_mk]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)

/-- Ultrametrization $\mathbf{U}$ is $1$-Lipschitz with respect to `correspondenceEGHDist` on
arbitrary (not necessarily bounded) pseudometric spaces. -/
theorem correspondenceEGHDist_ultrametrization_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] :
    correspondenceEGHDist (Ultrametrization X) (Ultrametrization Y) ≤
      correspondenceEGHDist X Y := by
  rw [correspondenceEGHDist_eq_of_zero_left (correspondenceEGHDist_separationQuotient _),
    correspondenceEGHDist_eq_of_zero_right (correspondenceEGHDist_separationQuotient _)]
  exact correspondenceEGHDist_chainUltrametric_le

/-- Ultrametrization $\mathbf{U}$ is $1$-Lipschitz with respect to `realizationEGHDist` on
arbitrary (not necessarily bounded) metric spaces across possibly distinct universes. -/
theorem realizationEGHDist_ultrametrization_le {X : Type u} {Y : Type v} [MetricSpace X]
    [MetricSpace Y] :
    realizationEGHDist (Ultrametrization X) (Ultrametrization Y) ≤
      realizationEGHDist X Y := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_ultrametrization_le

/-- If `e : A ≃ᵢ B` is an isometric equivalence, then `chainUltraDist` is preserved by `e`. -/
private lemma chainUltraDist_isometryEquiv {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] (e : A ≃ᵢ B) (a a' : A) :
    chainUltraDist (e a) (e a') = chainUltraDist a a' := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨k, c, h0, hlast, hc⟩ := exists_chain_lt_of_chainUltraDist_lt
      (lt_add_of_le_of_pos (le_refl (chainUltraDist a a')) hε)
    have hmax : chainMaxStep (e ∘ c) ≤ chainMaxStep c := chainMaxStep_le_iff.mpr fun i ↦ by
      simpa only [Function.comp_apply, e.dist_eq] using dist_step_le_chainMaxStep c i
    exact (chainUltraDist_le_of_chain (by simp [h0]) (by simp [hlast])).trans_lt (hmax.trans_lt hc)
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨k, c, h0, hlast, hc⟩ := exists_chain_lt_of_chainUltraDist_lt
      (lt_add_of_le_of_pos (le_refl (chainUltraDist (e a) (e a'))) hε)
    have hmax : chainMaxStep (e.symm ∘ c) ≤ chainMaxStep c := chainMaxStep_le_iff.mpr fun i ↦ by
      simpa only [Function.comp_apply, e.symm.dist_eq] using dist_step_le_chainMaxStep c i
    exact (chainUltraDist_le_of_chain
      (by simp [h0]) (by simp [hlast])).trans_lt (hmax.trans_lt hc)

/-- Isometric equivalence between `Ultrametrization A` and `Ultrametrization B` induced by an
isometric equivalence `e : A ≃ᵢ B`. -/
def ultrametrizationIsometryEquivOfIsometryEquiv {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] (e : A ≃ᵢ B) : Ultrametrization A ≃ᵢ Ultrametrization B where
  toFun := SeparationQuotient.lift (fun a ↦ Ultrametrization.mk (e a.val)) fun a₁ a₂ h ↦ by
    rw [Ultrametrization.mk_eq_iff, chainUltraDist_isometryEquiv]
    exact Metric.inseparable_iff.mp h
  invFun := SeparationQuotient.lift (fun b ↦ Ultrametrization.mk (e.symm b.val)) fun b₁ b₂ h ↦ by
    rw [Ultrametrization.mk_eq_iff, chainUltraDist_isometryEquiv]
    exact Metric.inseparable_iff.mp h
  left_inv q := by
    obtain ⟨a, rfl⟩ := Ultrametrization.surjective_mk q
    change Ultrametrization.mk (e.symm (e a)) = Ultrametrization.mk a
    simp
  right_inv q := by
    obtain ⟨b, rfl⟩ := Ultrametrization.surjective_mk q
    change Ultrametrization.mk (e (e.symm b)) = Ultrametrization.mk b
    simp
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    obtain ⟨a₁, rfl⟩ := Ultrametrization.surjective_mk q₁
    obtain ⟨a₂, rfl⟩ := Ultrametrization.surjective_mk q₂
    change dist (Ultrametrization.mk (e a₁)) (Ultrametrization.mk (e a₂)) =
      dist (Ultrametrization.mk a₁) (Ultrametrization.mk a₂)
    rw [Ultrametrization.dist_mk, Ultrametrization.dist_mk, chainUltraDist_isometryEquiv]

@[simp] theorem ultrametrizationIsometryEquivOfIsometryEquiv_mk {A B : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] (e : A ≃ᵢ B) (a : A) :
    ultrametrizationIsometryEquivOfIsometryEquiv e (Ultrametrization.mk a) =
      Ultrametrization.mk (e a) := rfl

@[simp] theorem ultrametrizationIsometryEquivOfIsometryEquiv_symm_mk {A B : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] (e : A ≃ᵢ B) (b : B) :
    (ultrametrizationIsometryEquivOfIsometryEquiv e).symm (Ultrametrization.mk b) =
      Ultrametrization.mk (e.symm b) := rfl

/-- On an ultrametric metric space `Y`, `Ultrametrization Y` is isometric to `Y`. -/
def ultrametrizationIsometryEquivOfUltra (Y : Type*) [MetricSpace Y] [IsUltrametricDist Y] :
    Ultrametrization Y ≃ᵢ Y where
  toFun := SeparationQuotient.lift (fun y ↦ y.val) fun y₁ y₂ h ↦ by
    have hd : chainUltraDist y₁.val y₂.val = 0 := Metric.inseparable_iff.mp h
    rw [chainUltraDist_eq_dist_of_isUltrametricDist] at hd
    exact eq_of_dist_eq_zero hd
  invFun := Ultrametrization.mk
  left_inv q := by
    obtain ⟨y, rfl⟩ := Ultrametrization.surjective_mk q
    rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    obtain ⟨y₁, rfl⟩ := Ultrametrization.surjective_mk q₁
    obtain ⟨y₂, rfl⟩ := Ultrametrization.surjective_mk q₂
    change dist y₁ y₂ = dist (Ultrametrization.mk y₁) (Ultrametrization.mk y₂)
    rw [Ultrametrization.dist_mk, chainUltraDist_eq_dist_of_isUltrametricDist]

@[simp] theorem ultrametrizationIsometryEquivOfUltra_mk {Y : Type*} [MetricSpace Y]
    [IsUltrametricDist Y] (y : Y) :
    ultrametrizationIsometryEquivOfUltra Y (Ultrametrization.mk y) = y := rfl

@[simp] theorem ultrametrizationIsometryEquivOfUltra_symm_apply {Y : Type*} [MetricSpace Y]
    [IsUltrametricDist Y] (y : Y) :
    (ultrametrizationIsometryEquivOfUltra Y).symm y = Ultrametrization.mk y := rfl

/-- On an ultrametric pseudometric space `Y`, `Ultrametrization Y` lies at zero correspondence
Gromov–Hausdorff distance from `Y`. -/
@[simp] theorem correspondenceEGHDist_ultrametrization_of_ultra (Y : Type*) [PseudoMetricSpace Y]
    [IsUltrametricDist Y] : correspondenceEGHDist (Ultrametrization Y) Y = 0 :=
  correspondenceEGHDist_eq_zero_of_surjective_dist_eq Ultrametrization.surjective_mk
    fun y₁ y₂ ↦ by rw [Ultrametrization.dist_mk, chainUltraDist_eq_dist_of_isUltrametricDist]

namespace GHCloud

/-- Induced map `GHCloud X₀ → GHCloud (Ultrametrization X₀)` sending `[M]` to
`[Ultrametrization M]`. -/
def ultrametrizationMap (X₀ : Type u) [MetricSpace X₀] :
    GHCloud X₀ → GHCloud (Ultrametrization X₀) :=
  Quotient.lift
    (fun M ↦ mkOfFinite (Ultrametrization M.1.Carrier)
      (correspondenceEGHDist_ultrametrization_le.trans_lt M.2))
    fun _ _ hM ↦ by
      rw [mkOfFinite_eq_iff, ← nonpos_iff_eq_zero]
      exact correspondenceEGHDist_ultrametrization_le.trans_eq hM

/-- Evaluation of `GHCloud.ultrametrizationMap` on a `mkOfFinite` representative. -/
@[simp] theorem ultrametrizationMap_mkOfFinite {X₀ : Type u} [MetricSpace X₀]
    (M : Type u) [MetricSpace M] [Nonempty M] (hM : correspondenceEGHDist M X₀ < ⊤) :
    ultrametrizationMap X₀ (mkOfFinite M hM) =
      mkOfFinite (Ultrametrization M) (correspondenceEGHDist_ultrametrization_le.trans_lt hM) :=
  rfl

/-- `GHCloud.ultrametrizationMap X₀` is $1$-Lipschitz. -/
theorem lipschitzWith_one_ultrametrizationMap (X₀ : Type u) [MetricSpace X₀] :
    LipschitzWith 1 (ultrametrizationMap X₀) := by
  intro A B
  refine Quotient.inductionOn₂ A B fun M₁ M₂ ↦ ?_
  change edist (ultrametrizationMap X₀ (mkOfFinite M₁.1.Carrier M₁.2))
      (ultrametrizationMap X₀ (mkOfFinite M₂.1.Carrier M₂.2)) ≤
    1 * correspondenceEGHDist M₁.1.Carrier M₂.1.Carrier
  rw [ultrametrizationMap_mkOfFinite, ultrametrizationMap_mkOfFinite, edist_mkOfFinite, one_mul]
  exact correspondenceEGHDist_ultrametrization_le

/-- Isometric equivalence `GHCloud X₀ ≃ᵢ GHCloud Y₀` induced by an isometric equivalence
`e : X₀ ≃ᵢ Y₀`. -/
def isometryEquivOfIsometryEquiv {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    (e : X₀ ≃ᵢ Y₀) : GHCloud X₀ ≃ᵢ GHCloud Y₀ where
  toFun := Quotient.lift
    (fun M ↦ mkOfFinite M.1.Carrier
      ((correspondenceEGHDist_isometryEquiv_right e).symm.trans_lt M.2))
    fun _ _ hM ↦ (mkOfFinite_eq_iff _ _).mpr hM
  invFun := Quotient.lift
    (fun M ↦ mkOfFinite M.1.Carrier ((correspondenceEGHDist_isometryEquiv_right e).trans_lt M.2))
    fun _ _ hM ↦ (mkOfFinite_eq_iff _ _).mpr hM
  left_inv A := Quotient.inductionOn A fun M ↦ by
    change mkOfFinite M.1.Carrier _ = mkOfFinite M.1.Carrier M.2
    rw [mkOfFinite_eq_iff]
    exact correspondenceEGHDist_self M.1.Carrier
  right_inv A := Quotient.inductionOn A fun M ↦ by
    change mkOfFinite M.1.Carrier _ = mkOfFinite M.1.Carrier M.2
    rw [mkOfFinite_eq_iff]
    exact correspondenceEGHDist_self M.1.Carrier
  isometry_toFun := Isometry.of_dist_eq fun A B ↦ Quotient.inductionOn₂ A B fun M₁ M₂ ↦ by
    change (edist (mkOfFinite M₁.1.Carrier _) (mkOfFinite M₂.1.Carrier _)).toReal =
      (edist (mkOfFinite M₁.1.Carrier M₁.2) (mkOfFinite M₂.1.Carrier M₂.2)).toReal
    rw [edist_mkOfFinite, edist_mkOfFinite]

@[simp] theorem isometryEquivOfIsometryEquiv_mkOfFinite {X₀ Y₀ : Type u} [MetricSpace X₀]
    [MetricSpace Y₀] (e : X₀ ≃ᵢ Y₀) (M : Type u) [MetricSpace M] [Nonempty M]
    (hM : correspondenceEGHDist M X₀ < ⊤) :
    isometryEquivOfIsometryEquiv e (mkOfFinite M hM) =
      mkOfFinite M ((correspondenceEGHDist_isometryEquiv_right e).symm.trans_lt hM) := rfl

end GHCloud

namespace BoundedGHCloud

/-- `ULift.{u, u} PUnit.{u + 1}` is ultrametric (all distances vanish). -/
scoped instance instIsUltrametricDistULiftPUnit :
    IsUltrametricDist (ULift.{u, u} PUnit.{u + 1}) :=
  ⟨fun x _ z ↦ by rw [Subsingleton.elim x z, dist_self]; exact le_max_of_le_left dist_nonneg⟩

/-- Ultrametrization preserves finiteness of the Gromov–Hausdorff distance to `ULift PUnit`. -/
theorem correspondenceEGHDist_ultrametrization_ulift_punit {M : Type u} [MetricSpace M]
    (hM : correspondenceEGHDist M (ULift.{u, u} PUnit.{u + 1}) < ⊤) :
    correspondenceEGHDist (Ultrametrization M) (ULift.{u, u} PUnit.{u + 1}) < ⊤ := by
  rw [← correspondenceEGHDist_isometryEquiv_right
    (ultrametrizationIsometryEquivOfUltra (ULift.{u, u} PUnit.{u + 1}))]
  exact correspondenceEGHDist_ultrametrization_le.trans_lt hM

/-- Canonical $1$-Lipschitz ultrametrization self-map on `BoundedGHCloud.{u}`. -/
def ultrametrizationMap : BoundedGHCloud.{u} → BoundedGHCloud.{u} :=
  (GHCloud.isometryEquivOfIsometryEquiv
    (ultrametrizationIsometryEquivOfUltra (ULift.{u, u} PUnit.{u + 1}))) ∘
    GHCloud.ultrametrizationMap (ULift.{u, u} PUnit.{u + 1})

/-- Evaluation of `BoundedGHCloud.ultrametrizationMap` on a `GHCloud.mkOfFinite` representative.
-/
@[simp] theorem ultrametrizationMap_mkOfFinite (M : Type u) [MetricSpace M] [Nonempty M]
    (hM : correspondenceEGHDist M (ULift.{u, u} PUnit.{u + 1}) < ⊤) :
    ultrametrizationMap (GHCloud.mkOfFinite M hM) =
      GHCloud.mkOfFinite (Ultrametrization M)
        (correspondenceEGHDist_ultrametrization_ulift_punit hM) := by
  dsimp only [ultrametrizationMap, Function.comp_apply]
  rw [GHCloud.ultrametrizationMap_mkOfFinite, GHCloud.isometryEquivOfIsometryEquiv_mkOfFinite]

/-- `BoundedGHCloud.ultrametrizationMap` is $1$-Lipschitz. -/
theorem lipschitzWith_one_ultrametrizationMap :
    LipschitzWith 1 (ultrametrizationMap : BoundedGHCloud.{u} → BoundedGHCloud.{u}) := by
  have h := (GHCloud.isometryEquivOfIsometryEquiv
    (ultrametrizationIsometryEquivOfUltra (ULift.{u, u} PUnit.{u + 1}))).isometry.lipschitzWith.comp
    (GHCloud.lipschitzWith_one_ultrametrizationMap (ULift.{u, u} PUnit.{u + 1}))
  rw [one_mul] at h
  exact h

/-- `BoundedGHCloud.ultrametrizationMap` fixes `GHCloud.basepoint`. -/
@[simp] theorem ultrametrizationMap_basepoint :
    ultrametrizationMap (GHCloud.basepoint : BoundedGHCloud.{u}) = GHCloud.basepoint := by
  rw [GHCloud.basepoint_def, ultrametrizationMap_mkOfFinite, GHCloud.mkOfFinite_eq_iff]
  exact correspondenceEGHDist_ultrametrization_of_ultra (ULift.{u, u} PUnit.{u + 1})

/-- `BoundedGHCloud.ultrametrizationMap` fixes any class represented by an ultrametric space. -/
theorem ultrametrizationMap_eq_self_of_isUltrametricDist (Y : Type u) [MetricSpace Y]
    [Nonempty Y] [IsUltrametricDist Y]
    (hY : correspondenceEGHDist Y (ULift.{u, u} PUnit.{u + 1}) < ⊤) :
    ultrametrizationMap (GHCloud.mkOfFinite Y hY) = GHCloud.mkOfFinite Y hY := by
  rw [ultrametrizationMap_mkOfFinite, GHCloud.mkOfFinite_eq_iff]
  exact correspondenceEGHDist_ultrametrization_of_ultra Y

/-- `BoundedGHCloud.ultrametrizationMap` is idempotent. -/
@[simp] theorem ultrametrizationMap_idempotent (A : BoundedGHCloud.{u}) :
    ultrametrizationMap (ultrametrizationMap A) = ultrametrizationMap A :=
  Quotient.inductionOn A fun M ↦ by
    change ultrametrizationMap (ultrametrizationMap (GHCloud.mkOfFinite M.1.Carrier M.2)) =
      ultrametrizationMap (GHCloud.mkOfFinite M.1.Carrier M.2)
    rw [ultrametrizationMap_mkOfFinite]
    exact ultrametrizationMap_eq_self_of_isUltrametricDist (Ultrametrization M.1.Carrier) _

end BoundedGHCloud

/-! ### Fair Product Metrics and Product Ultrametrization -/

/-- Type copy of `α` equipped with an explicit `PseudoMetricSpace α` structure `m`. -/
@[ext] structure WithPseudoMetric {α : Type*} (m : PseudoMetricSpace α) where
  /-- Underlying element of `α`. -/
  val : α

namespace WithPseudoMetric

/-- Canonical wrapper sending `x : α` to `WithPseudoMetric m`. -/
def ofVal {α : Type*} (m : PseudoMetricSpace α) (x : α) : WithPseudoMetric m := ⟨x⟩

/-- Equational unfolding of `Metric.WithPseudoMetric.ofVal`. -/
theorem ofVal_def {α : Type*} (m : PseudoMetricSpace α) (x : α) : ofVal m x = ⟨x⟩ := rfl

@[simp, grind =] theorem ofVal_val {α : Type*} {m : PseudoMetricSpace α} (x : α) :
    (ofVal m x).val = x := rfl

@[simp, grind =] theorem val_ofVal {α : Type*} {m : PseudoMetricSpace α}
    (x : WithPseudoMetric m) : ofVal m x.val = x := rfl

/-- Canonical bijection between `WithPseudoMetric m` and `α`. -/
def equivVal {α : Type*} (m : PseudoMetricSpace α) : WithPseudoMetric m ≃ α :=
  ⟨val, ofVal m, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivVal_apply {α : Type*} {m : PseudoMetricSpace α}
    (x : WithPseudoMetric m) : equivVal m x = x.val := rfl

@[simp, grind =] theorem equivVal_symm_apply {α : Type*} {m : PseudoMetricSpace α} (x : α) :
    (equivVal m).symm x = ofVal m x := rfl

/-- `WithPseudoMetric m` inherits nonemptiness from `α`. -/
instance instNonempty {α : Type*} (m : PseudoMetricSpace α) [Nonempty α] :
    Nonempty (WithPseudoMetric m) :=
  (equivVal m).nonempty

/-- `WithPseudoMetric m` inherits a default element from `α`. -/
instance instInhabited {α : Type*} (m : PseudoMetricSpace α) [Inhabited α] :
    Inhabited (WithPseudoMetric m) :=
  ⟨⟨default⟩⟩

/-- `WithPseudoMetric m` is a subsingleton whenever `α` is. -/
instance instSubsingleton {α : Type*} (m : PseudoMetricSpace α) [Subsingleton α] :
    Subsingleton (WithPseudoMetric m) :=
  (equivVal m).subsingleton

/-- Pseudometric space structure on `WithPseudoMetric m` given by `m.dist`. -/
instance instPseudoMetricSpace {α : Type*} (m : PseudoMetricSpace α) :
    PseudoMetricSpace (WithPseudoMetric m) where
  dist x y := m.dist x.val y.val
  edist x y := m.edist x.val y.val
  dist_self x := m.dist_self x.val
  dist_comm x y := m.dist_comm x.val y.val
  dist_triangle x y z := m.dist_triangle x.val y.val z.val
  edist_dist x y := m.edist_dist x.val y.val

@[simp, grind =] theorem dist_eq {α : Type*} {m : PseudoMetricSpace α}
    (x y : WithPseudoMetric m) : dist x y = m.dist x.val y.val := rfl

/-- Distance between two constructor elements of `WithPseudoMetric m`. -/
theorem dist_mk {α : Type*} {m : PseudoMetricSpace α} (x y : α) :
    dist (⟨x⟩ : WithPseudoMetric m) ⟨y⟩ = m.dist x y := rfl

@[simp, grind =] theorem edist_eq {α : Type*} {m : PseudoMetricSpace α}
    (x y : WithPseudoMetric m) : edist x y = m.edist x.val y.val := rfl

end WithPseudoMetric

section FairProduct

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A pseudometric `m` on `X × Y` is fair if its restrictions to slices `X × {y}` and `{x} × Y`
coincide with `dist` on `X` and `Y`. -/
def IsFairProductMetric (m : PseudoMetricSpace (X × Y)) : Prop :=
  (∀ x x' : X, ∀ y : Y, m.dist (x, y) (x', y) = dist x x') ∧
    (∀ x : X, ∀ y y' : Y, m.dist (x, y) (x, y') = dist y y')

/-- Equational unfolding of `Metric.IsFairProductMetric`. -/
theorem isFairProductMetric_def (m : PseudoMetricSpace (X × Y)) :
    IsFairProductMetric m =
      ((∀ x x' : X, ∀ y : Y, m.dist (x, y) (x', y) = dist x x') ∧
        (∀ x : X, ∀ y y' : Y, m.dist (x, y) (x, y') = dist y y')) :=
  rfl

/-- Characterization of `Metric.IsFairProductMetric`. -/
theorem isFairProductMetric_iff {m : PseudoMetricSpace (X × Y)} :
    IsFairProductMetric m ↔
      (∀ x x' : X, ∀ y : Y, m.dist (x, y) (x', y) = dist x x') ∧
        (∀ x : X, ∀ y y' : Y, m.dist (x, y) (x, y') = dist y y') :=
  Iff.rfl

/-- The standard $\ell^\infty$ product pseudometric on `X × Y` is fair. -/
theorem isFairProductMetric_prod :
    IsFairProductMetric (inferInstance : PseudoMetricSpace (X × Y)) :=
  ⟨fun _ _ _ ↦ dist_prod_same_right, fun _ _ _ ↦ dist_prod_same_left⟩

variable (X Y) in
/-- The $\ell^1$-product pseudometric on `X × Y` pulled back from `ProdL1 X Y`. -/
@[instance_reducible] def prodL1PseudoMetric : PseudoMetricSpace (X × Y) :=
  PseudoMetricSpace.induced (ProdL1.equivProd X Y).symm inferInstance

private lemma prodL1PseudoMetric_dist (p q : X × Y) :
    (prodL1PseudoMetric X Y).dist p q = dist p.1 q.1 + dist p.2 q.2 := by
  change dist ((ProdL1.equivProd X Y).symm p) ((ProdL1.equivProd X Y).symm q) = _
  rw [ProdL1.dist_eq, ProdL1.equivProd_symm_apply, ProdL1.equivProd_symm_apply]

/-- The $\ell^1$-product pseudometric `prodL1PseudoMetric X Y` is fair. -/
theorem isFairProductMetric_prodL1PseudoMetric :
    IsFairProductMetric (prodL1PseudoMetric X Y) :=
  ⟨fun _ _ _ ↦ by simp [prodL1PseudoMetric_dist], fun _ _ _ ↦ by simp [prodL1PseudoMetric_dist]⟩

/-- Lower bound comparing the $\ell^\infty$ product distance against `prodL1PseudoMetric X Y`. -/
theorem max_dist_le_prodL1PseudoMetric (p q : X × Y) :
    max (dist p.1 q.1) (dist p.2 q.2) ≤ (prodL1PseudoMetric X Y).dist p q := by
  rw [prodL1PseudoMetric_dist]
  exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

variable (X Y) in
/-- Canonical isometric equivalence between `ProdL1 X Y` and
`WithPseudoMetric (prodL1PseudoMetric X Y)`. -/
def prodL1IsometryEquivWithPseudoMetric :
    ProdL1 X Y ≃ᵢ WithPseudoMetric (prodL1PseudoMetric X Y) where
  toEquiv := (ProdL1.equivProd X Y).trans (WithPseudoMetric.equivVal _).symm
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    change dist (WithPseudoMetric.ofVal _ (ProdL1.equivProd X Y p))
        (WithPseudoMetric.ofVal _ (ProdL1.equivProd X Y q)) = dist p q
    rw [WithPseudoMetric.dist_eq, WithPseudoMetric.ofVal_val, WithPseudoMetric.ofVal_val,
      prodL1PseudoMetric_dist, ProdL1.equivProd_apply, ProdL1.equivProd_apply, ProdL1.dist_eq]

@[simp] theorem prodL1IsometryEquivWithPseudoMetric_apply (p : ProdL1 X Y) :
    prodL1IsometryEquivWithPseudoMetric X Y p =
      WithPseudoMetric.ofVal (prodL1PseudoMetric X Y) (p.fst, p.snd) := rfl

@[simp] theorem prodL1IsometryEquivWithPseudoMetric_symm_apply
    (q : WithPseudoMetric (prodL1PseudoMetric X Y)) :
    (prodL1IsometryEquivWithPseudoMetric X Y).symm q = ⟨q.val.1, q.val.2⟩ := rfl

variable (X Y) in
/-- The Euclidean $\ell^2$-product pseudometric on `X × Y` pulled back from `ProdL2 X Y`. -/
@[instance_reducible] def prodL2PseudoMetric : PseudoMetricSpace (X × Y) :=
  PseudoMetricSpace.induced (ProdL2.equivProd X Y).symm inferInstance

private lemma prodL2PseudoMetric_dist (p q : X × Y) :
    (prodL2PseudoMetric X Y).dist p q = Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2) := by
  change dist ((ProdL2.equivProd X Y).symm p) ((ProdL2.equivProd X Y).symm q) = _
  rw [ProdL2.dist_eq, ProdL2.equivProd_symm_apply, ProdL2.equivProd_symm_apply]

/-- The Euclidean $\ell^2$-product pseudometric `prodL2PseudoMetric X Y` is fair. -/
theorem isFairProductMetric_prodL2PseudoMetric :
    IsFairProductMetric (prodL2PseudoMetric X Y) :=
  ⟨fun x x' y ↦ by simp [prodL2PseudoMetric_dist, Real.sqrt_sq dist_nonneg],
   fun x y y' ↦ by simp [prodL2PseudoMetric_dist, Real.sqrt_sq dist_nonneg]⟩

/-- Lower bound comparing the $\ell^\infty$ product distance against `prodL2PseudoMetric X Y`. -/
theorem max_dist_le_prodL2PseudoMetric (p q : X × Y) :
    max (dist p.1 q.1) (dist p.2 q.2) ≤ (prodL2PseudoMetric X Y).dist p q := by
  change max (dist ((ProdL2.equivProd X Y).symm p).fst ((ProdL2.equivProd X Y).symm q).fst)
      (dist ((ProdL2.equivProd X Y).symm p).snd ((ProdL2.equivProd X Y).symm q).snd) ≤
    dist ((ProdL2.equivProd X Y).symm p) ((ProdL2.equivProd X Y).symm q)
  exact ProdL2.max_dist_le_dist _ _

variable (X Y) in
/-- Canonical isometric equivalence between `ProdL2 X Y` and
`WithPseudoMetric (prodL2PseudoMetric X Y)`. -/
def prodL2IsometryEquivWithPseudoMetric :
    ProdL2 X Y ≃ᵢ WithPseudoMetric (prodL2PseudoMetric X Y) where
  toEquiv := (ProdL2.equivProd X Y).trans (WithPseudoMetric.equivVal _).symm
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    change dist (WithPseudoMetric.ofVal _ (ProdL2.equivProd X Y p))
        (WithPseudoMetric.ofVal _ (ProdL2.equivProd X Y q)) = dist p q
    rw [WithPseudoMetric.dist_eq, WithPseudoMetric.ofVal_val, WithPseudoMetric.ofVal_val,
      prodL2PseudoMetric_dist, ProdL2.equivProd_apply, ProdL2.equivProd_apply, ProdL2.dist_eq]

@[simp] theorem prodL2IsometryEquivWithPseudoMetric_apply (p : ProdL2 X Y) :
    prodL2IsometryEquivWithPseudoMetric X Y p =
      WithPseudoMetric.ofVal (prodL2PseudoMetric X Y) (p.fst, p.snd) := rfl

@[simp] theorem prodL2IsometryEquivWithPseudoMetric_symm_apply
    (q : WithPseudoMetric (prodL2PseudoMetric X Y)) :
    (prodL2IsometryEquivWithPseudoMetric X Y).symm q = ⟨q.val.1, q.val.2⟩ := rfl

private lemma chainUltraDist_withPseudoMetric_slice_left {m : PseudoMetricSpace (X × Y)}
    (hm_fair : IsFairProductMetric m) (x x' : X) (y : Y) :
    chainUltraDist (WithPseudoMetric.ofVal m (x, y)) (WithPseudoMetric.ofVal m (x', y)) ≤
      chainUltraDist x x' := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨k, c, h0, hlast, hc⟩ := exists_chain_lt_of_chainUltraDist_lt
    (lt_add_of_le_of_pos (le_refl (chainUltraDist x x')) hε)
  let c' : Fin (k + 2) → WithPseudoMetric m := fun i ↦ WithPseudoMetric.ofVal m (c i, y)
  have hmax : chainMaxStep c' ≤ chainMaxStep c := chainMaxStep_le_iff.mpr fun i ↦ by
    have hstep : dist (c' i.castSucc) (c' i.succ) = dist (c i.castSucc) (c i.succ) := by
      dsimp only [c']
      rw [WithPseudoMetric.dist_eq, WithPseudoMetric.ofVal_val, WithPseudoMetric.ofVal_val]
      exact hm_fair.1 _ _ _
    rw [hstep]
    exact dist_step_le_chainMaxStep c i
  exact (chainUltraDist_le_of_chain (by simp [c', h0]) (by simp [c', hlast])).trans_lt
    (hmax.trans_lt hc)

private lemma chainUltraDist_withPseudoMetric_slice_right {m : PseudoMetricSpace (X × Y)}
    (hm_fair : IsFairProductMetric m) (x : X) (y y' : Y) :
    chainUltraDist (WithPseudoMetric.ofVal m (x, y)) (WithPseudoMetric.ofVal m (x, y')) ≤
      chainUltraDist y y' := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨k, c, h0, hlast, hc⟩ := exists_chain_lt_of_chainUltraDist_lt
    (lt_add_of_le_of_pos (le_refl (chainUltraDist y y')) hε)
  let c' : Fin (k + 2) → WithPseudoMetric m := fun i ↦ WithPseudoMetric.ofVal m (x, c i)
  have hmax : chainMaxStep c' ≤ chainMaxStep c := chainMaxStep_le_iff.mpr fun i ↦ by
    have hstep : dist (c' i.castSucc) (c' i.succ) = dist (c i.castSucc) (c i.succ) := by
      dsimp only [c']
      rw [WithPseudoMetric.dist_eq, WithPseudoMetric.ofVal_val, WithPseudoMetric.ofVal_val]
      exact hm_fair.2 _ _ _
    rw [hstep]
    exact dist_step_le_chainMaxStep c i
  exact (chainUltraDist_le_of_chain (by simp [c', h0]) (by simp [c', hlast])).trans_lt
    (hmax.trans_lt hc)

/-- Product chain ultrametric identity: for any fair product pseudometric `m` on `X × Y`
dominating the $\ell^\infty$ product metric, $u_{X \times_m Y}((x, y), (x', y')) =
\max(u_X(x, x'), u_Y(y, y'))$. -/
theorem chainUltraDist_withPseudoMetric_prod_eq {m : PseudoMetricSpace (X × Y)}
    (hm_fair : IsFairProductMetric m)
    (hm_lb : ∀ p q : X × Y, max (dist p.1 q.1) (dist p.2 q.2) ≤ m.dist p q)
    (p p' : WithPseudoMetric m) :
    chainUltraDist p p' =
      max (chainUltraDist p.val.1 p'.val.1) (chainUltraDist p.val.2 p'.val.2) := by
  refine le_antisymm ?_ ?_
  · have h1 := chainUltraDist_le_max (WithPseudoMetric.ofVal m (p.val.1, p.val.2))
      (WithPseudoMetric.ofVal m (p'.val.1, p.val.2))
      (WithPseudoMetric.ofVal m (p'.val.1, p'.val.2))
    have hp : WithPseudoMetric.ofVal m (p.val.1, p.val.2) = p := by ext <;> rfl
    have hp' : WithPseudoMetric.ofVal m (p'.val.1, p'.val.2) = p' := by ext <;> rfl
    rw [hp, hp'] at h1
    exact h1.trans (max_le_max
      (chainUltraDist_withPseudoMetric_slice_left hm_fair p.val.1 p'.val.1 p.val.2)
      (chainUltraDist_withPseudoMetric_slice_right hm_fair p'.val.1 p.val.2 p'.val.2))
  · let u : WithPseudoMetric m → WithPseudoMetric m → ℝ :=
      fun a b ↦ max (chainUltraDist a.val.1 b.val.1) (chainUltraDist a.val.2 b.val.2)
    refine le_chainUltraDist u (fun a b ↦ max_le ?_ ?_) (fun a b c ↦ max_le ?_ ?_) p p'
    · exact (chainUltraDist_le_dist _ _).trans ((le_max_left _ _).trans (hm_lb a.val b.val))
    · exact (chainUltraDist_le_dist _ _).trans ((le_max_right _ _).trans (hm_lb a.val b.val))
    · exact (chainUltraDist_le_max a.val.1 b.val.1 c.val.1).trans
        (max_le_max (le_max_left _ _) (le_max_left _ _))
    · exact (chainUltraDist_le_max a.val.2 b.val.2 c.val.2).trans
        (max_le_max (le_max_right _ _) (le_max_right _ _))

/-- Fair product ultrametrization isometry: for any fair product pseudometric `m` on `X × Y`
dominating the $\ell^\infty$ product metric, $\mathbf{U}(X \times_m Y) \simeq_{\mathrm{isom}}
\mathbf{U}(X) \times_{\ell^\infty} \mathbf{U}(Y)$. -/
def ultrametrizationProdWithPseudoMetricIsometryEquiv {m : PseudoMetricSpace (X × Y)}
    (hm_fair : IsFairProductMetric m)
    (hm_lb : ∀ p q : X × Y, max (dist p.1 q.1) (dist p.2 q.2) ≤ m.dist p q) :
    Ultrametrization (WithPseudoMetric m) ≃ᵢ Ultrametrization X × Ultrametrization Y where
  toFun := SeparationQuotient.lift
    (fun p ↦ (Ultrametrization.mk p.val.val.1, Ultrametrization.mk p.val.val.2))
    fun p₁ p₂ h ↦ by
      have hd : chainUltraDist p₁.val p₂.val = 0 := Metric.inseparable_iff.mp h
      rw [chainUltraDist_withPseudoMetric_prod_eq hm_fair hm_lb] at hd
      have hfst : chainUltraDist p₁.val.val.1 p₂.val.val.1 = 0 :=
        le_antisymm ((le_max_left _ _).trans_eq hd) (chainUltraDist_nonneg _ _)
      have hsnd : chainUltraDist p₁.val.val.2 p₂.val.val.2 = 0 :=
        le_antisymm ((le_max_right _ _).trans_eq hd) (chainUltraDist_nonneg _ _)
      ext
      · exact (Ultrametrization.mk_eq_iff _ _).mpr hfst
      · exact (Ultrametrization.mk_eq_iff _ _).mpr hsnd
  invFun qr := SeparationQuotient.lift₂
    (fun x y ↦ Ultrametrization.mk (WithPseudoMetric.ofVal m (x.val, y.val)))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      rw [Ultrametrization.mk_eq_iff, chainUltraDist_withPseudoMetric_prod_eq hm_fair hm_lb]
      have hx' : chainUltraDist x₁.val x₂.val = 0 := Metric.inseparable_iff.mp hx
      have hy' : chainUltraDist y₁.val y₂.val = 0 := Metric.inseparable_iff.mp hy
      simp [hx', hy'])
    qr.1 qr.2
  left_inv q := by
    obtain ⟨p, rfl⟩ := Ultrametrization.surjective_mk q
    rfl
  right_inv qr := by
    obtain ⟨q₁, q₂⟩ := qr
    obtain ⟨x, rfl⟩ := Ultrametrization.surjective_mk q₁
    obtain ⟨y, rfl⟩ := Ultrametrization.surjective_mk q₂
    rfl
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    obtain ⟨p₁, rfl⟩ := Ultrametrization.surjective_mk q₁
    obtain ⟨p₂, rfl⟩ := Ultrametrization.surjective_mk q₂
    change dist (Ultrametrization.mk p₁.val.1, Ultrametrization.mk p₁.val.2)
        (Ultrametrization.mk p₂.val.1, Ultrametrization.mk p₂.val.2) =
      dist (Ultrametrization.mk p₁) (Ultrametrization.mk p₂)
    rw [Prod.dist_eq, Ultrametrization.dist_mk, Ultrametrization.dist_mk,
      Ultrametrization.dist_mk, chainUltraDist_withPseudoMetric_prod_eq hm_fair hm_lb]

@[simp] theorem ultrametrizationProdWithPseudoMetricIsometryEquiv_mk
    {m : PseudoMetricSpace (X × Y)} (hm_fair : IsFairProductMetric m)
    (hm_lb : ∀ p q : X × Y, max (dist p.1 q.1) (dist p.2 q.2) ≤ m.dist p q)
    (p : WithPseudoMetric m) :
    ultrametrizationProdWithPseudoMetricIsometryEquiv hm_fair hm_lb (Ultrametrization.mk p) =
      (Ultrametrization.mk p.val.1, Ultrametrization.mk p.val.2) := rfl

@[simp] theorem ultrametrizationProdWithPseudoMetricIsometryEquiv_symm_mk
    {m : PseudoMetricSpace (X × Y)} (hm_fair : IsFairProductMetric m)
    (hm_lb : ∀ p q : X × Y, max (dist p.1 q.1) (dist p.2 q.2) ≤ m.dist p q)
    (x : X) (y : Y) :
    (ultrametrizationProdWithPseudoMetricIsometryEquiv hm_fair hm_lb).symm
        (Ultrametrization.mk x, Ultrametrization.mk y) =
      Ultrametrization.mk (WithPseudoMetric.ofVal m (x, y)) := rfl

/-- Canonical isometric equivalence $\mathbf{U}(X \times_{\ell^\infty} Y) \simeq_{\mathrm{isom}}
\mathbf{U}(X) \times_{\ell^\infty} \mathbf{U}(Y)$. -/
def ultrametrizationProdIsometryEquiv :
    Ultrametrization (X × Y) ≃ᵢ Ultrametrization X × Ultrametrization Y :=
  (ultrametrizationIsometryEquivOfIsometryEquiv
    ⟨(WithPseudoMetric.equivVal (inferInstance : PseudoMetricSpace (X × Y))).symm,
      Isometry.of_dist_eq fun _ _ ↦ rfl⟩).trans
    (ultrametrizationProdWithPseudoMetricIsometryEquiv
      isFairProductMetric_prod fun _ _ ↦ le_rfl)

@[simp] theorem ultrametrizationProdIsometryEquiv_mk (p : X × Y) :
    ultrametrizationProdIsometryEquiv (Ultrametrization.mk p) =
      (Ultrametrization.mk p.1, Ultrametrization.mk p.2) := rfl

@[simp] theorem ultrametrizationProdIsometryEquiv_symm_mk (x : X) (y : Y) :
    (ultrametrizationProdIsometryEquiv (X := X) (Y := Y)).symm
        (Ultrametrization.mk x, Ultrametrization.mk y) =
      Ultrametrization.mk (x, y) := rfl

/-- Canonical isometric equivalence $\mathbf{U}(X \times_{\ell^1} Y) \simeq_{\mathrm{isom}}
\mathbf{U}(X) \times_{\ell^\infty} \mathbf{U}(Y)$. -/
def ultrametrizationProdL1IsometryEquiv :
    Ultrametrization (ProdL1 X Y) ≃ᵢ Ultrametrization X × Ultrametrization Y :=
  (ultrametrizationIsometryEquivOfIsometryEquiv (prodL1IsometryEquivWithPseudoMetric X Y)).trans
    (ultrametrizationProdWithPseudoMetricIsometryEquiv
      isFairProductMetric_prodL1PseudoMetric max_dist_le_prodL1PseudoMetric)

@[simp] theorem ultrametrizationProdL1IsometryEquiv_mk (p : ProdL1 X Y) :
    ultrametrizationProdL1IsometryEquiv (Ultrametrization.mk p) =
      (Ultrametrization.mk p.fst, Ultrametrization.mk p.snd) := rfl

@[simp] theorem ultrametrizationProdL1IsometryEquiv_symm_mk (x : X) (y : Y) :
    (ultrametrizationProdL1IsometryEquiv (X := X) (Y := Y)).symm
        (Ultrametrization.mk x, Ultrametrization.mk y) =
      Ultrametrization.mk (⟨x, y⟩ : ProdL1 X Y) := rfl

/-- Canonical isometric equivalence $\mathbf{U}(X \times_{\ell^2} Y) \simeq_{\mathrm{isom}}
\mathbf{U}(X) \times_{\ell^\infty} \mathbf{U}(Y)$. -/
def ultrametrizationProdL2IsometryEquiv :
    Ultrametrization (ProdL2 X Y) ≃ᵢ Ultrametrization X × Ultrametrization Y :=
  (ultrametrizationIsometryEquivOfIsometryEquiv (prodL2IsometryEquivWithPseudoMetric X Y)).trans
    (ultrametrizationProdWithPseudoMetricIsometryEquiv
      isFairProductMetric_prodL2PseudoMetric max_dist_le_prodL2PseudoMetric)

@[simp] theorem ultrametrizationProdL2IsometryEquiv_mk (p : ProdL2 X Y) :
    ultrametrizationProdL2IsometryEquiv (Ultrametrization.mk p) =
      (Ultrametrization.mk p.fst, Ultrametrization.mk p.snd) := rfl

@[simp] theorem ultrametrizationProdL2IsometryEquiv_symm_mk (x : X) (y : Y) :
    (ultrametrizationProdL2IsometryEquiv (X := X) (Y := Y)).symm
        (Ultrametrization.mk x, Ultrametrization.mk y) =
      Ultrametrization.mk (⟨x, y⟩ : ProdL2 X Y) := rfl

/-- The target product `Ultrametrization X × Ultrametrization Y` of the fair product
ultrametrization is itself ultrametric. -/
theorem isUltrametricDist_ultrametrization_prod :
    IsUltrametricDist (Ultrametrization X × Ultrametrization Y) :=
  inferInstance

end FairProduct

end Metric
