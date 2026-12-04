module

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.SymmetricGame
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Symmetric Mixed Extensions, Symmetric $\varepsilon$-Equilibria, and Best-Response Dynamics

This module develops symmetric mixed extensions of permutation-invariant finite games,
best-response values, approximate best-response sets and uniform distributions, symmetric
$\varepsilon$-equilibria, and approximate best-response dynamics with stochastic inertia on
finite pure strategy spaces `G`:

- **Symmetric mixed extensions**: permutation invariance of `multilinearPayoff` for
  permutation-invariant finite games (`multilinearPayoff_permuteProfile`,
  `isPermInvariant_multilinearPayoff`), constant-sum expected-payoff aggregation
  (`sum_multilinearPayoff_eq_of_const_sum`), and the symmetric mixed payoff functional
  `symmMixedPayoff` for $(n + 1)$-player finite games with unilateral linearity
  (`symmMixedPayoff_eq_sum_pure`), player-index independence under permutation invariance
  (`symmMixedPayoff_eq_of_isPermInvariant`), and constant-sum diagonal evaluation
  (`symmMixedPayoff_self_eq_const_sum_div`).
- **Best-response value, approximate best-response distribution, and symmetric
  $\varepsilon$-equilibria**: maximum pure-deviation payoff `bestResponseValue`, the
  $\gamma$-approximate best-response set `approxBestResponseSet` and its uniform distribution
  `approxBestResponseDist`, simplex membership (`isProbDist_approxBestResponseDist`,
  `approxBestResponseDist_mem_range_weights`), the approximate best-response payoff lower bound
  (`bestResponseValue_sub_le_approxBestResponseDist`), and symmetric $\varepsilon$-equilibria
  `IsSymmEpsEquilibrium` with pure-strategy, mixed-strategy, constrained $\varepsilon$-Nash,
  exact mixed Nash, zero-regret, and constant-sum characterizations
  (`isSymmEpsEquilibrium_iff_forall_pure`, `isSymmEpsEquilibrium_iff_forall_mixed`,
  `isSymmEpsEquilibrium_symmMixedPayoff_iff_isEpsNashEquilibriumOn`,
  `isSymmEpsEquilibrium_zero_symmMixedPayoff_iff_isMixedNashEquilibrium`,
  `isSymmEpsEquilibrium_zero_iff_bestResponseValue_eq`,
  `isSymmEpsEquilibrium_symmMixedPayoff_const_sum_iff`).
- **Approximate best-response dynamics with stochastic inertia**: the one-step damped update
  `approxBRInertiaStep` and time-varying trajectory `approxBRInertiaTraj`, probability simplex
  invariance (`isProbDist_approxBRInertiaStep`, `isProbDist_approxBRInertiaTraj`), fixed-point
  characterization and symmetric $\gamma$-equilibrium consequence
  (`approxBRInertiaStep_eq_self_iff`, `isSymmEpsEquilibrium_of_approxBRInertiaStep_eq_self`),
  $\ell^1$ step-size increment bounds (`sum_abs_approxBRInertiaStep_sub_le`,
  `sum_abs_approxBRInertiaTraj_succ_sub_le`), and vanishing $\ell^1$ increments along any
  Robbins–Monro step-size schedule (`tendsto_sum_abs_approxBRInertiaTraj_succ_sub_zero`,
  `tendsto_sum_abs_approxBRInertiaTraj_harmonic_zero`).
- **Two-action anti-coordination witnesses**: explicit symmetric mixed payoff and best-response
  value formulas for `antiCoordinationPayoff` on `Fin 2`, exhibiting the uniform symmetric
  $0$-equilibrium fixed point and pure-strategy non-equilibria for every $\varepsilon < 1$,
  together with `[Nontrivial]` separation witnesses for `IsSymmEpsEquilibrium`.

## Main declarations

- `GameTheory.multilinearPayoff_permuteProfile`, `GameTheory.isPermInvariant_multilinearPayoff`,
  `GameTheory.sum_multilinearPayoff_eq_of_const_sum`, `GameTheory.symmMixedPayoff`,
  `GameTheory.symmMixedPayoff_eq_sum_pure`, `GameTheory.symmMixedPayoff_eq_of_isPermInvariant`,
  `GameTheory.symmMixedPayoff_self_eq_const_sum_div`: symmetric mixed extensions and constant-sum
  diagonal payoffs.
- `GameTheory.bestResponseValue`, `GameTheory.approxBestResponseSet`,
  `GameTheory.approxBestResponseDist`, `GameTheory.isProbDist_approxBestResponseDist`,
  `GameTheory.bestResponseValue_sub_le_approxBestResponseDist`: best-response value and uniform
  $\gamma$-approximate best-response distribution.
- `GameTheory.IsSymmEpsEquilibrium`, `GameTheory.isSymmEpsEquilibrium_iff_forall_pure`,
  `GameTheory.isSymmEpsEquilibrium_iff_forall_mixed`,
  `GameTheory.isSymmEpsEquilibrium_symmMixedPayoff_iff_isEpsNashEquilibriumOn`,
  `GameTheory.isSymmEpsEquilibrium_zero_symmMixedPayoff_iff_isMixedNashEquilibrium`,
  `GameTheory.isSymmEpsEquilibrium_zero_iff_bestResponseValue_eq`,
  `GameTheory.isSymmEpsEquilibrium_symmMixedPayoff_const_sum_iff`: symmetric
  $\varepsilon$-equilibria and equivalence characterizations.
- `GameTheory.approxBRInertiaStep`, `GameTheory.approxBRInertiaTraj`,
  `GameTheory.isProbDist_approxBRInertiaStep`, `GameTheory.isProbDist_approxBRInertiaTraj`,
  `GameTheory.approxBRInertiaStep_eq_self_iff`,
  `GameTheory.isSymmEpsEquilibrium_of_approxBRInertiaStep_eq_self`,
  `GameTheory.sum_abs_approxBRInertiaStep_sub_le`,
  `GameTheory.tendsto_sum_abs_approxBRInertiaTraj_succ_sub_zero`,
  `GameTheory.tendsto_sum_abs_approxBRInertiaTraj_harmonic_zero`: approximate best-response
  dynamics with stochastic inertia, fixed-point equilibria, and Robbins–Monro step vanishing.
- `GameTheory.symmMixedPayoff_antiCoordinationPayoff`,
  `GameTheory.bestResponseValue_antiCoordinationPayoff`,
  `GameTheory.isSymmEpsEquilibrium_antiCoordinationPayoff_uniform`,
  `GameTheory.not_isSymmEpsEquilibrium_antiCoordinationPayoff_single_zero`,
  `GameTheory.exists_nontrivial_isSymmEpsEquilibrium`,
  `GameTheory.exists_nontrivial_not_isSymmEpsEquilibrium`: nontrivial `Fin 2` witnesses.
-/

@[expose] public section

open Filter Topology

namespace GameTheory

/-! ### 1. Symmetric mixed extensions and constant-sum diagonal payoffs -/

section SymmetricMixedExtension

/-- Permutation invariance lifts from a finite common-action game `u` to its multilinear
extension `multilinearPayoff u`. -/
theorem multilinearPayoff_permuteProfile {ι A : Type*} [Fintype ι] [Fintype A]
    {u : ι → (ι → A) → ℝ} (hu : IsPermInvariant u) (π : Equiv.Perm ι) (i : ι)
    (w : ι → A → ℝ) :
    multilinearPayoff u i (permuteProfile π w) = multilinearPayoff u (π i) w := by
  classical
  rw [multilinearPayoff_apply, multilinearPayoff_apply]
  let e : (ι → A) ≃ (ι → A) :=
    Equiv.ofBijective (permuteProfile π.symm) (permuteProfile_bijective π.symm)
  refine Fintype.sum_equiv e _ _ fun a ↦ ?_
  have ha : permuteProfile π (e a) = a := permuteProfile_self_symm π a
  have hprod : (∏ j : ι, permuteProfile π w j (a j)) = ∏ k : ι, w k (e a k) := by
    simpa only [permuteProfile_apply, e, Equiv.ofBijective_apply, Equiv.symm_apply_apply] using
      Equiv.prod_comp π (fun k : ι ↦ w k (a (π.symm k)))
  have hu_eq : u i a = u (π i) (e a) := by
    calc
      u i a = u i (permuteProfile π (e a)) := congrArg (u i) ha.symm
      _ = u (π i) (e a) := hu.apply π i (e a)
  rw [hprod, hu_eq]

/-- If a finite common-action game `u` is permutation-invariant, then its multilinear extension
`multilinearPayoff u` is permutation-invariant on ambient weight profiles. -/
theorem isPermInvariant_multilinearPayoff {ι A : Type*} [Fintype ι] [Fintype A]
    {u : ι → (ι → A) → ℝ} (hu : IsPermInvariant u) :
    IsPermInvariant (multilinearPayoff u) :=
  fun π i w ↦ multilinearPayoff_permuteProfile hu π i w

/-- Constant-sum aggregation for `multilinearPayoff`: if the sum of pure-strategy payoffs across
all players equals `C` at every pure profile and every player's weight vector sums to `1`, then
the sum of multilinear payoffs across all players equals `C`. -/
theorem sum_multilinearPayoff_eq_of_const_sum {ι A : Type*} [Fintype ι] [Fintype A]
    {u : ι → (ι → A) → ℝ} {C : ℝ} (hsum : ∀ a : ι → A, ∑ i : ι, u i a = C)
    {w : ι → A → ℝ} (hw : ∀ i : ι, ∑ a : A, w i a = 1) :
    ∑ i : ι, multilinearPayoff u i w = C := by
  classical
  simp_rw [multilinearPayoff_apply]
  rw [Finset.sum_comm]
  calc
    ∑ a : ι → A, ∑ i : ι, (∏ j : ι, w j (a j)) * u i a
      = ∑ a : ι → A, (∏ j : ι, w j (a j)) * ∑ i : ι, u i a :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a : ι → A, (∏ j : ι, w j (a j)) * C :=
        Finset.sum_congr rfl fun a _ ↦ by rw [hsum a]
    _ = (∑ a : ι → A, ∏ j : ι, w j (a j)) * C := (Finset.sum_mul _ _ _).symm
    _ = (∏ j : ι, ∑ g : A, w j g) * C := by rw [Fintype.prod_sum]
    _ = C := by simp only [hw, Finset.prod_const_one, one_mul]

/-- Symmetric mixed payoff functional $U(x, y)$ of an $(n + 1)$-player finite game $u$: player $0$'s
multilinear expected payoff when playing weight vector $x$ while every other player uses $y$. -/
noncomputable def symmMixedPayoff {n : ℕ} {G : Type*} [Fintype G]
    (u : Fin (n + 1) → (Fin (n + 1) → G) → ℝ) (x y : G → ℝ) : ℝ :=
  multilinearPayoff u 0 (Function.update (fun _ ↦ y) 0 x)

/-- Definitional equality for `symmMixedPayoff`. -/
theorem symmMixedPayoff_def {n : ℕ} {G : Type*} [Fintype G]
    (u : Fin (n + 1) → (Fin (n + 1) → G) → ℝ) (x y : G → ℝ) :
    symmMixedPayoff u x y = multilinearPayoff u 0 (Function.update (fun _ ↦ y) 0 x) :=
  rfl

/-- Diagonal evaluation of `symmMixedPayoff`: $U(y, y)$ equals player $0$'s multilinear expected
payoff at the constant mixed profile `fun _ ↦ y`. -/
theorem symmMixedPayoff_self {n : ℕ} {G : Type*} [Fintype G]
    (u : Fin (n + 1) → (Fin (n + 1) → G) → ℝ) (y : G → ℝ) :
    symmMixedPayoff u y y = multilinearPayoff u 0 (fun _ ↦ y) := by
  rw [symmMixedPayoff_def, Function.update_eq_self]

/-- Linearity of `symmMixedPayoff` in its first argument: $U(x, y) = \sum_{g \in G} x_g U(e_g, y)$.
-/
theorem symmMixedPayoff_eq_sum_pure {n : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (u : Fin (n + 1) → (Fin (n + 1) → G) → ℝ) (x y : G → ℝ) :
    symmMixedPayoff u x y = ∑ g : G, x g * symmMixedPayoff u (Pi.single g 1) y := by
  simpa only [symmMixedPayoff_def] using
    multilinearPayoff_update_eq_sum u 0 (fun _ ↦ y) x

/-- In a permutation-invariant $(n + 1)$-player finite game, unilaterally deviating to $x$ from a
constant profile `fun _ ↦ y` yields `symmMixedPayoff u x y` for every player $i$. -/
theorem symmMixedPayoff_eq_of_isPermInvariant {n : ℕ} {G : Type*} [Fintype G]
    {u : Fin (n + 1) → (Fin (n + 1) → G) → ℝ} (hu : IsPermInvariant u)
    (i : Fin (n + 1)) (x y : G → ℝ) :
    multilinearPayoff u i (Function.update (fun _ ↦ y) i x) = symmMixedPayoff u x y :=
  (isPermInvariant_multilinearPayoff hu).apply_update_const i 0 y x

/-- In a permutation-invariant constant-sum $(n + 1)$-player finite game with total payoff $C$,
the symmetric diagonal expected payoff equals $C / (n + 1)$ for every probability distribution
$y$ on $G$. -/
theorem symmMixedPayoff_self_eq_const_sum_div {n : ℕ} {G : Type*} [Fintype G]
    {u : Fin (n + 1) → (Fin (n + 1) → G) → ℝ} (hu : IsPermInvariant u) {C : ℝ}
    (hsum : ∀ a : Fin (n + 1) → G, ∑ i : Fin (n + 1), u i a = C)
    {y : G → ℝ} (hy : ProbabilityTheory.IsProbDist y) :
    symmMixedPayoff u y y = C / (n + 1 : ℝ) := by
  have htotal : ∑ i : Fin (n + 1), multilinearPayoff u i (fun _ ↦ y) = C :=
    sum_multilinearPayoff_eq_of_const_sum hsum fun _ ↦ hy.sum_eq_one
  have hconst : ∀ i : Fin (n + 1), multilinearPayoff u i (fun _ ↦ y) = symmMixedPayoff u y y := by
    intro i
    rw [symmMixedPayoff_self]
    exact (isPermInvariant_multilinearPayoff hu).apply_const i 0 y
  have hmul : ((n : ℝ) + 1) * symmMixedPayoff u y y = C := by
    simpa only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] using htotal
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  exact (eq_div_iff_mul_eq hpos).mpr (by rw [mul_comm, hmul])

end SymmetricMixedExtension

/-! ### 2. Best-response value, approximate best responses, and $\varepsilon$-equilibria -/

section ApproxBestResponseAndEquilibrium

variable {G : Type*} [Fintype G] [Nonempty G] [DecidableEq G]

/-- Maximum pure-strategy payoff $\max_{g \in G} u(e_g, x)$ achievable against a mixed strategy
$x : G \to \mathbb{R}$. -/
noncomputable def bestResponseValue (u : (G → ℝ) → (G → ℝ) → ℝ) (x : G → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun g : G ↦ u (Pi.single g 1) x)

/-- Definitional equality for `bestResponseValue`. -/
theorem bestResponseValue_def (u : (G → ℝ) → (G → ℝ) → ℝ) (x : G → ℝ) :
    bestResponseValue u x =
      Finset.univ.sup' Finset.univ_nonempty (fun g : G ↦ u (Pi.single g 1) x) :=
  rfl

/-- Every pure action's payoff against $x$ is at most `bestResponseValue u x`. -/
theorem le_bestResponseValue (u : (G → ℝ) → (G → ℝ) → ℝ) (x : G → ℝ) (g : G) :
    u (Pi.single g 1) x ≤ bestResponseValue u x :=
  Finset.le_sup' (fun h : G ↦ u (Pi.single h 1) x) (Finset.mem_univ g)

/-- Some pure action $g \in G$ attains `bestResponseValue u x`. -/
theorem exists_eq_bestResponseValue (u : (G → ℝ) → (G → ℝ) → ℝ) (x : G → ℝ) :
    ∃ g : G, u (Pi.single g 1) x = bestResponseValue u x := by
  obtain ⟨g, -, hg⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun h : G ↦ u (Pi.single h 1) x)
  exact ⟨g, hg.symm⟩

/-- Upper-bound characterization of `bestResponseValue u x`. -/
theorem bestResponseValue_le_iff (u : (G → ℝ) → (G → ℝ) → ℝ) (x : G → ℝ) (c : ℝ) :
    bestResponseValue u x ≤ c ↔ ∀ g : G, u (Pi.single g 1) x ≤ c := by
  simp only [bestResponseValue_def, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Whenever `u y x` expands linearly as $\sum_g y_g u(e_g, x)$ and $y$ is a probability
distribution on $G$, we have $u(y, x) \le \mathrm{BRV}_u(x)$. -/
theorem le_bestResponseValue_of_isProbDist {u : (G → ℝ) → (G → ℝ) → ℝ} {x y : G → ℝ}
    (hlin : u y x = ∑ g : G, y g * u (Pi.single g 1) x)
    (hy : ProbabilityTheory.IsProbDist y) :
    u y x ≤ bestResponseValue u x := by
  rw [hlin]
  calc
    ∑ g : G, y g * u (Pi.single g 1) x
      ≤ ∑ g : G, y g * bestResponseValue u x :=
        Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (le_bestResponseValue u x g)
          (hy.nonneg g)
    _ = (∑ g : G, y g) * bestResponseValue u x := (Finset.sum_mul _ _ _).symm
    _ = bestResponseValue u x := by rw [hy.sum_eq_one, one_mul]

/-- The $\gamma$-approximate pure best-response set
$\{g \in G : \mathrm{BRV}_u(x) - \gamma \le u(e_g, x)\}$. -/
noncomputable def approxBestResponseSet (u : (G → ℝ) → (G → ℝ) → ℝ) (γ : ℝ) (x : G → ℝ) :
    Finset G :=
  Finset.univ.filter (fun g : G ↦ bestResponseValue u x - γ ≤ u (Pi.single g 1) x)

/-- Definitional equality for `approxBestResponseSet`. -/
theorem approxBestResponseSet_def (u : (G → ℝ) → (G → ℝ) → ℝ) (γ : ℝ) (x : G → ℝ) :
    approxBestResponseSet u γ x =
      Finset.univ.filter (fun g : G ↦ bestResponseValue u x - γ ≤ u (Pi.single g 1) x) :=
  rfl

/-- Membership characterization for `approxBestResponseSet`. -/
@[simp, grind =]
theorem mem_approxBestResponseSet_iff (u : (G → ℝ) → (G → ℝ) → ℝ) (γ : ℝ) (x : G → ℝ) (g : G) :
    g ∈ approxBestResponseSet u γ x ↔ bestResponseValue u x - γ ≤ u (Pi.single g 1) x := by
  simp only [approxBestResponseSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For every $\gamma \ge 0$, the $\gamma$-approximate best-response set is nonempty. -/
theorem approxBestResponseSet_nonempty (u : (G → ℝ) → (G → ℝ) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : G → ℝ) :
    (approxBestResponseSet u γ x).Nonempty := by
  obtain ⟨g, hg⟩ := exists_eq_bestResponseValue u x
  refine ⟨g, (mem_approxBestResponseSet_iff u γ x g).mpr ?_⟩
  linarith

/-- Monotonicity of `approxBestResponseSet` in the tolerance $\gamma$. -/
theorem approxBestResponseSet_mono (u : (G → ℝ) → (G → ℝ) → ℝ) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (x : G → ℝ) :
    approxBestResponseSet u γ₁ x ⊆ approxBestResponseSet u γ₂ x := by
  intro g hg
  rw [mem_approxBestResponseSet_iff] at hg ⊢
  linarith

/-- Uniform distribution over the $\gamma$-approximate pure best-response set
`approxBestResponseSet u γ x`. -/
noncomputable def approxBestResponseDist (u : (G → ℝ) → (G → ℝ) → ℝ) (γ : ℝ) (x : G → ℝ) :
    G → ℝ :=
  fun g ↦
    if g ∈ approxBestResponseSet u γ x then ((approxBestResponseSet u γ x).card : ℝ)⁻¹ else 0

/-- Definitional equality for `approxBestResponseDist`. -/
theorem approxBestResponseDist_def (u : (G → ℝ) → (G → ℝ) → ℝ) (γ : ℝ) (x : G → ℝ) :
    approxBestResponseDist u γ x =
      fun g ↦ if g ∈ approxBestResponseSet u γ x then
        ((approxBestResponseSet u γ x).card : ℝ)⁻¹ else 0 :=
  rfl

/-- Pointwise evaluation of `approxBestResponseDist`. -/
@[grind =]
theorem approxBestResponseDist_apply (u : (G → ℝ) → (G → ℝ) → ℝ) (γ : ℝ) (x : G → ℝ) (g : G) :
    approxBestResponseDist u γ x g =
      if g ∈ approxBestResponseSet u γ x then ((approxBestResponseSet u γ x).card : ℝ)⁻¹ else 0 :=
  rfl

/-- Every coordinate of `approxBestResponseDist u γ x` is nonnegative. -/
theorem approxBestResponseDist_nonneg (u : (G → ℝ) → (G → ℝ) → ℝ) (γ : ℝ) (x : G → ℝ) (g : G) :
    0 ≤ approxBestResponseDist u γ x g := by
  rw [approxBestResponseDist_apply]
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- For $\gamma \ge 0$, the coordinates of `approxBestResponseDist u γ x` sum to $1$. -/
theorem approxBestResponseDist_sum_eq_one (u : (G → ℝ) → (G → ℝ) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : G → ℝ) :
    ∑ g : G, approxBestResponseDist u γ x g = 1 := by
  simp_rw [approxBestResponseDist_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((approxBestResponseSet u γ x).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (approxBestResponseSet_nonempty u hγ x).card_ne_zero
  exact mul_inv_cancel₀ hcard

/-- For $\gamma \ge 0$, `approxBestResponseDist u γ x` is a probability distribution on $G$. -/
theorem isProbDist_approxBestResponseDist (u : (G → ℝ) → (G → ℝ) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : G → ℝ) :
    ProbabilityTheory.IsProbDist (approxBestResponseDist u γ x) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨approxBestResponseDist_nonneg u γ x, approxBestResponseDist_sum_eq_one u hγ x⟩

/-- For $\gamma \ge 0$, `approxBestResponseDist u γ x` belongs to the embedded standard simplex
`Set.range (fun t : Convexity.StdSimplex ℝ G ↦ (t.weights : G → ℝ))`. -/
theorem approxBestResponseDist_mem_range_weights (u : (G → ℝ) → (G → ℝ) → ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (x : G → ℝ) :
    approxBestResponseDist u γ x ∈
      Set.range (fun t : Convexity.StdSimplex ℝ G ↦ (t.weights : G → ℝ)) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mp (isProbDist_approxBestResponseDist u hγ x)

/-- Whenever `u` expands linearly at `approxBestResponseDist u γ x` and $\gamma \ge 0$, the
uniform $\gamma$-approximate best-response distribution achieves payoff at least
$\mathrm{BRV}_u(x) - \gamma$ against $x$. -/
theorem bestResponseValue_sub_le_approxBestResponseDist {u : (G → ℝ) → (G → ℝ) → ℝ} {γ : ℝ}
    {x : G → ℝ}
    (hlin : u (approxBestResponseDist u γ x) x =
      ∑ g : G, approxBestResponseDist u γ x g * u (Pi.single g 1) x)
    (hγ : 0 ≤ γ) :
    bestResponseValue u x - γ ≤ u (approxBestResponseDist u γ x) x := by
  rw [hlin]
  have hsum : ∑ g : G, approxBestResponseDist u γ x g * (bestResponseValue u x - γ) =
      bestResponseValue u x - γ := by
    rw [← Finset.sum_mul, approxBestResponseDist_sum_eq_one u hγ x, one_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  by_cases hg : g ∈ approxBestResponseSet u γ x
  · exact mul_le_mul_of_nonneg_left ((mem_approxBestResponseSet_iff u γ x g).mp hg)
      (approxBestResponseDist_nonneg u γ x g)
  · simp only [approxBestResponseDist_apply, hg, ↓reduceIte, zero_mul, le_rfl]

/-- A mixed strategy $x : G \to \mathbb{R}$ is a symmetric $\varepsilon$-equilibrium of $u$ if $x$
is a probability distribution on $G$ and its unilateral best-response regret
$\mathrm{BRV}_u(x) - u(x, x)$ is at most $\varepsilon$. -/
def IsSymmEpsEquilibrium (u : (G → ℝ) → (G → ℝ) → ℝ) (ε : ℝ) (x : G → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist x ∧ bestResponseValue u x - u x x ≤ ε

/-- Definitional equality for `IsSymmEpsEquilibrium`. -/
theorem isSymmEpsEquilibrium_def (u : (G → ℝ) → (G → ℝ) → ℝ) (ε : ℝ) (x : G → ℝ) :
    IsSymmEpsEquilibrium u ε x =
      (ProbabilityTheory.IsProbDist x ∧ bestResponseValue u x - u x x ≤ ε) :=
  rfl

/-- Logical characterization of `IsSymmEpsEquilibrium`. -/
@[grind =]
theorem isSymmEpsEquilibrium_iff {u : (G → ℝ) → (G → ℝ) → ℝ} {ε : ℝ} {x : G → ℝ} :
    IsSymmEpsEquilibrium u ε x ↔
      ProbabilityTheory.IsProbDist x ∧ bestResponseValue u x - u x x ≤ ε :=
  Iff.rfl

/-- Every symmetric $\varepsilon$-equilibrium is a probability distribution on $G$. -/
theorem IsSymmEpsEquilibrium.isProbDist {u : (G → ℝ) → (G → ℝ) → ℝ} {ε : ℝ} {x : G → ℝ}
    (h : IsSymmEpsEquilibrium u ε x) :
    ProbabilityTheory.IsProbDist x :=
  h.1

/-- Unilateral best-response regret bound for a symmetric $\varepsilon$-equilibrium. -/
theorem IsSymmEpsEquilibrium.regret_le {u : (G → ℝ) → (G → ℝ) → ℝ} {ε : ℝ} {x : G → ℝ}
    (h : IsSymmEpsEquilibrium u ε x) :
    bestResponseValue u x - u x x ≤ ε :=
  h.2

/-- Monotonicity of `IsSymmEpsEquilibrium` in the tolerance $\varepsilon$. -/
theorem IsSymmEpsEquilibrium.mono_eps {u : (G → ℝ) → (G → ℝ) → ℝ} {ε₁ ε₂ : ℝ} {x : G → ℝ}
    (h : IsSymmEpsEquilibrium u ε₁ x) (hε : ε₁ ≤ ε₂) :
    IsSymmEpsEquilibrium u ε₂ x :=
  ⟨h.1, h.2.trans hε⟩

/-- Pure-deviation characterization of `IsSymmEpsEquilibrium`: $x$ is a symmetric
$\varepsilon$-equilibrium if and only if $x$ is a probability distribution on $G$ and every pure
deviation $e_g$ satisfies $u(e_g, x) \le u(x, x) + \varepsilon$. -/
theorem isSymmEpsEquilibrium_iff_forall_pure {u : (G → ℝ) → (G → ℝ) → ℝ} {ε : ℝ} {x : G → ℝ} :
    IsSymmEpsEquilibrium u ε x ↔
      ProbabilityTheory.IsProbDist x ∧ ∀ g : G, u (Pi.single g 1) x ≤ u x x + ε := by
  rw [isSymmEpsEquilibrium_iff, sub_le_iff_le_add', bestResponseValue_le_iff]

/-- Mixed-deviation characterization of `IsSymmEpsEquilibrium`: whenever `u y x` expands linearly
over pure strategies for every probability distribution $y$ on $G$, $x$ is a symmetric
$\varepsilon$-equilibrium if and only if $x$ is a probability distribution on $G$ and every mixed
deviation $y$ satisfies $u(y, x) \le u(x, x) + \varepsilon$. -/
theorem isSymmEpsEquilibrium_iff_forall_mixed {u : (G → ℝ) → (G → ℝ) → ℝ} {ε : ℝ} {x : G → ℝ}
    (hlin : ∀ y : G → ℝ, ProbabilityTheory.IsProbDist y →
      u y x = ∑ g : G, y g * u (Pi.single g 1) x) :
    IsSymmEpsEquilibrium u ε x ↔
      ProbabilityTheory.IsProbDist x ∧
        ∀ y : G → ℝ, ProbabilityTheory.IsProbDist y → u y x ≤ u x x + ε := by
  rw [isSymmEpsEquilibrium_iff_forall_pure]
  refine and_congr_right fun _ ↦ ⟨fun hpure y hy ↦ ?_, fun hmix g ↦ ?_⟩
  · rw [hlin y hy]
    calc
      ∑ g : G, y g * u (Pi.single g 1) x
        ≤ ∑ g : G, y g * (u x x + ε) :=
          Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (hpure g) (hy.nonneg g)
      _ = (∑ g : G, y g) * (u x x + ε) := (Finset.sum_mul _ _ _).symm
      _ = u x x + ε := by rw [hy.sum_eq_one, one_mul]
  · exact hmix (Pi.single g 1) (ProbabilityTheory.isProbDist_pi_single g)

/-- Equivalence between symmetric $\varepsilon$-equilibria of `symmMixedPayoff u` and symmetric
constrained $\varepsilon$-Nash equilibria of `multilinearPayoff u` on the probability simplex for
any permutation-invariant $(n + 1)$-player finite game `u`. -/
theorem isSymmEpsEquilibrium_symmMixedPayoff_iff_isEpsNashEquilibriumOn {n : ℕ}
    {u : Fin (n + 1) → (Fin (n + 1) → G) → ℝ} (hu : IsPermInvariant u) {ε : ℝ} {x : G → ℝ} :
    IsSymmEpsEquilibrium (symmMixedPayoff u) ε x ↔
      IsEpsNashEquilibriumOn (fun _ ↦ {y : G → ℝ | ProbabilityTheory.IsProbDist y})
        (multilinearPayoff u) ε (fun _ ↦ x) := by
  rw [isSymmEpsEquilibrium_iff_forall_mixed (fun y _ ↦ symmMixedPayoff_eq_sum_pure u y x),
    isEpsNashEquilibriumOn_iff]
  constructor
  · rintro ⟨hx, hopt⟩
    refine ⟨fun _ ↦ hx, fun i y hy ↦ ?_⟩
    rw [symmMixedPayoff_eq_of_isPermInvariant hu i y x,
      (isPermInvariant_multilinearPayoff hu).apply_const i 0 x, ← symmMixedPayoff_self]
    exact hopt y hy
  · rintro ⟨hx, hopt⟩
    refine ⟨hx 0, fun y hy ↦ ?_⟩
    simpa only [symmMixedPayoff_def, Function.update_eq_self] using hopt 0 y hy

/-- For a permutation-invariant $(n + 1)$-player finite game `u`, the weight vector of a mixed
strategy `σ : Convexity.StdSimplex ℝ G` is a symmetric $0$-equilibrium of `symmMixedPayoff u` if
and only if the symmetric profile `fun _ ↦ σ` is a mixed-strategy Nash equilibrium of `u`. -/
theorem isSymmEpsEquilibrium_zero_symmMixedPayoff_iff_isMixedNashEquilibrium {n : ℕ}
    {u : Fin (n + 1) → (Fin (n + 1) → G) → ℝ} (hu : IsPermInvariant u)
    (σ : Convexity.StdSimplex ℝ G) :
    IsSymmEpsEquilibrium (symmMixedPayoff u) 0 (⇑σ.weights : G → ℝ) ↔
      IsMixedNashEquilibrium u (fun _ ↦ σ) := by
  rw [isSymmEpsEquilibrium_symmMixedPayoff_iff_isEpsNashEquilibriumOn hu,
    isEpsNashEquilibriumOn_zero_iff, ← isNashEquilibriumOn_range_weights_multilinearPayoff_iff]
  have hset : (fun _ : Fin (n + 1) ↦ {y : G → ℝ | ProbabilityTheory.IsProbDist y}) =
      fun _ ↦ Set.range fun s : Convexity.StdSimplex ℝ G ↦ (⇑s.weights : G → ℝ) := by
    funext _
    ext y
    exact ProbabilityTheory.isProbDist_iff_mem_stdSimplex
  rw [hset]

/-- Zero-regret characterization of exact symmetric equilibrium: when $x$ is a probability
distribution on $G$ and `u x x` expands linearly over pure strategies, $x$ is a symmetric
$0$-equilibrium if and only if `bestResponseValue u x = u x x`. -/
theorem isSymmEpsEquilibrium_zero_iff_bestResponseValue_eq {u : (G → ℝ) → (G → ℝ) → ℝ} {x : G → ℝ}
    (hlin : u x x = ∑ g : G, x g * u (Pi.single g 1) x)
    (hx : ProbabilityTheory.IsProbDist x) :
    IsSymmEpsEquilibrium u 0 x ↔ bestResponseValue u x = u x x := by
  rw [isSymmEpsEquilibrium_iff]
  constructor
  · rintro ⟨-, hle⟩
    exact le_antisymm (sub_nonpos.mp hle) (le_bestResponseValue_of_isProbDist hlin hx)
  · intro heq
    exact ⟨hx, by rw [heq, sub_self]⟩

/-- Constant-sum characterization of symmetric $\varepsilon$-equilibrium: in a
permutation-invariant $(n + 1)$-player finite game with constant payoff sum $C$, $x$ is a
symmetric $\varepsilon$-equilibrium of `symmMixedPayoff u` if and only if $x$ is a probability
distribution on $G$ and `bestResponseValue (symmMixedPayoff u) x ≤ C / (n + 1 : ℝ) + ε`. -/
theorem isSymmEpsEquilibrium_symmMixedPayoff_const_sum_iff {n : ℕ}
    {u : Fin (n + 1) → (Fin (n + 1) → G) → ℝ} (hu : IsPermInvariant u) {C : ℝ}
    (hsum : ∀ a : Fin (n + 1) → G, ∑ i : Fin (n + 1), u i a = C) {ε : ℝ} {x : G → ℝ} :
    IsSymmEpsEquilibrium (symmMixedPayoff u) ε x ↔
      ProbabilityTheory.IsProbDist x ∧
        bestResponseValue (symmMixedPayoff u) x ≤ C / (n + 1 : ℝ) + ε := by
  rw [isSymmEpsEquilibrium_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [symmMixedPayoff_self_eq_const_sum_div hu hsum hx, sub_le_iff_le_add']

end ApproxBestResponseAndEquilibrium

/-! ### 3. Approximate best-response dynamics with stochastic inertia -/

section ApproxBestResponseInertiaDynamics

variable {G : Type*} [Fintype G] [Nonempty G] [DecidableEq G]

/-- One step of approximate best-response dynamics with inertia weight $\alpha$ and approximation
tolerance $\gamma$: $x \mapsto (1 - \alpha) x + \alpha\, \mathrm{BR}_\gamma(x)$. -/
noncomputable def approxBRInertiaStep (u : (G → ℝ) → (G → ℝ) → ℝ) (γ α : ℝ) (x : G → ℝ) :
    G → ℝ :=
  fun g ↦ (1 - α) * x g + α * approxBestResponseDist u γ x g

/-- Definitional equality for `approxBRInertiaStep`. -/
theorem approxBRInertiaStep_def (u : (G → ℝ) → (G → ℝ) → ℝ) (γ α : ℝ) (x : G → ℝ) :
    approxBRInertiaStep u γ α x =
      fun g ↦ (1 - α) * x g + α * approxBestResponseDist u γ x g :=
  rfl

/-- Pointwise evaluation of `approxBRInertiaStep`. -/
@[grind =]
theorem approxBRInertiaStep_apply (u : (G → ℝ) → (G → ℝ) → ℝ) (γ α : ℝ) (x : G → ℝ) (g : G) :
    approxBRInertiaStep u γ α x g = (1 - α) * x g + α * approxBestResponseDist u γ x g :=
  rfl

/-- At step size $\alpha = 0$, `approxBRInertiaStep` leaves every vector unchanged. -/
@[simp]
theorem approxBRInertiaStep_zero (u : (G → ℝ) → (G → ℝ) → ℝ) (γ : ℝ) (x : G → ℝ) :
    approxBRInertiaStep u γ 0 x = x := by
  funext g
  simp only [approxBRInertiaStep_apply, sub_zero, one_mul, zero_mul, add_zero]

/-- At step size $\alpha = 1$, `approxBRInertiaStep` jumps directly to
`approxBestResponseDist u γ x`. -/
@[simp]
theorem approxBRInertiaStep_one (u : (G → ℝ) → (G → ℝ) → ℝ) (γ : ℝ) (x : G → ℝ) :
    approxBRInertiaStep u γ 1 x = approxBestResponseDist u γ x := by
  funext g
  simp only [approxBRInertiaStep_apply, sub_self, zero_mul, one_mul, zero_add]

/-- Coordinatewise increment identity for `approxBRInertiaStep`. -/
theorem approxBRInertiaStep_sub_self (u : (G → ℝ) → (G → ℝ) → ℝ) (γ α : ℝ) (x : G → ℝ) (g : G) :
    approxBRInertiaStep u γ α x g - x g = α * (approxBestResponseDist u γ x g - x g) := by
  rw [approxBRInertiaStep_apply]
  ring

/-- Simplex invariance of `approxBRInertiaStep`: if $x$ is a probability distribution on $G$,
$\gamma \ge 0$, and $\alpha \in [0, 1]$, then `approxBRInertiaStep u γ α x` is a probability
distribution on $G$. -/
theorem isProbDist_approxBRInertiaStep (u : (G → ℝ) → (G → ℝ) → ℝ) {γ α : ℝ} {x : G → ℝ}
    (hx : ProbabilityTheory.IsProbDist x) (hγ : 0 ≤ γ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.IsProbDist (approxBRInertiaStep u γ α x) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun g ↦ ?_, ?_⟩
  · rw [approxBRInertiaStep_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (hx.nonneg g))
      (mul_nonneg hα.1 (approxBestResponseDist_nonneg u γ x g))
  · simp_rw [approxBRInertiaStep_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.sum_eq_one,
      approxBestResponseDist_sum_eq_one u hγ x]
    ring

/-- Simplex range-weights invariance of `approxBRInertiaStep`. -/
theorem approxBRInertiaStep_mem_range_weights (u : (G → ℝ) → (G → ℝ) → ℝ) {γ α : ℝ} {x : G → ℝ}
    (hx : ProbabilityTheory.IsProbDist x) (hγ : 0 ≤ γ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    approxBRInertiaStep u γ α x ∈
      Set.range (fun t : Convexity.StdSimplex ℝ G ↦ (t.weights : G → ℝ)) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mp (isProbDist_approxBRInertiaStep u hx hγ hα)

/-- Fixed-point characterization of `approxBRInertiaStep`: for any $\alpha > 0$, $x$ is fixed by
`approxBRInertiaStep u γ α` if and only if $x = \mathrm{BR}_\gamma(x)$. -/
theorem approxBRInertiaStep_eq_self_iff (u : (G → ℝ) → (G → ℝ) → ℝ) {γ α : ℝ} {x : G → ℝ}
    (hα : 0 < α) :
    approxBRInertiaStep u γ α x = x ↔ approxBestResponseDist u γ x = x := by
  constructor
  · intro h
    funext g
    have hg : α * (approxBestResponseDist u γ x g - x g) = 0 := by
      rw [← approxBRInertiaStep_sub_self, congrFun h g, sub_self]
    have hdiff : approxBestResponseDist u γ x g - x g = 0 :=
      (mul_eq_zero.mp hg).resolve_left hα.ne'
    exact sub_eq_zero.mp hdiff
  · intro h
    funext g
    rw [approxBRInertiaStep_apply, h]
    ring

/-- Every probability-distribution fixed point of `approxBRInertiaStep u γ α` with $\gamma \ge 0$
and $\alpha > 0$ is a symmetric $\gamma$-equilibrium whenever `u x x` expands linearly over pure
strategies. -/
theorem isSymmEpsEquilibrium_of_approxBRInertiaStep_eq_self {u : (G → ℝ) → (G → ℝ) → ℝ}
    {γ α : ℝ} {x : G → ℝ}
    (hlin : u x x = ∑ g : G, x g * u (Pi.single g 1) x)
    (hx : ProbabilityTheory.IsProbDist x) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hfix : approxBRInertiaStep u γ α x = x) :
    IsSymmEpsEquilibrium u γ x := by
  have hbr : approxBestResponseDist u γ x = x := (approxBRInertiaStep_eq_self_iff u hα).mp hfix
  have hle : bestResponseValue u x - γ ≤ u x x := by
    have hlin' : u (approxBestResponseDist u γ x) x =
        ∑ g : G, approxBestResponseDist u γ x g * u (Pi.single g 1) x := by
      rw [hbr]
      exact hlin
    simpa only [hbr] using bestResponseValue_sub_le_approxBestResponseDist hlin' hγ
  exact ⟨hx, by linarith⟩

/-- One-step $\ell^1$ displacement bound: for any probability distribution $x$, $\gamma \ge 0$, and
$\alpha \ge 0$, the $\ell^1$ step increment is at most $2 \alpha$. -/
theorem sum_abs_approxBRInertiaStep_sub_le (u : (G → ℝ) → (G → ℝ) → ℝ) {γ α : ℝ} {x : G → ℝ}
    (hx : ProbabilityTheory.IsProbDist x) (hγ : 0 ≤ γ) (hα : 0 ≤ α) :
    ∑ g : G, |approxBRInertiaStep u γ α x g - x g| ≤ 2 * α := by
  calc
    ∑ g : G, |approxBRInertiaStep u γ α x g - x g|
      = ∑ g : G, α * |approxBestResponseDist u γ x g - x g| := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [approxBRInertiaStep_sub_self, abs_mul, abs_of_nonneg hα]
    _ ≤ ∑ g : G, α * (approxBestResponseDist u γ x g + x g) := by
        refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left ?_ hα
        exact (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (approxBestResponseDist_nonneg u γ x g), abs_of_nonneg (hx.nonneg g)])
    _ = α * (∑ g : G, approxBestResponseDist u γ x g + ∑ g : G, x g) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * α := by
        rw [approxBestResponseDist_sum_eq_one u hγ x, hx.sum_eq_one]
        ring

/-- Discrete-time trajectory of approximate best-response dynamics with time-varying tolerance
schedule $\gamma : \mathbb{N} \to \mathbb{R}$ and inertia step-size schedule
$\alpha : \mathbb{N} \to \mathbb{R}$ initialized at $x_0 : G \to \mathbb{R}$. -/
noncomputable def approxBRInertiaTraj (u : (G → ℝ) → (G → ℝ) → ℝ) (γ α : ℕ → ℝ) (x₀ : G → ℝ) :
    ℕ → G → ℝ
  | 0 => x₀
  | t + 1 => approxBRInertiaStep u (γ t) (α t) (approxBRInertiaTraj u γ α x₀ t)

/-- Initial iterate of `approxBRInertiaTraj`. -/
@[simp, grind =]
theorem approxBRInertiaTraj_zero (u : (G → ℝ) → (G → ℝ) → ℝ) (γ α : ℕ → ℝ) (x₀ : G → ℝ) :
    approxBRInertiaTraj u γ α x₀ 0 = x₀ :=
  rfl

/-- One-step recurrence for `approxBRInertiaTraj`. -/
@[simp, grind =]
theorem approxBRInertiaTraj_succ (u : (G → ℝ) → (G → ℝ) → ℝ) (γ α : ℕ → ℝ) (x₀ : G → ℝ)
    (t : ℕ) :
    approxBRInertiaTraj u γ α x₀ (t + 1) =
      approxBRInertiaStep u (γ t) (α t) (approxBRInertiaTraj u γ α x₀ t) :=
  rfl

/-- If every step leaves `x₀` fixed, then `approxBRInertiaTraj` remains identically equal to `x₀`.
-/
theorem approxBRInertiaTraj_eq_const_of_step_eq_self (u : (G → ℝ) → (G → ℝ) → ℝ) {γ α : ℕ → ℝ}
    {x₀ : G → ℝ} (hfix : ∀ t, approxBRInertiaStep u (γ t) (α t) x₀ = x₀) (t : ℕ) :
    approxBRInertiaTraj u γ α x₀ t = x₀ := by
  induction t with
  | zero => rfl
  | succ k ih => rw [approxBRInertiaTraj_succ, ih, hfix k]

/-- Simplex invariance along the entire trajectory `approxBRInertiaTraj`. -/
theorem isProbDist_approxBRInertiaTraj (u : (G → ℝ) → (G → ℝ) → ℝ) {γ α : ℕ → ℝ} {x₀ : G → ℝ}
    (hx₀ : ProbabilityTheory.IsProbDist x₀) (hγ : ∀ t, 0 ≤ γ t)
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    ProbabilityTheory.IsProbDist (approxBRInertiaTraj u γ α x₀ t) := by
  induction t with
  | zero => exact hx₀
  | succ k ih =>
    rw [approxBRInertiaTraj_succ]
    exact isProbDist_approxBRInertiaStep u ih (hγ k) (hα k)

/-- Simplex range-weights invariance along the entire trajectory `approxBRInertiaTraj`. -/
theorem approxBRInertiaTraj_mem_range_weights (u : (G → ℝ) → (G → ℝ) → ℝ) {γ α : ℕ → ℝ}
    {x₀ : G → ℝ} (hx₀ : ProbabilityTheory.IsProbDist x₀) (hγ : ∀ t, 0 ≤ γ t)
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    approxBRInertiaTraj u γ α x₀ t ∈
      Set.range (fun s : Convexity.StdSimplex ℝ G ↦ (s.weights : G → ℝ)) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mp
    (isProbDist_approxBRInertiaTraj u hx₀ hγ hα t)

/-- At every step $t$, the $\ell^1$ increment along `approxBRInertiaTraj` is bounded by
$2 \alpha_t$. -/
theorem sum_abs_approxBRInertiaTraj_succ_sub_le (u : (G → ℝ) → (G → ℝ) → ℝ) {γ α : ℕ → ℝ}
    {x₀ : G → ℝ} (hx₀ : ProbabilityTheory.IsProbDist x₀) (hγ : ∀ t, 0 ≤ γ t)
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    ∑ g : G, |approxBRInertiaTraj u γ α x₀ (t + 1) g - approxBRInertiaTraj u γ α x₀ t g| ≤
      2 * α t := by
  rw [approxBRInertiaTraj_succ]
  exact sum_abs_approxBRInertiaStep_sub_le u
    (isProbDist_approxBRInertiaTraj u hx₀ hγ hα t) (hγ t) (hα t).1

/-- Asymptotic step vanishing under Robbins–Monro step sizes: if $x_0$ is a probability
distribution on $G$, $\gamma_t \ge 0$, $\alpha_t \le 1$, and $\alpha$ satisfies
`ProbabilityTheory.IsRobbinsMonroStepSize`, then the $\ell^1$ increments of
`approxBRInertiaTraj` converge to $0$. -/
theorem tendsto_sum_abs_approxBRInertiaTraj_succ_sub_zero (u : (G → ℝ) → (G → ℝ) → ℝ)
    {γ α : ℕ → ℝ} {x₀ : G → ℝ} (hx₀ : ProbabilityTheory.IsProbDist x₀) (hγ : ∀ t, 0 ≤ γ t)
    (hα_le : ∀ t, α t ≤ 1) (hα_rm : ProbabilityTheory.IsRobbinsMonroStepSize α) :
    Tendsto
      (fun t ↦
        ∑ g : G, |approxBRInertiaTraj u γ α x₀ (t + 1) g - approxBRInertiaTraj u γ α x₀ t g|)
      atTop (𝓝 0) := by
  have hα_mem : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ ⟨hα_rm.nonneg t, hα_le t⟩
  have h2α : Tendsto (fun t ↦ 2 * α t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hα_rm.tendsto_zero.const_mul 2
  exact squeeze_zero
    (fun t ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun t ↦ sum_abs_approxBRInertiaTraj_succ_sub_le u hx₀ hγ hα_mem t)
    h2α

/-- Along the canonical harmonic Robbins–Monro step-size schedule $\alpha_t = 1 / (t + 1)$, the
$\ell^1$ increments of `approxBRInertiaTraj` converge to $0$. -/
theorem tendsto_sum_abs_approxBRInertiaTraj_harmonic_zero (u : (G → ℝ) → (G → ℝ) → ℝ)
    {γ : ℕ → ℝ} {x₀ : G → ℝ} (hx₀ : ProbabilityTheory.IsProbDist x₀) (hγ : ∀ t, 0 ≤ γ t) :
    Tendsto
      (fun t ↦
        ∑ g : G,
          |approxBRInertiaTraj u γ (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) x₀ (t + 1) g -
            approxBRInertiaTraj u γ (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) x₀ t g|)
      atTop (𝓝 0) := by
  refine tendsto_sum_abs_approxBRInertiaTraj_succ_sub_zero u hx₀ hγ (fun t ↦ ?_)
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  exact div_le_one_of_le₀ (by linarith) (by linarith)

end ApproxBestResponseInertiaDynamics

/-! ### 4. Two-action anti-coordination witnesses on `Fin 2` -/

section Witnesses

/-- Closed-form symmetric mixed payoff of `antiCoordinationPayoff` on `Fin 2`:
$U(x, y) = x_0 y_1 + x_1 y_0$. -/
theorem symmMixedPayoff_antiCoordinationPayoff (x y : Fin 2 → ℝ) :
    symmMixedPayoff antiCoordinationPayoff x y = x 0 * y 1 + x 1 * y 0 := by
  rw [symmMixedPayoff_def, multilinearPayoff_apply]
  have hcard :
      (∑ a : Fin 2 → Fin 2,
          (∏ j : Fin 2, Function.update (fun _ ↦ y) 0 x j (a j)) * antiCoordinationPayoff 0 a) =
        ∑ a₀ : Fin 2, ∑ a₁ : Fin 2,
          (x a₀ * y a₁) * antiCoordinationPayoff 0 ![a₀, a₁] := by
    let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun a ↦ (a 0, a 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun a ↦ funext fun i ↦ by fin_cases i <;> rfl }
    have hprod :
        (∑ p : Fin 2 × Fin 2, (x p.1 * y p.2) * antiCoordinationPayoff 0 ![p.1, p.2]) =
          ∑ a₀ : Fin 2, ∑ a₁ : Fin 2, (x a₀ * y a₁) * antiCoordinationPayoff 0 ![a₀, a₁] :=
      Fintype.sum_prod_type _
    rw [← hprod]
    refine (Fintype.sum_equiv e
      (fun p : Fin 2 × Fin 2 ↦ (x p.1 * y p.2) * antiCoordinationPayoff 0 ![p.1, p.2])
      (fun a : Fin 2 → Fin 2 ↦
        (∏ j : Fin 2, Function.update (fun _ ↦ y) 0 x j (a j)) * antiCoordinationPayoff 0 a)
      fun p ↦ ?_).symm
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hcard, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [antiCoordinationPayoff_def]

/-- Best-response value of `antiCoordinationPayoff` against $y : \mathrm{Fin}\,2 \to \mathbb{R}$
equals $\max(y_1, y_0)$. -/
theorem bestResponseValue_antiCoordinationPayoff (y : Fin 2 → ℝ) :
    bestResponseValue (symmMixedPayoff antiCoordinationPayoff) y = max (y 1) (y 0) := by
  refine le_antisymm ?_ ?_
  · rw [bestResponseValue_le_iff]
    intro g
    match g with
    | 0 =>
      simp only [symmMixedPayoff_antiCoordinationPayoff, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, add_zero, le_max_left]
    | 1 =>
      simp only [symmMixedPayoff_antiCoordinationPayoff, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), one_mul, zero_mul, zero_add,
        le_max_right]
  · refine max_le ?_ ?_
    · have h0 := le_bestResponseValue (symmMixedPayoff antiCoordinationPayoff) y 0
      simpa only [symmMixedPayoff_antiCoordinationPayoff, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, add_zero] using h0
    · have h1 := le_bestResponseValue (symmMixedPayoff antiCoordinationPayoff) y 1
      simpa only [symmMixedPayoff_antiCoordinationPayoff, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), one_mul, zero_mul, zero_add] using h1

/-- The uniform mixed strategy $(1/2, 1/2)$ on `Fin 2` is a symmetric $0$-equilibrium of
`antiCoordinationPayoff`. -/
theorem isSymmEpsEquilibrium_antiCoordinationPayoff_uniform :
    IsSymmEpsEquilibrium (symmMixedPayoff antiCoordinationPayoff) 0
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  rw [isSymmEpsEquilibrium_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, ?_⟩
  rw [bestResponseValue_antiCoordinationPayoff, symmMixedPayoff_antiCoordinationPayoff]
  norm_num

/-- The uniform mixed strategy $(1/2, 1/2)$ on `Fin 2` is fixed by `approxBRInertiaStep` at
tolerance $\gamma = 0$ for every inertia weight $\alpha \in \mathbb{R}$. -/
theorem approxBRInertiaStep_antiCoordinationPayoff_uniform (α : ℝ) :
    approxBRInertiaStep (symmMixedPayoff antiCoordinationPayoff) 0 α
        (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
      fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  have hset : approxBestResponseSet (symmMixedPayoff antiCoordinationPayoff) 0
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = Finset.univ := by
    ext g
    simp only [mem_approxBestResponseSet_iff, Finset.mem_univ, iff_true,
      bestResponseValue_antiCoordinationPayoff, symmMixedPayoff_antiCoordinationPayoff]
    fin_cases g <;> norm_num [Pi.single_apply]
  funext g
  rw [approxBRInertiaStep_apply, approxBestResponseDist_apply, hset]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- The pure strategy $e_0$ on `Fin 2` fails to be a symmetric $\varepsilon$-equilibrium of
`antiCoordinationPayoff` for every $\varepsilon < 1$. -/
theorem not_isSymmEpsEquilibrium_antiCoordinationPayoff_single_zero {ε : ℝ} (hε : ε < 1) :
    ¬ IsSymmEpsEquilibrium (symmMixedPayoff antiCoordinationPayoff) ε
      (Pi.single (0 : Fin 2) (1 : ℝ)) := by
  rw [isSymmEpsEquilibrium_iff]
  rintro ⟨-, hreg⟩
  rw [bestResponseValue_antiCoordinationPayoff, symmMixedPayoff_antiCoordinationPayoff] at hreg
  have h01 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := by
    simp only [Pi.single_eq_same]
  have h10 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := by
    simp only [Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rw [h01, h10] at hreg
  norm_num at hreg
  linarith

/-- Non-vacuity witness for `IsSymmEpsEquilibrium` on the nontrivial carrier `Fin 2`. -/
theorem exists_nontrivial_isSymmEpsEquilibrium :
    ∃ (u : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ), IsSymmEpsEquilibrium u 0 x :=
  ⟨symmMixedPayoff antiCoordinationPayoff, fun _ ↦ (1 / 2 : ℝ),
    isSymmEpsEquilibrium_antiCoordinationPayoff_uniform⟩

/-- Non-tautology witness for `IsSymmEpsEquilibrium` on the nontrivial carrier `Fin 2`. -/
theorem exists_nontrivial_not_isSymmEpsEquilibrium :
    ∃ (u : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ),
      ProbabilityTheory.IsProbDist x ∧ ¬ IsSymmEpsEquilibrium u 0 x :=
  ⟨symmMixedPayoff antiCoordinationPayoff, Pi.single 0 1,
    ProbabilityTheory.isProbDist_pi_single 0,
    not_isSymmEpsEquilibrium_antiCoordinationPayoff_single_zero zero_lt_one⟩

end Witnesses

end GameTheory
