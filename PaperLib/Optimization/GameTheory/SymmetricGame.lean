module

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Permutation-Invariant Strategic-Form Games and Symmetric Profiles

This module develops symmetry and player-permutation invariance for strategic-form games over a
common action type `A` and arbitrary player index type `ι`, extending
`PaperLib.Optimization.GameTheory.Basic`:

- **Profile permutations**: the right action `permuteProfile π x := x ∘ π` of `Equiv.Perm ι` on
  strategy profiles `ι → A`, its group-action identities (`permuteProfile_one`,
  `permuteProfile_mul`, `permuteProfile_symm_self`, `permuteProfile_self_symm`), bijectivity,
  preservation of constant product sets `Set.pi Set.univ (fun _ ↦ S)`, and equivariance with
  unilateral coordinate updates (`permuteProfile_update`, `permuteProfile_update_symm`).
- **Permutation-invariant games and symmetric profiles**: the invariance predicate
  `IsPermInvariant u` (`u i (permuteProfile π x) = u (π i) x`) and the constant-profile predicate
  `IsSymmetricProfile x` (`∀ i j, x i = x j`), together with characterizations via constant
  profiles (`isSymmetricProfile_iff_exists_const_eq`) and permutation fixed points
  (`isSymmetricProfile_iff_forall_permuteProfile_eq`).
- **Equivariance of solution concepts**: invariance of constrained and unconstrained best responses
  (`isBestResponseOn_permuteProfile_iff`, `isBestResponse_permuteProfile_iff`), $\varepsilon$-Nash
  and pure Nash equilibria (`isEpsNashEquilibriumOn_permuteProfile_iff`,
  `isNashEquilibriumOn_permuteProfile_iff`, `isNashEquilibrium_permuteProfile_iff`), strict
  dominance (`strictlyDominatesOn_permuteProfile_iff`,
  `strictlyDominatesOn_iff_of_isPermInvariant`), and Nikaido–Isoda bifunction and regrets
  (`nikaidoIsoda_permuteProfile`, `playerRegretOn_permuteProfile`,
  `nikaidoIsodaRegretOn_permuteProfile`).
- **Symmetric-profile reduction and anonymous games**: single-player Nash characterization for
  constant profiles (`isNashEquilibriumOn_const_iff_of_isPermInvariant`,
  `isNashEquilibrium_const_iff_of_isPermInvariant`) and permutation-invariance constructors for
  aggregate and empirical-sum games (`isPermInvariant_of_permInvariant_aggregate`,
  `isPermInvariant_of_empirical_sum`).
- **Concrete nontrivial witnesses**: a two-player symmetric anti-coordination game
  (`antiCoordinationPayoff`) exhibiting permutation of asymmetric pure Nash equilibria and an
  asymmetric target game (`asymmetricTargetPayoff`) separating permutation invariance from
  arbitrary strategic games on `Fin 2`.

## Main declarations

- `GameTheory.permuteProfile`, `GameTheory.permuteProfile_def`,
  `GameTheory.permuteProfile_apply`, `GameTheory.permuteProfile_one`,
  `GameTheory.permuteProfile_mul`, `GameTheory.permuteProfile_symm_self`,
  `GameTheory.permuteProfile_update`: player-permutation action on profiles and coordinate-update
  equivariance.
- `GameTheory.IsPermInvariant`, `GameTheory.isPermInvariant_def`,
  `GameTheory.isPermInvariant_iff`, `GameTheory.IsPermInvariant.apply_symm`: permutation-invariant
  strategic-form games.
- `GameTheory.IsSymmetricProfile`, `GameTheory.isSymmetricProfile_def`,
  `GameTheory.isSymmetricProfile_iff`, `GameTheory.isSymmetricProfile_iff_exists_const_eq`,
  `GameTheory.isSymmetricProfile_iff_forall_permuteProfile_eq`: symmetric strategy profiles.
- `GameTheory.isBestResponseOn_permuteProfile_iff`, `GameTheory.isBestResponse_permuteProfile_iff`,
  `GameTheory.isEpsNashEquilibriumOn_permuteProfile_iff`,
  `GameTheory.isNashEquilibriumOn_permuteProfile_iff`,
  `GameTheory.isNashEquilibrium_permuteProfile_iff`,
  `GameTheory.strictlyDominatesOn_permuteProfile_iff`, `GameTheory.nikaidoIsoda_permuteProfile`,
  `GameTheory.playerRegretOn_permuteProfile`, `GameTheory.nikaidoIsodaRegretOn_permuteProfile`:
  invariance of game-theoretic solution concepts and Nikaido–Isoda regret under player
  permutations.
- `GameTheory.isNashEquilibriumOn_const_iff_of_isPermInvariant`,
  `GameTheory.isNashEquilibrium_const_iff_of_isPermInvariant`,
  `GameTheory.isPermInvariant_of_permInvariant_aggregate`,
  `GameTheory.isPermInvariant_of_empirical_sum`: symmetric-profile equilibrium simplification and
  anonymous / mean-field game constructors.
- `GameTheory.antiCoordinationPayoff`, `GameTheory.asymmetricTargetPayoff`,
  `GameTheory.isPermInvariant_antiCoordinationPayoff`,
  `GameTheory.not_isPermInvariant_asymmetricTargetPayoff`: nontrivial two-player symmetry and
  asymmetry witnesses.
-/

@[expose] public section

namespace GameTheory

section ProfilePermutation

variable {ι A : Type*}

/-- Permute a common-action strategy profile $x : \iota \to A$ by a player permutation
$\pi \in \mathrm{Sym}(\iota)$ via $(\pi \cdot x)_i = x_{\pi(i)}$. -/
def permuteProfile (π : Equiv.Perm ι) (x : ι → A) : ι → A :=
  x ∘ π

/-- Definitional equality for `permuteProfile`. -/
theorem permuteProfile_def (π : Equiv.Perm ι) (x : ι → A) :
    permuteProfile π x = x ∘ π :=
  rfl

/-- Pointwise evaluation of `permuteProfile`. -/
@[simp, grind =]
theorem permuteProfile_apply (π : Equiv.Perm ι) (x : ι → A) (i : ι) :
    permuteProfile π x i = x (π i) :=
  rfl

/-- The identity permutation fixes every strategy profile. -/
@[simp]
theorem permuteProfile_one (x : ι → A) : permuteProfile 1 x = x :=
  rfl

/-- Composition law for the right action of `Equiv.Perm ι` on strategy profiles. -/
theorem permuteProfile_mul (π σ : Equiv.Perm ι) (x : ι → A) :
    permuteProfile (π * σ) x = permuteProfile σ (permuteProfile π x) :=
  rfl

/-- Applying $\pi^{-1}$ after $\pi$ recovers the original strategy profile. -/
@[simp]
theorem permuteProfile_symm_self (π : Equiv.Perm ι) (x : ι → A) :
    permuteProfile π.symm (permuteProfile π x) = x := by
  funext i
  simp only [permuteProfile_apply, Equiv.apply_symm_apply]

/-- Applying $\pi$ after $\pi^{-1}$ recovers the original strategy profile. -/
@[simp]
theorem permuteProfile_self_symm (π : Equiv.Perm ι) (x : ι → A) :
    permuteProfile π (permuteProfile π.symm x) = x := by
  funext i
  simp only [permuteProfile_apply, Equiv.symm_apply_apply]

/-- Every permutation fixes constant strategy profiles. -/
@[simp]
theorem permuteProfile_const (π : Equiv.Perm ι) (a : A) :
    permuteProfile π (fun _ ↦ a) = fun _ ↦ a :=
  rfl

/-- Permuting strategy profiles by a fixed player permutation $\pi$ is injective. -/
theorem permuteProfile_injective (π : Equiv.Perm ι) :
    Function.Injective (permuteProfile (A := A) π) := by
  intro x y hxy
  have h := congrArg (permuteProfile π.symm) hxy
  simpa only [permuteProfile_symm_self] using h

/-- Permuting strategy profiles by a fixed player permutation $\pi$ is surjective. -/
theorem permuteProfile_surjective (π : Equiv.Perm ι) :
    Function.Surjective (permuteProfile (A := A) π) :=
  fun y ↦ ⟨permuteProfile π.symm y, permuteProfile_self_symm π y⟩

/-- Permuting strategy profiles by a fixed player permutation $\pi$ is bijective. -/
theorem permuteProfile_bijective (π : Equiv.Perm ι) :
    Function.Bijective (permuteProfile (A := A) π) :=
  ⟨permuteProfile_injective π, permuteProfile_surjective π⟩

/-- A permuted profile lies in the symmetric product set $S^\iota$ if and only if the original
profile lies in $S^\iota$. -/
theorem permuteProfile_mem_pi_const_iff {S : Set A} (π : Equiv.Perm ι) (x : ι → A) :
    permuteProfile π x ∈ Set.pi Set.univ (fun _ ↦ S) ↔ x ∈ Set.pi Set.univ (fun _ ↦ S) := by
  constructor
  · intro hx i _
    simpa only [permuteProfile_apply, Equiv.apply_symm_apply] using hx (π.symm i) trivial
  · intro hx i _
    exact hx (π i) trivial

/-- Equivariance of `permuteProfile` with unilateral coordinate updates: permuting the profile
after updating coordinate $\pi(i)$ to $a$ coincides with updating coordinate $i$ of the permuted
profile to $a$. -/
theorem permuteProfile_update [DecidableEq ι] (π : Equiv.Perm ι) (x : ι → A) (i : ι) (a : A) :
    permuteProfile π (Function.update x (π i) a) = Function.update (permuteProfile π x) i a := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp only [permuteProfile_apply, Function.update_self]
  · have hne : π j ≠ π i := fun h ↦ hji (π.injective h)
    simp only [permuteProfile_apply, Function.update_of_ne hne, Function.update_of_ne hji]

/-- Inverse-coordinate form of `permuteProfile_update`. -/
theorem permuteProfile_update_symm [DecidableEq ι] (π : Equiv.Perm ι) (x : ι → A) (i : ι)
    (a : A) :
    permuteProfile π (Function.update x i a) =
      Function.update (permuteProfile π x) (π.symm i) a := by
  have h := permuteProfile_update π x (π.symm i) a
  simpa only [Equiv.apply_symm_apply] using h

end ProfilePermutation

section SymmetryPredicates

variable {ι A β : Type*}

/-- A common-action strategic-form game $u : \iota \to (\iota \to A) \to \beta$ is
permutation-invariant (symmetric) if permuting players by any $\pi \in \mathrm{Sym}(\iota)$
satisfies $u_i(x \circ \pi) = u_{\pi(i)}(x)$ for every player $i$ and profile $x$. -/
def IsPermInvariant (u : ι → (ι → A) → β) : Prop :=
  ∀ (π : Equiv.Perm ι) (i : ι) (x : ι → A), u i (permuteProfile π x) = u (π i) x

/-- Definitional equality for `IsPermInvariant`. -/
theorem isPermInvariant_def (u : ι → (ι → A) → β) :
    IsPermInvariant u =
      (∀ (π : Equiv.Perm ι) (i : ι) (x : ι → A), u i (permuteProfile π x) = u (π i) x) :=
  rfl

/-- Logical characterization of `IsPermInvariant`. -/
@[grind =]
theorem isPermInvariant_iff {u : ι → (ι → A) → β} :
    IsPermInvariant u ↔
      ∀ (π : Equiv.Perm ι) (i : ι) (x : ι → A), u i (permuteProfile π x) = u (π i) x :=
  Iff.rfl

/-- Direct application of `IsPermInvariant`. -/
theorem IsPermInvariant.apply {u : ι → (ι → A) → β} (hu : IsPermInvariant u) (π : Equiv.Perm ι)
    (i : ι) (x : ι → A) :
    u i (permuteProfile π x) = u (π i) x :=
  hu π i x

/-- Inverse-permutation form of `IsPermInvariant`: $u_{\pi(i)}(x \circ \pi^{-1}) = u_i(x)$. -/
theorem IsPermInvariant.apply_symm {u : ι → (ι → A) → β} (hu : IsPermInvariant u)
    (π : Equiv.Perm ι) (i : ι) (x : ι → A) :
    u (π i) (permuteProfile π.symm x) = u i x := by
  simpa only [Equiv.symm_apply_apply] using hu π.symm (π i) x

/-- In a permutation-invariant game, all players receive the same payoff at any constant profile. -/
theorem IsPermInvariant.apply_const {u : ι → (ι → A) → β} (hu : IsPermInvariant u) (i j : ι)
    (a : A) :
    u i (fun _ ↦ a) = u j (fun _ ↦ a) := by
  classical
  have h := hu (Equiv.swap i j) i (fun _ ↦ a)
  simpa only [permuteProfile_const, Equiv.swap_apply_left] using h

/-- In a permutation-invariant game, unilaterally deviating to $b$ from a constant profile
$a$ yields the same payoff for every player. -/
theorem IsPermInvariant.apply_update_const [DecidableEq ι] {u : ι → (ι → A) → β}
    (hu : IsPermInvariant u) (i j : ι) (a b : A) :
    u i (Function.update (fun _ ↦ a) i b) = u j (Function.update (fun _ ↦ a) j b) := by
  have hupd :
      permuteProfile (Equiv.swap i j) (Function.update (fun _ ↦ a) j b) =
        Function.update (fun _ ↦ a) i b := by
    have h := permuteProfile_update (Equiv.swap i j) (fun _ ↦ a) i b
    simpa only [Equiv.swap_apply_left, permuteProfile_const] using h
  rw [← hupd]
  simpa only [Equiv.swap_apply_left] using
    hu (Equiv.swap i j) i (Function.update (fun _ ↦ a) j b)

/-- A strategy profile $x : \iota \to A$ is symmetric if all players play the same strategy. -/
def IsSymmetricProfile (x : ι → A) : Prop :=
  ∀ i j, x i = x j

/-- Definitional equality for `IsSymmetricProfile`. -/
theorem isSymmetricProfile_def (x : ι → A) :
    IsSymmetricProfile x = (∀ i j, x i = x j) :=
  rfl

/-- Logical characterization of `IsSymmetricProfile`. -/
@[simp, grind =]
theorem isSymmetricProfile_iff {x : ι → A} :
    IsSymmetricProfile x ↔ ∀ i j, x i = x j :=
  Iff.rfl

/-- Every constant strategy profile is symmetric. -/
theorem isSymmetricProfile_const (a : A) : IsSymmetricProfile (fun _ : ι ↦ a) :=
  fun _ _ ↦ rfl

/-- Over a nonempty player set, every symmetric profile is a constant profile. -/
theorem IsSymmetricProfile.exists_const_eq [Nonempty ι] {x : ι → A} (hx : IsSymmetricProfile x) :
    ∃ a : A, x = fun _ ↦ a := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨x i₀, funext fun j ↦ hx j i₀⟩

/-- Over a nonempty player set, a strategy profile is symmetric if and only if it is constant. -/
theorem isSymmetricProfile_iff_exists_const_eq [Nonempty ι] {x : ι → A} :
    IsSymmetricProfile x ↔ ∃ a : A, x = fun _ ↦ a :=
  ⟨IsSymmetricProfile.exists_const_eq, fun ⟨a, ha⟩ ↦ ha ▸ isSymmetricProfile_const a⟩

/-- A strategy profile is symmetric if and only if it is fixed by every player permutation. -/
theorem isSymmetricProfile_iff_forall_permuteProfile_eq {x : ι → A} :
    IsSymmetricProfile x ↔ ∀ π : Equiv.Perm ι, permuteProfile π x = x := by
  constructor
  · intro hx π
    funext i
    exact hx (π i) i
  · intro h i j
    classical
    have hswap := congrFun (h (Equiv.swap i j)) i
    simpa only [permuteProfile_apply, Equiv.swap_apply_left] using hswap.symm

/-- Every player permutation fixes a symmetric strategy profile. -/
theorem IsSymmetricProfile.permuteProfile_eq {x : ι → A} (hx : IsSymmetricProfile x)
    (π : Equiv.Perm ι) :
    permuteProfile π x = x :=
  isSymmetricProfile_iff_forall_permuteProfile_eq.mp hx π

/-- Applying a player permutation preserves and reflects profile symmetry. -/
theorem isSymmetricProfile_permuteProfile_iff (π : Equiv.Perm ι) {x : ι → A} :
    IsSymmetricProfile (permuteProfile π x) ↔ IsSymmetricProfile x := by
  constructor
  · intro hx i j
    have h := hx (π.symm i) (π.symm j)
    simpa only [permuteProfile_apply, Equiv.apply_symm_apply] using h
  · intro hx i j
    exact hx (π i) (π j)

end SymmetryPredicates

section SolutionInvariance

variable {ι A β : Type*}

/-- Equivariance of constrained best responses on a common feasible set $S \subseteq A$ under
player permutations in a permutation-invariant game over any preorder $\beta$. -/
theorem isBestResponseOn_permuteProfile_iff [DecidableEq ι] [Preorder β] {S : Set A}
    {u : ι → (ι → A) → β} (hu : IsPermInvariant u) (π : Equiv.Perm ι) (i : ι) (x : ι → A)
    (a : A) :
    IsBestResponseOn (fun _ ↦ S) u i (permuteProfile π x) a ↔
      IsBestResponseOn (fun _ ↦ S) u (π i) x a := by
  simp only [isBestResponseOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [← permuteProfile_update π x i z, ← permuteProfile_update π x i a, hu.apply, hu.apply]

/-- Equivariance of unconstrained best responses under player permutations in a
permutation-invariant game over any preorder $\beta$. -/
theorem isBestResponse_permuteProfile_iff [DecidableEq ι] [Preorder β] {u : ι → (ι → A) → β}
    (hu : IsPermInvariant u) (π : Equiv.Perm ι) (i : ι) (x : ι → A) (a : A) :
    IsBestResponse u i (permuteProfile π x) a ↔ IsBestResponse u (π i) x a := by
  simpa only [isBestResponseOn_univ_iff] using
    isBestResponseOn_permuteProfile_iff (S := Set.univ) hu π i x a

/-- Invariance of constrained $\varepsilon$-Nash equilibria on $S^\iota$ under player permutations
in a permutation-invariant game. -/
theorem isEpsNashEquilibriumOn_permuteProfile_iff [DecidableEq ι] [Add β] [Preorder β]
    {S : Set A} {u : ι → (ι → A) → β} (hu : IsPermInvariant u) (π : Equiv.Perm ι) (ε : β)
    (x : ι → A) :
    IsEpsNashEquilibriumOn (fun _ ↦ S) u ε (permuteProfile π x) ↔
      IsEpsNashEquilibriumOn (fun _ ↦ S) u ε x := by
  simp only [isEpsNashEquilibriumOn_iff]
  constructor
  · rintro ⟨hmem, hopt⟩
    refine ⟨fun i ↦ ?_, fun i y hy ↦ ?_⟩
    · simpa only [permuteProfile_apply, Equiv.apply_symm_apply] using hmem (π.symm i)
    · have h := hopt (π.symm i) y hy
      rw [← permuteProfile_update π x (π.symm i) y, Equiv.apply_symm_apply, hu.apply, hu.apply,
        Equiv.apply_symm_apply] at h
      exact h
  · rintro ⟨hmem, hopt⟩
    refine ⟨fun i ↦ hmem (π i), fun i y hy ↦ ?_⟩
    rw [← permuteProfile_update π x i y, hu.apply, hu.apply]
    exact hopt (π i) y hy

/-- Invariance of constrained pure Nash equilibria on $S^\iota$ under player permutations in a
permutation-invariant game over any preorder $\beta$. -/
theorem isNashEquilibriumOn_permuteProfile_iff [DecidableEq ι] [Preorder β] {S : Set A}
    {u : ι → (ι → A) → β} (hu : IsPermInvariant u) (π : Equiv.Perm ι) (x : ι → A) :
    IsNashEquilibriumOn (fun _ ↦ S) u (permuteProfile π x) ↔
      IsNashEquilibriumOn (fun _ ↦ S) u x := by
  simp only [isNashEquilibriumOn_iff_forall_isBestResponseOn, permuteProfile_apply]
  constructor
  · intro h i
    have hi := (isBestResponseOn_permuteProfile_iff hu π (π.symm i) x (x i)).mp
      (by simpa only [Equiv.apply_symm_apply] using h (π.symm i))
    rw [Equiv.apply_symm_apply] at hi
    exact hi
  · intro h i
    exact (isBestResponseOn_permuteProfile_iff hu π i x (x (π i))).mpr (h (π i))

/-- Invariance of unconstrained pure Nash equilibria under player permutations in a
permutation-invariant game over any preorder $\beta$. -/
theorem isNashEquilibrium_permuteProfile_iff [DecidableEq ι] [Preorder β] {u : ι → (ι → A) → β}
    (hu : IsPermInvariant u) (π : Equiv.Perm ι) (x : ι → A) :
    IsNashEquilibrium u (permuteProfile π x) ↔ IsNashEquilibrium u x := by
  simpa only [isNashEquilibriumOn_univ_iff] using
    isNashEquilibriumOn_permuteProfile_iff (S := Set.univ) hu π x

/-- Invariance of strict dominance on $S^\iota$ under player permutations in a permutation-invariant
game over any preorder $\beta$. -/
theorem strictlyDominatesOn_permuteProfile_iff [DecidableEq ι] [Preorder β] {S : Set A}
    {u : ι → (ι → A) → β} (hu : IsPermInvariant u) (π : Equiv.Perm ι) (i : ι) (a b : A) :
    StrictlyDominatesOn (fun _ ↦ S) u i a b ↔ StrictlyDominatesOn (fun _ ↦ S) u (π i) a b := by
  simp only [strictlyDominatesOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hpx : permuteProfile π x ∈ Set.pi Set.univ (fun _ ↦ S) :=
      (permuteProfile_mem_pi_const_iff π x).mpr hx
    have hlt := h (permuteProfile π x) hpx
    rw [← permuteProfile_update π x i b, ← permuteProfile_update π x i a, hu.apply, hu.apply] at hlt
    exact hlt
  · have hpx : permuteProfile π.symm x ∈ Set.pi Set.univ (fun _ ↦ S) :=
      (permuteProfile_mem_pi_const_iff π.symm x).mpr hx
    have hlt := h (permuteProfile π.symm x) hpx
    have hupd_b : Function.update x i b =
        permuteProfile π (Function.update (permuteProfile π.symm x) (π i) b) := by
      rw [permuteProfile_update, permuteProfile_self_symm]
    have hupd_a : Function.update x i a =
        permuteProfile π (Function.update (permuteProfile π.symm x) (π i) a) := by
      rw [permuteProfile_update, permuteProfile_self_symm]
    rw [hupd_b, hupd_a, hu.apply, hu.apply]
    exact hlt

/-- In a permutation-invariant game, strict dominance on $S^\iota$ is independent of the player
index. -/
theorem strictlyDominatesOn_iff_of_isPermInvariant [DecidableEq ι] [Preorder β] {S : Set A}
    {u : ι → (ι → A) → β} (hu : IsPermInvariant u) (i j : ι) (a b : A) :
    StrictlyDominatesOn (fun _ ↦ S) u i a b ↔ StrictlyDominatesOn (fun _ ↦ S) u j a b := by
  have h := strictlyDominatesOn_permuteProfile_iff (S := S) hu (Equiv.swap i j) i a b
  rw [Equiv.swap_apply_left] at h
  exact h

/-- Joint permutation invariance of the Nikaido–Isoda bifunction over any finite player set and
additive commutative group. -/
theorem nikaidoIsoda_permuteProfile [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    {u : ι → (ι → A) → β} (hu : IsPermInvariant u) (π : Equiv.Perm ι) (x y : ι → A) :
    nikaidoIsoda u (permuteProfile π x) (permuteProfile π y) = nikaidoIsoda u x y := by
  simp only [nikaidoIsoda_apply, permuteProfile_apply]
  have hterm : ∀ i : ι,
      u i (Function.update (permuteProfile π x) i (y (π i))) - u i (permuteProfile π x) =
        u (π i) (Function.update x (π i) (y (π i))) - u (π i) x := by
    intro i
    rw [← permuteProfile_update π x i (y (π i)), hu.apply, hu.apply]
  simp_rw [hterm]
  exact Equiv.sum_comp π (fun j ↦ u j (Function.update x j (y j)) - u j x)

/-- Equivariance of individual unilateral regret under player permutations. -/
theorem playerRegretOn_permuteProfile [DecidableEq ι] {S : Set A} {u : ι → (ι → A) → ℝ}
    (hu : IsPermInvariant u) (π : Equiv.Perm ι) (i : ι) (x : ι → A) :
    playerRegretOn (fun _ ↦ S) u i (permuteProfile π x) =
      playerRegretOn (fun _ ↦ S) u (π i) x := by
  simp only [playerRegretOn_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  rw [← permuteProfile_update π x i y, hu.apply, hu.apply]

/-- Permutation invariance of aggregate Nikaido–Isoda regret over $S^\iota$. -/
theorem nikaidoIsodaRegretOn_permuteProfile [Fintype ι] [DecidableEq ι] {S : Set A}
    {u : ι → (ι → A) → ℝ} (hu : IsPermInvariant u) (π : Equiv.Perm ι) (x : ι → A) :
    nikaidoIsodaRegretOn (fun _ ↦ S) u (permuteProfile π x) =
      nikaidoIsodaRegretOn (fun _ ↦ S) u x := by
  simp only [nikaidoIsodaRegretOn_def]
  congr 1
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨permuteProfile π.symm y, (permuteProfile_mem_pi_const_iff π.symm y).mpr hy, ?_⟩
    dsimp only
    rw [← nikaidoIsoda_permuteProfile hu π x (permuteProfile π.symm y), permuteProfile_self_symm]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨permuteProfile π y, (permuteProfile_mem_pi_const_iff π y).mpr hy, ?_⟩
    exact nikaidoIsoda_permuteProfile hu π x y

end SolutionInvariance

section SymmetricProfileAndAnonymous

variable {ι A β : Type*}

/-- Single-player Nash equilibrium criterion at a symmetric constant profile: in a
permutation-invariant game, the constant profile `fun _ ↦ a` is a constrained Nash equilibrium on
$S^\iota$ if and only if $a \in S$ and a single representative player $i_0$ cannot profitably
deviate within $S$. -/
theorem isNashEquilibriumOn_const_iff_of_isPermInvariant [DecidableEq ι] [Preorder β] {S : Set A}
    {u : ι → (ι → A) → β} (hu : IsPermInvariant u) (i₀ : ι) (a : A) :
    IsNashEquilibriumOn (fun _ ↦ S) u (fun _ ↦ a) ↔
      a ∈ S ∧ ∀ b ∈ S, u i₀ (Function.update (fun _ ↦ a) i₀ b) ≤ u i₀ (fun _ ↦ a) := by
  rw [isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨hmem, hopt⟩
    exact ⟨hmem i₀, fun b hb ↦ hopt i₀ b hb⟩
  · rintro ⟨ha, hopt⟩
    refine ⟨fun _ ↦ ha, fun i b hb ↦ ?_⟩
    rw [hu.apply_update_const i i₀ a b, hu.apply_const i i₀ a]
    exact hopt b hb

/-- Unconstrained single-player Nash equilibrium criterion at a constant profile in a
permutation-invariant game. -/
theorem isNashEquilibrium_const_iff_of_isPermInvariant [DecidableEq ι] [Preorder β]
    {u : ι → (ι → A) → β} (hu : IsPermInvariant u) (i₀ : ι) (a : A) :
    IsNashEquilibrium u (fun _ ↦ a) ↔
      ∀ b : A, u i₀ (Function.update (fun _ ↦ a) i₀ b) ≤ u i₀ (fun _ ↦ a) := by
  simpa only [isNashEquilibriumOn_univ_iff, Set.mem_univ, true_and, forall_const] using
    isNashEquilibriumOn_const_iff_of_isPermInvariant (S := Set.univ) hu i₀ a

/-- Anonymous / mean-field game constructor: any game whose payoff $u_i(x) = F(x_i, G(x))$ depends
only on player $i$'s own action $x_i$ and a permutation-invariant aggregate $G(x)$ is
permutation-invariant. -/
theorem isPermInvariant_of_permInvariant_aggregate {γ : Type*} (F : A → γ → β) (G : (ι → A) → γ)
    (hG : ∀ (π : Equiv.Perm ι) (x : ι → A), G (permuteProfile π x) = G x) :
    IsPermInvariant (fun i x ↦ F (x i) (G x)) := by
  intro π i x
  simp only [permuteProfile_apply, hG π x]

/-- Empirical-sum game constructor: over any finite player set $\iota$ and additive commutative
monoid $M$, any payoff of the form $u_i(x) = F(x_i, \sum_j \varphi(x_j))$ is
permutation-invariant. -/
theorem isPermInvariant_of_empirical_sum [Fintype ι] {M : Type*} [AddCommMonoid M]
    (F : A → M → β) (φ : A → M) :
    IsPermInvariant (fun (i : ι) (x : ι → A) ↦ F (x i) (∑ j : ι, φ (x j))) :=
  isPermInvariant_of_permInvariant_aggregate F (fun x : ι → A ↦ ∑ j : ι, φ (x j)) fun π x ↦
    Equiv.sum_comp π (fun j : ι ↦ φ (x j))

end SymmetricProfileAndAnonymous

section Witnesses

/-- Two-player symmetric anti-coordination game on `Fin 2`: both players earn $1$ when they select
distinct actions and $0$ when they collide. -/
def antiCoordinationPayoff : Fin 2 → (Fin 2 → Fin 2) → ℝ :=
  fun _ x ↦ if x 0 = x 1 then 0 else 1

/-- Definitional equality for `antiCoordinationPayoff`. -/
theorem antiCoordinationPayoff_def (i : Fin 2) (x : Fin 2 → Fin 2) :
    antiCoordinationPayoff i x = if x 0 = x 1 then 0 else 1 :=
  rfl

/-- `antiCoordinationPayoff` is permutation-invariant on `Fin 2`. -/
theorem isPermInvariant_antiCoordinationPayoff : IsPermInvariant antiCoordinationPayoff := by
  intro π i x
  simp only [antiCoordinationPayoff_def, permuteProfile_apply]
  have hiff : (x (π 0) = x (π 1)) ↔ (x 0 = x 1) := by
    have h01 : π 0 ≠ π 1 := fun h ↦ by
      have h0 : (0 : Fin 2) = 1 := π.injective h
      exact absurd h0 (by decide)
    match h0 : π 0, h1 : π 1 with
    | 0, 0 => exact absurd (h0.trans h1.symm) h01
    | 0, 1 => exact Iff.rfl
    | 1, 0 => exact eq_comm
    | 1, 1 => exact absurd (h0.trans h1.symm) h01
  simp only [hiff]

/-- The action profile `(0, 1)` on `Fin 2` is not symmetric. -/
theorem not_isSymmetricProfile_zero_one : ¬ IsSymmetricProfile (![0, 1] : Fin 2 → Fin 2) := by
  intro h
  have h01 : (![0, 1] : Fin 2 → Fin 2) 0 = (![0, 1] : Fin 2 → Fin 2) 1 := h 0 1
  exact absurd h01 (by decide)

/-- Swapping the two players maps the profile `(0, 1)` to `(1, 0)`. -/
theorem permuteProfile_swap_zero_one :
    permuteProfile (Equiv.swap (0 : Fin 2) 1) (![0, 1] : Fin 2 → Fin 2) = ![1, 0] := by
  funext i
  fin_cases i <;> decide

/-- The asymmetric profile `(0, 1)` is a pure Nash equilibrium of `antiCoordinationPayoff`. -/
theorem isNashEquilibrium_antiCoordinationPayoff_zero_one :
    IsNashEquilibrium antiCoordinationPayoff (![0, 1] : Fin 2 → Fin 2) := by
  rw [isNashEquilibrium_iff]
  intro i y
  fin_cases i <;> fin_cases y <;> norm_num [antiCoordinationPayoff_def]

/-- By permutation invariance, the permuted profile `(1, 0)` is also a pure Nash equilibrium of
`antiCoordinationPayoff`. -/
theorem isNashEquilibrium_antiCoordinationPayoff_one_zero :
    IsNashEquilibrium antiCoordinationPayoff (![1, 0] : Fin 2 → Fin 2) := by
  rw [← permuteProfile_swap_zero_one]
  exact (isNashEquilibrium_permuteProfile_iff isPermInvariant_antiCoordinationPayoff
    (Equiv.swap (0 : Fin 2) 1) ![0, 1]).mpr isNashEquilibrium_antiCoordinationPayoff_zero_one

/-- Two-player asymmetric target game on `Fin 2`: player $i$ earns $1$ precisely when playing
action $i$ and $0$ otherwise. -/
def asymmetricTargetPayoff : Fin 2 → (Fin 2 → Fin 2) → ℝ :=
  fun i x ↦ if x i = i then 1 else 0

/-- Definitional equality for `asymmetricTargetPayoff`. -/
theorem asymmetricTargetPayoff_def (i : Fin 2) (x : Fin 2 → Fin 2) :
    asymmetricTargetPayoff i x = if x i = i then 1 else 0 :=
  rfl

/-- The profile `(0, 1)` is a pure Nash equilibrium of `asymmetricTargetPayoff`. -/
theorem isNashEquilibrium_asymmetricTargetPayoff_zero_one :
    IsNashEquilibrium asymmetricTargetPayoff (![0, 1] : Fin 2 → Fin 2) := by
  rw [isNashEquilibrium_iff]
  intro i y
  fin_cases i <;> fin_cases y <;> norm_num [asymmetricTargetPayoff_def]

/-- The permuted profile `(1, 0)` is not a pure Nash equilibrium of `asymmetricTargetPayoff`. -/
theorem not_isNashEquilibrium_asymmetricTargetPayoff_one_zero :
    ¬ IsNashEquilibrium asymmetricTargetPayoff (![1, 0] : Fin 2 → Fin 2) := by
  rw [isNashEquilibrium_iff]
  intro h
  have h0 := h 0 0
  norm_num [asymmetricTargetPayoff_def] at h0

/-- `asymmetricTargetPayoff` is not permutation-invariant on `Fin 2`. -/
theorem not_isPermInvariant_asymmetricTargetPayoff :
    ¬ IsPermInvariant asymmetricTargetPayoff := by
  intro hu
  have h10 : IsNashEquilibrium asymmetricTargetPayoff (![1, 0] : Fin 2 → Fin 2) := by
    rw [← permuteProfile_swap_zero_one]
    exact (isNashEquilibrium_permuteProfile_iff hu (Equiv.swap (0 : Fin 2) 1) ![0, 1]).mpr
      isNashEquilibrium_asymmetricTargetPayoff_zero_one
  exact not_isNashEquilibrium_asymmetricTargetPayoff_one_zero h10

/-- Non-vacuity witness for `IsPermInvariant` on the nontrivial carrier `Fin 2`. -/
theorem exists_nontrivial_isPermInvariant :
    ∃ u : Fin 2 → (Fin 2 → Fin 2) → ℝ, IsPermInvariant u :=
  ⟨antiCoordinationPayoff, isPermInvariant_antiCoordinationPayoff⟩

/-- Non-tautology witness for `IsPermInvariant` on the nontrivial carrier `Fin 2`. -/
theorem exists_nontrivial_not_isPermInvariant :
    ∃ u : Fin 2 → (Fin 2 → Fin 2) → ℝ, ¬ IsPermInvariant u :=
  ⟨asymmetricTargetPayoff, not_isPermInvariant_asymmetricTargetPayoff⟩

/-- Non-vacuity witness for `IsSymmetricProfile` on the nontrivial carrier `Fin 2`. -/
theorem exists_nontrivial_isSymmetricProfile :
    ∃ x : Fin 2 → Fin 2, IsSymmetricProfile x :=
  ⟨fun _ ↦ 0, isSymmetricProfile_const 0⟩

/-- Non-tautology witness for `IsSymmetricProfile` on the nontrivial carrier `Fin 2`. -/
theorem exists_nontrivial_not_isSymmetricProfile :
    ∃ x : Fin 2 → Fin 2, ¬ IsSymmetricProfile x :=
  ⟨![0, 1], not_isSymmetricProfile_zero_one⟩

end Witnesses

end GameTheory
