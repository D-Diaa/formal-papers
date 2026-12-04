module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Analysis.SpringSystem.Basic
public import TauCeti.Analysis.SpringSystem.ThreeParticle

import Mathlib.Tactic.TFAE

/-!
# Hookean Network Laplacians, Dirichlet Static Equilibrium, and Series--Parallel Reduction

This module develops the vector-valued theory of zero-rest-length Hookean spring networks (and
transverse displacements of prestressed elastic networks) over arbitrary finite vertex sets, real
vector spaces, real seminormed spaces, and real inner product spaces (`PaperLib.PotentialTheory`
namespace), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a finite vertex set $V$ and an edge-stiffness matrix $c : V \to V \to \mathbb{R}$, we define
the $\mathbb{R}$-linear Hookean network Laplacian $L_c : (V \to E) \to (V \to E)$, the quadratic
Hookean elastic (discrete Dirichlet) energy $\mathcal{E}_c(u)$, the total potential energy
$\mathcal{J}_{c, f}(u)$ under external nodal forces $f$, the simple undirected positive-stiffness
graph $G_+(c)$, and the harmonic-mean stiffness and equilibrium midpoint operators for two-spring
series chains.

## Main definitions

* `PaperLib.PotentialTheory.hookeanLaplacian`: vector-valued Hookean network Laplacian
  $(L_c u)_i = \sum_{j \in V} c_{i j} (u_i - u_j)$.
* `PaperLib.PotentialTheory.hookeanEnergy`: Hookean elastic (discrete Dirichlet) energy
  $\mathcal{E}_c(u) = \frac{1}{4} \sum_{i, j \in V} c_{i j} \|u_i - u_j\|^2$.
* `PaperLib.PotentialTheory.hookeanTotalPotential`: total Hookean potential energy
  $\mathcal{J}_{c, f}(u) = \mathcal{E}_c(u) - \sum_{i \in V} \langle f_i, u_i \rangle$.
* `PaperLib.PotentialTheory.posStiffnessGraph`: undirected positive-stiffness graph $G_+(c)$ on
  $V$.
* `PaperLib.PotentialTheory.seriesStiffness`, `PaperLib.PotentialTheory.seriesMidpoint`:
  effective series stiffness and equilibrium internal midpoint of two springs in series.

## Main results

* `PaperLib.PotentialTheory.hookeanLaplacian_threeParticle_eq_neg_threeParticleForceMatrix`,
  `PaperLib.PotentialTheory.hookeanEnergy_fin_two_eq_springPotential`: bridges to
  `TauCeti.threeParticleForceMatrix` and `TauCeti.springPotential`.
* `PaperLib.PotentialTheory.sum_inner_hookeanLaplacian_eq`,
  `PaperLib.PotentialTheory.sum_inner_hookeanLaplacian_comm`,
  `PaperLib.PotentialTheory.sum_inner_hookeanLaplacian_self`,
  `PaperLib.PotentialTheory.sum_hookeanLaplacian_eq_zero`,
  `PaperLib.PotentialTheory.sum_eq_zero_of_hookeanLaplacian_eq`,
  `PaperLib.PotentialTheory.hookeanLaplacian_eq_zero_tfae`,
  `PaperLib.PotentialTheory.hookeanLaplacian_eq_zero_iff_exists_const_of_connected`: discrete
  Green's identities, zero net internal force, three-way kernel equivalence, and connected
  constant-field rigidity.
* `PaperLib.PotentialTheory.hookeanTotalPotential_sub_eq_hookeanEnergy`,
  `PaperLib.PotentialTheory.forall_le_hookeanTotalPotential_iff_equilibrium`,
  `PaperLib.PotentialTheory.eq_of_hookeanLaplacian_eq_on_compl_of_reachable`,
  `PaperLib.PotentialTheory.hookeanTotalPotential_lt_of_ne_of_reachable`: exact quadratic excess
  identity, Dirichlet variational principle, grounded equilibrium uniqueness, and strict global
  optimality.
* `PaperLib.PotentialTheory.hookeanLaplacian_add_stiffness`,
  `PaperLib.PotentialTheory.hookeanEnergy_add_stiffness`,
  `PaperLib.PotentialTheory.hookeanEnergy_mono`,
  `PaperLib.PotentialTheory.hookeanEnergy_equilibrium_le_of_le`,
  `PaperLib.PotentialTheory.inv_seriesStiffness`,
  `PaperLib.PotentialTheory.seriesMidpoint_force_balance`,
  `PaperLib.PotentialTheory.series_spring_energy_eq`,
  `PaperLib.PotentialTheory.series_spring_energy_ge`,
  `PaperLib.PotentialTheory.series_spring_energy_eq_iff`: parallel stiffness addition, Rayleigh's
  monotonicity principle, and exact variational series elimination.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer New York, 1989,
  DOI `10.1007/978-1-4757-2063-1`.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical Society,
  2012, DOI `10.1090/gsm/140`.
* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. **23** (1973), no. 2,
  298–305, DOI `10.21136/cmj.1973.101168`.
* A. M. Perelomov, *Integrable Systems of Classical Mechanics and Lie Algebras*, Birkhäuser Basel,
  1990, DOI `10.1007/978-3-0348-9257-5`.
* N. M. M. de Abreu, *Old and new results on algebraic connectivity of graphs*, Linear Algebra Appl.
  **423** (2007; online 2006), no. 1, 53–73, DOI `10.1016/j.laa.2006.08.017`.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace PaperLib.PotentialTheory

/-! ### Hookean network Laplacian, elastic energy, total potential, and positive-stiffness graph -/

section HookeanLaplacian

variable {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]

/-- The **Hookean network Laplacian** $L_c : (V \to E) \toₗ[\mathbb{R}] (V \to E)$ associated to an
edge-stiffness matrix $c : V \to V \to \mathbb{R}$, acting at vertex $i \in V$ by
$(L_c u)_i = \sum_{j \in V} c_{i j} (u_i - u_j)$. -/
noncomputable def hookeanLaplacian (c : V → V → ℝ) : (V → E) →ₗ[ℝ] (V → E) where
  toFun u i := ∑ j : V, c i j • (u i - u j)
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, add_sub_add_comm]
  map_smul' r u := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, smul_comm]

/-- Definitional unfolding of `PaperLib.PotentialTheory.hookeanLaplacian c u` as the nodal sum
function `fun i ↦ ∑ j, c i j • (u i - u j)`. -/
theorem hookeanLaplacian_def (c : V → V → ℝ) (u : V → E) :
    hookeanLaplacian c u = fun i ↦ ∑ j : V, c i j • (u i - u j) :=
  (rfl)

/-- Evaluation of `PaperLib.PotentialTheory.hookeanLaplacian c u` at vertex `i`. -/
@[simp, grind =]
theorem hookeanLaplacian_apply (c : V → V → ℝ) (u : V → E) (i : V) :
    hookeanLaplacian c u i = ∑ j : V, c i j • (u i - u j) :=
  (rfl)

/-- Every constant configuration `fun _ ↦ u₀` lies in the kernel of
`PaperLib.PotentialTheory.hookeanLaplacian c`. -/
@[simp]
theorem hookeanLaplacian_const (c : V → V → ℝ) (u₀ : E) :
    hookeanLaplacian c (fun _ ↦ u₀) = 0 := by
  ext i; simp

/-- Every constant configuration `Function.const V u₀` lies in the kernel of
`PaperLib.PotentialTheory.hookeanLaplacian c`. -/
@[simp, grind =]
theorem hookeanLaplacian_function_const (c : V → V → ℝ) (u₀ : E) :
    hookeanLaplacian c (Function.const V u₀) = 0 := by
  ext i; simp

/-- Shifting a configuration by a uniform vector $u_0 \in E$ leaves
`PaperLib.PotentialTheory.hookeanLaplacian` unchanged. -/
theorem hookeanLaplacian_add_const (c : V → V → ℝ) (u : V → E) (u₀ : E) :
    hookeanLaplacian c (fun i ↦ u i + u₀) = hookeanLaplacian c u := by
  have hshift : (fun i : V ↦ u i + u₀) = u + fun _ ↦ u₀ := rfl
  rw [hshift, map_add, hookeanLaplacian_const, add_zero]

/-- For zero stiffnesses, `PaperLib.PotentialTheory.hookeanLaplacian` is the zero linear map. -/
@[simp, grind =]
theorem hookeanLaplacian_zero_stiffness :
    hookeanLaplacian (0 : V → V → ℝ) = (0 : (V → E) →ₗ[ℝ] (V → E)) := by
  ext u i; simp

/-- Scaling the stiffness matrix by `r : ℝ` scales `PaperLib.PotentialTheory.hookeanLaplacian`
by `r`. -/
@[simp, grind =]
theorem hookeanLaplacian_smul_stiffness (r : ℝ) (c : V → V → ℝ) :
    hookeanLaplacian (r • c) = r • (hookeanLaplacian c : (V → E) →ₗ[ℝ] (V → E)) := by
  ext u i; simp [Finset.smul_sum, mul_smul]

/-- For symmetric stiffnesses $c_{i j} = c_{j i}$, the sum of internal restoring forces
$\sum_{i \in V} (L_c u)_i$ vanishes identically on any real vector space $E$. -/
theorem sum_hookeanLaplacian_eq_zero {c : V → V → ℝ} (hc : ∀ i j, c i j = c j i) (u : V → E) :
    ∑ i : V, hookeanLaplacian c u i = 0 := by
  simp only [hookeanLaplacian_apply]
  have hswap : (∑ i : V, ∑ j : V, c i j • (u i - u j)) =
      -(∑ i : V, ∑ j : V, c i j • (u i - u j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc j i, ← smul_neg, neg_sub]
  have htwo : (2 : ℝ) • ∑ i : V, ∑ j : V, c i j • (u i - u j) = 0 := by
    rw [two_smul]
    nth_rw 1 [hswap]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Necessary load-compatibility condition: if $L_c u = f$ for a symmetric stiffness matrix $c$,
then the external load field has zero total sum $\sum_{i \in V} f_i = 0$. -/
theorem sum_eq_zero_of_hookeanLaplacian_eq {c : V → V → ℝ} (hc : ∀ i j, c i j = c j i)
    {u f : V → E} (huf : hookeanLaplacian c u = f) :
    ∑ i : V, f i = 0 := by
  rw [← huf]
  exact sum_hookeanLaplacian_eq_zero hc u

end HookeanLaplacian

/-- On three particles on a line (`Fin 3 → ℝ`) with unit nearest-neighbor stiffnesses
($c_{0 1} = c_{1 0} = c_{1 2} = c_{2 1} = 1$ and $c_{0 2} = c_{2 0} = 0$), the Hookean network
Laplacian equals the negative of the linearized force `TauCeti.threeParticleForceMatrix *ᵥ x`. -/
theorem hookeanLaplacian_threeParticle_eq_neg_threeParticleForceMatrix {c : Fin 3 → Fin 3 → ℝ}
    (hc01 : c 0 1 = 1) (hc02 : c 0 2 = 0) (hc10 : c 1 0 = 1) (hc12 : c 1 2 = 1)
    (hc20 : c 2 0 = 0) (hc21 : c 2 1 = 1) (x : Fin 3 → ℝ) :
    hookeanLaplacian c x = -(TauCeti.threeParticleForceMatrix *ᵥ x) := by
  rw [TauCeti.threeParticleForceMatrix_mulVec]
  ext i
  fin_cases i
  · simp [Fin.sum_univ_three, hc01, hc02]
  · simp [Fin.sum_univ_three, hc10, hc12]; ring
  · simp [Fin.sum_univ_three, hc20, hc21]

section HookeanEnergy

variable {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]

/-- The **Hookean elastic energy** (or vector discrete Dirichlet energy)
$\mathcal{E}_c(u) = \frac{1}{4} \sum_{i \in V} \sum_{j \in V} c_{i j} \|u_i - u_j\|^2$ of a
configuration $u : V \to E$ in a seminormed group $E$. -/
noncomputable def hookeanEnergy (c : V → V → ℝ) (u : V → E) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, c i j * ‖u i - u j‖ ^ 2

/-- Definitional unfolding of `PaperLib.PotentialTheory.hookeanEnergy c u` as
`(1 / 4) * ∑ i, ∑ j, c i j * ‖u i - u j‖ ^ 2`. -/
theorem hookeanEnergy_def (c : V → V → ℝ) (u : V → E) :
    hookeanEnergy c u = (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, c i j * ‖u i - u j‖ ^ 2 :=
  (rfl)

/-- The Hookean elastic energy of the zero configuration is `0`. -/
@[simp, grind =]
theorem hookeanEnergy_zero (c : V → V → ℝ) :
    hookeanEnergy c (0 : V → E) = 0 := by
  simp [hookeanEnergy_def]

/-- The Hookean elastic energy of any constant configuration `fun _ ↦ u₀` is `0`. -/
@[simp]
theorem hookeanEnergy_const (c : V → V → ℝ) (u₀ : E) :
    hookeanEnergy c (fun _ ↦ u₀) = 0 := by
  simp [hookeanEnergy_def]

/-- The Hookean elastic energy of any constant configuration `Function.const V u₀` is `0`. -/
@[simp, grind =]
theorem hookeanEnergy_function_const (c : V → V → ℝ) (u₀ : E) :
    hookeanEnergy c (Function.const V u₀) = 0 := by
  simp [hookeanEnergy_def]

/-- For zero stiffnesses, `PaperLib.PotentialTheory.hookeanEnergy` vanishes on every
configuration. -/
@[simp, grind =]
theorem hookeanEnergy_zero_stiffness (u : V → E) :
    hookeanEnergy (0 : V → V → ℝ) u = 0 := by
  simp [hookeanEnergy_def]

/-- Negating a configuration leaves `PaperLib.PotentialTheory.hookeanEnergy` unchanged. -/
@[simp]
theorem hookeanEnergy_neg (c : V → V → ℝ) (u : V → E) :
    hookeanEnergy c (-u) = hookeanEnergy c u := by
  simp only [hookeanEnergy_def, Pi.neg_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show -u i - -u j = -(u i - u j) by abel, norm_neg]

/-- Shifting a configuration by a uniform vector `u₀ : E` leaves
`PaperLib.PotentialTheory.hookeanEnergy` unchanged. -/
@[simp]
theorem hookeanEnergy_add_const (c : V → V → ℝ) (u : V → E) (u₀ : E) :
    hookeanEnergy c (fun i ↦ u i + u₀) = hookeanEnergy c u := by
  simp [hookeanEnergy_def, add_sub_add_right_eq_sub]

/-- Scaling a displacement field by $r \in \mathbb{R}$ scales
`PaperLib.PotentialTheory.hookeanEnergy` by $r^2$. -/
theorem hookeanEnergy_smul [NormedSpace ℝ E] (c : V → V → ℝ) (r : ℝ) (u : V → E) :
    hookeanEnergy c (r • u) = r ^ 2 * hookeanEnergy c u := by
  simp only [hookeanEnergy_def, Pi.smul_apply]
  have hsum : (∑ i : V, ∑ j : V, c i j * ‖r • u i - r • u j‖ ^ 2) =
      r ^ 2 * ∑ i : V, ∑ j : V, c i j * ‖u i - u j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hsum]; ring

/-- When all off-diagonal stiffnesses are nonnegative ($c_{i j} \ge 0$ for $i \neq j$), the Hookean
elastic energy is nonnegative for every configuration $u : V \to E$. -/
theorem hookeanEnergy_nonneg {c : V → V → ℝ} (hc : ∀ i j, i ≠ j → 0 ≤ c i j) (u : V → E) :
    0 ≤ hookeanEnergy c u := by
  rw [hookeanEnergy_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_nonneg (hc i j hij) (sq_nonneg _)

/-- Two-particle specialization: on `Fin 2 → E` with symmetric coupling
$c_{0 1} = c_{1 0} = \kappa$, `PaperLib.PotentialTheory.hookeanEnergy` coincides with the
single-spring potential `TauCeti.springPotential κ 0 (u 1 - u 0)` at zero rest length. -/
theorem hookeanEnergy_fin_two_eq_springPotential {c : Fin 2 → Fin 2 → ℝ} {κ : ℝ}
    (hc01 : c 0 1 = κ) (hc10 : c 1 0 = κ) (u : Fin 2 → E) :
    hookeanEnergy c u = TauCeti.springPotential κ 0 (u 1 - u 0) := by
  rw [hookeanEnergy_def, TauCeti.springPotential_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  rw [hc01, hc10, norm_sub_rev (u 0) (u 1)]
  simp only [sub_self, norm_zero, sub_zero]
  ring

end HookeanEnergy

section TotalPotential

variable {V F : Type*} [Fintype V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **total Hookean potential energy**
$\mathcal{J}_{c, f}(u) = \mathcal{E}_c(u) - \sum_{i \in V} \langle f_i, u_i \rangle_{\mathbb{R}}$
of a configuration $u : V \to F$ subject to external nodal forces $f : V \to F$. -/
noncomputable def hookeanTotalPotential (c : V → V → ℝ) (f u : V → F) : ℝ :=
  hookeanEnergy c u - ∑ i : V, ⟪f i, u i⟫_ℝ

/-- Definitional unfolding of `PaperLib.PotentialTheory.hookeanTotalPotential c f u` as
`hookeanEnergy c u - ∑ i, ⟪f i, u i⟫_ℝ`. -/
theorem hookeanTotalPotential_def (c : V → V → ℝ) (f u : V → F) :
    hookeanTotalPotential c f u = hookeanEnergy c u - ∑ i : V, ⟪f i, u i⟫_ℝ :=
  (rfl)

/-- At the zero configuration, `PaperLib.PotentialTheory.hookeanTotalPotential` vanishes. -/
@[simp, grind =]
theorem hookeanTotalPotential_zero_right (c : V → V → ℝ) (f : V → F) :
    hookeanTotalPotential c f 0 = 0 := by
  simp [hookeanTotalPotential_def]

/-- Under zero external force, `PaperLib.PotentialTheory.hookeanTotalPotential` reduces to
`PaperLib.PotentialTheory.hookeanEnergy`. -/
@[simp, grind =]
theorem hookeanTotalPotential_zero_force (c : V → V → ℝ) (u : V → F) :
    hookeanTotalPotential c 0 u = hookeanEnergy c u := by
  simp [hookeanTotalPotential_def]

end TotalPotential

section PosStiffnessGraph

/-- The **positive-stiffness graph** $G_+(c)$ on vertex type $V$: two distinct vertices $i \neq j$
are adjacent if and only if $c_{i j} > 0$ or $c_{j i} > 0$. -/
@[expose]
def posStiffnessGraph {V : Type*} (c : V → V → ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (0 < c i j ∨ 0 < c j i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `PaperLib.PotentialTheory.posStiffnessGraph c`: distinct
vertices `i ≠ j` with `0 < c i j ∨ 0 < c j i`. -/
@[simp, grind =]
theorem posStiffnessGraph_adj {V : Type*} (c : V → V → ℝ) (i j : V) :
    (posStiffnessGraph c).Adj i j ↔ i ≠ j ∧ (0 < c i j ∨ 0 < c j i) :=
  Iff.rfl

/-- When the stiffness matrix $c$ is symmetric, adjacency in
`PaperLib.PotentialTheory.posStiffnessGraph c` reduces to $i \neq j \land 0 < c_{i j}$. -/
theorem posStiffnessGraph_adj_of_symm {V : Type*} {c : V → V → ℝ}
    (hc : ∀ i j, c i j = c j i) (i j : V) :
    (posStiffnessGraph c).Adj i j ↔ i ≠ j ∧ 0 < c i j := by
  rw [posStiffnessGraph_adj, hc j i, or_self]

/-- Unit nearest-neighbor path stiffness matrix on `Fin 3`, coupling `0` to `1` and `1` to `2` with
stiffness `1` and assigning `0` to all other pairs. -/
private def finThreePathStiffness (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- Evaluation of `PaperLib.PotentialTheory.finThreePathStiffness` on a vertex pair `(i, j)`. -/
private theorem finThreePathStiffness_apply (i j : Fin 3) :
    finThreePathStiffness i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 :=
  (rfl)

/-- Symmetry of the three-particle nearest-neighbor path stiffness matrix
`PaperLib.PotentialTheory.finThreePathStiffness`. -/
private theorem finThreePathStiffness_symm (i j : Fin 3) :
    finThreePathStiffness i j = finThreePathStiffness j i := by
  fin_cases i <;> fin_cases j <;> simp [finThreePathStiffness_apply]

/-- Entrywise nonnegativity of `PaperLib.PotentialTheory.finThreePathStiffness`. -/
private theorem finThreePathStiffness_nonneg (i j : Fin 3) :
    0 ≤ finThreePathStiffness i j := by
  fin_cases i <;> fin_cases j <;> simp [finThreePathStiffness_apply]

/-- The positive-stiffness graph of the three-particle nearest-neighbor path stiffness matrix on
`Fin 3` is connected. -/
private theorem connected_posStiffnessGraph_finThreePathStiffness :
    (posStiffnessGraph finThreePathStiffness).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun j ↦ ?_⟩
  fin_cases j
  · exact SimpleGraph.Adj.reachable (by simp [finThreePathStiffness_apply])
  · exact SimpleGraph.Reachable.refl 1
  · exact SimpleGraph.Adj.reachable (by simp [finThreePathStiffness_apply])

/-- Positive witness on `Fin 3`: there exists a symmetric nonnegative stiffness matrix whose
positive-stiffness graph is connected. -/
private theorem exists_connected_posStiffnessGraph_fin_three :
    ∃ c : Fin 3 → Fin 3 → ℝ, (∀ i j, c i j = c j i) ∧ (∀ i j, i ≠ j → 0 ≤ c i j) ∧
      (posStiffnessGraph c).Connected :=
  ⟨finThreePathStiffness, finThreePathStiffness_symm,
    fun i j _ ↦ finThreePathStiffness_nonneg i j,
    connected_posStiffnessGraph_finThreePathStiffness⟩

/-- Negative witness on `Fin 3`: there exists a symmetric nonnegative stiffness matrix with a
strictly positive spring coupling $c_{0 1} > 0$ whose positive-stiffness graph is disconnected
(vertex `2` is isolated). -/
private theorem exists_not_connected_posStiffnessGraph_fin_three :
    ∃ c : Fin 3 → Fin 3 → ℝ, (∀ i j, c i j = c j i) ∧ (∀ i j, i ≠ j → 0 ≤ c i j) ∧
      0 < c 0 1 ∧ ¬ (posStiffnessGraph c).Connected := by
  let c : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [c]
  · intro i j _; fin_cases i <;> fin_cases j <;> simp [c]
  · simp [c]
  · intro hconn
    obtain ⟨w⟩ := hconn 0 2
    have hmem : ∀ {a b : Fin 3}, (posStiffnessGraph c).Walk a b →
        (a = 0 ∨ a = 1) → b = 0 ∨ b = 1 := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons x y _ hadj _ ih =>
        rw [posStiffnessGraph_adj] at hadj
        exact ih (by fin_cases x <;> fin_cases y <;> simp [c] at ha hadj ⊢)
    rcases hmem w (Or.inl rfl) with h2 | h2 <;> revert h2 <;> decide

end PosStiffnessGraph

/-! ### Discrete Green identities, kernel characterization, and connected rigidity -/

section GreenAndKernel

variable {V F : Type*} [Fintype V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Discrete Green's first identity** (summation by parts for the Hookean network Laplacian): for
a symmetric stiffness matrix $c$,
$\sum_{i \in V} \langle (L_c u)_i, v_i \rangle_{\mathbb{R}} =
\frac{1}{2} \sum_{i, j \in V} c_{i j} \langle u_i - u_j, v_i - v_j \rangle_{\mathbb{R}}$. -/
theorem sum_inner_hookeanLaplacian_eq {c : V → V → ℝ} (hc : ∀ i j, c i j = c j i)
    (u v : V → F) :
    ∑ i : V, ⟪hookeanLaplacian c u i, v i⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, c i j * ⟪u i - u j, v i - v j⟫_ℝ := by
  have hlhs : ∑ i : V, ⟪hookeanLaplacian c u i, v i⟫_ℝ =
      ∑ i : V, ∑ j : V, c i j * ⟪u i - u j, v i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hookeanLaplacian_apply, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left (u i - u j) (v i) (c i j)
  have hswap : ∑ i : V, ∑ j : V, c i j * ⟪u i - u j, v i⟫_ℝ =
      ∑ i : V, ∑ j : V, c i j * ⟪u i - u j, -v j⟫_ℝ := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc j i, show u j - u i = -(u i - u j) by abel, inner_neg_left, inner_neg_right]
  have hdouble : 2 * ∑ i : V, ⟪hookeanLaplacian c u i, v i⟫_ℝ =
      ∑ i : V, ∑ j : V, c i j * ⟪u i - u j, v i - v j⟫_ℝ := by
    rw [two_mul, hlhs]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add, ← inner_add_right, ← sub_eq_add_neg]
  linarith

/-- **Discrete Green's second identity** (self-adjointness of
`PaperLib.PotentialTheory.hookeanLaplacian` for the nodal $\ell^2$ pairing when $c$ is
symmetric). -/
theorem sum_inner_hookeanLaplacian_comm {c : V → V → ℝ} (hc : ∀ i j, c i j = c j i)
    (u v : V → F) :
    ∑ i : V, ⟪hookeanLaplacian c u i, v i⟫_ℝ =
      ∑ i : V, ⟪u i, hookeanLaplacian c v i⟫_ℝ := by
  have hv : ∑ i : V, ⟪u i, hookeanLaplacian c v i⟫_ℝ =
      ∑ i : V, ⟪hookeanLaplacian c v i, u i⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  rw [hv, sum_inner_hookeanLaplacian_eq hc, sum_inner_hookeanLaplacian_eq hc]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]

/-- Pairing `PaperLib.PotentialTheory.hookeanLaplacian c u` with $u$ itself yields twice
`PaperLib.PotentialTheory.hookeanEnergy c u` for any symmetric stiffness matrix $c$. -/
theorem sum_inner_hookeanLaplacian_self {c : V → V → ℝ} (hc : ∀ i j, c i j = c j i)
    (u : V → F) :
    ∑ i : V, ⟪hookeanLaplacian c u i, u i⟫_ℝ = 2 * hookeanEnergy c u := by
  rw [sum_inner_hookeanLaplacian_eq hc, hookeanEnergy_def]
  have hsq : (∑ i : V, ∑ j : V, c i j * ⟪u i - u j, u i - u j⟫_ℝ) =
      ∑ i : V, ∑ j : V, c i j * ‖u i - u j‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_self_eq_norm_sq]
  rw [hsq]; ring

/-- On a normed group $E$, `PaperLib.PotentialTheory.hookeanEnergy c u = 0` under off-diagonal
nonnegativity of $c$ if and only if $u$ takes equal values across every directed pair $(i, j)$ with
$i \neq j$ and $c_{i j} > 0$. -/
theorem hookeanEnergy_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {c : V → V → ℝ}
    (hcnonneg : ∀ i j, i ≠ j → 0 ≤ c i j) (u : V → E) :
    hookeanEnergy c u = 0 ↔ ∀ i j, i ≠ j → 0 < c i j → u i = u j := by
  rw [hookeanEnergy_def]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset V),
      0 ≤ ∑ j : V, c i j * ‖u i - u j‖ ^ 2 := fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_nonneg (hcnonneg i j hij) (sq_nonneg _)
  rw [mul_eq_zero_iff_left (by norm_num), Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h i j _hij hpos
    have hi := h i (Finset.mem_univ i)
    have hnonneg_j : ∀ k ∈ (Finset.univ : Finset V), 0 ≤ c i k * ‖u i - u k‖ ^ 2 := fun k _ ↦ by
      by_cases hik : i = k
      · subst hik; simp
      · exact mul_nonneg (hcnonneg i k hik) (sq_nonneg _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_j).mp hi j (Finset.mem_univ j)
    have hnorm : ‖u i - u j‖ ^ 2 = 0 := (mul_eq_zero.mp hj).resolve_left hpos.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · intro h i _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · rcases (hcnonneg i j hij).eq_or_lt with hzero | hpos
      · rw [← hzero, zero_mul]
      · rw [h i j hij hpos, sub_self, norm_zero]; ring

/-- For symmetric off-diagonally nonnegative stiffnesses, $L_c u = 0$ if and only if
$\mathcal{E}_c(u) = 0$. -/
theorem hookeanLaplacian_eq_zero_iff_hookeanEnergy_eq_zero {c : V → V → ℝ}
    (hc : ∀ i j, c i j = c j i) (hcnonneg : ∀ i j, i ≠ j → 0 ≤ c i j) (u : V → F) :
    hookeanLaplacian c u = 0 ↔ hookeanEnergy c u = 0 := by
  constructor
  · intro hL
    have h0 := sum_inner_hookeanLaplacian_self hc u
    rw [hL] at h0
    simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero] at h0
    linarith
  · intro hE
    have hconst := (hookeanEnergy_eq_zero_iff hcnonneg u).mp hE
    ext i
    rw [Pi.zero_apply, hookeanLaplacian_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · rcases (hcnonneg i j hij).eq_or_lt with hzero | hpos
      · rw [← hzero, zero_smul]
      · rw [hconst i j hij hpos, sub_self, smul_zero]

/-- **Three-way kernel characterization** for symmetric off-diagonally nonnegative Hookean networks:
(1) $L_c u = 0$, (2) $\mathcal{E}_c(u) = 0$, and (3) $u_i = u_j$ across every positive-stiffness
off-diagonal pair are equivalent. -/
theorem hookeanLaplacian_eq_zero_tfae {c : V → V → ℝ} (hc : ∀ i j, c i j = c j i)
    (hcnonneg : ∀ i j, i ≠ j → 0 ≤ c i j) (u : V → F) :
    List.TFAE
      [hookeanLaplacian c u = 0,
       hookeanEnergy c u = 0,
       ∀ i j, i ≠ j → 0 < c i j → u i = u j] := by
  tfae_have 1 ↔ 2 := hookeanLaplacian_eq_zero_iff_hookeanEnergy_eq_zero hc hcnonneg u
  tfae_have 2 ↔ 3 := hookeanEnergy_eq_zero_iff hcnonneg u
  tfae_finish

/-- Walk propagation along `PaperLib.PotentialTheory.posStiffnessGraph`: if $u$ is constant across
every directed pair with $i \neq j$ and $c_{i j} > 0$, then $u_i = u_j$ whenever $j$ is reachable
from $i$ in $G_+(c)$. -/
theorem eq_of_reachable_posStiffnessGraph {V₀ E₀ : Type*} {c : V₀ → V₀ → ℝ} {u : V₀ → E₀}
    (hconst : ∀ i j, i ≠ j → 0 < c i j → u i = u j) {i j : V₀}
    (hreach : (posStiffnessGraph c).Reachable i j) :
    u i = u j := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rw [posStiffnessGraph_adj] at hadj
    have hab : u a = u b := by
      rcases hadj.2 with hpos | hpos
      · exact hconst a b hadj.1 hpos
      · exact (hconst b a hadj.1.symm hpos).symm
    exact hab.trans ih

/-- **Connected constant-field rigidity**: when $c$ is symmetric, nonnegative off the diagonal, and
`PaperLib.PotentialTheory.posStiffnessGraph c` is connected, $L_c u = 0$ if and only if $u$ is
globally constant on $V$. -/
theorem hookeanLaplacian_eq_zero_iff_exists_const_of_connected {c : V → V → ℝ}
    (hc : ∀ i j, c i j = c j i) (hcnonneg : ∀ i j, i ≠ j → 0 ≤ c i j)
    (hconn : (posStiffnessGraph c).Connected) (u : V → F) :
    hookeanLaplacian c u = 0 ↔ ∃ u₀ : F, ∀ i : V, u i = u₀ := by
  constructor
  · intro hL
    obtain ⟨i₀⟩ := hconn.nonempty
    have hE := (hookeanLaplacian_eq_zero_iff_hookeanEnergy_eq_zero hc hcnonneg u).mp hL
    have hconst := (hookeanEnergy_eq_zero_iff hcnonneg u).mp hE
    exact ⟨u i₀, fun i ↦ eq_of_reachable_posStiffnessGraph hconst (hconn i i₀)⟩
  · rintro ⟨u₀, hu⟩
    have hu' : u = fun _ ↦ u₀ := funext hu
    rw [hu', hookeanLaplacian_const]

end GreenAndKernel

/-! ### Dirichlet variational principle and boundary-pinned static equilibrium uniqueness -/

section DirichletEquilibrium

variable {V F : Type*} [Fintype V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact second-order Taylor expansion of `PaperLib.PotentialTheory.hookeanEnergy` for symmetric
stiffnesses:
$\mathcal{E}_c(u + h) = \mathcal{E}_c(u) + \sum_{i \in V} \langle (L_c u)_i, h_i \rangle +
\mathcal{E}_c(h)$. -/
theorem hookeanEnergy_add_eq {c : V → V → ℝ} (hc : ∀ i j, c i j = c j i) (u h : V → F) :
    hookeanEnergy c (u + h) =
      hookeanEnergy c u + ∑ i : V, ⟪hookeanLaplacian c u i, h i⟫_ℝ + hookeanEnergy c h := by
  rw [sum_inner_hookeanLaplacian_eq hc, hookeanEnergy_def, hookeanEnergy_def, hookeanEnergy_def]
  have hexp : ∑ i : V, ∑ j : V, c i j * ‖(u + h) i - (u + h) j‖ ^ 2 =
      (∑ i : V, ∑ j : V, c i j * ‖u i - u j‖ ^ 2) +
        2 * (∑ i : V, ∑ j : V, c i j * ⟪u i - u j, h i - h j⟫_ℝ) +
        ∑ i : V, ∑ j : V, c i j * ‖h i - h j‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.add_apply]
    rw [show u i + h i - (u j + h j) = (u i - u j) + (h i - h j) by abel, norm_add_sq_real]
    ring
  rw [hexp]; ring

/-- Exact quadratic expansion of `PaperLib.PotentialTheory.hookeanTotalPotential` around $u$ in
direction $h$ for symmetric stiffnesses $c$. -/
theorem hookeanTotalPotential_add_eq {c : V → V → ℝ} (hc : ∀ i j, c i j = c j i)
    (f u h : V → F) :
    hookeanTotalPotential c f (u + h) =
      hookeanTotalPotential c f u +
        (∑ i : V, ⟪hookeanLaplacian c u i - f i, h i⟫_ℝ) + hookeanEnergy c h := by
  rw [hookeanTotalPotential_def, hookeanTotalPotential_def, hookeanEnergy_add_eq hc]
  have hf : ∑ i : V, ⟪f i, (u + h) i⟫_ℝ =
      (∑ i : V, ⟪f i, u i⟫_ℝ) + ∑ i : V, ⟪f i, h i⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ inner_add_right (f i) (u i) (h i)
  have hsub : ∑ i : V, ⟪hookeanLaplacian c u i - f i, h i⟫_ℝ =
      (∑ i : V, ⟪hookeanLaplacian c u i, h i⟫_ℝ) - ∑ i : V, ⟪f i, h i⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sub_left (hookeanLaplacian c u i) (f i) (h i)
  rw [hf, hsub]; ring

/-- **Exact quadratic excess identity**: if $u$ satisfies interior force balance $(L_c u)_i = f_i$
for all $i \notin B$ and $w$ agrees with $u$ on $B$, then
$\mathcal{J}_{c, f}(w) - \mathcal{J}_{c, f}(u) = \mathcal{E}_c(w - u)$. -/
theorem hookeanTotalPotential_sub_eq_hookeanEnergy {c : V → V → ℝ}
    (hc : ∀ i j, c i j = c j i) {B : Set V} {f u w : V → F}
    (hueq : ∀ i ∉ B, hookeanLaplacian c u i = f i)
    (hwB : ∀ i ∈ B, w i = u i) :
    hookeanTotalPotential c f w - hookeanTotalPotential c f u = hookeanEnergy c (w - u) := by
  have hw : w = u + (w - u) := (add_sub_cancel u w).symm
  nth_rw 1 [hw]
  rw [hookeanTotalPotential_add_eq hc]
  have hlin : ∑ i : V, ⟪hookeanLaplacian c u i - f i, (w - u) i⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ B
    · simp [Pi.sub_apply, hwB i hi]
    · simp [hueq i hi]
  rw [hlin]; ring

/-- **Dirichlet variational principle** for Hookean networks: for symmetric off-diagonally
nonnegative stiffnesses $c$ and any boundary-admissible configuration $u$ ($u|_B = g|_B$), $u$
minimizes `PaperLib.PotentialTheory.hookeanTotalPotential c f` over all configurations agreeing
with $g$ on $B$ if and only if $(L_c u)_i = f_i$ at every free node $i \notin B$. -/
theorem forall_le_hookeanTotalPotential_iff_equilibrium {c : V → V → ℝ}
    (hc : ∀ i j, c i j = c j i) (hcnonneg : ∀ i j, i ≠ j → 0 ≤ c i j)
    {B : Set V} {f g u : V → F} (huB : ∀ i ∈ B, u i = g i) :
    (∀ w : V → F, (∀ i ∈ B, w i = g i) →
        hookeanTotalPotential c f u ≤ hookeanTotalPotential c f w) ↔
      ∀ i ∉ B, hookeanLaplacian c u i = f i := by
  constructor
  · intro hmin i₀ hi₀
    classical
    let r : F := hookeanLaplacian c u i₀ - f i₀
    let h : V → F := fun i ↦ if i = i₀ then r else 0
    have hhB : ∀ t : ℝ, ∀ i ∈ B, (u + t • h) i = g i := fun t i hi ↦ by
      have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hi)
      simp [h, hne, huB i hi]
    have hquad : ∀ t : ℝ, 0 ≤ t * ‖r‖ ^ 2 + t ^ 2 * hookeanEnergy c h := fun t ↦ by
      have hle := sub_nonneg.mpr (hmin (u + t • h) (hhB t))
      rw [hookeanTotalPotential_add_eq hc, hookeanEnergy_smul] at hle
      have hlin : ∑ i : V, ⟪hookeanLaplacian c u i - f i, (t • h) i⟫_ℝ = t * ‖r‖ ^ 2 := by
        have hsum : ∑ i : V, ⟪hookeanLaplacian c u i - f i, (t • h) i⟫_ℝ =
            ∑ i : V, (if i = i₀ then t * ‖r‖ ^ 2 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : i = i₀
            · subst hi; simp [h, r, real_inner_smul_right]
            · simp [h, hi]
        rw [hsum, Finset.sum_ite_eq' Finset.univ i₀]
        simp
      linarith
    by_contra hne
    have hr_ne : r ≠ 0 := sub_ne_zero.mpr hne
    have hE_nonneg : 0 ≤ hookeanEnergy c h := hookeanEnergy_nonneg hcnonneg h
    let D : ℝ := 2 * hookeanEnergy c h + 1
    have hD_pos : 0 < D := by positivity
    let t₀ : ℝ := -(‖r‖ ^ 2 / D)
    have ht₀ := hquad t₀
    have heq : t₀ * ‖r‖ ^ 2 + t₀ ^ 2 * hookeanEnergy c h =
        -(‖r‖ ^ 4 * (hookeanEnergy c h + 1) / D ^ 2) := by
      dsimp only [t₀, D]; field_simp [hD_pos.ne']; ring
    have hpos : 0 < ‖r‖ ^ 4 * (hookeanEnergy c h + 1) / D ^ 2 := by positivity
    linarith
  · intro heq w hwB
    have hw_eq_u : ∀ i ∈ B, w i = u i := fun i hi ↦ (hwB i hi).trans (huB i hi).symm
    linarith [hookeanTotalPotential_sub_eq_hookeanEnergy hc heq hw_eq_u,
      hookeanEnergy_nonneg hcnonneg (w - u)]

private theorem eq_zero_of_hookeanEnergy_eq_zero_of_reachable {E : Type*} [NormedAddCommGroup E]
    {c : V → V → ℝ} (hcnonneg : ∀ i j, i ≠ j → 0 ≤ c i j) {B : Set V}
    (hreach : ∀ i : V, ∃ b ∈ B, (posStiffnessGraph c).Reachable i b)
    {z : V → E} (hzB : ∀ i ∈ B, z i = 0) (hzE : hookeanEnergy c z = 0) :
    z = 0 := by
  have hconst := (hookeanEnergy_eq_zero_iff hcnonneg z).mp hzE
  ext i
  obtain ⟨b, hbB, hrib⟩ := hreach i
  rw [Pi.zero_apply, eq_of_reachable_posStiffnessGraph hconst hrib, hzB b hbB]

/-- **Grounded static equilibrium uniqueness**: if every vertex in $V$ can reach some boundary
vertex $b \in B$ in `PaperLib.PotentialTheory.posStiffnessGraph c`, then any two solutions
$u, \tilde{u} : V \to F$ of the interior balance equation $(L_c u)_i = f_i$ ($i \notin B$)
agreeing on $B$ are equal. -/
theorem eq_of_hookeanLaplacian_eq_on_compl_of_reachable {c : V → V → ℝ}
    (hc : ∀ i j, c i j = c j i) (hcnonneg : ∀ i j, i ≠ j → 0 ≤ c i j)
    {B : Set V} (hreach : ∀ i : V, ∃ b ∈ B, (posStiffnessGraph c).Reachable i b)
    {f u u' : V → F}
    (hueq : ∀ i ∉ B, hookeanLaplacian c u i = f i)
    (hu'eq : ∀ i ∉ B, hookeanLaplacian c u' i = f i)
    (hB : ∀ i ∈ B, u i = u' i) :
    u = u' := by
  have hzB : ∀ i ∈ B, (u - u') i = 0 := fun i hi ↦ sub_eq_zero.mpr (hB i hi)
  have hsum0 : ∑ i : V, ⟪hookeanLaplacian c (u - u') i, (u - u') i⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ B
    · rw [hzB i hi, inner_zero_right]
    · rw [map_sub, Pi.sub_apply, hueq i hi, hu'eq i hi, sub_self, inner_zero_left]
  have hE0 : hookeanEnergy c (u - u') = 0 := by
    linarith [sum_inner_hookeanLaplacian_self hc (u - u')]
  exact sub_eq_zero.mp (eq_zero_of_hookeanEnergy_eq_zero_of_reachable hcnonneg hreach hzB hE0)

/-- **Strict global optimality of grounded Dirichlet equilibrium**: under positive-stiffness
reachability to $B$, the equilibrium $u$ strictly minimizes
`PaperLib.PotentialTheory.hookeanTotalPotential c f` among all distinct configurations $w \neq u$
satisfying the same boundary condition on $B$. -/
theorem hookeanTotalPotential_lt_of_ne_of_reachable {c : V → V → ℝ}
    (hc : ∀ i j, c i j = c j i) (hcnonneg : ∀ i j, i ≠ j → 0 ≤ c i j)
    {B : Set V} (hreach : ∀ i : V, ∃ b ∈ B, (posStiffnessGraph c).Reachable i b)
    {f g u w : V → F}
    (huB : ∀ i ∈ B, u i = g i) (hueq : ∀ i ∉ B, hookeanLaplacian c u i = f i)
    (hwB : ∀ i ∈ B, w i = g i) (hne : w ≠ u) :
    hookeanTotalPotential c f u < hookeanTotalPotential c f w := by
  have hw_eq_u : ∀ i ∈ B, w i = u i := fun i hi ↦ (hwB i hi).trans (huB i hi).symm
  have hsub := hookeanTotalPotential_sub_eq_hookeanEnergy hc hueq hw_eq_u
  have hE_ne : hookeanEnergy c (w - u) ≠ 0 := fun hE0 ↦ by
    have hzB : ∀ i ∈ B, (w - u) i = 0 := fun i hi ↦ sub_eq_zero.mpr (hw_eq_u i hi)
    exact hne (sub_eq_zero.mp
      (eq_zero_of_hookeanEnergy_eq_zero_of_reachable hcnonneg hreach hzB hE0))
  have hpos : 0 < hookeanEnergy c (w - u) :=
    lt_of_le_of_ne (hookeanEnergy_nonneg hcnonneg (w - u)) hE_ne.symm
  linarith

end DirichletEquilibrium

/-- Active planar equilibrium witness on `Fin 3 → EuclideanSpace ℝ (Fin 2)`: pinning the outer
vertices `B = {0, 2}` of the three-node unit path network and applying a transverse load on vertex
`1` yields an explicit equilibrium configuration $u$ and a distinct boundary-admissible competitor
$w \neq u$ satisfying all hypotheses of
`PaperLib.PotentialTheory.hookeanTotalPotential_lt_of_ne_of_reachable`. -/
private theorem exists_grounded_equilibrium_fin_three_euclidean :
    ∃ (c : Fin 3 → Fin 3 → ℝ) (B : Set (Fin 3))
      (f g u w : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ i j, c i j = c j i) ∧
      (∀ i j, i ≠ j → 0 ≤ c i j) ∧
      (∀ i : Fin 3, ∃ b ∈ B, (posStiffnessGraph c).Reachable i b) ∧
      (∀ i ∈ B, u i = g i) ∧
      (∀ i ∉ B, hookeanLaplacian c u i = f i) ∧
      (∀ i ∈ B, w i = g i) ∧
      w ≠ u := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let B : Set (Fin 3) := {0, 2}
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, 0, (2 : ℝ) • e₀]
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, (2 : ℝ) • e₁, 0]
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, e₀ + e₁, (2 : ℝ) • e₀]
  let w : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, 0, (2 : ℝ) • e₀]
  refine ⟨finThreePathStiffness, B, f, g, u, w,
    finThreePathStiffness_symm, fun i j _ ↦ finThreePathStiffness_nonneg i j,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨0, by simp [B], SimpleGraph.Reachable.refl 0⟩
    · exact ⟨0, by simp [B], SimpleGraph.Adj.reachable (by simp [finThreePathStiffness_apply])⟩
    · exact ⟨2, by simp [B], SimpleGraph.Reachable.refl 2⟩
  · intro i hi; fin_cases i <;> simp [B, u, g] at hi ⊢
  · intro i hi
    have hi1 : i = 1 := by fin_cases i <;> simp [B] at hi ⊢
    subst hi1
    ext k
    fin_cases k <;>
      (simp [Fin.sum_univ_three, finThreePathStiffness_apply, u, f, e₀, e₁]; ring)
  · intro i hi; fin_cases i <;> simp [B, w, g] at hi ⊢
  · intro hwu
    have h1 := congrArg (fun v ↦ v 1 0) hwu
    simp [w, u, e₀, e₁] at h1

/-! ### Parallel stiffness addition, Rayleigh monotonicity, and exact series elimination -/

section ParallelAndRayleigh

/-- **Parallel stiffness addition** for `PaperLib.PotentialTheory.hookeanLaplacian`: placing two
Hookean networks $c^{(1)}, c^{(2)}$ in parallel adds their Laplacian operators. -/
theorem hookeanLaplacian_add_stiffness {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (c₁ c₂ : V → V → ℝ) :
    hookeanLaplacian (c₁ + c₂) =
      (hookeanLaplacian c₁ : (V → E) →ₗ[ℝ] (V → E)) + hookeanLaplacian c₂ := by
  ext u i
  simp [add_smul, Finset.sum_add_distrib]

/-- **Parallel stiffness addition** for `PaperLib.PotentialTheory.hookeanEnergy`: placing two
Hookean networks in parallel adds their elastic energies on every configuration. -/
theorem hookeanEnergy_add_stiffness {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    (c₁ c₂ : V → V → ℝ) (u : V → E) :
    hookeanEnergy (c₁ + c₂) u = hookeanEnergy c₁ u + hookeanEnergy c₂ u := by
  simp only [hookeanEnergy_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- **Rayleigh's monotonicity principle (pointwise form)**: if $c^{(1)}_{i j} \le c^{(2)}_{i j}$
for every off-diagonal pair $i \neq j$, then $\mathcal{E}_{c^{(1)}}(u) \le \mathcal{E}_{c^{(2)}}(u)$
for every configuration $u : V \to E$. -/
theorem hookeanEnergy_mono {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    {c₁ c₂ : V → V → ℝ} (hc : ∀ i j, i ≠ j → c₁ i j ≤ c₂ i j) (u : V → E) :
    hookeanEnergy c₁ u ≤ hookeanEnergy c₂ u := by
  rw [hookeanEnergy_def, hookeanEnergy_def]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_le_mul_of_nonneg_right (hc i j hij) (sq_nonneg _)

/-- **Rayleigh's monotonicity principle for boundary-pinned equilibria**: if $c^{(1)}$ is symmetric
and nonnegative off the diagonal, $c^{(1)}_{i j} \le c^{(2)}_{i j}$ for all $i \neq j$, and
$u^{(1)}$ is a free-interior equilibrium for $c^{(1)}$ ($(L_{c^{(1)}} u^{(1)})_i = 0$ for
$i \notin B$) agreeing with $u^{(2)}$ on $B$, then
$\mathcal{E}_{c^{(1)}}(u^{(1)}) \le \mathcal{E}_{c^{(2)}}(u^{(2)})$. -/
theorem hookeanEnergy_equilibrium_le_of_le {V F : Type*} [Fintype V] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {c₁ c₂ : V → V → ℝ}
    (hc₁symm : ∀ i j, c₁ i j = c₁ j i) (hc₁nonneg : ∀ i j, i ≠ j → 0 ≤ c₁ i j)
    (hle : ∀ i j, i ≠ j → c₁ i j ≤ c₂ i j) {B : Set V} {u₁ u₂ : V → F}
    (hB : ∀ i ∈ B, u₁ i = u₂ i) (hu₁ : ∀ i ∉ B, hookeanLaplacian c₁ u₁ i = 0) :
    hookeanEnergy c₁ u₁ ≤ hookeanEnergy c₂ u₂ := by
  have hmin := (forall_le_hookeanTotalPotential_iff_equilibrium hc₁symm hc₁nonneg
    (f := 0) (g := u₂) hB).mpr fun i hi ↦ by simpa using hu₁ i hi
  have h12 : hookeanEnergy c₁ u₁ ≤ hookeanEnergy c₁ u₂ := by
    simpa [hookeanTotalPotential_zero_force] using hmin u₂ fun _ _ ↦ rfl
  exact h12.trans (hookeanEnergy_mono hle u₂)

end ParallelAndRayleigh

section SeriesReduction

/-- The **effective series stiffness** (half the harmonic mean)
$\kappa_{\mathrm{ser}}(\kappa_1, \kappa_2) = \frac{\kappa_1 \kappa_2}{\kappa_1 + \kappa_2}$ of two
springs of stiffnesses $\kappa_1, \kappa_2 \in \mathbb{R}$ connected in series. -/
noncomputable def seriesStiffness (κ₁ κ₂ : ℝ) : ℝ :=
  κ₁ * κ₂ / (κ₁ + κ₂)

/-- Definitional unfolding of `PaperLib.PotentialTheory.seriesStiffness κ₁ κ₂` as
`κ₁ * κ₂ / (κ₁ + κ₂)`. -/
theorem seriesStiffness_def (κ₁ κ₂ : ℝ) :
    seriesStiffness κ₁ κ₂ = κ₁ * κ₂ / (κ₁ + κ₂) :=
  (rfl)

/-- Symmetry of `PaperLib.PotentialTheory.seriesStiffness` in the two spring constants. -/
theorem seriesStiffness_comm (κ₁ κ₂ : ℝ) :
    seriesStiffness κ₁ κ₂ = seriesStiffness κ₂ κ₁ := by
  rw [seriesStiffness_def, seriesStiffness_def, mul_comm, add_comm]

/-- Connecting a zero-stiffness spring on the left in series yields zero effective stiffness. -/
@[simp, grind =]
theorem seriesStiffness_zero_left (κ₂ : ℝ) :
    seriesStiffness 0 κ₂ = 0 := by
  simp [seriesStiffness_def]

/-- Connecting a zero-stiffness spring on the right in series yields zero effective stiffness. -/
@[simp, grind =]
theorem seriesStiffness_zero_right (κ₁ : ℝ) :
    seriesStiffness κ₁ 0 = 0 := by
  simp [seriesStiffness_def]

/-- For strictly positive stiffnesses $\kappa_1, \kappa_2 > 0$, the effective series stiffness
`PaperLib.PotentialTheory.seriesStiffness κ₁ κ₂` is strictly positive. -/
theorem seriesStiffness_pos {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    0 < seriesStiffness κ₁ κ₂ := by
  rw [seriesStiffness_def]; positivity

/-- Reciprocal (compliance) addition law for two springs in series: when $\kappa_1 \neq 0$ and
$\kappa_2 \neq 0$, $(\kappa_{\mathrm{ser}}(\kappa_1, \kappa_2))^{-1} = \kappa_1^{-1} +
\kappa_2^{-1}$. -/
theorem inv_seriesStiffness {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) :
    (seriesStiffness κ₁ κ₂)⁻¹ = κ₁⁻¹ + κ₂⁻¹ := by
  rw [seriesStiffness_def, inv_div]; field_simp; ring

/-- The **equilibrium internal midpoint**
$u_m^\star(u_a, u_b) = \frac{\kappa_1}{\kappa_1 + \kappa_2} u_a +
\frac{\kappa_2}{\kappa_1 + \kappa_2} u_b$ of two springs of stiffnesses $\kappa_1, \kappa_2$
joining endpoints $u_a, u_b \in E$. -/
noncomputable def seriesMidpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (κ₁ κ₂ : ℝ) (uₐ u_b : E) : E :=
  (κ₁ / (κ₁ + κ₂)) • uₐ + (κ₂ / (κ₁ + κ₂)) • u_b

/-- Definitional unfolding of `PaperLib.PotentialTheory.seriesMidpoint κ₁ κ₂ uₐ u_b` as
`(κ₁ / (κ₁ + κ₂)) • uₐ + (κ₂ / (κ₁ + κ₂)) • u_b`. -/
theorem seriesMidpoint_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (κ₁ κ₂ : ℝ) (uₐ u_b : E) :
    seriesMidpoint κ₁ κ₂ uₐ u_b = (κ₁ / (κ₁ + κ₂)) • uₐ + (κ₂ / (κ₁ + κ₂)) • u_b :=
  (rfl)

/-- When both endpoints are `0`, `PaperLib.PotentialTheory.seriesMidpoint` evaluates to `0`. -/
@[simp, grind =]
theorem seriesMidpoint_zero_endpoints {E : Type*} [AddCommGroup E] [Module ℝ E] (κ₁ κ₂ : ℝ) :
    seriesMidpoint κ₁ κ₂ (0 : E) 0 = 0 := by
  simp [seriesMidpoint_def]

/-- When both endpoints coincide and `κ₁ + κ₂ ≠ 0`, `PaperLib.PotentialTheory.seriesMidpoint`
equals that common endpoint. -/
@[simp]
theorem seriesMidpoint_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ₁ κ₂ : ℝ} (hκ : κ₁ + κ₂ ≠ 0) (u : E) :
    seriesMidpoint κ₁ κ₂ u u = u := by
  rw [seriesMidpoint_def, ← add_smul, ← add_div, div_self hκ, one_smul]

/-- Swapping $(\kappa_1, u_a)$ with $(\kappa_2, u_b)$ leaves
`PaperLib.PotentialTheory.seriesMidpoint` invariant. -/
theorem seriesMidpoint_comm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (κ₁ κ₂ : ℝ) (uₐ u_b : E) :
    seriesMidpoint κ₁ κ₂ uₐ u_b = seriesMidpoint κ₂ κ₁ u_b uₐ := by
  rw [seriesMidpoint_def, seriesMidpoint_def, add_comm κ₁ κ₂, add_comm]

private theorem seriesMidpoint_sub_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ₁ κ₂ : ℝ} (hκ : κ₁ + κ₂ ≠ 0) (uₐ u_b : E) :
    seriesMidpoint κ₁ κ₂ uₐ u_b - uₐ = (κ₂ / (κ₁ + κ₂)) • (u_b - uₐ) := by
  rw [seriesMidpoint_def]
  have h1 : uₐ = ((κ₁ / (κ₁ + κ₂)) + (κ₂ / (κ₁ + κ₂))) • uₐ := by
    rw [← add_div, div_self hκ, one_smul]
  nth_rw 2 [h1]; rw [add_smul, smul_sub]; abel

private theorem seriesMidpoint_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ₁ κ₂ : ℝ} (hκ : κ₁ + κ₂ ≠ 0) (uₐ u_b : E) :
    seriesMidpoint κ₁ κ₂ uₐ u_b - u_b = -(κ₁ / (κ₁ + κ₂)) • (u_b - uₐ) := by
  rw [seriesMidpoint_def]
  have h1 : u_b = ((κ₁ / (κ₁ + κ₂)) + (κ₂ / (κ₁ + κ₂))) • u_b := by
    rw [← add_div, div_self hκ, one_smul]
  nth_rw 2 [h1]; rw [add_smul, neg_smul, smul_sub]; abel

/-- **Internal force balance at the series midpoint**: whenever $\kappa_1 + \kappa_2 \neq 0$,
$\kappa_1 (u_m^\star - u_a) + \kappa_2 (u_m^\star - u_b) = 0$ in any real vector space $E$. -/
theorem seriesMidpoint_force_balance {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ₁ κ₂ : ℝ} (hκ : κ₁ + κ₂ ≠ 0) (uₐ u_b : E) :
    κ₁ • (seriesMidpoint κ₁ κ₂ uₐ u_b - uₐ) + κ₂ • (seriesMidpoint κ₁ κ₂ uₐ u_b - u_b) = 0 := by
  rw [seriesMidpoint_sub_left hκ, seriesMidpoint_sub_right hκ, smul_smul, smul_smul, ← add_smul]
  have h0 : κ₁ * (κ₂ / (κ₁ + κ₂)) + κ₂ * -(κ₁ / (κ₁ + κ₂)) = 0 := by ring
  rw [h0, zero_smul]

/-- **Exact completion of the square for two springs in series** on any real inner product space
$F$: whenever $\kappa_1 + \kappa_2 \neq 0$,
$\frac{\kappa_1}{2} \|u_m - u_a\|^2 + \frac{\kappa_2}{2} \|u_m - u_b\|^2 =
\frac{\kappa_{\mathrm{ser}}}{2} \|u_b - u_a\|^2 + \frac{\kappa_1 + \kappa_2}{2}
\|u_m - u_m^\star(u_a, u_b)\|^2$. -/
theorem series_spring_energy_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {κ₁ κ₂ : ℝ} (hκ : κ₁ + κ₂ ≠ 0) (uₐ u_b u_m : F) :
    (κ₁ / 2) * ‖u_m - uₐ‖ ^ 2 + (κ₂ / 2) * ‖u_m - u_b‖ ^ 2 =
      (seriesStiffness κ₁ κ₂ / 2) * ‖u_b - uₐ‖ ^ 2 +
        ((κ₁ + κ₂) / 2) * ‖u_m - seriesMidpoint κ₁ κ₂ uₐ u_b‖ ^ 2 := by
  let z : F := u_m - seriesMidpoint κ₁ κ₂ uₐ u_b
  let dₐ : F := seriesMidpoint κ₁ κ₂ uₐ u_b - uₐ
  let d_b : F := seriesMidpoint κ₁ κ₂ uₐ u_b - u_b
  have ha : u_m - uₐ = z + dₐ := by dsimp only [z, dₐ]; abel
  have hb : u_m - u_b = z + d_b := by dsimp only [z, d_b]; abel
  have hbal : κ₁ • dₐ + κ₂ • d_b = 0 := seriesMidpoint_force_balance hκ uₐ u_b
  have hcross : κ₁ * ⟪z, dₐ⟫_ℝ + κ₂ * ⟪z, d_b⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hbal, inner_zero_right]
  have hda : ‖dₐ‖ ^ 2 = (κ₂ / (κ₁ + κ₂)) ^ 2 * ‖u_b - uₐ‖ ^ 2 := by
    dsimp only [dₐ]
    rw [seriesMidpoint_sub_left hκ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hdb : ‖d_b‖ ^ 2 = (κ₁ / (κ₁ + κ₂)) ^ 2 * ‖u_b - uₐ‖ ^ 2 := by
    dsimp only [d_b]
    rw [seriesMidpoint_sub_right hκ, norm_smul, Real.norm_eq_abs, mul_pow, abs_neg, sq_abs]
  rw [ha, hb, norm_add_sq_real, norm_add_sq_real, hda, hdb, seriesStiffness_def]
  change (κ₁ / 2) * (‖z‖ ^ 2 + 2 * ⟪z, dₐ⟫_ℝ + (κ₂ / (κ₁ + κ₂)) ^ 2 * ‖u_b - uₐ‖ ^ 2) +
      (κ₂ / 2) * (‖z‖ ^ 2 + 2 * ⟪z, d_b⟫_ℝ + (κ₁ / (κ₁ + κ₂)) ^ 2 * ‖u_b - uₐ‖ ^ 2) =
    (κ₁ * κ₂ / (κ₁ + κ₂) / 2) * ‖u_b - uₐ‖ ^ 2 + ((κ₁ + κ₂) / 2) * ‖z‖ ^ 2
  have hstiff : (κ₁ / 2) * (κ₂ / (κ₁ + κ₂)) ^ 2 + (κ₂ / 2) * (κ₁ / (κ₁ + κ₂)) ^ 2 =
      κ₁ * κ₂ / (κ₁ + κ₂) / 2 := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_right hstiff.le (sq_nonneg ‖u_b - uₐ‖),
    mul_le_mul_of_nonneg_right hstiff.ge (sq_nonneg ‖u_b - uₐ‖)]

/-- Variational lower bound for two positive-stiffness springs in series: for every internal
position $u_m \in F$, the two-spring energy is at least $\frac{\kappa_{\mathrm{ser}}}{2}
\|u_b - u_a\|^2$. -/
theorem series_spring_energy_ge {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (uₐ u_b u_m : F) :
    (seriesStiffness κ₁ κ₂ / 2) * ‖u_b - uₐ‖ ^ 2 ≤
      (κ₁ / 2) * ‖u_m - uₐ‖ ^ 2 + (κ₂ / 2) * ‖u_m - u_b‖ ^ 2 := by
  have hκ : κ₁ + κ₂ ≠ 0 := by positivity
  rw [series_spring_energy_eq hκ]
  have hnonneg : 0 ≤ ((κ₁ + κ₂) / 2) * ‖u_m - seriesMidpoint κ₁ κ₂ uₐ u_b‖ ^ 2 := by positivity
  linarith

/-- Unique minimization criterion for two positive-stiffness springs in series: the energy equals
$\frac{\kappa_{\mathrm{ser}}}{2} \|u_b - u_a\|^2$ if and only if $u_m$ equals
`PaperLib.PotentialTheory.seriesMidpoint κ₁ κ₂ uₐ u_b`. -/
theorem series_spring_energy_eq_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (uₐ u_b u_m : F) :
    (κ₁ / 2) * ‖u_m - uₐ‖ ^ 2 + (κ₂ / 2) * ‖u_m - u_b‖ ^ 2 =
        (seriesStiffness κ₁ κ₂ / 2) * ‖u_b - uₐ‖ ^ 2 ↔
      u_m = seriesMidpoint κ₁ κ₂ uₐ u_b := by
  have hκ : κ₁ + κ₂ ≠ 0 := by positivity
  have hpos : 0 < (κ₁ + κ₂) / 2 := by positivity
  rw [series_spring_energy_eq hκ]
  constructor
  · intro heq
    have hmul : ((κ₁ + κ₂) / 2) * ‖u_m - seriesMidpoint κ₁ κ₂ uₐ u_b‖ ^ 2 = 0 := by linarith
    have hsq : ‖u_m - seriesMidpoint κ₁ κ₂ uₐ u_b‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hpos.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro hm
    rw [hm, sub_self, norm_zero]; ring

end SeriesReduction

end PaperLib.PotentialTheory

end
