/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul

/-!
# Wandering Continua on the Riemann Sphere and the No Wandering Continua Conjecture

Let $G \le \mathrm{PSL}(2, \mathbb{C})$ act by Möbius transformations on the Riemann sphere
$\widehat{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$. A subset
$K \subseteq \widehat{\mathbb{C}}$ is a *continuum* if it is nonempty, compact, and connected
(`IsCompact K ∧ IsConnected K`), and is a *wandering continuum* for $G$ if all nontrivial
translates $g \cdot K$ ($g \in G$, $g \ne 1$) are disjoint from $K$.

This module formalizes wandering continua on $\widehat{\mathbb{C}}$, the subgroup-relativized
and uniform-lattice forms of the *No Wandering Continua Conjecture* (Calegari–Loukidou),
structural invariance and reduction principles, and non-cocompact boundary sharpness at `⊥`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Matrix.ProjectiveSpecialLinearGroup.IsWanderingContinuum`: compact connected nonempty subset
  of `OnePoint ℂ` disjoint from all its nontrivial `G`-translates.
* `Matrix.ProjectiveSpecialLinearGroup.NoWanderingContinuaConjectureFor`: assertion that every
  wandering continuum for `G ≤ PSL(2, ℂ)` is a singleton.
* `Matrix.ProjectiveSpecialLinearGroup.NoWanderingContinuaConjecture`: assertion that every
  uniform lattice `G ≤ PSL(2, ℂ)` satisfies `NoWanderingContinuaConjectureFor G`.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.isWanderingContinuum_singleton_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_eq_singleton_iff_subsingleton_of_isConnected`:
  singleton stabilizer characterization and continuum degeneracy criterion.
* `Matrix.ProjectiveSpecialLinearGroup.IsWanderingContinuum.anti`,
  `Matrix.ProjectiveSpecialLinearGroup.NoWanderingContinuaConjectureFor.mono`,
  `Matrix.ProjectiveSpecialLinearGroup.isWanderingContinuum_smul_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.noWanderingContinuaConjectureFor_mulAut_conj_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.noWanderingContinuaConjectureFor_of_dichotomy`: subgroup
  monotonicity, Möbius conjugation invariance, and dichotomy reduction.
* `Matrix.ProjectiveSpecialLinearGroup.not_compactSpace_psl2_complex`,
  `Matrix.ProjectiveSpecialLinearGroup.not_isUniformLattice_bot_complex`,
  `Matrix.ProjectiveSpecialLinearGroup.isWanderingContinuum_bot_univ`,
  `Matrix.ProjectiveSpecialLinearGroup.not_noWanderingContinuaConjectureFor_bot`: noncompactness
  of `PSL(2, ℂ)` and failure of `NoWanderingContinuaConjectureFor` without cocompactness at `⊥`.

## References

* Alan F. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics, vol. 91,
  Springer, 1983, `doi:10.1007/978-1-4612-1146-4`.
* Paul Blanchard, *Complex analytic dynamics on the Riemann sphere*, Bull. Amer. Math. Soc. (N.S.)
  **11** (1984), no. 1, 85–141, `doi:10.1090/s0273-0979-1984-15240-6`.
* Albert Marden, *Outer Circles: An Introduction to Hyperbolic 3-Manifolds*, Cambridge University
  Press, 2007, `doi:10.1017/cbo9780511618918`.
* Bernard Maskit, *Kleinian Groups*, Grundlehren der mathematischen Wissenschaften, vol. 287,
  Springer, 1987, `doi:10.1007/978-3-642-61590-0`.
* Dennis Sullivan, *Quasiconformal homeomorphisms and dynamics I. Solution of the Fatou–Julia
  problem on wandering domains*, Ann. of Math. (2) **122** (1985), no. 2, 401–418,
  `doi:10.2307/1971308`.
* Danny Calegari and Irene Loukidou, *Catherine Wheels*, Conjecture 6.29 (No Wandering Continua
  Conjecture).

## Tags

wandering continuum, Riemann sphere, Kleinian group, uniform lattice, Möbius transformation,
hyperbolic geometry
-/

public section

open Set Topology
open scoped MatrixGroups OnePoint Pointwise

namespace Matrix.ProjectiveSpecialLinearGroup

/-! ### Wandering continua and the No Wandering Continua Conjecture -/

/-- A subset `K` of the Riemann sphere `OnePoint ℂ` is a wandering continuum for a subgroup
`G ≤ PSL(2, ℂ)` if `K` is compact and connected (hence nonempty) and disjoint from `g • K` for
every nontrivial element `g ∈ G`. -/
@[expose]
def IsWanderingContinuum (G : Subgroup PSL(2, ℂ)) (K : Set (OnePoint ℂ)) : Prop :=
  IsCompact K ∧ IsConnected K ∧ ∀ g ∈ G, g ≠ 1 → Disjoint K (g • K)

/-- Propositional equality unfolding `IsWanderingContinuum`. -/
theorem isWanderingContinuum_def (G : Subgroup PSL(2, ℂ)) (K : Set (OnePoint ℂ)) :
    IsWanderingContinuum G K =
      (IsCompact K ∧ IsConnected K ∧ ∀ g ∈ G, g ≠ 1 → Disjoint K (g • K)) :=
  rfl

/-- Characterization of `IsWanderingContinuum G K` by compactness, connectedness, and disjointness
from nontrivial `G`-translates. -/
@[simp, grind =]
theorem isWanderingContinuum_iff {G : Subgroup PSL(2, ℂ)} {K : Set (OnePoint ℂ)} :
    IsWanderingContinuum G K ↔
      IsCompact K ∧ IsConnected K ∧ ∀ g ∈ G, g ≠ 1 → Disjoint K (g • K) :=
  Iff.rfl

/-- The No Wandering Continua property for a specific subgroup `G ≤ PSL(2, ℂ)`: every wandering
continuum for `G` in `OnePoint ℂ` degenerates to a singleton. -/
@[expose]
def NoWanderingContinuaConjectureFor (G : Subgroup PSL(2, ℂ)) : Prop :=
  ∀ K : Set (OnePoint ℂ), IsWanderingContinuum G K → ∃ z : OnePoint ℂ, K = {z}

/-- Propositional equality unfolding `NoWanderingContinuaConjectureFor`. -/
theorem noWanderingContinuaConjectureFor_def (G : Subgroup PSL(2, ℂ)) :
    NoWanderingContinuaConjectureFor G =
      (∀ K : Set (OnePoint ℂ), IsWanderingContinuum G K → ∃ z : OnePoint ℂ, K = {z}) :=
  rfl

/-- Expanded characterization of `NoWanderingContinuaConjectureFor G` in terms of compact
connected sets disjoint from all nontrivial `G`-translates. -/
@[simp]
theorem noWanderingContinuaConjectureFor_iff {G : Subgroup PSL(2, ℂ)} :
    NoWanderingContinuaConjectureFor G ↔
      ∀ K : Set (OnePoint ℂ), IsCompact K → IsConnected K →
        (∀ g ∈ G, g ≠ 1 → Disjoint K (g • K)) → ∃ z : OnePoint ℂ, K = {z} :=
  ⟨fun h K hcomp hconn hdisj ↦ h K ⟨hcomp, hconn, hdisj⟩,
    fun h K ⟨hcomp, hconn, hdisj⟩ ↦ h K hcomp hconn hdisj⟩

/-- The **No Wandering Continua Conjecture** of Calegari and Loukidou: for every uniform
(cocompact discrete) lattice `G ≤ PSL(2, ℂ)`, every wandering continuum for `G` on the Riemann
sphere `OnePoint ℂ` is a singleton. -/
@[expose]
def NoWanderingContinuaConjecture : Prop :=
  ∀ G : Subgroup PSL(2, ℂ), G.IsUniformLattice → NoWanderingContinuaConjectureFor G

/-- Propositional equality unfolding `NoWanderingContinuaConjecture`. -/
theorem noWanderingContinuaConjecture_def :
    NoWanderingContinuaConjecture =
      (∀ G : Subgroup PSL(2, ℂ), G.IsUniformLattice → NoWanderingContinuaConjectureFor G) :=
  rfl

/-- Expanded characterization of `NoWanderingContinuaConjecture` across discrete cocompact
subgroups of `PSL(2, ℂ)`. -/
@[simp]
theorem noWanderingContinuaConjecture_iff :
    NoWanderingContinuaConjecture ↔
      ∀ G : Subgroup PSL(2, ℂ), DiscreteTopology G → CompactSpace (PSL(2, ℂ) ⧸ G) →
        ∀ K : Set (OnePoint ℂ), IsCompact K → IsConnected K →
          (∀ g ∈ G, g ≠ 1 → Disjoint K (g • K)) → ∃ z : OnePoint ℂ, K = {z} := by
  simp [noWanderingContinuaConjecture_def]

/-! ### Structural properties, conjugation invariance, and dichotomy reduction -/

/-- A singleton `{z}` in `OnePoint ℂ` is a wandering continuum for `G` if and only if `z` has
trivial stabilizer in `G`. -/
theorem isWanderingContinuum_singleton_iff (G : Subgroup PSL(2, ℂ)) (z : OnePoint ℂ) :
    IsWanderingContinuum G {z} ↔ ∀ g ∈ G, g ≠ 1 → g • z ≠ z := by
  simp [isConnected_singleton, eq_comm]

/-- A connected subset `K` of `OnePoint ℂ` is a singleton if and only if `K` is a subsingleton. -/
theorem exists_eq_singleton_iff_subsingleton_of_isConnected {K : Set (OnePoint ℂ)}
    (hK : IsConnected K) : (∃ z : OnePoint ℂ, K = {z}) ↔ K.Subsingleton :=
  ⟨fun ⟨_, hz⟩ ↦ hz ▸ subsingleton_singleton,
    fun hsub ↦ let ⟨z, hz⟩ := hK.nonempty; ⟨z, hsub.eq_singleton_of_mem hz⟩⟩

/-- Passing to a subgroup `H ≤ G` preserves wandering continua. -/
theorem IsWanderingContinuum.anti {H G : Subgroup PSL(2, ℂ)} {K : Set (OnePoint ℂ)}
    (hHG : H ≤ G) (hG : IsWanderingContinuum G K) : IsWanderingContinuum H K :=
  ⟨hG.1, hG.2.1, fun g hg ↦ hG.2.2 g (hHG hg)⟩

/-- Subgroup monotonicity of `NoWanderingContinuaConjectureFor`: if `H ≤ G` and `H` admits no
nondegenerate wandering continua, then neither does `G`. -/
theorem NoWanderingContinuaConjectureFor.mono {H G : Subgroup PSL(2, ℂ)} (hHG : H ≤ G)
    (hH : NoWanderingContinuaConjectureFor H) : NoWanderingContinuaConjectureFor G :=
  fun K hK ↦ hH K (hK.anti hHG)

private theorem isWanderingContinuum_smul (σ : PSL(2, ℂ)) (G : Subgroup PSL(2, ℂ))
    {K : Set (OnePoint ℂ)} (hK : IsWanderingContinuum G K) :
    IsWanderingContinuum (MulAut.conj σ • G) (σ • K) := by
  refine ⟨hK.1.image (continuous_const_smul σ),
    hK.2.1.image _ (continuous_const_smul σ).continuousOn, fun g' hg' hne ↦ ?_⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.inv_apply,
    MulAut.conj_symm_apply] at hg'
  have hconj_ne : σ⁻¹ * g' * σ ≠ 1 :=
    fun h1 ↦ hne (by simpa [mul_assoc] using congrArg (fun x ↦ σ * x * σ⁻¹) h1)
  have hdisj := hK.2.2 (σ⁻¹ * g' * σ) hg' hconj_ne
  have heq : g' • (σ • K) = σ • ((σ⁻¹ * g' * σ) • K) := by
    rw [smul_smul, smul_smul, show g' * σ = σ * (σ⁻¹ * g' * σ) by group]
  rw [heq]
  exact Set.disjoint_image_of_injective (MulAction.injective σ) hdisj

/-- Möbius equivariance of wandering continua: `σ • K` is a wandering continuum for the conjugate
subgroup `MulAut.conj σ • G` if and only if `K` is a wandering continuum for `G`. -/
theorem isWanderingContinuum_smul_iff (σ : PSL(2, ℂ)) (G : Subgroup PSL(2, ℂ))
    (K : Set (OnePoint ℂ)) :
    IsWanderingContinuum (MulAut.conj σ • G) (σ • K) ↔ IsWanderingContinuum G K := by
  refine ⟨fun h ↦ ?_, isWanderingContinuum_smul σ G⟩
  have h' := isWanderingContinuum_smul σ⁻¹ (MulAut.conj σ • G) h
  rwa [map_inv MulAut.conj σ, inv_smul_smul, inv_smul_smul] at h'

private theorem noWanderingContinuaConjectureFor_mulAut_conj (σ : PSL(2, ℂ))
    {G : Subgroup PSL(2, ℂ)} (hG : NoWanderingContinuaConjectureFor G) :
    NoWanderingContinuaConjectureFor (MulAut.conj σ • G) := by
  intro K hK
  obtain ⟨z, hz⟩ := hG (σ⁻¹ • K) (by rwa [← isWanderingContinuum_smul_iff σ, smul_inv_smul])
  refine ⟨σ • z, ?_⟩
  rw [← smul_inv_smul σ K, hz, Set.smul_set_singleton]

/-- Conjugation invariance of `NoWanderingContinuaConjectureFor` under inner automorphisms of
`PSL(2, ℂ)`. -/
theorem noWanderingContinuaConjectureFor_mulAut_conj_iff (σ : PSL(2, ℂ))
    (G : Subgroup PSL(2, ℂ)) :
    NoWanderingContinuaConjectureFor (MulAut.conj σ • G) ↔
      NoWanderingContinuaConjectureFor G := by
  refine ⟨fun h ↦ ?_, noWanderingContinuaConjectureFor_mulAut_conj σ⟩
  have h' := noWanderingContinuaConjectureFor_mulAut_conj σ⁻¹ h
  rwa [map_inv MulAut.conj σ, inv_smul_smul] at h'

/-- Dichotomy reduction for `NoWanderingContinuaConjectureFor`: if every continuum in `OnePoint ℂ`
satisfies at least one of two properties `P` or `Q`, and wandering continua for `G` satisfying `P`
(respectively `Q`) are singletons, then `NoWanderingContinuaConjectureFor G` holds. -/
theorem noWanderingContinuaConjectureFor_of_dichotomy {G : Subgroup PSL(2, ℂ)}
    {P Q : Set (OnePoint ℂ) → Prop}
    (hdich : ∀ K : Set (OnePoint ℂ), IsCompact K → IsConnected K → P K ∨ Q K)
    (hP : ∀ K : Set (OnePoint ℂ), IsWanderingContinuum G K → P K → ∃ z, K = {z})
    (hQ : ∀ K : Set (OnePoint ℂ), IsWanderingContinuum G K → Q K → ∃ z, K = {z}) :
    NoWanderingContinuaConjectureFor G :=
  fun K hK ↦ (hdich K hK.1 hK.2.1).elim (hP K hK) (hQ K hK)

/-! ### Noncompactness of `PSL(2, ℂ)` and failure at `⊥` without cocompactness -/

/-- The projective special linear group `PSL(2, ℂ)` is not compact in its quotient topology. -/
theorem not_compactSpace_psl2_complex : ¬ CompactSpace PSL(2, ℂ) := by
  intro _
  let B : Set PSL(2, ℂ) := {g : PSL(2, ℂ) | g • (∞ : OnePoint ℂ) = ∞}
  have hB_closed : IsClosed B :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  let φ : PSL(2, ℂ) → OnePoint ℂ := fun g ↦ g • ((0 : ℂ) : OnePoint ℂ)
  have hφ_closed : IsClosed (φ '' B) :=
    (hB_closed.isCompact.image (continuous_id.smul continuous_const)).isClosed
  have hsub : range ((↑) : ℂ → OnePoint ℂ) ⊆ φ '' B := by
    rintro _ ⟨z, rfl⟩
    exact ⟨upperRightHom z, upperRightHom_smul_infty z, by simp [φ]⟩
  have huniv : (univ : Set (OnePoint ℂ)) ⊆ φ '' B := by
    rw [← (OnePoint.denseRange_coe : DenseRange ((↑) : ℂ → OnePoint ℂ)).closure_range]
    exact hφ_closed.closure_subset_iff.mpr hsub
  obtain ⟨g, hg_inf, hg_zero⟩ := huniv (mem_univ (∞ : OnePoint ℂ))
  exact OnePoint.coe_ne_infty (0 : ℂ) (MulAction.injective g (hg_zero.trans hg_inf.symm))

/-- The trivial subgroup `⊥ : Subgroup PSL(2, ℂ)` is discrete but not cocompact, hence not a
uniform lattice. -/
theorem not_isUniformLattice_bot_complex : ¬ (⊥ : Subgroup PSL(2, ℂ)).IsUniformLattice :=
  mt Subgroup.isUniformLattice_bot_iff.mp not_compactSpace_psl2_complex

/-- The entire Riemann sphere `Set.univ : Set (OnePoint ℂ)` is a wandering continuum for the
trivial subgroup `⊥ : Subgroup PSL(2, ℂ)`. -/
theorem isWanderingContinuum_bot_univ :
    IsWanderingContinuum (⊥ : Subgroup PSL(2, ℂ)) (univ : Set (OnePoint ℂ)) := by
  refine ⟨isCompact_univ, ?_, fun g hg hne ↦ absurd (Subgroup.mem_bot.mp hg) hne⟩
  rw [← (OnePoint.denseRange_coe : DenseRange ((↑) : ℂ → OnePoint ℂ)).closure_range]
  exact (isConnected_range OnePoint.continuous_coe).closure

/-- Without the cocompactness hypothesis of `NoWanderingContinuaConjecture`, the subgroup-level
property `NoWanderingContinuaConjectureFor` fails for the discrete subgroup `⊥ ≤ PSL(2, ℂ)`. -/
theorem not_noWanderingContinuaConjectureFor_bot :
    ¬ NoWanderingContinuaConjectureFor (⊥ : Subgroup PSL(2, ℂ)) := by
  intro hbot
  obtain ⟨z, hz⟩ := hbot univ isWanderingContinuum_bot_univ
  have h0 : ((0 : ℂ) : OnePoint ℂ) = z := mem_singleton_iff.mp (hz ▸ mem_univ _)
  have hinf : (∞ : OnePoint ℂ) = z := mem_singleton_iff.mp (hz ▸ mem_univ _)
  exact OnePoint.coe_ne_infty (0 : ℂ) (h0.trans hinf.symm)

end Matrix.ProjectiveSpecialLinearGroup
