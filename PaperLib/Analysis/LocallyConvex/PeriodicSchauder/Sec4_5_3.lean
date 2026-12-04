/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.BruhatSpace
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.IsotypicProjector
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.ModulatedLCA
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.PeriodicBruhat
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.TorusPeriodization
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.TorusStage
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Monogenic Periodization of $I$-Exponentially Decaying Schwartz–Bruhat Functions

This module proves the full theory of monogenic periodization on $I$-exponentially decaying
Schwartz–Bruhat spaces $\mathcal{S}_I(G)$ over any $\mathbb{R}_{>0}$-modulated Hausdorff locally
compact abelian group $G \simeq_t G_1 \times \mathbb{R}$, for any element $\gamma \in G$ with
$|\gamma|_G > 1$ and any subset $I \subseteq \mathbb{R}$ containing $0$ (in particular, any
nonempty open connected interval $I \ni 0$, $I = \mathbb{R}$, or $I = \{0\}$):

1. **Unique continuous factorization and commutative diagram**:
   The continuous surjective open monogenic periodization operator
   $\Phi_\gamma : \mathcal{S}_E(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$ factors through a
   unique continuous surjective open linear operator
   $$\Phi_\gamma : \mathcal{S}_I(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$$
   making the triangle with the canonical continuous injective inclusion
   $\mathcal{S}_I(G) \hookrightarrow \mathcal{S}(G)$ and the continuous surjective open
   periodization $\Phi_{\gamma^{\mathbb{Z}}} : \mathcal{S}(G) \to
   \mathcal{S}(G/\gamma^{\mathbb{Z}})$ commute (`existsUnique_periodizeCLM_factoring_entire`).
2. **Difference operator $P_\gamma$, closed subspaces $V_{I,\gamma}$ and $V_\gamma$, and exact
   kernel identification**:
   For $(P_\gamma \phi)(x) = \phi(x) - \phi(\gamma x)$, let
   `diffSubspace M I γ := LinearMap.range (diffOpCLM γ)` and
   `diffSubspaceClosure M I γ := (diffSubspace M I γ).topologicalClosure` ($V_{I,\gamma}$), with
   $V_\gamma := V_{\{0\},\gamma}$. We prove:
   - $\ker(\Phi_\gamma) = P_\gamma \mathcal{S}_I(G) = V_{I,\gamma}$
     (`ker_periodizeCLM_eq_diffSubspace`, `isClosed_diffSubspace`,
     `ker_periodizeCLM_eq_diffSubspaceClosure`);
   - $\ker(\Phi_{\gamma^{\mathbb{Z}}}) = P_\gamma \mathcal{S}(G) = V_\gamma$
     (`ker_periodizeCLM_schwartz_eq_diffSubspace`,
     `ker_periodizeCLM_schwartz_eq_diffSubspaceClosure`);
   - the preimage identity $V_{I,\gamma} = \mathcal{S}_I(G) \cap V_\gamma$
     (`diffSubspaceClosure_eq_comap_schwartz`).
3. **Continuous linear quotient equivalences**:
   Because $\Phi_\gamma$ is continuous, surjective, and open, the first isomorphism theorem yields
   topological linear isomorphisms (`ContinuousLinearEquiv` `≃L[ℂ]`):
   - $\mathcal{S}_E(G)/P_\gamma \mathcal{S}_E(G) \simeq_L \mathcal{S}_I(G)/\ker(\Phi_\gamma)
     \simeq_L \mathcal{S}(G)/\ker(\Phi_{\gamma^{\mathbb{Z}}})$;
   - $\mathcal{S}_E(G)/P_\gamma \mathcal{S}_E(G) \simeq_L \mathcal{S}_I(G)/V_{I,\gamma}
     \simeq_L \mathcal{S}(G)/V_\gamma$;
   - canonical quotient equivalences $\mathcal{S}_I(G)/V_{I,\gamma} \simeq_L
     \mathcal{S}_I(G)/\ker(\Phi_\gamma)$ and $\mathcal{S}(G)/V_\gamma \simeq_L
     \mathcal{S}(G)/\ker(\Phi_{\gamma^{\mathbb{Z}}})$.
4. **Full $G_1$-isotypic compatibility**:
   For every character $\chi \in \widehat{G_1}$, the restricted operators
   $\Phi_{\gamma,\chi} : \mathcal{S}_I(G)_\chi \to \mathcal{S}(G/\gamma^{\mathbb{Z}})_\chi$ and
   $P_{\gamma,\chi} : \mathcal{S}_I(G)_\chi \to \mathcal{S}_I(G)_\chi$ satisfy:
   - $\Phi_{\gamma,\chi}$ is continuous, surjective, and open (via the $G_1$-invariant radial
     window section);
   - $\ker(\Phi_{\gamma,\chi}) = P_{\gamma,\chi} \mathcal{S}_I(G)_\chi =
     \overline{P_{\gamma,\chi} \mathcal{S}_I(G)_\chi}$;
   - $\Pi_\chi(\ker \Phi_\gamma) = \ker \Phi_\gamma \cap \mathcal{S}_I(G)_\chi$ and
     $\Pi_\chi(V_{I,\gamma}) = V_{I,\gamma} \cap \mathcal{S}_I(G)_\chi$, compatibly on both
     $\mathcal{S}_I(G)$ and $\mathcal{S}(G)$.
5. **Concrete instantiations**:
   Explicit instantiations on $\mathbb{R}_{>0}$ (`ModulatedLCA.ofReal`), on the twisted cylinder
   $\mathbb{S}^1 \times \mathbb{R}_{>0}$ (`ModulatedLCA.ofCompactProd Circle`) with nontrivial
   twist $\pi_1(\gamma) = -1 \neq 1$ and nontrivial character $\chi = \mathrm{id} \neq 1$, and on
   the idele class group $C_K$ (`ModulatedLCA.ofNumberField`) of any number field $K$ (including a
   concrete example on $C_{\mathbb{Q}}$).

## Main declarations

* `ModulatedExpSchwartz.diffSubspace`, `ModulatedExpSchwartz.diffSubspaceClosure`,
  `ModulatedExpSchwartz.diffSubspaceClosureSchwartz`
* `ModulatedExpSchwartz.existsUnique_periodizeCLM_factoring_entire`
* `ModulatedExpSchwartz.ker_periodizeCLM_eq_diffSubspace`,
  `ModulatedExpSchwartz.isClosed_diffSubspace`,
  `ModulatedExpSchwartz.ker_periodizeCLM_eq_diffSubspaceClosure`,
  `ModulatedExpSchwartz.ker_periodizeCLM_schwartz_eq_diffSubspaceClosure`,
  `ModulatedExpSchwartz.diffSubspaceClosure_eq_comap_schwartz`
* `ModulatedExpSchwartz.quotientKerEquivPeriodic`,
  `ModulatedExpSchwartz.quotientDiffEquivPeriodic`,
  `ModulatedExpSchwartz.quotientDiffEquivQuotientKer`,
  `ModulatedExpSchwartz.schwartzQuotientDiffEquivQuotientKer`,
  `ModulatedExpSchwartz.entireQuotientEquivExpQuotientKer`,
  `ModulatedExpSchwartz.expQuotientKerEquivSchwartzQuotientKer`,
  `ModulatedExpSchwartz.entireQuotientEquivExpQuotientDiff`,
  `ModulatedExpSchwartz.expQuotientDiffEquivSchwartzQuotientDiff`
* `ModulatedExpSchwartz.isotypicPeriodizeCLM`, `ModulatedExpSchwartz.isotypicDiffOpCLM`,
  `ModulatedExpSchwartz.ker_isotypicPeriodizeCLM_eq_range_isotypicDiffOpCLM`,
  `ModulatedExpSchwartz.ker_isotypicPeriodizeCLM_eq_topologicalClosure_range`,
  `ModulatedExpSchwartz.map_isotypicProjCLM_ker_periodizeCLM`,
  `ModulatedExpSchwartz.map_isotypicProjCLM_diffSubspace`,
  `ModulatedExpSchwartz.map_isotypicProjCLM_diffSubspaceClosure`,
  `ModulatedExpSchwartz.diffSubspaceClosure_inf_isotypicSubmodule_eq_image`,
  `ModulatedExpSchwartz.diffSubspaceClosureSchwartz_inf_isotypicSubmodule_eq_image`,
  `ModulatedExpSchwartz.isotypicQuotientKerEquivPeriodic`
* `ModulatedExpSchwartz.monogenicPeriodization_theorem`
* `nonvacuity_ofReal`, `nonvacuity_twistedCylinder`, `monogenicPeriodization_ofNumberField`,
  `nonvacuity_ideleClassGroup_rat`
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff NNReal Real

namespace PeriodicSchauder

open PaperLib.PeriodicSchauder

/-! ### 1. General topological-module first isomorphism theorem for open surjective CLMs -/

section TopologicalQuotientEquiv

variable {R E F : Type*} [Ring R]
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

/-- Continuous linear map descending `f : E →L[R] F` along a quotient `E ⧸ S` whenever
`S ≤ ker f`. -/
def continuousLiftQ (f : E →L[R] F) (S : Submodule R E) (hS : S ≤ LinearMap.ker f.toLinearMap) :
    (E ⧸ S) →L[R] F where
  toLinearMap := S.liftQ f.toLinearMap hS
  cont := by
    rw [← S.isOpenQuotientMap_mkQ.continuous_comp_iff]
    exact f.continuous

@[simp]
theorem continuousLiftQ_mk (f : E →L[R] F) (S : Submodule R E)
    (hS : S ≤ LinearMap.ker f.toLinearMap) (x : E) :
    continuousLiftQ f S hS (Submodule.Quotient.mk x) = f x := by rfl

/-- Topological first isomorphism theorem: a continuous, surjective, open linear map
`f : E →L[R] F` induces a `ContinuousLinearEquiv` `(E ⧸ ker f) ≃L[R] F`. -/
def quotientKerEquivOfSurjectiveOpen (f : E →L[R] F)
    (hsurj : Function.Surjective f) (hopen : IsOpenMap f) :
    (E ⧸ LinearMap.ker f.toLinearMap) ≃L[R] F :=
  let eLin : (E ⧸ LinearMap.ker f.toLinearMap) ≃ₗ[R] F :=
    f.toLinearMap.quotKerEquivOfSurjective hsurj
  have hcont : Continuous eLin := by
    rw [← (LinearMap.ker f.toLinearMap).isOpenQuotientMap_mkQ.continuous_comp_iff]
    exact f.continuous
  have hopenE : IsOpenMap eLin := by
    intro U hU
    have hpre : IsOpen ((LinearMap.ker f.toLinearMap).mkQ ⁻¹' U) :=
      hU.preimage (LinearMap.ker f.toLinearMap).continuous_mkQ
    have himg : eLin '' U = f '' ((LinearMap.ker f.toLinearMap).mkQ ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨q, hqU, rfl⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨x, hqU, rfl⟩
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨Submodule.Quotient.mk x, hxU, rfl⟩
    rw [himg]
    exact hopen _ hpre
  { toLinearEquiv := eLin
    continuous_toFun := hcont
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      have hpre : eLin.invFun ⁻¹' U = eLin '' U := by
        ext y
        constructor
        · intro hy
          exact ⟨eLin.symm y, hy, eLin.apply_symm_apply y⟩
        · rintro ⟨q, hqU, rfl⟩
          simpa using hqU
      rw [hpre]
      exact hopenE U hU }

@[simp]
theorem quotientKerEquivOfSurjectiveOpen_mk (f : E →L[R] F)
    (hsurj : Function.Surjective f) (hopen : IsOpenMap f) (x : E) :
    quotientKerEquivOfSurjectiveOpen f hsurj hopen (Submodule.Quotient.mk x) = f x := by rfl

/-- Equality of submodules `S = T` induces a canonical `ContinuousLinearEquiv`
`(E ⧸ S) ≃L[R] (E ⧸ T)`. -/
def quotientEquivOfEq {S T : Submodule R E} (hST : S = T) :
    (E ⧸ S) ≃L[R] (E ⧸ T) where
  toLinearEquiv := Submodule.quotEquivOfEq S T hST
  continuous_toFun := by
    rw [← S.isOpenQuotientMap_mkQ.continuous_comp_iff]
    exact T.continuous_mkQ
  continuous_invFun := by
    rw [← T.isOpenQuotientMap_mkQ.continuous_comp_iff]
    exact S.continuous_mkQ

@[simp]
theorem quotientEquivOfEq_mk {S T : Submodule R E} (hST : S = T) (x : E) :
    quotientEquivOfEq hST (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by rfl

@[simp]
theorem quotientEquivOfEq_symm_mk {S T : Submodule R E} (hST : S = T) (x : E) :
    (quotientEquivOfEq hST).symm (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by rfl

/-- Continuous linear quotient map `E ⧸ S →L[R] F ⧸ T` induced by `f : E →L[R] F` with
`S ≤ comap f T`. -/
def continuousMapQ (S : Submodule R E) (T : Submodule R F) (f : E →L[R] F)
    (h : S ≤ T.comap f.toLinearMap) :
    (E ⧸ S) →L[R] (F ⧸ T) where
  toLinearMap := S.mapQ T f.toLinearMap h
  cont := by
    rw [← S.isOpenQuotientMap_mkQ.continuous_comp_iff]
    exact T.continuous_mkQ.comp f.continuous

@[simp]
theorem continuousMapQ_mk (S : Submodule R E) (T : Submodule R F) (f : E →L[R] F)
    (h : S ≤ T.comap f.toLinearMap) (x : E) :
    continuousMapQ S T f h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := by rfl

end TopologicalQuotientEquiv

/-! ### 2. Monogenic periodization factorization, kernels, and quotient equivalences -/

namespace ModulatedExpSchwartz

section MainTheorems

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]
  {M : ModulatedLCA G} {I : Set ℝ} {γ : G}

/-- The difference subspace $P_\gamma \mathcal{S}_I(G)$ generated by all elements
$x \mapsto \phi(x) - \phi(\gamma x)$ as $\phi$ ranges over $\mathcal{S}_I(G)$. -/
def diffSubspace (M : ModulatedLCA G) (I : Set ℝ) (γ : G) :
    Submodule ℂ (ModulatedExpSchwartz M I) :=
  LinearMap.range (diffOpCLM (M := M) (I := I) γ).toLinearMap

/-- Definitional formula for `diffSubspace`. -/
theorem diffSubspace_def (M : ModulatedLCA G) (I : Set ℝ) (γ : G) :
    diffSubspace M I γ = LinearMap.range (diffOpCLM (M := M) (I := I) γ).toLinearMap := by
  rfl

theorem mem_diffSubspace_iff (φ : ModulatedExpSchwartz M I) :
    φ ∈ diffSubspace M I γ ↔ ∃ ψ : ModulatedExpSchwartz M I, diffOpCLM γ ψ = φ :=
  Iff.rfl

/-- `diffSubspace M I γ` is identically the $\mathbb{C}$-linear span of the set of all differences
$\{\phi - T_\gamma \phi \mid \phi \in \mathcal{S}_I(G)\}$. -/
theorem diffSubspace_eq_span :
    diffSubspace M I γ =
      Submodule.span ℂ {η : ModulatedExpSchwartz M I | ∃ φ, η = diffOpCLM γ φ} := by
  refine le_antisymm ?_ ?_
  · rintro η ⟨φ, rfl⟩
    exact Submodule.subset_span ⟨φ, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro η ⟨φ, rfl⟩
    exact ⟨φ, rfl⟩

/-- The closed difference subspace $V_{I,\gamma} = \overline{P_\gamma \mathcal{S}_I(G)}$ in
$\mathcal{S}_I(G)$. -/
def diffSubspaceClosure (M : ModulatedLCA G) (I : Set ℝ) (γ : G) :
    Submodule ℂ (ModulatedExpSchwartz M I) :=
  (diffSubspace M I γ).topologicalClosure

/-- Definitional formula for `diffSubspaceClosure`. -/
theorem diffSubspaceClosure_def (M : ModulatedLCA G) (I : Set ℝ) (γ : G) :
    diffSubspaceClosure M I γ = (diffSubspace M I γ).topologicalClosure := by
  rfl

@[simp]
theorem mem_diffSubspaceClosure_iff (φ : ModulatedExpSchwartz M I) :
    φ ∈ diffSubspaceClosure M I γ ↔ φ ∈ (diffSubspace M I γ).topologicalClosure :=
  Iff.rfl

/-- The closed difference subspace $V_\gamma = \overline{P_\gamma \mathcal{S}(G)}$ in the
classical Schwartz–Bruhat space $\mathcal{S}(G)$. -/
abbrev diffSubspaceClosureSchwartz (M : ModulatedLCA G) (γ : G) :
    Submodule ℂ (ModulatedSchwartz M) :=
  diffSubspaceClosure M ({0} : Set ℝ) γ

/-- Commutative diagram relating $\Phi_\gamma : \mathcal{S}_I(G) \to
\mathcal{S}(G/\gamma^{\mathbb{Z}})$, the canonical continuous injective inclusion
$\mathcal{S}_I(G) \hookrightarrow \mathcal{S}(G)$, and
$\Phi_{\gamma^{\mathbb{Z}}} : \mathcal{S}(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
theorem periodizeCLM_eq_schwartz_comp_toSchwartzCLM [Fact (0 < M.logPeriod γ)]
    (h0 : (0 : ℝ) ∈ I) :
    periodizeCLM (M := M) (I := I) (γ := γ) h0 =
      (periodizeCLM (M := M) (I := ({0} : Set ℝ)) (γ := γ) (Set.mem_singleton 0)).comp
        (toSchwartzCLM h0) := by
  ext φ g; rfl

/-- Factorization of $\Phi_\gamma : \mathcal{S}_E(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$
through $\mathcal{S}_I(G)$. -/
theorem periodizeCLM_comp_ofEntireCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (periodizeCLM (M := M) (I := I) (γ := γ) h0).comp (ofEntireCLM I) =
      periodizeCLM (M := M) (I := Set.univ) (γ := γ) (Set.mem_univ 0) := by
  ext φ g; rfl

/-- Unique factorization of monogenic periodization on $\mathcal{S}_I(G)$: when $0 \in I$ and
$|\gamma|_G > 1$, there exists a **unique** continuous linear operator
$\Phi : \mathcal{S}_I(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$ extending
$\Phi_\gamma : \mathcal{S}_E(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$ along the dense
inclusion $\mathcal{S}_E(G) \hookrightarrow \mathcal{S}_I(G)$, namely `periodizeCLM h0` (which
is surjective, open, and factors through `toSchwartzCLM h0` by `surjective_periodizeCLM`,
`isOpenMap_periodizeCLM`, and `periodizeCLM_eq_schwartz_comp_toSchwartzCLM`). -/
theorem existsUnique_periodizeCLM_factoring_entire [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    ∃! Φ : ModulatedExpSchwartz M I →L[ℂ] ModulatedPeriodicSmooth M γ,
      Φ.comp (ofEntireCLM I) =
        periodizeCLM (M := M) (I := Set.univ) (γ := γ) (Set.mem_univ 0) := by
  refine ⟨periodizeCLM h0, periodizeCLM_comp_ofEntireCLM h0, fun Φ hΦ ↦ ?_⟩
  apply DFunLike.coe_injective
  refine DenseRange.equalizer (denseRange_ofEntireCLM (M := M) I) Φ.continuous
    (periodizeCLM h0).continuous ?_
  funext φ
  have h1 := congrArg (fun L : ModulatedEntireSchwartz M →L[ℂ] ModulatedPeriodicSmooth M γ ↦ L φ)
    hΦ
  exact h1

/-- Exact kernel-range equality on $\mathcal{S}_I(G)$ for any $I \ni 0$:
$\ker(\Phi_\gamma) = P_\gamma \mathcal{S}_I(G)$. -/
theorem ker_periodizeCLM_eq_diffSubspace [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    LinearMap.ker (periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap =
      diffSubspace M I γ := by
  ext φ
  constructor
  · intro hφ
    exact exists_diffOp_eq_of_periodize_eq_zero h0 hφ
  · rintro ⟨ψ, rfl⟩
    exact periodizeCLM_diffOpCLM h0 ψ

/-- Because $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ is Hausdorff and $\Phi_\gamma$ is continuous,
the exact range $P_\gamma \mathcal{S}_I(G) = \ker(\Phi_\gamma)$ is already closed in
$\mathcal{S}_I(G)$. -/
theorem isClosed_diffSubspace [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    IsClosed (diffSubspace M I γ : Set (ModulatedExpSchwartz M I)) := by
  rw [← ker_periodizeCLM_eq_diffSubspace h0]
  exact isClosed_singleton.preimage (periodizeCLM h0).continuous

/-- Hence $V_{I,\gamma} = \overline{P_\gamma \mathcal{S}_I(G)} = P_\gamma \mathcal{S}_I(G)$. -/
theorem diffSubspaceClosure_eq_diffSubspace [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    diffSubspaceClosure M I γ = diffSubspace M I γ :=
  (isClosed_diffSubspace h0).submodule_topologicalClosure_eq

/-- Kernel characterization on $\mathcal{S}_I(G)$:
$\ker(\Phi_\gamma) = V_{I,\gamma} = \overline{P_\gamma \mathcal{S}_I(G)}$ for any $I \ni 0$. -/
theorem ker_periodizeCLM_eq_diffSubspaceClosure [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    LinearMap.ker (periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap =
      diffSubspaceClosure M I γ := by
  rw [ker_periodizeCLM_eq_diffSubspace h0, diffSubspaceClosure_eq_diffSubspace h0]

/-- Exact kernel characterization on the classical Schwartz–Bruhat space $\mathcal{S}(G)$:
$\ker(\Phi_{\gamma^{\mathbb{Z}}}) = P_\gamma \mathcal{S}(G)$. -/
theorem ker_periodizeCLM_schwartz_eq_diffSubspace [Fact (0 < M.logPeriod γ)] :
    LinearMap.ker
      (periodizeCLM (M := M) (I := ({0} : Set ℝ)) (γ := γ) (Set.mem_singleton 0)).toLinearMap =
      diffSubspace M ({0} : Set ℝ) γ :=
  ker_periodizeCLM_eq_diffSubspace (Set.mem_singleton 0)

/-- Kernel characterization on $\mathcal{S}(G)$:
$\ker(\Phi_{\gamma^{\mathbb{Z}}}) = V_\gamma = \overline{P_\gamma \mathcal{S}(G)}$. -/
theorem ker_periodizeCLM_schwartz_eq_diffSubspaceClosure [Fact (0 < M.logPeriod γ)] :
    LinearMap.ker
      (periodizeCLM (M := M) (I := ({0} : Set ℝ)) (γ := γ) (Set.mem_singleton 0)).toLinearMap =
      diffSubspaceClosureSchwartz M γ :=
  ker_periodizeCLM_eq_diffSubspaceClosure (Set.mem_singleton 0)

/-- Preimage identity: $V_{I,\gamma} = \mathcal{S}_I(G) \cap V_\gamma$ (i.e., the preimage of
$V_\gamma$ along the canonical inclusion $\mathcal{S}_I(G) \hookrightarrow \mathcal{S}(G)$). -/
theorem diffSubspaceClosure_eq_comap_schwartz [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    diffSubspaceClosure M I γ =
      (diffSubspaceClosureSchwartz M γ).comap (toSchwartzCLM h0).toLinearMap := by
  ext φ
  rw [← ker_periodizeCLM_eq_diffSubspaceClosure h0, Submodule.mem_comap,
    ← ker_periodizeCLM_schwartz_eq_diffSubspaceClosure]
  rfl

/-- Preimage identity for exact difference ranges:
$P_\gamma \mathcal{S}_I(G) = \mathcal{S}_I(G) \cap P_\gamma \mathcal{S}(G)$. -/
theorem diffSubspace_eq_comap_schwartz [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    diffSubspace M I γ =
      (diffSubspace M ({0} : Set ℝ) γ).comap (toSchwartzCLM h0).toLinearMap := by
  rw [← diffSubspaceClosure_eq_diffSubspace h0,
    ← diffSubspaceClosure_eq_diffSubspace (I := ({0} : Set ℝ)) (Set.mem_singleton 0)]
  exact diffSubspaceClosure_eq_comap_schwartz h0

/-! ### 3. Continuous linear quotient equivalences -/

/-- Topological first isomorphism equivalence
$\mathcal{S}_I(G) / \ker(\Phi_\gamma) \simeq_L \mathcal{S}(G/\gamma^{\mathbb{Z}})$
for any $I \ni 0$ and $|\gamma|_G > 1$. -/
def quotientKerEquivPeriodic [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (ModulatedExpSchwartz M I ⧸
      LinearMap.ker (periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap) ≃L[ℂ]
      ModulatedPeriodicSmooth M γ :=
  quotientKerEquivOfSurjectiveOpen (periodizeCLM h0)
    (surjective_periodizeCLM h0) (isOpenMap_periodizeCLM h0)

@[simp]
theorem quotientKerEquivPeriodic_mk [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) :
    quotientKerEquivPeriodic (M := M) (γ := γ) h0 (Submodule.Quotient.mk φ) =
      periodizeCLM h0 φ := by rfl

@[simp]
theorem quotientKerEquivPeriodic_symm_periodize [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) :
    (quotientKerEquivPeriodic (M := M) (γ := γ) h0).symm (periodizeCLM h0 φ) =
      Submodule.Quotient.mk φ := by
  rw [← quotientKerEquivPeriodic_mk (M := M) (γ := γ) h0 φ,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Canonical topological linear isomorphism
$\mathcal{S}_I(G) / V_{I,\gamma} \simeq_L \mathcal{S}_I(G) / \ker(\Phi_\gamma)$. -/
def quotientDiffEquivQuotientKer [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (ModulatedExpSchwartz M I ⧸ diffSubspaceClosure M I γ) ≃L[ℂ]
      (ModulatedExpSchwartz M I ⧸
        LinearMap.ker (periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap) :=
  quotientEquivOfEq (ker_periodizeCLM_eq_diffSubspaceClosure h0).symm

@[simp]
theorem quotientDiffEquivQuotientKer_mk [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) :
    quotientDiffEquivQuotientKer (M := M) (γ := γ) h0 (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk φ := by rfl

@[simp]
theorem quotientDiffEquivQuotientKer_symm_mk [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) :
    (quotientDiffEquivQuotientKer (M := M) (γ := γ) h0).symm (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk φ := by rfl

/-- Topological linear isomorphism
$\mathcal{S}_I(G) / V_{I,\gamma} \simeq_L \mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
def quotientDiffEquivPeriodic [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (ModulatedExpSchwartz M I ⧸ diffSubspaceClosure M I γ) ≃L[ℂ]
      ModulatedPeriodicSmooth M γ :=
  (quotientDiffEquivQuotientKer h0).trans (quotientKerEquivPeriodic h0)

@[simp]
theorem quotientDiffEquivPeriodic_mk [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) :
    quotientDiffEquivPeriodic (M := M) (γ := γ) h0 (Submodule.Quotient.mk φ) =
      periodizeCLM h0 φ := by rfl

@[simp]
theorem quotientDiffEquivPeriodic_symm_periodize [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) :
    (quotientDiffEquivPeriodic (M := M) (γ := γ) h0).symm (periodizeCLM h0 φ) =
      Submodule.Quotient.mk φ := by
  rw [← quotientDiffEquivPeriodic_mk (M := M) (γ := γ) h0 φ,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Topological linear isomorphism
$\mathcal{S}_E(G) / P_\gamma \mathcal{S}_E(G) \simeq_L \mathcal{S}_I(G) / \ker(\Phi_\gamma)$
induced by $\mathcal{S}_E(G) \hookrightarrow \mathcal{S}_I(G)$. -/
def entireQuotientEquivExpQuotientKer [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (ModulatedEntireSchwartz M ⧸ diffSubspace M Set.univ γ) ≃L[ℂ]
      (ModulatedExpSchwartz M I ⧸
        LinearMap.ker (periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap) :=
  (quotientEquivOfEq (ker_periodizeCLM_eq_diffSubspace (M := M) (I := Set.univ) (γ := γ)
      (Set.mem_univ 0)).symm).trans
    ((quotientKerEquivPeriodic (M := M) (I := Set.univ) (γ := γ) (Set.mem_univ 0)).trans
      (quotientKerEquivPeriodic (M := M) (I := I) (γ := γ) h0).symm)

@[simp]
theorem entireQuotientEquivExpQuotientKer_mk [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedEntireSchwartz M) :
    entireQuotientEquivExpQuotientKer (M := M) (γ := γ) h0 (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (ofEntireCLM I φ) := by
  apply (quotientKerEquivPeriodic (M := M) (γ := γ) h0).injective
  simp only [entireQuotientEquivExpQuotientKer, ContinuousLinearEquiv.trans_apply,
    quotientEquivOfEq_mk, quotientKerEquivPeriodic_mk, ContinuousLinearEquiv.apply_symm_apply]
  exact (congrArg (fun L : ModulatedEntireSchwartz M →L[ℂ] ModulatedPeriodicSmooth M γ ↦ L φ)
    (periodizeCLM_comp_ofEntireCLM h0)).symm

@[simp]
theorem entireQuotientEquivExpQuotientKer_symm_mk_ofEntire [Fact (0 < M.logPeriod γ)]
    (h0 : (0 : ℝ) ∈ I) (φ : ModulatedEntireSchwartz M) :
    (entireQuotientEquivExpQuotientKer (M := M) (γ := γ) h0).symm
        (Submodule.Quotient.mk (ofEntireCLM I φ)) =
      Submodule.Quotient.mk φ := by
  rw [← entireQuotientEquivExpQuotientKer_mk (M := M) (γ := γ) h0 φ,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Topological linear isomorphism
$\mathcal{S}_I(G) / \ker(\Phi_\gamma) \simeq_L \mathcal{S}(G) / \ker(\Phi_{\gamma^{\mathbb{Z}}})$
induced by $\mathcal{S}_I(G) \hookrightarrow \mathcal{S}(G)$. -/
def expQuotientKerEquivSchwartzQuotientKer [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (ModulatedExpSchwartz M I ⧸
      LinearMap.ker (periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap) ≃L[ℂ]
      (ModulatedSchwartz M ⧸
        LinearMap.ker
          (periodizeCLM (M := M) (I := ({0} : Set ℝ)) (γ := γ)
            (Set.mem_singleton 0)).toLinearMap) :=
  (quotientKerEquivPeriodic (M := M) (I := I) (γ := γ) h0).trans
    (quotientKerEquivPeriodic (M := M) (I := ({0} : Set ℝ)) (γ := γ) (Set.mem_singleton 0)).symm

@[simp]
theorem expQuotientKerEquivSchwartzQuotientKer_mk [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) :
    expQuotientKerEquivSchwartzQuotientKer (M := M) (γ := γ) h0 (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (toSchwartzCLM h0 φ) := by
  apply (quotientKerEquivPeriodic (M := M) (I := ({0} : Set ℝ)) (γ := γ)
    (Set.mem_singleton 0)).injective
  simp only [expQuotientKerEquivSchwartzQuotientKer, ContinuousLinearEquiv.trans_apply,
    quotientKerEquivPeriodic_mk, ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (fun L : ModulatedExpSchwartz M I →L[ℂ] ModulatedPeriodicSmooth M γ ↦ L φ)
    (periodizeCLM_eq_schwartz_comp_toSchwartzCLM h0)

@[simp]
theorem expQuotientKerEquivSchwartzQuotientKer_symm_mk_toSchwartz [Fact (0 < M.logPeriod γ)]
    (h0 : (0 : ℝ) ∈ I) (φ : ModulatedExpSchwartz M I) :
    (expQuotientKerEquivSchwartzQuotientKer (M := M) (γ := γ) h0).symm
        (Submodule.Quotient.mk (toSchwartzCLM h0 φ)) =
      Submodule.Quotient.mk φ := by
  rw [← expQuotientKerEquivSchwartzQuotientKer_mk (M := M) (γ := γ) h0 φ,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Topological linear isomorphism
$\mathcal{S}_E(G) / P_\gamma \mathcal{S}_E(G) \simeq_L \mathcal{S}_I(G) / V_{I,\gamma}$
induced by $\mathcal{S}_E(G) \hookrightarrow \mathcal{S}_I(G)$. -/
def entireQuotientEquivExpQuotientDiff [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (ModulatedEntireSchwartz M ⧸ diffSubspace M Set.univ γ) ≃L[ℂ]
      (ModulatedExpSchwartz M I ⧸ diffSubspaceClosure M I γ) :=
  (entireQuotientEquivExpQuotientKer h0).trans (quotientDiffEquivQuotientKer h0).symm

@[simp]
theorem entireQuotientEquivExpQuotientDiff_mk [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedEntireSchwartz M) :
    entireQuotientEquivExpQuotientDiff (M := M) (γ := γ) h0 (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (ofEntireCLM I φ) := by
  simp [entireQuotientEquivExpQuotientDiff]

@[simp]
theorem entireQuotientEquivExpQuotientDiff_symm_mk_ofEntire [Fact (0 < M.logPeriod γ)]
    (h0 : (0 : ℝ) ∈ I) (φ : ModulatedEntireSchwartz M) :
    (entireQuotientEquivExpQuotientDiff (M := M) (γ := γ) h0).symm
        (Submodule.Quotient.mk (ofEntireCLM I φ)) =
      Submodule.Quotient.mk φ := by
  rw [← entireQuotientEquivExpQuotientDiff_mk (M := M) (γ := γ) h0 φ,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Topological linear isomorphism
$\mathcal{S}_I(G) / V_{I,\gamma} \simeq_L \mathcal{S}(G) / V_\gamma$
induced by $\mathcal{S}_I(G) \hookrightarrow \mathcal{S}(G)$. -/
def expQuotientDiffEquivSchwartzQuotientDiff [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (ModulatedExpSchwartz M I ⧸ diffSubspaceClosure M I γ) ≃L[ℂ]
      (ModulatedSchwartz M ⧸ diffSubspaceClosureSchwartz M γ) :=
  (quotientDiffEquivQuotientKer h0).trans
    ((expQuotientKerEquivSchwartzQuotientKer h0).trans
      (quotientDiffEquivQuotientKer (M := M) (I := ({0} : Set ℝ)) (γ := γ)
        (Set.mem_singleton 0)).symm)

@[simp]
theorem expQuotientDiffEquivSchwartzQuotientDiff_mk [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) :
    expQuotientDiffEquivSchwartzQuotientDiff (M := M) (γ := γ) h0 (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (toSchwartzCLM h0 φ) := by
  simp [expQuotientDiffEquivSchwartzQuotientDiff]

@[simp]
theorem expQuotientDiffEquivSchwartzQuotientDiff_symm_mk_toSchwartz [Fact (0 < M.logPeriod γ)]
    (h0 : (0 : ℝ) ∈ I) (φ : ModulatedExpSchwartz M I) :
    (expQuotientDiffEquivSchwartzQuotientDiff (M := M) (γ := γ) h0).symm
        (Submodule.Quotient.mk (toSchwartzCLM h0 φ)) =
      Submodule.Quotient.mk φ := by
  rw [← expQuotientDiffEquivSchwartzQuotientDiff_mk (M := M) (γ := γ) h0 φ,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Canonical topological linear isomorphism
$\mathcal{S}(G) / V_\gamma \simeq_L \mathcal{S}(G) / \ker(\Phi_{\gamma^{\mathbb{Z}}})$. -/
def schwartzQuotientDiffEquivQuotientKer [Fact (0 < M.logPeriod γ)] :
    (ModulatedSchwartz M ⧸ diffSubspaceClosureSchwartz M γ) ≃L[ℂ]
      (ModulatedSchwartz M ⧸
        LinearMap.ker
          (periodizeCLM (M := M) (I := ({0} : Set ℝ)) (γ := γ)
            (Set.mem_singleton 0)).toLinearMap) :=
  quotientDiffEquivQuotientKer (Set.mem_singleton 0)

@[simp]
theorem schwartzQuotientDiffEquivQuotientKer_mk [Fact (0 < M.logPeriod γ)]
    (φ : ModulatedSchwartz M) :
    schwartzQuotientDiffEquivQuotientKer (M := M) (γ := γ) (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk φ :=
  quotientDiffEquivQuotientKer_mk (M := M) (γ := γ) (Set.mem_singleton 0) φ

@[simp]
theorem schwartzQuotientDiffEquivQuotientKer_symm_mk [Fact (0 < M.logPeriod γ)]
    (φ : ModulatedSchwartz M) :
    (schwartzQuotientDiffEquivQuotientKer (M := M) (γ := γ)).symm (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk φ := by rfl

/-! ### 4. Compatibility with passage to $G_1$-isotypes -/

section IsotypicCompatibility

variable (χ : PontryaginDual M.normOne)

/-- Monogenic periodization restricted to the $\chi$-isotypic subspaces:
$\Phi_{\gamma,\chi} : \mathcal{S}_I(G)_\chi \to \mathcal{S}(G/\gamma^{\mathbb{Z}})_\chi$. -/
def isotypicPeriodizeCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    isotypicSubmodule M I χ →L[ℂ] ModulatedPeriodicSmooth.isotypicSubmodule M γ χ :=
  ((periodizeCLM (M := M) (I := I) (γ := γ) h0).comp
    (isotypicSubmodule M I χ).subtypeL).codRestrict
    (ModulatedPeriodicSmooth.isotypicSubmodule M γ χ) fun ⟨φ, hφ⟩ ↦ by
      rw [ModulatedPeriodicSmooth.mem_isotypicSubmodule_iff_isotypicProjCLM_eq]
      change ModulatedPeriodicSmooth.isotypicProjCLM χ (periodizeCLM h0 φ) = periodizeCLM h0 φ
      rw [← periodizeCLM_isotypicProjCLM h0 χ φ, isotypicProjCLM_eq_self_of_mem hφ]

@[simp]
theorem coe_isotypicPeriodizeCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : isotypicSubmodule M I χ) :
    (isotypicPeriodizeCLM (M := M) (I := I) (γ := γ) χ h0 φ : ModulatedPeriodicSmooth M γ) =
      periodizeCLM h0 (φ : ModulatedExpSchwartz M I) := by rfl

/-- The difference operator $P_\gamma$ restricted to the $\chi$-isotypic subspace:
$P_{\gamma,\chi} : \mathcal{S}_I(G)_\chi \to \mathcal{S}_I(G)_\chi$. -/
def isotypicDiffOpCLM (γ : G) :
    isotypicSubmodule M I χ →L[ℂ] isotypicSubmodule M I χ :=
  ((diffOpCLM (M := M) (I := I) γ).comp (isotypicSubmodule M I χ).subtypeL).codRestrict
    (isotypicSubmodule M I χ) fun ⟨φ, hφ⟩ ↦ by
      rw [mem_isotypicSubmodule_iff_isotypicProjCLM_eq]
      change isotypicProjCLM χ (diffOpCLM γ φ) = diffOpCLM γ φ
      rw [← diffOpCLM_isotypicProjCLM γ χ φ, isotypicProjCLM_eq_self_of_mem hφ]

@[simp]
theorem coe_isotypicDiffOpCLM (γ : G) (φ : isotypicSubmodule M I χ) :
    (isotypicDiffOpCLM (M := M) (I := I) χ γ φ : ModulatedExpSchwartz M I) =
      diffOpCLM γ (φ : ModulatedExpSchwartz M I) := by rfl

/-- Existence of a continuous linear right inverse to $\Phi_{\gamma,\chi}$ on the $\chi$-isotypic
subspaces, constructed by restricting the $G_1$-invariant radial window section `mulWindowCLM`. -/
theorem exists_isotypicSectionCLM [Fact (0 < M.logPeriod γ)] :
    ∃ s : ModulatedPeriodicSmooth.isotypicSubmodule M γ χ →L[ℂ]
        isotypicSubmodule M Set.univ χ,
      ∀ (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (ψ : ModulatedPeriodicSmooth.isotypicSubmodule M γ χ),
        (periodizeCLM h0 (ofEntireCLM I (s ψ : ModulatedEntireSchwartz M))) =
          (ψ : ModulatedPeriodicSmooth M γ) := by
  obtain ⟨w, hw_smooth, hw_supp, _, hw_sum⟩ :=
    exists_smooth_periodic_partition_of_unity (Fact.out : 0 < M.logPeriod γ)
  let s : ModulatedPeriodicSmooth.isotypicSubmodule M γ χ →L[ℂ]
      isotypicSubmodule M Set.univ χ :=
    ((mulWindowCLM (M := M) (I := Set.univ) (γ := γ) hw_smooth hw_supp).comp
      (ModulatedPeriodicSmooth.isotypicSubmodule M γ χ).subtypeL).codRestrict
      (isotypicSubmodule M Set.univ χ) fun ⟨ψ, hψ⟩ ↦ by
        rw [mem_isotypicSubmodule_iff_isotypicProjCLM_eq]
        change isotypicProjCLM χ (mulWindowCLM hw_smooth hw_supp ψ) =
          mulWindowCLM hw_smooth hw_supp ψ
        rw [← mulWindowCLM_isotypicProjCLM hw_smooth hw_supp χ ψ,
          ModulatedPeriodicSmooth.isotypicProjCLM_eq_self_of_mem hψ]
  refine ⟨s, fun I h0 ⟨ψ, hψ⟩ ↦ ?_⟩
  have heq : ofEntireCLM I (s ⟨ψ, hψ⟩ : ModulatedEntireSchwartz M) =
      mulWindowCLM (I := I) hw_smooth hw_supp ψ := ext fun g ↦ rfl
  rw [heq]
  exact periodizeCLM_mulWindowCLM h0 hw_smooth hw_supp hw_sum ψ

/-- Surjectivity of $\Phi_{\gamma,\chi} : \mathcal{S}_I(G)_\chi \to
\mathcal{S}(G/\gamma^{\mathbb{Z}})_\chi$. -/
theorem surjective_isotypicPeriodizeCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    Function.Surjective (isotypicPeriodizeCLM (M := M) (I := I) (γ := γ) χ h0) := by
  obtain ⟨s, hs⟩ := exists_isotypicSectionCLM (M := M) (γ := γ) χ
  intro ψ
  have hmem : ofEntireCLM I (s ψ : ModulatedEntireSchwartz M) ∈ isotypicSubmodule M I χ := by
    rw [mem_isotypicSubmodule_iff]
    intro u g
    have hsψ := (mem_isotypicSubmodule_iff (M := M) (I := Set.univ) χ (s ψ : _)).mp (s ψ).2 u g
    simpa only [ofEntireCLM_apply] using hsψ
  exact ⟨⟨ofEntireCLM I (s ψ : ModulatedEntireSchwartz M), hmem⟩, Subtype.ext (hs I h0 ψ)⟩

/-- Openness of $\Phi_{\gamma,\chi} : \mathcal{S}_I(G)_\chi \to
\mathcal{S}(G/\gamma^{\mathbb{Z}})_\chi$. -/
theorem isOpenMap_isotypicPeriodizeCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    IsOpenMap (isotypicPeriodizeCLM (M := M) (I := I) (γ := γ) χ h0) := by
  obtain ⟨s, hs⟩ := exists_isotypicSectionCLM (M := M) (γ := γ) χ
  let sI : ModulatedPeriodicSmooth.isotypicSubmodule M γ χ →L[ℂ] isotypicSubmodule M I χ :=
    (((ofEntireCLM I).comp (isotypicSubmodule M Set.univ χ).subtypeL).comp s).codRestrict
      (isotypicSubmodule M I χ) fun ψ ↦ by
        rw [mem_isotypicSubmodule_iff]
        intro u g
        have hsψ := (mem_isotypicSubmodule_iff (M := M) (I := Set.univ) χ (s ψ : _)).mp (s ψ).2 u g
        simpa only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
          Submodule.coe_subtype, ofEntireCLM_apply] using hsψ
  have hri : ∀ ψ : ModulatedPeriodicSmooth.isotypicSubmodule M γ χ,
      isotypicPeriodizeCLM χ h0 (sI ψ) = ψ := fun ψ ↦ Subtype.ext (hs I h0 ψ)
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨x, hxU, rfl⟩ := hy
  let shift : ModulatedPeriodicSmooth.isotypicSubmodule M γ χ → isotypicSubmodule M I χ :=
    fun z ↦ x + sI (z - isotypicPeriodizeCLM χ h0 x)
  have hshift_cont : Continuous shift :=
    continuous_const.add (sI.continuous.comp (continuous_id.sub continuous_const))
  have hshift_at : shift (isotypicPeriodizeCLM χ h0 x) = x := by simp [shift]
  have hmem : shift ⁻¹' U ∈ 𝓝 (isotypicPeriodizeCLM χ h0 x) :=
    hshift_cont.continuousAt.preimage_mem_nhds (by rw [hshift_at]; exact hU.mem_nhds hxU)
  refine Filter.mem_of_superset hmem fun z hz ↦ ?_
  refine ⟨shift z, hz, ?_⟩
  simp only [shift, map_add, map_sub, hri]
  abel

/-- Exact kernel-range equality on every $\chi$-isotypic component:
$\ker(\Phi_{\gamma,\chi}) = P_{\gamma,\chi} \mathcal{S}_I(G)_\chi$. -/
theorem ker_isotypicPeriodizeCLM_eq_range_isotypicDiffOpCLM [Fact (0 < M.logPeriod γ)]
    (h0 : (0 : ℝ) ∈ I) :
    LinearMap.ker (isotypicPeriodizeCLM (M := M) (I := I) (γ := γ) χ h0).toLinearMap =
      LinearMap.range (isotypicDiffOpCLM (M := M) (I := I) χ γ).toLinearMap := by
  ext ⟨φ, hφ⟩
  constructor
  · intro hker
    have hper0 : periodizeCLM (M := M) (I := I) (γ := γ) h0 φ = 0 :=
      congrArg Subtype.val hker
    obtain ⟨ψ, hψ⟩ := exists_diffOp_eq_of_periodize_eq_zero h0 hper0
    refine ⟨⟨isotypicProjCLM χ ψ, isotypicProjCLM_mem_isotypicSubmodule χ ψ⟩, Subtype.ext ?_⟩
    change diffOpCLM γ (isotypicProjCLM χ ψ) = φ
    rw [diffOpCLM_isotypicProjCLM, hψ, isotypicProjCLM_eq_self_of_mem hφ]
  · rintro ⟨⟨ψ, hψ⟩, hEq⟩
    apply Subtype.ext
    have hEq' : diffOpCLM γ ψ = φ := congrArg Subtype.val hEq
    change periodizeCLM h0 φ = 0
    rw [← hEq', periodizeCLM_diffOpCLM]

/-- Closedness of the isotypic difference range and equality with its topological closure:
$\ker(\Phi_{\gamma,\chi}) = \overline{P_{\gamma,\chi} \mathcal{S}_I(G)_\chi}$. -/
theorem ker_isotypicPeriodizeCLM_eq_topologicalClosure_range [Fact (0 < M.logPeriod γ)]
    (h0 : (0 : ℝ) ∈ I) :
    LinearMap.ker (isotypicPeriodizeCLM (M := M) (I := I) (γ := γ) χ h0).toLinearMap =
      (LinearMap.range
        (isotypicDiffOpCLM (M := M) (I := I) χ γ).toLinearMap).topologicalClosure := by
  have hcl : IsClosed
      (LinearMap.range (isotypicDiffOpCLM (M := M) (I := I) χ γ).toLinearMap :
        Set (isotypicSubmodule M I χ)) := by
    rw [← ker_isotypicPeriodizeCLM_eq_range_isotypicDiffOpCLM χ h0]
    exact isClosed_singleton.preimage (isotypicPeriodizeCLM χ h0).continuous
  rw [hcl.submodule_topologicalClosure_eq]
  exact ker_isotypicPeriodizeCLM_eq_range_isotypicDiffOpCLM χ h0

/-- Passage to $G_1$-isotypes commutes with forming $\ker(\Phi_\gamma)$:
$\Pi_\chi(\ker \Phi_\gamma) = \ker \Phi_\gamma \cap \mathcal{S}_I(G)_\chi$. -/
theorem map_isotypicProjCLM_ker_periodizeCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (LinearMap.ker (periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap).map
        (isotypicProjCLM χ).toLinearMap =
      LinearMap.ker (periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap ⊓
        isotypicSubmodule M I χ := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    have hψ' : periodizeCLM (M := M) (I := I) (γ := γ) h0 ψ = 0 := hψ
    refine ⟨?_, isotypicProjCLM_mem_isotypicSubmodule χ ψ⟩
    change periodizeCLM h0 (isotypicProjCLM χ ψ) = 0
    rw [periodizeCLM_isotypicProjCLM, hψ', map_zero]
  · rintro ⟨hker, hiso⟩
    exact ⟨φ, hker, isotypicProjCLM_eq_self_of_mem hiso⟩

/-- Passage to $G_1$-isotypes commutes with forming the difference subspace
$P_\gamma \mathcal{S}_I(G)$:
$\Pi_\chi(P_\gamma \mathcal{S}_I(G)) = P_\gamma \mathcal{S}_I(G) \cap \mathcal{S}_I(G)_\chi$. -/
theorem map_isotypicProjCLM_diffSubspace :
    (diffSubspace M I γ).map (isotypicProjCLM χ).toLinearMap =
      diffSubspace M I γ ⊓ isotypicSubmodule M I χ := by
  ext φ
  constructor
  · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
    refine ⟨⟨isotypicProjCLM χ ψ, ?_⟩, isotypicProjCLM_mem_isotypicSubmodule χ _⟩
    exact diffOpCLM_isotypicProjCLM γ χ ψ
  · rintro ⟨hdiff, hiso⟩
    exact ⟨φ, hdiff, isotypicProjCLM_eq_self_of_mem hiso⟩

/-- Passage to $G_1$-isotypes commutes with forming $V_{I,\gamma}$:
$\Pi_\chi(V_{I,\gamma}) = V_{I,\gamma} \cap \mathcal{S}_I(G)_\chi$. -/
theorem map_isotypicProjCLM_diffSubspaceClosure [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (diffSubspaceClosure M I γ).map (isotypicProjCLM χ).toLinearMap =
      diffSubspaceClosure M I γ ⊓ isotypicSubmodule M I χ := by
  rw [← ker_periodizeCLM_eq_diffSubspaceClosure h0]
  exact map_isotypicProjCLM_ker_periodizeCLM χ h0

/-- The $\chi$-isotypic intersection of $V_{I,\gamma}$ coincides with the image of the
$\chi$-isotypic subspace under $P_\gamma$:
$V_{I,\gamma} \cap \mathcal{S}_I(G)_\chi = P_\gamma(\mathcal{S}_I(G)_\chi)$. -/
theorem diffSubspaceClosure_inf_isotypicSubmodule_eq_image [Fact (0 < M.logPeriod γ)]
    (h0 : (0 : ℝ) ∈ I) :
    diffSubspaceClosure M I γ ⊓ isotypicSubmodule M I χ =
      (isotypicSubmodule M I χ).map (diffOpCLM (M := M) (I := I) γ).toLinearMap := by
  rw [diffSubspaceClosure_eq_diffSubspace h0]
  ext φ
  constructor
  · rintro ⟨⟨ψ, hψ⟩, hiso⟩
    refine ⟨isotypicProjCLM χ ψ, isotypicProjCLM_mem_isotypicSubmodule χ ψ, ?_⟩
    have hψ' : diffOpCLM γ ψ = φ := hψ
    change diffOpCLM γ (isotypicProjCLM χ ψ) = φ
    rw [diffOpCLM_isotypicProjCLM, hψ', isotypicProjCLM_eq_self_of_mem hiso]
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨⟨ψ, rfl⟩, ?_⟩
    change diffOpCLM γ ψ ∈ isotypicSubmodule M I χ
    rw [mem_isotypicSubmodule_iff_isotypicProjCLM_eq, ← diffOpCLM_isotypicProjCLM,
      isotypicProjCLM_eq_self_of_mem hψ]

/-- Passage to $G_1$-isotypes commutes with forming $V_\gamma$ in $\mathcal{S}(G)$:
$\Pi_\chi(V_\gamma) = V_\gamma \cap \mathcal{S}(G)_\chi$. -/
theorem map_isotypicProjCLM_diffSubspaceClosureSchwartz [Fact (0 < M.logPeriod γ)] :
    (diffSubspaceClosureSchwartz M γ).map (isotypicProjCLM χ).toLinearMap =
      diffSubspaceClosureSchwartz M γ ⊓ isotypicSubmodule M ({0} : Set ℝ) χ :=
  map_isotypicProjCLM_diffSubspaceClosure χ (Set.mem_singleton 0)

/-- The $\chi$-isotypic intersection of $V_\gamma$ coincides with $P_\gamma(\mathcal{S}(G)_\chi)$:
$V_\gamma \cap \mathcal{S}(G)_\chi = P_\gamma(\mathcal{S}(G)_\chi)$. -/
theorem diffSubspaceClosureSchwartz_inf_isotypicSubmodule_eq_image [Fact (0 < M.logPeriod γ)] :
    diffSubspaceClosureSchwartz M γ ⊓ isotypicSubmodule M ({0} : Set ℝ) χ =
      (isotypicSubmodule M ({0} : Set ℝ) χ).map
        (diffOpCLM (M := M) (I := ({0} : Set ℝ)) γ).toLinearMap :=
  diffSubspaceClosure_inf_isotypicSubmodule_eq_image χ (Set.mem_singleton 0)

/-- Topological linear isomorphism on every $\chi$-isotypic component:
$\mathcal{S}_I(G)_\chi / \ker(\Phi_{\gamma,\chi}) \simeq_L
\mathcal{S}(G/\gamma^{\mathbb{Z}})_\chi$. -/
def isotypicQuotientKerEquivPeriodic [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    (isotypicSubmodule M I χ ⧸
      LinearMap.ker (isotypicPeriodizeCLM (M := M) (I := I) (γ := γ) χ h0).toLinearMap) ≃L[ℂ]
      ModulatedPeriodicSmooth.isotypicSubmodule M γ χ :=
  quotientKerEquivOfSurjectiveOpen (isotypicPeriodizeCLM χ h0)
    (surjective_isotypicPeriodizeCLM χ h0) (isOpenMap_isotypicPeriodizeCLM χ h0)

@[simp]
theorem isotypicQuotientKerEquivPeriodic_mk [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : isotypicSubmodule M I χ) :
    isotypicQuotientKerEquivPeriodic (M := M) (I := I) (γ := γ) χ h0
        (Submodule.Quotient.mk φ) =
      isotypicPeriodizeCLM χ h0 φ :=
  quotientKerEquivOfSurjectiveOpen_mk (isotypicPeriodizeCLM χ h0)
    (surjective_isotypicPeriodizeCLM χ h0) (isOpenMap_isotypicPeriodizeCLM χ h0) φ

@[simp]
theorem isotypicQuotientKerEquivPeriodic_symm_periodize [Fact (0 < M.logPeriod γ)]
    (h0 : (0 : ℝ) ∈ I) (φ : isotypicSubmodule M I χ) :
    (isotypicQuotientKerEquivPeriodic (M := M) (I := I) (γ := γ) χ h0).symm
        (isotypicPeriodizeCLM χ h0 φ) =
      Submodule.Quotient.mk φ := by
  rw [← isotypicQuotientKerEquivPeriodic_mk (M := M) (I := I) (γ := γ) χ h0 φ,
    ContinuousLinearEquiv.symm_apply_apply]

end IsotypicCompatibility

/-! ### 5. Master theorem bundling monogenic periodization on $\mathcal{S}_I(G)$ -/

/-- Master theorem for monogenic periodization of $I$-exponentially decaying Schwartz–Bruhat
functions on an $\mathbb{R}_{>0}$-modulated Hausdorff locally compact abelian group $G$: for any
$\gamma \in G$ with $|\gamma|_G > 1$ and any $I \subseteq \mathbb{R}$ with $0 \in I$ (in
particular, any nonempty open connected interval containing $0$):

1. There exists a unique continuous linear operator
   $\Phi_\gamma : \mathcal{S}_I(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$ extending
   $\Phi_\gamma : \mathcal{S}_E(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$; it is surjective,
   open, and satisfies $\Phi_\gamma = \Phi_{\gamma^{\mathbb{Z}}} \circ \iota_{I,\{0\}}$.
2. $\ker(\Phi_\gamma) = P_\gamma \mathcal{S}_I(G) = V_{I,\gamma}$ and
   $\ker(\Phi_{\gamma^{\mathbb{Z}}}) = P_\gamma \mathcal{S}(G) = V_\gamma$, with
   $V_{I,\gamma} = \mathcal{S}_I(G) \cap V_\gamma$.
3. Passage to every $G_1$-isotype $\chi \in \widehat{G_1}$ preserves surjectivity, openness, and
   exact kernel-range equality on both $\mathcal{S}_I(G)$ and $\mathcal{S}(G)$. -/
theorem monogenicPeriodization_theorem (M : ModulatedLCA G) (γ : G) (hγ : 1 < M.normVal γ)
    (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) :
    let _ : Fact (0 < M.logPeriod γ) := ⟨M.logPeriod_pos γ hγ⟩
    (∃! Φ : ModulatedExpSchwartz M I →L[ℂ] ModulatedPeriodicSmooth M γ,
      Φ.comp (ofEntireCLM I) =
        periodizeCLM (M := M) (I := Set.univ) (γ := γ) (Set.mem_univ 0)) ∧
    Function.Surjective (periodizeCLM (M := M) (I := I) (γ := γ) h0) ∧
    IsOpenMap (periodizeCLM (M := M) (I := I) (γ := γ) h0) ∧
    periodizeCLM (M := M) (I := I) (γ := γ) h0 =
      (periodizeCLM (M := M) (I := ({0} : Set ℝ)) (γ := γ) (Set.mem_singleton 0)).comp
        (toSchwartzCLM h0) ∧
    LinearMap.ker (periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap =
      diffSubspaceClosure M I γ ∧
    LinearMap.ker
        (periodizeCLM (M := M) (I := ({0} : Set ℝ)) (γ := γ) (Set.mem_singleton 0)).toLinearMap =
      diffSubspaceClosureSchwartz M γ ∧
    diffSubspaceClosure M I γ =
      (diffSubspaceClosureSchwartz M γ).comap (toSchwartzCLM h0).toLinearMap ∧
    (∀ χ : PontryaginDual M.normOne,
      LinearMap.ker (isotypicPeriodizeCLM (M := M) (I := I) (γ := γ) χ h0).toLinearMap =
        (LinearMap.range
          (isotypicDiffOpCLM (M := M) (I := I) χ γ).toLinearMap).topologicalClosure ∧
      (diffSubspaceClosure M I γ).map (isotypicProjCLM χ).toLinearMap =
        diffSubspaceClosure M I γ ⊓ isotypicSubmodule M I χ ∧
      (diffSubspaceClosureSchwartz M γ).map (isotypicProjCLM χ).toLinearMap =
        diffSubspaceClosureSchwartz M γ ⊓ isotypicSubmodule M ({0} : Set ℝ) χ) := by
  have : Fact (0 < M.logPeriod γ) := ⟨M.logPeriod_pos γ hγ⟩
  exact ⟨existsUnique_periodizeCLM_factoring_entire h0,
    surjective_periodizeCLM h0,
    isOpenMap_periodizeCLM h0,
    periodizeCLM_eq_schwartz_comp_toSchwartzCLM h0,
    ker_periodizeCLM_eq_diffSubspaceClosure h0,
    ker_periodizeCLM_schwartz_eq_diffSubspaceClosure,
    diffSubspaceClosure_eq_comap_schwartz h0,
    fun χ ↦ ⟨ker_isotypicPeriodizeCLM_eq_topologicalClosure_range χ h0,
      map_isotypicProjCLM_diffSubspaceClosure χ h0,
      map_isotypicProjCLM_diffSubspaceClosureSchwartz χ⟩⟩

end MainTheorems

end ModulatedExpSchwartz

/-! ### 6. Concrete instantiations -/

section IntendedDomainWitnesses

/-- Explicit instantiation on $G = \mathbb{R}_{>0}$ (`ModulatedLCA.ofReal`) with $\gamma = e$
($|\gamma| = e > 1$) and $I = (-1, 1)$: there exists an explicit compactly supported smooth
function $\phi \in \mathcal{S}_I(\mathbb{R}_{>0})$ with $\Phi_\gamma(\phi) \neq 0$ and
$0 \neq P_\gamma(\phi) \in \ker(\Phi_\gamma) = V_{I,\gamma}$. -/
theorem nonvacuity_ofReal :
    let M := ModulatedLCA.ofReal
    let γ : ℝ≥0ˣ := Units.mk0 ⟨Real.exp 1, (Real.exp_pos 1).le⟩ (by
      intro h
      have h' : Real.exp 1 = 0 := congrArg NNReal.toReal h
      exact (Real.exp_pos 1).ne' h')
    have hγ : 1 < M.normVal γ := by
      change 1 < Real.exp 1
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    let _ : Fact (0 < M.logPeriod γ) := ⟨M.logPeriod_pos γ hγ⟩
    let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
    have h0 : (0 : ℝ) ∈ I := by simp [I]
    ∃ φ : ModulatedExpSchwartz M I,
      ModulatedExpSchwartz.periodizeCLM (γ := γ) h0 φ ≠ 0 ∧
      ModulatedExpSchwartz.diffOpCLM γ φ ≠ 0 ∧
      ModulatedExpSchwartz.diffOpCLM γ φ ∈ ModulatedExpSchwartz.diffSubspaceClosure M I γ := by
  intro M γ hγ
  have : Fact (0 < M.logPeriod γ) := ⟨M.logPeriod_pos γ hγ⟩
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have h0 : (0 : ℝ) ∈ I := by simp [I]
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb0_val : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hlogγ : M.logPeriod γ = 1 := by
    rw [ModulatedLCA.logPeriod_def]
    change Real.log (Real.exp 1) = 1
    exact Real.log_exp 1
  have hF_supp : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  let H1 : TorusPeriodicSmooth 0 (M.charTwist Fin.elim0 γ) (M.logPeriod γ) :=
    { toFun := fun _ ↦ 1
      smooth' := contDiff_const
      torusPeriodic' := fun _ _ _ ↦ rfl
      shiftPeriodic' := fun _ _ ↦ rfl }
  let F : TorusExpSchwartz 0 I :=
    TorusExpSchwartz.mulWindowCLM b.contDiff hF_supp H1
  let φ : ModulatedExpSchwartz M I :=
    ModulatedExpSchwartz.stageCLM M I ⟨0, Fin.elim0⟩ F
  have hφ_val : ∀ g : ℝ≥0ˣ, φ g = (b (M.logNorm g) : ℂ) := fun g ↦ by
    change (b (M.logNorm g) : ℂ) * (1 : ℂ) = (b (M.logNorm g) : ℂ)
    ring
  have hper_one : ModulatedExpSchwartz.periodizeCLM (γ := γ) h0 φ (QuotientGroup.mk 1) = 1 := by
    rw [ModulatedExpSchwartz.periodizeCLM_mk]
    have hterm : ∀ k : ℤ, φ (1 * γ ^ k) = if k = 0 then (1 : ℂ) else 0 := fun k ↦ by
      rw [one_mul, hφ_val, M.logNorm_zpow, ← M.logPeriod_def, hlogγ, mul_one]
      split_ifs with hk
      · subst hk; simp [hb0_val]
      · have hge : (1 : ℝ) ≤ |(k : ℝ)| := by
          have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
          exact_mod_cast hk1
        have hb0 : b (k : ℝ) = 0 := b.zero_of_le_dist (by
          rw [dist_zero_right, Real.norm_eq_abs]; dsimp only [b]; linarith)
        simp [hb0]
    have htsum : (∑' k : ℤ, φ (1 * γ ^ k)) = ∑' k : ℤ, if k = 0 then (1 : ℂ) else 0 := by
      congr 1 with k; exact hterm k
    rw [htsum, tsum_ite_eq]
  have hdiff_one : ModulatedExpSchwartz.diffOpCLM γ φ 1 = 1 := by
    rw [ModulatedExpSchwartz.diffOpCLM_apply, one_mul, hφ_val, hφ_val, M.logNorm_one]
    have hlogγ' : M.logNorm γ = 1 := by
      change Real.log (Real.exp 1) = 1
      exact Real.log_exp 1
    rw [hlogγ', hb0_val]
    have hb1 : b 1 = 0 := b.zero_of_le_dist (by simp [b]; norm_num)
    simp [hb1]
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro hzero
    have h := congrArg (fun u : ModulatedPeriodicSmooth M γ ↦ u (QuotientGroup.mk 1)) hzero
    rw [hper_one, ModulatedPeriodicSmooth.zero_apply] at h
    exact one_ne_zero h
  · intro hzero
    have h := congrArg (fun u : ModulatedExpSchwartz M I ↦ u 1) hzero
    rw [hdiff_one, ModulatedExpSchwartz.zero_apply] at h
    exact one_ne_zero h
  · exact Submodule.le_topologicalClosure _ ⟨φ, rfl⟩

/-- Explicit instantiation on the twisted compact-times-line group
$G = \mathbb{S}^1 \times \mathbb{R}_{>0}$ (`ModulatedLCA.ofCompactProd Circle`) with
$\gamma = (-1, e)$ (nontrivial twist $\pi_1(\gamma) = -1 \neq 1$), nontrivial character
$\chi = \mathrm{id} \in \widehat{\mathbb{S}^1}$, and $I = (-1, 1)$: there exists a nonzero
$\chi$-isotypic function $\phi_\chi \in \mathcal{S}_I(G)_\chi$ with
$\Pi_\chi(\phi_\chi) = \phi_\chi \neq 0$, $\Pi_1(\phi_\chi) = 0$,
$\Phi_\gamma(\phi_\chi) \neq 0$, and
$0 \neq P_\gamma(\phi_\chi) \in \ker(\Phi_\gamma) \cap \mathcal{S}_I(G)_\chi$. -/
theorem nonvacuity_twistedCylinder :
    let M := ModulatedLCA.ofCompactProd Circle
    let γ : Circle × ℝ≥0ˣ :=
      ((-1 : Circle), Units.mk0 ⟨Real.exp 1, (Real.exp_pos 1).le⟩ (by
        intro h
        have h' : Real.exp 1 = 0 := congrArg NNReal.toReal h
        exact (Real.exp_pos 1).ne' h'))
    have hγ : 1 < M.normVal γ := by
      change 1 < Real.exp 1
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    let _ : Fact (0 < M.logPeriod γ) := ⟨M.logPeriod_pos γ hγ⟩
    let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
    have h0 : (0 : ℝ) ∈ I := by simp [I]
    let χ : PontryaginDual M.normOne :=
      { toMonoidHom := (MonoidHom.fst Circle ℝ≥0ˣ).comp M.normOne.subtype
        continuous_toFun := continuous_fst.comp continuous_subtype_val }
    ∃ φ : ModulatedExpSchwartz M I,
      χ ≠ 1 ∧
      M.projNormOne γ ≠ 1 ∧
      ModulatedExpSchwartz.isotypicProjCLM χ φ = φ ∧
      ModulatedExpSchwartz.isotypicProjCLM 1 φ = 0 ∧
      ModulatedExpSchwartz.periodizeCLM (γ := γ) h0 φ ≠ 0 ∧
      ModulatedExpSchwartz.diffOpCLM γ φ ≠ 0 ∧
      ModulatedExpSchwartz.diffOpCLM γ φ ∈
        ModulatedExpSchwartz.diffSubspaceClosure M I γ ⊓
          ModulatedExpSchwartz.isotypicSubmodule M I χ := by
  intro M γ hγ
  have : Fact (0 < M.logPeriod γ) := ⟨M.logPeriod_pos γ hγ⟩
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have h0 : (0 : ℝ) ∈ I := by simp [I]
  let χ : PontryaginDual M.normOne :=
    { toMonoidHom := (MonoidHom.fst Circle ℝ≥0ˣ).comp M.normOne.subtype
      continuous_toFun := continuous_fst.comp continuous_subtype_val }
  have hχ_ne : χ ≠ 1 := by
    intro h1
    let u : M.normOne := ⟨((-1 : Circle), (1 : ℝ≥0ˣ)), rfl⟩
    have hv := congrArg (fun f : PontryaginDual M.normOne ↦ (f u : Circle)) h1
    change (-1 : Circle) = (1 : Circle) at hv
    have hv' := congrArg (fun z : Circle ↦ (z : ℂ)) hv
    simp only [Circle.coe_neg, Circle.coe_one] at hv'
    norm_num at hv'
  have hproj_fst : ∀ g : Circle × ℝ≥0ˣ, ((M.projNormOne g : Circle × ℝ≥0ˣ).1) = g.1 := fun g ↦ by
    change g.1 * ((1 : Circle)⁻¹) = g.1
    simp
  have htwist_ne : M.projNormOne γ ≠ 1 := by
    intro h1
    have hv := congrArg (fun u : M.normOne ↦ ((u : Circle × ℝ≥0ˣ).1 : ℂ)) h1
    rw [hproj_fst γ] at hv
    change ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) at hv
    simp only [Circle.coe_neg, Circle.coe_one] at hv
    norm_num at hv
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb0_val : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hlogγ : M.logPeriod γ = 1 := by
    rw [ModulatedLCA.logPeriod_def]
    change Real.log (Real.exp 1) = 1
    exact Real.log_exp 1
  let exp1 : (Fin 1 → ℝ) × ℝ → ℂ :=
    fun p ↦ Complex.exp ((2 * Real.pi * p.1 0 : ℝ) * Complex.I)
  have hexp1_smooth : ContDiff ℝ ∞ exp1 := by
    have hcoord0 : ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 (0 : Fin 1)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)).contDiff
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hcoord0)).mul contDiff_const)
  have hexp1_per : ∀ (x : Fin 1 → ℝ) (m : Fin 1 → ℤ) (t : ℝ),
      exp1 (x + fun i ↦ (m i : ℝ), t) = exp1 (x, t) := fun x m t ↦ by
    dsimp only [exp1]
    rw [Pi.add_apply, mul_add]
    push_cast
    rw [add_mul, Complex.exp_add]
    have h1 : Complex.exp ((2 * Real.pi : ℂ) * (m 0 : ℂ) * Complex.I) = 1 := by
      have heq : (2 * Real.pi : ℂ) * (m 0 : ℂ) * Complex.I =
          (m 0 : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I (m 0)
    rw [h1, mul_one]
  let ρ : CharTuple M := ⟨1, fun _ ↦ χ⟩
  let Fχ : TorusExpSchwartz 1 I :=
    { toFun := fun p ↦ exp1 p * (b p.2 : ℂ)
      smooth' := hexp1_smooth.mul ((Complex.ofRealCLM.contDiff.comp b.contDiff).comp contDiff_snd)
      torusPeriodic' := fun x m t ↦ by rw [hexp1_per x m t]
      decay' := fun σ k n ↦ by
        let K : Set ((Fin 1 → ℝ) × ℝ) :=
          (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (-1 : ℝ) 1
        have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
        have hsmooth : ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × ℝ ↦ exp1 p * (b p.2 : ℂ)) :=
          hexp1_smooth.mul ((Complex.ofRealCLM.contDiff.comp b.contDiff).comp contDiff_snd)
        have hcont : Continuous (fun p : (Fin 1 → ℝ) × ℝ ↦
            Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖iteratedFDeriv ℝ n (fun q : (Fin 1 → ℝ) × ℝ ↦ exp1 q * (b q.2 : ℂ)) p‖) := by
          have h1 : Continuous (fun p : (Fin 1 → ℝ) × ℝ ↦ Real.exp ((σ : ℝ) * p.2)) :=
            Real.continuous_exp.comp (continuous_const.mul continuous_snd)
          have h2 : Continuous (fun p : (Fin 1 → ℝ) × ℝ ↦ (1 + |p.2|) ^ k) :=
            (continuous_const.add continuous_snd.abs).pow k
          have h3 := (hsmooth.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).norm
          exact (h1.mul h2).mul h3
        obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
        refine ⟨max C 0, fun ⟨x, t⟩ ↦ ?_⟩
        by_cases ht : |t| ≤ 1
        · let m : Fin 1 → ℤ := fun i ↦ -⌊x i⌋
          let x' : Fin 1 → ℝ := x + fun i ↦ (m i : ℝ)
          have hmem : (x', t) ∈ K := by
            refine ⟨fun i _ ↦ ?_, abs_le.mp ht⟩
            change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1
            push_cast
            exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
          have hshift :
              iteratedFDeriv ℝ n (fun q : (Fin 1 → ℝ) × ℝ ↦ exp1 q * (b q.2 : ℂ)) (x', t) =
                iteratedFDeriv ℝ n (fun q : (Fin 1 → ℝ) × ℝ ↦ exp1 q * (b q.2 : ℂ)) (x, t) := by
            have heq : (fun q : (Fin 1 → ℝ) × ℝ ↦
                exp1 (q + (fun i ↦ (m i : ℝ), 0)) * (b (q + (fun i ↦ (m i : ℝ), 0)).2 : ℂ)) =
                fun q ↦ exp1 q * (b q.2 : ℂ) := by
              ext ⟨y, s⟩
              change exp1 (y + fun i ↦ (m i : ℝ), s + 0) * (b (s + 0) : ℂ) =
                exp1 (y, s) * (b s : ℂ)
              rw [add_zero, hexp1_per y m s]
            have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
              (f := fun q : (Fin 1 → ℝ) × ℝ ↦ exp1 q * (b q.2 : ℂ))
              n (fun i ↦ (m i : ℝ), (0 : ℝ)) (x, t)
            rw [heq] at h
            simpa [x'] using h.symm
          have hbd := hC (x', t) hmem
          rw [Real.norm_of_nonneg (by positivity), hshift] at hbd
          exact hbd.trans (le_max_left C 0)
        · have hzero_nhds :
              Filter.EventuallyEq (𝓝 (x, t))
                (fun q : (Fin 1 → ℝ) × ℝ ↦ exp1 q * (b q.2 : ℂ)) 0 := by
            have hopen : IsOpen {q : (Fin 1 → ℝ) × ℝ | (1 / 2 : ℝ) < |q.2|} :=
              isOpen_lt continuous_const continuous_snd.abs
            have hmem : (x, t) ∈ {q : (Fin 1 → ℝ) × ℝ | (1 / 2 : ℝ) < |q.2|} := by
              change (1 / 2 : ℝ) < |t|; linarith [not_le.mp ht]
            refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun ⟨y, s⟩ hs ↦ ?_
            have hbs : b s = 0 := b.zero_of_le_dist (by
              rw [dist_zero_right, Real.norm_eq_abs]; dsimp only [b]; exact le_of_lt hs)
            simp [hbs]
          have hderiv0 : iteratedFDeriv ℝ n
              (fun q : (Fin 1 → ℝ) × ℝ ↦ exp1 q * (b q.2 : ℂ)) (x, t) = 0 := by
            rw [(hzero_nhds.iteratedFDeriv ℝ n).self_of_nhds]
            simp
          rw [hderiv0, norm_zero, mul_zero]
          exact le_max_right C 0 }
  let φ : ModulatedExpSchwartz M I := ModulatedExpSchwartz.stageCLM M I ρ Fχ
  have hφ_val : ∀ g : Circle × ℝ≥0ˣ, φ g = ((g.1 : Circle) : ℂ) * (b (M.logNorm g) : ℂ) :=
    fun g ↦ by
      change exp1 (M.charCoords (fun _ : Fin 1 ↦ χ) g) * (b (M.logNorm g) : ℂ) = _
      congr 1
      change Complex.exp ((2 * Real.pi * circleLift (χ (M.projNormOne g)) : ℝ) * Complex.I) =
        ((g.1 : Circle) : ℂ)
      rw [complexExp_two_pi_mul_circleLift]
      exact congrArg (fun z : Circle ↦ (z : ℂ)) (hproj_fst g)
  have hφ_iso : φ ∈ ModulatedExpSchwartz.isotypicSubmodule M I χ := by
    rw [ModulatedExpSchwartz.mem_isotypicSubmodule_iff]
    intro u g
    rw [hφ_val, hφ_val, M.logNorm_mul, M.logNorm_coe, zero_add]
    change (((u : Circle × ℝ≥0ˣ).1 * g.1 : Circle) : ℂ) * (b (M.logNorm g) : ℂ) =
      (((u : Circle × ℝ≥0ˣ).1 : Circle) : ℂ) * (((g.1 : Circle) : ℂ) * (b (M.logNorm g) : ℂ))
    rw [Circle.coe_mul, mul_assoc]
  have hproj_self : ModulatedExpSchwartz.isotypicProjCLM χ φ = φ :=
    ModulatedExpSchwartz.isotypicProjCLM_eq_self_of_mem hφ_iso
  have hproj_one : ModulatedExpSchwartz.isotypicProjCLM 1 φ = 0 := by
    rw [← hproj_self]
    exact ModulatedExpSchwartz.isotypicProjCLM_comp_of_ne hχ_ne.symm φ
  have hper_one : ModulatedExpSchwartz.periodizeCLM (γ := γ) h0 φ (QuotientGroup.mk 1) = 1 := by
    rw [ModulatedExpSchwartz.periodizeCLM_mk]
    have hterm : ∀ k : ℤ, φ (1 * γ ^ k) = if k = 0 then (1 : ℂ) else 0 := fun k ↦ by
      rw [one_mul, hφ_val, M.logNorm_zpow, ← M.logPeriod_def, hlogγ, mul_one]
      split_ifs with hk
      · subst hk; simp [hb0_val]
      · have hge : (1 : ℝ) ≤ |(k : ℝ)| := by
          have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
          exact_mod_cast hk1
        have hb0 : b (k : ℝ) = 0 := b.zero_of_le_dist (by
          rw [dist_zero_right, Real.norm_eq_abs]; dsimp only [b]; linarith)
        simp [hb0]
    have htsum : (∑' k : ℤ, φ (1 * γ ^ k)) = ∑' k : ℤ, if k = 0 then (1 : ℂ) else 0 := by
      congr 1 with k; exact hterm k
    rw [htsum, tsum_ite_eq]
  have hdiff_one : ModulatedExpSchwartz.diffOpCLM γ φ 1 = 1 := by
    rw [ModulatedExpSchwartz.diffOpCLM_apply, one_mul, hφ_val, hφ_val, M.logNorm_one]
    have hlogγ' : M.logNorm γ = 1 := by
      change Real.log (Real.exp 1) = 1
      exact Real.log_exp 1
    rw [hlogγ', hb0_val]
    have hb1 : b 1 = 0 := b.zero_of_le_dist (by simp [b]; norm_num)
    simp [hb1]
  have hdiff_iso : ModulatedExpSchwartz.diffOpCLM γ φ ∈
      ModulatedExpSchwartz.isotypicSubmodule M I χ := by
    rw [ModulatedExpSchwartz.mem_isotypicSubmodule_iff_isotypicProjCLM_eq,
      ← ModulatedExpSchwartz.diffOpCLM_isotypicProjCLM, hproj_self]
  refine ⟨φ, hχ_ne, htwist_ne, hproj_self, hproj_one, ?_, ?_,
    ⟨Submodule.le_topologicalClosure _ ⟨φ, rfl⟩, hdiff_iso⟩⟩
  · intro hzero
    have h := congrArg (fun u : ModulatedPeriodicSmooth M γ ↦ u (QuotientGroup.mk 1)) hzero
    rw [hper_one, ModulatedPeriodicSmooth.zero_apply] at h
    exact one_ne_zero h
  · intro hzero
    have h := congrArg (fun u : ModulatedExpSchwartz M I ↦ u 1) hzero
    rw [hdiff_one, ModulatedExpSchwartz.zero_apply] at h
    exact one_ne_zero h

/-- Direct specialization of monogenic periodization to the idele class group
$C_K = \mathbb{I}_K / K^\times$ of any number field $K$, using `ModulatedLCA.ofNumberField`. -/
theorem monogenicPeriodization_ofNumberField (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K)
    (γ : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)
    (hγ : 1 < (ModulatedLCA.ofNumberField K w).normVal γ)
    (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) :
    let M := ModulatedLCA.ofNumberField K w
    let _ : Fact (0 < M.logPeriod γ) := ⟨M.logPeriod_pos γ hγ⟩
    Function.Surjective (ModulatedExpSchwartz.periodizeCLM (M := M) (I := I) (γ := γ) h0) ∧
    IsOpenMap (ModulatedExpSchwartz.periodizeCLM (M := M) (I := I) (γ := γ) h0) ∧
    LinearMap.ker (ModulatedExpSchwartz.periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap =
      ModulatedExpSchwartz.diffSubspaceClosure M I γ ∧
    LinearMap.ker
        (ModulatedExpSchwartz.periodizeCLM (M := M) (I := ({0} : Set ℝ)) (γ := γ)
          (Set.mem_singleton 0)).toLinearMap =
      ModulatedExpSchwartz.diffSubspaceClosureSchwartz M γ := by
  let M := ModulatedLCA.ofNumberField K w
  have : Fact (0 < M.logPeriod γ) := ⟨M.logPeriod_pos γ hγ⟩
  exact ⟨ModulatedExpSchwartz.surjective_periodizeCLM h0,
    ModulatedExpSchwartz.isOpenMap_periodizeCLM h0,
    ModulatedExpSchwartz.ker_periodizeCLM_eq_diffSubspaceClosure h0,
    ModulatedExpSchwartz.ker_periodizeCLM_schwartz_eq_diffSubspaceClosure⟩

/-- Unconditional concrete non-vacuity witness on the rational idele class group
$C_{\mathbb{Q}} = \mathbb{I}_{\mathbb{Q}} / \mathbb{Q}^\times$, using the norm-section element
$\gamma = \tau(2)$ with $|\gamma|_{C_{\mathbb{Q}}} = 2 > 1$ and $I = (-1, 1)$. -/
theorem nonvacuity_ideleClassGroup_rat (w : NumberField.InfinitePlace ℚ) :
    let M := ModulatedLCA.ofNumberField ℚ w
    let γ : NumberField.IdeleClassGroup (NumberField.RingOfIntegers ℚ) ℚ :=
      TauCeti.GlobalNumberFields.ideleClassNormSection ℚ w (Units.mk0 2 two_ne_zero)
    have hγ : 1 < M.normVal γ := by
      change (1 : ℝ) < ((TauCeti.GlobalNumberFields.ideleClassNorm
        (TauCeti.GlobalNumberFields.ideleClassNormSection ℚ w (Units.mk0 2 two_ne_zero)) :
          ℝ≥0) : ℝ)
      rw [TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection]
      norm_num
    let _ : Fact (0 < M.logPeriod γ) := ⟨M.logPeriod_pos γ hγ⟩
    let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
    have h0 : (0 : ℝ) ∈ I := by simp [I]
    Function.Surjective (ModulatedExpSchwartz.periodizeCLM (M := M) (I := I) (γ := γ) h0) ∧
    IsOpenMap (ModulatedExpSchwartz.periodizeCLM (M := M) (I := I) (γ := γ) h0) ∧
    LinearMap.ker (ModulatedExpSchwartz.periodizeCLM (M := M) (I := I) (γ := γ) h0).toLinearMap =
      ModulatedExpSchwartz.diffSubspaceClosure M I γ ∧
    LinearMap.ker
        (ModulatedExpSchwartz.periodizeCLM (M := M) (I := ({0} : Set ℝ)) (γ := γ)
          (Set.mem_singleton 0)).toLinearMap =
      ModulatedExpSchwartz.diffSubspaceClosureSchwartz M γ := by
  intro M γ hγ
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by simp
  exact monogenicPeriodization_ofNumberField ℚ w γ hγ (Set.Ioo (-1 : ℝ) 1) h0

end IntendedDomainWitnesses

end PeriodicSchauder
