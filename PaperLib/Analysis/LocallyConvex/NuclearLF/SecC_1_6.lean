/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.DualIsomorphism
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.InductiveLimit
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.SeminormExtension
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.StrictInductive
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.Witnesses

/-!
# Duality and Inductive Limits

This module collects and assembles the duality theory for countable locally convex inductive limits
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

- **Canonical countable inductive limits & dual projective limits**
  (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.InductiveLimit`):
  the locally convex inductive limit `LocallyConvex.CountableInductiveLimit T` equipped with
  `TauCeti.finalLocallyConvexTopology`, its universal mapping property, and the weak-dual and
  strong-dual projective limits `LocallyConvex.weakDualProjectiveLimit T` and
  `LocallyConvex.strongDualProjectiveLimit T`.
- **Seminorm extension**
  (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.SeminormExtension`):
  exact continuous seminorm extension from topological subspaces of locally convex spaces,
  including point separation outside a closed subspace.
- **Strict countable inductive limits — Schaefer Ch. II, 6.4 & 6.5**
  (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.StrictInductive`):
  for a strict countable inductive limit (every step a topological embedding), every canonical
  stage map is a topological embedding and Hausdorffness of the stages passes to the limit; when
  steps are closed embeddings (in particular, when the stages are complete and Hausdorff), every
  canonical stage map is a closed embedding and every von Neumann bounded subset lies as a bounded
  subset inside a single stage.
- **Weak- and strong-dual topological isomorphisms & Bosch–Kučera–McKennon characterization**
  (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.DualIsomorphism`):
  the natural precomposition map $q : E' \to \varprojlim_n E_n'$ is always a linear topological
  isomorphism for the weak topologies $\sigma(E', E)$ and $\varprojlim \sigma(E_n', E_n)$; it is a
  linear topological isomorphism for the strong topologies $\beta(E', E)$ and
  $\varprojlim \beta(E_n', E_n)$ whenever the limit is regular (in particular, for every
  closed-step or complete-stage strict inductive limit), and in fact **if and only if** every
  bounded subset of $E$ lies in the closure of the image of a bounded subset of some stage $E_m$.
- **Concrete non-vacuity and sharpness witnesses**
  (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.Witnesses`):
  the finite-support strict LF-space $\varinjlim_n \mathbb{C}^n$ (complete Hilbert stages, closed
  embeddings) and the non-regular, closure-regular strict inductive limit
  $\bigcup_m (\mathbb{C}^{(\mathbb{N})} + \mathrm{span}\{v_0, \dots, v_{m-1}\}) \subset
  \ell^2(\mathbb{N}, \mathbb{C})$, separating closure-regularity from bounded regularity and
  illustrating sharpness of the closed-step hypothesis.

## Main assembled declarations

- `LocallyConvex.CountableInductiveLimit.weakDualEquiv`
- `LocallyConvex.CountableInductiveLimit.strongDualEquivOfClosureRegular`
- `LocallyConvex.CountableInductiveLimit.strongDualEquivOfRegular`
- `LocallyConvex.CountableInductiveLimit.strongDualEquivOfClosedStrict`
- `LocallyConvex.CountableInductiveLimit.strongDualEquivOfCompleteStrict`
- `LocallyConvex.CountableInductiveLimit.isHomeomorph_strongDualPrecomp_iff_closureRegular`
- `LocallyConvex.strongDualEquivOfClosedStrictInductive`
- `LocallyConvex.strongDualEquivOfCompleteStrictInductive`
- `LocallyConvex.weakDualEquivOfDirected`
- `LocallyConvex.strongDualEquivOfDirectedRegular`
- `LocallyConvex.strongDualEquivOfDirectedClosedStrict`
- `LocallyConvex.isHomeomorph_strongDualPrecomp_of_directed_iff_closureRegular`
-/

noncomputable section

open Bornology ContinuousLinearMap Function Set TopologicalSpace Topology

namespace LocallyConvex

/-! ### Main duality theorems on the canonical `CountableInductiveLimit` -/

namespace CountableInductiveLimit

section CanonicalDualIso

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}

/-- **Weak-dual isomorphism for `CountableInductiveLimit T`**: if every step map
`T n : E n →L[𝕜] E (n + 1)` is injective, then precomposition with the canonical inclusions
`CountableInductiveLimit.of T n` is a linear topological isomorphism
`WeakDual 𝕜 (CountableInductiveLimit T) ≃L[𝕜] weakDualProjectiveLimit T`. -/
@[expose] public def weakDualEquiv (hT : ∀ n, Injective (T n)) :
    WeakDual 𝕜 (CountableInductiveLimit T) ≃L[𝕜] weakDualProjectiveLimit T :=
  LocallyConvex.weakDualEquiv (of_comp_T T) (of_injective hT) (exists_of T)
    (fun ψ hψ ↦ (continuous_iff_continuous_comp T ψ).2 hψ)

/-- Coordinate evaluation of `CountableInductiveLimit.weakDualEquiv`. -/
@[simp, grind =]
public theorem weakDualEquiv_apply (hT : ∀ n, Injective (T n))
    (φ : WeakDual 𝕜 (CountableInductiveLimit T)) (n : ℕ) (x : E n) :
    (weakDualEquiv hT φ : ∀ k, WeakDual 𝕜 (E k)) n x = φ (of T n x) := rfl

/-- Evaluation of `(CountableInductiveLimit.weakDualEquiv hT).symm` on canonical stage elements. -/
@[simp, grind =]
public theorem weakDualEquiv_symm_apply_apply (hT : ∀ n, Injective (T n))
    (f : weakDualProjectiveLimit T) {n : ℕ} (x : E n) :
    (weakDualEquiv hT).symm f (of T n x) = (f : ∀ k, WeakDual 𝕜 (E k)) n x :=
  LocallyConvex.weakDualEquiv_symm_apply_apply _ _ _ _ f x

/-- **Strong-dual isomorphism for closure-regular `CountableInductiveLimit T`**: if every step
`T n` is injective and every von Neumann bounded subset `B ⊆ CountableInductiveLimit T` is
contained in `closure (of T m '' B_m)` for some stage `m` and bounded `B_m ⊆ E m`, then
precomposition is a linear topological isomorphism
`StrongDual 𝕜 (CountableInductiveLimit T) ≃L[𝕜] strongDualProjectiveLimit T`. -/
@[expose] public def strongDualEquivOfClosureRegular (hT : ∀ n, Injective (T n))
    (hreg : ∀ B : Set (CountableInductiveLimit T), IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m),
        IsVonNBounded 𝕜 B_m ∧ B ⊆ closure (of T m '' B_m)) :
    StrongDual 𝕜 (CountableInductiveLimit T) ≃L[𝕜] strongDualProjectiveLimit T :=
  LocallyConvex.strongDualEquivOfClosureRegular (of_comp_T T) (of_injective hT) (exists_of T)
    (fun ψ hψ ↦ (continuous_iff_continuous_comp T ψ).2 hψ) hreg

/-- Coordinate evaluation of `CountableInductiveLimit.strongDualEquivOfClosureRegular`. -/
@[simp, grind =]
public theorem strongDualEquivOfClosureRegular_apply (hT : ∀ n, Injective (T n))
    (hreg : ∀ B : Set (CountableInductiveLimit T), IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m),
        IsVonNBounded 𝕜 B_m ∧ B ⊆ closure (of T m '' B_m))
    (φ : StrongDual 𝕜 (CountableInductiveLimit T)) (n : ℕ) :
    (strongDualEquivOfClosureRegular hT hreg φ : ∀ k, StrongDual 𝕜 (E k)) n =
      φ.comp (of T n) := rfl

/-- **Strong-dual isomorphism for regular `CountableInductiveLimit T`**: if every step `T n` is
injective and every von Neumann bounded subset `B ⊆ CountableInductiveLimit T` is contained in
`of T m '' B_m` for some stage `m` and bounded `B_m ⊆ E m`, then precomposition is a linear
topological isomorphism
`StrongDual 𝕜 (CountableInductiveLimit T) ≃L[𝕜] strongDualProjectiveLimit T`. -/
@[expose] public def strongDualEquivOfRegular (hT : ∀ n, Injective (T n))
    (hreg : ∀ B : Set (CountableInductiveLimit T), IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m),
        IsVonNBounded 𝕜 B_m ∧ B ⊆ of T m '' B_m) :
    StrongDual 𝕜 (CountableInductiveLimit T) ≃L[𝕜] strongDualProjectiveLimit T :=
  LocallyConvex.strongDualEquivOfRegular (of_comp_T T) (of_injective hT) (exists_of T)
    (fun ψ hψ ↦ (continuous_iff_continuous_comp T ψ).2 hψ) hreg

/-- Coordinate evaluation of `CountableInductiveLimit.strongDualEquivOfRegular`. -/
@[simp, grind =]
public theorem strongDualEquivOfRegular_apply (hT : ∀ n, Injective (T n))
    (hreg : ∀ B : Set (CountableInductiveLimit T), IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m),
        IsVonNBounded 𝕜 B_m ∧ B ⊆ of T m '' B_m)
    (φ : StrongDual 𝕜 (CountableInductiveLimit T)) (n : ℕ) :
    (strongDualEquivOfRegular hT hreg φ : ∀ k, StrongDual 𝕜 (E k)) n =
      φ.comp (of T n) := rfl

/-- **Bosch–Kučera–McKennon criterion on `CountableInductiveLimit T`**: when every stage `E n` is
a locally convex space with continuous `𝕜`-scalar multiplication and every step `T n` is injective,
the strong-dual precomposition map is a homeomorphism (hence a linear topological isomorphism)
**if and only if** every von Neumann bounded subset of `CountableInductiveLimit T` lies in the
closure of the image of a von Neumann bounded subset of some stage `E m`. -/
public theorem isHomeomorph_strongDualPrecomp_iff_closureRegular
    [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
    (hT : ∀ n, Injective (T n)) :
    IsHomeomorph (strongDualProjectiveLimit.precomp (of T) (of_comp_T T)) ↔
      ∀ B : Set (CountableInductiveLimit T), IsVonNBounded 𝕜 B →
        ∃ m : ℕ, ∃ B_m : Set (E m),
          IsVonNBounded 𝕜 B_m ∧ B ⊆ closure (of T m '' B_m) :=
  LocallyConvex.isHomeomorph_strongDualPrecomp_iff_closureRegular (of_comp_T T) (of_injective hT)
    (exists_of T) (fun ψ hψ ↦ (continuous_iff_continuous_comp T ψ).2 hψ)

end CanonicalDualIso

end CountableInductiveLimit

/-! ### Strong-dual isomorphisms for strict inductive limits (Schaefer Ch. II, 6.5) -/

section StrictStrongDualIso

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, IsTopologicalAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}

/-- **Strong-dual isomorphism for closed-step strict inductive limits**: if every step `T n` is a
closed embedding between locally convex spaces and `(L, ι)` carries the final locally convex
topology, then precomposition is a linear topological isomorphism
`StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit T`. -/
@[expose] public def strongDualEquivOfClosedStrictInductive {L : Type*} [AddCommGroup L]
    [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L]
    (hT : ∀ n, IsClosedEmbedding (T n)) (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) :
    StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit T :=
  strongDualEquivOfRegular hι hinj hcover
    (fun ψ hψ ↦ by
      have hcont : @Continuous L 𝕜
          (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _ ψ :=
        (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
          (fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) ψ).2 hψ
      rwa [← htL] at hcont)
    fun B hB ↦ by
      obtain ⟨m, B_m, hBm, rfl⟩ :=
        exists_stage_isVonNBounded_of_closedStrictInductive hT ι hι hinj hcover htL hB
      exact ⟨m, B_m, hBm, Subset.rfl⟩

/-- **Strong-dual isomorphism for closed-step strict `CountableInductiveLimit T`**: if every step
`T n` is a closed embedding between locally convex spaces, then precomposition is a linear
topological isomorphism
`StrongDual 𝕜 (CountableInductiveLimit T) ≃L[𝕜] strongDualProjectiveLimit T`. -/
@[expose] public def CountableInductiveLimit.strongDualEquivOfClosedStrict
    (hT : ∀ n, IsClosedEmbedding (T n)) :
    StrongDual 𝕜 (CountableInductiveLimit T) ≃L[𝕜] strongDualProjectiveLimit T :=
  strongDualEquivOfClosedStrictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl

/-- Coordinate evaluation of `CountableInductiveLimit.strongDualEquivOfClosedStrict`. -/
@[simp, grind =]
public theorem CountableInductiveLimit.strongDualEquivOfClosedStrict_apply
    (hT : ∀ n, IsClosedEmbedding (T n)) (φ : StrongDual 𝕜 (CountableInductiveLimit T)) (n : ℕ) :
    (CountableInductiveLimit.strongDualEquivOfClosedStrict hT φ :
      ∀ k, StrongDual 𝕜 (E k)) n = φ.comp (of T n) := rfl

end StrictStrongDualIso

section CompleteStrictStrongDualIso

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [∀ n, IsUniformAddGroup (E n)]
  [∀ n, CompleteSpace (E n)] [∀ n, T2Space (E n)]
  [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}

/-- **Strong-dual isomorphism for strict inductive limits of complete Hausdorff spaces**: if every
stage `E n` is a complete Hausdorff locally convex space, every step `T n` is a topological
embedding, and `(L, ι)` carries the final locally convex topology, then precomposition is a linear
topological isomorphism `StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit T`. -/
@[expose] public def strongDualEquivOfCompleteStrictInductive {L : Type*} [AddCommGroup L]
    [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L]
    (hT : ∀ n, IsEmbedding (T n)) (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) :
    StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit T :=
  strongDualEquivOfClosedStrictInductive
    (fun n ↦ isClosedEmbedding_of_isEmbedding_of_completeSpace (T n) (hT n))
    ι hι hinj hcover htL

/-- **Strong-dual isomorphism for strict `CountableInductiveLimit T` with complete Hausdorff
stages**: if every stage `E n` is a complete Hausdorff locally convex space and every step `T n`
is a topological embedding, then precomposition is a linear topological isomorphism
`StrongDual 𝕜 (CountableInductiveLimit T) ≃L[𝕜] strongDualProjectiveLimit T`. -/
@[expose] public def CountableInductiveLimit.strongDualEquivOfCompleteStrict
    (hT : ∀ n, IsEmbedding (T n)) :
    StrongDual 𝕜 (CountableInductiveLimit T) ≃L[𝕜] strongDualProjectiveLimit T :=
  strongDualEquivOfCompleteStrictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl

/-- Coordinate evaluation of `CountableInductiveLimit.strongDualEquivOfCompleteStrict`. -/
@[simp, grind =]
public theorem CountableInductiveLimit.strongDualEquivOfCompleteStrict_apply
    (hT : ∀ n, IsEmbedding (T n)) (φ : StrongDual 𝕜 (CountableInductiveLimit T)) (n : ℕ) :
    (CountableInductiveLimit.strongDualEquivOfCompleteStrict hT φ :
      ∀ k, StrongDual 𝕜 (E k)) n = φ.comp (of T n) := rfl

end CompleteStrictStrongDualIso

/-! ### Directed-family `{j_{m,m'} : E_m →L[𝕜] E_{m'}}` API -/

section DirectedFamily

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]

/-- **Weak-dual isomorphism for a directed family** `{j m m' (h : m ≤ m') : E m →L[𝕜] E m'}`:
direct bridge from a functorial family `j` and a compatible cocone `(L, ι)` to
`LocallyConvex.weakDualEquiv`. -/
def weakDualEquivOfDirected (j : ∀ m n, m ≤ n → E m →L[𝕜] E n)
    {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ m n (hmn : m ≤ n), (ι n).comp (j m n hmn) = ι m)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) :
    WeakDual 𝕜 L ≃L[𝕜] weakDualProjectiveLimit (fun n ↦ j n (n + 1) (Nat.le_succ n)) :=
  weakDualEquiv (fun n ↦ hι n (n + 1) (Nat.le_succ n)) hinj hcover hfinal

/-- **Strong-dual isomorphism for a regular directed family** `{j m m' : E m →L[𝕜] E m'}`. -/
def strongDualEquivOfDirectedRegular (j : ∀ m n, m ≤ n → E m →L[𝕜] E n)
    {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ m n (hmn : m ≤ n), (ι n).comp (j m n hmn) = ι m)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    (hreg : ∀ B : Set L, IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ ι m '' B_m) :
    StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit (fun n ↦ j n (n + 1) (Nat.le_succ n)) :=
  strongDualEquivOfRegular (fun n ↦ hι n (n + 1) (Nat.le_succ n)) hinj hcover hfinal hreg

/-- **Strong-dual isomorphism for a closed-step strict directed family**
`{j m m' : E m →L[𝕜] E m'}`. -/
def strongDualEquivOfDirectedClosedStrict [∀ n, Module ℝ (E n)] [∀ n, IsScalarTower ℝ 𝕜 (E n)]
    [∀ n, IsTopologicalAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)]
    [∀ n, LocallyConvexSpace ℝ (E n)] (j : ∀ m n, m ≤ n → E m →L[𝕜] E n)
    (hj : ∀ m n (hmn : m ≤ n), IsClosedEmbedding (j m n hmn))
    {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    [tL : TopologicalSpace L] (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ m n (hmn : m ≤ n), (ι n).comp (j m n hmn) = ι m)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) :
    StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit (fun n ↦ j n (n + 1) (Nat.le_succ n)) :=
  strongDualEquivOfClosedStrictInductive (fun n ↦ hj n (n + 1) (Nat.le_succ n)) ι
    (fun n ↦ hι n (n + 1) (Nat.le_succ n)) hinj hcover htL

/-- **Bosch–Kučera–McKennon equivalence for a directed family** `{j m m' : E m →L[𝕜] E m'}`. -/
theorem isHomeomorph_strongDualPrecomp_of_directed_iff_closureRegular
    [∀ n, Module ℝ (E n)] [∀ n, IsScalarTower ℝ 𝕜 (E n)]
    [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
    (j : ∀ m n, m ≤ n → E m →L[𝕜] E n)
    {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L]
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ m n (hmn : m ≤ n), (ι n).comp (j m n hmn) = ι m)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) :
    IsHomeomorph (strongDualProjectiveLimit.precomp
        (T := fun n ↦ j n (n + 1) (Nat.le_succ n)) ι (fun n ↦ hι n (n + 1) (Nat.le_succ n))) ↔
      ∀ B : Set L, IsVonNBounded 𝕜 B →
        ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ closure (ι m '' B_m) :=
  isHomeomorph_strongDualPrecomp_iff_closureRegular (fun n ↦ hι n (n + 1) (Nat.le_succ n))
    hinj hcover hfinal

end DirectedFamily

end LocallyConvex
