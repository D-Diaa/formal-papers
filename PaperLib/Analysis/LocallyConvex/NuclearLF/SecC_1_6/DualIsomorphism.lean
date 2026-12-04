/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.InductiveLimit
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.SeminormExtension
public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.LocallyConvex.CompactInductiveLimit

/-!
# Weak and Strong Dual Isomorphisms for Countable Inductive Limits

This module establishes the duality theorems for countable locally convex inductive limits over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

1. **Weak-dual isomorphism (`LocallyConvex.weakDualEquiv`)**: for any countable inductive cocone
   $(L, \iota)$ with injective stage maps covering $L$ and universal continuity for linear
   functionals, precomposition gives a linear topological isomorphism
   $$(L', \sigma(L', L)) \;\simeq_L\; \varprojlim_{n \ge 0} (E_n', \sigma(E_n', E_n)).$$
2. **Strong-dual isomorphism under closure-regularity
   (`LocallyConvex.strongDualEquivOfClosureRegular`)**: if every von Neumann bounded subset
   $B \subseteq L$ is contained in $\overline{\iota_m(B_m)}^L$ for some $m \in \mathbb{N}$ and
   bounded $B_m \subseteq E_m$, then precomposition gives a linear topological isomorphism
   $$(L', \beta(L', L)) \;\simeq_L\; \varprojlim_{n \ge 0} (E_n', \beta(E_n', E_n)).$$
3. **Strong-dual isomorphism under regularity (`LocallyConvex.strongDualEquivOfRegular`)**:
   if every bounded $B \subseteq L$ satisfies $B \subseteq \iota_m(B_m)$ for some bounded
   $B_m \subseteq E_m$ (which then also holds for every $m' \ge m$), then precomposition gives a
   linear topological isomorphism for the strong dual topologies.
4. **Converse / Bosch–Kučera–McKennon characterization
   (`LocallyConvex.exists_subset_closure_image_of_isInducing_strongDualPrecomp`,
   `LocallyConvex.isHomeomorph_strongDualPrecomp_iff_closureRegular`)**: when $L$ and every stage
   $E_n$ are locally convex spaces with continuous $\mathbb{K}$-scalar multiplication, the strong
   dual precomposition map $L'_\beta \to \varprojlim (E_n)'_\beta$ is a topological embedding (and
   equivalently a homeomorphism) **if and only if** every bounded subset $B \subseteq L$ is
   contained in $\overline{\iota_m(B_m)}^L$ for some stage $m$ and bounded $B_m \subseteq E_m$.
5. **Bridge to `TauCeti.dualProjectiveLimit.strongDualEquiv`**: for weakly compact (in particular
   compact) inductive limits of normed spaces, recovers the strong-dual isomorphism directly from
   `LocallyConvex.strongDualEquivOfRegular`.

## Main declarations

- `LocallyConvex.weakDualEquiv`, `LocallyConvex.coe_weakDualEquiv`,
  `LocallyConvex.weakDualEquiv_apply`, `LocallyConvex.weakDualEquiv_symm_apply_apply`
- `LocallyConvex.exists_isVonNBounded_subset_image_of_le`,
  `LocallyConvex.exists_isVonNBounded_subset_image_iff_range_and_preimage`
- `LocallyConvex.strongDualEquivOfClosureRegular`,
  `LocallyConvex.coe_strongDualEquivOfClosureRegular`,
  `LocallyConvex.strongDualEquivOfClosureRegular_symm_apply_apply`
- `LocallyConvex.strongDualEquivOfRegular`, `LocallyConvex.coe_strongDualEquivOfRegular`,
  `LocallyConvex.strongDualEquivOfRegular_symm_apply_apply`
- `LocallyConvex.exists_subset_closure_image_of_isInducing_strongDualPrecomp`,
  `LocallyConvex.isInducing_strongDualPrecomp_iff_closureRegular`,
  `LocallyConvex.isHomeomorph_strongDualPrecomp_iff_closureRegular`
- `LocallyConvex.strongDualEquivOfWeaklyCompact`
-/

@[expose] public section

noncomputable section

open Bornology ContinuousLinearMap Filter Function Metric Set TopologicalSpace Topology
open scoped ComplexOrder Pointwise

namespace LocallyConvex

/-! ### Weak-dual topological isomorphism -/

section WeakDualIso

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  {ι : ∀ n, E n →L[𝕜] L}

/-- **Weak-dual isomorphism for countable inductive limits**: precomposition with compatible
injective continuous linear maps `ι n : E n →L[𝕜] L` covering `L` and testing continuity of linear
functionals is a linear topological isomorphism
`WeakDual 𝕜 L ≃L[𝕜] weakDualProjectiveLimit T`. -/
def weakDualEquiv (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) :
    WeakDual 𝕜 L ≃L[𝕜] weakDualProjectiveLimit T where
  __ := LinearEquiv.ofBijective (weakDualProjectiveLimit.precomp ι hι).toLinearMap
    ⟨weakDualProjectiveLimit.precomp_injective hι hcover,
      weakDualProjectiveLimit.precomp_surjective hι hinj hcover hfinal⟩
  continuous_toFun := (weakDualProjectiveLimit.precomp ι hι).continuous
  continuous_invFun := by
    have hbij : Bijective (weakDualProjectiveLimit.precomp ι hι).toLinearMap :=
      ⟨weakDualProjectiveLimit.precomp_injective hι hcover,
        weakDualProjectiveLimit.precomp_surjective hι hinj hcover hfinal⟩
    set e := LinearEquiv.ofBijective (weakDualProjectiveLimit.precomp ι hι).toLinearMap hbij
    refine WeakDual.continuous_of_continuous_eval fun x ↦ ?_
    obtain ⟨n, y, rfl⟩ := hcover x
    have heval : (fun f : weakDualProjectiveLimit T ↦ e.invFun f (ι n y)) =
        fun f : weakDualProjectiveLimit T ↦ (f : ∀ k, WeakDual 𝕜 (E k)) n y := by
      funext f
      exact congr_arg
        (fun g : weakDualProjectiveLimit T ↦ (g : ∀ k, WeakDual 𝕜 (E k)) n y)
        (e.apply_symm_apply f)
    change Continuous (fun f : weakDualProjectiveLimit T ↦ e.invFun f (ι n y))
    rw [heval]
    exact (WeakDual.eval_continuous y).comp (weakDualProjectiveLimit.coord T n).continuous

/-- Underlying function of `weakDualEquiv`. -/
@[simp]
theorem coe_weakDualEquiv (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) :
    ⇑(weakDualEquiv hι hinj hcover hfinal) = weakDualProjectiveLimit.precomp ι hι := rfl

/-- Coordinate evaluation of `weakDualEquiv`. -/
@[simp, grind =]
theorem weakDualEquiv_apply (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    (φ : WeakDual 𝕜 L) (n : ℕ) (x : E n) :
    (weakDualEquiv hι hinj hcover hfinal φ : ∀ k, WeakDual 𝕜 (E k)) n x = φ (ι n x) := rfl

/-- Evaluation of the inverse `(weakDualEquiv ...).symm` on `ι n z`. -/
@[simp, grind =]
theorem weakDualEquiv_symm_apply_apply (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    (f : weakDualProjectiveLimit T) {n : ℕ} (z : E n) :
    (weakDualEquiv hι hinj hcover hfinal).symm f (ι n z) =
      (f : ∀ k, WeakDual 𝕜 (E k)) n z := by
  have h := congr_arg
    (fun g : weakDualProjectiveLimit T ↦ (g : ∀ k, WeakDual 𝕜 (E k)) n z)
    ((weakDualEquiv hι hinj hcover hfinal).apply_symm_apply f)
  exact h

end WeakDualIso

/-! ### Regularity monotonicity and strong-dual isomorphism (sufficiency) -/

section StrongDualSufficiency

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  {ι : ∀ n, E n →L[𝕜] L}

/-- Monotonicity of bounded-stage localization: if `B ⊆ ι m '' B_m` with `B_m` bounded in `E m`,
then for every `m' ≥ m`, `B ⊆ ι m' '' B_{m'}` with `B_{m'}` bounded in `E m'` (namely the image
of `B_m` under `inductiveTransition T hmm'`). -/
theorem exists_isVonNBounded_subset_image_of_le (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    {B : Set L} {m : ℕ} {B_m : Set (E m)} (hBm : IsVonNBounded 𝕜 B_m) (hsub : B ⊆ ι m '' B_m)
    {m' : ℕ} (hmm' : m ≤ m') :
    ∃ B' : Set (E m'), IsVonNBounded 𝕜 B' ∧ B ⊆ ι m' '' B' := by
  refine ⟨inductiveTransition T hmm' '' B_m, hBm.image (inductiveTransition T hmm'), ?_⟩
  rw [← image_comp]
  have hcomp : (⇑(ι m') ∘ ⇑(inductiveTransition T hmm')) = ⇑(ι m) := by
    funext x
    exact congr($(comp_inductiveTransition_of_succ hι hmm') x)
  rwa [hcomp]

/-- Equivalence between `∃ B_m, IsVonNBounded 𝕜 B_m ∧ B ⊆ ι m '' B_m` and the preimage formulation
`B ⊆ Set.range (ι m) ∧ IsVonNBounded 𝕜 (ι m ⁻¹' B)` when `ι m` is injective. -/
theorem exists_isVonNBounded_subset_image_iff_range_and_preimage {m : ℕ} (hinj : Injective (ι m))
    {B : Set L} :
    (∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ ι m '' B_m) ↔
      B ⊆ range (ι m) ∧ IsVonNBounded 𝕜 (ι m ⁻¹' B) := by
  constructor
  · rintro ⟨B_m, hBm, hsub⟩
    refine ⟨hsub.trans (image_subset_range _ _), hBm.subset fun x hx ↦ ?_⟩
    obtain ⟨y, hyBm, hyx⟩ := hsub hx
    rwa [← hinj hyx]
  · rintro ⟨hrange, hpre⟩
    exact ⟨ι m ⁻¹' B, hpre, by rw [image_preimage_eq_iff.mpr hrange]⟩

/-- **Strong-dual isomorphism under closure-regularity (Bosch–Kučera–McKennon sufficiency)**:
if every von Neumann bounded subset `B ⊆ L` is contained in `closure (ι m '' B_m)` for some stage
`m` and bounded `B_m ⊆ E m`, then precomposition is a linear topological isomorphism
`StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit T`. -/
def strongDualEquivOfClosureRegular (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    (hreg : ∀ B : Set L, IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ closure (ι m '' B_m)) :
    StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit T where
  __ := LinearEquiv.ofBijective (strongDualProjectiveLimit.precomp ι hι).toLinearMap
    ⟨strongDualProjectiveLimit.precomp_injective hι hcover,
      strongDualProjectiveLimit.precomp_surjective hι hinj hcover hfinal⟩
  continuous_toFun := (strongDualProjectiveLimit.precomp ι hι).continuous
  continuous_invFun := by
    have hbij : Bijective (strongDualProjectiveLimit.precomp ι hι).toLinearMap :=
      ⟨strongDualProjectiveLimit.precomp_injective hι hcover,
        strongDualProjectiveLimit.precomp_surjective hι hinj hcover hfinal⟩
    set e := LinearEquiv.ofBijective (strongDualProjectiveLimit.precomp ι hι).toLinearMap hbij
    have he (f : strongDualProjectiveLimit T) {n : ℕ} (z : E n) :
        e.symm f (ι n z) = (f : ∀ k, StrongDual 𝕜 (E k)) n z :=
      congr($(congr_arg (strongDualProjectiveLimit.coord T n) (e.apply_symm_apply f)) z)
    refine continuous_of_continuousAt_zero e.symm.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    refine ((ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := L) (σ := RingHom.id 𝕜)
      nhds_basis_ball).tendsto_right_iff).2 fun ⟨B, ε⟩ ⟨hB, hε⟩ ↦ ?_
    obtain ⟨m, B_m, hBm, hBcl⟩ := hreg B hB
    have hU_nhds : {g : StrongDual 𝕜 (E m) | ∀ y ∈ B_m, g y ∈ ball (0 : 𝕜) (ε / 2)} ∈
        𝓝 (0 : StrongDual 𝕜 (E m)) :=
      (ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := E m) (σ := RingHom.id 𝕜)
        nhds_basis_ball).mem_of_mem (i := (B_m, ε / 2)) ⟨hBm, half_pos hε⟩
    filter_upwards [(strongDualProjectiveLimit.coord T m).continuous.tendsto' 0 0 (map_zero _)
      hU_nhds] with f hf x hxB
    have hclosed : IsClosed {w : L | ‖e.symm f w‖ ≤ ε / 2} :=
      isClosed_le (e.symm f).continuous.norm continuous_const
    have himg_sub : ι m '' B_m ⊆ {w : L | ‖e.symm f w‖ ≤ ε / 2} := by
      rintro _ ⟨y, hy, rfl⟩
      change ‖e.symm f (ι m y)‖ ≤ ε / 2
      rw [he f y]
      have hlt : (f : ∀ k, StrongDual 𝕜 (E k)) m y ∈ ball (0 : 𝕜) (ε / 2) := hf y hy
      rw [mem_ball_zero_iff] at hlt
      exact hlt.le
    have hx_le : ‖e.symm f x‖ ≤ ε / 2 := (closure_minimal himg_sub hclosed) (hBcl hxB)
    change e.symm f x ∈ ball (0 : 𝕜) ε
    rw [mem_ball_zero_iff]
    linarith

/-- Underlying function of `strongDualEquivOfClosureRegular`. -/
@[simp]
theorem coe_strongDualEquivOfClosureRegular (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    (hreg : ∀ B : Set L, IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ closure (ι m '' B_m)) :
    ⇑(strongDualEquivOfClosureRegular hι hinj hcover hfinal hreg) =
      strongDualProjectiveLimit.precomp ι hι := rfl

/-- Evaluation of `(strongDualEquivOfClosureRegular ...).symm` on `ι n z`. -/
@[simp, grind =]
theorem strongDualEquivOfClosureRegular_symm_apply_apply (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    (hreg : ∀ B : Set L, IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ closure (ι m '' B_m))
    (f : strongDualProjectiveLimit T) {n : ℕ} (z : E n) :
    (strongDualEquivOfClosureRegular hι hinj hcover hfinal hreg).symm f (ι n z) =
      (f : ∀ k, StrongDual 𝕜 (E k)) n z := by
  have h := congr($(congr_arg (strongDualProjectiveLimit.coord T n)
    ((strongDualEquivOfClosureRegular hι hinj hcover hfinal hreg).apply_symm_apply f)) z)
  exact h

/-- **Strong-dual isomorphism under bounded regularity**: if every von Neumann bounded subset
`B ⊆ L` is contained in `ι m '' B_m` for some stage `m` and bounded `B_m ⊆ E m`, then
precomposition is a linear topological isomorphism
`StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit T`. -/
def strongDualEquivOfRegular (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    (hreg : ∀ B : Set L, IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ ι m '' B_m) :
    StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit T :=
  strongDualEquivOfClosureRegular hι hinj hcover hfinal fun B hB ↦ by
    obtain ⟨m, B_m, hBm, hsub⟩ := hreg B hB
    exact ⟨m, B_m, hBm, hsub.trans subset_closure⟩

/-- Underlying function of `strongDualEquivOfRegular`. -/
@[simp]
theorem coe_strongDualEquivOfRegular (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    (hreg : ∀ B : Set L, IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ ι m '' B_m) :
    ⇑(strongDualEquivOfRegular hι hinj hcover hfinal hreg) =
      strongDualProjectiveLimit.precomp ι hι := rfl

/-- Evaluation of `(strongDualEquivOfRegular ...).symm` on `ι n z`. -/
@[simp, grind =]
theorem strongDualEquivOfRegular_symm_apply_apply (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    (hreg : ∀ B : Set L, IsVonNBounded 𝕜 B →
      ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ ι m '' B_m)
    (f : strongDualProjectiveLimit T) {n : ℕ} (z : E n) :
    (strongDualEquivOfRegular hι hinj hcover hfinal hreg).symm f (ι n z) =
      (f : ∀ k, StrongDual 𝕜 (E k)) n z :=
  strongDualEquivOfClosureRegular_symm_apply_apply hι hinj hcover hfinal _ f z

end StrongDualSufficiency

/-! ### Bosch–Kučera–McKennon necessity and equivalence -/

section BoschKuceraMcKennon

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L] [LocallyConvexSpace ℝ L]
  {ι : ∀ n, E n →L[𝕜] L}

/-- **Bosch–Kučera–McKennon necessity**: if the strong-dual precomposition map
`StrongDual 𝕜 L → strongDualProjectiveLimit T` is topologically inducing, then every von Neumann
bounded subset `B ⊆ L` is contained in `closure (ι m '' B_m)` for some stage `m` and von Neumann
bounded subset `B_m ⊆ E m`. -/
theorem exists_subset_closure_image_of_isInducing_strongDualPrecomp
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hind : IsInducing (strongDualProjectiveLimit.precomp ι hι))
    {B : Set L} (hB : IsVonNBounded 𝕜 B) :
    ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ closure (ι m '' B_m) := by
  -- `{φ | ∀ x ∈ B, ‖φ x‖ < 1}` is a neighborhood of `0` in `StrongDual 𝕜 L`.
  have hU_nhds : {φ : StrongDual 𝕜 L | ∀ x ∈ B, φ x ∈ ball (0 : 𝕜) 1} ∈ 𝓝 (0 : StrongDual 𝕜 L) :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := L) (σ := RingHom.id 𝕜)
      nhds_basis_ball).mem_of_mem (i := (B, 1)) ⟨hB, one_pos⟩
  -- Pull back along the inducing map `precomp ι hι` to the product `∀ n, StrongDual 𝕜 (E n)`.
  have hsub_ind : IsInducing
      (fun φ : StrongDual 𝕜 L ↦
        (strongDualProjectiveLimit.precomp ι hι φ : ∀ n, StrongDual 𝕜 (E n))) :=
    IsInducing.subtypeVal.comp hind
  rw [hsub_ind.nhds_eq_comap] at hU_nhds
  have hzero : (strongDualProjectiveLimit.precomp ι hι (0 : StrongDual 𝕜 L) :
      ∀ n, StrongDual 𝕜 (E n)) = 0 := by
    funext n
    simp
  rw [hzero] at hU_nhds
  obtain ⟨V, hV_nhds, hV_pre⟩ := Filter.mem_comap.mp hU_nhds
  rw [nhds_pi, Filter.mem_pi'] at hV_nhds
  obtain ⟨s, t, ht_nhds, ht_sub⟩ := hV_nhds
  -- Extract bounded sets `A_k ⊆ E k` and radii `ε_k > 0` for each `k ∈ s`.
  have hbasis (k : ℕ) :
      ∃ (A : Set (E k)) (ε : ℝ), (IsVonNBounded 𝕜 A ∧ 0 < ε) ∧
        {g : StrongDual 𝕜 (E k) | ∀ a ∈ A, g a ∈ ball (0 : 𝕜) ε} ⊆ t k := by
    obtain ⟨⟨A, ε⟩, ⟨hA, hε⟩, hsub⟩ :=
      (ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := E k) (σ := RingHom.id 𝕜)
        nhds_basis_ball).mem_iff.mp (ht_nhds k)
    exact ⟨A, ε, ⟨hA, hε⟩, hsub⟩
  choose A ε hAε hAε_sub using hbasis
  -- Push all finitely many `A k` (`k ∈ s`) into the single stage `m = s.sup id` and take the
  -- absolutely convex hull with `0`.
  let m : ℕ := s.sup id
  have hle_m : ∀ k ∈ s, k ≤ m := fun k hk ↦ Finset.le_sup (f := id) hk
  let S : Set (E m) :=
    ⋃ (k : s),
      ((2 / ε k.1 : ℝ) : 𝕜) • (inductiveTransition T (hle_m k.1 k.2) '' A k.1)
  have hS_bdd : IsVonNBounded 𝕜 S := by
    refine isVonNBounded_iUnion.mpr fun k ↦ ?_
    have himg : IsVonNBounded 𝕜 (inductiveTransition T (hle_m k.1 k.2) '' A k.1) :=
      (hAε k.1).1.image (inductiveTransition T (hle_m k.1 k.2))
    have hsmul_eq :
        ((2 / ε k.1 : ℝ) : 𝕜) • (inductiveTransition T (hle_m k.1 k.2) '' A k.1) =
          ((((2 / ε k.1 : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (E m)) ''
            (inductiveTransition T (hle_m k.1 k.2) '' A k.1)) := by
      ext y
      simp
    rw [hsmul_eq]
    exact himg.image _
  let B_m : Set (E m) := _root_.absConvexHull 𝕜 (insert (0 : E m) S)
  have hBm_bdd : IsVonNBounded 𝕜 B_m :=
    (hS_bdd.insert (0 : E m)).absConvexHull
  have hBm_abs : AbsConvex 𝕜 B_m := absConvex_absConvexHull
  have hBm_ne : B_m.Nonempty := ⟨0, subset_absConvexHull (mem_insert _ _)⟩
  -- `ι m '' B_m` is nonempty and absolutely convex in `L`.
  have himg_abs : AbsConvex 𝕜 (ι m '' B_m) := by
    refine ⟨?_, hBm_abs.2.linear_image (ι m).toLinearMap⟩
    intro c hc
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨c • y, hBm_abs.1 c hc (smul_mem_smul_set hy), map_smul (ι m) c y⟩
  have himg_ne : (ι m '' B_m).Nonempty := hBm_ne.image (ι m)
  -- Show `StrongDual.polar 𝕜 (ι m '' B_m) ⊆ StrongDual.polar 𝕜 B`.
  have hpolar_sub : StrongDual.polar 𝕜 (ι m '' B_m) ⊆ StrongDual.polar 𝕜 B := by
    intro φ hφ
    rw [StrongDual.mem_polar_iff] at hφ ⊢
    -- Show `precomp ι hι φ ∈ V`, hence `∀ x ∈ B, ‖φ x‖ < 1`.
    have hmem_pi :
        (strongDualProjectiveLimit.precomp ι hι φ : ∀ k, StrongDual 𝕜 (E k)) ∈
          Set.pi (s : Set ℕ) t := by
      intro k hk
      refine hAε_sub k fun a ha ↦ ?_
      rw [mem_ball_zero_iff]
      have hεpos : 0 < ε k := (hAε k).2
      have hscaled_mem :
          ((2 / ε k : ℝ) : 𝕜) • inductiveTransition T (hle_m k hk) a ∈ B_m :=
        subset_absConvexHull <| mem_insert_of_mem 0 <|
          mem_iUnion.mpr ⟨⟨k, hk⟩, smul_mem_smul_set (mem_image_of_mem _ ha)⟩
      have hle1 : ‖φ (ι m (((2 / ε k : ℝ) : 𝕜) • inductiveTransition T (hle_m k hk) a))‖ ≤ 1 :=
        hφ _ (mem_image_of_mem _ hscaled_mem)
      rw [map_smul, map_smul, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (div_pos two_pos hεpos)] at hle1
      have heq_ι : ι m (inductiveTransition T (hle_m k hk) a) = ι k a :=
        congr($(comp_inductiveTransition_of_succ hι (hle_m k hk)) a)
      rw [heq_ι] at hle1
      change ‖φ (ι k a)‖ < ε k
      have hle_half : ‖φ (ι k a)‖ ≤ ε k / 2 := by
        have h1 : 2 * ‖φ (ι k a)‖ ≤ ε k := by
          have := mul_le_mul_of_nonneg_right hle1 hεpos.le
          rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hεpos.ne', one_mul] at this
        linarith
      linarith
    have hφ_lt : ∀ x ∈ B, φ x ∈ ball (0 : 𝕜) 1 := hV_pre (ht_sub hmem_pi)
    intro x hx
    exact (mem_ball_zero_iff.mp (hφ_lt x hx)).le
  -- Apply the bipolar theorem `AbsConvex.bipolar_eq_closure` on `L`.
  refine ⟨m, B_m, hBm_bdd, fun x hxB ↦ ?_⟩
  rw [← himg_abs.bipolar_eq_closure himg_ne]
  intro φ hφ
  exact (StrongDual.mem_polar_iff 𝕜 B).mp (hpolar_sub hφ) x hxB

/-- **Bosch–Kučera–McKennon topological embedding criterion**: for a locally convex inductive
cocone `(L, ι)` of locally convex spaces with continuous `𝕜`-scalar multiplication, the strong-dual
precomposition map `StrongDual 𝕜 L →L[𝕜] strongDualProjectiveLimit T` is topologically inducing
if and only if every von Neumann bounded subset `B ⊆ L` is contained in `closure (ι m '' B_m)` for
some stage `m` and von Neumann bounded `B_m ⊆ E m`. -/
theorem isInducing_strongDualPrecomp_iff_closureRegular
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) :
    IsInducing (strongDualProjectiveLimit.precomp ι hι) ↔
      ∀ B : Set L, IsVonNBounded 𝕜 B →
        ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ closure (ι m '' B_m) := by
  refine ⟨fun hind B hB ↦
    exists_subset_closure_image_of_isInducing_strongDualPrecomp hι hind hB, fun hreg ↦ ?_⟩
  exact (strongDualEquivOfClosureRegular hι hinj hcover hfinal hreg).toHomeomorph.isInducing

/-- **Bosch–Kučera–McKennon strong-dual isomorphism criterion**: under the same hypotheses,
`strongDualProjectiveLimit.precomp ι hι` is a homeomorphism (hence a linear topological
isomorphism) **if and only if** every von Neumann bounded subset `B ⊆ L` is contained in
`closure (ι m '' B_m)` for some stage `m` and von Neumann bounded `B_m ⊆ E m`. -/
theorem isHomeomorph_strongDualPrecomp_iff_closureRegular
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) :
    IsHomeomorph (strongDualProjectiveLimit.precomp ι hι) ↔
      ∀ B : Set L, IsVonNBounded 𝕜 B →
        ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B ⊆ closure (ι m '' B_m) := by
  refine ⟨fun hhomeo ↦
    (isInducing_strongDualPrecomp_iff_closureRegular hι hinj hcover hfinal).mp hhomeo.isInducing,
    fun hreg ↦
      (strongDualEquivOfClosureRegular hι hinj hcover hfinal hreg).toHomeomorph.isHomeomorph⟩

end BoschKuceraMcKennon

/-! ### Bridge to `TauCeti.CompactInductiveLimit` -/

section WeaklyCompactBridge

variable {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*}
  [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
  {T : ∀ n, B n →L[𝕜] B (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  {ι : ∀ n, B n →L[𝕜] L}

/-- Bridge to `TauCeti.CompactInductiveLimit`: for a countable inductive limit of normed spaces
with weakly compact (in particular compact) bonding maps and separating dual,
`strongDualEquivOfRegular` recovers the strong-dual isomorphism onto `strongDualProjectiveLimit T`.
-/
def strongDualEquivOfWeaklyCompact [SeparatingDual 𝕜 L] (hT : ∀ n, (T n).IsWeaklyCompact)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ) :
    StrongDual 𝕜 L ≃L[𝕜] strongDualProjectiveLimit T :=
  strongDualEquivOfRegular hι hinj hcover hfinal fun A hA ↦ by
    obtain ⟨m, R, hAR⟩ :=
      (TauCeti.isVonNBounded_iff_exists_subset_image_closedBall hT hι hinj hcover hfinal).1 hA
    exact ⟨m, closedBall (0 : B m) R, NormedSpace.isVonNBounded_closedBall 𝕜 (B m) R, hAR⟩

end WeaklyCompactBridge

end LocallyConvex
