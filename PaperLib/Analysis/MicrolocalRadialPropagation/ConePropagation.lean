/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MicrolocalRadialPropagation.Defs

/-!
# Bulk Radial Test Modules and Compressed Characteristic Cone Propagation

This module develops commutator-closed $\Psi_{\mathrm{b}}^1$ bulk radial test modules and
Melrose--Wunsch compressed characteristic cone propagation on `MelroseBCalculus` under standard
Lean axioms:

- `PaperLib.Microlocal.opSetPow`: inductively defined $k$-fold composition power sets
  $\mathcal{M}^k$ of a generating operator family $\mathcal{M}$, minimal among
  $\mathcal{M}$-closed operator-power filtrations
  (`PaperLib.Microlocal.opSetPow_subset_of_id_of_comp`), closed under multi-fold composition
  (`PaperLib.Microlocal.comp_mem_opSetPow_add`), monotone in $\mathcal{M}$
  (`PaperLib.Microlocal.opSetPow_mono`), and mapping $\mathcal{M} \subseteq \Psi_{\mathrm{b}}^1$
  into $\Psi_{\mathrm{b}}^k$ (`PaperLib.Microlocal.opSetPow_subset_psiBOp`).
- `PaperLib.Microlocal.IsRadialTestModule` and
  `PaperLib.Microlocal.HasBulkRadialModuleRegularity`: left $\Psi_{\mathrm{b}}^0$-submodules of
  $\Psi_{\mathrm{b}}^1$ with vanishing order-$1$ principal symbol on $\mathcal{R}$ and commutator
  closure, together with an axiomatic microlocal propagation interface on a topological phase space
  for punctured open-neighborhood radial module regularity below a general Sobolev threshold
  `threshold : ℝ`. From this interface we derive infinite-order radial regularity
  (`PaperLib.Microlocal.HasBulkRadialModuleRegularity.arbitrary_order_of_punctured`),
  specialization to `opSetPow`
  (`PaperLib.Microlocal.HasBulkRadialModuleRegularity.disjoint_radialSet_of_opSetPow`),
  $(j + k)$-fold composite regularity
  (`PaperLib.Microlocal.HasBulkRadialModuleRegularity.comp_disjoint_radialSet_of_punctured`), and
  full-neighborhood $\mathrm{b}$-wavefront regularity on $U$ via microlocality
  (`PaperLib.Microlocal.HasBulkRadialModuleRegularity.disjoint_nhd_of_opSetPow`,
  `PaperLib.Microlocal.HasBulkRadialModuleRegularity.arbitrary_order_nhd_of_opSetPow`,
  `PaperLib.Microlocal.HasBulkRadialModuleRegularity.psiBOp_zero_comp_disjoint_nhd`,
  `PaperLib.Microlocal.HasBulkRadialModuleRegularity.comm_disjoint_nhd`).
- `PaperLib.Microlocal.incomingConeRegion`, `PaperLib.Microlocal.poleConeLocus`,
  `PaperLib.Microlocal.outgoingConeRegion`, and `PaperLib.Microlocal.HasSingularConePropagation`:
  pairwise-disjoint phase-space frequency-ratio trichotomy and an axiomatic Melrose--Wunsch
  incoming-to-pole diffractive propagation interface, from which we derive punctured incoming
  propagation
  (`PaperLib.Microlocal.HasSingularConePropagation.disjoint_pole_of_punctured_incoming`),
  off-characteristic regularity
  (`PaperLib.Microlocal.HasSingularConePropagation.disjoint_of_disjoint_compressedCharSet`), and
  open-neighborhood diffractive regularity across the pole and outgoing cone
  (`PaperLib.Microlocal.HasSingularConePropagation.disjoint_outgoing_of_isClosed`,
  `PaperLib.Microlocal.HasSingularConePropagation.constBWavefrontSet_subset_compressedCharSet_sdiff`
  ).

## Main definitions

- `PaperLib.Microlocal.opSetPow`: $k$-fold composition power sets of an operator family.
- `PaperLib.Microlocal.IsRadialTestModule`, `PaperLib.Microlocal.IsRadialTestModule.toSubmodule`:
  commutator-closed left $\Psi_{\mathrm{b}}^0$-submodule of $\Psi_{\mathrm{b}}^1$ vanishing on
  $\mathcal{R}$.
- `PaperLib.Microlocal.HasBulkRadialModuleRegularity`: axiomatic microlocal interface for
  below-threshold bulk radial module regularity on open neighborhoods of $\mathcal{R}$.
- `PaperLib.Microlocal.incomingConeRegion`, `PaperLib.Microlocal.poleConeLocus`,
  `PaperLib.Microlocal.outgoingConeRegion`: incoming, pole, and outgoing frequency-ratio regions.
- `PaperLib.Microlocal.HasSingularConePropagation`: axiomatic Melrose--Wunsch diffractive
  propagation interface across a conic pole inside a compressed characteristic set.

## Main results

- `PaperLib.Microlocal.id_mem_opSetPow_zero`, `PaperLib.Microlocal.comp_mem_opSetPow_succ`,
  `PaperLib.Microlocal.mem_opSetPow_one_iff`, `PaperLib.Microlocal.comp_mem_opSetPow_add`,
  `PaperLib.Microlocal.comp_mem_opSetPow_right`, `PaperLib.Microlocal.opSetPow_mono`,
  `PaperLib.Microlocal.opSetPow_subset_of_id_of_comp`,
  `PaperLib.Microlocal.opSetPow_subset_psiBOp_mul`, `PaperLib.Microlocal.opSetPow_subset_psiBOp`.
- `PaperLib.Microlocal.IsRadialTestModule.smul_mem`,
  `PaperLib.Microlocal.IsRadialTestModule.neg_mem`,
  `PaperLib.Microlocal.IsRadialTestModule.sub_mem`,
  `PaperLib.Microlocal.IsRadialTestModule.psiBOp_zero_comp_mem_opSetPow`.
- `PaperLib.Microlocal.HasBulkRadialModuleRegularity.arbitrary_order_of_punctured`,
  `PaperLib.Microlocal.HasBulkRadialModuleRegularity.disjoint_radialSet_of_opSetPow`,
  `PaperLib.Microlocal.HasBulkRadialModuleRegularity.comp_disjoint_radialSet_of_punctured`,
  `PaperLib.Microlocal.HasBulkRadialModuleRegularity.disjoint_nhd_of_opSetPow`,
  `PaperLib.Microlocal.HasBulkRadialModuleRegularity.arbitrary_order_nhd_of_opSetPow`,
  `PaperLib.Microlocal.HasBulkRadialModuleRegularity.psiBOp_zero_comp_disjoint_nhd`,
  `PaperLib.Microlocal.HasBulkRadialModuleRegularity.comm_disjoint_nhd`.
- `PaperLib.Microlocal.disjoint_incoming_poleConeLocus`,
  `PaperLib.Microlocal.disjoint_incoming_outgoingConeRegion`,
  `PaperLib.Microlocal.disjoint_poleConeLocus_outgoing`,
  `PaperLib.Microlocal.incoming_union_pole_union_outgoing`.
- `PaperLib.Microlocal.HasSingularConePropagation.disjoint_of_disjoint_compressedCharSet`,
  `PaperLib.Microlocal.HasSingularConePropagation.disjoint_pole_of_punctured_incoming`,
  `PaperLib.Microlocal.HasSingularConePropagation.disjoint_outgoing_of_isClosed`,
  `PaperLib.Microlocal.HasSingularConePropagation.constBWavefrontSet_subset_compressedCharSet_sdiff`
  .

## References

- R. B. Melrose, *The Atiyah--Patodi--Singer Index Theorem*, Research Notes in Mathematics, vol. 4,
  A K Peters (1993), doi:10.1201/9781439864609.
- R. Melrose and J. Wunsch, *Propagation of singularities for the wave equation on conic
  manifolds*, Invent. Math. **156** (2004), 235--299, doi:10.1007/s00222-003-0339-y.
- J. Cheeger and M. Taylor, *On the diffraction of waves by conical singularities. I, II*, Comm.
  Pure Appl. Math. **35** (1982), 275--331 and 487--529, doi:10.1002/cpa.3160350302 and
  doi:10.1002/cpa.3160350403.
- N. Haber and A. Vasy, *Propagation of singularities around a Lagrangian submanifold of radial
  points*, in *Microlocal Methods in Mathematical Physics and Global Analysis*, Trends Math.,
  Birkhäuser (2013), 113--116.
- S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in
  Mathematics, vol. 200, AMS (2019), doi:10.1090/gsm/200.

## Tags

b-calculus, radial test module, module regularity, conic diffraction, compressed characteristic set
-/

public section

open _root_.Microlocal (MelroseBCalculus)

namespace PaperLib.Microlocal

section IteratedOperatorPowers

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- $k$-fold composition power set $\mathcal{M}^k$ of a generating family
$\mathcal{M} \subseteq \mathrm{End}_{\mathbb{C}}(E)$, with $\mathcal{M}^0 = \{\mathrm{Id}\}$ and
$\mathcal{M}^{k + 1} = \{A \circ B \mid A \in \mathcal{M},\; B \in \mathcal{M}^k\}$. -/
@[expose] def opSetPow (𝓜 : Set (E →ₗ[ℂ] E)) : ℕ → Set (E →ₗ[ℂ] E)
  | 0 => {LinearMap.id}
  | k + 1 => {T | ∃ A ∈ 𝓜, ∃ B ∈ opSetPow 𝓜 k, T = A.comp B}

/-- The $0$-fold composition power set `opSetPow 𝓜 0` equals the singleton `{LinearMap.id}`. -/
@[simp, grind =]
lemma opSetPow_zero (𝓜 : Set (E →ₗ[ℂ] E)) : opSetPow 𝓜 0 = {LinearMap.id} := rfl

/-- Membership in `opSetPow 𝓜 0` holds if and only if the operator equals `LinearMap.id`. -/
@[grind =]
lemma mem_opSetPow_zero_iff (𝓜 : Set (E →ₗ[ℂ] E)) (T : E →ₗ[ℂ] E) :
    T ∈ opSetPow 𝓜 0 ↔ T = LinearMap.id := Set.mem_singleton_iff

/-- Membership in `opSetPow 𝓜 (k + 1)` holds if and only if the operator factors as $A \circ B$
with $A \in \mathcal{M}$ and $B \in \mathrm{opSetPow}\,\mathcal{M}\,k$. -/
@[grind =]
lemma mem_opSetPow_succ_iff (𝓜 : Set (E →ₗ[ℂ] E)) (k : ℕ) (T : E →ₗ[ℂ] E) :
    T ∈ opSetPow 𝓜 (k + 1) ↔ ∃ A ∈ 𝓜, ∃ B ∈ opSetPow 𝓜 k, T = A.comp B := Iff.rfl

/-- The identity operator belongs to `opSetPow 𝓜 0`. -/
theorem id_mem_opSetPow_zero (𝓜 : Set (E →ₗ[ℂ] E)) : LinearMap.id ∈ opSetPow 𝓜 0 := rfl

/-- Left composition with a generator maps `opSetPow 𝓜 k` into `opSetPow 𝓜 (k + 1)`. -/
theorem comp_mem_opSetPow_succ {𝓜 : Set (E →ₗ[ℂ] E)} {k : ℕ} {A B : E →ₗ[ℂ] E}
    (hA : A ∈ 𝓜) (hB : B ∈ opSetPow 𝓜 k) : A.comp B ∈ opSetPow 𝓜 (k + 1) :=
  ⟨A, hA, B, hB, rfl⟩

/-- The degree-$1$ composition power `opSetPow 𝓜 1` coincides with `𝓜`. -/
@[simp, grind =]
theorem mem_opSetPow_one_iff (𝓜 : Set (E →ₗ[ℂ] E)) (T : E →ₗ[ℂ] E) :
    T ∈ opSetPow 𝓜 1 ↔ T ∈ 𝓜 := by
  constructor
  · rintro ⟨A, hA, B, hB, rfl⟩
    rw [mem_opSetPow_zero_iff] at hB
    subst hB
    simpa only [LinearMap.comp_id] using hA
  · intro hT
    exact ⟨T, hT, LinearMap.id, id_mem_opSetPow_zero 𝓜, (LinearMap.comp_id T).symm⟩

/-- Multiplicative grading of `opSetPow`: if $A \in \mathcal{M}^j$ and $B \in \mathcal{M}^k$, then
$A \circ B \in \mathcal{M}^{j + k}$. -/
theorem comp_mem_opSetPow_add {𝓜 : Set (E →ₗ[ℂ] E)} {j k : ℕ} {A B : E →ₗ[ℂ] E}
    (hA : A ∈ opSetPow 𝓜 j) (hB : B ∈ opSetPow 𝓜 k) :
    A.comp B ∈ opSetPow 𝓜 (j + k) := by
  induction j generalizing A with
  | zero =>
    rw [mem_opSetPow_zero_iff] at hA
    subst hA
    simpa only [LinearMap.id_comp, Nat.zero_add] using hB
  | succ j ih =>
    rcases hA with ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    rw [Nat.succ_add, LinearMap.comp_assoc]
    exact comp_mem_opSetPow_succ hA₁ (ih hA₂)

/-- Right composition with a generator maps `opSetPow 𝓜 k` into `opSetPow 𝓜 (k + 1)`. -/
theorem comp_mem_opSetPow_right {𝓜 : Set (E →ₗ[ℂ] E)} {k : ℕ} {A B : E →ₗ[ℂ] E}
    (hA : A ∈ opSetPow 𝓜 k) (hB : B ∈ 𝓜) : A.comp B ∈ opSetPow 𝓜 (k + 1) :=
  comp_mem_opSetPow_add hA ((mem_opSetPow_one_iff 𝓜 B).mpr hB)

/-- Monotonicity of `opSetPow` in the generating family: if $\mathcal{M}_1 \subseteq
\mathcal{M}_2$, then $\mathcal{M}_1^k \subseteq \mathcal{M}_2^k$ for all $k \in \mathbb{N}$. -/
theorem opSetPow_mono {𝓜₁ 𝓜₂ : Set (E →ₗ[ℂ] E)} (h : 𝓜₁ ⊆ 𝓜₂) :
    ∀ k : ℕ, opSetPow 𝓜₁ k ⊆ opSetPow 𝓜₂ k
  | 0, _, hT => hT
  | k + 1, _, ⟨A, hA, B, hB, rfl⟩ =>
    ⟨A, h hA, B, opSetPow_mono h k hB, rfl⟩

/-- Minimality of `opSetPow`: any sequence of operator sets `modulePow` containing `LinearMap.id`
at degree $0$ and closed under left composition with elements of $\mathcal{M}$ contains
`opSetPow 𝓜 k` at every degree $k \in \mathbb{N}$. -/
theorem opSetPow_subset_of_id_of_comp {𝓜 : Set (E →ₗ[ℂ] E)} {modulePow : ℕ → Set (E →ₗ[ℂ] E)}
    (hid : LinearMap.id ∈ modulePow 0)
    (hcomp : ∀ k : ℕ, ∀ A ∈ 𝓜, ∀ B ∈ modulePow k, A.comp B ∈ modulePow (k + 1)) :
    ∀ k : ℕ, opSetPow 𝓜 k ⊆ modulePow k
  | 0, T, hT => by
    rw [mem_opSetPow_zero_iff] at hT
    exact hT ▸ hid
  | k + 1, _, ⟨A, hA, B, hB, rfl⟩ =>
    hcomp k A hA B (opSetPow_subset_of_id_of_comp hid hcomp k hB)

end IteratedOperatorPowers

section BulkRadialTestModules

/-- Order-$(k r)$ $\Psi_{\mathrm{b}}^{k r}$ inclusion for `opSetPow`: if $\mathcal{M} \subseteq
\Psi_{\mathrm{b}}^r$, then $\mathcal{M}^k \subseteq \Psi_{\mathrm{b}}^{k r}$ for every $k \in
\mathbb{N}$. -/
theorem opSetPow_subset_psiBOp_mul {X Phase Dist BdryDist : Type*}
    [AddCommGroup Dist] [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) {𝓜 : Set (Dist →ₗ[ℂ] Dist)} {r : ℝ}
    (h𝓜 : 𝓜 ⊆ M.psiBOp r) (k : ℕ) :
    opSetPow 𝓜 k ⊆ M.psiBOp ((k : ℝ) * r) := by
  induction k with
  | zero =>
    intro T hT
    rw [mem_opSetPow_zero_iff] at hT
    subst hT
    rw [Nat.cast_zero, zero_mul]
    exact M.id_mem_psiBOp
  | succ k ih =>
    rintro T ⟨A, hA, B, hB, rfl⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact M.comp_mem_psiBOp (h𝓜 hA) (ih hB)

/-- Order-$k$ $\Psi_{\mathrm{b}}^k$ inclusion for `opSetPow`: if $\mathcal{M} \subseteq
\Psi_{\mathrm{b}}^1$, then $\mathcal{M}^k \subseteq \Psi_{\mathrm{b}}^k$ for every $k \in
\mathbb{N}$. -/
theorem opSetPow_subset_psiBOp {X Phase Dist BdryDist : Type*}
    [AddCommGroup Dist] [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) {𝓜 : Set (Dist →ₗ[ℂ] Dist)}
    (h𝓜 : 𝓜 ⊆ M.psiBOp 1) (k : ℕ) :
    opSetPow 𝓜 k ⊆ M.psiBOp (k : ℝ) := by
  simpa only [mul_one] using opSetPow_subset_psiBOp_mul M h𝓜 k

/-- Commutator-closed $\Psi_{\mathrm{b}}^1$ bulk radial test module $\mathcal{M}$ over a radial
locus $\mathcal{R} \subseteq \mathrm{Phase}$: a left $\Psi_{\mathrm{b}}^0$-submodule of
$\Psi_{\mathrm{b}}^1$ whose elements have vanishing order-$1$ principal symbol on $\mathcal{R}$ and
which is closed under operator commutators $[A, B]$. -/
class IsRadialTestModule {X Phase Dist BdryDist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
    [AddCommGroup BdryDist] [Module ℂ BdryDist] (M : MelroseBCalculus X Phase Dist BdryDist)
    (ℛ : Set Phase) (𝓜 : Set (Dist →ₗ[ℂ] Dist)) : Prop where
  /-- Inclusion $\mathcal{M} \subseteq \Psi_{\mathrm{b}}^1$ of all test-module operators. -/
  subset_psiBOp_one : 𝓜 ⊆ M.psiBOp 1
  /-- Zero membership $0 \in \mathcal{M}$. -/
  zero_mem : (0 : Dist →ₗ[ℂ] Dist) ∈ 𝓜
  /-- Additive closure $A + B \in \mathcal{M}$ for $A, B \in \mathcal{M}$. -/
  add_mem : ∀ ⦃A B : Dist →ₗ[ℂ] Dist⦄, A ∈ 𝓜 → B ∈ 𝓜 → A + B ∈ 𝓜
  /-- Left $\Psi_{\mathrm{b}}^0$-module closure $B \circ A \in \mathcal{M}$ for $B \in
  \Psi_{\mathrm{b}}^0$ and $A \in \mathcal{M}$. -/
  psiBOp_zero_comp_mem : ∀ ⦃B A : Dist →ₗ[ℂ] Dist⦄, B ∈ M.psiBOp 0 → A ∈ 𝓜 → B.comp A ∈ 𝓜
  /-- Vanishing $\sigma_{\mathrm{b}, 1}(A)(q) = 0$ of order-$1$ principal symbols on $\mathcal{R}$.
  -/
  principalSymbol_eq_zero : ∀ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ 𝓜 → ∀ ⦃q : Phase⦄, q ∈ ℛ →
    M.principalSymbol 1 A q = 0
  /-- Lie-algebra closure $[A, B] \in \mathcal{M}$ under operator commutators. -/
  comm_mem : ∀ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ 𝓜 → ∀ ⦃B : Dist →ₗ[ℂ] Dist⦄, B ∈ 𝓜 →
    A.comp B - B.comp A ∈ 𝓜

/-- Unfolding characterization of `IsRadialTestModule M ℛ 𝓜` into $\Psi_{\mathrm{b}}^1$ inclusion,
left $\Psi_{\mathrm{b}}^0$-submodule closure, principal-symbol vanishing on $\mathcal{R}$, and
commutator closure. -/
@[grind =]
lemma isRadialTestModule_iff {X Phase Dist BdryDist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
    [AddCommGroup BdryDist] [Module ℂ BdryDist] (M : MelroseBCalculus X Phase Dist BdryDist)
    (ℛ : Set Phase) (𝓜 : Set (Dist →ₗ[ℂ] Dist)) :
    IsRadialTestModule M ℛ 𝓜 ↔
      𝓜 ⊆ M.psiBOp 1 ∧
      (0 : Dist →ₗ[ℂ] Dist) ∈ 𝓜 ∧
      (∀ ⦃A B : Dist →ₗ[ℂ] Dist⦄, A ∈ 𝓜 → B ∈ 𝓜 → A + B ∈ 𝓜) ∧
      (∀ ⦃B A : Dist →ₗ[ℂ] Dist⦄, B ∈ M.psiBOp 0 → A ∈ 𝓜 → B.comp A ∈ 𝓜) ∧
      (∀ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ 𝓜 → ∀ ⦃q : Phase⦄, q ∈ ℛ → M.principalSymbol 1 A q = 0) ∧
      ∀ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ 𝓜 → ∀ ⦃B : Dist →ₗ[ℂ] Dist⦄, B ∈ 𝓜 →
        A.comp B - B.comp A ∈ 𝓜 :=
  ⟨fun h ↦ ⟨h.subset_psiBOp_one, h.zero_mem, h.add_mem, h.psiBOp_zero_comp_mem,
     h.principalSymbol_eq_zero, h.comm_mem⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsRadialTestModule

variable {X Phase Dist BdryDist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
  [AddCommGroup BdryDist] [Module ℂ BdryDist] {M : MelroseBCalculus X Phase Dist BdryDist}
  {ℛ : Set Phase} {𝓜 : Set (Dist →ₗ[ℂ] Dist)}

/-- Complex scalar closure $c \cdot A \in \mathcal{M}$ deduced from left $\Psi_{\mathrm{b}}^0$
action and $c \cdot \mathrm{Id} \in \Psi_{\mathrm{b}}^0$. -/
theorem smul_mem [IsRadialTestModule M ℛ 𝓜] (c : ℂ) {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ 𝓜) :
    c • A ∈ 𝓜 := by
  have hc : c • (LinearMap.id : Dist →ₗ[ℂ] Dist) ∈ M.psiBOp 0 :=
    (M.psiBOp 0).smul_mem c M.id_mem_psiBOp
  have hcomp : (c • (LinearMap.id : Dist →ₗ[ℂ] Dist)).comp A = c • A := by
    ext u
    simp
  rw [← hcomp]
  exact IsRadialTestModule.psiBOp_zero_comp_mem (M := M) (ℛ := ℛ) hc hA

/-- Additive inverse closure $-A \in \mathcal{M}$. -/
theorem neg_mem [IsRadialTestModule M ℛ 𝓜] {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ 𝓜) :
    -A ∈ 𝓜 := by
  simpa only [neg_one_smul] using smul_mem (M := M) (ℛ := ℛ) (-1 : ℂ) hA

/-- Subtraction closure $A - B \in \mathcal{M}$ for $A, B \in \mathcal{M}$. -/
theorem sub_mem [IsRadialTestModule M ℛ 𝓜] {A B : Dist →ₗ[ℂ] Dist} (hA : A ∈ 𝓜) (hB : B ∈ 𝓜) :
    A - B ∈ 𝓜 := by
  rw [sub_eq_add_neg]
  exact IsRadialTestModule.add_mem (M := M) (ℛ := ℛ) hA (neg_mem (M := M) (ℛ := ℛ) hB)

/-- The $\mathbb{C}$-submodule of $\mathrm{End}_{\mathbb{C}}(\mathrm{Dist})$ underlying a radial
test module `𝓜`. -/
def toSubmodule (M : MelroseBCalculus X Phase Dist BdryDist) (ℛ : Set Phase)
    (𝓜 : Set (Dist →ₗ[ℂ] Dist)) [IsRadialTestModule M ℛ 𝓜] :
    Submodule ℂ (Dist →ₗ[ℂ] Dist) where
  carrier := 𝓜
  zero_mem' := IsRadialTestModule.zero_mem (M := M) (ℛ := ℛ)
  add_mem' hA hB := IsRadialTestModule.add_mem (M := M) (ℛ := ℛ) hA hB
  smul_mem' c _ hA := smul_mem (M := M) (ℛ := ℛ) c hA

/-- Membership in `IsRadialTestModule.toSubmodule M ℛ 𝓜` coincides with membership in `𝓜`. -/
@[simp, grind =]
lemma mem_toSubmodule_iff [IsRadialTestModule M ℛ 𝓜] (A : Dist →ₗ[ℂ] Dist) :
    A ∈ toSubmodule M ℛ 𝓜 ↔ A ∈ 𝓜 := Iff.rfl

/-- Left $\Psi_{\mathrm{b}}^0$-module stability of positive composition powers `opSetPow 𝓜 (k + 1)`:
if $B \in \Psi_{\mathrm{b}}^0$ and $T \in \mathcal{M}^{k + 1}$, then $B \circ T \in
\mathcal{M}^{k + 1}$. -/
theorem psiBOp_zero_comp_mem_opSetPow [IsRadialTestModule M ℛ 𝓜] {k : ℕ}
    {B T : Dist →ₗ[ℂ] Dist} (hB : B ∈ M.psiBOp 0) (hT : T ∈ opSetPow 𝓜 (k + 1)) :
    B.comp T ∈ opSetPow 𝓜 (k + 1) := by
  rcases hT with ⟨A, hA, T', hT', rfl⟩
  rw [← LinearMap.comp_assoc]
  exact comp_mem_opSetPow_succ
    (IsRadialTestModule.psiBOp_zero_comp_mem (M := M) (ℛ := ℛ) hB hA) hT'

end IsRadialTestModule

/-- Axiomatic microlocal propagation interface for bulk radial-point module regularity of an
operator $L$ with respect to a radial test module $(\mathcal{R}, \mathcal{M})$, an
$\mathcal{M}$-closed operator-power filtration $\{\mathcal{M}^k\}_{k \in \mathbb{N}}$, and a
Sobolev threshold `threshold : ℝ` on a topological phase space `Phase`: whenever $U \supseteq
\mathcal{R}$ is open, $m' + k \le m$, and $m' + \ell < \mathrm{threshold}$, absence of
$\mathrm{b}$-wavefront of $L u$ on $U$ and of $u$ on the punctured open neighborhood
$U \setminus \mathcal{R}$ yields microlocal $H_{\mathrm{b}}^{m', \ell}$-regularity of $A u$ at
$\mathcal{R}$ for every $A \in \mathcal{M}^k$.

This class models the positive-commutator radial module estimate as an abstract specification on
`MelroseBCalculus`, which does not fix an inner product or Gårding inequality internally. -/
class HasBulkRadialModuleRegularity {X Phase Dist BdryDist : Type*} [TopologicalSpace Phase]
    [AddCommGroup Dist] [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) (ℛ : Set Phase)
    (𝓜 : Set (Dist →ₗ[ℂ] Dist)) (modulePow : ℕ → Set (Dist →ₗ[ℂ] Dist))
    (L : Dist →ₗ[ℂ] Dist) (threshold : ℝ) : Prop extends IsRadialTestModule M ℛ 𝓜 where
  /-- Degree-$0$ identity membership $\mathrm{Id} \in \mathcal{M}^0$. -/
  id_mem_modulePow_zero : LinearMap.id ∈ modulePow 0
  /-- Multiplicative step closure $A \circ B \in \mathcal{M}^{k + 1}$ for $A \in \mathcal{M}$ and
  $B \in \mathcal{M}^k$. -/
  comp_mem_modulePow_succ :
    ∀ (k : ℕ) ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ 𝓜 →
      ∀ ⦃B : Dist →ₗ[ℂ] Dist⦄, B ∈ modulePow k → A.comp B ∈ modulePow (k + 1)
  /-- Below-threshold $\mathcal{M}^k$ radial regularity from punctured open-neighborhood regularity
  on $U \setminus \mathcal{R}$. -/
  disjoint_radialSet_of_punctured :
    ∀ ⦃U : Set Phase⦄, IsOpen U → ℛ ⊆ U →
      ∀ (m m' ℓ : ℝ) (k : ℕ), m' + (k : ℝ) ≤ m → m' + ℓ < threshold →
        ∀ u : Dist,
          Disjoint (M.constBWavefrontSet m ℓ (L u)) U →
          Disjoint (M.constBWavefrontSet m ℓ u) (U \ ℛ) →
          ∀ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ modulePow k →
            Disjoint (M.constBWavefrontSet m' ℓ (A u)) ℛ

/-- Unfolding characterization of `HasBulkRadialModuleRegularity M ℛ 𝓜 modulePow L threshold` into
radial test module axioms, filtration closure, and punctured open-neighborhood radial regularity. -/
@[grind =]
lemma hasBulkRadialModuleRegularity_iff {X Phase Dist BdryDist : Type*} [TopologicalSpace Phase]
    [AddCommGroup Dist] [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) (ℛ : Set Phase)
    (𝓜 : Set (Dist →ₗ[ℂ] Dist)) (modulePow : ℕ → Set (Dist →ₗ[ℂ] Dist))
    (L : Dist →ₗ[ℂ] Dist) (threshold : ℝ) :
    HasBulkRadialModuleRegularity M ℛ 𝓜 modulePow L threshold ↔
      IsRadialTestModule M ℛ 𝓜 ∧
      LinearMap.id ∈ modulePow 0 ∧
      (∀ (k : ℕ) ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ 𝓜 →
        ∀ ⦃B : Dist →ₗ[ℂ] Dist⦄, B ∈ modulePow k → A.comp B ∈ modulePow (k + 1)) ∧
      ∀ ⦃U : Set Phase⦄, IsOpen U → ℛ ⊆ U →
        ∀ (m m' ℓ : ℝ) (k : ℕ), m' + (k : ℝ) ≤ m → m' + ℓ < threshold →
          ∀ u : Dist,
            Disjoint (M.constBWavefrontSet m ℓ (L u)) U →
            Disjoint (M.constBWavefrontSet m ℓ u) (U \ ℛ) →
            ∀ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ modulePow k →
              Disjoint (M.constBWavefrontSet m' ℓ (A u)) ℛ :=
  ⟨fun h ↦ ⟨h.toIsRadialTestModule, h.id_mem_modulePow_zero, h.comp_mem_modulePow_succ,
     h.disjoint_radialSet_of_punctured⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦
     { toIsRadialTestModule := h1
       id_mem_modulePow_zero := h2
       comp_mem_modulePow_succ := h3
       disjoint_radialSet_of_punctured := h4 }⟩

namespace HasBulkRadialModuleRegularity

variable {X Phase Dist BdryDist : Type*} [TopologicalSpace Phase] [AddCommGroup Dist]
  [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
  {M : MelroseBCalculus X Phase Dist BdryDist} {ℛ : Set Phase} {𝓜 : Set (Dist →ₗ[ℂ] Dist)}
  {modulePow : ℕ → Set (Dist →ₗ[ℂ] Dist)} {L : Dist →ₗ[ℂ] Dist} {threshold : ℝ}

/-- Infinite-order radial module regularity: if $U \supseteq \mathcal{R}$ is open, $L u$ has no
wavefront on $U$ at all orders, and $u$ has no wavefront on $U \setminus \mathcal{R}$ at all
orders, then for every $m'$ with $m' + \ell < \mathrm{threshold}$, every $k \in \mathbb{N}$, and
every $A \in \mathcal{M}^k$, $A u$ has no order-$m'$ wavefront at $\mathcal{R}$. -/
theorem arbitrary_order_of_punctured [HasBulkRadialModuleRegularity M ℛ 𝓜 modulePow L threshold]
    {U : Set Phase} (hUopen : IsOpen U) (hU : ℛ ⊆ U) {m' ℓ : ℝ} (hthresh : m' + ℓ < threshold)
    {u : Dist}
    (hLu : ∀ m : ℝ, Disjoint (M.constBWavefrontSet m ℓ (L u)) U)
    (hu_punc : ∀ m : ℝ, Disjoint (M.constBWavefrontSet m ℓ u) (U \ ℛ))
    (k : ℕ) {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ modulePow k) :
    Disjoint (M.constBWavefrontSet m' ℓ (A u)) ℛ :=
  HasBulkRadialModuleRegularity.disjoint_radialSet_of_punctured (M := M) (𝓜 := 𝓜)
    (modulePow := modulePow) (L := L) (threshold := threshold) hUopen hU (m' + (k : ℝ)) m' ℓ k
    le_rfl hthresh u (hLu (m' + (k : ℝ))) (hu_punc (m' + (k : ℝ))) hA

/-- Specialization of `HasBulkRadialModuleRegularity` from an arbitrary $\mathcal{M}$-closed
filtration `modulePow` to the minimal $k$-fold monomial family `opSetPow 𝓜 k`. -/
theorem disjoint_radialSet_of_opSetPow [HasBulkRadialModuleRegularity M ℛ 𝓜 modulePow L threshold]
    {U : Set Phase} (hUopen : IsOpen U) (hU : ℛ ⊆ U) {m m' ℓ : ℝ} {k : ℕ}
    (hm : m' + (k : ℝ) ≤ m) (hthresh : m' + ℓ < threshold) {u : Dist}
    (hLu : Disjoint (M.constBWavefrontSet m ℓ (L u)) U)
    (hu_punc : Disjoint (M.constBWavefrontSet m ℓ u) (U \ ℛ))
    {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ opSetPow 𝓜 k) :
    Disjoint (M.constBWavefrontSet m' ℓ (A u)) ℛ :=
  HasBulkRadialModuleRegularity.disjoint_radialSet_of_punctured (M := M) (𝓜 := 𝓜)
    (modulePow := modulePow) (L := L) (threshold := threshold) hUopen hU m m' ℓ k hm hthresh u
    hLu hu_punc
    (opSetPow_subset_of_id_of_comp
      (HasBulkRadialModuleRegularity.id_mem_modulePow_zero (M := M) (ℛ := ℛ) (𝓜 := 𝓜)
        (modulePow := modulePow) (L := L) (threshold := threshold))
      (fun j _ hB _ hC ↦
        HasBulkRadialModuleRegularity.comp_mem_modulePow_succ (M := M) (ℛ := ℛ) (𝓜 := 𝓜)
          (modulePow := modulePow) (L := L) (threshold := threshold) j hB hC)
      k hA)

/-- Composite $(j + k)$-fold monomial regularity: if $A \in \mathrm{opSetPow}\,\mathcal{M}\,j$,
$B \in \mathrm{opSetPow}\,\mathcal{M}\,k$, $m' + j + k \le m$, and $m' + \ell <
\mathrm{threshold}$, punctured order-$m$ regularity on an open neighborhood
$U \supseteq \mathcal{R}$ implies order-$m'$ regularity of $(A \circ B) u$ at $\mathcal{R}$. -/
theorem comp_disjoint_radialSet_of_punctured
    [HasBulkRadialModuleRegularity M ℛ 𝓜 modulePow L threshold]
    {U : Set Phase} (hUopen : IsOpen U) (hU : ℛ ⊆ U) {m m' ℓ : ℝ} {j k : ℕ}
    (hm : m' + (j : ℝ) + (k : ℝ) ≤ m) (hthresh : m' + ℓ < threshold) {u : Dist}
    (hLu : Disjoint (M.constBWavefrontSet m ℓ (L u)) U)
    (hu_punc : Disjoint (M.constBWavefrontSet m ℓ u) (U \ ℛ))
    {A B : Dist →ₗ[ℂ] Dist} (hA : A ∈ opSetPow 𝓜 j) (hB : B ∈ opSetPow 𝓜 k) :
    Disjoint (M.constBWavefrontSet m' ℓ ((A.comp B) u)) ℛ := by
  have hcast : m' + ((j + k : ℕ) : ℝ) ≤ m := by push_cast; linarith
  exact disjoint_radialSet_of_opSetPow (M := M) (𝓜 := 𝓜) (modulePow := modulePow) (L := L)
    (threshold := threshold) hUopen hU hcast hthresh hLu hu_punc (comp_mem_opSetPow_add hA hB)

/-- Full open-neighborhood module regularity: combining radial module regularity at $\mathcal{R}$
with $\mathrm{b}$-microlocality (`M.bWavefrontSet_op_subset`) for $A \in \mathrm{opSetPow}\,
\mathcal{M}\,k \subseteq \Psi_{\mathrm{b}}^k$ upgrades regularity on $\mathcal{R}$ to
$\mathrm{WF}_{\mathrm{b}}^{m', \ell}(A u) \cap U = \emptyset$ across the entire open
neighborhood $U$. -/
theorem disjoint_nhd_of_opSetPow [HasBulkRadialModuleRegularity M ℛ 𝓜 modulePow L threshold]
    {U : Set Phase} (hUopen : IsOpen U) (hU : ℛ ⊆ U) {m m' ℓ : ℝ} {k : ℕ}
    (hm : m' + (k : ℝ) ≤ m) (hthresh : m' + ℓ < threshold) {u : Dist}
    (hLu : Disjoint (M.constBWavefrontSet m ℓ (L u)) U)
    (hu_punc : Disjoint (M.constBWavefrontSet m ℓ u) (U \ ℛ))
    {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ opSetPow 𝓜 k) :
    Disjoint (M.constBWavefrontSet m' ℓ (A u)) U := by
  have hrad := disjoint_radialSet_of_opSetPow (M := M) (𝓜 := 𝓜) (modulePow := modulePow) (L := L)
    (threshold := threshold) hUopen hU hm hthresh hLu hu_punc hA
  have hA_psi : A ∈ M.psiBOp (k : ℝ) :=
    opSetPow_subset_psiBOp M (IsRadialTestModule.subset_psiBOp_one (M := M) (ℛ := ℛ) (𝓜 := 𝓜))
      k hA
  refine Set.disjoint_left.mpr fun q hwf hqU ↦ ?_
  by_cases hqR : q ∈ ℛ
  · exact Set.disjoint_left.mp hrad hwf hqR
  · have hmono :
        q ∈ M.bWavefrontSet (fun q' ↦ MelroseBCalculus.constOrder m q' - (k : ℝ)) ℓ (A u) :=
      M.mem_bWavefrontSet_mono le_rfl (by
        simp only [MelroseBCalculus.constOrder_apply]
        linarith) hwf
    have hsub := M.bWavefrontSet_op_subset hA_psi (MelroseBCalculus.constOrder m) ℓ u hmono
    exact Set.disjoint_left.mp hu_punc hsub.1 ⟨hqU, hqR⟩

/-- Infinite-order full-neighborhood regularity for `opSetPow 𝓜 k`: if $L u$ has no wavefront on
the open neighborhood $U \supseteq \mathcal{R}$ at all orders and $u$ has no wavefront on
$U \setminus \mathcal{R}$ at all orders, then every $A \in \mathcal{M}^k$ satisfies
$\mathrm{WF}_{\mathrm{b}}^{m', \ell}(A u) \cap U = \emptyset$ whenever $m' + \ell <
\mathrm{threshold}$. -/
theorem arbitrary_order_nhd_of_opSetPow [HasBulkRadialModuleRegularity M ℛ 𝓜 modulePow L threshold]
    {U : Set Phase} (hUopen : IsOpen U) (hU : ℛ ⊆ U) {m' ℓ : ℝ} (hthresh : m' + ℓ < threshold)
    {u : Dist}
    (hLu : ∀ m : ℝ, Disjoint (M.constBWavefrontSet m ℓ (L u)) U)
    (hu_punc : ∀ m : ℝ, Disjoint (M.constBWavefrontSet m ℓ u) (U \ ℛ))
    (k : ℕ) {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ opSetPow 𝓜 k) :
    Disjoint (M.constBWavefrontSet m' ℓ (A u)) U :=
  disjoint_nhd_of_opSetPow (M := M) (𝓜 := 𝓜) (modulePow := modulePow) (L := L)
    (threshold := threshold) hUopen hU le_rfl hthresh (hLu (m' + (k : ℝ)))
    (hu_punc (m' + (k : ℝ))) hA

/-- Left $\Psi_{\mathrm{b}}^0$-module action preserves full-neighborhood radial regularity: if
$B \in \Psi_{\mathrm{b}}^0$ and $A \in \mathcal{M}^{k + 1}$, then $(B \circ A) u$ has no
order-$m'$ wavefront on $U$. -/
theorem psiBOp_zero_comp_disjoint_nhd [HasBulkRadialModuleRegularity M ℛ 𝓜 modulePow L threshold]
    {U : Set Phase} (hUopen : IsOpen U) (hU : ℛ ⊆ U) {m m' ℓ : ℝ} {k : ℕ}
    (hm : m' + ((k + 1 : ℕ) : ℝ) ≤ m) (hthresh : m' + ℓ < threshold) {u : Dist}
    (hLu : Disjoint (M.constBWavefrontSet m ℓ (L u)) U)
    (hu_punc : Disjoint (M.constBWavefrontSet m ℓ u) (U \ ℛ))
    {B A : Dist →ₗ[ℂ] Dist} (hB : B ∈ M.psiBOp 0) (hA : A ∈ opSetPow 𝓜 (k + 1)) :
    Disjoint (M.constBWavefrontSet m' ℓ ((B.comp A) u)) U :=
  disjoint_nhd_of_opSetPow (M := M) (𝓜 := 𝓜) (modulePow := modulePow) (L := L)
    (threshold := threshold) hUopen hU hm hthresh hLu hu_punc
    (IsRadialTestModule.psiBOp_zero_comp_mem_opSetPow (M := M) (ℛ := ℛ) hB hA)

/-- Commutator regularity in a Lie-closed radial test module: for $A, B \in \mathcal{M}$, the
commutator $[A, B]$ belongs to $\mathcal{M}$ and hence satisfies full-neighborhood order-$m'$
regularity whenever $m' + 1 \le m$ and $m' + \ell < \mathrm{threshold}$. -/
theorem comm_disjoint_nhd [HasBulkRadialModuleRegularity M ℛ 𝓜 modulePow L threshold]
    {U : Set Phase} (hUopen : IsOpen U) (hU : ℛ ⊆ U) {m m' ℓ : ℝ}
    (hm : m' + 1 ≤ m) (hthresh : m' + ℓ < threshold) {u : Dist}
    (hLu : Disjoint (M.constBWavefrontSet m ℓ (L u)) U)
    (hu_punc : Disjoint (M.constBWavefrontSet m ℓ u) (U \ ℛ))
    {A B : Dist →ₗ[ℂ] Dist} (hA : A ∈ 𝓜) (hB : B ∈ 𝓜) :
    Disjoint (M.constBWavefrontSet m' ℓ ((A.comp B - B.comp A) u)) U :=
  disjoint_nhd_of_opSetPow (M := M) (𝓜 := 𝓜) (modulePow := modulePow) (L := L)
    (threshold := threshold) hUopen hU (by simpa only [Nat.cast_one] using hm) hthresh hLu hu_punc
    ((mem_opSetPow_one_iff 𝓜 _).mpr (IsRadialTestModule.comm_mem (M := M) (ℛ := ℛ) hA hB))

end HasBulkRadialModuleRegularity

end BulkRadialTestModules

section CompressedConePropagation

/-- Incoming compressed-ray region $\{q \in \mathrm{Phase} \mid 0 < \xi(q)\}$. -/
@[expose] def incomingConeRegion {Phase : Type*} (ξ : Phase → ℝ) : Set Phase :=
  {q : Phase | 0 < ξ q}

/-- Membership in `incomingConeRegion ξ` holds if and only if $0 < \xi(q)$. -/
@[simp, grind =] lemma mem_incomingConeRegion_iff {Phase : Type*} (ξ : Phase → ℝ) (q : Phase) :
    q ∈ incomingConeRegion ξ ↔ 0 < ξ q := Iff.rfl

/-- Conic pole zero-frequency locus $\{q \in \mathrm{Phase} \mid \xi(q) = 0\}$. -/
@[expose] def poleConeLocus {Phase : Type*} (ξ : Phase → ℝ) : Set Phase :=
  {q : Phase | ξ q = 0}

/-- Membership in `poleConeLocus ξ` holds if and only if $\xi(q) = 0$. -/
@[simp, grind =] lemma mem_poleConeLocus_iff {Phase : Type*} (ξ : Phase → ℝ) (q : Phase) :
    q ∈ poleConeLocus ξ ↔ ξ q = 0 := Iff.rfl

/-- Outgoing compressed-ray region $\{q \in \mathrm{Phase} \mid \xi(q) < 0\}$. -/
@[expose] def outgoingConeRegion {Phase : Type*} (ξ : Phase → ℝ) : Set Phase :=
  {q : Phase | ξ q < 0}

/-- Membership in `outgoingConeRegion ξ` holds if and only if $\xi(q) < 0$. -/
@[simp, grind =] lemma mem_outgoingConeRegion_iff {Phase : Type*} (ξ : Phase → ℝ) (q : Phase) :
    q ∈ outgoingConeRegion ξ ↔ ξ q < 0 := Iff.rfl

/-- Disjointness of the incoming compressed-ray region and the pole zero-frequency locus. -/
theorem disjoint_incoming_poleConeLocus {Phase : Type*} (ξ : Phase → ℝ) :
    Disjoint (incomingConeRegion ξ) (poleConeLocus ξ) := by
  refine Set.disjoint_left.mpr fun q hpos hzero ↦ ?_
  rw [mem_incomingConeRegion_iff] at hpos
  rw [mem_poleConeLocus_iff] at hzero
  exact hpos.ne' hzero

/-- Disjointness of the incoming and outgoing compressed-ray regions. -/
theorem disjoint_incoming_outgoingConeRegion {Phase : Type*} (ξ : Phase → ℝ) :
    Disjoint (incomingConeRegion ξ) (outgoingConeRegion ξ) := by
  refine Set.disjoint_left.mpr fun q hpos hneg ↦ ?_
  rw [mem_incomingConeRegion_iff] at hpos
  rw [mem_outgoingConeRegion_iff] at hneg
  exact (hpos.trans hneg).false

/-- Disjointness of the pole zero-frequency locus and the outgoing compressed-ray region. -/
theorem disjoint_poleConeLocus_outgoing {Phase : Type*} (ξ : Phase → ℝ) :
    Disjoint (poleConeLocus ξ) (outgoingConeRegion ξ) := by
  refine Set.disjoint_left.mpr fun q hzero hneg ↦ ?_
  rw [mem_poleConeLocus_iff] at hzero
  rw [mem_outgoingConeRegion_iff] at hneg
  exact hneg.ne hzero

/-- Trichotomy partition: the incoming, pole, and outgoing frequency loci cover `Phase`. -/
theorem incoming_union_pole_union_outgoing {Phase : Type*} (ξ : Phase → ℝ) :
    incomingConeRegion ξ ∪ poleConeLocus ξ ∪ outgoingConeRegion ξ = Set.univ := by
  refine Set.eq_univ_of_forall fun q ↦ ?_
  rcases lt_trichotomy (ξ q) 0 with hneg | hzero | hpos
  · exact Or.inr hneg
  · exact Or.inl (Or.inr hzero)
  · exact Or.inl (Or.inl hpos)

/-- Axiomatic Melrose--Wunsch diffractive propagation interface for $\mathrm{b}$-singularities
across a conic pole set `poleSet` inside a compressed characteristic set `dotSigma` on a
topological phase space `Phase`.

Because `MelroseBCalculus` does not internally encode metric conic geometry, cotangent symplectic
dynamics, or positive-commutator estimates, this class packages compressed-characteristic
confinement, wavefront closedness, and incoming-to-pole diffractive propagation as an abstract
microlocal interface. -/
class HasSingularConePropagation {X Phase Dist BdryDist : Type*} [TopologicalSpace Phase]
    [AddCommGroup Dist] [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) (dotSigma poleSet : Set Phase)
    (radialFreqRatio : Phase → ℝ) (𝒮 : Set Dist) : Prop where
  /-- Containment $Q_{\mathrm{pole}} \subseteq \dot{\Sigma}$ of the conic pole set. -/
  poleSet_subset_compressedCharSet : poleSet ⊆ dotSigma
  /-- Vanishing $\hat{\xi} = 0$ of the radial frequency ratio along `poleSet`. -/
  poleSet_subset_poleConeLocus : poleSet ⊆ poleConeLocus radialFreqRatio
  /-- Closedness of every solution's constant-order $\mathrm{b}$-wavefront set in `Phase`. -/
  isClosed_constBWavefrontSet : ∀ ⦃u : Dist⦄, u ∈ 𝒮 → ∀ m ℓ : ℝ,
    IsClosed (M.constBWavefrontSet m ℓ u)
  /-- Confinement $\mathrm{WF}_{\mathrm{b}}^{m, \ell}(u) \subseteq \dot{\Sigma}$ for all $u \in
  \mathcal{S}$. -/
  constBWavefrontSet_subset : ∀ ⦃u : Dist⦄, u ∈ 𝒮 → ∀ m ℓ : ℝ,
    M.constBWavefrontSet m ℓ u ⊆ dotSigma
  /-- Incoming-to-pole diffractive propagation: absence of incoming $\mathrm{b}$-wavefront on an
  open neighborhood $U \supseteq Q_{\mathrm{pole}}$ eliminates wavefront at $Q_{\mathrm{pole}}$. -/
  disjoint_pole_of_incoming : ∀ ⦃u : Dist⦄, u ∈ 𝒮 → ∀ (m ℓ : ℝ) ⦃U : Set Phase⦄,
    IsOpen U → poleSet ⊆ U →
      Disjoint (U ∩ incomingConeRegion radialFreqRatio) (M.constBWavefrontSet m ℓ u) →
      Disjoint poleSet (M.constBWavefrontSet m ℓ u)

/-- Unfolding characterization of `HasSingularConePropagation M dotSigma poleSet radialFreqRatio 𝒮`
into pole containment, wavefront closedness and confinement, and incoming-to-pole propagation. -/
@[grind =]
lemma hasSingularConePropagation_iff {X Phase Dist BdryDist : Type*} [TopologicalSpace Phase]
    [AddCommGroup Dist] [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) (dotSigma poleSet : Set Phase)
    (radialFreqRatio : Phase → ℝ) (𝒮 : Set Dist) :
    HasSingularConePropagation M dotSigma poleSet radialFreqRatio 𝒮 ↔
      poleSet ⊆ dotSigma ∧
      poleSet ⊆ poleConeLocus radialFreqRatio ∧
      (∀ ⦃u : Dist⦄, u ∈ 𝒮 → ∀ m ℓ : ℝ, IsClosed (M.constBWavefrontSet m ℓ u)) ∧
      (∀ ⦃u : Dist⦄, u ∈ 𝒮 → ∀ m ℓ : ℝ, M.constBWavefrontSet m ℓ u ⊆ dotSigma) ∧
      ∀ ⦃u : Dist⦄, u ∈ 𝒮 → ∀ (m ℓ : ℝ) ⦃U : Set Phase⦄,
        IsOpen U → poleSet ⊆ U →
          Disjoint (U ∩ incomingConeRegion radialFreqRatio) (M.constBWavefrontSet m ℓ u) →
          Disjoint poleSet (M.constBWavefrontSet m ℓ u) :=
  ⟨fun h ↦ ⟨h.poleSet_subset_compressedCharSet, h.poleSet_subset_poleConeLocus,
    h.isClosed_constBWavefrontSet, h.constBWavefrontSet_subset, h.disjoint_pole_of_incoming⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace HasSingularConePropagation

variable {X Phase Dist BdryDist : Type*} [TopologicalSpace Phase] [AddCommGroup Dist]
  [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
  {M : MelroseBCalculus X Phase Dist BdryDist} {dotSigma poleSet : Set Phase}
  {radialFreqRatio : Phase → ℝ} {𝒮 : Set Dist}

/-- Off-characteristic regularity: any subset $W \subseteq \mathrm{Phase}$ disjoint from the
compressed characteristic set $\dot{\Sigma}$ is disjoint from
$\mathrm{WF}_{\mathrm{b}}^{m, \ell}(u)$ for every $u \in \mathcal{S}$. -/
theorem disjoint_of_disjoint_compressedCharSet
    [HasSingularConePropagation M dotSigma poleSet radialFreqRatio 𝒮]
    {u : Dist} (hu : u ∈ 𝒮) (m ℓ : ℝ) {W : Set Phase} (hW : Disjoint W dotSigma) :
    Disjoint W (M.constBWavefrontSet m ℓ u) :=
  hW.mono_right (HasSingularConePropagation.constBWavefrontSet_subset (M := M)
    (poleSet := poleSet) (radialFreqRatio := radialFreqRatio) hu m ℓ)

/-- Punctured incoming-to-pole propagation: because $\hat{\xi} = 0$ on $Q_{\mathrm{pole}}$, the
incoming region is disjoint from $Q_{\mathrm{pole}}$, so absence of incoming wavefront on the
punctured open neighborhood $(U \setminus Q_{\mathrm{pole}}) \cap \mathcal{I}_+$ suffices to
eliminate wavefront at $Q_{\mathrm{pole}}$. -/
theorem disjoint_pole_of_punctured_incoming
    [HasSingularConePropagation M dotSigma poleSet radialFreqRatio 𝒮]
    {u : Dist} (hu : u ∈ 𝒮) {m ℓ : ℝ} {U : Set Phase} (hU : IsOpen U) (hpole : poleSet ⊆ U)
    (hin : Disjoint ((U \ poleSet) ∩ incomingConeRegion radialFreqRatio)
      (M.constBWavefrontSet m ℓ u)) :
    Disjoint poleSet (M.constBWavefrontSet m ℓ u) := by
  refine HasSingularConePropagation.disjoint_pole_of_incoming (M := M) (dotSigma := dotSigma)
    (poleSet := poleSet) (radialFreqRatio := radialFreqRatio) (𝒮 := 𝒮) hu m ℓ hU hpole ?_
  refine Set.disjoint_left.mpr fun q hq hwf ↦ ?_
  rcases hq with ⟨hqU, hqin⟩
  have hnot_pole : q ∉ poleSet := fun hqp ↦
    Set.disjoint_left.mp (disjoint_incoming_poleConeLocus radialFreqRatio) hqin
      (HasSingularConePropagation.poleSet_subset_poleConeLocus (M := M) (dotSigma := dotSigma)
        (𝒮 := 𝒮) hqp)
  exact Set.disjoint_left.mp hin ⟨⟨hqU, hnot_pole⟩, hqin⟩ hwf

/-- Open-neighborhood regularity from closedness of $\mathrm{WF}_{\mathrm{b}}^{m, \ell}(u)$:
absence of incoming wavefront on an open neighborhood $U \supseteq Q_{\mathrm{pole}}$ yields an
open neighborhood $V \subseteq U$ of $Q_{\mathrm{pole}}$ disjoint from the entire wavefront set
$\mathrm{WF}_{\mathrm{b}}^{m, \ell}(u)$ (and in particular from its outgoing cone trace). -/
theorem disjoint_outgoing_of_isClosed
    [HasSingularConePropagation M dotSigma poleSet radialFreqRatio 𝒮]
    {u : Dist} (hu : u ∈ 𝒮) {m ℓ : ℝ} {U : Set Phase} (hU : IsOpen U) (hpole : poleSet ⊆ U)
    (hin : Disjoint (U ∩ incomingConeRegion radialFreqRatio) (M.constBWavefrontSet m ℓ u)) :
    ∃ V : Set Phase, IsOpen V ∧ V ⊆ U ∧ poleSet ⊆ V ∧
      Disjoint V (M.constBWavefrontSet m ℓ u) := by
  have hpole_disj :=
    HasSingularConePropagation.disjoint_pole_of_incoming (M := M) (dotSigma := dotSigma)
      hu m ℓ hU hpole hin
  have hclosed :=
    HasSingularConePropagation.isClosed_constBWavefrontSet (M := M) (dotSigma := dotSigma)
      (poleSet := poleSet) (radialFreqRatio := radialFreqRatio) hu m ℓ
  refine ⟨U \ M.constBWavefrontSet m ℓ u, hU.sdiff hclosed, Set.sdiff_subset, ?_, ?_⟩
  · intro q hq
    exact ⟨hpole hq, Set.disjoint_left.mp hpole_disj hq⟩
  · exact Set.disjoint_left.mpr fun q ⟨_, hnot⟩ hwf ↦ hnot hwf

/-- Compressed-characteristic localization: under the incoming-regularity hypothesis on an open
neighborhood $U \supseteq Q_{\mathrm{pole}}$, there exists an open neighborhood $V \subseteq U$ of
$Q_{\mathrm{pole}}$ such that $\mathrm{WF}_{\mathrm{b}}^{m, \ell}(u) \subseteq \dot{\Sigma}
\setminus V$. -/
theorem constBWavefrontSet_subset_compressedCharSet_sdiff
    [HasSingularConePropagation M dotSigma poleSet radialFreqRatio 𝒮]
    {u : Dist} (hu : u ∈ 𝒮) {m ℓ : ℝ} {U : Set Phase} (hU : IsOpen U) (hpole : poleSet ⊆ U)
    (hin : Disjoint (U ∩ incomingConeRegion radialFreqRatio) (M.constBWavefrontSet m ℓ u)) :
    ∃ V : Set Phase, IsOpen V ∧ V ⊆ U ∧ poleSet ⊆ V ∧
      M.constBWavefrontSet m ℓ u ⊆ dotSigma \ V := by
  obtain ⟨V, hVopen, hVU, hpoleV, hVdisj⟩ :=
    disjoint_outgoing_of_isClosed (M := M) (dotSigma := dotSigma) hu hU hpole hin
  refine ⟨V, hVopen, hVU, hpoleV, fun q hwf ↦ ⟨?_, ?_⟩⟩
  · exact HasSingularConePropagation.constBWavefrontSet_subset (M := M)
      (poleSet := poleSet) (radialFreqRatio := radialFreqRatio) hu m ℓ hwf
  · exact Set.disjoint_left.mp hVdisj.symm hwf

end HasSingularConePropagation

end CompressedConePropagation

section ConsistencyChecks

private noncomputable def seqDiagOp (φ : ℕ → ℂ) : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) where
  toFun u := u.sum fun n c ↦ Finsupp.single n (φ n * c)
  map_add' u v := by
    ext n
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.sum_apply]
    rw [Finsupp.sum_add_index' (by intro m; simp) (by intro m a b; simp [mul_add])]
  map_smul' a u := by
    ext n
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum_apply]
    rw [Finsupp.sum_smul_index' (by intro m; simp), Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Finsupp.single_apply]
    split_ifs <;> ring

private lemma seqDiagOp_apply (φ : ℕ → ℂ) (u : ℕ →₀ ℂ) (n : ℕ) :
    seqDiagOp φ u n = φ n * u n := by
  classical
  change (u.sum fun m c ↦ Finsupp.single m (φ m * c)) n = φ n * u n
  rw [Finsupp.sum_apply]
  simp only [Finsupp.sum, Finsupp.single_apply]
  by_cases hn : n ∈ u.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [hmn]
    · intro hnot; exact False.elim (hnot hn)
  · rw [Finsupp.notMem_support_iff.mp hn, mul_zero]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
      simp [hmn]

private noncomputable def seqTwoRegimeOp (c₀ c₁ : ℂ) : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  seqDiagOp (fun n ↦ if Even n then c₀ else c₁)

private lemma seqTwoRegimeOp_apply (c₀ c₁ : ℂ) (u : ℕ →₀ ℂ) (n : ℕ) :
    seqTwoRegimeOp c₀ c₁ u n = (if Even n then c₀ else c₁) * u n :=
  seqDiagOp_apply _ u n

private def IsSeqTwoRegime (A : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) : Prop :=
  ∃ c₀ c₁ : ℂ, A = seqTwoRegimeOp c₀ c₁

private lemma IsSeqTwoRegime.apply_eq {A : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)} (hA : IsSeqTwoRegime A)
    (u : ℕ →₀ ℂ) (n : ℕ) :
    A u n = (if Even n then A (Finsupp.single 0 1) 0 else A (Finsupp.single 1 1) 1) * u n := by
  rcases hA with ⟨c₀, c₁, rfl⟩
  have h0 : seqTwoRegimeOp c₀ c₁ (Finsupp.single 0 1) 0 = c₀ := by
    rw [seqTwoRegimeOp_apply]; simp
  have h1 : seqTwoRegimeOp c₀ c₁ (Finsupp.single 1 1) 1 = c₁ := by
    rw [seqTwoRegimeOp_apply]; simp
  rw [h0, h1, seqTwoRegimeOp_apply]

private lemma IsSeqTwoRegime.comm_eq_zero {A B : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)}
    (hA : IsSeqTwoRegime A) (hB : IsSeqTwoRegime B) : A.comp B - B.comp A = 0 := by
  rcases hA with ⟨a₀, a₁, rfl⟩
  rcases hB with ⟨b₀, b₁, rfl⟩
  refine LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_
  simp only [LinearMap.sub_apply, Finsupp.coe_sub, Pi.sub_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
  rw [seqTwoRegimeOp_apply, seqTwoRegimeOp_apply, seqTwoRegimeOp_apply, seqTwoRegimeOp_apply]
  split_ifs <;> ring

private noncomputable def seqTwoRegimeSubmodule :
    Submodule ℂ ((ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) where
  carrier := {A | IsSeqTwoRegime A}
  zero_mem' := ⟨0, 0, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by simp [seqTwoRegimeOp_apply]⟩
  add_mem' := by
    rintro A B ⟨a₀, a₁, rfl⟩ ⟨b₀, b₁, rfl⟩
    refine ⟨a₀ + b₀, a₁ + b₁, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_⟩
    simp only [LinearMap.add_apply, Finsupp.coe_add, Pi.add_apply, seqTwoRegimeOp_apply]
    split_ifs <;> ring
  smul_mem' := by
    rintro c A ⟨a₀, a₁, rfl⟩
    refine ⟨c * a₀, c * a₁, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_⟩
    simp only [LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      seqTwoRegimeOp_apply]
    split_ifs <;> ring

private noncomputable def seqTwoRegimeAdjoint :
    ((ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) →ₛₗ[starRingEnd ℂ] ((ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) where
  toFun A := seqTwoRegimeOp (starRingEnd ℂ (A (Finsupp.single 0 1) 0))
    (starRingEnd ℂ (A (Finsupp.single 1 1) 1))
  map_add' A B := LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by
    simp only [LinearMap.add_apply, Finsupp.coe_add, Pi.add_apply, map_add, seqTwoRegimeOp_apply]
    split_ifs <;> ring
  map_smul' c A := LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by
    simp only [LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
      seqTwoRegimeOp_apply]
    split_ifs <;> ring

private noncomputable def seqBdryAdjoint : (ℂ →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] (ℂ →ₗ[ℂ] ℂ) where
  toFun B := LinearMap.mulLeft ℂ (starRingEnd ℂ (B 1))
  map_add' A B := LinearMap.ext fun z ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.add_apply, map_add]; ring
  map_smul' c A := LinearMap.ext fun z ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul, map_mul]; ring

private noncomputable def seqConeMelrose (wfSet : (ℕ →₀ ℂ) → Set ℝ)
    (hwf0 : wfSet 0 = ∅)
    (hwfOp : ∀ ⦃A : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)⦄, IsSeqTwoRegime A →
      ∀ u : ℕ →₀ ℂ, wfSet (A u) ⊆ wfSet u) :
    MelroseBCalculus ℝ ℝ (ℕ →₀ ℂ) ℂ where
  baseProj q := q
  boundaryDefFun x := |x|
  psiBOp _ := seqTwoRegimeSubmodule
  formalAdjoint := seqTwoRegimeAdjoint
  scalarSymbolOps _ := seqTwoRegimeSubmodule
  principalSymbol _ A q := if |q| < 1 then A (Finsupp.single 0 1) 0 else A (Finsupp.single 1 1) 1
  bPoissonBracket _ _ _ := 0
  operatorMicrosupport _ := Set.univ
  normalOp A := LinearMap.mulLeft ℂ (A (Finsupp.single 0 1) 0)
  mellinNormalOp A _ := LinearMap.mulLeft ℂ (A (Finsupp.single 0 1) 0)
  bdryFormalAdjoint := seqBdryAdjoint
  bSobolevNorm _ _ := 0
  bWavefrontSet _ _ u := wfSet u
  boundaryDefFun_nonneg := abs_nonneg
  id_mem_psiBOp := ⟨1, 1, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by
    rw [seqTwoRegimeOp_apply]; split_ifs <;> simp⟩
  psiBOp_mono _ _ _ := le_rfl
  comp_mem_psiBOp {_ _ _ _} hA hB := by
    rcases hA with ⟨a₀, a₁, rfl⟩
    rcases hB with ⟨b₀, b₁, rfl⟩
    refine ⟨a₀ * b₀, a₁ * b₁, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_⟩
    simp only [LinearMap.comp_apply, seqTwoRegimeOp_apply]
    split_ifs <;> ring
  formalAdjoint_mem_psiBOp _ _ _ := ⟨_, _, rfl⟩
  scalarSymbolOps_le_psiBOp _ := le_rfl
  principalSymbol_id q := by simp only [LinearMap.id_apply]; split_ifs <;> simp
  principalSymbol_add _ _ _ _ _ q := by
    simp only [LinearMap.add_apply, Finsupp.coe_add, Pi.add_apply]; split_ifs <;> rfl
  principalSymbol_smul _ _ _ _ q := by
    simp only [LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> rfl
  principalSymbol_comp _ _ _ _ hA _ q := by
    simp only [LinearMap.comp_apply]
    by_cases hq : |q| < 1
    · simp only [hq, ↓reduceIte]
      rw [hA.apply_eq _ 0]
      simp
    · simp only [hq, ↓reduceIte]
      rw [hA.apply_eq _ 1]
      simp
  principalSymbol_formalAdjoint _ _ _ q := by
    simp only [seqTwoRegimeAdjoint, LinearMap.coe_mk, AddHom.coe_mk]
    rw [seqTwoRegimeOp_apply, seqTwoRegimeOp_apply]
    simp only [show Even 0 by decide, ↓reduceIte, Nat.not_even_one, Finsupp.single_eq_same,
      mul_one]
    split_ifs <;> rfl
  comm_mem_psiBOp _ _ _ _ hA hB := by
    rw [hA.comm_eq_zero hB]; exact seqTwoRegimeSubmodule.zero_mem
  principalSymbol_comm _ _ _ _ hA hB _ := by
    rw [hA.comm_eq_zero hB]; simp
  operatorMicrosupport_comp_subset _ _ _ _ _ _ _ _ := ⟨trivial, trivial⟩
  normalOp_id := LinearMap.ext fun _ ↦ by simp
  normalOp_mul _ _ _ _ hA _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.comp_apply]
    rw [hA.apply_eq _ 0]
    simp [mul_assoc]
  mellinNormalOp_id _ := LinearMap.ext fun _ ↦ by simp
  mellinNormalOp_mul _ _ _ _ hA _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.comp_apply]
    rw [hA.apply_eq _ 0]
    simp [mul_assoc]
  mellinNormalOp_formalAdjoint _ _ _ _ := LinearMap.ext fun _ ↦ by
    simp [seqTwoRegimeAdjoint, seqBdryAdjoint, seqTwoRegimeOp_apply]
  bijective_bdryFormalAdjoint_iff B := by
    constructor
    · intro hbij
      have h0 : starRingEnd ℂ (B 1) ≠ 0 := fun hz ↦ by
        have h10 : seqBdryAdjoint B 1 = seqBdryAdjoint B 0 := by simp [seqBdryAdjoint, hz]
        exact one_ne_zero (hbij.injective h10)
      have hB1 : B 1 ≠ 0 := fun hz ↦ h0 (by simp [hz])
      have hB_eq : B = LinearMap.mulLeft ℂ (B 1) := LinearMap.ext fun z ↦ by
        rw [← mul_one z, ← smul_eq_mul, B.map_smul, smul_eq_mul, LinearMap.mulLeft_apply,
          mul_comm, smul_eq_mul, mul_one]
      rw [hB_eq]
      exact ⟨fun x y hxy ↦ mul_left_cancel₀ hB1 hxy,
        fun y ↦ ⟨y / B 1, by simp [mul_div_cancel₀ _ hB1]⟩⟩
    · intro hbij
      have hB1 : B 1 ≠ 0 := fun hz ↦ one_ne_zero (hbij.injective (by simp [hz]))
      have hs1 : starRingEnd ℂ (B 1) ≠ 0 := fun hz ↦ hB1 (by simpa using congr_arg star hz)
      change Function.Bijective (LinearMap.mulLeft ℂ (starRingEnd ℂ (B 1)))
      exact ⟨fun x y hxy ↦ mul_left_cancel₀ hs1 hxy,
        fun y ↦ ⟨y / starRingEnd ℂ (B 1), by simp [mul_div_cancel₀ _ hs1]⟩⟩
  bSobolevNorm_mono _ _ _ _ _ _ _ := le_rfl
  bSobolevNorm_op_le _ _ _ _ _ := ⟨0, le_rfl, fun _ ↦ by simp⟩
  bWavefrontSet_zero _ _ := hwf0
  mem_bWavefrontSet_mono _ _ _ _ _ _ _ _ h := h
  bWavefrontSet_op_subset _ _ hA _ _ u _ hq := ⟨hwfOp hA u hq, trivial⟩

private noncomputable def seqWeightOp : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  seqDiagOp (fun n ↦ ((1 + (n : ℝ) : ℝ) : ℂ))

private lemma isSeqTwoRegime_of_mem_opSetPow
    {𝓜 : Set ((ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ))} (h𝓜 : ∀ A ∈ 𝓜, IsSeqTwoRegime A) :
    ∀ {k : ℕ} {T : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)}, T ∈ opSetPow 𝓜 k → IsSeqTwoRegime T
  | 0, _, hT => by
    rw [mem_opSetPow_zero_iff] at hT
    subst hT
    exact ⟨1, 1, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by
      rw [seqTwoRegimeOp_apply]; split_ifs <;> simp⟩
  | k + 1, _, ⟨A, hA, B, hB, rfl⟩ => by
    rcases h𝓜 A hA with ⟨a₀, a₁, rfl⟩
    rcases isSeqTwoRegime_of_mem_opSetPow h𝓜 hB with ⟨b₀, b₁, rfl⟩
    refine ⟨a₀ * b₀, a₁ * b₁, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_⟩
    simp only [LinearMap.comp_apply, seqTwoRegimeOp_apply]
    split_ifs <;> ring

-- Positive non-vacuity check for `IsRadialTestModule` and `HasBulkRadialModuleRegularity`
-- on `(ℝ, ℝ, ℕ →₀ ℂ, ℂ)` with standard topology on `ℝ`, `ℛ = {0}`, `threshold = 1 / 2`,
-- nontrivial left `Ψ_b^0`-module `𝓜`, and `L = seqWeightOp ≠ LinearMap.id`.
example :
    ∃ (X Phase Dist BdryDist : Type) (_ : TopologicalSpace Phase) (_ : Nontrivial X)
      (_ : Nontrivial Phase) (_ : AddCommGroup Dist) (_ : Module ℂ Dist) (_ : Nontrivial Dist)
      (_ : AddCommGroup BdryDist) (_ : Module ℂ BdryDist) (_ : Nontrivial BdryDist)
      (M : MelroseBCalculus X Phase Dist BdryDist) (ℛ : Set Phase)
      (𝓜 : Set (Dist →ₗ[ℂ] Dist)) (L : Dist →ₗ[ℂ] Dist) (threshold : ℝ),
      ℛ.Nonempty ∧ (∃ A ∈ 𝓜, A ≠ 0) ∧ L ≠ LinearMap.id ∧
      IsRadialTestModule M ℛ 𝓜 ∧
      HasBulkRadialModuleRegularity M ℛ 𝓜 (opSetPow 𝓜) L threshold := by
  let wf : (ℕ →₀ ℂ) → Set ℝ := fun u ↦ {q : ℝ | |q| < 1 ∧ ∃ k : ℕ, u (2 * k) ≠ 0}
  have hwf0 : wf 0 = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hk⟩ ↦ hk rfl
  have hwfOp : ∀ ⦃A : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)⦄, IsSeqTwoRegime A →
      ∀ u : ℕ →₀ ℂ, wf (A u) ⊆ wf u := by
    rintro A hA u q ⟨hq, k, hk⟩
    rw [hA.apply_eq u (2 * k)] at hk
    exact ⟨hq, k, right_ne_zero_of_mul hk⟩
  let M := seqConeMelrose wf hwf0 hwfOp
  let 𝓜 : Set ((ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) := {A | ∃ c₁ : ℂ, A = seqTwoRegimeOp 0 c₁}
  have hmod : IsRadialTestModule M {0} 𝓜 := by
    rw [isRadialTestModule_iff]
    refine ⟨?_, ⟨0, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by simp [seqTwoRegimeOp_apply]⟩,
      ?_, ?_, ?_, ?_⟩
    · rintro A ⟨c₁, rfl⟩
      exact ⟨0, c₁, rfl⟩
    · rintro A B ⟨a₁, rfl⟩ ⟨b₁, rfl⟩
      refine ⟨a₁ + b₁, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_⟩
      simp only [LinearMap.add_apply, Finsupp.coe_add, Pi.add_apply, seqTwoRegimeOp_apply]
      split_ifs <;> ring
    · rintro B A ⟨b₀, b₁, rfl⟩ ⟨a₁, rfl⟩
      refine ⟨b₁ * a₁, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_⟩
      simp only [LinearMap.comp_apply, seqTwoRegimeOp_apply]
      split_ifs <;> ring
    · rintro A ⟨c₁, rfl⟩ q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      change (if |(0 : ℝ)| < 1 then seqTwoRegimeOp 0 c₁ (Finsupp.single 0 1) 0 else _) = 0
      simp [seqTwoRegimeOp_apply]
    · rintro A hA B hB
      rcases hA with ⟨a₁, rfl⟩
      rcases hB with ⟨b₁, rfl⟩
      rw [IsSeqTwoRegime.comm_eq_zero ⟨0, a₁, rfl⟩ ⟨0, b₁, rfl⟩]
      exact ⟨0, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by simp [seqTwoRegimeOp_apply]⟩
  refine ⟨ℝ, ℝ, ℕ →₀ ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    M, {0}, 𝓜, seqWeightOp, (1 / 2 : ℝ), ⟨0, rfl⟩, ⟨seqTwoRegimeOp 0 1, ⟨1, rfl⟩, ?_⟩,
    ?_, hmod, ?_⟩
  · intro h0
    have h1 : seqTwoRegimeOp 0 1 (Finsupp.single 1 1) 1 = 0 := by rw [h0]; simp
    simp [seqTwoRegimeOp_apply] at h1
  · intro hid
    have h1 : seqWeightOp (Finsupp.single 1 1) 1 =
        (LinearMap.id (R := ℂ) (Finsupp.single 1 1)) 1 :=
      congr_arg (fun T : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) ↦ T (Finsupp.single 1 1) 1) hid
    simp [seqWeightOp, seqDiagOp_apply] at h1
  · rw [hasBulkRadialModuleRegularity_iff]
    refine ⟨hmod, id_mem_opSetPow_zero 𝓜, fun k _ hA _ hB ↦ comp_mem_opSetPow_succ hA hB, ?_⟩
    intro U _ hU m m' ℓ k _ _ u hLu _ A hA
    refine Set.disjoint_left.mpr fun q hwf hrad ↦ ?_
    rw [Set.mem_singleton_iff] at hrad
    subst hrad
    have h0U : (0 : ℝ) ∈ U := hU rfl
    rcases hwf with ⟨_, j, hj⟩
    have hu0 : u (2 * j) = 0 := by
      by_contra hne
      have h0wf : (0 : ℝ) ∈ M.constBWavefrontSet m ℓ (seqWeightOp u) := by
        refine ⟨by norm_num, j, ?_⟩
        simp only [seqWeightOp, seqDiagOp_apply, ne_eq, mul_eq_zero, not_or]
        exact ⟨by norm_cast; omega, hne⟩
      exact Set.disjoint_left.mp hLu h0wf h0U
    have hAdiag := isSeqTwoRegime_of_mem_opSetPow (𝓜 := 𝓜) (fun _ ⟨c₁, hc⟩ ↦ ⟨0, c₁, hc⟩) hA
    rw [hAdiag.apply_eq u (2 * j), hu0, mul_zero] at hj
    exact hj rfl

-- Negative sharpness check: including `LinearMap.id` in `𝓜` refutes both `IsRadialTestModule`
-- and `HasBulkRadialModuleRegularity` at `ℛ = {0}`.
example :
    ∃ (M : MelroseBCalculus ℝ ℝ (ℕ →₀ ℂ) ℂ)
      (𝓜 : Set ((ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ))) (L : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)),
      ¬ IsRadialTestModule M {0} 𝓜 ∧
      ¬ HasBulkRadialModuleRegularity M {0} 𝓜 (opSetPow 𝓜) L (1 / 2) := by
  let wf : (ℕ →₀ ℂ) → Set ℝ := fun _ ↦ ∅
  let M := seqConeMelrose wf rfl (fun _ _ _ _ h ↦ h)
  refine ⟨M, {LinearMap.id}, seqWeightOp, ?_, ?_⟩
  · intro hmod
    have hsym := hmod.principalSymbol_eq_zero (Set.mem_singleton LinearMap.id)
      (Set.mem_singleton (0 : ℝ))
    change (if |(0 : ℝ)| < 1 then (LinearMap.id : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) (Finsupp.single 0 1) 0
      else _) = 0 at hsym
    simp at hsym
  · intro hreg
    have hsym := hreg.toIsRadialTestModule.principalSymbol_eq_zero (Set.mem_singleton LinearMap.id)
      (Set.mem_singleton (0 : ℝ))
    change (if |(0 : ℝ)| < 1 then (LinearMap.id : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) (Finsupp.single 0 1) 0
      else _) = 0 at hsym
    simp at hsym

-- Positive non-vacuity check for `HasSingularConePropagation` on `(ℝ, ℝ, ℕ →₀ ℂ, ℂ)` with
-- standard topology on `ℝ`, `dotSigma = Set.univ`, `poleSet = {0}`, `ξ = id`, and `𝒮 = Set.univ`.
example :
    ∃ (X Phase Dist BdryDist : Type) (_ : Nontrivial X) (_ : Nontrivial Phase)
      (_ : TopologicalSpace Phase) (_ : AddCommGroup Dist) (_ : Module ℂ Dist)
      (_ : Nontrivial Dist) (_ : AddCommGroup BdryDist) (_ : Module ℂ BdryDist)
      (_ : Nontrivial BdryDist) (M : MelroseBCalculus X Phase Dist BdryDist)
      (dotSigma poleSet : Set Phase) (ξ : Phase → ℝ) (𝒮 : Set Dist) (u : Dist),
      (incomingConeRegion ξ).Nonempty ∧ poleSet.Nonempty ∧ (outgoingConeRegion ξ).Nonempty ∧
      u ∈ 𝒮 ∧ u ≠ 0 ∧ HasSingularConePropagation M dotSigma poleSet ξ 𝒮 := by
  classical
  let wf : (ℕ →₀ ℂ) → Set ℝ := fun u ↦ if u = 0 then ∅ else Set.univ
  have hwf0 : wf 0 = ∅ := by simp [wf]
  have hwfOp : ∀ ⦃A : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)⦄, IsSeqTwoRegime A →
      ∀ u : ℕ →₀ ℂ, wf (A u) ⊆ wf u := by
    intro A _ u q hq
    by_cases hu : u = 0
    · subst hu
      simp only [map_zero, wf, ↓reduceIte, Set.mem_empty_iff_false] at hq
    · simp only [wf, hu, ↓reduceIte, Set.mem_univ]
  let M := seqConeMelrose wf hwf0 hwfOp
  refine ⟨ℝ, ℝ, ℕ →₀ ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    M, Set.univ, {0}, id, Set.univ, Finsupp.single 0 1,
    ⟨1, by simp⟩, ⟨0, rfl⟩, ⟨-1, by simp⟩, trivial, by simp, ?_⟩
  refine ⟨Set.subset_univ _, by simp, ?_, fun _ _ _ _ ↦ Set.subset_univ _, ?_⟩
  · intro u _ _ _
    by_cases hu : u = 0
    · change IsClosed (wf u)
      simp [wf, hu]
    · change IsClosed (wf u)
      simp [wf, hu]
  · intro u _ m ℓ U hU hpole hin
    by_cases hu : u = 0
    · rw [hu, MelroseBCalculus.constBWavefrontSet_def, M.bWavefrontSet_zero]
      exact disjoint_bot_right
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 (hpole rfl)
      have hpos_mem : ε / 2 ∈ U ∩ incomingConeRegion id :=
        ⟨hball (by simp [abs_of_pos hε]; linarith), by simp; linarith⟩
      have hwf_mem : ε / 2 ∈ M.constBWavefrontSet m ℓ u := by
        change ε / 2 ∈ wf u
        simp [wf, hu]
      exact False.elim (Set.disjoint_left.mp hin hpos_mem hwf_mem)

-- Negative sharpness check: a pole-only wavefront set `{0}` without incoming wavefront
-- violates `HasSingularConePropagation` on `(ℝ, ℝ, ℕ →₀ ℂ, ℂ)`.
example :
    ∃ (M : MelroseBCalculus ℝ ℝ (ℕ →₀ ℂ) ℂ) (dotSigma poleSet : Set ℝ)
      (ξ : ℝ → ℝ) (𝒮 : Set (ℕ →₀ ℂ)),
      (incomingConeRegion ξ).Nonempty ∧ poleSet.Nonempty ∧ (outgoingConeRegion ξ).Nonempty ∧
      ¬ HasSingularConePropagation M dotSigma poleSet ξ 𝒮 := by
  classical
  let wf : (ℕ →₀ ℂ) → Set ℝ := fun u ↦ if u = 0 then ∅ else {0}
  have hwf0 : wf 0 = ∅ := by simp [wf]
  have hwfOp : ∀ ⦃A : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)⦄, IsSeqTwoRegime A →
      ∀ u : ℕ →₀ ℂ, wf (A u) ⊆ wf u := by
    intro A _ u q hq
    by_cases hu : u = 0
    · subst hu
      simp only [map_zero, wf, ↓reduceIte, Set.mem_empty_iff_false] at hq
    · by_cases hAu : A u = 0
      · simp only [wf, hAu, ↓reduceIte, Set.mem_empty_iff_false] at hq
      · simpa only [wf, hu, hAu, ↓reduceIte] using hq
  let M := seqConeMelrose wf hwf0 hwfOp
  let u₀ : ℕ →₀ ℂ := Finsupp.single 0 1
  refine ⟨M, Set.univ, {0}, id, {u₀}, ⟨1, by simp⟩, ⟨0, rfl⟩, ⟨-1, by simp⟩, fun hprop ↦ ?_⟩
  have hu₀_ne : u₀ ≠ 0 := by simp [u₀]
  have hdisj := hprop.disjoint_pole_of_incoming (Set.mem_singleton u₀) 0 0 isOpen_univ
    (Set.subset_univ _) (Set.disjoint_left.mpr fun q ⟨_, hqin⟩ hwf ↦ by
      have hq0 : q = 0 := by
        change q ∈ wf u₀ at hwf
        simpa [wf, hu₀_ne] using hwf
      rw [hq0, mem_incomingConeRegion_iff, id_eq] at hqin
      exact lt_irrefl 0 hqin)
  exact Set.disjoint_left.mp hdisj rfl (by change (0 : ℝ) ∈ wf u₀; simp [wf, hu₀_ne])

end ConsistencyChecks

end PaperLib.Microlocal

end
