module

public import PaperLib.Analysis.NestAlgebra.SubspaceLattice
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Lie Modules of Associative Algebras and Peirce Corner Compressions

This module develops the general theory of Lie modules of associative subalgebras together with
the Oliveira–Santos Peirce off-diagonal corner compression theorems and rank-one corner commutator
identities for subalgebras of bounded linear operators on a Hilbert space.

Given a subalgebra $A$ of an associative algebra $B$ over $\mathbb{K}$, a $\mathbb{K}$-submodule
$M \subseteq B$ is a *Lie $A$-module* if $[M, A] \subseteq M$ under the ring commutator
$[T, a] = T a - a T$. This notion is closed under arbitrary infima, suprema, and topological
closure in any topological algebra. When $B = \mathcal{B}(H)$ on a complete Hilbert space $H$ and
$A$ contains an orthogonal projection $P$, the algebraic Peirce identities express both
off-diagonal corners $P^\perp T P$ and $P T P^\perp$ as linear combinations of $[T, P]$ and
$[[T, P], P]$, yielding the Oliveira–Santos corner membership theorems
$P^\perp T P, P T P^\perp \in M$ for any Lie $A$-module $M$ (in particular, for every nest
algebra $\mathcal{T}(\mathcal{L})$ and $P \in \mathcal{L}$).

## Main declarations

- `NestAlgebra.IsLieModule`, `NestAlgebra.isLieModule_def`, `NestAlgebra.isLieModule_iff`:
  Lie modules of an associative subalgebra $A \subseteq B$ under the ring commutator.
- `NestAlgebra.IsLieModule.lie_mem`, `NestAlgebra.IsLieModule.lie_mem_left`,
  `NestAlgebra.IsLieModule.sub_mul_mem`, `NestAlgebra.IsLieModule.mono_subalgebra`,
  `NestAlgebra.isLieModule_of_mul_mem`, `NestAlgebra.isLieModule_self`,
  `NestAlgebra.isLieModule_span_one`, `NestAlgebra.isLieModule_bot`,
  `NestAlgebra.isLieModule_top`, `NestAlgebra.IsLieModule.inf`, `NestAlgebra.IsLieModule.sup`,
  `NestAlgebra.isLieModule_sInf`, `NestAlgebra.isLieModule_iInf`, `NestAlgebra.isLieModule_sSup`,
  `NestAlgebra.isLieModule_iSup`, `NestAlgebra.IsLieModule.topologicalClosure`: algebraic, lattice,
  and topological closure API.
- `NestAlgebra.lie_proj_eq_sub`, `NestAlgebra.lie_lie_proj_eq_add`,
  `NestAlgebra.proj_orthogonal_mul_mul_proj_eq`, `NestAlgebra.proj_mul_mul_proj_orthogonal_eq`:
  Peirce off-diagonal commutator identities for orthogonal projections `ClosedSubmodule.proj`.
- `NestAlgebra.IsLieModule.proj_orthogonal_mul_mul_proj_mem`,
  `NestAlgebra.IsLieModule.proj_mul_mul_proj_orthogonal_mem`,
  `NestAlgebra.IsLieModule.proj_mul_mul_proj_orthogonal_add_mem`:
  Oliveira–Santos off-diagonal corner compression membership theorems.
- `NestAlgebra.lie_proj_orthogonal_mul_mul_proj_rankOne`,
  `NestAlgebra.lie_proj_mul_mul_proj_orthogonal_rankOne`,
  `NestAlgebra.IsLieModule.rankOne_proj_orthogonal_mul_apply_mem_of_le`,
  `NestAlgebra.IsLieModule.rankOne_proj_mul_orthogonal_apply_mem_of_le`:
  commutator identities and membership rules for Peirce off-diagonal corners against rank-one
  operators.
- `NestAlgebra.not_isLieModule_top_span_fin2Axis0_proj`,
  `NestAlgebra.exists_nontrivial_isLieModule`, `NestAlgebra.exists_nontrivial_not_isLieModule`:
  nontrivial positive and negative witnesses on `EuclideanSpace 𝕜 (Fin 2)`.
-/

@[expose] public section

namespace NestAlgebra

/-! ### Lie Modules of Associative Subalgebras -/

section AssociativeSemiring

variable {𝕜 B : Type*} [CommSemiring 𝕜] [Ring B] [Algebra 𝕜 B]
variable {A A₁ A₂ : Subalgebra 𝕜 B} {M M₁ M₂ : Submodule 𝕜 B}

/-- A `𝕜`-submodule `M` of an associative `𝕜`-algebra `B` is a **Lie `A`-module** for a subalgebra
`A ≤ B` if `[T, a] = T * a - a * T ∈ M` for all `T ∈ M` and `a ∈ A`. -/
def IsLieModule (A : Subalgebra 𝕜 B) (M : Submodule 𝕜 B) : Prop :=
  ∀ ⦃T : B⦄, T ∈ M → ∀ ⦃a : B⦄, a ∈ A → ⁅T, a⁆ ∈ M

lemma isLieModule_def (A : Subalgebra 𝕜 B) (M : Submodule 𝕜 B) :
    IsLieModule A M = ∀ ⦃T : B⦄, T ∈ M → ∀ ⦃a : B⦄, a ∈ A → ⁅T, a⁆ ∈ M := rfl

@[simp, grind =] lemma isLieModule_iff :
    IsLieModule A M ↔ ∀ ⦃T : B⦄, T ∈ M → ∀ ⦃a : B⦄, a ∈ A → ⁅T, a⁆ ∈ M := Iff.rfl

lemma IsLieModule.lie_mem (hM : IsLieModule A M) {T a : B} (hT : T ∈ M) (ha : a ∈ A) :
    ⁅T, a⁆ ∈ M := hM hT ha

lemma IsLieModule.sub_mul_mem (hM : IsLieModule A M) {T a : B} (hT : T ∈ M) (ha : a ∈ A) :
    T * a - a * T ∈ M := hM.lie_mem hT ha

/-- Shrinking the acting subalgebra preserves the Lie module property. -/
theorem IsLieModule.mono_subalgebra (hle : A₁ ≤ A₂) (hM : IsLieModule A₂ M) :
    IsLieModule A₁ M :=
  fun _ hT _ ha ↦ hM hT (hle ha)

/-- The scalar submodule `span 𝕜 {1}` is a Lie module over every subalgebra `A`. -/
theorem isLieModule_span_one (A : Subalgebra 𝕜 B) :
    IsLieModule A (Submodule.span 𝕜 {(1 : B)}) := by
  intro T hT a _
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hT
  have hcomm : ⁅c • (1 : B), a⁆ = 0 := by
    rw [Ring.lie_def, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
  rw [hcomm]
  exact Submodule.zero_mem _

/-- The zero submodule `⊥` is a Lie module over every subalgebra `A`. -/
theorem isLieModule_bot (A : Subalgebra 𝕜 B) : IsLieModule A (⊥ : Submodule 𝕜 B) := by
  intro T hT a _
  rw [(Submodule.mem_bot 𝕜).mp hT, Ring.lie_def, zero_mul, mul_zero, sub_self]
  exact Submodule.zero_mem _

/-- The full submodule `⊤` is a Lie module over every subalgebra `A`. -/
theorem isLieModule_top (A : Subalgebra 𝕜 B) : IsLieModule A (⊤ : Submodule 𝕜 B) :=
  fun _ _ _ _ ↦ Submodule.mem_top

/-- The intersection of two Lie `A`-modules is a Lie `A`-module. -/
theorem IsLieModule.inf (h₁ : IsLieModule A M₁) (h₂ : IsLieModule A M₂) :
    IsLieModule A (M₁ ⊓ M₂) :=
  fun _ hT _ ha ↦ ⟨h₁ hT.1 ha, h₂ hT.2 ha⟩

/-- The sum of two Lie `A`-modules is a Lie `A`-module. -/
theorem IsLieModule.sup (h₁ : IsLieModule A M₁) (h₂ : IsLieModule A M₂) :
    IsLieModule A (M₁ ⊔ M₂) := by
  intro T hT a ha
  obtain ⟨T₁, hT₁, T₂, hT₂, rfl⟩ := Submodule.mem_sup.mp hT
  have hadd : ⁅T₁ + T₂, a⁆ = ⁅T₁, a⁆ + ⁅T₂, a⁆ := by
    simp only [Ring.lie_def]; noncomm_ring
  rw [hadd]
  exact Submodule.add_mem_sup (h₁ hT₁ ha) (h₂ hT₂ ha)

/-- An arbitrary infimum of Lie `A`-modules is a Lie `A`-module. -/
theorem isLieModule_sInf {S : Set (Submodule 𝕜 B)} (hS : ∀ M ∈ S, IsLieModule A M) :
    IsLieModule A (sInf S) :=
  fun _ hT _ ha ↦ Submodule.mem_sInf.mpr fun M hM ↦ hS M hM (Submodule.mem_sInf.mp hT M hM) ha

/-- An arbitrary indexed infimum of Lie `A`-modules is a Lie `A`-module. -/
theorem isLieModule_iInf {ι : Sort*} {M : ι → Submodule 𝕜 B} (hM : ∀ i, IsLieModule A (M i)) :
    IsLieModule A (⨅ i, M i) :=
  fun _ hT _ ha ↦
    (Submodule.mem_iInf M).mpr fun i ↦ hM i ((Submodule.mem_iInf M).mp hT i) ha

/-- An arbitrary indexed supremum of Lie `A`-modules is a Lie `A`-module. -/
theorem isLieModule_iSup {ι : Sort*} {M : ι → Submodule 𝕜 B} (hM : ∀ i, IsLieModule A (M i)) :
    IsLieModule A (⨆ i, M i) := by
  intro T hT a ha
  let N : Submodule 𝕜 B :=
    { carrier := {X : B | ⁅X, a⁆ ∈ ⨆ i, M i}
      add_mem' := fun {x y} hx hy ↦ by
        have hadd : ⁅x + y, a⁆ = ⁅x, a⁆ + ⁅y, a⁆ := by simp only [Ring.lie_def]; noncomm_ring
        change ⁅x + y, a⁆ ∈ ⨆ i, M i
        rw [hadd]
        exact Submodule.add_mem _ hx hy
      zero_mem' := by
        change ⁅(0 : B), a⁆ ∈ ⨆ i, M i
        rw [Ring.lie_def, zero_mul, mul_zero, sub_self]
        exact Submodule.zero_mem _
      smul_mem' := fun c {x} hx ↦ by
        have hsmul : ⁅c • x, a⁆ = c • ⁅x, a⁆ := by
          rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
        change ⁅c • x, a⁆ ∈ ⨆ i, M i
        rw [hsmul]
        exact Submodule.smul_mem _ c hx }
  have hle : ⨆ i, M i ≤ N := iSup_le fun i x hx ↦ Submodule.mem_iSup_of_mem i (hM i hx ha)
  exact hle hT

/-- An arbitrary supremum of Lie `A`-modules is a Lie `A`-module. -/
theorem isLieModule_sSup {S : Set (Submodule 𝕜 B)} (hS : ∀ M ∈ S, IsLieModule A M) :
    IsLieModule A (sSup S) := by
  rw [sSup_eq_iSup']
  exact isLieModule_iSup fun M ↦ hS M.1 M.2

/-- The topological closure of a Lie `A`-module is a Lie `A`-module whenever addition, subtraction,
multiplication, and constant scalar multiplication are continuous on `B`. -/
theorem IsLieModule.topologicalClosure [TopologicalSpace B] [ContinuousAdd B] [ContinuousSub B]
    [ContinuousMul B] [ContinuousConstSMul 𝕜 B] (hM : IsLieModule A M) :
    IsLieModule A M.topologicalClosure := by
  intro T hT a ha
  have hcont : Continuous fun X : B ↦ ⁅X, a⁆ :=
    (continuous_id.mul continuous_const).sub (continuous_const.mul continuous_id)
  have hmaps : Set.MapsTo (fun X : B ↦ ⁅X, a⁆) (M : Set B) (M : Set B) :=
    fun _ hX ↦ hM hX ha
  exact hmaps.closure hcont hT

end AssociativeSemiring

section AssociativeRing

variable {𝕜 B : Type*} [CommRing 𝕜] [Ring B] [Algebra 𝕜 B]
variable {A : Subalgebra 𝕜 B} {M : Submodule 𝕜 B}

/-- Every subalgebra `A` over a commutative ring is a Lie module over itself. -/
theorem isLieModule_self (A : Subalgebra 𝕜 B) : IsLieModule A A.toSubmodule :=
  fun _ hT _ ha ↦ show _ * _ - _ * _ ∈ A from A.sub_mem (A.mul_mem hT ha) (A.mul_mem ha hT)

/-- In a Lie `A`-module over a commutative ring, left brackets `[a, T]` also lie in `M`. -/
theorem IsLieModule.lie_mem_left (hM : IsLieModule A M) {a T : B} (ha : a ∈ A) (hT : T ∈ M) :
    ⁅a, T⁆ ∈ M := by
  have hneg : ⁅a, T⁆ = -⁅T, a⁆ := by rw [Ring.lie_def, Ring.lie_def, neg_sub]
  rw [hneg]
  exact M.neg_mem (hM hT ha)

/-- Every `A`-bimodule inside `B` (closed under left and right multiplication by `A`) is a
Lie `A`-module. -/
theorem isLieModule_of_mul_mem
    (hmul : ∀ ⦃T : B⦄, T ∈ M → ∀ ⦃a : B⦄, a ∈ A → T * a ∈ M ∧ a * T ∈ M) :
    IsLieModule A M :=
  fun _ hT _ ha ↦ M.sub_mem (hmul hT ha).1 (hmul hT ha).2

end AssociativeRing

/-! ### Peirce Off-Diagonal Corner Identities and Oliveira–Santos Compressions -/

section PeirceCorners

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- First Peirce commutator identity: `[T, P] = Pᗮ T P - P T Pᗮ`. -/
theorem lie_proj_eq_sub (P : ClosedSubmodule 𝕜 H) (T : H →L[𝕜] H) :
    ⁅T, P.proj⁆ = Pᗮ.proj * T * P.proj - P.proj * T * Pᗮ.proj := by
  rw [Ring.lie_def, ClosedSubmodule.proj_orthogonal]
  noncomm_ring

/-- Second Peirce commutator identity: `[[T, P], P] = Pᗮ T P + P T Pᗮ`. -/
theorem lie_lie_proj_eq_add (P : ClosedSubmodule 𝕜 H) (T : H →L[𝕜] H) :
    ⁅⁅T, P.proj⁆, P.proj⁆ = Pᗮ.proj * T * P.proj + P.proj * T * Pᗮ.proj := by
  have hqp : Pᗮ.proj * P.proj = 0 := ClosedSubmodule.proj_orthogonal_mul_proj_eq_zero_of_le le_rfl
  have hpq : P.proj * Pᗮ.proj = 0 := ClosedSubmodule.proj_mul_proj_orthogonal_eq_zero_of_le le_rfl
  rw [Ring.lie_def ⁅T, P.proj⁆, lie_proj_eq_sub, sub_mul, mul_sub]
  simp only [mul_assoc, ClosedSubmodule.proj_idem, hqp, mul_zero, sub_zero]
  rw [← mul_assoc P.proj Pᗮ.proj, hpq, zero_mul, zero_sub, ← mul_assoc P.proj P.proj,
    ClosedSubmodule.proj_idem, sub_neg_eq_add]

/-- Peirce formula for the lower off-diagonal corner `Pᗮ T P` in terms of commutators with `P`. -/
theorem proj_orthogonal_mul_mul_proj_eq (P : ClosedSubmodule 𝕜 H) (T : H →L[𝕜] H) :
    Pᗮ.proj * T * P.proj = ((2 : 𝕜)⁻¹) • (⁅⁅T, P.proj⁆, P.proj⁆ + ⁅T, P.proj⁆) := by
  rw [lie_lie_proj_eq_add, lie_proj_eq_sub, add_add_sub_cancel, ← two_smul 𝕜, smul_smul,
    inv_mul_cancel₀ (two_ne_zero (α := 𝕜)), one_smul]

/-- Peirce formula for the upper off-diagonal corner `P T Pᗮ` in terms of commutators with `P`. -/
theorem proj_mul_mul_proj_orthogonal_eq (P : ClosedSubmodule 𝕜 H) (T : H →L[𝕜] H) :
    P.proj * T * Pᗮ.proj = ((2 : 𝕜)⁻¹) • (⁅⁅T, P.proj⁆, P.proj⁆ - ⁅T, P.proj⁆) := by
  rw [lie_lie_proj_eq_add, lie_proj_eq_sub, add_sub_sub_cancel, ← two_smul 𝕜, smul_smul,
    inv_mul_cancel₀ (two_ne_zero (α := 𝕜)), one_smul]

/-- **Oliveira–Santos lower off-diagonal corner compression**: if `M` is a Lie `A`-module and
`P.proj ∈ A`, then `T ∈ M` implies `Pᗮ.proj * T * P.proj ∈ M`. -/
theorem IsLieModule.proj_orthogonal_mul_mul_proj_mem
    {A : Subalgebra 𝕜 (H →L[𝕜] H)} {M : Submodule 𝕜 (H →L[𝕜] H)} (hM : IsLieModule A M)
    {P : ClosedSubmodule 𝕜 H} (hPA : P.proj ∈ A) {T : H →L[𝕜] H} (hTM : T ∈ M) :
    Pᗮ.proj * T * P.proj ∈ M := by
  rw [proj_orthogonal_mul_mul_proj_eq]
  exact M.smul_mem _ (M.add_mem (hM.lie_mem (hM.lie_mem hTM hPA) hPA) (hM.lie_mem hTM hPA))

/-- **Oliveira–Santos upper off-diagonal corner compression**: if `M` is a Lie `A`-module and
`P.proj ∈ A`, then `T ∈ M` implies `P.proj * T * Pᗮ.proj ∈ M`. -/
theorem IsLieModule.proj_mul_mul_proj_orthogonal_mem
    {A : Subalgebra 𝕜 (H →L[𝕜] H)} {M : Submodule 𝕜 (H →L[𝕜] H)} (hM : IsLieModule A M)
    {P : ClosedSubmodule 𝕜 H} (hPA : P.proj ∈ A) {T : H →L[𝕜] H} (hTM : T ∈ M) :
    P.proj * T * Pᗮ.proj ∈ M := by
  rw [proj_mul_mul_proj_orthogonal_eq]
  exact M.smul_mem _ (M.sub_mem (hM.lie_mem (hM.lie_mem hTM hPA) hPA) (hM.lie_mem hTM hPA))

/-- If `M` is a Lie `A`-module and `P.proj ∈ A`, then `T ∈ M` implies the off-diagonal sum
`P.proj * T * Pᗮ.proj + Pᗮ.proj * T * P.proj ∈ M`. -/
theorem IsLieModule.proj_mul_mul_proj_orthogonal_add_mem
    {A : Subalgebra 𝕜 (H →L[𝕜] H)} {M : Submodule 𝕜 (H →L[𝕜] H)} (hM : IsLieModule A M)
    {P : ClosedSubmodule 𝕜 H} (hPA : P.proj ∈ A) {T : H →L[𝕜] H} (hTM : T ∈ M) :
    P.proj * T * Pᗮ.proj + Pᗮ.proj * T * P.proj ∈ M :=
  M.add_mem (hM.proj_mul_mul_proj_orthogonal_mem hPA hTM)
    (hM.proj_orthogonal_mul_mul_proj_mem hPA hTM)

private lemma lie_proj_mul_rankOne_of_proj_apply_eq_zero {R : ClosedSubmodule 𝕜 H}
    (C : H →L[𝕜] H) {x y : H} (hy : R.proj y = 0) :
    ⁅R.proj * C, rankOne 𝕜 x y⁆ = rankOne 𝕜 (R.proj (C x)) y := by
  have hleft : (R.proj * C) * rankOne 𝕜 x y = rankOne 𝕜 (R.proj (C x)) y := by
    rw [mul_def, comp_rankOne]
    rfl
  have hright1 : rankOne 𝕜 x y * R.proj = 0 := by
    ext z
    change rankOne 𝕜 x y (R.proj z) = 0
    rw [rankOne_apply, ← R.inner_proj_left_eq_right, hy, inner_zero_left, zero_smul]
  have hright : rankOne 𝕜 x y * (R.proj * C) = 0 := by
    rw [← mul_assoc, hright1, zero_mul]
  rw [Ring.lie_def, hleft, hright, sub_zero]

/-- For closed subspaces `Q ≤ P`, any bounded operator `T`, and vectors `a, h ∈ H`, commuting the
lower Peirce corner `Pᗮ.proj * T * P.proj` with the rank-one operator
`rankOne 𝕜 (Q.proj a) (Qᗮ.proj (P.proj h))` yields
`rankOne 𝕜 (Pᗮ.proj (T (Q.proj a))) (Qᗮ.proj (P.proj h))`. -/
theorem lie_proj_orthogonal_mul_mul_proj_rankOne {Q P : ClosedSubmodule 𝕜 H} (hQP : Q ≤ P)
    (T : H →L[𝕜] H) (a h : H) :
    ⁅Pᗮ.proj * T * P.proj, rankOne 𝕜 (Q.proj a) (Qᗮ.proj (P.proj h))⁆ =
      rankOne 𝕜 (Pᗮ.proj (T (Q.proj a))) (Qᗮ.proj (P.proj h)) := by
  have hPQa : P.proj (Q.proj a) = Q.proj a :=
    DFunLike.congr_fun (ClosedSubmodule.proj_mul_proj_eq_right_of_le hQP) a
  have hQPh : Q.proj (P.proj h) = Q.proj h :=
    DFunLike.congr_fun (ClosedSubmodule.proj_mul_proj_eq_left_of_le hQP) h
  have hPperp_P : Pᗮ.proj (P.proj h) = 0 :=
    DFunLike.congr_fun (ClosedSubmodule.proj_orthogonal_mul_proj_eq_zero_of_le le_rfl) h
  have hPperp_Q : Pᗮ.proj (Q.proj h) = 0 :=
    DFunLike.congr_fun (ClosedSubmodule.proj_orthogonal_mul_proj_eq_zero_of_le hQP) h
  have hperp_zero : Pᗮ.proj (Qᗮ.proj (P.proj h)) = 0 := by
    rw [ClosedSubmodule.proj_orthogonal_apply Q, map_sub, hQPh, hPperp_P, hPperp_Q, sub_self]
  rw [mul_assoc, lie_proj_mul_rankOne_of_proj_apply_eq_zero (T * P.proj) hperp_zero]
  change rankOne 𝕜 (Pᗮ.proj (T (P.proj (Q.proj a)))) _ = _
  rw [hPQa]

/-- For closed subspaces `Q ≤ P`, any bounded operator `T`, and vectors `z, w ∈ H`, commuting the
upper Peirce corner `Q.proj * T * Qᗮ.proj` with the rank-one operator
`rankOne 𝕜 (P.proj z) (Pᗮ.proj w)` yields
`rankOne 𝕜 (Q.proj (T (Qᗮ.proj (P.proj z)))) (Pᗮ.proj w)`. -/
theorem lie_proj_mul_mul_proj_orthogonal_rankOne {Q P : ClosedSubmodule 𝕜 H} (hQP : Q ≤ P)
    (T : H →L[𝕜] H) (z w : H) :
    ⁅Q.proj * T * Qᗮ.proj, rankOne 𝕜 (P.proj z) (Pᗮ.proj w)⁆ =
      rankOne 𝕜 (Q.proj (T (Qᗮ.proj (P.proj z)))) (Pᗮ.proj w) := by
  have hQ_zero : Q.proj (Pᗮ.proj w) = 0 :=
    DFunLike.congr_fun (ClosedSubmodule.proj_mul_proj_orthogonal_eq_zero_of_le hQP) w
  rw [mul_assoc, lie_proj_mul_rankOne_of_proj_apply_eq_zero (T * Qᗮ.proj) hQ_zero]
  rfl

/-- If `M` is a Lie `A`-module, `Q ≤ P`, `P.proj ∈ A`,
`rankOne 𝕜 (Q.proj a) (Qᗮ.proj (P.proj h)) ∈ A`, and `T ∈ M`, then
`rankOne 𝕜 (Pᗮ.proj (T (Q.proj a))) (Qᗮ.proj (P.proj h)) ∈ M`. -/
theorem IsLieModule.rankOne_proj_orthogonal_mul_apply_mem_of_le
    {A : Subalgebra 𝕜 (H →L[𝕜] H)} {M : Submodule 𝕜 (H →L[𝕜] H)} (hM : IsLieModule A M)
    {Q P : ClosedSubmodule 𝕜 H} (hQP : Q ≤ P) (hPA : P.proj ∈ A)
    {T : H →L[𝕜] H} (hTM : T ∈ M) {a h : H}
    (hRA : rankOne 𝕜 (Q.proj a) (Qᗮ.proj (P.proj h)) ∈ A) :
    rankOne 𝕜 (Pᗮ.proj (T (Q.proj a))) (Qᗮ.proj (P.proj h)) ∈ M := by
  rw [← lie_proj_orthogonal_mul_mul_proj_rankOne hQP T a h]
  exact hM.lie_mem (hM.proj_orthogonal_mul_mul_proj_mem hPA hTM) hRA

/-- If `M` is a Lie `A`-module, `Q ≤ P`, `Q.proj ∈ A`,
`rankOne 𝕜 (P.proj z) (Pᗮ.proj w) ∈ A`, and `T ∈ M`, then
`rankOne 𝕜 (Q.proj (T (Qᗮ.proj (P.proj z)))) (Pᗮ.proj w) ∈ M`. -/
theorem IsLieModule.rankOne_proj_mul_orthogonal_apply_mem_of_le
    {A : Subalgebra 𝕜 (H →L[𝕜] H)} {M : Submodule 𝕜 (H →L[𝕜] H)} (hM : IsLieModule A M)
    {Q P : ClosedSubmodule 𝕜 H} (hQP : Q ≤ P) (hQA : Q.proj ∈ A)
    {T : H →L[𝕜] H} (hTM : T ∈ M) {z w : H}
    (hRA : rankOne 𝕜 (P.proj z) (Pᗮ.proj w) ∈ A) :
    rankOne 𝕜 (Q.proj (T (Qᗮ.proj (P.proj z)))) (Pᗮ.proj w) ∈ M := by
  rw [← lie_proj_mul_mul_proj_orthogonal_rankOne hQP T z w]
  exact hM.lie_mem (hM.proj_mul_mul_proj_orthogonal_mem hQA hTM) hRA

end PeirceCorners

/-! ### Nontrivial Positive and Negative Witnesses on `EuclideanSpace 𝕜 (Fin 2)` -/

section Fin2Witnesses

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

private def fin2Basis0 (𝕜 : Type*) [Zero 𝕜] [One 𝕜] : EuclideanSpace 𝕜 (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : 𝕜) else 0

private def fin2Basis1 (𝕜 : Type*) [Zero 𝕜] [One 𝕜] : EuclideanSpace 𝕜 (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (0 : 𝕜) else 1

private lemma fin2Axis0_proj_basis0 (𝕜 : Type*) [RCLike 𝕜] :
    (SubspaceLattice.fin2Axis0 𝕜).proj (fin2Basis0 𝕜) = fin2Basis0 𝕜 :=
  (ClosedSubmodule.proj_apply_eq_self_iff _).mpr rfl

private lemma fin2Axis0_proj_basis1 (𝕜 : Type*) [RCLike 𝕜] :
    (SubspaceLattice.fin2Axis0 𝕜).proj (fin2Basis1 𝕜) = 0 := by
  rw [ClosedSubmodule.proj_apply_eq_zero_iff]
  intro x hx
  have hx1 : x 1 = 0 := SubspaceLattice.mem_fin2Axis0_iff.mp hx
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [fin2Basis1, hx1]

private lemma inner_fin2Basis0_self (𝕜 : Type*) [RCLike 𝕜] :
    ⟪fin2Basis0 𝕜, fin2Basis0 𝕜⟫_𝕜 = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [fin2Basis0]

/-- Negative witness: on `EuclideanSpace 𝕜 (Fin 2)`, the one-dimensional span of the first
coordinate axis projection `(SubspaceLattice.fin2Axis0 𝕜).proj` is not a Lie module over `⊤`. -/
theorem not_isLieModule_top_span_fin2Axis0_proj (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsLieModule (⊤ : Subalgebra 𝕜 (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)))
      (Submodule.span 𝕜 {(SubspaceLattice.fin2Axis0 𝕜).proj}) := by
  intro hM
  let P0 := SubspaceLattice.fin2Axis0 𝕜
  let S : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    rankOne 𝕜 (fin2Basis1 𝕜) (fin2Basis0 𝕜)
  have hmem : ⁅P0.proj, S⁆ ∈ Submodule.span 𝕜 {P0.proj} :=
    hM (Submodule.subset_span (Set.mem_singleton _)) trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have happ := DFunLike.congr_fun hc (fin2Basis0 𝕜)
  have hlhs : ⁅P0.proj, S⁆ (fin2Basis0 𝕜) = -fin2Basis1 𝕜 := by
    change P0.proj (S (fin2Basis0 𝕜)) - S (P0.proj (fin2Basis0 𝕜)) = -fin2Basis1 𝕜
    rw [fin2Axis0_proj_basis0, show S (fin2Basis0 𝕜) = fin2Basis1 𝕜 by
      rw [rankOne_apply, inner_fin2Basis0_self, one_smul], fin2Axis0_proj_basis1, zero_sub]
  rw [hlhs, smul_apply, fin2Axis0_proj_basis0] at happ
  have hcoord := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 1) happ
  simp [fin2Basis0, fin2Basis1] at hcoord

/-- Positive `[Nontrivial]` witness: on `EuclideanSpace 𝕜 (Fin 2)`, there exists a proper nonzero
submodule that is a Lie module over `⊤`. -/
theorem exists_nontrivial_isLieModule (𝕜 : Type*) [RCLike 𝕜] :
    ∃ M : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)),
      M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsLieModule ⊤ M := by
  refine ⟨Submodule.span 𝕜 {(1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))},
    ?_, ?_, isLieModule_span_one ⊤⟩
  · intro hbot
    have h1 : (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) = 0 :=
      (Submodule.mem_bot 𝕜).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _))
    have h0 := congrArg (fun T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) ↦
      T (fin2Basis0 𝕜) 0) h1
    simp [fin2Basis0] at h0
  · intro htop
    have hmem : (SubspaceLattice.fin2Axis0 𝕜).proj ∈
        Submodule.span 𝕜 {(1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))} :=
      htop.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrArg (fun T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) ↦
      T (fin2Basis0 𝕜) 0) hc
    have h1 := congrArg (fun T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) ↦
      T (fin2Basis1 𝕜) 1) hc
    rw [smul_apply, fin2Axis0_proj_basis0] at h0
    rw [smul_apply, fin2Axis0_proj_basis1] at h1
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, fin2Basis0, fin2Basis1,
      WithLp.ofLp_toLp, ↓reduceIte] at h0 h1
    exact one_ne_zero (h0.symm.trans h1)

/-- Negative `[Nontrivial]` witness: on `EuclideanSpace 𝕜 (Fin 2)`, there exists a proper nonzero
submodule that fails to be a Lie module over `⊤`. -/
theorem exists_nontrivial_not_isLieModule (𝕜 : Type*) [RCLike 𝕜] :
    ∃ M : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)),
      M ≠ ⊥ ∧ M ≠ ⊤ ∧ ¬ IsLieModule ⊤ M := by
  refine ⟨Submodule.span 𝕜 {(SubspaceLattice.fin2Axis0 𝕜).proj}, ?_, ?_,
    not_isLieModule_top_span_fin2Axis0_proj 𝕜⟩
  · intro hbot
    have hp : (SubspaceLattice.fin2Axis0 𝕜).proj = 0 :=
      (Submodule.mem_bot 𝕜).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _))
    have h0 := congrArg (fun T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) ↦
      T (fin2Basis0 𝕜) 0) hp
    rw [fin2Axis0_proj_basis0] at h0
    simp [fin2Basis0] at h0
  · intro htop
    have hmem : (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) ∈
        Submodule.span 𝕜 {(SubspaceLattice.fin2Axis0 𝕜).proj} :=
      htop.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg (fun T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) ↦
      T (fin2Basis1 𝕜) 1) hc
    rw [smul_apply, fin2Axis0_proj_basis1] at h1
    simp [fin2Basis1] at h1

end Fin2Witnesses

end NestAlgebra
