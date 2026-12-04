module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Seq

/-!
# The Gotay--Nester--Hinds Presymplectic Constraint Algorithm

Pointwise, manifold, and normed-space theory of the Gotay--Nester--Hinds presymplectic constraint
algorithm for degenerate Hamiltonian systems `(M, Ω, H)`, including the kernel-annihilator
characterization of the primary constraint locus, antitonicity and stabilization of the iterative
tangent-cone constraint sequence, Pontryagin / degenerate-fiber presymplectic reduction to unique
reduced Hamiltonian dynamics, and sharp multi-step constraint witnesses.

## Main declarations

* `TauCeti.SmoothTwoForm.IsPresymplecticVectorAt`: pointwise presymplectic equation
  `Ω_p(X_p, v) = dH_p(v)` on a smooth manifold.
* `TauCeti.SmoothTwoForm.AdmitsGlobalPresymplecticDynamics`: global solvability of the
  presymplectic equation across a smooth manifold.
* `TauCeti.SmoothTwoForm.primaryConstraintLocus`: primary constraint locus `M₂ ⊆ M` where
  `ι_{X_p} Ω_p = dH_p` is solvable.
* `Symplectic.gnhConstraintSeq`: intrinsic Gotay--Nester--Hinds constraint sequence `M_{k+1} ⊆ E`
  built recursively via `tangentConeAt ℝ`.
* `LinearMap.BilinForm.IsAlt.exists_forall_apply_eq_iff`: finite-dimensional kernel-annihilator
  characterization `(∃ X, ∀ v, B X v = α v) ↔ ∀ v ∈ ker B, α v = 0`.
* `Symplectic.IsFinalConstraintLocus`: nonempty stabilization predicate `M_{s+1} = M_s ∧ M_s ≠ ∅`.
* `TauCeti.SymplecticForm.pullbackFstBilin`: presymplectic pullback of a symplectic form along
  `S × W → S` with degenerate control/velocity fiber `W`.
* `Symplectic.tangentConeAt_range_graph`: tangent cone to the graph of a Fréchet-differentiable map
  between normed spaces.
* `TauCeti.SymplecticForm.existsUnique_mem_tangentConeAt_pullbackFstBilin`: one-step stabilization
  and unique tangent Hamiltonian vector on regular degenerate-fiber graphs.
* `Symplectic.gnhConvexControlH`, `Symplectic.gnhPontryaginOscillatorH`,
  `Symplectic.gnhInconsistentH`, `Symplectic.gnhTwoStepWitnessH`,
  `Symplectic.gnhThreeStepWitnessH`: positive, empty, 2-step, and 3-step Gotay--Nester--Hinds
  sharpness witnesses on `(ℝ × ℝ) × ℝ`.
-/

@[expose] public section

open Module Set Filter TauCeti
open scoped ContDiff Manifold Topology

/-! ### 1. Linear kernel-annihilator solvability criterion -/

namespace LinearMap.BilinForm

section CommRing
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : LinearMap.BilinForm R V}

/-- For a reflexive bilinear form `B`, any functional `α` represented as `v ↦ B X v` vanishes on
`ker B`. -/
theorem IsRefl.ker_le_ker_of_forall_apply_eq (hB : B.IsRefl) {X : V} {α : Module.Dual R V}
    (hX : ∀ v : V, B X v = α v) : LinearMap.ker B ≤ LinearMap.ker α := by
  intro v hv
  rw [LinearMap.mem_ker, ← hX v]
  exact hB.eq_zero (by simpa using LinearMap.congr_fun hv X)

/-- For a reflexive bilinear form `B`, the image `range B` in `Dual R V` is contained in the dual
annihilator `(ker B).dualAnnihilator`. -/
theorem IsRefl.range_le_ker_dualAnnihilator (hB : B.IsRefl) :
    LinearMap.range B ≤ (LinearMap.ker B).dualAnnihilator := by
  rintro α ⟨X, rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  exact fun v hv ↦ hB.ker_le_ker_of_forall_apply_eq (fun _ ↦ rfl) hv

end CommRing

section Field
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- On a finite-dimensional vector space over a field, the range of a reflexive bilinear form
`B : V →ₗ[K] Dual K V` equals `(ker B).dualAnnihilator`. -/
theorem IsRefl.range_eq_ker_dualAnnihilator (hB : B.IsRefl) :
    LinearMap.range B = (LinearMap.ker B).dualAnnihilator := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := K) (V := V) (LinearMap.ker B)
  refine Submodule.eq_of_le_of_finrank_eq hB.range_le_ker_dualAnnihilator ?_
  exact Nat.add_right_cancel (h1.trans (h2.symm.trans (add_comm _ _)))

/-- **Finite-dimensional primary constraint characterization (reflexive form).** On a
finite-dimensional vector space, `B X = α` is solvable iff `α` annihilates `ker B`. -/
theorem IsRefl.exists_forall_apply_eq_iff (hB : B.IsRefl) (α : Module.Dual K V) :
    (∃ X : V, ∀ v : V, B X v = α v) ↔ ∀ v ∈ LinearMap.ker B, α v = 0 := by
  have hmem : (∃ X : V, ∀ v : V, B X v = α v) ↔ α ∈ LinearMap.range B := by
    simp only [LinearMap.mem_range, LinearMap.ext_iff]
  rw [hmem, hB.range_eq_ker_dualAnnihilator, Submodule.mem_dualAnnihilator]

/-- On a finite-dimensional vector space, the range of an alternating bilinear form equals
`(ker B).dualAnnihilator`. -/
theorem IsAlt.range_eq_ker_dualAnnihilator (hB : B.IsAlt) :
    LinearMap.range B = (LinearMap.ker B).dualAnnihilator :=
  hB.isRefl.range_eq_ker_dualAnnihilator

/-- **Finite-dimensional primary constraint characterization (alternating form).** On a
finite-dimensional vector space, `∀ v, B X v = α v` is solvable for `X` if and only if `α`
vanishes on `ker B`. -/
theorem IsAlt.exists_forall_apply_eq_iff (hB : B.IsAlt) (α : Module.Dual K V) :
    (∃ X : V, ∀ v : V, B X v = α v) ↔ ∀ v ∈ LinearMap.ker B, α v = 0 :=
  hB.isRefl.exists_forall_apply_eq_iff α

/-- Submodule-inclusion form of `IsAlt.exists_forall_apply_eq_iff`: solvability of `ι_X B = α` is
equivalent to `ker B ≤ ker α`. -/
theorem IsAlt.exists_forall_apply_eq_iff_ker_le_ker (hB : B.IsAlt) (α : Module.Dual K V) :
    (∃ X : V, ∀ v : V, B X v = α v) ↔ LinearMap.ker B ≤ LinearMap.ker α :=
  hB.exists_forall_apply_eq_iff α

end Field

end LinearMap.BilinForm

/-! ### 2. Manifold presymplectic dynamics and primary constraint locus -/

namespace TauCeti.SmoothTwoForm

section Manifold
variable {E Hm M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} [TopologicalSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]

/-- A tangent vector `X_p ∈ T_p M` is a **presymplectic Hamiltonian vector** for `(Ω, H)` at `p`
when `Ω_p(X_p, v) = dH_p(v)` for every tangent vector `v ∈ T_p M`. -/
def IsPresymplecticVectorAt (Ω : SmoothTwoForm I M) (H : M → ℝ) (p : M)
    (X_p : TangentSpace I p) : Prop :=
  ∀ v : TangentSpace I p, Ω.bilinFormAt p X_p v = mfderiv I 𝓘(ℝ, ℝ) H p v

theorem isPresymplecticVectorAt_def (Ω : SmoothTwoForm I M) (H : M → ℝ) (p : M)
    (X_p : TangentSpace I p) :
    Ω.IsPresymplecticVectorAt H p X_p =
      ∀ v : TangentSpace I p, Ω.bilinFormAt p X_p v = mfderiv I 𝓘(ℝ, ℝ) H p v :=
  rfl

@[simp, grind =]
theorem isPresymplecticVectorAt_iff {Ω : SmoothTwoForm I M} {H : M → ℝ} {p : M}
    {X_p : TangentSpace I p} :
    Ω.IsPresymplecticVectorAt H p X_p ↔
      ∀ v : TangentSpace I p, Ω.bilinFormAt p X_p v = mfderiv I 𝓘(ℝ, ℝ) H p v :=
  Iff.rfl

/-- Pointwise energy conservation: a presymplectic vector at `p` annihilates `dH_p`. -/
theorem IsPresymplecticVectorAt.mfderiv_self_eq_zero {Ω : SmoothTwoForm I M} {H : M → ℝ} {p : M}
    {X_p : TangentSpace I p} (hX : Ω.IsPresymplecticVectorAt H p X_p) :
    mfderiv I 𝓘(ℝ, ℝ) H p X_p = 0 := by
  rw [← hX X_p]
  exact (SmoothForm.isAlt_bilinFormAt Ω p).self_eq_zero X_p

/-- Gauge ambiguity of pointwise presymplectic vectors: given a solution `X_p`, another vector
`Y_p` solves the presymplectic equation at `p` iff `Y_p - X_p ∈ ker Ω_p`. -/
theorem IsPresymplecticVectorAt.iff_sub_mem_ker {Ω : SmoothTwoForm I M} {H : M → ℝ} {p : M}
    {X_p Y_p : TangentSpace I p} (hX : Ω.IsPresymplecticVectorAt H p X_p) :
    Ω.IsPresymplecticVectorAt H p Y_p ↔ Y_p - X_p ∈ LinearMap.ker (Ω.bilinFormAt p) := by
  simp only [isPresymplecticVectorAt_iff, LinearMap.mem_ker, LinearMap.ext_iff, map_sub]
  exact forall_congr' fun v ↦ ⟨fun hY ↦ sub_eq_zero.mpr (hY.trans (hX v).symm),
    fun hY ↦ (sub_eq_zero.mp hY).trans (hX v)⟩

/-- A vector field `X` is a Hamiltonian vector field of `H` for `Ω` iff `X p` is a presymplectic
vector at every point `p`. -/
theorem isHamiltonianVectorField_iff_forall_isPresymplecticVectorAt (Ω : SmoothTwoForm I M)
    (H : M → ℝ) (X : ∀ p : M, TangentSpace I p) :
    Ω.IsHamiltonianVectorField H X ↔ ∀ p : M, Ω.IsPresymplecticVectorAt H p (X p) := by
  rw [isHamiltonianVectorField_iff]
  exact forall_congr' fun p ↦ forall_congr' fun v ↦ by
    rw [SmoothForm.bilinFormAt_apply, mvfderiv_apply_eq_mfderiv_apply]

/-- The presymplectic system `(M, Ω, H)` **admits global presymplectic dynamics** when every point
`p ∈ M` admits a tangent vector solving `ι_{X_p} Ω_p = dH_p`. -/
def AdmitsGlobalPresymplecticDynamics (Ω : SmoothTwoForm I M) (H : M → ℝ) : Prop :=
  ∃ X : ∀ p : M, TangentSpace I p, ∀ p, Ω.IsPresymplecticVectorAt H p (X p)

theorem admitsGlobalPresymplecticDynamics_def (Ω : SmoothTwoForm I M) (H : M → ℝ) :
    Ω.AdmitsGlobalPresymplecticDynamics H =
      ∃ X : ∀ p : M, TangentSpace I p, ∀ p, Ω.IsPresymplecticVectorAt H p (X p) :=
  rfl

theorem admitsGlobalPresymplecticDynamics_iff {Ω : SmoothTwoForm I M} {H : M → ℝ} :
    Ω.AdmitsGlobalPresymplecticDynamics H ↔
      ∃ X : ∀ p : M, TangentSpace I p, ∀ p, Ω.IsPresymplecticVectorAt H p (X p) :=
  Iff.rfl

/-- Global presymplectic dynamics is equivalent to the existence of a (not necessarily smooth)
section `X` satisfying `SmoothTwoForm.IsHamiltonianVectorField Ω H X`. -/
theorem admitsGlobalPresymplecticDynamics_iff_exists_isHamiltonianVectorField
    (Ω : SmoothTwoForm I M) (H : M → ℝ) :
    Ω.AdmitsGlobalPresymplecticDynamics H ↔ ∃ X, Ω.IsHamiltonianVectorField H X :=
  exists_congr fun X ↦ (Ω.isHamiltonianVectorField_iff_forall_isPresymplecticVectorAt H X).symm

/-- The **primary constraint locus** `M₂ ⊆ M` of `(M, Ω, H)`, consisting of all points `p ∈ M` at
which `ι_{X_p} Ω_p = dH_p` has a solution in `T_p M`. -/
def primaryConstraintLocus (Ω : SmoothTwoForm I M) (H : M → ℝ) : Set M :=
  {p : M | ∃ X_p : TangentSpace I p, Ω.IsPresymplecticVectorAt H p X_p}

theorem primaryConstraintLocus_def (Ω : SmoothTwoForm I M) (H : M → ℝ) :
    Ω.primaryConstraintLocus H =
      {p : M | ∃ X_p : TangentSpace I p, Ω.IsPresymplecticVectorAt H p X_p} :=
  rfl

@[simp, grind =]
theorem mem_primaryConstraintLocus_iff {Ω : SmoothTwoForm I M} {H : M → ℝ} {p : M} :
    p ∈ Ω.primaryConstraintLocus H ↔ ∃ X_p : TangentSpace I p, Ω.IsPresymplecticVectorAt H p X_p :=
  Iff.rfl

/-- `(M, Ω, H)` admits global presymplectic dynamics iff its primary constraint locus is `M`. -/
theorem admitsGlobalPresymplecticDynamics_iff_primaryConstraintLocus_eq_univ
    (Ω : SmoothTwoForm I M) (H : M → ℝ) :
    Ω.AdmitsGlobalPresymplecticDynamics H ↔ Ω.primaryConstraintLocus H = Set.univ := by
  rw [admitsGlobalPresymplecticDynamics_iff, Set.eq_univ_iff_forall]
  exact ⟨fun ⟨X, hX⟩ p ↦ ⟨X p, hX p⟩, fun h ↦ by classical choose X hX using h; exact ⟨X, hX⟩⟩

/-- Necessary primary constraint condition in arbitrary dimension: at any `p ∈ M₂`, `dH_p` vanishes
on `ker Ω_p`. -/
theorem forall_ker_of_mem_primaryConstraintLocus {Ω : SmoothTwoForm I M} {H : M → ℝ} {p : M}
    (hp : p ∈ Ω.primaryConstraintLocus H) :
    ∀ v ∈ LinearMap.ker (Ω.bilinFormAt p), mfderiv I 𝓘(ℝ, ℝ) H p v = 0 := by
  obtain ⟨X_p, hX⟩ := hp
  exact (SmoothForm.isAlt_bilinFormAt Ω p).isRefl.ker_le_ker_of_forall_apply_eq
    (α := (mfderiv I 𝓘(ℝ, ℝ) H p).toLinearMap) hX

/-- **Manifold primary constraint characterization.** On a finite-dimensional manifold, a point `p`
lies in the primary constraint locus `M₂` iff `dH_p` annihilates `ker Ω_p`. -/
theorem mem_primaryConstraintLocus_iff_forall_ker [FiniteDimensional ℝ E] (Ω : SmoothTwoForm I M)
    (H : M → ℝ) (p : M) :
    p ∈ Ω.primaryConstraintLocus H ↔
      ∀ v ∈ LinearMap.ker (Ω.bilinFormAt p), mfderiv I 𝓘(ℝ, ℝ) H p v = 0 := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  exact (SmoothForm.isAlt_bilinFormAt Ω p).exists_forall_apply_eq_iff
    (mfderiv I 𝓘(ℝ, ℝ) H p).toLinearMap

/-- On a finite-dimensional manifold, `(M, Ω, H)` admits global presymplectic dynamics iff `dH_p`
annihilates `ker Ω_p` at every point `p ∈ M`. -/
theorem admitsGlobalPresymplecticDynamics_iff_forall_ker [FiniteDimensional ℝ E]
    (Ω : SmoothTwoForm I M) (H : M → ℝ) :
    Ω.AdmitsGlobalPresymplecticDynamics H ↔
      ∀ p : M, ∀ v ∈ LinearMap.ker (Ω.bilinFormAt p), mfderiv I 𝓘(ℝ, ℝ) H p v = 0 := by
  rw [Ω.admitsGlobalPresymplecticDynamics_iff_primaryConstraintLocus_eq_univ,
    Set.eq_univ_iff_forall]
  exact forall_congr' fun p ↦ Ω.mem_primaryConstraintLocus_iff_forall_ker H p

end Manifold

end TauCeti.SmoothTwoForm

/-! ### 3. Normed-space GNH constraint sequence, antitonicity, and stabilization -/

namespace Symplectic

section NormedGNH
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gotay--Nester--Hinds constraint sequence** on a real normed space `E` for a bilinear-form
field `Ω` and covector field `dH`. Indexing starts at `0` (`M₁ = Set.univ`), with
`M_{k+2} = {p ∈ M_{k+1} | ∃ X_p ∈ tangentConeAt ℝ M_{k+1} p, ∀ v, Ω p X_p v = dH p v}`. -/
def gnhConstraintSeq (Ω : E → LinearMap.BilinForm ℝ E) (dH : E → E →L[ℝ] ℝ) : ℕ → Set E
  | 0 => Set.univ
  | k + 1 =>
      {p ∈ gnhConstraintSeq Ω dH k |
        ∃ X_p ∈ tangentConeAt ℝ (gnhConstraintSeq Ω dH k) p, ∀ v : E, Ω p X_p v = dH p v}

@[simp, grind =]
theorem gnhConstraintSeq_zero (Ω : E → LinearMap.BilinForm ℝ E) (dH : E → E →L[ℝ] ℝ) :
    gnhConstraintSeq Ω dH 0 = Set.univ :=
  rfl

theorem gnhConstraintSeq_succ (Ω : E → LinearMap.BilinForm ℝ E) (dH : E → E →L[ℝ] ℝ) (k : ℕ) :
    gnhConstraintSeq Ω dH (k + 1) =
      {p ∈ gnhConstraintSeq Ω dH k |
        ∃ X_p ∈ tangentConeAt ℝ (gnhConstraintSeq Ω dH k) p, ∀ v : E, Ω p X_p v = dH p v} :=
  rfl

theorem mem_gnhConstraintSeq_zero (Ω : E → LinearMap.BilinForm ℝ E) (dH : E → E →L[ℝ] ℝ) (p : E) :
    p ∈ gnhConstraintSeq Ω dH 0 :=
  Set.mem_univ p

theorem mem_gnhConstraintSeq_succ_iff {Ω : E → LinearMap.BilinForm ℝ E} {dH : E → E →L[ℝ] ℝ}
    {k : ℕ} {p : E} :
    p ∈ gnhConstraintSeq Ω dH (k + 1) ↔
      p ∈ gnhConstraintSeq Ω dH k ∧
        ∃ X_p ∈ tangentConeAt ℝ (gnhConstraintSeq Ω dH k) p, ∀ v : E, Ω p X_p v = dH p v :=
  Iff.rfl

/-- Membership in the primary constraint set `M₂ = gnhConstraintSeq Ω dH 1` is unconstrained by
tangency because `tangentConeAt ℝ Set.univ p = Set.univ`. -/
@[simp, grind =]
theorem mem_gnhConstraintSeq_one_iff {Ω : E → LinearMap.BilinForm ℝ E} {dH : E → E →L[ℝ] ℝ}
    {p : E} :
    p ∈ gnhConstraintSeq Ω dH 1 ↔ ∃ X_p : E, ∀ v : E, Ω p X_p v = dH p v := by
  simp [gnhConstraintSeq_succ, tangentConeAt_univ]

theorem gnhConstraintSeq_one (Ω : E → LinearMap.BilinForm ℝ E) (dH : E → E →L[ℝ] ℝ) :
    gnhConstraintSeq Ω dH 1 = {p : E | ∃ X_p : E, ∀ v : E, Ω p X_p v = dH p v} := by
  ext p
  exact mem_gnhConstraintSeq_one_iff

/-- Each stage of the GNH constraint sequence is contained in the preceding stage. -/
theorem gnhConstraintSeq_succ_subset (Ω : E → LinearMap.BilinForm ℝ E) (dH : E → E →L[ℝ] ℝ)
    (k : ℕ) : gnhConstraintSeq Ω dH (k + 1) ⊆ gnhConstraintSeq Ω dH k :=
  fun _ hp ↦ hp.1

/-- **Antitonicity of the GNH constraint sequence**: `k ≤ m → M_{m+1} ⊆ M_{k+1}`. -/
theorem gnhConstraintSeq_antitone (Ω : E → LinearMap.BilinForm ℝ E) (dH : E → E →L[ℝ] ℝ) :
    Antitone (gnhConstraintSeq Ω dH) :=
  antitone_nat_of_succ_le (gnhConstraintSeq_succ_subset Ω dH)

/-- The entire GNH sequence stays equal to `Set.univ` iff the presymplectic equation is globally
solvable on `E`. -/
theorem forall_gnhConstraintSeq_eq_univ_iff (Ω : E → LinearMap.BilinForm ℝ E)
    (dH : E → E →L[ℝ] ℝ) :
    (∀ k : ℕ, gnhConstraintSeq Ω dH k = Set.univ) ↔
      ∀ p : E, ∃ X_p : E, ∀ v : E, Ω p X_p v = dH p v := by
  refine ⟨fun h p ↦ mem_gnhConstraintSeq_one_iff.mp (h 1 ▸ Set.mem_univ p), fun h k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gnhConstraintSeq_succ, ih]
    ext p
    simp [tangentConeAt_univ, h p]

/-- `M₂ = Set.univ` suffices for every stage `M_{k+1}` to equal `Set.univ`. -/
theorem gnhConstraintSeq_one_eq_univ_iff_forall_eq_univ (Ω : E → LinearMap.BilinForm ℝ E)
    (dH : E → E →L[ℝ] ℝ) :
    gnhConstraintSeq Ω dH 1 = Set.univ ↔ ∀ k : ℕ, gnhConstraintSeq Ω dH k = Set.univ := by
  rw [forall_gnhConstraintSeq_eq_univ_iff, Set.eq_univ_iff_forall]
  exact forall_congr' fun _ ↦ mem_gnhConstraintSeq_one_iff

/-- Necessary primary constraint condition on any normed space: if `(Ω p).IsRefl` and `p ∈ M₂`,
then `dH p` vanishes on `ker (Ω p)`. -/
theorem forall_ker_of_mem_gnhConstraintSeq_one {Ω : E → LinearMap.BilinForm ℝ E}
    {dH : E → E →L[ℝ] ℝ} {p : E} (hΩ : (Ω p).IsRefl) (hp : p ∈ gnhConstraintSeq Ω dH 1) :
    ∀ v ∈ LinearMap.ker (Ω p), dH p v = 0 := by
  obtain ⟨X_p, hX⟩ := mem_gnhConstraintSeq_one_iff.mp hp
  exact hΩ.ker_le_ker_of_forall_apply_eq (α := (dH p).toLinearMap) hX

/-- **Normed-space primary constraint characterization.** On a finite-dimensional real normed space
`E`, when `Ω p` is alternating, `p ∈ M₂` iff `dH p` annihilates `ker (Ω p)`. -/
theorem mem_gnhConstraintSeq_one_iff_forall_ker [FiniteDimensional ℝ E]
    {Ω : E → LinearMap.BilinForm ℝ E} {dH : E → E →L[ℝ] ℝ} {p : E} (hΩ : (Ω p).IsAlt) :
    p ∈ gnhConstraintSeq Ω dH 1 ↔ ∀ v ∈ LinearMap.ker (Ω p), dH p v = 0 := by
  rw [mem_gnhConstraintSeq_one_iff]
  exact hΩ.exists_forall_apply_eq_iff (dH p).toLinearMap

/-- Stage `s` is a **final constraint locus** for `(Ω, dH)` when the GNH sequence stabilizes at `s`
(`M_{s+2} = M_{s+1}`) and `M_{s+1}` is nonempty. -/
def IsFinalConstraintLocus (Ω : E → LinearMap.BilinForm ℝ E) (dH : E → E →L[ℝ] ℝ) (s : ℕ) : Prop :=
  gnhConstraintSeq Ω dH (s + 1) = gnhConstraintSeq Ω dH s ∧ (gnhConstraintSeq Ω dH s).Nonempty

theorem isFinalConstraintLocus_def (Ω : E → LinearMap.BilinForm ℝ E) (dH : E → E →L[ℝ] ℝ) (s : ℕ) :
    IsFinalConstraintLocus Ω dH s =
      (gnhConstraintSeq Ω dH (s + 1) = gnhConstraintSeq Ω dH s ∧
        (gnhConstraintSeq Ω dH s).Nonempty) :=
  rfl

@[simp, grind =]
theorem isFinalConstraintLocus_iff {Ω : E → LinearMap.BilinForm ℝ E} {dH : E → E →L[ℝ] ℝ} {s : ℕ} :
    IsFinalConstraintLocus Ω dH s ↔
      gnhConstraintSeq Ω dH (s + 1) = gnhConstraintSeq Ω dH s ∧
        (gnhConstraintSeq Ω dH s).Nonempty :=
  Iff.rfl

theorem IsFinalConstraintLocus.eq_succ {Ω : E → LinearMap.BilinForm ℝ E} {dH : E → E →L[ℝ] ℝ}
    {s : ℕ} (h : IsFinalConstraintLocus Ω dH s) :
    gnhConstraintSeq Ω dH (s + 1) = gnhConstraintSeq Ω dH s :=
  h.1

theorem IsFinalConstraintLocus.nonempty {Ω : E → LinearMap.BilinForm ℝ E} {dH : E → E →L[ℝ] ℝ}
    {s : ℕ} (h : IsFinalConstraintLocus Ω dH s) :
    (gnhConstraintSeq Ω dH s).Nonempty :=
  h.2

/-- **GNH stabilization propagation.** Once
`gnhConstraintSeq Ω dH (s + 1) = gnhConstraintSeq Ω dH s`, all subsequent stages `m ≥ s` remain
equal to `gnhConstraintSeq Ω dH s`. -/
theorem gnhConstraintSeq_eq_of_eq_succ {Ω : E → LinearMap.BilinForm ℝ E} {dH : E → E →L[ℝ] ℝ}
    {s : ℕ} (hs : gnhConstraintSeq Ω dH (s + 1) = gnhConstraintSeq Ω dH s) {m : ℕ} (hm : s ≤ m) :
    gnhConstraintSeq Ω dH m = gnhConstraintSeq Ω dH s := by
  suffices ∀ k : ℕ, gnhConstraintSeq Ω dH (s + k) = gnhConstraintSeq Ω dH s by
    simpa [Nat.add_sub_of_le hm] using this (m - s)
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, gnhConstraintSeq_succ, ih, ← gnhConstraintSeq_succ, hs]

/-- When the GNH sequence stabilizes at `s`, the countable intersection `⋂ k, M_{k+1}` equals
`gnhConstraintSeq Ω dH s`. -/
theorem iInter_gnhConstraintSeq_eq_of_eq_succ {Ω : E → LinearMap.BilinForm ℝ E}
    {dH : E → E →L[ℝ] ℝ} {s : ℕ}
    (hs : gnhConstraintSeq Ω dH (s + 1) = gnhConstraintSeq Ω dH s) :
    (⋂ k : ℕ, gnhConstraintSeq Ω dH k) = gnhConstraintSeq Ω dH s := by
  refine Set.Subset.antisymm (Set.iInter_subset _ s) (Set.subset_iInter fun k ↦ ?_)
  rcases le_or_gt k s with hks | hsk
  · exact gnhConstraintSeq_antitone Ω dH hks
  · exact (gnhConstraintSeq_eq_of_eq_succ hs hsk.le).symm.subset

/-- **Tangent solution existence on a stabilized locus.** If the GNH sequence stabilizes at `s`,
every point `p ∈ gnhConstraintSeq Ω dH s` carries a vector `X_p` in the intrinsic tangent cone
`tangentConeAt ℝ (gnhConstraintSeq Ω dH s) p` solving `∀ v, Ω p X_p v = dH p v`. -/
theorem exists_mem_tangentConeAt_of_gnhConstraintSeq_eq_succ {Ω : E → LinearMap.BilinForm ℝ E}
    {dH : E → E →L[ℝ] ℝ} {s : ℕ}
    (hs : gnhConstraintSeq Ω dH (s + 1) = gnhConstraintSeq Ω dH s) {p : E}
    (hp : p ∈ gnhConstraintSeq Ω dH s) :
    ∃ X_p ∈ tangentConeAt ℝ (gnhConstraintSeq Ω dH s) p, ∀ v : E, Ω p X_p v = dH p v :=
  (mem_gnhConstraintSeq_succ_iff.mp (hs.symm ▸ hp)).2

theorem IsFinalConstraintLocus.gnhConstraintSeq_eq_of_le {Ω : E → LinearMap.BilinForm ℝ E}
    {dH : E → E →L[ℝ] ℝ} {s m : ℕ} (h : IsFinalConstraintLocus Ω dH s) (hm : s ≤ m) :
    gnhConstraintSeq Ω dH m = gnhConstraintSeq Ω dH s :=
  gnhConstraintSeq_eq_of_eq_succ h.eq_succ hm

theorem IsFinalConstraintLocus.exists_mem_tangentConeAt {Ω : E → LinearMap.BilinForm ℝ E}
    {dH : E → E →L[ℝ] ℝ} {s : ℕ} (h : IsFinalConstraintLocus Ω dH s) {p : E}
    (hp : p ∈ gnhConstraintSeq Ω dH s) :
    ∃ X_p ∈ tangentConeAt ℝ (gnhConstraintSeq Ω dH s) p, ∀ v : E, Ω p X_p v = dH p v :=
  exists_mem_tangentConeAt_of_gnhConstraintSeq_eq_succ h.eq_succ hp

end NormedGNH

/-! ### 4. Tangent cones of graphs, closed subspaces, and singletons -/

section TangentConeHelpers

private theorem not_accPt_singleton {W : Type*} [TopologicalSpace W] (w : W) :
    ¬ AccPt w (𝓟 ({w} : Set W)) := by
  rw [accPt_iff_frequently, Filter.not_frequently]
  exact Filter.Eventually.of_forall fun y ⟨hy1, hy2⟩ ↦ hy1 (Set.mem_singleton_iff.mp hy2)

private theorem tangentConeAt_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : tangentConeAt ℝ ({x} : Set E) x = {0} :=
  Set.Subset.antisymm (tangentConeAt_subset_zero (not_accPt_singleton x))
    (Set.singleton_subset_iff.mpr (zero_mem_tangentConeAt (subset_closure (Set.mem_singleton x))))

private theorem tangentConeAt_submodule_of_isClosed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Submodule ℝ E} (hU : IsClosed (U : Set E)) {x : E} (hx : x ∈ U) :
    tangentConeAt ℝ (U : Set E) x = (U : Set E) := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rcases exists_fun_of_mem_tangentConeAt hy with ⟨ι, l, hl, c, d, -, hds, hcd⟩
    refine hU.mem_of_tendsto hcd (hds.mono fun n hn ↦ ?_)
    have hd : d n ∈ U := add_sub_cancel_left x (d n) ▸ U.sub_mem hn hx
    exact U.smul_mem (c n) hd
  · refine mem_tangentConeAt_of_pow_smul (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) ?_
    exact Filter.Eventually.of_forall fun n ↦ U.add_mem hx (U.smul_mem _ hy)

/-- **Graph tangent cone formula.** If `φ : S → W` has Fréchet derivative `L` at `s`, then the
tangent cone to the graph `range (s' ↦ (s', φ s'))` at `(s, φ s)` is `range (ds ↦ (ds, L ds))`. -/
theorem tangentConeAt_range_graph {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : S → W} {L : S →L[ℝ] W} {s : S}
    (hφ : HasFDerivAt φ L s) :
    tangentConeAt ℝ (Set.range fun s' : S ↦ (s', φ s')) (s, φ s) =
      Set.range fun ds : S ↦ (ds, L ds) := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) ?_
  · let f : S × W → W := fun p ↦ p.2 - φ p.1
    let Df : S × W →L[ℝ] W :=
      ContinuousLinearMap.snd ℝ S W - L.comp (ContinuousLinearMap.fst ℝ S W)
    have hf : HasFDerivAt f Df (s, φ s) :=
      (ContinuousLinearMap.snd ℝ S W).hasFDerivAt.sub
        (hφ.comp (s, φ s) (ContinuousLinearMap.fst ℝ S W).hasFDerivAt)
    have hmap := hf.hasFDerivWithinAt.mapsTo_tangent_cone hv
    have himg : f '' (Set.range fun s' : S ↦ (s', φ s')) ⊆ ({0} : Set W) := by
      rintro _ ⟨_, ⟨s', rfl⟩, rfl⟩
      simp [f]
    have h0 : Df v ∈ tangentConeAt ℝ ({0} : Set W) 0 :=
      tangentConeAt_mono himg (by simpa [f] using hmap)
    have hv0 : Df v = 0 :=
      Set.mem_singleton_iff.mp (tangentConeAt_subset_zero (not_accPt_singleton 0) h0)
    have heq : v.2 = L v.1 := sub_eq_zero.mp hv0
    exact ⟨v.1, Prod.ext rfl heq.symm⟩
  · rintro _ ⟨ds, rfl⟩
    let g : S → S × W := fun s' ↦ (s', φ s')
    let Dg : S →L[ℝ] S × W := (ContinuousLinearMap.id ℝ S).prod L
    have hg : HasFDerivAt g Dg s := (hasFDerivAt_id s).prodMk hφ
    have hmem : ds ∈ tangentConeAt ℝ (Set.univ : Set S) s := by
      rw [tangentConeAt_univ]
      exact Set.mem_univ ds
    have hmap := (hg.hasFDerivWithinAt (s := Set.univ)).mapsTo_tangent_cone hmem
    simpa [g, Dg, Set.image_univ] using hmap

end TangentConeHelpers

end Symplectic

/-! ### 5. Pontryagin / degenerate-fiber presymplectic reduction -/

namespace TauCeti.SymplecticForm

open Symplectic

section LinearPullback
variable {S W : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup W] [Module ℝ W]

/-- Presymplectic bilinear form on `S × W` obtained by pulling a symplectic form `ω_S` on `S` back
along the first projection `S × W → S`. -/
def pullbackFstBilin (ω_S : SymplecticForm S) : LinearMap.BilinForm ℝ (S × W) :=
  ω_S.toBilinForm.comp (LinearMap.fst ℝ S W) (LinearMap.fst ℝ S W)

theorem pullbackFstBilin_def (ω_S : SymplecticForm S) :
    (ω_S.pullbackFstBilin : LinearMap.BilinForm ℝ (S × W)) =
      ω_S.toBilinForm.comp (LinearMap.fst ℝ S W) (LinearMap.fst ℝ S W) :=
  rfl

@[simp, grind =]
theorem pullbackFstBilin_apply (ω_S : SymplecticForm S) (p q : S × W) :
    ω_S.pullbackFstBilin p q = ω_S p.1 q.1 :=
  rfl

/-- `ω_S.pullbackFstBilin` is alternating on `S × W`. -/
theorem isAlt_pullbackFstBilin (ω_S : SymplecticForm S) :
    (ω_S.pullbackFstBilin : LinearMap.BilinForm ℝ (S × W)).IsAlt :=
  fun p ↦ ω_S.self_eq_zero p.1

/-- The kernel of `ω_S.pullbackFstBilin` is precisely the vertical fiber `ker (fst : S × W → S)`. -/
@[simp]
theorem ker_pullbackFstBilin (ω_S : SymplecticForm S) :
    LinearMap.ker (ω_S.pullbackFstBilin : LinearMap.BilinForm ℝ (S × W)) =
      LinearMap.ker (LinearMap.fst ℝ S W) := by
  ext p
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, pullbackFstBilin_apply,
    LinearMap.fst_apply]
  exact ⟨fun hp ↦ ω_S.nondegenerate.1 p.1 fun s' ↦ hp (s', 0), fun hp q ↦ by simp [hp]⟩

theorem mem_ker_pullbackFstBilin_iff (ω_S : SymplecticForm S) {p : S × W} :
    p ∈ LinearMap.ker (ω_S.pullbackFstBilin : LinearMap.BilinForm ℝ (S × W)) ↔ p.1 = 0 := by
  rw [ω_S.ker_pullbackFstBilin, LinearMap.mem_ker, LinearMap.fst_apply]

end LinearPullback

section ControlReduction
variable {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- For a continuous linear functional `L : S × W →L[ℝ] ℝ` with finite-dimensional symplectic factor
`S` and arbitrary normed fiber `W`, `ι_X (π₁^* ω_S) = L` is solvable iff `L(0, dw) = 0` for all
`dw ∈ W`. -/
theorem exists_pullbackFstBilin_eq_iff (ω_S : SymplecticForm S) (L : S × W →L[ℝ] ℝ) :
    (∃ X : S × W, ∀ v : S × W, ω_S.pullbackFstBilin X v = L v) ↔ ∀ dw : W, L (0, dw) = 0 := by
  refine ⟨fun ⟨X, hX⟩ dw ↦ by simpa using (hX (0, dw)).symm, fun hW ↦ ?_⟩
  let α : S →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ S W)
  let X_S : S := ω_S.toBilinForm.toContinuousBilinearMap.inverse α
  have hXS : ∀ ds : S, ω_S X_S ds = L (ds, 0) := fun ds ↦
    congrArg (fun f : S →L[ℝ] ℝ ↦ f ds)
      (ω_S.isInvertible_toContinuousBilinearMap.self_apply_inverse α)
  refine ⟨(X_S, 0), fun ⟨ds, dw⟩ ↦ ?_⟩
  have hsplit : ((ds, dw) : S × W) = (ds, 0) + (0, dw) := by ext <;> simp
  rw [pullbackFstBilin_apply, hXS ds, hsplit, map_add, hW dw, add_zero]

omit [FiniteDimensional ℝ S] in
private theorem hasFDerivAt_partial_snd {H : S × W → ℝ} {s : S} {w : W}
    (hH : DifferentiableAt ℝ H (s, w)) :
    HasFDerivAt (fun w' ↦ H (s, w'))
      ((fderiv ℝ H (s, w)).comp (ContinuousLinearMap.inr ℝ S W)) w :=
  hH.hasFDerivAt.comp w ((hasFDerivAt_const s w).prodMk (hasFDerivAt_id w))

/-- **Degenerate-fiber primary constraint criterion** (arbitrary normed fiber `W`): if `H` is
differentiable at `(s, w)`, then `(s, w)` lies in the primary constraint set `M₂` iff the partial
Fréchet derivative of `w' ↦ H (s, w')` vanishes at `w`. -/
theorem mem_gnhConstraintSeq_one_pullbackFstBilin_iff (ω_S : SymplecticForm S) {H : S × W → ℝ}
    {s : S} {w : W} (hH : DifferentiableAt ℝ H (s, w)) :
    (s, w) ∈ gnhConstraintSeq (fun _ ↦ ω_S.pullbackFstBilin) (fderiv ℝ H) 1 ↔
      fderiv ℝ (fun w' ↦ H (s, w')) w = 0 := by
  rw [mem_gnhConstraintSeq_one_iff, ω_S.exists_pullbackFstBilin_eq_iff,
    (hasFDerivAt_partial_snd hH).fderiv, ContinuousLinearMap.ext_iff]
  rfl

/-- When the vertical stationarity condition `fderiv (w' ↦ H (s, w')) w = 0` holds iff `w = φ s`,
the primary constraint set `M₂` is the graph `range (s ↦ (s, φ s))`. -/
theorem gnhConstraintSeq_one_pullbackFstBilin_eq_range (ω_S : SymplecticForm S) {H : S × W → ℝ}
    {φ : S → W} (hH : Differentiable ℝ H)
    (hcrit : ∀ (s : S) (w : W), fderiv ℝ (fun w' ↦ H (s, w')) w = 0 ↔ w = φ s) :
    gnhConstraintSeq (fun _ ↦ ω_S.pullbackFstBilin) (fderiv ℝ H) 1 =
      Set.range fun s : S ↦ (s, φ s) := by
  ext ⟨s, w⟩
  rw [ω_S.mem_gnhConstraintSeq_one_pullbackFstBilin_iff (hH (s, w)), hcrit s w, Set.mem_range]
  exact ⟨fun hw ↦ ⟨s, Prod.ext rfl hw.symm⟩, fun ⟨s', hs'⟩ ↦
    (Prod.mk.inj hs').2.symm.trans (congrArg φ (Prod.mk.inj hs').1)⟩

/-- Exact characterization of tangent presymplectic vectors along a regular stationary graph
`M₂ = range (s' ↦ (s', φ s'))`: `X` is tangent to `M₂` at `(s, φ s)` and solves
`ι_X (π₁^* ω_S) = dH(s, φ s)` iff `X = (X_S, Dφ s X_S)` where `X_S` is the Hamiltonian vector field
of the reduced Hamiltonian `s' ↦ H (s', φ s')` on `(S, ω_S)`. -/
theorem mem_tangentConeAt_range_and_pullbackFstBilin_eq_iff (ω_S : SymplecticForm S)
    {H : S × W → ℝ} {φ : S → W} {Dφ : S → S →L[ℝ] W} (hφ : ∀ s : S, HasFDerivAt φ (Dφ s) s)
    (hH : Differentiable ℝ H)
    (hcrit : ∀ (s : S) (w : W), fderiv ℝ (fun w' ↦ H (s, w')) w = 0 ↔ w = φ s)
    (s : S) (X : S × W) :
    (X ∈ tangentConeAt ℝ (Set.range fun s' : S ↦ (s', φ s')) (s, φ s) ∧
        ∀ v : S × W, ω_S.pullbackFstBilin X v = fderiv ℝ H (s, φ s) v) ↔
      X = (ω_S.hamiltonianVectorField (fun s' ↦ H (s', φ s')) s,
        Dφ s (ω_S.hamiltonianVectorField (fun s' ↦ H (s', φ s')) s)) := by
  rw [tangentConeAt_range_graph (hφ s)]
  have hW0 : ∀ dw : W, fderiv ℝ H (s, φ s) (0, dw) = 0 := by
    have hz : fderiv ℝ (fun w' ↦ H (s, w')) (φ s) = 0 := (hcrit s (φ s)).mpr rfl
    rw [(hasFDerivAt_partial_snd (hH (s, φ s))).fderiv] at hz
    exact fun dw ↦ congrArg (fun f : W →L[ℝ] ℝ ↦ f dw) hz
  have hHred : HasFDerivAt (fun s' ↦ H (s', φ s'))
      ((fderiv ℝ H (s, φ s)).comp ((ContinuousLinearMap.id ℝ S).prod (Dφ s))) s :=
    (hH (s, φ s)).hasFDerivAt.comp s ((hasFDerivAt_id s).prodMk (hφ s))
  have hfderiv_eq : ∀ (ds : S) (dw : W),
      fderiv ℝ H (s, φ s) (ds, dw) = fderiv ℝ (fun s' ↦ H (s', φ s')) s ds := by
    intro ds dw
    rw [hHred.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    have h1 : ((ds, dw) : S × W) = (ds, 0) + (0, dw) := by ext <;> simp
    have h2 : ((ds, Dφ s ds) : S × W) = (ds, 0) + (0, Dφ s ds) := by ext <;> simp
    rw [h1, h2, map_add, map_add, hW0 dw, hW0 (Dφ s ds), add_zero]
  have hXeq : (∀ v : S × W, ω_S.pullbackFstBilin X v = fderiv ℝ H (s, φ s) v) ↔
      X.1 = ω_S.hamiltonianVectorField (fun s' ↦ H (s', φ s')) s := by
    rw [ω_S.eq_hamiltonianVectorField_iff]
    refine ⟨fun h ds ↦ by simpa [hfderiv_eq ds 0] using h (ds, 0),
      fun h ⟨ds, dw⟩ ↦ by rw [pullbackFstBilin_apply, h ds, hfderiv_eq ds dw]⟩
  rw [hXeq]
  refine ⟨fun ⟨⟨ds, hds⟩, hX1⟩ ↦ ?_, fun hX ↦ ?_⟩
  · subst hds
    exact Prod.ext hX1 (congrArg (Dφ s) hX1)
  · rw [hX]
    exact ⟨⟨_, rfl⟩, rfl⟩

/-- **Unique tangent presymplectic vector along a regular control graph.** -/
theorem existsUnique_mem_tangentConeAt_pullbackFstBilin (ω_S : SymplecticForm S) {H : S × W → ℝ}
    {φ : S → W} {Dφ : S → S →L[ℝ] W} (hφ : ∀ s : S, HasFDerivAt φ (Dφ s) s)
    (hH : Differentiable ℝ H)
    (hcrit : ∀ (s : S) (w : W), fderiv ℝ (fun w' ↦ H (s, w')) w = 0 ↔ w = φ s) (s : S) :
    ∃! X : S × W,
      X ∈ tangentConeAt ℝ (Set.range fun s' : S ↦ (s', φ s')) (s, φ s) ∧
        ∀ v : S × W, ω_S.pullbackFstBilin X v = fderiv ℝ H (s, φ s) v := by
  refine ⟨(ω_S.hamiltonianVectorField (fun s' ↦ H (s', φ s')) s,
    Dφ s (ω_S.hamiltonianVectorField (fun s' ↦ H (s', φ s')) s)), ?_, fun X hX ↦ ?_⟩
  · exact (ω_S.mem_tangentConeAt_range_and_pullbackFstBilin_eq_iff hφ hH hcrit s _).mpr rfl
  · exact (ω_S.mem_tangentConeAt_range_and_pullbackFstBilin_eq_iff hφ hH hcrit s X).mp hX

/-- **One-step GNH stabilization (`M₃ = M₂`)** for regular degenerate-fiber control systems. -/
theorem gnhConstraintSeq_two_pullbackFstBilin_eq_range (ω_S : SymplecticForm S) {H : S × W → ℝ}
    {φ : S → W} {Dφ : S → S →L[ℝ] W} (hφ : ∀ s : S, HasFDerivAt φ (Dφ s) s)
    (hH : Differentiable ℝ H)
    (hcrit : ∀ (s : S) (w : W), fderiv ℝ (fun w' ↦ H (s, w')) w = 0 ↔ w = φ s) :
    gnhConstraintSeq (fun _ ↦ ω_S.pullbackFstBilin) (fderiv ℝ H) 2 =
      Set.range fun s : S ↦ (s, φ s) := by
  have h1 := ω_S.gnhConstraintSeq_one_pullbackFstBilin_eq_range hH hcrit
  refine Set.Subset.antisymm (h1 ▸ gnhConstraintSeq_succ_subset _ _ 1) ?_
  rintro _ ⟨s, rfl⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, mem_gnhConstraintSeq_succ_iff, h1]
  obtain ⟨X, hX, -⟩ := ω_S.existsUnique_mem_tangentConeAt_pullbackFstBilin hφ hH hcrit s
  exact ⟨⟨s, rfl⟩, X, hX.1, hX.2⟩

/-- For every stage `m ≥ 1`, `gnhConstraintSeq` equals `range (s ↦ (s, φ s))`. -/
theorem gnhConstraintSeq_pullbackFstBilin_eq_range_of_one_le (ω_S : SymplecticForm S)
    {H : S × W → ℝ} {φ : S → W} {Dφ : S → S →L[ℝ] W} (hφ : ∀ s : S, HasFDerivAt φ (Dφ s) s)
    (hH : Differentiable ℝ H)
    (hcrit : ∀ (s : S) (w : W), fderiv ℝ (fun w' ↦ H (s, w')) w = 0 ↔ w = φ s)
    {m : ℕ} (hm : 1 ≤ m) :
    gnhConstraintSeq (fun _ ↦ ω_S.pullbackFstBilin) (fderiv ℝ H) m =
      Set.range fun s : S ↦ (s, φ s) := by
  have h1 := ω_S.gnhConstraintSeq_one_pullbackFstBilin_eq_range hH hcrit
  have h2 := ω_S.gnhConstraintSeq_two_pullbackFstBilin_eq_range hφ hH hcrit
  exact (gnhConstraintSeq_eq_of_eq_succ (h2.trans h1.symm) hm).trans h1

/-- Stage `1` (`M₂`) is a nonempty final constraint locus for any regular degenerate-fiber control
Hamiltonian on `S × W`. -/
theorem isFinalConstraintLocus_one_pullbackFstBilin (ω_S : SymplecticForm S) {H : S × W → ℝ}
    {φ : S → W} {Dφ : S → S →L[ℝ] W} (hφ : ∀ s : S, HasFDerivAt φ (Dφ s) s)
    (hH : Differentiable ℝ H)
    (hcrit : ∀ (s : S) (w : W), fderiv ℝ (fun w' ↦ H (s, w')) w = 0 ↔ w = φ s) :
    IsFinalConstraintLocus (fun _ ↦ ω_S.pullbackFstBilin) (fderiv ℝ H) 1 := by
  have h1 := ω_S.gnhConstraintSeq_one_pullbackFstBilin_eq_range hH hcrit
  have h2 := ω_S.gnhConstraintSeq_two_pullbackFstBilin_eq_range hφ hH hcrit
  exact ⟨h2.trans h1.symm, h1 ▸ ⟨(0, φ 0), 0, rfl⟩⟩

end ControlReduction

end TauCeti.SymplecticForm

/-! ### 6. Concrete benchmarks and multi-step sharpness witnesses on `(ℝ × ℝ) × ℝ` -/

namespace Symplectic

section Witnesses

open scoped InnerProductSpace

/-- Constant presymplectic form on `(ℝ × ℝ) × ℝ` pulled back from `stdSymplecticForm` on `ℝ × ℝ`. -/
noncomputable def gnhModelOmega : ((ℝ × ℝ) × ℝ) → LinearMap.BilinForm ℝ ((ℝ × ℝ) × ℝ) :=
  fun _ ↦ (stdSymplecticForm (V := ℝ)).pullbackFstBilin

theorem gnhModelOmega_def :
    gnhModelOmega = fun _ ↦ (stdSymplecticForm (V := ℝ)).pullbackFstBilin :=
  rfl

@[simp, grind =]
theorem gnhModelOmega_apply (x y z : (ℝ × ℝ) × ℝ) :
    gnhModelOmega x y z = y.1.1 * z.1.2 - y.1.2 * z.1.1 := by
  simp [gnhModelOmega, stdSymplecticForm_apply]
  ring

private theorem hasFDerivAt_half_sq_id (u : ℝ) :
    HasFDerivAt (fun u' : ℝ ↦ (1 / 2 : ℝ) * u' ^ 2) (u • ContinuousLinearMap.id ℝ ℝ) u := by
  have h : HasFDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x * x))
      ((1 / 2 : ℝ) • (u • ContinuousLinearMap.id ℝ ℝ + u • ContinuousLinearMap.id ℝ ℝ)) u :=
    ((hasFDerivAt_id u).mul (hasFDerivAt_id u)).const_mul (1 / 2 : ℝ)
  have hL : ((1 / 2 : ℝ) • (u • ContinuousLinearMap.id ℝ ℝ + u • ContinuousLinearMap.id ℝ ℝ)) =
      u • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun v ↦ by simp; ring
  rw [hL] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [sq])

private theorem hasFDerivAt_half_sq_fst (q p : ℝ) :
    HasFDerivAt (fun s' : ℝ × ℝ ↦ (1 / 2 : ℝ) * s'.1 ^ 2)
      (q • ContinuousLinearMap.fst ℝ ℝ ℝ) (q, p) := by
  let fq : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have h : HasFDerivAt (fun s' : ℝ × ℝ ↦ (1 / 2 : ℝ) * (s'.1 * s'.1))
      ((1 / 2 : ℝ) • (q • fq + q • fq)) (q, p) :=
    ((fq.hasFDerivAt (x := (q, p))).mul (fq.hasFDerivAt (x := (q, p)))).const_mul (1 / 2 : ℝ)
  have hL : (1 / 2 : ℝ) • (q • fq + q • fq) = q • fq :=
    ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by simp [fq]; ring
  rw [hL] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' ↦ by simp [sq])

private theorem hasFDerivAt_half_sq_snd (q p : ℝ) :
    HasFDerivAt (fun s' : ℝ × ℝ ↦ (1 / 2 : ℝ) * s'.2 ^ 2)
      (p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) := by
  let fp : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h : HasFDerivAt (fun s' : ℝ × ℝ ↦ (1 / 2 : ℝ) * (s'.2 * s'.2))
      ((1 / 2 : ℝ) • (p • fp + p • fp)) (q, p) :=
    ((fp.hasFDerivAt (x := (q, p))).mul (fp.hasFDerivAt (x := (q, p)))).const_mul (1 / 2 : ℝ)
  have hL : (1 / 2 : ℝ) • (p • fp + p • fp) = p • fp :=
    ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by simp [fp]; ring
  rw [hL] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' ↦ by simp [sq])

/-- **Convex optimal-control Hamiltonian**
`H((q, p), u) = (1 / 2) * q^2 + (1 / 2) * u^2 - p * u` on `(ℝ × ℝ) × ℝ`. -/
noncomputable def gnhConvexControlH (x : (ℝ × ℝ) × ℝ) : ℝ :=
  (1 / 2 : ℝ) * x.1.1 ^ 2 + (1 / 2 : ℝ) * x.2 ^ 2 - x.1.2 * x.2

theorem gnhConvexControlH_def (x : (ℝ × ℝ) × ℝ) :
    gnhConvexControlH x = (1 / 2 : ℝ) * x.1.1 ^ 2 + (1 / 2 : ℝ) * x.2 ^ 2 - x.1.2 * x.2 :=
  rfl

private theorem differentiable_gnhConvexControlH :
    Differentiable ℝ gnhConvexControlH := by
  unfold gnhConvexControlH
  fun_prop

private theorem fderiv_partial_gnhConvexControlH_eq_zero_iff (qp : ℝ × ℝ) (u : ℝ) :
    fderiv ℝ (fun u' ↦ gnhConvexControlH (qp, u')) u = 0 ↔ u = qp.2 := by
  have hd : HasFDerivAt (fun u' : ℝ ↦ gnhConvexControlH (qp, u'))
      ((u - qp.2) • ContinuousLinearMap.id ℝ ℝ) u := by
    have h1 : HasFDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ) * qp.1 ^ 2) (0 : ℝ →L[ℝ] ℝ) u :=
      hasFDerivAt_const _ u
    have h2 := hasFDerivAt_half_sq_id u
    have h3 : HasFDerivAt (fun u' : ℝ ↦ qp.2 * u') (qp.2 • ContinuousLinearMap.id ℝ ℝ) u := by
      simpa using (hasFDerivAt_id u).const_mul qp.2
    have h123 : HasFDerivAt (fun u' : ℝ ↦ gnhConvexControlH (qp, u'))
        ((0 : ℝ →L[ℝ] ℝ) + u • ContinuousLinearMap.id ℝ ℝ - qp.2 • ContinuousLinearMap.id ℝ ℝ) u :=
      (h1.add h2).sub h3
    have hL : (0 : ℝ →L[ℝ] ℝ) + u • ContinuousLinearMap.id ℝ ℝ -
        qp.2 • ContinuousLinearMap.id ℝ ℝ = (u - qp.2) • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun v ↦ by simp; ring
    rwa [hL] at h123
  rw [hd.fderiv, ContinuousLinearMap.ext_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ by simp [h]⟩
  have h1 := h 1
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, zero_apply] at h1
  linarith

/-- `gnhConvexControlH` stabilizes in one step at `M₂ = M₃ = {((q, p), p)}` and defines a nonempty
final constraint locus at stage `1`. -/
theorem gnhConstraintSeq_gnhConvexControlH :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhConvexControlH) 1 =
        Set.range (fun qp : ℝ × ℝ ↦ (qp, qp.2)) ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhConvexControlH) 2 =
        Set.range (fun qp : ℝ × ℝ ↦ (qp, qp.2)) ∧
      IsFinalConstraintLocus gnhModelOmega (fderiv ℝ gnhConvexControlH) 1 := by
  have hφ : ∀ s : ℝ × ℝ, HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) s :=
    fun _ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  exact ⟨(stdSymplecticForm (V := ℝ)).gnhConstraintSeq_one_pullbackFstBilin_eq_range
      differentiable_gnhConvexControlH fderiv_partial_gnhConvexControlH_eq_zero_iff,
    (stdSymplecticForm (V := ℝ)).gnhConstraintSeq_two_pullbackFstBilin_eq_range hφ
      differentiable_gnhConvexControlH fderiv_partial_gnhConvexControlH_eq_zero_iff,
    (stdSymplecticForm (V := ℝ)).isFinalConstraintLocus_one_pullbackFstBilin hφ
      differentiable_gnhConvexControlH fderiv_partial_gnhConvexControlH_eq_zero_iff⟩

private theorem hamiltonianVectorField_gnhConvexControlH_reduced (q p : ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun s' : ℝ × ℝ ↦ gnhConvexControlH (s', s'.2)) (q, p) = (-p, -q) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  have hd : HasFDerivAt (fun s' : ℝ × ℝ ↦ gnhConvexControlH (s', s'.2))
      (q • ContinuousLinearMap.fst ℝ ℝ ℝ - p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) := by
    refine ((hasFDerivAt_half_sq_fst q p).sub (hasFDerivAt_half_sq_snd q p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ⟨q', p'⟩ ↦ ?_)
    simp only [gnhConvexControlH, Pi.sub_apply]
    ring
  rw [hd.fderiv]
  rintro ⟨dq, dp⟩
  simp [stdSymplecticForm_apply]
  ring

/-- Exact tangent presymplectic vector characterization for `gnhConvexControlH`: at `((q, p), p)`,
`X = ((-p, -q), -q)` is the unique tangent solution. -/
theorem tangent_gnhConvexControlH_iff (q p : ℝ) (X : (ℝ × ℝ) × ℝ) :
    (X ∈ tangentConeAt ℝ (Set.range fun qp : ℝ × ℝ ↦ (qp, qp.2)) ((q, p), p) ∧
        ∀ v : (ℝ × ℝ) × ℝ,
          (stdSymplecticForm (V := ℝ)).pullbackFstBilin X v =
            fderiv ℝ gnhConvexControlH ((q, p), p) v) ↔
      X = ((-p, -q), -q) := by
  have hφ : ∀ s : ℝ × ℝ, HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) s :=
    fun _ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [(stdSymplecticForm (V := ℝ)).mem_tangentConeAt_range_and_pullbackFstBilin_eq_iff hφ
    differentiable_gnhConvexControlH fderiv_partial_gnhConvexControlH_eq_zero_iff (q, p) X,
    hamiltonianVectorField_gnhConvexControlH_reduced]
  rfl

/-- **Pontryagin harmonic-oscillator Hamiltonian**
`H((q, p), u) = p * u - (1 / 2) * u^2 + (1 / 2) * q^2` on `(ℝ × ℝ) × ℝ`. -/
noncomputable def gnhPontryaginOscillatorH (x : (ℝ × ℝ) × ℝ) : ℝ :=
  x.1.2 * x.2 - (1 / 2 : ℝ) * x.2 ^ 2 + (1 / 2 : ℝ) * x.1.1 ^ 2

theorem gnhPontryaginOscillatorH_def (x : (ℝ × ℝ) × ℝ) :
    gnhPontryaginOscillatorH x = x.1.2 * x.2 - (1 / 2 : ℝ) * x.2 ^ 2 + (1 / 2 : ℝ) * x.1.1 ^ 2 :=
  rfl

private theorem differentiable_gnhPontryaginOscillatorH :
    Differentiable ℝ gnhPontryaginOscillatorH := by
  unfold gnhPontryaginOscillatorH
  fun_prop

private theorem fderiv_partial_gnhPontryaginOscillatorH_eq_zero_iff (qp : ℝ × ℝ) (u : ℝ) :
    fderiv ℝ (fun u' ↦ gnhPontryaginOscillatorH (qp, u')) u = 0 ↔ u = qp.2 := by
  have hd : HasFDerivAt (fun u' : ℝ ↦ gnhPontryaginOscillatorH (qp, u'))
      ((qp.2 - u) • ContinuousLinearMap.id ℝ ℝ) u := by
    have h1 : HasFDerivAt (fun u' : ℝ ↦ qp.2 * u') (qp.2 • ContinuousLinearMap.id ℝ ℝ) u := by
      simpa using (hasFDerivAt_id u).const_mul qp.2
    have h2 := hasFDerivAt_half_sq_id u
    have h3 : HasFDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ) * qp.1 ^ 2) (0 : ℝ →L[ℝ] ℝ) u :=
      hasFDerivAt_const _ u
    have h123 : HasFDerivAt (fun u' : ℝ ↦ gnhPontryaginOscillatorH (qp, u'))
        (qp.2 • ContinuousLinearMap.id ℝ ℝ - u • ContinuousLinearMap.id ℝ ℝ + 0) u :=
      (h1.sub h2).add h3
    have hL : qp.2 • ContinuousLinearMap.id ℝ ℝ - u • ContinuousLinearMap.id ℝ ℝ + 0 =
        (qp.2 - u) • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun v ↦ by simp; ring
    rwa [hL] at h123
  rw [hd.fderiv, ContinuousLinearMap.ext_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ by simp [h]⟩
  have h1 := h 1
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, zero_apply] at h1
  linarith

/-- `gnhPontryaginOscillatorH` stabilizes at `M₂ = M₃ = {((q, p), p)}` and defines a nonempty final
constraint locus at stage `1`. -/
theorem gnhConstraintSeq_gnhPontryaginOscillatorH :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhPontryaginOscillatorH) 1 =
        Set.range (fun qp : ℝ × ℝ ↦ (qp, qp.2)) ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhPontryaginOscillatorH) 2 =
        Set.range (fun qp : ℝ × ℝ ↦ (qp, qp.2)) ∧
      IsFinalConstraintLocus gnhModelOmega (fderiv ℝ gnhPontryaginOscillatorH) 1 := by
  have hφ : ∀ s : ℝ × ℝ, HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) s :=
    fun _ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  exact ⟨(stdSymplecticForm (V := ℝ)).gnhConstraintSeq_one_pullbackFstBilin_eq_range
      differentiable_gnhPontryaginOscillatorH fderiv_partial_gnhPontryaginOscillatorH_eq_zero_iff,
    (stdSymplecticForm (V := ℝ)).gnhConstraintSeq_two_pullbackFstBilin_eq_range hφ
      differentiable_gnhPontryaginOscillatorH fderiv_partial_gnhPontryaginOscillatorH_eq_zero_iff,
    (stdSymplecticForm (V := ℝ)).isFinalConstraintLocus_one_pullbackFstBilin hφ
      differentiable_gnhPontryaginOscillatorH fderiv_partial_gnhPontryaginOscillatorH_eq_zero_iff⟩

private theorem hamiltonianVectorField_gnhPontryaginOscillatorH_reduced (q p : ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun s' : ℝ × ℝ ↦ gnhPontryaginOscillatorH (s', s'.2)) (q, p) = (p, -q) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
  have hd : HasFDerivAt (fun s' : ℝ × ℝ ↦ gnhPontryaginOscillatorH (s', s'.2))
      (q • ContinuousLinearMap.fst ℝ ℝ ℝ + p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) := by
    refine ((hasFDerivAt_half_sq_fst q p).add (hasFDerivAt_half_sq_snd q p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ⟨q', p'⟩ ↦ ?_)
    simp only [gnhPontryaginOscillatorH, Pi.add_apply]
    ring
  rw [hd.fderiv]
  rintro ⟨dq, dp⟩
  simp [stdSymplecticForm_apply]
  ring

/-- Exact tangent presymplectic vector characterization for `gnhPontryaginOscillatorH`: at
`((q, p), p)`, `X = ((p, -q), -q)` is the unique tangent solution. -/
theorem tangent_gnhPontryaginOscillatorH_iff (q p : ℝ) (X : (ℝ × ℝ) × ℝ) :
    (X ∈ tangentConeAt ℝ (Set.range fun qp : ℝ × ℝ ↦ (qp, qp.2)) ((q, p), p) ∧
        ∀ v : (ℝ × ℝ) × ℝ,
          (stdSymplecticForm (V := ℝ)).pullbackFstBilin X v =
            fderiv ℝ gnhPontryaginOscillatorH ((q, p), p) v) ↔
      X = ((p, -q), -q) := by
  have hφ : ∀ s : ℝ × ℝ, HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) s :=
    fun _ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [(stdSymplecticForm (V := ℝ)).mem_tangentConeAt_range_and_pullbackFstBilin_eq_iff hφ
    differentiable_gnhPontryaginOscillatorH fderiv_partial_gnhPontryaginOscillatorH_eq_zero_iff
    (q, p) X, hamiltonianVectorField_gnhPontryaginOscillatorH_reduced]
  rfl

/-- **Inconsistent presymplectic Hamiltonian** `H((q, p), u) = u` on `(ℝ × ℝ) × ℝ`, whose primary
constraint locus is empty. -/
def gnhInconsistentH (x : (ℝ × ℝ) × ℝ) : ℝ := x.2

theorem gnhInconsistentH_def (x : (ℝ × ℝ) × ℝ) : gnhInconsistentH x = x.2 := rfl

/-- `gnhInconsistentH` has empty constraint locus `M_{k+1} = ∅` for all `k ≥ 1`. -/
theorem gnhConstraintSeq_gnhInconsistentH_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhInconsistentH) k = ∅ := by
  have h1 : gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhInconsistentH) 1 = ∅ := by
    ext ⟨qp, u⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    have hd : DifferentiableAt ℝ gnhInconsistentH (qp, u) :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).differentiableAt
    rw [gnhModelOmega_def,
      (stdSymplecticForm (V := ℝ)).mem_gnhConstraintSeq_one_pullbackFstBilin_iff hd]
    intro h0
    have hid : HasFDerivAt (fun u' : ℝ ↦ gnhInconsistentH (qp, u'))
        (ContinuousLinearMap.id ℝ ℝ) u := hasFDerivAt_id u
    rw [hid.fderiv, ContinuousLinearMap.ext_iff] at h0
    exact one_ne_zero (h0 1)
  exact Set.eq_empty_of_subset (gnhConstraintSeq_antitone _ _ hk) h1

/-- `gnhInconsistentH` admits no nonempty final constraint locus at any stage `s`. -/
theorem not_isFinalConstraintLocus_gnhInconsistentH (s : ℕ) :
    ¬ IsFinalConstraintLocus gnhModelOmega (fderiv ℝ gnhInconsistentH) s := by
  rintro ⟨hs, hne⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [gnhConstraintSeq_gnhInconsistentH_of_one_le le_rfl, gnhConstraintSeq_zero] at hs
    exact Set.empty_ne_univ hs
  · rw [gnhConstraintSeq_gnhInconsistentH_of_one_le hs_pos] at hne
    exact Set.not_nonempty_empty hne

private def gnhSubspaceQZero : Submodule ℝ ((ℝ × ℝ) × ℝ) :=
  ((⊥ : Submodule ℝ ℝ).prod ⊤).prod ⊤

private def gnhSubspaceQPZero : Submodule ℝ ((ℝ × ℝ) × ℝ) :=
  (⊥ : Submodule ℝ (ℝ × ℝ)).prod ⊤

private theorem hasFDerivAt_half_sq_p_3d (q p u : ℝ) :
    HasFDerivAt (fun x : (ℝ × ℝ) × ℝ ↦ (1 / 2 : ℝ) * x.1.2 ^ 2)
      (p • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))
      ((q, p), u) := by
  let fp : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  have h : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ ↦ (1 / 2 : ℝ) * (x.1.2 * x.1.2))
      ((1 / 2 : ℝ) • (p • fp + p • fp)) ((q, p), u) :=
    ((fp.hasFDerivAt (x := ((q, p), u))).mul
      (fp.hasFDerivAt (x := ((q, p), u)))).const_mul (1 / 2 : ℝ)
  have hL : (1 / 2 : ℝ) • (p • fp + p • fp) = p • fp :=
    ContinuousLinearMap.ext fun ⟨⟨dq, dp⟩, du⟩ ↦ by simp [fp]; ring
  rw [hL] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [sq])

/-- **Two-step narrowing Hamiltonian** `H((q, p), u) = q^2 * u + (1 / 2) * p^2` on `(ℝ × ℝ) × ℝ`,
exhibiting strict secondary constraints `M₃ ⊊ M₂ ⊊ M₁` before stabilizing at the 1-dimensional
locus `M₄ = M₃ = {((q, p), u) | q = 0 ∧ p = 0}`. -/
noncomputable def gnhTwoStepWitnessH (x : (ℝ × ℝ) × ℝ) : ℝ :=
  x.1.1 ^ 2 * x.2 + (1 / 2 : ℝ) * x.1.2 ^ 2

theorem gnhTwoStepWitnessH_def (x : (ℝ × ℝ) × ℝ) :
    gnhTwoStepWitnessH x = x.1.1 ^ 2 * x.2 + (1 / 2 : ℝ) * x.1.2 ^ 2 :=
  rfl

private theorem hasFDerivAt_gnhTwoStepWitnessH (q p u : ℝ) :
    HasFDerivAt gnhTwoStepWitnessH
      ((2 * q * u) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) +
        p • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) +
        (q ^ 2) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
      ((q, p), u) := by
  let fq : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let fp : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let fu : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  have h1a : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ ↦ x.1.1 ^ 2) ((2 * q) • fq) ((q, p), u) := by
    have h : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ ↦ x.1.1 * x.1.1) (q • fq + q • fq) ((q, p), u) :=
      (fq.hasFDerivAt (x := ((q, p), u))).mul (fq.hasFDerivAt (x := ((q, p), u)))
    have hL : q • fq + q • fq = (2 * q) • fq :=
      ContinuousLinearMap.ext fun ⟨⟨dq, dp⟩, du⟩ ↦ by simp [fq]; ring
    rw [hL] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  have h1 : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ ↦ x.1.1 ^ 2 * x.2)
      ((q ^ 2) • fu + u • ((2 * q) • fq)) ((q, p), u) :=
    h1a.mul (fu.hasFDerivAt (x := ((q, p), u)))
  have h2 := hasFDerivAt_half_sq_p_3d q p u
  have h12 : HasFDerivAt gnhTwoStepWitnessH
      ((q ^ 2) • fu + u • ((2 * q) • fq) + p • fp) ((q, p), u) := h1.add h2
  have hL : (q ^ 2) • fu + u • ((2 * q) • fq) + p • fp =
      (2 * q * u) • fq + p • fp + (q ^ 2) • fu :=
    ContinuousLinearMap.ext fun ⟨⟨dq, dp⟩, du⟩ ↦ by simp [fq, fp, fu]; ring
  rwa [hL] at h12

private theorem fderiv_gnhTwoStepWitnessH_apply (q p u dq dp du : ℝ) :
    fderiv ℝ gnhTwoStepWitnessH ((q, p), u) ((dq, dp), du) =
      2 * q * u * dq + p * dp + q ^ 2 * du := by
  rw [(hasFDerivAt_gnhTwoStepWitnessH q p u).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]

private theorem gnhConstraintSeq_one_gnhTwoStepWitnessH :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 1 =
      {x : (ℝ × ℝ) × ℝ | x.1.1 = 0} := by
  ext ⟨⟨q, p⟩, u⟩
  rw [gnhModelOmega_def, mem_gnhConstraintSeq_one_iff,
    (stdSymplecticForm (V := ℝ)).exists_pullbackFstBilin_eq_iff, Set.mem_ofPred_eq]
  have heval : ∀ du : ℝ, fderiv ℝ gnhTwoStepWitnessH ((q, p), u) (0, du) = q ^ 2 * du := fun du ↦ by
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, fderiv_gnhTwoStepWitnessH_apply]
    ring
  simp only [heval]
  exact ⟨fun h ↦ sq_eq_zero_iff.mp (by simpa using h 1), fun hq du ↦ by simp [hq]⟩

private theorem gnhConstraintSeq_two_gnhTwoStepWitnessH :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 2 =
      {x : (ℝ × ℝ) × ℝ | x.1.1 = 0 ∧ x.1.2 = 0} := by
  have hUeq : ({x : (ℝ × ℝ) × ℝ | x.1.1 = 0} : Set ((ℝ × ℝ) × ℝ)) =
      (gnhSubspaceQZero : Set ((ℝ × ℝ) × ℝ)) := by
    ext ⟨⟨q, p⟩, u⟩
    simp [gnhSubspaceQZero]
  have hclosed : IsClosed (gnhSubspaceQZero : Set ((ℝ × ℝ) × ℝ)) :=
    gnhSubspaceQZero.isClosed_of_finiteDimensional
  ext ⟨⟨q, p⟩, u⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, mem_gnhConstraintSeq_succ_iff,
    gnhConstraintSeq_one_gnhTwoStepWitnessH]
  change (q = 0 ∧ _) ↔ q = 0 ∧ p = 0
  refine ⟨fun ⟨hq, X, hXtan, hXeq⟩ ↦ ?_, fun ⟨hq, hp⟩ ↦ ?_⟩
  · have hmemU : ((q, p), u) ∈ gnhSubspaceQZero := by simpa [gnhSubspaceQZero] using hq
    rw [hUeq, tangentConeAt_submodule_of_isClosed hclosed hmemU] at hXtan
    have hXq : X.1.1 = 0 := by simpa [gnhSubspaceQZero] using hXtan
    have hv := hXeq ((0, 1), 0)
    rw [gnhModelOmega_apply, fderiv_gnhTwoStepWitnessH_apply, hXq, hq] at hv
    exact ⟨hq, by linarith⟩
  · have hmemU : ((q, p), u) ∈ gnhSubspaceQZero := by simpa [gnhSubspaceQZero] using hq
    refine ⟨hq, ((0, 0), 0), ?_, ?_⟩
    · rw [hUeq, tangentConeAt_submodule_of_isClosed hclosed hmemU]
      simp [gnhSubspaceQZero]
    · rintro ⟨⟨dq, dp⟩, du⟩
      rw [gnhModelOmega_apply, fderiv_gnhTwoStepWitnessH_apply, hq, hp]
      ring

private theorem gnhConstraintSeq_three_gnhTwoStepWitnessH :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 3 =
      {x : (ℝ × ℝ) × ℝ | x.1.1 = 0 ∧ x.1.2 = 0} := by
  have hVeq : ({x : (ℝ × ℝ) × ℝ | x.1.1 = 0 ∧ x.1.2 = 0} : Set ((ℝ × ℝ) × ℝ)) =
      (gnhSubspaceQPZero : Set ((ℝ × ℝ) × ℝ)) := by
    ext ⟨⟨q, p⟩, u⟩
    simp [gnhSubspaceQPZero, Prod.ext_iff]
  have hclosed : IsClosed (gnhSubspaceQPZero : Set ((ℝ × ℝ) × ℝ)) :=
    gnhSubspaceQPZero.isClosed_of_finiteDimensional
  refine Set.Subset.antisymm
    (gnhConstraintSeq_two_gnhTwoStepWitnessH ▸ gnhConstraintSeq_succ_subset _ _ 2) ?_
  rintro ⟨⟨q, p⟩, u⟩ hqp
  obtain ⟨hq, hp⟩ : q = 0 ∧ p = 0 := hqp
  rw [show (3 : ℕ) = 2 + 1 from rfl, mem_gnhConstraintSeq_succ_iff,
    gnhConstraintSeq_two_gnhTwoStepWitnessH]
  have hmemV : ((q, p), u) ∈ gnhSubspaceQPZero := by
    simp [gnhSubspaceQPZero, Prod.ext_iff, hq, hp]
  refine ⟨⟨hq, hp⟩, ((0, 0), 0), ?_, ?_⟩
  · rw [hVeq, tangentConeAt_submodule_of_isClosed hclosed hmemV]
    simp [gnhSubspaceQPZero]
  · rintro ⟨⟨dq, dp⟩, du⟩
    rw [gnhModelOmega_apply, fderiv_gnhTwoStepWitnessH_apply, hq, hp]
    ring

/-- **Strict 2-step constraint chain** (`M₄ = M₃ ⊊ M₂ ⊊ M₁`) for `gnhTwoStepWitnessH`:
`M₂ = {q = 0}`, `M₃ = {q = 0 ∧ p = 0}`, and `M₄ = M₃` stabilizes at stage `2`. -/
theorem gnhConstraintSeq_gnhTwoStepWitnessH_strict_chain :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 1 =
        {x : (ℝ × ℝ) × ℝ | x.1.1 = 0} ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 2 =
        {x : (ℝ × ℝ) × ℝ | x.1.1 = 0 ∧ x.1.2 = 0} ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 3 =
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 2 ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 2 ⊂
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 1 ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 1 ⊂
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 0 ∧
      IsFinalConstraintLocus gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 2 := by
  have h1 := gnhConstraintSeq_one_gnhTwoStepWitnessH
  have h2 := gnhConstraintSeq_two_gnhTwoStepWitnessH
  have h3 := gnhConstraintSeq_three_gnhTwoStepWitnessH
  refine ⟨h1, h2, h3.trans h2.symm, ?_, ?_, h3.trans h2.symm, ?_⟩
  · refine ⟨gnhConstraintSeq_succ_subset gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 1,
      fun hsub ↦ ?_⟩
    have hm : (((0, 1), 0) : (ℝ × ℝ) × ℝ) ∈
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 1 := by simp [h1]
    have hm' := hsub hm
    simp [h2] at hm'
  · refine ⟨gnhConstraintSeq_succ_subset gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 0,
      fun hsub ↦ ?_⟩
    have hm : (((1, 0), 0) : (ℝ × ℝ) × ℝ) ∈
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhTwoStepWitnessH) 0 := Set.mem_univ _
    have hm' := hsub hm
    simp [h1] at hm'
  · rw [h2]
    exact ⟨((0, 0), 0), rfl, rfl⟩

/-- **Three-step narrowing Hamiltonian** `H((q, p), u) = q * u + (1 / 2) * p^2` on `(ℝ × ℝ) × ℝ`,
exhibiting primary, secondary, and tertiary constraints `M₄ ⊊ M₃ ⊊ M₂ ⊊ M₁` before stabilizing at
`M₅ = M₄ = {((0, 0), 0)}`. -/
noncomputable def gnhThreeStepWitnessH (x : (ℝ × ℝ) × ℝ) : ℝ :=
  x.1.1 * x.2 + (1 / 2 : ℝ) * x.1.2 ^ 2

theorem gnhThreeStepWitnessH_def (x : (ℝ × ℝ) × ℝ) :
    gnhThreeStepWitnessH x = x.1.1 * x.2 + (1 / 2 : ℝ) * x.1.2 ^ 2 :=
  rfl

private theorem hasFDerivAt_gnhThreeStepWitnessH (q p u : ℝ) :
    HasFDerivAt gnhThreeStepWitnessH
      (u • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) +
        p • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) +
        q • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
      ((q, p), u) := by
  let fq : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let fp : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let fu : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  have h1 : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ ↦ x.1.1 * x.2) (q • fu + u • fq) ((q, p), u) :=
    (fq.hasFDerivAt (x := ((q, p), u))).mul (fu.hasFDerivAt (x := ((q, p), u)))
  have h2 := hasFDerivAt_half_sq_p_3d q p u
  have h12 : HasFDerivAt gnhThreeStepWitnessH (q • fu + u • fq + p • fp) ((q, p), u) :=
    h1.add h2
  have hL : q • fu + u • fq + p • fp = u • fq + p • fp + q • fu :=
    ContinuousLinearMap.ext fun ⟨⟨dq, dp⟩, du⟩ ↦ by simp [fq, fp, fu]; ring
  rwa [hL] at h12

private theorem fderiv_gnhThreeStepWitnessH_apply (q p u dq dp du : ℝ) :
    fderiv ℝ gnhThreeStepWitnessH ((q, p), u) ((dq, dp), du) = u * dq + p * dp + q * du := by
  rw [(hasFDerivAt_gnhThreeStepWitnessH q p u).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]

private theorem gnhConstraintSeq_one_gnhThreeStepWitnessH :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 1 =
      {x : (ℝ × ℝ) × ℝ | x.1.1 = 0} := by
  ext ⟨⟨q, p⟩, u⟩
  rw [gnhModelOmega_def, mem_gnhConstraintSeq_one_iff,
    (stdSymplecticForm (V := ℝ)).exists_pullbackFstBilin_eq_iff, Set.mem_ofPred_eq]
  have heval : ∀ du : ℝ, fderiv ℝ gnhThreeStepWitnessH ((q, p), u) (0, du) = q * du := fun du ↦ by
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, fderiv_gnhThreeStepWitnessH_apply]
    ring
  simp only [heval]
  exact ⟨fun h ↦ by simpa using h 1, fun hq du ↦ by simp [hq]⟩

private theorem gnhConstraintSeq_two_gnhThreeStepWitnessH :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 2 =
      {x : (ℝ × ℝ) × ℝ | x.1.1 = 0 ∧ x.1.2 = 0} := by
  have hUeq : ({x : (ℝ × ℝ) × ℝ | x.1.1 = 0} : Set ((ℝ × ℝ) × ℝ)) =
      (gnhSubspaceQZero : Set ((ℝ × ℝ) × ℝ)) := by
    ext ⟨⟨q, p⟩, u⟩
    simp [gnhSubspaceQZero]
  have hclosed : IsClosed (gnhSubspaceQZero : Set ((ℝ × ℝ) × ℝ)) :=
    gnhSubspaceQZero.isClosed_of_finiteDimensional
  ext ⟨⟨q, p⟩, u⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, mem_gnhConstraintSeq_succ_iff,
    gnhConstraintSeq_one_gnhThreeStepWitnessH]
  change (q = 0 ∧ _) ↔ q = 0 ∧ p = 0
  refine ⟨fun ⟨hq, X, hXtan, hXeq⟩ ↦ ?_, fun ⟨hq, hp⟩ ↦ ?_⟩
  · have hmemU : ((q, p), u) ∈ gnhSubspaceQZero := by simpa [gnhSubspaceQZero] using hq
    rw [hUeq, tangentConeAt_submodule_of_isClosed hclosed hmemU] at hXtan
    have hXq : X.1.1 = 0 := by simpa [gnhSubspaceQZero] using hXtan
    have hv := hXeq ((0, 1), 0)
    rw [gnhModelOmega_apply, fderiv_gnhThreeStepWitnessH_apply, hXq, hq] at hv
    exact ⟨hq, by linarith⟩
  · have hmemU : ((q, p), u) ∈ gnhSubspaceQZero := by simpa [gnhSubspaceQZero] using hq
    refine ⟨hq, ((0, -u), 0), ?_, ?_⟩
    · rw [hUeq, tangentConeAt_submodule_of_isClosed hclosed hmemU]
      simp [gnhSubspaceQZero]
    · rintro ⟨⟨dq, dp⟩, du⟩
      rw [gnhModelOmega_apply, fderiv_gnhThreeStepWitnessH_apply, hq, hp]
      ring

private theorem gnhConstraintSeq_three_gnhThreeStepWitnessH :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 3 = {((0, 0), 0)} := by
  have hVeq : ({x : (ℝ × ℝ) × ℝ | x.1.1 = 0 ∧ x.1.2 = 0} : Set ((ℝ × ℝ) × ℝ)) =
      (gnhSubspaceQPZero : Set ((ℝ × ℝ) × ℝ)) := by
    ext ⟨⟨q, p⟩, u⟩
    simp [gnhSubspaceQPZero, Prod.ext_iff]
  have hclosed : IsClosed (gnhSubspaceQPZero : Set ((ℝ × ℝ) × ℝ)) :=
    gnhSubspaceQPZero.isClosed_of_finiteDimensional
  ext ⟨⟨q, p⟩, u⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, mem_gnhConstraintSeq_succ_iff,
    gnhConstraintSeq_two_gnhThreeStepWitnessH, Set.mem_singleton_iff]
  change ((q = 0 ∧ p = 0) ∧ _) ↔ ((q, p), u) = ((0, 0), 0)
  refine ⟨fun ⟨⟨hq, hp⟩, X, hXtan, hXeq⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hmemV : ((q, p), u) ∈ gnhSubspaceQPZero := by
      simp [gnhSubspaceQPZero, Prod.ext_iff, hq, hp]
    rw [hVeq, tangentConeAt_submodule_of_isClosed hclosed hmemV] at hXtan
    have hX1 : X.1 = 0 := by simpa [gnhSubspaceQPZero] using hXtan
    have hv := hXeq ((1, 0), 0)
    rw [gnhModelOmega_apply, show X.1.1 = 0 from congrArg Prod.fst hX1,
      show X.1.2 = 0 from congrArg Prod.snd hX1, fderiv_gnhThreeStepWitnessH_apply, hq, hp] at hv
    have hu : u = 0 := by linarith
    exact Prod.ext (Prod.ext hq hp) hu
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (q = 0 ∧ p = 0) ∧ u = 0 := by simpa [Prod.ext_iff] using hx
    have h0mem : (((0, 0), 0) : (ℝ × ℝ) × ℝ) ∈ gnhSubspaceQPZero := gnhSubspaceQPZero.zero_mem
    refine ⟨⟨rfl, rfl⟩, ((0, 0), 0), ?_, ?_⟩
    · rw [hVeq, tangentConeAt_submodule_of_isClosed hclosed h0mem]
      exact h0mem
    · rintro ⟨⟨dq, dp⟩, du⟩
      rw [gnhModelOmega_apply, fderiv_gnhThreeStepWitnessH_apply]
      ring

private theorem gnhConstraintSeq_four_gnhThreeStepWitnessH :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 4 = {((0, 0), 0)} := by
  refine Set.Subset.antisymm
    (gnhConstraintSeq_three_gnhThreeStepWitnessH ▸ gnhConstraintSeq_succ_subset _ _ 3) ?_
  rintro x hx
  rw [Set.mem_singleton_iff.mp hx, show (4 : ℕ) = 3 + 1 from rfl, mem_gnhConstraintSeq_succ_iff,
    gnhConstraintSeq_three_gnhThreeStepWitnessH]
  refine ⟨Set.mem_singleton _, ((0, 0), 0), ?_, ?_⟩
  · rw [tangentConeAt_singleton]
    exact Set.mem_singleton _
  · rintro ⟨⟨dq, dp⟩, du⟩
    rw [gnhModelOmega_apply, fderiv_gnhThreeStepWitnessH_apply]
    ring

/-- **Strict 3-step constraint chain** (`M₅ = M₄ ⊊ M₃ ⊊ M₂ ⊊ M₁`) for `gnhThreeStepWitnessH`:
`M₂ = {q = 0}`, `M₃ = {q = 0 ∧ p = 0}`, `M₄ = {((0, 0), 0)}`, and `M₅ = M₄` stabilizes at
stage `3`. -/
theorem gnhConstraintSeq_gnhThreeStepWitnessH_strict_chain :
    gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 1 =
        {x : (ℝ × ℝ) × ℝ | x.1.1 = 0} ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 2 =
        {x : (ℝ × ℝ) × ℝ | x.1.1 = 0 ∧ x.1.2 = 0} ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 3 = {((0, 0), 0)} ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 4 =
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 3 ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 3 ⊂
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 2 ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 2 ⊂
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 1 ∧
      gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 1 ⊂
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 0 ∧
      IsFinalConstraintLocus gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 3 := by
  have h1 := gnhConstraintSeq_one_gnhThreeStepWitnessH
  have h2 := gnhConstraintSeq_two_gnhThreeStepWitnessH
  have h3 := gnhConstraintSeq_three_gnhThreeStepWitnessH
  have h4 := gnhConstraintSeq_four_gnhThreeStepWitnessH
  refine ⟨h1, h2, h3, h4.trans h3.symm, ?_, ?_, ?_, h4.trans h3.symm, ?_⟩
  · refine ⟨gnhConstraintSeq_succ_subset gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 2,
      fun hsub ↦ ?_⟩
    have hm : (((0, 0), 1) : (ℝ × ℝ) × ℝ) ∈
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 2 := by simp [h2]
    have hm' := hsub hm
    simp [h3] at hm'
  · refine ⟨gnhConstraintSeq_succ_subset gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 1,
      fun hsub ↦ ?_⟩
    have hm : (((0, 1), 0) : (ℝ × ℝ) × ℝ) ∈
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 1 := by simp [h1]
    have hm' := hsub hm
    simp [h2] at hm'
  · refine ⟨gnhConstraintSeq_succ_subset gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 0,
      fun hsub ↦ ?_⟩
    have hm : (((1, 0), 0) : (ℝ × ℝ) × ℝ) ∈
        gnhConstraintSeq gnhModelOmega (fderiv ℝ gnhThreeStepWitnessH) 0 := Set.mem_univ _
    have hm' := hsub hm
    simp [h1] at hm'
  · rw [h3]
    exact Set.singleton_nonempty _

end Witnesses

end Symplectic
