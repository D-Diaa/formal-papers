/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# Hilbert-Space Unitary Schur's Lemma via Continuous Functional Calculus

Following Wallach (1988, *Real Reductive Groups I*, Ch. 1 and §4.3), Dixmier (1977, *C\*-Algebras*,
§2.3), and Hecht and Schmid (1975, *Invent. Math.* 31, pp. 129–154), this module proves Schur's
lemma for arbitrary (including infinite-dimensional) topologically irreducible unitary continuous
representations of a group `G` on complex Hilbert spaces:
1. **Closed invariant subspaces**: `W.topologicalClosure`, `Wᗮ` (`IsCompl W Wᗮ`), and equivalence of
   `IsTopologicallyIrreducible π` with dense cyclic orbits and finite-dimensional `IsIrreducible`.
2. **Adjoint and Cartesian decomposition**: `T.adjoint` intertwines unitary representations in
   reverse, yielding self-adjoint `realPart T`, `imagPart T` (`T = realPart T + I • imagPart T`).
3. **Infinite-dimensional unitary Schur's lemma (`cfc`)**: self-adjoint intertwiners have singleton
   real spectrum, giving `∃! c : ℂ, T = c • ContinuousLinearMap.id ℂ H` and `finrank = 1`.
4. **Unitary-equivalence dichotomy**: `UnitaryEquiv π₁ π₂` dichotomy, vanishing under `IsEmpty`,
   and inner-product proportionality into arbitrary unitary representations.
5. **Dihedral witnesses and sharpness**: `dihedralSignRep` on `ℂ`, `dihedralTwoDimRep` on
   `EuclideanSpace ℂ (Fin 2)`, and non-scalar `firstCoordProj` on reducible `dihedralDiagRep`.

## Main declarations

- `IsClosedInvariantSubspace`, `IsTopologicallyIrreducible`, `realPart`, `imagPart`, `UnitaryEquiv`.
- `selfAdjoint_intertwiner_eq_smul_id`, `unitary_schur_scalar_of_topologicallyIrreducible`,
  `unitary_schur_dichotomy`, `intertwiner_eq_zero_of_isEmpty_unitaryEquiv`,
  `inner_intertwiner_into_unitary_eq_smul`, `reducible_unitary_nonscalar_intertwiner_sharpness`.

## Source correspondence

- Specification: `HilbertSchurLemma.tex` (`\label{sec:pfd-hilbert-schur}`, 1-to-1 `\lean{...}`).
- Labels: `\label{def:pfd-hs-top-irred}`, `\label{prop:pfd-hs-invariant-orth-orbit}`,
  `\label{lem:pfd-hs-adjoint-cartesian}`, `\label{thm:pfd-hs-unitary-schur}`,
  `\label{def:pfd-hs-unitary-equiv}`, `\label{thm:pfd-hs-dichotomy}`,
  `\label{prop:pfd-hs-witnesses}`.

-/

public section

open scoped InnerProductSpace

namespace PaperLib.PlancherelFormalDegree.HilbertSchurLemma

/-! ### 1. Closed Invariant Subspaces, Orthogonal Complements, and Topological Irreducibility -/

section ClosedInvariantSubspaces

variable {G H H₁ H₂ : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Closed `G`-invariant subspace of `H` for a continuous representation `π`. -/
@[expose] def IsClosedInvariantSubspace (π : ContRepresentation ℂ G H) (W : Submodule ℂ H) : Prop :=
  IsClosed (W : Set H) ∧ ∀ g : G, ∀ v ∈ W, π g v ∈ W

/-- The zero submodule `⊥` is always a closed `G`-invariant subspace. -/
@[simp] theorem isClosedInvariantSubspace_bot (π : ContRepresentation ℂ G H) :
    IsClosedInvariantSubspace π ⊥ :=
  ⟨Submodule.bot_coe (R := ℂ) (M := H) ▸ isClosed_singleton, fun g v hv => by
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]⟩

/-- The ambient submodule `⊤` is always a closed `G`-invariant subspace. -/
@[simp] theorem isClosedInvariantSubspace_top (π : ContRepresentation ℂ G H) :
    IsClosedInvariantSubspace π ⊤ :=
  ⟨Submodule.top_coe (R := ℂ) (M := H) ▸ isClosed_univ, fun _ _ _ => Submodule.mem_top⟩

/-- The intersection of two closed `G`-invariant subspaces is a closed `G`-invariant subspace. -/
theorem IsClosedInvariantSubspace.inf {π : ContRepresentation ℂ G H} {W₁ W₂ : Submodule ℂ H}
    (h₁ : IsClosedInvariantSubspace π W₁) (h₂ : IsClosedInvariantSubspace π W₂) :
    IsClosedInvariantSubspace π (W₁ ⊓ W₂) :=
  ⟨(Submodule.coe_inf : ((W₁ ⊓ W₂ : Submodule ℂ H) : Set H) = (W₁ : Set H) ∩ (W₂ : Set H)) ▸
    h₁.1.inter h₂.1, fun g v hv => ⟨h₁.2 g v hv.1, h₂.2 g v hv.2⟩⟩

/-- The kernel of any bounded intertwining operator `T` is closed and `G`-invariant. -/
theorem isClosedInvariantSubspace_ker {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (T : H₁ →L[ℂ] H₂)
    (hT : ∀ g : G, T.comp (π₁ g) = (π₂ g).comp T) :
    IsClosedInvariantSubspace π₁ (LinearMap.ker T.toLinearMap) :=
  ⟨T.isClosed_ker, fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    change (T.comp (π₁ g)) v = 0
    rw [hT g, ContinuousLinearMap.comp_apply]
    change π₂ g (T.toLinearMap v) = 0
    rw [hv, map_zero]⟩

/-- The algebraic range of any bounded intertwining operator `T : H₁ →L[ℂ] H₂` is `G`-invariant. -/
theorem invariant_range_of_intertwining {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (T : H₁ →L[ℂ] H₂)
    (hT : ∀ g : G, T.comp (π₁ g) = (π₂ g).comp T) (g : G) :
    ∀ w ∈ LinearMap.range T.toLinearMap, π₂ g w ∈ LinearMap.range T.toLinearMap := by
  rintro w ⟨v, rfl⟩
  exact ⟨π₁ g v, congrArg (fun L : H₁ →L[ℂ] H₂ => L v) (hT g)⟩

/-- For every `G`-invariant submodule `W` of `H`, `W.topologicalClosure` is closed `G`-invariant. -/
theorem isClosedInvariantSubspace_topologicalClosure (π : ContRepresentation ℂ G H)
    {W : Submodule ℂ H} (hW : ∀ g : G, ∀ v ∈ W, π g v ∈ W) :
    IsClosedInvariantSubspace π W.topologicalClosure :=
  ⟨W.isClosed_topologicalClosure, fun g v hv => by
    have hmap : W.map (π g : H →ₗ[ℂ] H) ≤ W := by
      rintro _ ⟨u, hu, rfl⟩
      exact hW g u hu
    exact ((W.topologicalClosure_map (π g)).trans (Submodule.topologicalClosure_mono hmap))
      ⟨v, hv, rfl⟩⟩

/-- If `π` is unitary and `W` is `G`-invariant, then `Wᗮ` is closed and `G`-invariant. -/
theorem isClosedInvariantSubspace_orthogonal {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) {W : Submodule ℂ H} (hW : ∀ g : G, ∀ v ∈ W, π g v ∈ W) :
    IsClosedInvariantSubspace π Wᗮ :=
  ⟨W.isClosed_orthogonal, fun g v hv => (Submodule.mem_orthogonal W _).mpr fun u hu => by
    rw [hπ.inner_map_right]
    exact (Submodule.mem_orthogonal W v).mp hv (π g⁻¹ u) (hW g⁻¹ u hu)⟩

/-- If `π` is unitary and `W` is `G`-invariant, `W.topologicalClosure` and `Wᗮ` are closed
`G`-invariant subspaces. -/
theorem isClosedInvariantSubspace_topologicalClosure_and_orthogonal
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) {W : Submodule ℂ H}
    (hW : ∀ g : G, ∀ v ∈ W, π g v ∈ W) :
    IsClosedInvariantSubspace π W.topologicalClosure ∧ IsClosedInvariantSubspace π Wᗮ :=
  ⟨isClosedInvariantSubspace_topologicalClosure π hW, isClosedInvariantSubspace_orthogonal hπ hW⟩

/-- Closed `G`-invariant subspaces of a unitary Hilbert representation split as `IsCompl W Wᗮ`. -/
theorem isCompl_orthogonal_of_closedInvariant [CompleteSpace H] {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) {W : Submodule ℂ H} (hW : IsClosedInvariantSubspace π W) :
    IsClosedInvariantSubspace π Wᗮ ∧ IsCompl W Wᗮ := by
  have hcomp : CompleteSpace W := hW.1.completeSpace_coe
  have hproj : W.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ W hcomp
  exact ⟨isClosedInvariantSubspace_orthogonal hπ hW.2,
    @Submodule.isCompl_orthogonal ℂ H _ _ _ W hproj⟩

/-- Topological irreducibility: `H` is nontrivial and only `⊥` and `⊤` are closed `G`-invariant. -/
@[expose] def IsTopologicallyIrreducible (π : ContRepresentation ℂ G H) : Prop :=
  Nontrivial H ∧ ∀ W : Submodule ℂ H, IsClosedInvariantSubspace π W → W = ⊥ ∨ W = ⊤

/-- The algebraic cyclic `ℂ`-submodule spanned by the `G`-orbit `{π g v | g : G}` of `v : H`. -/
@[expose] def orbitSpan (π : ContRepresentation ℂ G H) (v : H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun g : G => π g v)

/-- Every vector `v` belongs to `orbitSpan π v` via `1 : G`. -/
theorem self_mem_orbitSpan (π : ContRepresentation ℂ G H) (v : H) : v ∈ orbitSpan π v :=
  Submodule.subset_span ⟨1, by simp⟩

/-- The cyclic orbit span `orbitSpan π v` is `G`-invariant. -/
theorem apply_mem_orbitSpan (π : ContRepresentation ℂ G H) (v : H) (g : G) {w : H}
    (hw : w ∈ orbitSpan π v) : π g w ∈ orbitSpan π v := by
  refine (show orbitSpan π v ≤ (orbitSpan π v).comap (π g : H →ₗ[ℂ] H) from ?_) hw
  rw [orbitSpan, Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  refine Submodule.subset_span ⟨g * h, ?_⟩
  dsimp only
  rw [map_mul]
  rfl

/-- If `W` is `G`-invariant and `v ∈ W`, then `orbitSpan π v ≤ W`. -/
theorem orbitSpan_le_of_invariant (π : ContRepresentation ℂ G H) {W : Submodule ℂ H}
    (hW : ∀ g : G, ∀ u ∈ W, π g u ∈ W) {v : H} (hv : v ∈ W) : orbitSpan π v ≤ W := by
  rw [orbitSpan, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact hW g v hv

/-- Cyclic-vector characterization of topological irreducibility. -/
theorem isTopologicallyIrreducible_iff_dense_span_orbit (π : ContRepresentation ℂ G H) :
    IsTopologicallyIrreducible π ↔ Nontrivial H ∧ ∀ v : H, v ≠ 0 →
      Dense ((Submodule.span ℂ (Set.range fun g : G => π g v) : Submodule ℂ H) : Set H) := by
  refine ⟨fun ⟨hH, hirr⟩ => ⟨hH, fun v hv => ?_⟩, fun ⟨hH, hdense⟩ => ⟨hH, fun W hW => ?_⟩⟩
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]
    rcases hirr _ (isClosedInvariantSubspace_topologicalClosure π (apply_mem_orbitSpan π v))
      with hbot | htop
    · exact False.elim (hv ((Submodule.mem_bot ℂ).mp
        (hbot ▸ (orbitSpan π v).le_topologicalClosure (self_mem_orbitSpan π v))))
    · exact htop
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hle := (orbitSpan π v).topologicalClosure_minimal
        (orbitSpan_le_of_invariant π hW.2 hvW) hW.1
      rw [orbitSpan, Submodule.dense_iff_topologicalClosure_eq_top.mp (hdense v hv0)] at hle
      exact Or.inr (top_unique hle)

/-- In finite dimensions over `ℂ`, `IsClosedInvariantSubspace π W` reduces to `G`-invariance. -/
theorem isClosedInvariantSubspace_iff_of_finiteDimensional [FiniteDimensional ℂ H]
    (π : ContRepresentation ℂ G H) (W : Submodule ℂ H) :
    IsClosedInvariantSubspace π W ↔ ∀ g : G, ∀ v ∈ W, π g v ∈ W :=
  ⟨fun h => h.2, fun h => ⟨W.isClosed_of_finiteDimensional, h⟩⟩

/-- On `[FiniteDimensional ℂ H]`, `IsTopologicallyIrreducible π` matches `IsIrreducible`. -/
theorem isTopologicallyIrreducible_iff_isIrreducible_of_finiteDimensional
    [FiniteDimensional ℂ H] (π : ContRepresentation ℂ G H) :
    IsTopologicallyIrreducible π ↔ Representation.IsIrreducible π.toRepresentation := by
  refine ⟨fun ⟨hH, hirr⟩ => { exists_pair_ne := ?_, eq_bot_or_eq_top := fun σ => ?_ },
    fun halg => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    refine ⟨⊥, ⊤, fun hbt => hv ((Submodule.mem_bot ℂ).mp ?_)⟩
    have hsub : (⊥ : Submodule ℂ H) = ⊤ := congrArg Subrepresentation.toSubmodule hbt
    exact hsub ▸ Submodule.mem_top
  · exact (hirr σ.toSubmodule ⟨σ.toSubmodule.isClosed_of_finiteDimensional,
      fun g _ hv => σ.apply_mem_toSubmodule g hv⟩).imp
      (fun h => Subrepresentation.toSubmodule_injective h)
      (fun h => Subrepresentation.toSubmodule_injective h)
  · have hH : Nontrivial H := (subsingleton_or_nontrivial H).resolve_left fun _ =>
      bot_ne_top (Subrepresentation.toSubmodule_injective
        (Subsingleton.elim (⊥ : Submodule ℂ H) ⊤) :
          (⊥ : Subrepresentation π.toRepresentation) = ⊤)
    exact ⟨hH, fun W hW => (eq_bot_or_eq_top (⟨W, fun g _ hv => hW.2 g _ hv⟩ :
      Subrepresentation π.toRepresentation)).imp
      (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)⟩

end ClosedInvariantSubspaces

/-! ### 2. Adjoint Closure and Cartesian Self-Adjoint Decomposition of Bounded Intertwiners -/

section AdjointAndCartesianDecomposition

variable {G H H₁ H₂ : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- If `π₁, π₂` are unitary and `T` intertwines `π₁` with `π₂`, `T.adjoint` intertwines `π₂`
with `π₁`. -/
theorem adjoint_intertwining {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary) (T : H₁ →L[ℂ] H₂)
    (hT : ∀ g : G, T.comp (π₁ g) = (π₂ g).comp T) (g : G) :
    (ContinuousLinearMap.adjoint T).comp (π₂ g) = (π₁ g).comp (ContinuousLinearMap.adjoint T) := by
  simpa only [ContIntertwiningMap.toContinuousLinearMap_adjoint] using
    ((ContIntertwiningMap.mk T hT).adjoint h₁ h₂).isIntertwining' g

/-- Specialization of `adjoint_intertwining` to bounded self-intertwiners of `π`. -/
theorem adjoint_self_intertwining {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (T : H →L[ℂ] H) (hT : ∀ g : G, T.comp (π g) = (π g).comp T) (g : G) :
    (ContinuousLinearMap.adjoint T).comp (π g) = (π g).comp (ContinuousLinearMap.adjoint T) :=
  adjoint_intertwining hπ hπ T hT g

/-- For any bounded operator `T : H₁ →L[ℂ] H₂`, `T.adjoint.comp T` is self-adjoint. -/
theorem isSelfAdjoint_adjoint_comp_self (T : H₁ →L[ℂ] H₂) :
    IsSelfAdjoint ((ContinuousLinearMap.adjoint T).comp T) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- If `T` intertwines unitary `π₁` and `π₂`, then `T.adjoint.comp T` self-intertwines `π₁`. -/
theorem adjoint_comp_self_intertwining {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary) (T : H₁ →L[ℂ] H₂)
    (hT : ∀ g : G, T.comp (π₁ g) = (π₂ g).comp T) (g : G) :
    ((ContinuousLinearMap.adjoint T).comp T).comp (π₁ g) =
      (π₁ g).comp ((ContinuousLinearMap.adjoint T).comp T) := by
  rw [ContinuousLinearMap.comp_assoc, hT g, ← ContinuousLinearMap.comp_assoc,
    adjoint_intertwining h₁ h₂ T hT g, ContinuousLinearMap.comp_assoc]

/-- For any bounded operator `T : H₁ →L[ℂ] H₂`, `T.comp T.adjoint` is self-adjoint. -/
theorem isSelfAdjoint_self_comp_adjoint (T : H₁ →L[ℂ] H₂) :
    IsSelfAdjoint (T.comp (ContinuousLinearMap.adjoint T)) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- If `T` intertwines unitary `π₁` and `π₂`, then `T.comp T.adjoint` self-intertwines `π₂`. -/
theorem self_comp_adjoint_intertwining {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary) (T : H₁ →L[ℂ] H₂)
    (hT : ∀ g : G, T.comp (π₁ g) = (π₂ g).comp T) (g : G) :
    (T.comp (ContinuousLinearMap.adjoint T)).comp (π₂ g) =
      (π₂ g).comp (T.comp (ContinuousLinearMap.adjoint T)) := by
  rw [ContinuousLinearMap.comp_assoc, adjoint_intertwining h₁ h₂ T hT g,
    ← ContinuousLinearMap.comp_assoc, hT g, ContinuousLinearMap.comp_assoc]

/-- Hermitian real part `(1 / 2) (T + T*)` of `T : H →L[ℂ] H`. -/
@[expose] noncomputable def realPart (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (2⁻¹ : ℂ) • (T + ContinuousLinearMap.adjoint T)

/-- Hermitian imaginary part `-(i / 2) (T - T*)` of `T : H →L[ℂ] H`. -/
@[expose] noncomputable def imagPart (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (-(2⁻¹ * Complex.I) : ℂ) • (T - ContinuousLinearMap.adjoint T)

/-- `realPart 0 = 0`. -/
@[simp] theorem realPart_zero : realPart (0 : H →L[ℂ] H) = 0 := by simp [realPart]

/-- `imagPart 0 = 0`. -/
@[simp] theorem imagPart_zero : imagPart (0 : H →L[ℂ] H) = 0 := by simp [imagPart]

/-- `realPart T` is self-adjoint. -/
theorem isSelfAdjoint_realPart (T : H →L[ℂ] H) : IsSelfAdjoint (realPart T) := by
  rw [isSelfAdjoint_iff, realPart, star_smul, star_add, star_inv₀, star_ofNat]
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint, add_comm]

/-- `imagPart T` is self-adjoint. -/
theorem isSelfAdjoint_imagPart (T : H →L[ℂ] H) : IsSelfAdjoint (imagPart T) := by
  rw [isSelfAdjoint_iff, imagPart, star_smul, star_sub, star_neg,
    Complex.star_def, map_mul, Complex.conj_inv, map_ofNat, Complex.conj_I]
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
  have hscalar : -(2⁻¹ * -Complex.I) = (2⁻¹ * Complex.I : ℂ) := by ring
  rw [hscalar, ← neg_sub, smul_neg, ← neg_smul]

/-- Cartesian decomposition `T = realPart T + Complex.I • imagPart T`. -/
theorem eq_realPart_add_I_smul_imagPart (T : H →L[ℂ] H) :
    T = realPart T + Complex.I • imagPart T := by
  rw [realPart, imagPart, smul_smul]
  have hI : Complex.I * -(2⁻¹ * Complex.I) = (2⁻¹ : ℂ) := by
    rw [show Complex.I * -(2⁻¹ * Complex.I) = -(2⁻¹ * (Complex.I * Complex.I)) by ring,
      Complex.I_mul_I]
    ring
  rw [hI, ← smul_add]
  ext v
  simp only [smul_apply, add_apply, sub_apply]
  calc
    T v = ((2⁻¹ : ℂ) * 2) • T v := by norm_num
    _ = (2⁻¹ : ℂ) • ((T v + ContinuousLinearMap.adjoint T v) +
          (T v - ContinuousLinearMap.adjoint T v)) := by
      rw [mul_smul, two_smul]
      abel_nf

/-- If `π` is unitary and `T` commutes with `π`, then `realPart T` commutes with `π`. -/
theorem realPart_intertwining {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (T : H →L[ℂ] H) (hT : ∀ g : G, T.comp (π g) = (π g).comp T) (g : G) :
    (realPart T).comp (π g) = (π g).comp (realPart T) := by
  rw [realPart, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hT g,
    adjoint_self_intertwining hπ T hT g]

/-- If `π` is unitary and `T` commutes with `π`, then `imagPart T` commutes with `π`. -/
theorem imagPart_intertwining {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (T : H →L[ℂ] H) (hT : ∀ g : G, T.comp (π g) = (π g).comp T) (g : G) :
    (imagPart T).comp (π g) = (π g).comp (imagPart T) := by
  rw [imagPart, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hT g,
    adjoint_self_intertwining hπ T hT g]

/-- Full Cartesian decomposition of bounded self-intertwiners of a unitary representation. -/
theorem cartesian_intertwiner_decomposition {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (T : H →L[ℂ] H) (hT : ∀ g : G, T.comp (π g) = (π g).comp T) :
    T = realPart T + Complex.I • imagPart T ∧ IsSelfAdjoint (realPart T) ∧
      IsSelfAdjoint (imagPart T) ∧
      (∀ g : G, (realPart T).comp (π g) = (π g).comp (realPart T)) ∧
      (∀ g : G, (imagPart T).comp (π g) = (π g).comp (imagPart T)) :=
  ⟨eq_realPart_add_I_smul_imagPart T, isSelfAdjoint_realPart T, isSelfAdjoint_imagPart T,
    realPart_intertwining hπ T hT, imagPart_intertwining hπ T hT⟩

end AdjointAndCartesianDecomposition

/-! ### 3. Infinite-Dimensional Unitary Schur's Lemma via Continuous Functional Calculus -/

section ContinuousFunctionalCalculusSchur

variable {G H : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `A : H →L[ℂ] H` commutes with `π`, then `cfc f A` commutes with `π` for any `f : ℝ → ℝ`. -/
theorem cfc_intertwining_of_commute (π : ContRepresentation ℂ G H) (A : H →L[ℂ] H)
    (hcomm : ∀ g : G, A.comp (π g) = (π g).comp A) (f : ℝ → ℝ) (g : G) :
    (cfc f A).comp (π g) = (π g).comp (cfc f A) := by
  have hmul : Commute A (π g) := by
    rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    exact hcomm g
  have hcfc : Commute (cfc f A) (π g) := Commute.cfc_real hmul f
  rwa [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def] at hcfc

private theorem not_lt_of_mem_spectrum_selfAdjoint_intertwiner
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hirr : IsTopologicallyIrreducible π)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hcomm : ∀ g : G, A.comp (π g) = (π g).comp A)
    {a b : ℝ} (hab : a < b) (ha : a ∈ spectrum ℝ A) (hb : b ∈ spectrum ℝ A) : False := by
  let m : ℝ := (a + b) / 2
  let f₁ : ℝ → ℝ := fun t => max 0 (t - m)
  let f₂ : ℝ → ℝ := fun t => max 0 (m - t)
  have hf₁ : ContinuousOn f₁ (spectrum ℝ A) :=
    (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
  have hf₂ : ContinuousOn f₂ (spectrum ℝ A) :=
    (continuous_const.max (continuous_const.sub continuous_id)).continuousOn
  let B₁ : H →L[ℂ] H := cfc f₁ A
  let B₂ : H →L[ℂ] H := cfc f₂ A
  have hB₁_sa : IsSelfAdjoint B₁ := IsSelfAdjoint.cfc
  have hcomp_zero : B₁.comp B₂ = 0 := by
    rw [← ContinuousLinearMap.mul_def, ← cfc_mul f₁ f₂ A hf₁ hf₂, ← cfc_const_zero ℝ A]
    congr 1
    refine funext fun t => ?_
    rcases le_total t m with htm | hmt
    · rw [show f₁ t = 0 from max_eq_left (sub_nonpos.mpr htm), zero_mul]
    · rw [show f₂ t = 0 from max_eq_left (sub_nonpos.mpr hmt), mul_zero]
  have hB₁_ne : B₁ ≠ 0 := fun hB₁0 => by
    have hfb0 : f₁ b = 0 := (eqOn_of_cfc_eq_cfc
      (hB₁0.trans (cfc_const_zero ℝ A).symm) hf₁ continuousOn_const hA) hb
    have hpos : 0 < f₁ b := lt_max_of_lt_right (by linarith [show m = (a + b) / 2 from rfl])
    linarith
  have hB₂_ne : B₂ ≠ 0 := fun hB₂0 => by
    have hfa0 : f₂ a = 0 := (eqOn_of_cfc_eq_cfc
      (hB₂0.trans (cfc_const_zero ℝ A).symm) hf₂ continuousOn_const hA) ha
    have hpos : 0 < f₂ a := lt_max_of_lt_right (by linarith [show m = (a + b) / 2 from rfl])
    linarith
  let W : Submodule ℂ H := (LinearMap.range B₁.toLinearMap)ᗮ
  rcases hirr.2 W (isClosedInvariantSubspace_orthogonal hπ
      (invariant_range_of_intertwining B₁ (cfc_intertwining_of_commute π A hcomm f₁)))
    with hW_bot | hW_top
  · obtain ⟨x, hx⟩ : ∃ x : H, B₂ x ≠ 0 := by
      by_contra h_ex
      exact hB₂_ne (ContinuousLinearMap.ext fun x => not_not.mp fun hx => h_ex ⟨x, hx⟩)
    have hx_mem : B₂ x ∈ W := (Submodule.mem_orthogonal _ _).mpr (by
      rintro _ ⟨u, rfl⟩
      have hadj : ContinuousLinearMap.adjoint B₁ = B₁ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hB₁_sa.star_eq]
      rw [show ⟪B₁.toLinearMap u, B₂ x⟫_ℂ = ⟪u, ContinuousLinearMap.adjoint B₁ (B₂ x)⟫_ℂ from
        (ContinuousLinearMap.adjoint_inner_right B₁ u (B₂ x)).symm, hadj,
        ← ContinuousLinearMap.comp_apply, hcomp_zero, zero_apply, inner_zero_right])
    exact hx ((Submodule.mem_bot ℂ).mp (hW_bot ▸ hx_mem))
  · obtain ⟨z, hz⟩ : ∃ z : H, B₁ z ≠ 0 := by
      by_contra h_ex
      exact hB₁_ne (ContinuousLinearMap.ext fun z => not_not.mp fun hz => h_ex ⟨z, hz⟩)
    exact hz (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
      (hW_top.symm ▸ Submodule.mem_top : B₁ z ∈ W) (B₁ z) ⟨z, rfl⟩))

/-- `spectrum ℝ A` is subsingleton for any self-adjoint bounded self-intertwiner `A` of `π`. -/
theorem spectrum_selfAdjoint_intertwiner_subsingleton
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hirr : IsTopologicallyIrreducible π)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hcomm : ∀ g : G, A.comp (π g) = (π g).comp A) :
    (spectrum ℝ A).Subsingleton := fun a ha b hb => by
  by_contra hab
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact not_lt_of_mem_spectrum_selfAdjoint_intertwiner hπ hirr hA hcomm hlt ha hb
  · exact not_lt_of_mem_spectrum_selfAdjoint_intertwiner hπ hirr hA hcomm hgt hb ha

/-- **Self-Adjoint Unitary Schur's Lemma**: Every self-adjoint bounded operator commuting with a
topologically irreducible unitary representation `π` is a real scalar multiple of `id`. -/
theorem selfAdjoint_intertwiner_eq_smul_id
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hirr : IsTopologicallyIrreducible π)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hcomm : ∀ g : G, A.comp (π g) = (π g).comp A) :
    ∃ r : ℝ, A = (r : ℂ) • ContinuousLinearMap.id ℂ H := by
  have hH : Nontrivial H := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hAlgNt : Nontrivial (H →L[ℂ] H) :=
    ⟨⟨1, 0, fun h10 => hv (congrArg (fun L : H →L[ℂ] H => L v) h10)⟩⟩
  obtain ⟨r, hr⟩ : (spectrum ℝ A).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty A hA
  have hsub : spectrum ℝ A ⊆ {r} := fun x hx =>
    Set.mem_singleton_iff.mpr (spectrum_selfAdjoint_intertwiner_subsingleton hπ hirr hA hcomm hx hr)
  refine ⟨r, ?_⟩
  rw [CFC.eq_algebraMap_of_spectrum_subset_singleton A r hsub hA,
    Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ r (1 : H →L[ℂ] H)]
  rfl

/-- Unique-real-scalar refinement of `selfAdjoint_intertwiner_eq_smul_id`. -/
theorem existsUnique_real_smul_id_of_selfAdjoint_intertwiner
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hirr : IsTopologicallyIrreducible π)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hcomm : ∀ g : G, A.comp (π g) = (π g).comp A) :
    ∃! r : ℝ, A = (r : ℂ) • ContinuousLinearMap.id ℂ H := by
  obtain ⟨r, hr⟩ := selfAdjoint_intertwiner_eq_smul_id hπ hirr A hA hcomm
  refine ⟨r, hr, fun r' hr' => ?_⟩
  have hH : Nontrivial H := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have heq := congrArg (fun L : H →L[ℂ] H => L v) (hr'.symm.trans hr)
  simp only [smul_apply, ContinuousLinearMap.id_apply] at heq
  exact Complex.ofReal_injective (smul_left_injective ℂ hv heq)

/-- **Unitary Hilbert-Space Schur's Lemma**: On any (possibly infinite-dimensional) complex Hilbert
space `H`, every bounded operator `T` commuting with `π` satisfies `∃! c : ℂ, T = c • id`. -/
theorem unitary_schur_scalar_of_topologicallyIrreducible
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hirr : IsTopologicallyIrreducible π)
    (T : H →L[ℂ] H) (hT : ∀ g : G, T.comp (π g) = (π g).comp T) :
    ∃! c : ℂ, T = c • ContinuousLinearMap.id ℂ H := by
  obtain ⟨r₁, hr₁⟩ := selfAdjoint_intertwiner_eq_smul_id hπ hirr (realPart T)
    (isSelfAdjoint_realPart T) (realPart_intertwining hπ T hT)
  obtain ⟨r₂, hr₂⟩ := selfAdjoint_intertwiner_eq_smul_id hπ hirr (imagPart T)
    (isSelfAdjoint_imagPart T) (imagPart_intertwining hπ T hT)
  have hdecomp : T = ((r₁ : ℂ) + Complex.I * (r₂ : ℂ)) • ContinuousLinearMap.id ℂ H := by
    rw [eq_realPart_add_I_smul_imagPart T, hr₁, hr₂, smul_smul, ← add_smul]
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), hdecomp, fun c' hc' => ?_⟩
  have hH : Nontrivial H := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have heq := congrArg (fun L : H →L[ℂ] H => L v) (hc'.symm.trans hdecomp)
  simp only [smul_apply, ContinuousLinearMap.id_apply] at heq
  exact smul_left_injective ℂ hv heq

/-- Bundled `ContIntertwiningMap` form of `unitary_schur_scalar_of_topologicallyIrreducible`. -/
theorem contIntertwiningMap_eq_smul_id
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hirr : IsTopologicallyIrreducible π)
    (T : ContIntertwiningMap π π) : ∃! c : ℂ, T = c • ContIntertwiningMap.id := by
  obtain ⟨c, hc, huniq⟩ := unitary_schur_scalar_of_topologicallyIrreducible hπ hirr
    T.toContinuousLinearMap T.isIntertwining'
  refine ⟨c, ContIntertwiningMap.ext ?_, fun c' hc' => huniq c' ?_⟩
  · simpa only [ContIntertwiningMap.toContinuousLinearMap_smul,
      ContIntertwiningMap.toContinuousLinearMap_id] using hc
  · simpa only [ContIntertwiningMap.toContinuousLinearMap_smul,
      ContIntertwiningMap.toContinuousLinearMap_id] using
      congrArg ContIntertwiningMap.toContinuousLinearMap hc'

/-- Canonical `ℂ`-linear isomorphism `(ContIntertwiningMap π π) ≃ₗ[ℂ] ℂ`. -/
@[expose] noncomputable def contIntertwiningMapSelfLinearEquiv
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hirr : IsTopologicallyIrreducible π) :
    ContIntertwiningMap π π ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.ofBijective
    { toFun := fun c : ℂ => c • (ContIntertwiningMap.id : ContIntertwiningMap π π)
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ ContIntertwiningMap.id
      map_smul' := fun _ _ => by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
    ⟨fun c₁ c₂ h12 => by
        have hH : Nontrivial H := hirr.1
        obtain ⟨v, hv⟩ := exists_ne (0 : H)
        exact smul_left_injective ℂ hv (congrArg (fun f : ContIntertwiningMap π π => f v) h12),
      fun T => by
        obtain ⟨c, hc, _⟩ := contIntertwiningMap_eq_smul_id hπ hirr T
        exact ⟨c, hc.symm⟩⟩).symm

/-- Inverse evaluation of `contIntertwiningMapSelfLinearEquiv`. -/
@[simp] theorem contIntertwiningMapSelfLinearEquiv_symm_apply
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hirr : IsTopologicallyIrreducible π)
    (c : ℂ) : (contIntertwiningMapSelfLinearEquiv hπ hirr).symm c = c • ContIntertwiningMap.id :=
  rfl

/-- Even when `H` is infinite-dimensional, `ContIntertwiningMap π π` has complex dimension `1`. -/
theorem finrank_contIntertwiningMap_self_eq_one
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hirr : IsTopologicallyIrreducible π) :
    Module.finrank ℂ (ContIntertwiningMap π π) = 1 :=
  (contIntertwiningMapSelfLinearEquiv hπ hirr).finrank_eq.trans (Module.finrank_self ℂ)

end ContinuousFunctionalCalculusSchur

/-! ### 4. Unitary Equivalence and Vanishing / Isometry Dichotomy -/

section UnitaryEquivBasic

variable {G H₁ H₂ H₃ : Type*} [Group G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

/-- Unitary equivalence between continuous representations `π₁` and `π₂` via `H₁ ≃ₗᵢ[ℂ] H₂`. -/
@[ext]
structure UnitaryEquiv (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂) where
  /-- Underlying `ℂ`-linear isometric isomorphism between the representation spaces. -/
  equiv : H₁ ≃ₗᵢ[ℂ] H₂
  /-- Pointwise `G`-equivariance of `equiv`. -/
  map_apply : ∀ g : G, ∀ v : H₁, equiv (π₁ g v) = π₂ g (equiv v)

namespace UnitaryEquiv

/-- Reflexive identity unitary equivalence `UnitaryEquiv π₁ π₁`. -/
@[expose] def refl (π₁ : ContRepresentation ℂ G H₁) : UnitaryEquiv π₁ π₁ :=
  ⟨LinearIsometryEquiv.refl ℂ H₁, fun _ _ => rfl⟩

/-- Symmetric inverse unitary equivalence `UnitaryEquiv π₂ π₁`. -/
@[expose] def symm {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (e : UnitaryEquiv π₁ π₂) : UnitaryEquiv π₂ π₁ where
  equiv := e.equiv.symm
  map_apply g w := e.equiv.injective (by
    rw [e.equiv.apply_symm_apply, e.map_apply, e.equiv.apply_symm_apply])

/-- Transitive composition of unitary equivalences. -/
@[expose] def trans {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    {π₃ : ContRepresentation ℂ G H₃} (e₁₂ : UnitaryEquiv π₁ π₂) (e₂₃ : UnitaryEquiv π₂ π₃) :
    UnitaryEquiv π₁ π₃ where
  equiv := e₁₂.equiv.trans e₂₃.equiv
  map_apply g v := by simp [e₁₂.map_apply, e₂₃.map_apply]

/-- Underlying continuous intertwining map of a `UnitaryEquiv`. -/
@[expose]
def toContIntertwiningMap {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (e : UnitaryEquiv π₁ π₂) : ContIntertwiningMap π₁ π₂ where
  toContinuousLinearMap := e.equiv.toContinuousLinearEquiv.toContinuousLinearMap
  isIntertwining' g := ContinuousLinearMap.ext (e.map_apply g)

/-- Pointwise evaluation of `toContIntertwiningMap`. -/
@[simp] theorem toContIntertwiningMap_apply {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (e : UnitaryEquiv π₁ π₂) (v : H₁) :
    e.toContIntertwiningMap v = e.equiv v := rfl

/-- Forward transfer of topological irreducibility along a `UnitaryEquiv`. -/
theorem isTopologicallyIrreducible {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (e : UnitaryEquiv π₁ π₂)
    (h₁ : IsTopologicallyIrreducible π₁) : IsTopologicallyIrreducible π₂ := by
  have hnt₁ : Nontrivial H₁ := h₁.1
  obtain ⟨x₁, x₂, hx12⟩ := exists_pair_ne H₁
  refine ⟨⟨⟨e.equiv x₁, e.equiv x₂, fun h => hx12 (e.equiv.injective h)⟩⟩, fun W hW => ?_⟩
  let W' : Submodule ℂ H₁ := W.comap e.equiv.toLinearMap
  have hW' : IsClosedInvariantSubspace π₁ W' :=
    ⟨hW.1.preimage e.equiv.continuous, fun g v hv => by
      rw [Submodule.mem_comap] at hv ⊢
      change e.equiv (π₁ g v) ∈ W
      rw [e.map_apply]
      exact hW.2 g (e.equiv v) hv⟩
  rcases h₁.2 W' hW' with hbot | htop
  · refine Or.inl (eq_bot_iff.mpr fun y hy => ?_)
    have hx : e.equiv.symm y ∈ W' := by
      rw [Submodule.mem_comap]
      change e.equiv (e.equiv.symm y) ∈ W
      rwa [e.equiv.apply_symm_apply]
    rw [hbot, Submodule.mem_bot] at hx
    rw [← e.equiv.apply_symm_apply y, hx, map_zero]
    exact Submodule.zero_mem ⊥
  · refine Or.inr (eq_top_iff.mpr fun y _ => ?_)
    have hx : e.equiv.symm y ∈ W' := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_comap] at hx
    change e.equiv (e.equiv.symm y) ∈ W at hx
    rwa [e.equiv.apply_symm_apply] at hx

/-- Unitary equivalence preserves topological irreducibility in both directions. -/
theorem isTopologicallyIrreducible_iff {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (e : UnitaryEquiv π₁ π₂) :
    IsTopologicallyIrreducible π₁ ↔ IsTopologicallyIrreducible π₂ :=
  ⟨e.isTopologicallyIrreducible, e.symm.isTopologicallyIrreducible⟩

end UnitaryEquiv

end UnitaryEquivBasic

section UnitarySchurDichotomy

variable {G H₁ H₂ : Type*} [Group G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- If `π₁` is unitary and topologically irreducible and `π₂` is unitary, then for any two bounded
intertwiners `T₁, T₂ : H₁ →L[ℂ] H₂`, `T₂.adjoint.comp T₁` is a unique scalar multiple of `id`. -/
theorem adjoint_comp_intertwiner_eq_smul_id
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary) (hirr₁ : IsTopologicallyIrreducible π₁)
    (T₁ T₂ : H₁ →L[ℂ] H₂) (hT₁ : ∀ g : G, T₁.comp (π₁ g) = (π₂ g).comp T₁)
    (hT₂ : ∀ g : G, T₂.comp (π₁ g) = (π₂ g).comp T₂) :
    ∃! c : ℂ, (ContinuousLinearMap.adjoint T₂).comp T₁ = c • ContinuousLinearMap.id ℂ H₁ := by
  apply unitary_schur_scalar_of_topologicallyIrreducible h₁ hirr₁
  intro g
  rw [ContinuousLinearMap.comp_assoc, hT₁ g, ← ContinuousLinearMap.comp_assoc,
    adjoint_intertwining h₁ h₂ T₂ hT₂ g, ContinuousLinearMap.comp_assoc]

/-- Inner-product proportionality for bounded intertwiners from a topologically irreducible unitary
representation `π₁` into any unitary representation `π₂`. -/
theorem inner_intertwiner_into_unitary_eq_smul
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary) (hirr₁ : IsTopologicallyIrreducible π₁)
    (T₁ T₂ : H₁ →L[ℂ] H₂) (hT₁ : ∀ g : G, T₁.comp (π₁ g) = (π₂ g).comp T₁)
    (hT₂ : ∀ g : G, T₂.comp (π₁ g) = (π₂ g).comp T₂) :
    ∃! c : ℂ, ∀ v w : H₁, ⟪T₁ v, T₂ w⟫_ℂ = c * ⟪v, w⟫_ℂ := by
  obtain ⟨z, hz, _⟩ := adjoint_comp_intertwiner_eq_smul_id h₁ h₂ hirr₁ T₁ T₂ hT₁ hT₂
  have hformula : ∀ v w : H₁, ⟪T₁ v, T₂ w⟫_ℂ = star z * ⟪v, w⟫_ℂ := fun v w => by
    calc
      ⟪T₁ v, T₂ w⟫_ℂ = ⟪((ContinuousLinearMap.adjoint T₂).comp T₁) v, w⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left T₂ w (T₁ v)).symm
      _ = ⟪(z • ContinuousLinearMap.id ℂ H₁) v, w⟫_ℂ := by rw [hz]
      _ = star z * ⟪v, w⟫_ℂ := by
        simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, Complex.star_def]
  refine ⟨star z, hformula, fun c' hc' => ?_⟩
  have hH₁ : Nontrivial H₁ := hirr₁.1
  obtain ⟨v, hv⟩ := exists_ne (0 : H₁)
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv) ((hc' v v).symm.trans (hformula v v))

/-- Full structural version of the **Unitary Schur Dichotomy**. -/
theorem unitary_schur_dichotomy_full {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary)
    (hirr₁ : IsTopologicallyIrreducible π₁) (hirr₂ : IsTopologicallyIrreducible π₂)
    (T : H₁ →L[ℂ] H₂) (hT : ∀ g : G, T.comp (π₁ g) = (π₂ g).comp T) :
    T = 0 ∨ ∃ c : ℝ, 0 < c ∧
      (ContinuousLinearMap.adjoint T).comp T = (c ^ 2 : ℂ) • ContinuousLinearMap.id ℂ H₁ ∧
      T.comp (ContinuousLinearMap.adjoint T) = (c ^ 2 : ℂ) • ContinuousLinearMap.id ℂ H₂ ∧
      ∃ e : UnitaryEquiv π₁ π₂, ∀ v : H₁, T v = (c : ℂ) • e.equiv v := by
  by_cases hT0 : T = 0
  · exact Or.inl hT0
  · obtain ⟨r₁, hr₁⟩ := selfAdjoint_intertwiner_eq_smul_id h₁ hirr₁
      ((ContinuousLinearMap.adjoint T).comp T) (isSelfAdjoint_adjoint_comp_self T)
      (adjoint_comp_self_intertwining h₁ h₂ T hT)
    obtain ⟨r₂, hr₂⟩ := selfAdjoint_intertwiner_eq_smul_id h₂ hirr₂
      (T.comp (ContinuousLinearMap.adjoint T)) (isSelfAdjoint_self_comp_adjoint T)
      (self_comp_adjoint_intertwining h₁ h₂ T hT)
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : H₁, T v₀ ≠ 0 := by
      by_contra h_ex
      exact hT0 (ContinuousLinearMap.ext fun x => not_not.mp fun hx => h_ex ⟨x, hx⟩)
    have hv₀_ne : v₀ ≠ 0 := fun h0 => hv₀ (by rw [h0, map_zero])
    have hnorm_eq : ∀ v : H₁, ‖T v‖ ^ 2 = r₁ * ‖v‖ ^ 2 := fun v => by
      have h_in : ⟪T v, T v⟫_ℂ = ⟪((ContinuousLinearMap.adjoint T).comp T) v, v⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left T v (T v)).symm
      rw [hr₁] at h_in
      simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at h_in
      exact Complex.ofReal_injective
        (by simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using h_in)
    have hr₁_pos : 0 < r₁ := pos_of_mul_pos_left
      (hnorm_eq v₀ ▸ sq_pos_of_pos (norm_pos_iff.mpr hv₀))
      (sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)).le
    have hr₂_eq : r₂ = r₁ := by
      have hassoc : (T.comp ((ContinuousLinearMap.adjoint T).comp T)) v₀ =
          ((T.comp (ContinuousLinearMap.adjoint T)).comp T) v₀ := rfl
      rw [hr₁, hr₂] at hassoc
      simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, smul_apply] at hassoc
      exact Complex.ofReal_injective (smul_left_injective ℂ hv₀ hassoc.symm)
    let c : ℝ := Real.sqrt r₁
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hr₁_pos
    have hc_sq : c ^ 2 = r₁ := Real.sq_sqrt hr₁_pos.le
    have hc_cast_sq : ((c : ℂ) ^ 2) = (r₁ : ℂ) := by exact_mod_cast hc_sq
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    let U : H₁ →L[ℂ] H₂ := ((c⁻¹ : ℝ) : ℂ) • T
    have hU_norm : ∀ v : H₁, ‖U v‖ = ‖v‖ := fun v => by
      have hnorm_T : ‖T v‖ = c * ‖v‖ := (sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg hc_pos.le (norm_nonneg _))).mp (by rw [mul_pow, hc_sq, hnorm_eq v])
      dsimp only [U]
      rw [smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), hnorm_T, inv_mul_cancel_left₀ hc_pos.ne']
    have hU_surj : Function.Surjective U := fun w =>
      ⟨((c⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.adjoint T w, by
        dsimp only [U]
        rw [smul_apply, map_smul, smul_smul]
        change (((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ)) •
          ((T.comp (ContinuousLinearMap.adjoint T)) w) = w
        rw [hr₂, hr₂_eq, ← hc_cast_sq, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
        have hinv : (((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ)) * (c : ℂ) ^ 2 = 1 := by
          push_cast
          field_simp [hc_ne]
        rw [hinv, one_smul]⟩
    let eqv : UnitaryEquiv π₁ π₂ :=
      { equiv := LinearIsometryEquiv.ofSurjective ⟨U.toLinearMap, hU_norm⟩ hU_surj
        map_apply := fun g v => by
          change ((c⁻¹ : ℝ) : ℂ) • T (π₁ g v) = π₂ g (((c⁻¹ : ℝ) : ℂ) • T v)
          rw [map_smul]
          exact congrArg (((c⁻¹ : ℝ) : ℂ) • ·) (congrArg (fun L : H₁ →L[ℂ] H₂ => L v) (hT g)) }
    refine Or.inr ⟨c, hc_pos, by rw [hc_cast_sq, hr₁], by rw [hc_cast_sq, ← hr₂_eq, hr₂], eqv,
      fun v => ?_⟩
    change T v = (c : ℂ) • (((c⁻¹ : ℝ) : ℂ) • T v)
    have hcc : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by simpa using mul_inv_cancel₀ hc_ne
    rw [smul_smul, hcc, one_smul]

/-- **Unitary Schur Dichotomy**: Either `T = 0` or `∃ c : ℝ, 0 < c ∧ Nonempty (UnitaryEquiv π₁ π₂)`
for any bounded intertwiner `T` between topologically irreducible unitary representations. -/
theorem unitary_schur_dichotomy {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary)
    (hirr₁ : IsTopologicallyIrreducible π₁) (hirr₂ : IsTopologicallyIrreducible π₂)
    (T : H₁ →L[ℂ] H₂) (hT : ∀ g : G, T.comp (π₁ g) = (π₂ g).comp T) :
    T = 0 ∨ ∃ c : ℝ, 0 < c ∧ Nonempty (UnitaryEquiv π₁ π₂) := by
  rcases unitary_schur_dichotomy_full h₁ h₂ hirr₁ hirr₂ T hT with rfl | ⟨c, hc, _, _, e, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c, hc, ⟨e⟩⟩

/-- **Vanishing of Intertwiners Between Inequivalent Unitary Irreps**: If `π₁, π₂` are topologically
irreducible unitary representations with `IsEmpty (UnitaryEquiv π₁ π₂)`, then `T = 0`. -/
theorem intertwiner_eq_zero_of_isEmpty_unitaryEquiv
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary)
    (hirr₁ : IsTopologicallyIrreducible π₁) (hirr₂ : IsTopologicallyIrreducible π₂)
    (hempty : IsEmpty (UnitaryEquiv π₁ π₂)) (T : H₁ →L[ℂ] H₂)
    (hT : ∀ g : G, T.comp (π₁ g) = (π₂ g).comp T) : T = 0 := by
  rcases unitary_schur_dichotomy h₁ h₂ hirr₁ hirr₂ T hT with h0 | ⟨_, _, ⟨e⟩⟩
  · exact h0
  · exact False.elim (hempty.false e)

/-- Proportionality of bounded intertwiners between topologically irreducible unitary irreps. -/
theorem intertwiner_proportional_of_nonzero {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary)
    (hirr₁ : IsTopologicallyIrreducible π₁) (hirr₂ : IsTopologicallyIrreducible π₂)
    {T₁ : H₁ →L[ℂ] H₂} (hT₁_ne : T₁ ≠ 0) (T₂ : H₁ →L[ℂ] H₂)
    (hT₁ : ∀ g : G, T₁.comp (π₁ g) = (π₂ g).comp T₁)
    (hT₂ : ∀ g : G, T₂.comp (π₁ g) = (π₂ g).comp T₂) : ∃! z : ℂ, T₂ = z • T₁ := by
  rcases unitary_schur_dichotomy_full h₁ h₂ hirr₁ hirr₂ T₁ hT₁ with h0 | ⟨c, hc, _, _, e, he⟩
  · exact False.elim (hT₁_ne h0)
  · let S : H₁ →L[ℂ] H₁ := (e.equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp T₂
    have hS_int : ∀ g : G, S.comp (π₁ g) = (π₁ g).comp S := fun g => by
      ext v
      simp only [S, ContinuousLinearMap.comp_apply]
      change e.equiv.symm (T₂ (π₁ g v)) = π₁ g (e.equiv.symm (T₂ v))
      rw [show T₂ (π₁ g v) = π₂ g (T₂ v) from congrArg (fun L : H₁ →L[ℂ] H₂ => L v) (hT₂ g)]
      exact e.symm.map_apply g (T₂ v)
    obtain ⟨w, hw, _⟩ := unitary_schur_scalar_of_topologicallyIrreducible h₁ hirr₁ S hS_int
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hrel : T₂ = (w * (c : ℂ)⁻¹) • T₁ := by
      ext v
      have hSv : e.equiv.symm (T₂ v) = w • v := congrArg (fun L : H₁ →L[ℂ] H₁ => L v) hw
      rw [show T₂ v = e.equiv (w • v) by rw [← hSv, e.equiv.apply_symm_apply],
        map_smul, smul_apply, he v, smul_smul, inv_mul_cancel_right₀ hc_ne]
    refine ⟨w * (c : ℂ)⁻¹, hrel, fun z' hz' => ?_⟩
    dsimp only at hz'
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : H₁, T₁ v₀ ≠ 0 := by
      by_contra h_ex
      exact hT₁_ne (ContinuousLinearMap.ext fun x => not_not.mp fun hx => h_ex ⟨x, hx⟩)
    have hev : (z' • T₁) v₀ = ((w * (c : ℂ)⁻¹) • T₁) v₀ := by rw [← hz', hrel]
    simp only [smul_apply] at hev
    exact smul_left_injective ℂ hv₀ hev

end UnitarySchurDichotomy

/-! ### 5. Unconditional Classical Producers and Reducible Sharpness Counterexample -/

section ClassicalWitnessesAndSharpness

/-- Sign character `DihedralGroup 4 → ℂ` sending `r i ↦ 1` and `sr i ↦ -1`. -/
@[expose] def dihedralSignScalar : DihedralGroup 4 → ℂ
  | DihedralGroup.r _ => 1
  | DihedralGroup.sr _ => -1

private theorem dihedralSignScalar_mul (g h : DihedralGroup 4) :
    dihedralSignScalar (g * h) = dihedralSignScalar g * dihedralSignScalar h :=
  match g, h with
  | .r _, .r _ => by simp [dihedralSignScalar]
  | .r _, .sr _ => by simp [dihedralSignScalar]
  | .sr _, .r _ => by simp [dihedralSignScalar]
  | .sr _, .sr _ => by simp [dihedralSignScalar]

/-- One-dimensional continuous unitary sign representation of `DihedralGroup 4` on `ℂ`. -/
@[expose] noncomputable def dihedralSignRep : ContRepresentation ℂ (DihedralGroup 4) ℂ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g => dihedralSignScalar g • ContinuousLinearMap.id ℂ ℂ
      map_one' := one_smul ℂ (ContinuousLinearMap.id ℂ ℂ)
      map_mul' := fun g h => ContinuousLinearMap.ext fun z => by
        simp only [smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, dihedralSignScalar_mul, smul_eq_mul, mul_assoc] }

/-- Pointwise evaluation of `dihedralSignRep`. -/
@[simp] theorem dihedralSignRep_apply (g : DihedralGroup 4) (z : ℂ) :
    dihedralSignRep g z = dihedralSignScalar g * z := rfl

/-- Unconditional unitarity of `dihedralSignRep`. -/
theorem isUnitary_dihedralSignRep : dihedralSignRep.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g z => match g with
    | .r _ => by simp [dihedralSignScalar]
    | .sr _ => by simp [dihedralSignScalar]

/-- **Unconditional Producer #1 of `IsTopologicallyIrreducible`**: `dihedralSignRep` on `ℂ`. -/
theorem isTopologicallyIrreducible_dihedralSignRep :
    IsTopologicallyIrreducible dihedralSignRep := ⟨inferInstance, fun W _ => by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · obtain ⟨z, hzW, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    refine Or.inr (eq_top_iff.mpr fun w _ => ?_)
    have h1 : (1 : ℂ) ∈ W := by
      simpa only [smul_eq_mul, inv_mul_cancel₀ hz0] using W.smul_mem z⁻¹ hzW
    simpa only [smul_eq_mul, mul_one] using W.smul_mem w h1⟩

/-- Counterclockwise quarter-turn `(v₀, v₁) ↦ (-v₁, v₀)` on `EuclideanSpace ℂ (Fin 2)`. -/
@[expose]
noncomputable def rotQuarterOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![-(EuclideanSpace.proj (1 : Fin 2)), EuclideanSpace.proj (0 : Fin 2)])

/-- First-axis reflection `(v₀, v₁) ↦ (v₀, -v₁)` on `EuclideanSpace ℂ (Fin 2)`. -/
@[expose] noncomputable def reflAxisOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (0 : Fin 2), -(EuclideanSpace.proj (1 : Fin 2))])

private theorem rotQuarterOp_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    rotQuarterOp v 0 = -v 1 := rfl

private theorem rotQuarterOp_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    rotQuarterOp v 1 = v 0 := rfl

private theorem reflAxisOp_apply_zero (v : EuclideanSpace ℂ (Fin 2)) : reflAxisOp v 0 = v 0 := rfl

private theorem reflAxisOp_apply_one (v : EuclideanSpace ℂ (Fin 2)) : reflAxisOp v 1 = -v 1 := rfl

private theorem rotQuarterOp_pow_four : rotQuarterOp ^ 4 = 1 := by
  ext v i
  fin_cases i
  · change rotQuarterOp (rotQuarterOp (rotQuarterOp (rotQuarterOp v))) 0 = v 0
    simp [rotQuarterOp_apply_zero, rotQuarterOp_apply_one]
  · change rotQuarterOp (rotQuarterOp (rotQuarterOp (rotQuarterOp v))) 1 = v 1
    simp [rotQuarterOp_apply_zero, rotQuarterOp_apply_one]

private theorem rotQuarterOp_pow_mod_four (k : ℕ) : rotQuarterOp ^ (k % 4) = rotQuarterOp ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, rotQuarterOp_pow_four, one_pow, one_mul]

private theorem reflAxisOp_mul_self : reflAxisOp * reflAxisOp = 1 := by
  ext v i
  fin_cases i
  · change reflAxisOp (reflAxisOp v) 0 = v 0
    simp [reflAxisOp_apply_zero]
  · change reflAxisOp (reflAxisOp v) 1 = v 1
    simp [reflAxisOp_apply_one]

private theorem rotQuarterOp_mul_refl :
    rotQuarterOp * reflAxisOp = reflAxisOp * rotQuarterOp ^ 3 := by
  ext v j
  fin_cases j
  · change rotQuarterOp (reflAxisOp v) 0 =
      reflAxisOp (rotQuarterOp (rotQuarterOp (rotQuarterOp v))) 0
    simp [rotQuarterOp_apply_zero, rotQuarterOp_apply_one, reflAxisOp_apply_zero,
      reflAxisOp_apply_one]
  · change rotQuarterOp (reflAxisOp v) 1 =
      reflAxisOp (rotQuarterOp (rotQuarterOp (rotQuarterOp v))) 1
    simp [rotQuarterOp_apply_zero, rotQuarterOp_apply_one, reflAxisOp_apply_zero,
      reflAxisOp_apply_one]

private theorem rotQuarterOp_pow_zmod_mul_refl (i : ZMod 4) :
    rotQuarterOp ^ i.val * reflAxisOp = reflAxisOp * rotQuarterOp ^ (-i).val := by
  fin_cases i
  · change rotQuarterOp ^ 0 * reflAxisOp = reflAxisOp * rotQuarterOp ^ 0
    simp
  · exact rotQuarterOp_mul_refl
  · ext v j
    fin_cases j
    · change rotQuarterOp (rotQuarterOp (reflAxisOp v)) 0 =
        reflAxisOp (rotQuarterOp (rotQuarterOp v)) 0
      simp [rotQuarterOp_apply_zero, rotQuarterOp_apply_one, reflAxisOp_apply_zero]
    · change rotQuarterOp (rotQuarterOp (reflAxisOp v)) 1 =
        reflAxisOp (rotQuarterOp (rotQuarterOp v)) 1
      simp [rotQuarterOp_apply_zero, rotQuarterOp_apply_one, reflAxisOp_apply_one]
  · calc
      rotQuarterOp ^ 3 * reflAxisOp =
          (reflAxisOp * reflAxisOp) * rotQuarterOp ^ 3 * reflAxisOp := by
        rw [reflAxisOp_mul_self, one_mul]
      _ = reflAxisOp * (reflAxisOp * rotQuarterOp ^ 3) * reflAxisOp := by simp only [mul_assoc]
      _ = reflAxisOp * rotQuarterOp * (reflAxisOp * reflAxisOp) := by
        rw [← rotQuarterOp_mul_refl]
        simp only [mul_assoc]
      _ = reflAxisOp * rotQuarterOp ^ 1 := by rw [reflAxisOp_mul_self, mul_one, pow_one]

/-- Operator assignment of the standard 2D representation of `DihedralGroup 4`. -/
@[expose] noncomputable def dihedralTwoDimOp :
    DihedralGroup 4 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  | DihedralGroup.r i => rotQuarterOp ^ i.val
  | DihedralGroup.sr i => reflAxisOp * rotQuarterOp ^ i.val

private theorem rotQuarterOp_zmod_add (i j : ZMod 4) :
    rotQuarterOp ^ (i + j).val = rotQuarterOp ^ i.val * rotQuarterOp ^ j.val := by
  rw [ZMod.val_add, rotQuarterOp_pow_mod_four, pow_add]

/-- Two-dimensional continuous unitary representation of `DihedralGroup 4` on `ℂ²`. -/
@[expose] noncomputable def dihedralTwoDimRep :
    ContRepresentation ℂ (DihedralGroup 4) (EuclideanSpace ℂ (Fin 2)) :=
  ContRepresentation.ofMonoidHom
    { toFun := dihedralTwoDimOp
      map_one' := by
        change rotQuarterOp ^ (0 : ZMod 4).val = 1
        simp
      map_mul' := fun g h => by
        match g, h with
        | .r i, .r j => exact rotQuarterOp_zmod_add i j
        | .r i, .sr j =>
          dsimp only [DihedralGroup.r_mul_sr, dihedralTwoDimOp]
          rw [sub_eq_neg_add, rotQuarterOp_zmod_add, ← mul_assoc,
            ← rotQuarterOp_pow_zmod_mul_refl, mul_assoc]
        | .sr i, .r j =>
          dsimp only [DihedralGroup.sr_mul_r, dihedralTwoDimOp]
          rw [rotQuarterOp_zmod_add, mul_assoc]
        | .sr i, .sr j =>
          dsimp only [DihedralGroup.sr_mul_sr, dihedralTwoDimOp]
          rw [sub_eq_neg_add, rotQuarterOp_zmod_add,
            ← one_mul (rotQuarterOp ^ (-i).val * rotQuarterOp ^ j.val), ← reflAxisOp_mul_self]
          calc
            (reflAxisOp * reflAxisOp) * (rotQuarterOp ^ (-i).val * rotQuarterOp ^ j.val) =
                reflAxisOp * (reflAxisOp * rotQuarterOp ^ (-i).val) * rotQuarterOp ^ j.val := by
              simp only [mul_assoc]
            _ = (reflAxisOp * rotQuarterOp ^ i.val) * (reflAxisOp * rotQuarterOp ^ j.val) := by
              rw [← rotQuarterOp_pow_zmod_mul_refl]
              simp only [mul_assoc] }

private theorem norm_rotQuarterOp (v : EuclideanSpace ℂ (Fin 2)) : ‖rotQuarterOp v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      rotQuarterOp_apply_zero, rotQuarterOp_apply_one, norm_neg, add_comm])

private theorem norm_reflAxisOp (v : EuclideanSpace ℂ (Fin 2)) : ‖reflAxisOp v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      reflAxisOp_apply_zero, reflAxisOp_apply_one, norm_neg])

private theorem norm_rotQuarterOp_pow (k : ℕ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖(rotQuarterOp ^ k) v‖ = ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, norm_rotQuarterOp, ih]

/-- Unconditional unitarity of `dihedralTwoDimRep`. -/
theorem isUnitary_dihedralTwoDimRep : dihedralTwoDimRep.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v => match g with
    | .r i => norm_rotQuarterOp_pow i.val v
    | .sr i => by
      change ‖reflAxisOp ((rotQuarterOp ^ i.val) v)‖ = ‖v‖
      rw [norm_reflAxisOp, norm_rotQuarterOp_pow]

/-- **Unconditional Producer #2 of `IsTopologicallyIrreducible`**: `dihedralTwoDimRep` on `ℂ²`. -/
theorem isTopologicallyIrreducible_dihedralTwoDimRep :
    IsTopologicallyIrreducible dihedralTwoDimRep := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hswap : ∀ u : EuclideanSpace ℂ (Fin 2),
        dihedralTwoDimRep (DihedralGroup.sr 3) u 0 = u 1 ∧
          dihedralTwoDimRep (DihedralGroup.sr 3) u 1 = u 0 := fun u =>
      ⟨by
          change reflAxisOp (rotQuarterOp (rotQuarterOp (rotQuarterOp u))) 0 = u 1
          simp [reflAxisOp_apply_zero, rotQuarterOp_apply_zero, rotQuarterOp_apply_one],
        by
          change reflAxisOp (rotQuarterOp (rotQuarterOp (rotQuarterOp u))) 1 = u 0
          simp [reflAxisOp_apply_one, rotQuarterOp_apply_zero, rotQuarterOp_apply_one]⟩
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w 0 ≠ 0 := by
      by_cases hv_zero : v 0 = 0
      · refine ⟨dihedralTwoDimRep (DihedralGroup.sr 3) v, hW.2 (DihedralGroup.sr 3) v hvW, ?_⟩
        rw [(hswap v).1]
        exact fun hv1 => hv0 (by
          ext i
          fin_cases i
          · exact hv_zero
          · exact hv1)
      · exact ⟨v, hvW, hv_zero⟩
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₀_mem : e₀ ∈ W := by
      have h2w0_ne : (2 * w 0 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hw0
      have hscaled : (2 * w 0)⁻¹ • (w + dihedralTwoDimRep (DihedralGroup.sr 0) w) ∈ W :=
        W.smul_mem (2 * w 0)⁻¹ (W.add_mem hwW (hW.2 (DihedralGroup.sr 0) w hwW))
      have heq_e₀ : (2 * w 0)⁻¹ • (w + dihedralTwoDimRep (DihedralGroup.sr 0) w) = e₀ := by
        ext i
        fin_cases i
        · change (2 * w 0)⁻¹ * (w 0 + reflAxisOp w 0) = e₀ 0
          rw [reflAxisOp_apply_zero, ← two_mul, inv_mul_cancel₀ h2w0_ne]
          simp [e₀]
        · change (2 * w 0)⁻¹ * (w 1 + reflAxisOp w 1) = e₀ 1
          rw [reflAxisOp_apply_one, add_neg_cancel, mul_zero]
          simp [e₀]
      rwa [heq_e₀] at hscaled
    have he₁_mem : e₁ ∈ W := by
      have hmem : dihedralTwoDimRep (DihedralGroup.sr 3) e₀ ∈ W :=
        hW.2 (DihedralGroup.sr 3) e₀ he₀_mem
      have heq_e₁ : dihedralTwoDimRep (DihedralGroup.sr 3) e₀ = e₁ := by
        ext i
        fin_cases i
        · change dihedralTwoDimRep (DihedralGroup.sr 3) e₀ 0 = e₁ 0
          rw [(hswap e₀).1]
          simp [e₀, e₁]
        · change dihedralTwoDimRep (DihedralGroup.sr 3) e₀ 1 = e₁ 1
          rw [(hswap e₀).2]
          simp [e₀, e₁]
      rwa [heq_e₁] at hmem
    refine Or.inr (eq_top_iff.mpr fun u _ => ?_)
    have hu_eq : u = u 0 • e₀ + u 1 • e₁ := by
      ext i
      fin_cases i
      · simp [e₀, e₁]
      · simp [e₀, e₁]
    rw [hu_eq]
    exact W.add_mem (W.smul_mem (u 0) he₀_mem) (W.smul_mem (u 1) he₁_mem)

/-- Inequivalence witness between `dihedralSignRep` and `dihedralTwoDimRep`. -/
theorem isEmpty_unitaryEquiv_dihedralSign_twoDim :
    IsEmpty (UnitaryEquiv dihedralSignRep dihedralTwoDimRep) := ⟨fun e => by
  have hfin := e.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_self, finrank_euclideanSpace_fin] at hfin
  omega⟩

/-- Every bounded intertwiner from `dihedralSignRep` to `dihedralTwoDimRep` vanishes. -/
theorem dihedralSign_twoDim_intertwiner_eq_zero (T : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hT : ∀ g : DihedralGroup 4, T.comp (dihedralSignRep g) = (dihedralTwoDimRep g).comp T) :
    T = 0 :=
  intertwiner_eq_zero_of_isEmpty_unitaryEquiv isUnitary_dihedralSignRep
    isUnitary_dihedralTwoDimRep isTopologicallyIrreducible_dihedralSignRep
    isTopologicallyIrreducible_dihedralTwoDimRep isEmpty_unitaryEquiv_dihedralSign_twoDim T hT

/-- Reducible diagonal unitary representation of `DihedralGroup 4` on `EuclideanSpace ℂ (Fin 2)`. -/
@[expose] noncomputable def dihedralDiagRep :
    ContRepresentation ℂ (DihedralGroup 4) (EuclideanSpace ℂ (Fin 2)) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g => match g with | DihedralGroup.r _ => 1 | DihedralGroup.sr _ => reflAxisOp
      map_one' := rfl
      map_mul' := fun g h => by
        match g, h with
        | .r _, .r _ => simp
        | .r _, .sr _ => simp
        | .sr _, .r _ => simp
        | .sr _, .sr _ => exact reflAxisOp_mul_self.symm }

/-- Unconditional unitarity of `dihedralDiagRep`. -/
theorem isUnitary_dihedralDiagRep : dihedralDiagRep.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v => match g with
    | .r _ => rfl
    | .sr _ => norm_reflAxisOp v

/-- First coordinate axis `{v | v 1 = 0}` in `EuclideanSpace ℂ (Fin 2)`. -/
@[expose] noncomputable def firstCoordSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap

/-- Second coordinate axis `{v | v 0 = 0}` in `EuclideanSpace ℂ (Fin 2)`. -/
@[expose] noncomputable def secondCoordSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  LinearMap.ker (EuclideanSpace.proj (0 : Fin 2)).toLinearMap

/-- **Unconditional Producer #1 of `IsClosedInvariantSubspace`**: `firstCoordSubspace`. -/
theorem isClosedInvariantSubspace_firstCoordSubspace :
    IsClosedInvariantSubspace dihedralDiagRep firstCoordSubspace :=
  ⟨(EuclideanSpace.proj (1 : Fin 2)).isClosed_ker, fun g v hv => match g with
    | .r _ => hv
    | .sr _ => by
      rw [firstCoordSubspace, LinearMap.mem_ker] at hv ⊢
      exact (reflAxisOp_apply_one v).trans (neg_eq_zero.mpr hv)⟩

/-- **Unconditional Producer #2 of `IsClosedInvariantSubspace`**: `secondCoordSubspace`. -/
theorem isClosedInvariantSubspace_secondCoordSubspace :
    IsClosedInvariantSubspace dihedralDiagRep secondCoordSubspace :=
  ⟨(EuclideanSpace.proj (0 : Fin 2)).isClosed_ker, fun g _ hv => match g with
    | .r _ => hv
    | .sr _ => hv⟩

/-- Reducibility witness: `dihedralDiagRep` is NOT topologically irreducible. -/
theorem not_isTopologicallyIrreducible_dihedralDiagRep :
    ¬ IsTopologicallyIrreducible dihedralDiagRep := fun hirr => by
  rcases hirr.2 firstCoordSubspace isClosedInvariantSubspace_firstCoordSubspace with hbot | htop
  · have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ firstCoordSubspace := by
      rw [firstCoordSubspace, LinearMap.mem_ker]
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 1 = 0
      simp
    have h10 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0)
      ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
    simp at h10
  · have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ firstCoordSubspace :=
      htop.symm ▸ Submodule.mem_top
    rw [firstCoordSubspace, LinearMap.mem_ker] at hmem
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1 = 0 at hmem
    simp at hmem

/-- Orthogonal projection `(v₀, v₁) ↦ (v₀, 0)` onto `firstCoordSubspace`. -/
@[expose]
noncomputable def firstCoordProj : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (0 : Fin 2), 0])

private theorem firstCoordProj_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    firstCoordProj v 0 = v 0 := rfl

private theorem firstCoordProj_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    firstCoordProj v 1 = 0 := rfl

/-- `firstCoordProj` is a self-adjoint bounded operator on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isSelfAdjoint_firstCoordProj : IsSelfAdjoint firstCoordProj := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, firstCoordProj_apply_zero, firstCoordProj_apply_one]

/-- `firstCoordProj` commutes with `dihedralDiagRep`. -/
theorem firstCoordProj_intertwining (g : DihedralGroup 4) :
    firstCoordProj.comp (dihedralDiagRep g) = (dihedralDiagRep g).comp firstCoordProj := by
  rcases g with i | i
  · rfl
  · ext v j
    fin_cases j
    · rfl
    · exact (neg_zero : -(0 : ℂ) = 0).symm

/-- `firstCoordProj` is not a complex scalar multiple of `ContinuousLinearMap.id`. -/
theorem firstCoordProj_ne_smul_id (c : ℂ) :
    firstCoordProj ≠ c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := fun heq => by
  have he0 := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
    L (EuclideanSpace.single 0 1) 0) heq
  have he1 := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
    L (EuclideanSpace.single 1 1) 1) heq
  have hc1 : (1 : ℂ) = c := by simpa [firstCoordProj_apply_zero] using he0
  have hc0 : (0 : ℂ) = c := by simpa [firstCoordProj_apply_one] using he1
  exact one_ne_zero (hc1.trans hc0.symm)

/-- **Sharpness of Topological Irreducibility in Unitary Schur's Lemma**: `dihedralDiagRep` is
unitary, fails `IsTopologicallyIrreducible`, and admits a self-adjoint bounded intertwiner
`firstCoordProj` that is not a scalar multiple of `ContinuousLinearMap.id`. -/
theorem reducible_unitary_nonscalar_intertwiner_sharpness :
    dihedralDiagRep.IsUnitary ∧ ¬ IsTopologicallyIrreducible dihedralDiagRep ∧
      IsSelfAdjoint firstCoordProj ∧
      (∀ g : DihedralGroup 4,
        firstCoordProj.comp (dihedralDiagRep g) = (dihedralDiagRep g).comp firstCoordProj) ∧
      (∀ c : ℂ, firstCoordProj ≠ c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) :=
  ⟨isUnitary_dihedralDiagRep, not_isTopologicallyIrreducible_dihedralDiagRep,
    isSelfAdjoint_firstCoordProj, firstCoordProj_intertwining, firstCoordProj_ne_smul_id⟩

end ClassicalWitnessesAndSharpness

end PaperLib.PlancherelFormalDegree.HilbertSchurLemma
