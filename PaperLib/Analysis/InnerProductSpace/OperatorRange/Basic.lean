/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

import PaperLib.Analysis.OperatorDilation.MonotoneLimit
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Operator Ranges in Hilbert Spaces

This module develops Fillmore and Williams's (1971) theory of operator ranges (operator-range
subspaces, also known as Julia–Halmos–Fillmore–Williams operator ranges) on complete Hilbert spaces
over `𝕜` (`[RCLike 𝕜]`):

1. **Definition and cross-space characterization**: a submodule `M : Submodule 𝕜 H` is an
   *operator range* (`PaperLib.Submodule.IsOperatorRange M`) if
   `M = LinearMap.range T.toLinearMap` for some bounded endomorphism `T : H →L[𝕜] H`. Over complete
   inner product spaces, any bounded operator `T : K →L[𝕜] H` from an arbitrary complete inner
   product space `K` has operator-range image (`PaperLib.Submodule.isOperatorRange_range_of_clm`),
   realized by the positive self-adjoint endomorphism `T.adjoint.modulus : H →L[𝕜] H` via Douglas's
   theorem; hence every operator range is the range of a positive bounded operator
   (`PaperLib.Submodule.IsOperatorRange.exists_isPositive`).
2. **Closed subspaces and functoriality**: every closed subspace (in particular `⊥`, `⊤`, and every
   orthogonal complement `Mᗮ`) is an operator range
   (`PaperLib.Submodule.IsOperatorRange.of_isClosed`,
   `PaperLib.Submodule.isOperatorRange_orthogonal`), operator ranges are invariant under continuous
   linear equivalences (`PaperLib.ContinuousLinearEquiv.isOperatorRange_map_iff`), and are closed
   under images and preimages by arbitrary bounded linear maps
   (`PaperLib.Submodule.IsOperatorRange.map_continuousLinearMap`,
   `PaperLib.Submodule.IsOperatorRange.comap_continuousLinearMap`).
3. **Lattice operations (Fillmore–Williams Theorem 2.2 and Corollary 2, p. 260)**: sums and
   intersections of finite collections of operator ranges are again operator ranges
   (`PaperLib.Submodule.IsOperatorRange.sup`,
   `PaperLib.Submodule.IsOperatorRange.iSup_finset`,
   `PaperLib.Submodule.IsOperatorRange.inf`,
   `PaperLib.Submodule.IsOperatorRange.iInf_finset`).
4. **Closed-sum rigidity and decomposition (Fillmore–Williams Theorems 2.3 and 2.4)**: if two
   operator ranges `M₁, M₂` are disjoint and `M₁ ⊔ M₂` is closed, then both `M₁` and `M₂` are
   closed (`PaperLib.Submodule.IsOperatorRange.isClosed_of_isClosed_sup_disjoint`); more generally,
   whenever `M₁, M₂` are operator ranges whose sum `M₁ ⊔ M₂` is closed, there exist closed disjoint
   subspaces `N₁ ≤ M₁` and `N₂ ≤ M₂` with `N₁ ⊔ N₂ = M₁ ⊔ M₂`
   (`PaperLib.Submodule.IsOperatorRange.exists_closed_le_sup_eq_disjoint`), proved by reducing to
   the closed subspace `W = M₁ ⊔ M₂`, normalizing by `(T₁ T₁† + T₂ T₂†)^{1/2}`, and splitting along
   the spectral projection of the resulting positive contraction above `1 / 2` constructed via
   Vigier's monotone strong-limit theorem and the real continuous functional calculus.
5. **Concrete positive and negative witnesses**: `ContinuousLinearMap.invSuccDiagLp` exhibits a
   dense, non-closed operator range on `ℓ²(ℕ, 𝕜)`; any infinite-dimensional complete Hilbert space
   (and specifically `ℓ²(ℕ, 𝕜)`) contains a dense hyperplane `ker φ` which is not an operator range;
   and `EuclideanSpace 𝕜 (Fin 3)` exhibits a non-disjoint closed sum decomposing into closed
   disjoint sub-ranges.

## Main declarations

* `PaperLib.Submodule.IsOperatorRange`, `PaperLib.Submodule.isOperatorRange_def`,
  `PaperLib.Submodule.isOperatorRange_iff`.
* `PaperLib.Submodule.isOperatorRange_range`,
  `PaperLib.Submodule.isOperatorRange_range_of_clm`,
  `PaperLib.Submodule.isOperatorRange_iff_exists_isPositive`,
  `PaperLib.Submodule.IsOperatorRange.exists_isPositive`.
* `PaperLib.Submodule.IsOperatorRange.of_hasOrthogonalProjection`,
  `PaperLib.Submodule.IsOperatorRange.of_isClosed`,
  `PaperLib.Submodule.isOperatorRange_bot`,
  `PaperLib.Submodule.isOperatorRange_top`,
  `PaperLib.Submodule.isOperatorRange_orthogonal`,
  `PaperLib.Submodule.IsOperatorRange.map_continuousLinearEquiv`,
  `PaperLib.ContinuousLinearEquiv.isOperatorRange_map_iff`,
  `PaperLib.Submodule.IsOperatorRange.map_continuousLinearMap`,
  `PaperLib.Submodule.IsOperatorRange.comap_continuousLinearMap`.
* `PaperLib.Submodule.IsOperatorRange.sup`,
  `PaperLib.Submodule.IsOperatorRange.iSup_finset`,
  `PaperLib.Submodule.IsOperatorRange.iSup_of_finite`,
  `PaperLib.Submodule.IsOperatorRange.inf`,
  `PaperLib.Submodule.IsOperatorRange.iInf_finset`.
* `PaperLib.Submodule.IsOperatorRange.isClosed_of_isClosed_sup_disjoint`,
  `PaperLib.Submodule.IsOperatorRange.exists_closed_le_sup_eq_disjoint`.
* `PaperLib.Submodule.isOperatorRange_range_invSuccDiagLp`,
  `PaperLib.Submodule.exists_isOperatorRange_dense_not_isClosed_lp`,
  `PaperLib.Submodule.exists_dense_ne_top_not_isOperatorRange_of_not_finiteDimensional`,
  `PaperLib.Submodule.exists_dense_ne_top_not_isOperatorRange_lp`,
  `PaperLib.Submodule.exists_fw_closed_subspaces_euclidean_fin_three`.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace PaperLib.Submodule

/-! ### 1. Definition and Cross-Space Positive Characterization -/

section Definition

variable {𝕜 H : Type*} [Semiring 𝕜] [AddCommMonoid H] [Module 𝕜 H] [TopologicalSpace H]

/-- A submodule `M : Submodule 𝕜 H` is an **operator range** if it is the range of some bounded
linear endomorphism `T : H →L[𝕜] H`. -/
@[expose]
def IsOperatorRange (M : Submodule 𝕜 H) : Prop :=
  ∃ T : H →L[𝕜] H, LinearMap.range T.toLinearMap = M

/-- Definitional unfolding of `PaperLib.Submodule.IsOperatorRange`. -/
theorem isOperatorRange_def (M : Submodule 𝕜 H) :
    IsOperatorRange M = ∃ T : H →L[𝕜] H, LinearMap.range T.toLinearMap = M :=
  rfl

/-- A submodule is an operator range if and only if it equals `LinearMap.range T.toLinearMap` for
some bounded endomorphism `T : H →L[𝕜] H`. -/
@[grind =]
theorem isOperatorRange_iff {M : Submodule 𝕜 H} :
    IsOperatorRange M ↔ ∃ T : H →L[𝕜] H, LinearMap.range T.toLinearMap = M :=
  Iff.rfl

/-- The range of any bounded endomorphism `T : H →L[𝕜] H` is an operator range. -/
theorem isOperatorRange_range (T : H →L[𝕜] H) :
    IsOperatorRange (LinearMap.range T.toLinearMap) :=
  ⟨T, rfl⟩

/-- The zero submodule `⊥` is an operator range. -/
theorem isOperatorRange_bot : IsOperatorRange (⊥ : Submodule 𝕜 H) :=
  ⟨0, by simp⟩

/-- The whole space `⊤` is an operator range. -/
theorem isOperatorRange_top : IsOperatorRange (⊤ : Submodule 𝕜 H) :=
  ⟨ContinuousLinearMap.id 𝕜 H, by simp⟩

/-- Continuous linear equivalences preserve operator ranges. -/
theorem IsOperatorRange.map_continuousLinearEquiv {H' : Type*}
    [AddCommMonoid H'] [Module 𝕜 H'] [TopologicalSpace H']
    {M : Submodule 𝕜 H} (hM : IsOperatorRange M) (e : H ≃L[𝕜] H') :
    IsOperatorRange (M.map e.toLinearMap) := by
  rcases hM with ⟨T, rfl⟩
  refine ⟨e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap, ?_⟩
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨T (e.symm x), ⟨e.symm x, rfl⟩, hx⟩, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨e x, by simp⟩

end Definition

end PaperLib.Submodule

namespace PaperLib.ContinuousLinearEquiv

variable {𝕜 H H' : Type*} [Semiring 𝕜]
  [AddCommMonoid H] [Module 𝕜 H] [TopologicalSpace H]
  [AddCommMonoid H'] [Module 𝕜 H'] [TopologicalSpace H']

/-- Continuous linear equivalences preserve and reflect operator ranges. -/
theorem isOperatorRange_map_iff (e : H ≃L[𝕜] H') (M : Submodule 𝕜 H) :
    PaperLib.Submodule.IsOperatorRange (M.map e.toLinearMap) ↔
      PaperLib.Submodule.IsOperatorRange M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_continuousLinearEquiv e⟩
  have hback := h.map_continuousLinearEquiv e.symm
  have hcomp : (M.map e.toLinearMap).map e.symm.toLinearMap = M := by
    ext x
    simp
  rwa [hcomp] at hback

end PaperLib.ContinuousLinearEquiv

namespace PaperLib.Submodule

section PositiveAndCLM

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem exists_isPositive_range_eq_of_clm {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (T : K →L[𝕜] H) :
    ∃ A : H →L[𝕜] H,
      A.IsPositive ∧ LinearMap.range A.toLinearMap = LinearMap.range T.toLinearMap := by
  let A : H →L[𝕜] H := T.adjoint.modulus
  have hApos : A.IsPositive := ContinuousLinearMap.isPositive_modulus T.adjoint
  have hgram : A ∘L A.adjoint = T ∘L T.adjoint := by
    change T.adjoint.modulus ∘L T.adjoint.modulus.adjoint = T ∘L T.adjoint
    rw [ContinuousLinearMap.adjoint_modulus, ContinuousLinearMap.modulus_comp_modulus,
      ContinuousLinearMap.adjoint_adjoint]
  have hle₁ : LinearMap.range A.toLinearMap ≤ LinearMap.range T.toLinearMap := by
    have hloewner : A ∘L A.adjoint ≤ ((1 ^ 2 : ℝ) : 𝕜) • (T ∘L T.adjoint) := by
      simpa only [one_pow, RCLike.ofReal_one, one_smul] using le_of_eq hgram
    have hex : ∃ c : ℝ, 0 ≤ c ∧ A ∘L A.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (T ∘L T.adjoint) :=
      ⟨1, zero_le_one, hloewner⟩
    exact ((ContinuousLinearMap.douglas_range_tfae A T).out 4 1).mp hex
  have hle₂ : LinearMap.range T.toLinearMap ≤ LinearMap.range A.toLinearMap := by
    have hloewner : T ∘L T.adjoint ≤ ((1 ^ 2 : ℝ) : 𝕜) • (A ∘L A.adjoint) := by
      simpa only [one_pow, RCLike.ofReal_one, one_smul] using le_of_eq hgram.symm
    have hex : ∃ c : ℝ, 0 ≤ c ∧ T ∘L T.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (A ∘L A.adjoint) :=
      ⟨1, zero_le_one, hloewner⟩
    exact ((ContinuousLinearMap.douglas_range_tfae T A).out 4 1).mp hex
  exact ⟨A, hApos, le_antisymm hle₁ hle₂⟩

/-- The range of any bounded linear operator `T : K →L[𝕜] H` between complete inner product
spaces (in arbitrary universes) is an operator range in `H`. -/
theorem isOperatorRange_range_of_clm {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (T : K →L[𝕜] H) :
    IsOperatorRange (LinearMap.range T.toLinearMap) := by
  obtain ⟨A, -, hrange⟩ := exists_isPositive_range_eq_of_clm T
  exact ⟨A, hrange⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every submodule admitting an orthogonal projection is an operator range. -/
theorem IsOperatorRange.of_hasOrthogonalProjection {M : Submodule 𝕜 H}
    [M.HasOrthogonalProjection] : IsOperatorRange M :=
  ⟨M.starProjection, M.range_starProjection⟩

variable [CompleteSpace H]

/-- Every closed submodule of a complete inner product space is an operator range. -/
theorem IsOperatorRange.of_isClosed {M : Submodule 𝕜 H} (hM : IsClosed (M : Set H)) :
    IsOperatorRange M := by
  have : CompleteSpace M := hM.completeSpace_coe
  exact IsOperatorRange.of_hasOrthogonalProjection

/-- The orthogonal complement `Mᗮ` of any submodule `M` of a complete inner product space is an
operator range. -/
theorem isOperatorRange_orthogonal (M : Submodule 𝕜 H) : IsOperatorRange Mᗮ :=
  IsOperatorRange.of_isClosed M.isClosed_orthogonal

/-- A submodule of a complete inner product space is an operator range if and only if it is the
range of a positive bounded operator. -/
theorem isOperatorRange_iff_exists_isPositive (M : Submodule 𝕜 H) :
    IsOperatorRange M ↔ ∃ A : H →L[𝕜] H, A.IsPositive ∧ LinearMap.range A.toLinearMap = M := by
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun ⟨A, _, hA⟩ ↦ ⟨A, hA⟩⟩
  obtain ⟨A, hApos, hrange⟩ := exists_isPositive_range_eq_of_clm T
  exact ⟨A, hApos, hrange.trans hT⟩

/-- Every operator range in a complete inner product space is the range of a positive bounded
operator. -/
theorem IsOperatorRange.exists_isPositive {M : Submodule 𝕜 H} (hM : IsOperatorRange M) :
    ∃ A : H →L[𝕜] H, A.IsPositive ∧ LinearMap.range A.toLinearMap = M :=
  (isOperatorRange_iff_exists_isPositive M).mp hM

/-- The image of an operator range under any bounded linear map between complete inner product
spaces is an operator range. -/
theorem IsOperatorRange.map_continuousLinearMap {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']
    {M : Submodule 𝕜 H} (hM : IsOperatorRange M) (T : H →L[𝕜] H') :
    IsOperatorRange (M.map T.toLinearMap) := by
  rcases hM with ⟨A, rfl⟩
  rw [← LinearMap.range_comp]
  exact isOperatorRange_range_of_clm (T ∘L A)

/-- The preimage of an operator range under any bounded linear map between complete inner product
spaces is an operator range. -/
theorem IsOperatorRange.comap_continuousLinearMap {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']
    {M : Submodule 𝕜 H} (hM : IsOperatorRange M) (T : H' →L[𝕜] H) :
    IsOperatorRange (M.comap T.toLinearMap) := by
  rcases hM with ⟨A, rfl⟩
  let L : WithLp 2 (H' × H) →L[𝕜] H :=
    T ∘L WithLp.fstL 2 𝕜 H' H - A ∘L WithLp.sndL 2 𝕜 H' H
  have : CompleteSpace L.ker := L.isClosed_ker.completeSpace_coe
  let R : L.ker →L[𝕜] H' := (WithLp.fstL 2 𝕜 H' H).domRestrict L.ker
  have hrange :
      LinearMap.range R.toLinearMap = (LinearMap.range A.toLinearMap).comap T.toLinearMap := by
    ext x'
    simp only [LinearMap.mem_range, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      have hLp : T p.fst - A p.snd = 0 := hp
      exact ⟨p.snd, (sub_eq_zero.mp hLp).symm⟩
    · rintro ⟨x, hx⟩
      have hmem : WithLp.toLp 2 (x', x) ∈ L.ker := by
        change T x' - A x = 0
        rw [hx, sub_self]
      exact ⟨⟨WithLp.toLp 2 (x', x), hmem⟩, rfl⟩
  rw [← hrange]
  exact isOperatorRange_range_of_clm R

end PositiveAndCLM

/-! ### 2. Lattice Operations (Fillmore–Williams Theorem 2.2 and Corollary 2) -/

section Lattice

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Fillmore–Williams Theorem 2.2.** The sum `M₁ ⊔ M₂` of two operator ranges is an operator
range. -/
theorem IsOperatorRange.sup {M₁ M₂ : Submodule 𝕜 H}
    (h₁ : IsOperatorRange M₁) (h₂ : IsOperatorRange M₂) : IsOperatorRange (M₁ ⊔ M₂) := by
  rcases h₁ with ⟨A₁, rfl⟩
  rcases h₂ with ⟨A₂, rfl⟩
  let S : WithLp 2 (H × H) →L[𝕜] H :=
    A₁ ∘L WithLp.fstL 2 𝕜 H H + A₂ ∘L WithLp.sndL 2 𝕜 H H
  have hrange : LinearMap.range S.toLinearMap =
      LinearMap.range A₁.toLinearMap ⊔ LinearMap.range A₂.toLinearMap := by
    ext z
    simp only [LinearMap.mem_range, Submodule.mem_sup, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨A₁ p.fst, ⟨p.fst, rfl⟩, A₂ p.snd, ⟨p.snd, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 (x₁, x₂), rfl⟩
  rw [← hrange]
  exact isOperatorRange_range_of_clm S

/-- Any finite sum of operator ranges indexed by a `Finset` is an operator range. -/
theorem IsOperatorRange.iSup_finset {ι : Type*} (s : Finset ι) (M : ι → Submodule 𝕜 H)
    (hM : ∀ i ∈ s, IsOperatorRange (M i)) :
    IsOperatorRange (⨆ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, iSup_false, iSup_bot] using isOperatorRange_bot
  | insert a s ha ih =>
    rw [Finset.iSup_insert]
    exact (hM a (Finset.mem_insert_self a s)).sup
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

/-- Any finite supremum of operator ranges is an operator range. -/
theorem IsOperatorRange.iSup_of_finite {ι : Type*} [Finite ι] (M : ι → Submodule 𝕜 H)
    (hM : ∀ i, IsOperatorRange (M i)) :
    IsOperatorRange (⨆ i, M i) := by
  cases nonempty_fintype ι
  simpa using IsOperatorRange.iSup_finset Finset.univ M fun i _ ↦ hM i

/-- **Fillmore–Williams Corollary 2 (p. 260).** The intersection `M₁ ⊓ M₂` of two operator ranges
is an operator range. -/
theorem IsOperatorRange.inf {M₁ M₂ : Submodule 𝕜 H}
    (h₁ : IsOperatorRange M₁) (h₂ : IsOperatorRange M₂) : IsOperatorRange (M₁ ⊓ M₂) := by
  rcases h₁ with ⟨A₁, rfl⟩
  rcases h₂ with ⟨A₂, rfl⟩
  let L : WithLp 2 (H × H) →L[𝕜] H :=
    A₁ ∘L WithLp.fstL 2 𝕜 H H - A₂ ∘L WithLp.sndL 2 𝕜 H H
  have : CompleteSpace L.ker := L.isClosed_ker.completeSpace_coe
  let R : L.ker →L[𝕜] H := (A₁ ∘L WithLp.fstL 2 𝕜 H H).domRestrict L.ker
  have hrange : LinearMap.range R.toLinearMap =
      LinearMap.range A₁.toLinearMap ⊓ LinearMap.range A₂.toLinearMap := by
    ext z
    simp only [LinearMap.mem_range, Submodule.mem_inf, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      have hLp : A₁ p.fst - A₂ p.snd = 0 := hp
      exact ⟨⟨p.fst, rfl⟩, ⟨p.snd, (sub_eq_zero.mp hLp).symm⟩⟩
    · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      have hmem : WithLp.toLp 2 (x₁, x₂) ∈ L.ker := by
        change A₁ x₁ - A₂ x₂ = 0
        rw [hx₁, hx₂, sub_self]
      exact ⟨⟨WithLp.toLp 2 (x₁, x₂), hmem⟩, hx₁⟩
  rw [← hrange]
  exact isOperatorRange_range_of_clm R

/-- Any finite intersection of operator ranges indexed by a `Finset` is an operator range. -/
theorem IsOperatorRange.iInf_finset {ι : Type*} (s : Finset ι) (M : ι → Submodule 𝕜 H)
    (hM : ∀ i ∈ s, IsOperatorRange (M i)) :
    IsOperatorRange (⨅ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, iInf_false, iInf_top] using isOperatorRange_top
  | insert a s ha ih =>
    rw [Finset.iInf_insert]
    exact (hM a (Finset.mem_insert_self a s)).inf
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

end Lattice

/-! ### 3. Closed Sums: Fillmore–Williams Theorems 2.3 and 2.4 -/

section ClosedSums

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma apply_orthogonalProjectionOnto_ker_orthogonal (A : H →L[𝕜] H) (x : H) :
    A ((A.kerᗮ.orthogonalProjectionOnto x : A.kerᗮ) : H) = A x := by
  have horth : x - A.kerᗮ.starProjection x ∈ (A.kerᗮ)ᗮ :=
    A.kerᗮ.sub_starProjection_mem_orthogonal x
  rw [A.ker.orthogonal_orthogonal] at horth
  have hsub : A (x - A.kerᗮ.starProjection x) = 0 := horth
  rw [map_sub, sub_eq_zero] at hsub
  simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using hsub.symm

/-- **Fillmore–Williams Theorem 2.3.** If two operator ranges `M₁` and `M₂` are disjoint and
their sum `M₁ ⊔ M₂` is closed, then both `M₁` and `M₂` are closed. -/
theorem IsOperatorRange.isClosed_of_isClosed_sup_disjoint {M₁ M₂ : Submodule 𝕜 H}
    (h₁ : IsOperatorRange M₁) (h₂ : IsOperatorRange M₂) (hdisj : Disjoint M₁ M₂)
    (hclosed : IsClosed ((M₁ ⊔ M₂ : Submodule 𝕜 H) : Set H)) :
    IsClosed (M₁ : Set H) ∧ IsClosed (M₂ : Set H) := by
  rcases h₁ with ⟨A₁, hA₁⟩
  rcases h₂ with ⟨A₂, hA₂⟩
  let K₁ : Submodule 𝕜 H := A₁.kerᗮ
  let K₂ : Submodule 𝕜 H := A₂.kerᗮ
  have : CompleteSpace K₁ := A₁.ker.isClosed_orthogonal.completeSpace_coe
  have : CompleteSpace K₂ := A₂.ker.isClosed_orthogonal.completeSpace_coe
  let W : Submodule 𝕜 H := M₁ ⊔ M₂
  have : CompleteSpace W := hclosed.completeSpace_coe
  let S : WithLp 2 (K₁ × K₂) →L[𝕜] H :=
    A₁ ∘L K₁.subtypeL ∘L WithLp.fstL 2 𝕜 K₁ K₂ +
      A₂ ∘L K₂.subtypeL ∘L WithLp.sndL 2 𝕜 K₁ K₂
  have hSmem : ∀ p : WithLp 2 (K₁ × K₂), S p ∈ W := fun p ↦
    W.add_mem
      (Submodule.mem_sup_left (hA₁ ▸ LinearMap.mem_range_self A₁.toLinearMap (p.fst : H)))
      (Submodule.mem_sup_right (hA₂ ▸ LinearMap.mem_range_self A₂.toLinearMap (p.snd : H)))
  let Φ : WithLp 2 (K₁ × K₂) →L[𝕜] W := S.codRestrict W hSmem
  have hker : Φ.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    have hSp : A₁ (p.fst : H) + A₂ (p.snd : H) = 0 := congrArg Subtype.val hp
    have hmem₁ : A₁ (p.fst : H) ∈ M₁ := hA₁ ▸ LinearMap.mem_range_self A₁.toLinearMap (p.fst : H)
    have hmem₂ : A₁ (p.fst : H) ∈ M₂ := by
      have heq : A₁ (p.fst : H) = A₂ (-(p.snd : H)) := by
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_left hSp
      rw [heq]
      exact hA₂ ▸ LinearMap.mem_range_self A₂.toLinearMap (-(p.snd : H))
    have hzero₁ : A₁ (p.fst : H) = 0 := by
      have hm : A₁ (p.fst : H) ∈ M₁ ⊓ M₂ := ⟨hmem₁, hmem₂⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at hm
    have hzero₂ : A₂ (p.snd : H) = 0 := by
      rw [hzero₁, zero_add] at hSp
      exact hSp
    have hp₁ : p.fst = 0 := by
      ext
      have hk : (p.fst : H) ∈ A₁.ker ⊓ A₁.kerᗮ := ⟨hzero₁, p.fst.2⟩
      rwa [A₁.ker.orthogonal_disjoint.eq_bot, Submodule.mem_bot] at hk
    have hp₂ : p.snd = 0 := by
      ext
      have hk : (p.snd : H) ∈ A₂.ker ⊓ A₂.kerᗮ := ⟨hzero₂, p.snd.2⟩
      rwa [A₂.ker.orthogonal_disjoint.eq_bot, Submodule.mem_bot] at hk
    exact WithLp.ofLp_injective 2 (Prod.ext hp₁ hp₂)
  have hrange : Φ.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨w, hw⟩
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨x₁, rfl⟩ := hA₁ ▸ hm₁
    obtain ⟨x₂, rfl⟩ := hA₂ ▸ hm₂
    let u₁ : K₁ := K₁.orthogonalProjectionOnto x₁
    let u₂ : K₂ := K₂.orthogonalProjectionOnto x₂
    have hu₁ : A₁ (u₁ : H) = A₁ x₁ := apply_orthogonalProjectionOnto_ker_orthogonal A₁ x₁
    have hu₂ : A₂ (u₂ : H) = A₂ x₂ := apply_orthogonalProjectionOnto_ker_orthogonal A₂ x₂
    refine ⟨WithLp.toLp 2 (u₁, u₂), Subtype.ext ?_⟩
    change A₁ (u₁ : H) + A₂ (u₂ : H) = A₁ x₁ + A₂ x₂
    rw [hu₁, hu₂]
  let e : WithLp 2 (K₁ × K₂) ≃L[𝕜] W := ContinuousLinearEquiv.ofBijective Φ hker hrange
  have hemb : Topology.IsClosedEmbedding (Subtype.val ∘ e) :=
    (Topology.IsClosedEmbedding.subtypeVal hclosed).comp e.toHomeomorph.isClosedEmbedding
  have himg₁ : (Subtype.val ∘ e) ''
      ((WithLp.sndL 2 𝕜 K₁ K₂).ker : Set (WithLp 2 (K₁ × K₂))) = (M₁ : Set H) := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Function.comp_apply]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp0 : p.snd = 0 := hp
      change A₁ (p.fst : H) + A₂ (p.snd : H) ∈ M₁
      rw [hp0, Submodule.coe_zero, map_zero, add_zero]
      exact hA₁ ▸ LinearMap.mem_range_self A₁.toLinearMap (p.fst : H)
    · intro hz
      obtain ⟨x₁, rfl⟩ := hA₁ ▸ hz
      let u₁ : K₁ := K₁.orthogonalProjectionOnto x₁
      have hu₁ : A₁ (u₁ : H) = A₁ x₁ := apply_orthogonalProjectionOnto_ker_orthogonal A₁ x₁
      refine ⟨WithLp.toLp 2 (u₁, 0), rfl, ?_⟩
      change A₁ (u₁ : H) + A₂ ((0 : K₂) : H) = A₁ x₁
      rw [hu₁, Submodule.coe_zero, map_zero, add_zero]
  have himg₂ : (Subtype.val ∘ e) ''
      ((WithLp.fstL 2 𝕜 K₁ K₂).ker : Set (WithLp 2 (K₁ × K₂))) = (M₂ : Set H) := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Function.comp_apply]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp0 : p.fst = 0 := hp
      change A₁ (p.fst : H) + A₂ (p.snd : H) ∈ M₂
      rw [hp0, Submodule.coe_zero, map_zero, zero_add]
      exact hA₂ ▸ LinearMap.mem_range_self A₂.toLinearMap (p.snd : H)
    · intro hz
      obtain ⟨x₂, rfl⟩ := hA₂ ▸ hz
      let u₂ : K₂ := K₂.orthogonalProjectionOnto x₂
      have hu₂ : A₂ (u₂ : H) = A₂ x₂ := apply_orthogonalProjectionOnto_ker_orthogonal A₂ x₂
      refine ⟨WithLp.toLp 2 (0, u₂), rfl, ?_⟩
      change A₁ ((0 : K₁) : H) + A₂ (u₂ : H) = A₂ x₂
      rw [Submodule.coe_zero, map_zero, zero_add, hu₂]
  exact ⟨himg₁ ▸ hemb.isClosed_iff_image_isClosed.mp (WithLp.sndL 2 𝕜 K₁ K₂).isClosed_ker,
    himg₂ ▸ hemb.isClosed_iff_image_isClosed.mp (WithLp.fstL 2 𝕜 K₁ K₂).isClosed_ker⟩

section SpectralCutoff

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

/-- Continuous piecewise-linear monotone ramp `φ_n` approximating `1_{(1/2, ∞)}`, supported in
`[1/2 + 1/(n+2), ∞)` and equal to `1` on `[1/2 + 1/(n+1), ∞)`, so `φ_n * φ_m = φ_n` for
`m ≥ n + 1`. -/
private def spectralRamp (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (((n + 1 : ℝ) * (n + 2 : ℝ)) * (t - (1 / 2 + 1 / (n + 2 : ℝ)))))

private theorem continuous_spectralRamp (n : ℕ) : Continuous (spectralRamp n) := by
  unfold spectralRamp
  fun_prop

private theorem spectralRamp_nonneg (n : ℕ) (t : ℝ) : 0 ≤ spectralRamp n t :=
  le_max_left _ _

private theorem spectralRamp_le_one (n : ℕ) (t : ℝ) : spectralRamp n t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem spectralRamp_eq_zero_of_le {n : ℕ} {t : ℝ}
    (ht : t ≤ 1 / 2 + 1 / (n + 2 : ℝ)) : spectralRamp n t = 0 := by
  unfold spectralRamp
  have hprod : ((n + 1 : ℝ) * (n + 2 : ℝ)) * (t - (1 / 2 + 1 / (n + 2 : ℝ))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)
  exact max_eq_left ((min_le_right _ _).trans hprod)

private theorem spectralRamp_eq_one_of_le {n : ℕ} {t : ℝ}
    (ht : 1 / 2 + 1 / (n + 1 : ℝ) ≤ t) : spectralRamp n t = 1 := by
  unfold spectralRamp
  have hgap : (1 : ℝ) / (n + 1 : ℝ) - 1 / (n + 2 : ℝ) = 1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
    field_simp
    ring
  have hsub : 1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) ≤ t - (1 / 2 + 1 / (n + 2 : ℝ)) := by
    linarith
  have hprod : 1 ≤ ((n + 1 : ℝ) * (n + 2 : ℝ)) * (t - (1 / 2 + 1 / (n + 2 : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (n + 1 : ℝ) * (n + 2 : ℝ))
    have hcancel : ((n + 1 : ℝ) * (n + 2 : ℝ)) * (1 / ((n + 1 : ℝ) * (n + 2 : ℝ))) = 1 := by
      field_simp
    linarith
  rw [min_eq_left hprod, max_eq_right zero_le_one]

private theorem monotone_spectralRamp (t : ℝ) : Monotone (fun n ↦ spectralRamp n t) := by
  intro m n hmn
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · dsimp only
    by_cases ht : t ≤ 1 / 2 + 1 / (m + 2 : ℝ)
    · rw [spectralRamp_eq_zero_of_le ht]
      exact spectralRamp_nonneg n t
    · push Not at ht
      have hn1 : (m + 2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n + 1)
      have hinv : 1 / (n + 1 : ℝ) ≤ 1 / (m + 2 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hn1
      rw [spectralRamp_eq_one_of_le (n := n) (by linarith)]
      exact spectralRamp_le_one m t

private theorem spectralRamp_mul_eq_left {m n : ℕ} (hmn : m < n) (t : ℝ) :
    spectralRamp m t * spectralRamp n t = spectralRamp m t := by
  by_cases ht : t ≤ 1 / 2 + 1 / (m + 2 : ℝ)
  · rw [spectralRamp_eq_zero_of_le ht, zero_mul]
  · push Not at ht
    have hn1 : (m + 2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n + 1)
    have hinv : 1 / (n + 1 : ℝ) ≤ 1 / (m + 2 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hn1
    rw [spectralRamp_eq_one_of_le (n := n) (by linarith), mul_one]

private theorem spectralRamp_half_le (n : ℕ) (t : ℝ) :
    (1 / 2 : ℝ) * spectralRamp n t ≤ t * spectralRamp n t := by
  by_cases ht : t ≤ 1 / 2
  · have ht' : t ≤ 1 / 2 + 1 / (n + 2 : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (n + 2 : ℝ) := by positivity
      linarith
    rw [spectralRamp_eq_zero_of_le ht', mul_zero, mul_zero]
  · push Not at ht
    exact mul_le_mul_of_nonneg_right ht.le (spectralRamp_nonneg n t)

private theorem spectralRamp_compl_half_le (n : ℕ) (t : ℝ) :
    (1 / 2 - 1 / (n + 1 : ℝ)) * (1 - spectralRamp n t) ≤ (1 - t) * (1 - spectralRamp n t) := by
  by_cases ht : 1 / 2 + 1 / (n + 1 : ℝ) ≤ t
  · rw [spectralRamp_eq_one_of_le ht, sub_self, mul_zero, mul_zero]
  · push Not at ht
    have hnonneg : 0 ≤ 1 - spectralRamp n t := sub_nonneg.mpr (spectralRamp_le_one n t)
    exact mul_le_mul_of_nonneg_right (by linarith) hnonneg

private lemma realAlgebra_smul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (c : ℝ) (T : E →L[𝕜] E) (y : E) : (c • T) y = (c : 𝕜) • T y := by
  rw [← IsScalarTower.algebraMap_smul 𝕜 c T, RCLike.algebraMap_eq_ofReal]
  rfl

private theorem exists_isStarProjection_comm_half_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {P : E →L[𝕜] E} (hP : IsSelfAdjoint P) :
    ∃ Q : E →L[𝕜] E, IsStarProjection Q ∧ Q ∘L P = P ∘L Q ∧
      (∀ x : E, (1 / 2 : ℝ) * ‖Q x‖ ^ 2 ≤ RCLike.re ⟪P (Q x), Q x⟫_𝕜) ∧
      (∀ x : E, (1 / 2 : ℝ) * ‖(1 - Q) x‖ ^ 2 ≤ RCLike.re ⟪(1 - P) ((1 - Q) x), (1 - Q) x⟫_𝕜) := by
  let S : ℕ → E →L[𝕜] E := fun n ↦ cfc (spectralRamp n) P
  have hS_mono : Monotone S := fun m n hmn ↦
    cfc_mono (a := P) (fun t _ ↦ monotone_spectralRamp t hmn)
      (continuous_spectralRamp m).continuousOn (continuous_spectralRamp n).continuousOn
  have hS_le : ∀ n, S n ≤ 1 := fun n ↦
    cfc_le_one (spectralRamp n) P fun t _ ↦ spectralRamp_le_one n t
  obtain ⟨Q, hQsa, hQlim, -, -⟩ :=
    ContinuousLinearMap.exists_sotLimit_of_monotone_bddAbove (IsSelfAdjoint.one _) hS_mono hS_le
  have hS_mul : ∀ {m n : ℕ}, m < n → S m ∘L S n = S m := fun {m n} hmn ↦ by
    change cfc (spectralRamp m) P * cfc (spectralRamp n) P = cfc (spectralRamp m) P
    rw [← cfc_mul (spectralRamp m) (spectralRamp n) P
      (continuous_spectralRamp m).continuousOn (continuous_spectralRamp n).continuousOn]
    exact cfc_congr fun t _ ↦ spectralRamp_mul_eq_left hmn t
  have hSQ : ∀ m : ℕ, S m ∘L Q = S m := fun m ↦ by
    ext x
    have hlim₁ : Tendsto (fun n ↦ S m (S n x)) atTop (𝓝 (S m (Q x))) :=
      (S m).continuous.tendsto _ |>.comp (hQlim x)
    have hlim₂ : Tendsto (fun n ↦ S m (S n x)) atTop (𝓝 (S m x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop m] with n hn
      exact (DFunLike.congr_fun (hS_mul hn) x).symm
    exact tendsto_nhds_unique hlim₁ hlim₂
  have hQQ : Q ∘L Q = Q := by
    ext x
    have hlim₁ : Tendsto (fun m ↦ S m (Q x)) atTop (𝓝 (Q (Q x))) := hQlim (Q x)
    have hlim₂ : Tendsto (fun m ↦ S m (Q x)) atTop (𝓝 (Q x)) :=
      (hQlim x).congr fun m ↦ (DFunLike.congr_fun (hSQ m) x).symm
    exact tendsto_nhds_unique hlim₁ hlim₂
  have hQstar : IsStarProjection Q := by
    rw [isStarProjection_iff']
    exact ⟨hQQ, hQsa.star_eq⟩
  have hcomm : Q ∘L P = P ∘L Q := by
    have hScomm : ∀ n, S n ∘L P = P ∘L S n := fun n ↦ by
      change cfc (spectralRamp n) P * P = P * cfc (spectralRamp n) P
      conv_lhs => rhs; rw [← cfc_id ℝ P]
      conv_rhs => lhs; rw [← cfc_id ℝ P]
      rw [← cfc_mul (spectralRamp n) id P (continuous_spectralRamp n).continuousOn continuousOn_id,
        ← cfc_mul id (spectralRamp n) P continuousOn_id (continuous_spectralRamp n).continuousOn]
      exact cfc_congr fun t _ ↦ mul_comm _ _
    ext x
    have hlim₁ : Tendsto (fun n ↦ S n (P x)) atTop (𝓝 (Q (P x))) := hQlim (P x)
    have hlim₂ : Tendsto (fun n ↦ S n (P x)) atTop (𝓝 (P (Q x))) :=
      (P.continuous.tendsto _ |>.comp (hQlim x)).congr fun n ↦
        (DFunLike.congr_fun (hScomm n) x).symm
    exact tendsto_nhds_unique hlim₁ hlim₂
  have hre_le : ∀ {A B : E →L[𝕜] E}, A ≤ B → ∀ y : E,
      RCLike.re ⟪A y, y⟫_𝕜 ≤ RCLike.re ⟪B y, y⟫_𝕜 := fun {A B} hAB y ↦ by
    have hpos : 0 ≤ RCLike.re ⟪(B - A) y, y⟫_𝕜 :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hAB)).re_inner_nonneg_left y
    simp only [sub_apply, inner_sub_left, map_sub, sub_nonneg] at hpos
    exact hpos
  have hlow₁ : ∀ x : E, (1 / 2 : ℝ) * ‖Q x‖ ^ 2 ≤ RCLike.re ⟪P (Q x), Q x⟫_𝕜 := by
    intro x
    have hineq : ∀ n : ℕ, (1 / 2 : ℝ) • S n ≤ P ∘L S n := fun n ↦ by
      have hle := cfc_mono (a := P) (fun t _ ↦ spectralRamp_half_le n t)
        (continuous_const.mul (continuous_spectralRamp n)).continuousOn
        (continuous_id.mul (continuous_spectralRamp n)).continuousOn
      rw [cfc_const_mul (1 / 2 : ℝ) (spectralRamp n) P (continuous_spectralRamp n).continuousOn,
        cfc_mul (fun t : ℝ ↦ t) (spectralRamp n) P continuousOn_id
          (continuous_spectralRamp n).continuousOn,
        cfc_id' ℝ P] at hle
      exact hle
    have hpt : ∀ n : ℕ,
        (1 / 2 : ℝ) * RCLike.re ⟪S n (Q x), Q x⟫_𝕜 ≤ RCLike.re ⟪P (S n (Q x)), Q x⟫_𝕜 := fun n ↦ by
      have h := hre_le (hineq n) (Q x)
      simpa only [realAlgebra_smul_apply, ContinuousLinearMap.comp_apply,
        inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul] using h
    have hlimL : Tendsto (fun n ↦ (1 / 2 : ℝ) * RCLike.re ⟪S n (Q x), Q x⟫_𝕜) atTop
        (𝓝 ((1 / 2 : ℝ) * RCLike.re ⟪Q (Q x), Q x⟫_𝕜)) :=
      tendsto_const_nhds.mul
        ((RCLike.reCLM.continuous.tendsto _).comp ((hQlim (Q x)).inner tendsto_const_nhds))
    have hlimR : Tendsto (fun n ↦ RCLike.re ⟪P (S n (Q x)), Q x⟫_𝕜) atTop
        (𝓝 (RCLike.re ⟪P (Q (Q x)), Q x⟫_𝕜)) :=
      (RCLike.reCLM.continuous.tendsto _).comp
        (((P.continuous.tendsto _).comp (hQlim (Q x))).inner tendsto_const_nhds)
    have hlim := le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hpt)
    have hQQx : Q (Q x) = Q x := DFunLike.congr_fun hQQ x
    rw [hQQx] at hlim
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
    exact hlim
  have hlow₂ : ∀ x : E,
      (1 / 2 : ℝ) * ‖(1 - Q) x‖ ^ 2 ≤ RCLike.re ⟪(1 - P) ((1 - Q) x), (1 - Q) x⟫_𝕜 := by
    intro x
    have hineq : ∀ n : ℕ, (1 / 2 - 1 / (n + 1 : ℝ)) • (1 - S n) ≤ (1 - P) ∘L (1 - S n) := by
      intro n
      have hle := cfc_mono (a := P) (fun t _ ↦ spectralRamp_compl_half_le n t)
        (continuous_const.mul (continuous_const.sub (continuous_spectralRamp n))).continuousOn
        ((continuous_const.sub continuous_id).mul
          (continuous_const.sub (continuous_spectralRamp n))).continuousOn
      have hsub : cfc (fun t : ℝ ↦ 1 - spectralRamp n t) P = 1 - S n := by
        rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (spectralRamp n) P continuousOn_const
          (continuous_spectralRamp n).continuousOn, cfc_const_one ℝ P]
      have hsubP : cfc (fun t : ℝ ↦ 1 - t) P = 1 - P := by
        rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) P continuousOn_const continuousOn_id,
          cfc_const_one ℝ P, cfc_id' ℝ P]
      rw [cfc_const_mul (1 / 2 - 1 / (n + 1 : ℝ)) (fun t ↦ 1 - spectralRamp n t) P
          (continuous_const.sub (continuous_spectralRamp n)).continuousOn,
        cfc_mul (fun t : ℝ ↦ 1 - t) (fun t ↦ 1 - spectralRamp n t) P
          (continuous_const.sub continuous_id).continuousOn
          (continuous_const.sub (continuous_spectralRamp n)).continuousOn,
        hsub, hsubP] at hle
      exact hle
    have hpt : ∀ n : ℕ,
        (1 / 2 - 1 / (n + 1 : ℝ)) * RCLike.re ⟪(1 - S n) ((1 - Q) x), (1 - Q) x⟫_𝕜 ≤
          RCLike.re ⟪(1 - P) ((1 - S n) ((1 - Q) x)), (1 - Q) x⟫_𝕜 := fun n ↦ by
      have h := hre_le (hineq n) ((1 - Q) x)
      simpa only [realAlgebra_smul_apply, ContinuousLinearMap.comp_apply,
        inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul] using h
    have hlimS : Tendsto (fun n ↦ (1 - S n) ((1 - Q) x)) atTop (𝓝 ((1 - Q) ((1 - Q) x))) := by
      simpa only [sub_apply, one_apply_eq_self] using
        tendsto_const_nhds.sub (hQlim ((1 - Q) x))
    have hlimc : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (n + 1 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hlimL : Tendsto (fun n : ℕ ↦
        (1 / 2 - 1 / (n + 1 : ℝ)) * RCLike.re ⟪(1 - S n) ((1 - Q) x), (1 - Q) x⟫_𝕜) atTop
        (𝓝 ((1 / 2 : ℝ) * RCLike.re ⟪(1 - Q) ((1 - Q) x), (1 - Q) x⟫_𝕜)) :=
      hlimc.mul ((RCLike.reCLM.continuous.tendsto _).comp (hlimS.inner tendsto_const_nhds))
    have hlimR : Tendsto (fun n ↦
        RCLike.re ⟪(1 - P) ((1 - S n) ((1 - Q) x)), (1 - Q) x⟫_𝕜) atTop
        (𝓝 (RCLike.re ⟪(1 - P) ((1 - Q) ((1 - Q) x)), (1 - Q) x⟫_𝕜)) :=
      (RCLike.reCLM.continuous.tendsto _).comp
        ((((1 - P).continuous.tendsto _).comp hlimS).inner tendsto_const_nhds)
    have hlim := le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hpt)
    have h1Q : (1 - Q) ((1 - Q) x) = (1 - Q) x := by
      have hQQx : Q (Q x) = Q x := DFunLike.congr_fun hQQ x
      calc (1 - Q) ((1 - Q) x) = (x - Q x) - Q (x - Q x) := rfl
        _ = (x - Q x) - (Q x - Q (Q x)) := by rw [map_sub]
        _ = x - Q x := by rw [hQQx]; abel
        _ = (1 - Q) x := rfl
    rw [h1Q] at hlim
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
    exact hlim
  exact ⟨Q, hQstar, hcomm, hlow₁, hlow₂⟩

end SpectralCutoff

/-- **Fillmore–Williams Theorem 2.4.** If two operator ranges `M₁` and `M₂` have a closed sum
`M₁ ⊔ M₂`, then there exist closed disjoint subspaces `N₁ ≤ M₁` and `N₂ ≤ M₂` with
`N₁ ⊔ N₂ = M₁ ⊔ M₂`. -/
theorem IsOperatorRange.exists_closed_le_sup_eq_disjoint {M₁ M₂ : Submodule 𝕜 H}
    (h₁ : IsOperatorRange M₁) (h₂ : IsOperatorRange M₂)
    (hclosed : IsClosed ((M₁ ⊔ M₂ : Submodule 𝕜 H) : Set H)) :
    ∃ N₁ N₂ : Submodule 𝕜 H,
      IsClosed (N₁ : Set H) ∧ IsClosed (N₂ : Set H) ∧
      N₁ ≤ M₁ ∧ N₂ ≤ M₂ ∧ Disjoint N₁ N₂ ∧ N₁ ⊔ N₂ = M₁ ⊔ M₂ := by
  rcases h₁ with ⟨A₁, hA₁⟩
  rcases h₂ with ⟨A₂, hA₂⟩
  let W : Submodule 𝕜 H := M₁ ⊔ M₂
  have : CompleteSpace W := hclosed.completeSpace_coe
  let T₁ : H →L[𝕜] W := A₁.codRestrict W fun x ↦
    Submodule.mem_sup_left (hA₁ ▸ LinearMap.mem_range_self A₁.toLinearMap x)
  let T₂ : H →L[𝕜] W := A₂.codRestrict W fun x ↦
    Submodule.mem_sup_right (hA₂ ▸ LinearMap.mem_range_self A₂.toLinearMap x)
  let G₁ : W →L[𝕜] W := T₁ ∘L T₁.adjoint
  let G₂ : W →L[𝕜] W := T₂ ∘L T₂.adjoint
  let G : W →L[𝕜] W := G₁ + G₂
  let B : W →L[𝕜] W := G.posSqrt
  have hGpos : 0 ≤ G := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.isPositive_self_comp_adjoint T₁).add
      (ContinuousLinearMap.isPositive_self_comp_adjoint T₂))
  have hBsa : IsSelfAdjoint B := ContinuousLinearMap.isSelfAdjoint_posSqrt G
  have hBB : B ∘L B = G := ContinuousLinearMap.posSqrt_comp_posSqrt hGpos
  have hBrange : B.range = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨m₁, hm₁, m₂, hm₂, hsum⟩ := Submodule.mem_sup.mp w.2
    obtain ⟨x₁, rfl⟩ := hA₁ ▸ hm₁
    obtain ⟨x₂, rfl⟩ := hA₂ ▸ hm₂
    have hw : w = T₁ x₁ + T₂ x₂ := by
      ext1
      change (w : H) = A₁ x₁ + A₂ x₂
      exact hsum.symm
    have hG₁_le : T₁ ∘L T₁.adjoint ≤ ((1 ^ 2 : ℝ) : 𝕜) • (B ∘L B.adjoint) := by
      rw [ContinuousLinearMap.adjoint_posSqrt, hBB, one_pow, RCLike.ofReal_one, one_smul]
      exact ContinuousLinearMap.le_def.mpr
        (by simpa [G, G₁, G₂] using ContinuousLinearMap.isPositive_self_comp_adjoint T₂)
    have hG₂_le : T₂ ∘L T₂.adjoint ≤ ((1 ^ 2 : ℝ) : 𝕜) • (B ∘L B.adjoint) := by
      rw [ContinuousLinearMap.adjoint_posSqrt, hBB, one_pow, RCLike.ofReal_one, one_smul]
      exact ContinuousLinearMap.le_def.mpr
        (by simpa [G, G₁, G₂] using ContinuousLinearMap.isPositive_self_comp_adjoint T₁)
    have hex₁ : ∃ c : ℝ, 0 ≤ c ∧ T₁ ∘L T₁.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (B ∘L B.adjoint) :=
      ⟨1, zero_le_one, hG₁_le⟩
    have hex₂ : ∃ c : ℝ, 0 ≤ c ∧ T₂ ∘L T₂.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (B ∘L B.adjoint) :=
      ⟨1, zero_le_one, hG₂_le⟩
    have hr₁ : T₁.range ≤ B.range :=
      ((ContinuousLinearMap.douglas_range_tfae T₁ B).out 4 1).mp hex₁
    have hr₂ : T₂.range ≤ B.range :=
      ((ContinuousLinearMap.douglas_range_tfae T₂ B).out 4 1).mp hex₂
    rw [hw]
    exact B.range.add_mem (hr₁ (LinearMap.mem_range_self T₁.toLinearMap x₁))
      (hr₂ (LinearMap.mem_range_self T₂.toLinearMap x₂))
  have hBker : B.ker = ⊥ := by
    rw [← hBsa.adjoint_eq, ← ContinuousLinearMap.orthogonal_range, hBrange,
      Submodule.top_orthogonal_eq_bot]
  let B_equiv : W ≃L[𝕜] W := ContinuousLinearEquiv.ofBijective B hBker hBrange
  let Binv : W →L[𝕜] W := B_equiv.symm
  have hBBinv : B ∘L Binv = 1 := ContinuousLinearMap.ext fun w ↦ B_equiv.apply_symm_apply w
  have hBinvB : Binv ∘L B = 1 := ContinuousLinearMap.ext fun w ↦ B_equiv.symm_apply_apply w
  have hBinv_sa : IsSelfAdjoint Binv := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    have h1 : B ∘L Binv.adjoint = 1 := by
      calc B ∘L Binv.adjoint = B.adjoint ∘L Binv.adjoint := by rw [hBsa.adjoint_eq]
        _ = (Binv ∘L B).adjoint := (ContinuousLinearMap.adjoint_comp Binv B).symm
        _ = 1 := by rw [hBinvB, ContinuousLinearMap.adjoint_one]
    calc Binv.adjoint = (Binv ∘L B) ∘L Binv.adjoint := by
          rw [hBinvB, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = Binv ∘L (B ∘L Binv.adjoint) := ContinuousLinearMap.comp_assoc _ _ _
      _ = Binv := by rw [h1, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  let P₁ : W →L[𝕜] W := Binv ∘L G₁ ∘L Binv
  let P₂ : W →L[𝕜] W := Binv ∘L G₂ ∘L Binv
  have hP₁_pos : P₁.IsPositive := by
    have h : P₁ = Binv ∘L G₁ ∘L Binv.adjoint := by rw [hBinv_sa.adjoint_eq]
    rw [h]
    exact (ContinuousLinearMap.isPositive_self_comp_adjoint T₁).conj_adjoint Binv
  have hP₁_add_P₂ : P₁ + P₂ = 1 := by
    calc P₁ + P₂ = Binv ∘L (G₁ + G₂) ∘L Binv := by
          ext1 w; simp [P₁, P₂]
      _ = Binv ∘L (B ∘L B) ∘L Binv := by rw [hBB]
      _ = (Binv ∘L B) ∘L (B ∘L Binv) := by simp only [ContinuousLinearMap.comp_assoc]
      _ = 1 := by rw [hBinvB, hBBinv, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  have hP₂_eq : 1 - P₁ = P₂ := sub_eq_of_eq_add' hP₁_add_P₂.symm
  obtain ⟨Q, hQstar, hQcomm, hlow₁, hlow₂⟩ :=
    exists_isStarProjection_comm_half_le hP₁_pos.isSelfAdjoint
  have hQ₁_inv : ∀ w ∈ Q.range, P₁ w ∈ Q.range := by
    rintro _ ⟨u, rfl⟩
    refine ⟨P₁ u, ?_⟩
    change Q (P₁ u) = P₁ (Q u)
    exact DFunLike.congr_fun hQcomm u
  have hQ₂_inv : ∀ w ∈ (1 - Q).range, P₂ w ∈ (1 - Q).range := by
    rintro _ ⟨u, rfl⟩
    refine ⟨P₂ u, ?_⟩
    rw [← hP₂_eq]
    change (1 - Q) ((1 - P₁) u) = (1 - P₁) ((1 - Q) u)
    have hcomm : Q (P₁ u) = P₁ (Q u) := DFunLike.congr_fun hQcomm u
    simp only [sub_apply, one_apply_eq_self, map_sub]
    rw [hcomm]
    abel
  have hQ_idem : IsIdempotentElem Q := hQstar.isIdempotentElem
  have hQQ_apply : ∀ y : W, Q (Q y) = Q y := fun y ↦ DFunLike.congr_fun hQ_idem y
  have hQ₁_idem : IsIdempotentElem (1 - Q) := by
    change (1 - Q) * (1 - Q) = 1 - Q
    ext1 y
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
      one_apply_eq_self, map_sub, hQQ_apply y]
    abel
  have hQ_closed : IsClosed (Q.range : Set W) :=
    ContinuousLinearMap.IsIdempotentElem.isClosed_range hQ_idem
  have hQ₁_closed : IsClosed ((1 - Q).range : Set W) :=
    ContinuousLinearMap.IsIdempotentElem.isClosed_range hQ₁_idem
  have : CompleteSpace Q.range := hQ_closed.completeSpace_coe
  have : CompleteSpace (1 - Q).range := hQ₁_closed.completeSpace_coe
  let R₁ : Q.range →L[𝕜] Q.range := P₁.restrict hQ₁_inv
  let R₂ : (1 - Q).range →L[𝕜] (1 - Q).range := P₂.restrict hQ₂_inv
  have hR₁_unit : IsUnit R₁ :=
    ContinuousLinearMap.isUnit_of_coercive R₁ (c := 1 / 2) (by norm_num) fun y ↦ by
      obtain ⟨z, hz⟩ := y.2
      have hy : Q (y : W) = y := by
        rw [← hz]
        exact hQQ_apply z
      simpa only [R₁, Submodule.norm_coe, Submodule.coe_inner,
        ContinuousLinearMap.coe_restrict_apply, hy] using hlow₁ (y : W)
  have hR₂_unit : IsUnit R₂ :=
    ContinuousLinearMap.isUnit_of_coercive R₂ (c := 1 / 2) (by norm_num) fun y ↦ by
      obtain ⟨z, hz⟩ := y.2
      have hy : (1 - Q) (y : W) = y := by
        rw [← hz]
        exact DFunLike.congr_fun hQ₁_idem z
      have h := hlow₂ (y : W)
      rw [hy, hP₂_eq] at h
      simpa only [R₂, Submodule.norm_coe, Submodule.coe_inner,
        ContinuousLinearMap.coe_restrict_apply] using h
  have hR₁_surj : Function.Surjective R₁ := (ContinuousLinearMap.isUnit_iff_bijective.mp hR₁_unit).2
  have hR₂_surj : Function.Surjective R₂ := (ContinuousLinearMap.isUnit_iff_bijective.mp hR₂_unit).2
  let N₁ : Submodule 𝕜 H := (Q.range.map B_equiv.toLinearMap).map W.subtype
  let N₂ : Submodule 𝕜 H := ((1 - Q).range.map B_equiv.toLinearMap).map W.subtype
  have hemb : Topology.IsClosedEmbedding (W.subtypeL ∘L (B_equiv : W →L[𝕜] W)) :=
    (Topology.IsClosedEmbedding.subtypeVal hclosed).comp B_equiv.toHomeomorph.isClosedEmbedding
  have hN₁_closed : IsClosed (N₁ : Set H) := by
    have heq : (N₁ : Set H) = (W.subtypeL ∘L (B_equiv : W →L[𝕜] W)) '' (Q.range : Set W) := by
      ext z
      simp only [N₁, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        Set.mem_image, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      constructor
      · rintro ⟨_, ⟨u, ⟨x, rfl⟩, rfl⟩, rfl⟩
        exact ⟨Q x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨u, ⟨x, rfl⟩, rfl⟩
        exact ⟨B_equiv (Q x), ⟨Q x, ⟨x, rfl⟩, rfl⟩, rfl⟩
    exact heq ▸ hemb.isClosed_iff_image_isClosed.mp hQ_closed
  have hN₂_closed : IsClosed (N₂ : Set H) := by
    have heq : (N₂ : Set H) =
        (W.subtypeL ∘L (B_equiv : W →L[𝕜] W)) '' ((1 - Q).range : Set W) := by
      ext z
      simp only [N₂, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        Set.mem_image, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      constructor
      · rintro ⟨_, ⟨u, ⟨x, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(1 - Q) x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨u, ⟨x, rfl⟩, rfl⟩
        exact ⟨B_equiv ((1 - Q) x), ⟨(1 - Q) x, ⟨x, rfl⟩, rfl⟩, rfl⟩
    exact heq ▸ hemb.isClosed_iff_image_isClosed.mp hQ₁_closed
  have hN₁_le : N₁ ≤ M₁ := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨v, hv⟩ := hR₁_surj ⟨u, hu⟩
    have hv' : P₁ (v : W) = u := congrArg Subtype.val hv
    have hBu : B u = T₁ (T₁.adjoint (Binv (v : W))) := by
      calc B u = B (P₁ (v : W)) := by rw [hv']
        _ = (B ∘L Binv) (G₁ (Binv (v : W))) := rfl
        _ = G₁ (Binv (v : W)) := by rw [hBBinv, one_apply_eq_self]
        _ = T₁ (T₁.adjoint (Binv (v : W))) := rfl
    have hmem : (W.subtype (B_equiv.toLinearMap u) : H) = A₁ (T₁.adjoint (Binv (v : W))) := by
      change (B u : H) = _
      rw [hBu]
      rfl
    rw [hmem]
    exact hA₁ ▸ LinearMap.mem_range_self A₁.toLinearMap _
  have hN₂_le : N₂ ≤ M₂ := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨v, hv⟩ := hR₂_surj ⟨u, hu⟩
    have hv' : P₂ (v : W) = u := congrArg Subtype.val hv
    have hBu : B u = T₂ (T₂.adjoint (Binv (v : W))) := by
      calc B u = B (P₂ (v : W)) := by rw [hv']
        _ = (B ∘L Binv) (G₂ (Binv (v : W))) := rfl
        _ = G₂ (Binv (v : W)) := by rw [hBBinv, one_apply_eq_self]
        _ = T₂ (T₂.adjoint (Binv (v : W))) := rfl
    have hmem : (W.subtype (B_equiv.toLinearMap u) : H) = A₂ (T₂.adjoint (Binv (v : W))) := by
      change (B u : H) = _
      rw [hBu]
      rfl
    rw [hmem]
    exact hA₂ ▸ LinearMap.mem_range_self A₂.toLinearMap _
  have hQ_disj : Disjoint Q.range (1 - Q).range := by
    rw [disjoint_iff]
    ext w
    simp only [Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      have h1 : Q w = w := by rw [← hx₁]; exact hQQ_apply x₁
      have h2 : Q w = 0 := by
        rw [← hx₂, map_sub, hQQ_apply x₂, sub_self]
      rw [← h1, h2]
    · rintro rfl
      exact ⟨⟨0, map_zero Q⟩, ⟨0, by rw [map_zero, sub_self]⟩⟩
  have hQ_sup : Q.range ⊔ (1 - Q).range = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hsplit : w = Q w + (1 - Q) w := by
      simp only [sub_apply, one_apply_eq_self, add_sub_cancel]
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
  have hdisj : Disjoint N₁ N₂ := by
    rw [disjoint_iff, eq_bot_iff]
    rintro z ⟨⟨_, ⟨u₁, hu₁, rfl⟩, hz₁⟩, ⟨_, ⟨u₂, hu₂, rfl⟩, hz₂⟩⟩
    have hu_eq : u₁ = u₂ := by
      apply B_equiv.injective
      apply Subtype.ext
      exact hz₁.trans hz₂.symm
    have hu_bot : u₁ ∈ Q.range ⊓ (1 - Q).range := ⟨hu₁, hu_eq ▸ hu₂⟩
    rw [hQ_disj.eq_bot, Submodule.mem_bot] at hu_bot
    rw [← hz₁, hu_bot, map_zero, map_zero, Submodule.mem_bot]
  have hsup : N₁ ⊔ N₂ = M₁ ⊔ M₂ := by
    dsimp only [N₁, N₂]
    rw [← Submodule.map_sup, ← Submodule.map_sup, hQ_sup,
      Submodule.map_top, LinearMap.range_eq_top.mpr B_equiv.surjective,
      Submodule.map_top, Submodule.range_subtype W]
  exact ⟨N₁, N₂, hN₁_closed, hN₂_closed, hN₁_le, hN₂_le, hdisj, hsup⟩

end ClosedSums

/-! ### 4. Concrete Positive, Negative, and Finite-Dimensional Witnesses -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The range of `ContinuousLinearMap.invSuccDiagLp` is an operator range on `ℓ²(ℕ, 𝕜)`. -/
theorem isOperatorRange_range_invSuccDiagLp :
    IsOperatorRange (LinearMap.range (ContinuousLinearMap.invSuccDiagLp (𝕜 := 𝕜)).toLinearMap) :=
  ⟨ContinuousLinearMap.invSuccDiagLp, rfl⟩

/-- **Positive witness (non-closed operator range).** On `ℓ²(ℕ, 𝕜)`, the range of
`invSuccDiagLp` is a dense, non-closed operator range. -/
theorem exists_isOperatorRange_dense_not_isClosed_lp :
    ∃ M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2),
      IsOperatorRange M ∧
      Dense (M : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      ¬ IsClosed (M : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
  ⟨(ContinuousLinearMap.invSuccDiagLp (𝕜 := 𝕜)).range,
    isOperatorRange_range_invSuccDiagLp,
    ContinuousLinearMap.dense_range_invSuccDiagLp,
    ContinuousLinearMap.not_isClosed_range_invSuccDiagLp⟩

/-- **Negative witness (general infinite-dimensional Hilbert space).** Every infinite-dimensional
complete inner product space over `𝕜` contains a dense proper submodule (a discontinuous
hyperplane `ker φ`) that is not an operator range. -/
theorem exists_dense_ne_top_not_isOperatorRange_of_not_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) :
    ∃ M : Submodule 𝕜 H, Dense (M : Set H) ∧ M ≠ ⊤ ∧ ¬ IsOperatorRange M := by
  classical
  let ι := Module.Basis.ofVectorSpaceIndex 𝕜 H
  let b : Module.Basis ι 𝕜 H := Module.Basis.ofVectorSpace 𝕜 H
  have hinf_ι : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro hfin
    exact hinf (Module.Finite.of_basis b)
  let f : ℕ ↪ ι := Infinite.natEmbedding ι
  let c : ι → 𝕜 := Function.extend f
    (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) * ‖b (f n)‖ : ℝ) : 𝕜)) 0
  let φ : H →ₗ[𝕜] 𝕜 := b.constr 𝕜 c
  have hφ_apply (n : ℕ) :
      φ (b (f n)) = ((((n + 1 : ℕ) : ℝ) * ‖b (f n)‖ : ℝ) : 𝕜) := by
    rw [Module.Basis.constr_basis]
    exact f.injective.extend_apply _ (0 : ι → 𝕜) n
  have hb_pos (n : ℕ) : 0 < ‖b (f n)‖ := norm_pos_iff.mpr (b.ne_zero (f n))
  have hφ_norm (n : ℕ) : ‖φ (b (f n))‖ = ((n + 1 : ℕ) : ℝ) * ‖b (f n)‖ := by
    rw [hφ_apply, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  let v₀ : H := ((‖b (f 0)‖⁻¹ : ℝ) : 𝕜) • b (f 0)
  have hφ_v₀ : φ v₀ = 1 := by
    rw [map_smul, hφ_apply 0]
    simp only [zero_add, Nat.cast_one, one_mul, smul_eq_mul,
      ← RCLike.ofReal_mul, inv_mul_cancel₀ (hb_pos 0).ne', RCLike.ofReal_one]
  have hnot_closed : ¬ IsClosed (LinearMap.ker φ : Set H) := by
    intro hcl
    have hne_top : LinearMap.ker φ ≠ ⊤ := by
      intro htop
      have hv0_ker : v₀ ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
      have h1 : (1 : 𝕜) = 0 := hφ_v₀ ▸ hv0_ker
      exact one_ne_zero h1
    have horth_ne : (LinearMap.ker φ)ᗮ ≠ ⊥ := by
      intro hbot
      have : CompleteSpace (LinearMap.ker φ) := hcl.completeSpace_coe
      have htop : LinearMap.ker φ = ⊤ := by
        rw [← (LinearMap.ker φ).orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
      exact hne_top htop
    obtain ⟨w, hw_orth, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hφw : φ w ≠ 0 := fun hw_ker ↦ hw0 (by
      have hm : w ∈ LinearMap.ker φ ⊓ (LinearMap.ker φ)ᗮ := ⟨hw_ker, hw_orth⟩
      rwa [(LinearMap.ker φ).orthogonal_disjoint.eq_bot, Submodule.mem_bot] at hm)
    have hinner_ww : ⟪w, w⟫_𝕜 ≠ 0 := inner_self_ne_zero.mpr hw0
    let C : ℝ := ‖φ w / ⟪w, w⟫_𝕜‖ * ‖w‖
    have hbound : ∀ x : H, ‖φ x‖ ≤ C * ‖x‖ := fun x ↦ by
      have hker_mem : x - (φ x / φ w) • w ∈ LinearMap.ker φ := by
        change φ (x - (φ x / φ w) • w) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφw, sub_self]
      have horth_eq : ⟪w, x - (φ x / φ w) • w⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal' (LinearMap.ker φ) w).mp hw_orth _ hker_mem
      rw [inner_sub_right, inner_smul_right, sub_eq_zero] at horth_eq
      have hφx : φ x = (φ w / ⟪w, w⟫_𝕜) * ⟪w, x⟫_𝕜 := by
        calc φ x = ((φ x / φ w) * ⟪w, w⟫_𝕜) * (φ w / ⟪w, w⟫_𝕜) := by
              field_simp [hφw, hinner_ww]
          _ = ⟪w, x⟫_𝕜 * (φ w / ⟪w, w⟫_𝕜) := by rw [horth_eq]
          _ = (φ w / ⟪w, w⟫_𝕜) * ⟪w, x⟫_𝕜 := mul_comm _ _
      rw [hφx, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm w x) (norm_nonneg _)
    obtain ⟨N, hN⟩ := exists_nat_gt C
    have hle := hbound (b (f N))
    rw [hφ_norm N] at hle
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
    rw [hcast] at hle
    have hle' : (N : ℝ) + 1 ≤ C := (mul_le_mul_iff_left₀ (hb_pos N)).mp hle
    linarith
  have hdense : Dense (LinearMap.ker φ : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    have hstrict : LinearMap.ker φ < (LinearMap.ker φ).topologicalClosure := by
      refine lt_of_le_of_ne (Submodule.le_topologicalClosure _) fun heq ↦ hnot_closed ?_
      rw [heq]
      exact Submodule.isClosed_topologicalClosure _
    obtain ⟨y, hy_cl, hy_nker⟩ := IsConcreteLE.exists_of_lt hstrict
    have hφy : φ y ≠ 0 := hy_nker
    have hv₀_cl : v₀ ∈ (LinearMap.ker φ).topologicalClosure := by
      have hv_diff : v₀ - (φ y)⁻¹ • y ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, map_sub, hφ_v₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hφy,
          sub_self]
      have hsub := (LinearMap.ker φ).topologicalClosure.add_mem
        (Submodule.le_topologicalClosure _ hv_diff)
        ((LinearMap.ker φ).topologicalClosure.smul_mem (φ y)⁻¹ hy_cl)
      simpa only [sub_add_cancel] using hsub
    intro x _
    have hx_diff : x - (φ x) • v₀ ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hφ_v₀, mul_one, sub_self]
    have hsum := (LinearMap.ker φ).topologicalClosure.add_mem
      (Submodule.le_topologicalClosure _ hx_diff)
      ((LinearMap.ker φ).topologicalClosure.smul_mem (φ x) hv₀_cl)
    simpa only [sub_add_cancel] using hsum
  have hne_top : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hv0_ker : v₀ ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    have h1 : (1 : 𝕜) = 0 := hφ_v₀ ▸ hv0_ker
    exact one_ne_zero h1
  refine ⟨LinearMap.ker φ, hdense, hne_top, fun hrange ↦ hnot_closed ?_⟩
  let L : Submodule 𝕜 H := Submodule.span 𝕜 {v₀}
  have : FiniteDimensional 𝕜 L := FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton v₀)
  have hL_range : IsOperatorRange L :=
    IsOperatorRange.of_isClosed (Submodule.isClosed_of_finiteDimensional L)
  have hdisj : Disjoint (LinearMap.ker φ) L := by
    rw [disjoint_iff]
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_ker,
      Submodule.mem_span_singleton, L]
    refine ⟨?_, ?_⟩
    · rintro ⟨hy, a, rfl⟩
      rw [map_smul, smul_eq_mul, hφ_v₀, mul_one] at hy
      rw [hy, zero_smul]
    · rintro rfl
      exact ⟨map_zero φ, 0, zero_smul 𝕜 v₀⟩
  have hsup : LinearMap.ker φ ⊔ L = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsplit : x = (x - φ x • v₀) + φ x • v₀ := (sub_add_cancel x _).symm
    rw [hsplit]
    refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    change φ (x - φ x • v₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, hφ_v₀, mul_one, sub_self]
  have hclosed_sup : IsClosed ((LinearMap.ker φ ⊔ L : Submodule 𝕜 H) : Set H) := by
    rw [hsup]
    exact isClosed_univ
  exact (hrange.isClosed_of_isClosed_sup_disjoint hL_range hdisj hclosed_sup).1

/-- **Negative witness on `ℓ²(ℕ, 𝕜)`.** The Hilbert sequence space `ℓ²(ℕ, 𝕜)` contains a dense
proper submodule that is not an operator range. -/
theorem exists_dense_ne_top_not_isOperatorRange_lp :
    ∃ M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2),
      Dense (M : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧ M ≠ ⊤ ∧ ¬ IsOperatorRange M := by
  refine exists_dense_ne_top_not_isOperatorRange_of_not_finiteDimensional fun hfin ↦ ?_
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ lp.single 2 n (1 : 𝕜)
  have hli : LinearIndependent 𝕜 e := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hcoord := congrArg (fun u : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ u i) hc
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] at hcoord
    have hsingle : ∀ j : ℕ, e j i = if i = j then 1 else 0 := fun j ↦ by
      dsimp only [e]
      rw [lp.single_apply, Pi.single_apply]
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte] at hcoord
    exact hcoord
  let d : ℕ := Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)
  have hcard : Fintype.card (Fin (d + 1)) ≤ d :=
    (hli.comp Fin.val Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- **Finite-dimensional non-disjoint decomposition witness on `EuclideanSpace 𝕜 (Fin 3)`.**
Two intersecting `2`-dimensional planes `M₁ = span {e₀, e₁}` and `M₂ = span {e₁, e₂}` have
operator-range property and closed sum `M₁ ⊔ M₂ = ⊤`, and decompose into closed disjoint
sub-ranges `N₁ ≤ M₁` and `N₂ ≤ M₂` with `N₁ ⊔ N₂ = M₁ ⊔ M₂`. -/
theorem exists_fw_closed_subspaces_euclidean_fin_three :
    ∃ M₁ M₂ N₁ N₂ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 3)),
      IsOperatorRange M₁ ∧ IsOperatorRange M₂ ∧ ¬ Disjoint M₁ M₂ ∧
      IsClosed (N₁ : Set (EuclideanSpace 𝕜 (Fin 3))) ∧
      IsClosed (N₂ : Set (EuclideanSpace 𝕜 (Fin 3))) ∧
      N₁ ≤ M₁ ∧ N₂ ≤ M₂ ∧ Disjoint N₁ N₂ ∧ N₁ ⊔ N₂ = M₁ ⊔ M₂ := by
  let e₀ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 2 1
  let M₁ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 3)) := Submodule.span 𝕜 {e₀, e₁}
  let M₂ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 3)) := Submodule.span 𝕜 {e₁, e₂}
  have hM₁ : IsOperatorRange M₁ :=
    IsOperatorRange.of_isClosed (Submodule.isClosed_of_finiteDimensional M₁)
  have hM₂ : IsOperatorRange M₂ :=
    IsOperatorRange.of_isClosed (Submodule.isClosed_of_finiteDimensional M₂)
  have hclosed : IsClosed ((M₁ ⊔ M₂ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 3))) :
      Set (EuclideanSpace 𝕜 (Fin 3))) :=
    Submodule.isClosed_of_finiteDimensional _
  obtain ⟨N₁, N₂, hN₁c, hN₂c, hN₁le, hN₂le, hdisj, hsup⟩ :=
    hM₁.exists_closed_le_sup_eq_disjoint hM₂ hclosed
  refine ⟨M₁, M₂, N₁, N₂, hM₁, hM₂, fun h ↦ ?_, hN₁c, hN₂c, hN₁le, hN₂le, hdisj, hsup⟩
  have he₁_inf : e₁ ∈ M₁ ⊓ M₂ :=
    ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
  rw [h.eq_bot, Submodule.mem_bot] at he₁_inf
  have h1 : (1 : 𝕜) = 0 := by
    have := congrArg (fun v : EuclideanSpace 𝕜 (Fin 3) ↦ v 1) he₁_inf
    simp [e₁] at this
  exact one_ne_zero h1

end Witnesses

end PaperLib.Submodule
