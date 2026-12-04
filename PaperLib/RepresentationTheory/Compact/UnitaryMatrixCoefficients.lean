/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Basic
public import PaperLib.RepresentationTheory.Continuous.RepresentativeHopf
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.RepresentationTheory.Compact.Circle
import TauCeti.RepresentationTheory.Compact.Orthonormal
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# The Unitary Representative Hopf $*$-Algebra and Peter–Weyl Uniform Density

For a topological group $G$ and scalar field $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, this
module characterizes the representative coordinate Hopf $*$-algebra
$\mathcal{R}_{\mathbb{k}}(G) \subseteq C(G, \mathbb{k})$ (`TauCeti.representativeStarSubalgebra`)
on compact topological groups via finite-dimensional unitary matrix coefficients, establishes its
$*$-coalgebra structure, Kac-type antipode, and faithful Woronowicz Haar state, and packages the
Peter–Weyl uniform approximation theorem in $C(G, \mathbb{k})$ together with explicit examples on
$U(2)$, $S^1$, and $(\mathbb{R}, +)$.

## Main definitions

* `PaperLib.RepresentationTheory.Compact.unitaryMatrixCoeffSubmodule`: the $\mathbb{k}$-submodule
  of $C(G, \mathbb{k})$ spanned by matrix coefficients of finite-dimensional continuous unitary
  representations.
* `PaperLib.RepresentationTheory.Compact.unitaryMatrixCoeff`: bundled representative-algebra lift
  $c^{\pi}_{v,w} \in \mathcal{R}_{\mathbb{k}}(G)$ of a finite-dimensional continuous matrix
  coefficient.
* `PaperLib.RepresentationTheory.Compact.representativeHaarFunctional`: normalized positive Haar
  state $h_G(f) = \int_G f \, d\mu_G$ on $\mathcal{R}_{\mathbb{C}}(G)$ for compact $G$.
* `PaperLib.RepresentationTheory.Compact.u2Entry`: matrix coordinate functions $U \mapsto U_{i,j}$
  in $\mathcal{R}_{\mathbb{C}}(U(2))$.

## Main results

* `PaperLib.RepresentationTheory.Compact.matrixCoeff_mem_unitaryMatrixCoeffSubmodule`,
  `PaperLib.RepresentationTheory.Compact.unitaryMatrixCoeffSubmodule_eq_representativeSubmodule`,
  `PaperLib.RepresentationTheory.Compact.span_unitaryMatrixCoeff_eq_top`: compact unitarization
  and unitary matrix-coefficient generation of $\mathcal{R}_{\mathbb{k}}(G)$.
* `PaperLib.RepresentationTheory.Compact.counit_star_representative`,
  `PaperLib.RepresentationTheory.Compact.instStarCoalgebraRepresentativeStarSubalgebra`,
  `PaperLib.RepresentationTheory.Compact.comul_unitaryMatrixCoeff`,
  `PaperLib.RepresentationTheory.Compact.counit_unitaryMatrixCoeff`,
  `PaperLib.RepresentationTheory.Compact.antipode_unitaryMatrixCoeff_of_isUnitary`,
  `PaperLib.RepresentationTheory.Compact.antipode_star_representative`,
  `PaperLib.RepresentationTheory.Compact.isKacAntipode_representativeStarSubalgebra`: Hopf
  $*$-algebra, comultiplication, counit, and unitary antipode calculus on
  $\mathcal{R}_{\mathbb{k}}(G)$.
* `PaperLib.RepresentationTheory.Compact.isTwoSidedInvariantIntegral_representativeHaarFunctional`,
  `PaperLib.RepresentationTheory.Compact.isHaarState_representativeHaarFunctional`,
  `PaperLib.RepresentationTheory.Compact.hasHaarState_representativeStarSubalgebra`,
  `PaperLib.RepresentationTheory.Compact.representativeHaarFunctional_star_mul_self_eq_zero_iff`:
  two-sided invariance, Woronowicz Haar state property, and faithfulness on
  $\mathcal{R}_{\mathbb{C}}(G)$.
* `PaperLib.RepresentationTheory.Compact.dense_unitaryMatrixCoeffSubmodule`,
  `PaperLib.RepresentationTheory.Compact.peterWeyl_uniform_approx`,
  `PaperLib.RepresentationTheory.Compact.peterWeyl_uniform_approx_unitary`,
  `PaperLib.RepresentationTheory.Compact.peterWeyl_tendsto_seq`,
  `PaperLib.RepresentationTheory.Compact.peterWeyl_uniform_approx_irrepSkeleton`: Peter–Weyl
  uniform density of $\mathcal{R}_{\mathbb{k}}(G)$ in $C(G, \mathbb{k})$.
* `PaperLib.RepresentationTheory.Compact.comul_u2Entry`,
  `PaperLib.RepresentationTheory.Compact.antipode_u2Entry`,
  `PaperLib.RepresentationTheory.Compact.representativeStarSubalgebra_ne_top_circle`, and
  `unitaryMatrixCoeffSubmodule_ne_representativeSubmodule_multiplicativeReal`: concrete $U(2)$
  coordinate Hopf $*$-algebra laws, non-compact failure of unitarizability on $(\mathbb{R}, +)$, and
  strictness of Peter–Weyl density on $S^1$.

## References

* F. Peter and H. Weyl, *Die Vollständigkeit der primitiven Darstellungen einer geschlossenen
  kontinuierlichen Gruppe*, Math. Ann. 97 (1927), 737–755, `doi:10.1007/bf01447892`.
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. II, Springer-Verlag, 1979
  (originally published 1970), `doi:10.1007/978-1-4419-8638-2`.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer-Verlag, 1985,
  `doi:10.1007/978-3-662-12918-0`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015,
  `doi:10.1201/b19172`.

## Tags

compact group, unitary representation, matrix coefficients, Hopf star-algebra, Peter-Weyl theorem
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder InnerProductSpace Matrix TensorProduct

namespace PaperLib.RepresentationTheory.Compact

/-! ### 1. Unitary Matrix Coefficients and Compact Unitarization of `R(G)` -/

section UnitarySubmodule

variable (𝕜 G : Type*) [RCLike 𝕜] [Group G] [TopologicalSpace G]

/-- The `𝕜`-submodule of `C(G, 𝕜)` spanned by matrix coefficients of finite-dimensional
continuous unitary representations of `G` on Euclidean spaces `EuclideanSpace 𝕜 (Fin n)`. -/
@[expose]
noncomputable def unitaryMatrixCoeffSubmodule : Submodule 𝕜 C(G, 𝕜) :=
  Submodule.span 𝕜
    {f : C(G, 𝕜) | ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (hπ : Continuous π), π.IsUnitary ∧ ∃ v w : EuclideanSpace 𝕜 (Fin n),
        f = ContRepresentation.matrixCoeff π hπ v w}

variable {𝕜 G}

/-- Every matrix coefficient of a continuous unitary representation on any finite-dimensional
`𝕜`-inner product space `V` belongs to `unitaryMatrixCoeffSubmodule 𝕜 G`. -/
theorem matrixCoeff_mem_unitaryMatrixCoeffSubmodule {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (hunit : π.IsUnitary) (v w : V) :
    ContRepresentation.matrixCoeff π hπ v w ∈ unitaryMatrixCoeffSubmodule 𝕜 G := by
  let e : V ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)) :=
    (stdOrthonormalBasis 𝕜 V).repr
  let π' : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V))) :=
    e.toContinuousLinearEquiv.congr π
  have hπ' : Continuous π' := ContinuousLinearEquiv.continuous_congr _ hπ
  have hunit' : π'.IsUnitary := hunit.congr e
  have heq : ContRepresentation.matrixCoeff π hπ v w =
      ContRepresentation.matrixCoeff π' hπ' (e v) (e w) := by
    ext g
    simp only [ContRepresentation.matrixCoeff_apply, π', ContinuousLinearEquiv.congr_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.inner_map_map]
    rw [LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  unfold unitaryMatrixCoeffSubmodule
  exact Submodule.subset_span ⟨Module.finrank 𝕜 V, π', hπ', hunit', e v, e w, rfl⟩

/-- Every linear combination of unitary matrix coefficients is a representative function. -/
theorem unitaryMatrixCoeffSubmodule_le_representativeSubmodule :
    unitaryMatrixCoeffSubmodule 𝕜 G ≤ TauCeti.representativeSubmodule 𝕜 G := by
  unfold unitaryMatrixCoeffSubmodule
  rw [Submodule.span_le]
  rintro f ⟨n, π, hπ, _, v, w, rfl⟩
  exact TauCeti.matrixCoeff_mem_representativeSubmodule π hπ v w

/-- **Compact unitarization of representative functions**: on a compact topological group `G`,
the submodule spanned by finite-dimensional continuous unitary matrix coefficients equals
`TauCeti.representativeSubmodule 𝕜 G`. -/
theorem unitaryMatrixCoeffSubmodule_eq_representativeSubmodule
    [IsTopologicalGroup G] [CompactSpace G] :
    unitaryMatrixCoeffSubmodule 𝕜 G = TauCeti.representativeSubmodule 𝕜 G := by
  refine le_antisymm unitaryMatrixCoeffSubmodule_le_representativeSubmodule ?_
  rw [TauCeti.representativeSubmodule_eq_span, Submodule.span_le]
  intro f hf
  rw [Set.mem_ofPred_eq, TauCeti.isRepresentative_iff_exists_isUnitary] at hf
  obtain ⟨n, π, hπ, hunit, v, w, rfl⟩ := hf
  exact matrixCoeff_mem_unitaryMatrixCoeffSubmodule π hπ hunit v w

/-- On a compact topological group `G`, a continuous function `f : C(G, 𝕜)` belongs to the
representative Hopf `*`-algebra `TauCeti.representativeStarSubalgebra 𝕜 G` if and only if it lies
in the `𝕜`-span of finite-dimensional continuous unitary matrix coefficients. -/
theorem mem_representativeStarSubalgebra_iff_mem_unitaryMatrixCoeffSubmodule
    [IsTopologicalGroup G] [CompactSpace G] {f : C(G, 𝕜)} :
    f ∈ TauCeti.representativeStarSubalgebra 𝕜 G ↔ f ∈ unitaryMatrixCoeffSubmodule 𝕜 G := by
  rw [TauCeti.mem_representativeStarSubalgebra_iff,
    unitaryMatrixCoeffSubmodule_eq_representativeSubmodule]

end UnitarySubmodule

section BundledMatrixCoeff

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- Bundled lift of a continuous finite-dimensional matrix coefficient
`ContRepresentation.matrixCoeff π hπ v w` into `TauCeti.representativeStarSubalgebra 𝕜 G`. -/
@[expose]
noncomputable def unitaryMatrixCoeff (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (v w : V) : TauCeti.representativeStarSubalgebra 𝕜 G :=
  ⟨ContRepresentation.matrixCoeff π hπ v w,
    (TauCeti.mem_representativeStarSubalgebra_iff).mpr
      (TauCeti.matrixCoeff_mem_representativeSubmodule π hπ v w)⟩

/-- Coercion of `unitaryMatrixCoeff π hπ v w` to `C(G, 𝕜)` equals
`ContRepresentation.matrixCoeff π hπ v w`. -/
@[simp, grind =]
theorem coe_unitaryMatrixCoeff (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) (v w : V) :
    (unitaryMatrixCoeff π hπ v w : C(G, 𝕜)) = ContRepresentation.matrixCoeff π hπ v w :=
  rfl

/-- Pointwise evaluation of `unitaryMatrixCoeff π hπ v w` at `g : G`. -/
theorem coe_unitaryMatrixCoeff_apply (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (v w : V) (g : G) :
    (unitaryMatrixCoeff π hπ v w : C(G, 𝕜)) g = ⟪π g v, w⟫_𝕜 :=
  ContRepresentation.matrixCoeff_apply π hπ v w g

/-- Left additivity of `unitaryMatrixCoeff`. -/
@[simp, grind =]
theorem unitaryMatrixCoeff_add_left (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (v₁ v₂ w : V) :
    unitaryMatrixCoeff π hπ (v₁ + v₂) w =
      unitaryMatrixCoeff π hπ v₁ w + unitaryMatrixCoeff π hπ v₂ w := by
  ext g; simp [ContRepresentation.matrixCoeff_add_left]

/-- Right additivity of `unitaryMatrixCoeff`. -/
@[simp, grind =]
theorem unitaryMatrixCoeff_add_right (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (v w₁ w₂ : V) :
    unitaryMatrixCoeff π hπ v (w₁ + w₂) =
      unitaryMatrixCoeff π hπ v w₁ + unitaryMatrixCoeff π hπ v w₂ := by
  ext g; simp [ContRepresentation.matrixCoeff_add_right]

/-- Left `𝕜`-conjugate-linearity of `unitaryMatrixCoeff`. -/
@[simp, grind =]
theorem unitaryMatrixCoeff_smul_left (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (c : 𝕜) (v w : V) :
    unitaryMatrixCoeff π hπ (c • v) w = star c • unitaryMatrixCoeff π hπ v w := by
  ext g; simp [ContRepresentation.matrixCoeff_smul_left, RCLike.star_def]

/-- Right `𝕜`-linearity of `unitaryMatrixCoeff`. -/
@[simp, grind =]
theorem unitaryMatrixCoeff_smul_right (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (c : 𝕜) (v w : V) :
    unitaryMatrixCoeff π hπ v (c • w) = c • unitaryMatrixCoeff π hπ v w := by
  ext g; simp [ContRepresentation.matrixCoeff_smul_right]

/-- Left vanishing of `unitaryMatrixCoeff` at `0`. -/
@[simp, grind =]
theorem unitaryMatrixCoeff_zero_left (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) (w : V) :
    unitaryMatrixCoeff π hπ 0 w = 0 := by
  ext g; simp

/-- Right vanishing of `unitaryMatrixCoeff` at `0`. -/
@[simp, grind =]
theorem unitaryMatrixCoeff_zero_right (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) (v : V) :
    unitaryMatrixCoeff π hπ v 0 = 0 := by
  ext g; simp

/-- The identity `1` in `TauCeti.representativeStarSubalgebra 𝕜 G` is the diagonal matrix
coefficient of the trivial representation on `𝕜`. -/
theorem one_eq_unitaryMatrixCoeff :
    (1 : TauCeti.representativeStarSubalgebra 𝕜 G) =
      unitaryMatrixCoeff (ContRepresentation.trivial 𝕜 G 𝕜) continuous_const (1 : 𝕜) (1 : 𝕜) := by
  ext g
  have h := coe_unitaryMatrixCoeff_apply
    (ContRepresentation.trivial 𝕜 G 𝕜) continuous_const (1 : 𝕜) (1 : 𝕜) g
  rw [OneMemClass.coe_one, ContinuousMap.one_apply, h]
  simp

end BundledMatrixCoeff

section UnitaryGeneration

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]

/-- On a compact topological group `G`, the `𝕜`-linear span of all bundled finite-dimensional
continuous unitary matrix coefficients on Euclidean spaces equals `⊤` in
`TauCeti.representativeStarSubalgebra 𝕜 G`. -/
theorem span_unitaryMatrixCoeff_eq_top [IsTopologicalGroup G] [CompactSpace G] :
    Submodule.span 𝕜
      {f : TauCeti.representativeStarSubalgebra 𝕜 G |
        ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
          (hπ : Continuous π), π.IsUnitary ∧ ∃ v w : EuclideanSpace 𝕜 (Fin n),
            f = unitaryMatrixCoeff π hπ v w} = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hf : (f : C(G, 𝕜)) ∈ unitaryMatrixCoeffSubmodule 𝕜 G :=
    mem_representativeStarSubalgebra_iff_mem_unitaryMatrixCoeffSubmodule.mp f.2
  let S : Submodule 𝕜 (TauCeti.representativeStarSubalgebra 𝕜 G) :=
    Submodule.span 𝕜
      {h : TauCeti.representativeStarSubalgebra 𝕜 G |
        ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
          (hπ : Continuous π), π.IsUnitary ∧ ∃ v w : EuclideanSpace 𝕜 (Fin n),
            h = unitaryMatrixCoeff π hπ v w}
  have hle : unitaryMatrixCoeffSubmodule 𝕜 G ≤
      S.map (TauCeti.representativeStarSubalgebra 𝕜 G).toSubmodule.subtype := by
    unfold unitaryMatrixCoeffSubmodule
    rw [Submodule.span_le]
    rintro g ⟨n, π, hπ, hunit, v, w, rfl⟩
    exact ⟨unitaryMatrixCoeff π hπ v w,
      Submodule.subset_span ⟨n, π, hπ, hunit, v, w, rfl⟩, rfl⟩
  obtain ⟨f', hf', heq⟩ := hle hf
  exact Subtype.ext heq ▸ hf'

/-- Induction principle on `TauCeti.representativeStarSubalgebra 𝕜 G` for compact `G`: any
`𝕜`-submodule containing every finite-dimensional continuous unitary matrix coefficient on
`EuclideanSpace 𝕜 (Fin n)` equals `⊤`. -/
theorem representativeStarSubalgebra_compact_induction [IsTopologicalGroup G] [CompactSpace G]
    (P : Submodule 𝕜 (TauCeti.representativeStarSubalgebra 𝕜 G))
    (hgen : ∀ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (hπ : Continuous π), π.IsUnitary → ∀ v w : EuclideanSpace 𝕜 (Fin n),
        unitaryMatrixCoeff π hπ v w ∈ P)
    (f : TauCeti.representativeStarSubalgebra 𝕜 G) :
    f ∈ P := by
  have htop := span_unitaryMatrixCoeff_eq_top (𝕜 := 𝕜) (G := G)
  have hle : (⊤ : Submodule 𝕜 (TauCeti.representativeStarSubalgebra 𝕜 G)) ≤ P := by
    rw [← htop, Submodule.span_le]
    rintro _ ⟨n, π, hπ, hunit, v, w, rfl⟩
    exact hgen n π hπ hunit v w
  exact hle Submodule.mem_top

end UnitaryGeneration

/-! ### 2. Hopf `*`-Algebra Operations, Kac Antipode, and Haar State on `R(G)` -/

section HopfStarAlgebra

variable {𝕜 G : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]

/-- The Hopf counit on `TauCeti.representativeStarSubalgebra 𝕜 G` commutes with `star`. -/
theorem counit_star_representative (f : TauCeti.representativeStarSubalgebra 𝕜 G) :
    Coalgebra.counit (R := 𝕜) (star f) = star (Coalgebra.counit (R := 𝕜) f) := by
  rw [TauCeti.coalgebra_counit_apply_representativeStarSubalgebra,
    TauCeti.coalgebra_counit_apply_representativeStarSubalgebra,
    map_star]

/-- Scoped `TauCeti.StarCoalgebra` instance on `TauCeti.representativeStarSubalgebra 𝕜 G`,
witnessing compatibility of comultiplication and counit with the pointwise `star` involution. -/
scoped instance instStarCoalgebraRepresentativeStarSubalgebra :
    TauCeti.StarCoalgebra 𝕜 (TauCeti.representativeStarSubalgebra 𝕜 G) where
  comul_star f := TauCeti.representativeComul_star f

/-- Orthonormal-basis comultiplication formula on a bundled matrix coefficient:
`Δ(c^π_{v,w}) = ∑ i, c^π_{e_i, w} ⊗ₜ c^π_{v, e_i}`. -/
theorem comul_unitaryMatrixCoeff {V ι : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (e : OrthonormalBasis ι 𝕜 V) (v w : V) :
    Coalgebra.comul (R := 𝕜) (unitaryMatrixCoeff π hπ v w) =
      ∑ i : ι, unitaryMatrixCoeff π hπ (e i) w ⊗ₜ[𝕜] unitaryMatrixCoeff π hπ v (e i) := by
  rw [TauCeti.coalgebra_comul_apply_representativeStarSubalgebra]
  exact TauCeti.representativeComul_matrixCoeff π hπ e v w

/-- Counit evaluation on a bundled matrix coefficient: `ε(c^π_{v,w}) = ⟪v, w⟫_𝕜`. -/
@[grind =]
theorem counit_unitaryMatrixCoeff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) (v w : V) :
    Coalgebra.counit (R := 𝕜) (unitaryMatrixCoeff π hπ v w) = ⟪v, w⟫_𝕜 := by
  rw [TauCeti.coalgebra_counit_apply_representativeStarSubalgebra]
  exact TauCeti.representativeCounit_matrixCoeff π hπ v w

end HopfStarAlgebra

section HopfGroupLaws

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [ContinuousInv G]

/-- Unitary antipode formula: for any continuous unitary representation `π`,
`S(c^π_{v,w}) = star (c^π_{w,v})`. -/
@[grind =]
theorem antipode_unitaryMatrixCoeff_of_isUnitary {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (hunit : π.IsUnitary) (v w : V) :
    HopfAlgebra.antipode 𝕜 (unitaryMatrixCoeff π hπ v w) =
      star (unitaryMatrixCoeff π hπ w v) := by
  rw [TauCeti.hopfAlgebra_antipode_apply_representativeStarSubalgebra]
  exact TauCeti.representativeAntipode_matrixCoeff_of_isUnitary π hπ hunit v w

/-- Unitary involution formula: `star (c^π_{v,w}) = S(c^π_{w,v})`. -/
theorem star_unitaryMatrixCoeff_of_isUnitary {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (hunit : π.IsUnitary) (v w : V) :
    star (unitaryMatrixCoeff π hπ v w) =
      HopfAlgebra.antipode 𝕜 (unitaryMatrixCoeff π hπ w v) :=
  (antipode_unitaryMatrixCoeff_of_isUnitary π hπ hunit w v).symm

/-- The Hopf antipode on `TauCeti.representativeStarSubalgebra 𝕜 G` commutes with `star`. -/
theorem antipode_star_representative (f : TauCeti.representativeStarSubalgebra 𝕜 G) :
    HopfAlgebra.antipode 𝕜 (star f) = star (HopfAlgebra.antipode 𝕜 f) := by
  rw [TauCeti.hopfAlgebra_antipode_apply_representativeStarSubalgebra,
    TauCeti.hopfAlgebra_antipode_apply_representativeStarSubalgebra,
    map_star]

/-- The Hopf antipode on `TauCeti.representativeStarSubalgebra 𝕜 G` is involutive: `S(S(f)) = f`. -/
theorem antipode_antipode_representative (f : TauCeti.representativeStarSubalgebra 𝕜 G) :
    HopfAlgebra.antipode 𝕜 (HopfAlgebra.antipode 𝕜 f) = f := by
  rw [TauCeti.hopfAlgebra_antipode_apply_representativeStarSubalgebra,
    TauCeti.hopfAlgebra_antipode_apply_representativeStarSubalgebra,
    TauCeti.representativeAntipode_antipode]

/-- `TauCeti.representativeStarSubalgebra 𝕜 G` has an involutive (Kac-type) antipode. -/
theorem isKacAntipode_representativeStarSubalgebra :
    HopfAlgebra.IsKacAntipode 𝕜 (TauCeti.representativeStarSubalgebra 𝕜 G) :=
  antipode_antipode_representative

/-- Anti-coalgebra identity for the Hopf antipode on `TauCeti.representativeStarSubalgebra 𝕜 G`:
`Δ(S f) = τ((S ⊗ S)(Δ f))`. -/
theorem comul_antipode_representative (f : TauCeti.representativeStarSubalgebra 𝕜 G) :
    Coalgebra.comul (R := 𝕜) (HopfAlgebra.antipode 𝕜 f) =
      TensorProduct.comm 𝕜 (TauCeti.representativeStarSubalgebra 𝕜 G)
        (TauCeti.representativeStarSubalgebra 𝕜 G)
        (TensorProduct.map (HopfAlgebra.antipode 𝕜) (HopfAlgebra.antipode 𝕜)
          (Coalgebra.comul (R := 𝕜) f)) := by
  simp only [TauCeti.coalgebra_comul_apply_representativeStarSubalgebra,
    TauCeti.hopfAlgebra_antipode_eq_representativeAntipode]
  exact TauCeti.representativeComul_representativeAntipode f

end HopfGroupLaws

section HaarState

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

variable (G) in
/-- Normalized Haar integral functional `h_G(f) = ∫ g, f g ∂haarProb G` on the complex
representative Hopf `*`-algebra `TauCeti.representativeStarSubalgebra ℂ G`, bundled as a
`TauCeti.StarPositiveFunctional`. -/
@[expose]
noncomputable def representativeHaarFunctional :
    TauCeti.StarPositiveFunctional (TauCeti.representativeStarSubalgebra ℂ G) where
  toLinearMap :=
    { toFun f := ∫ g : G, (f : C(G, ℂ)) g ∂TauCeti.haarProb G
      map_add' f₁ f₂ := by
        have h1 : Integrable (fun g : G ↦ (f₁ : C(G, ℂ)) g) (TauCeti.haarProb G) :=
          (f₁ : C(G, ℂ)).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h2 : Integrable (fun g : G ↦ (f₂ : C(G, ℂ)) g) (TauCeti.haarProb G) :=
          (f₂ : C(G, ℂ)).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simpa [ContinuousMap.add_apply] using integral_add h1 h2
      map_smul' c f := by
        simpa [ContinuousMap.smul_apply, smul_eq_mul] using
          integral_const_mul c (fun g : G ↦ (f : C(G, ℂ)) g) }
  square_nonneg f := by
    change 0 ≤ ∫ g : G, ((star f * f : TauCeti.representativeStarSubalgebra ℂ G) : C(G, ℂ)) g
      ∂TauCeti.haarProb G
    have hint : ∀ g : G,
        ((star f * f : TauCeti.representativeStarSubalgebra ℂ G) : C(G, ℂ)) g =
          ((Complex.normSq ((f : C(G, ℂ)) g) : ℝ) : ℂ) := fun g ↦ by
      change star ((f : C(G, ℂ)) g) * (f : C(G, ℂ)) g = _
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
    simp_rw [hint, integral_complex_ofReal]
    rw [Complex.zero_le_real]
    exact integral_nonneg fun g ↦ Complex.normSq_nonneg _

/-- Pointwise integral evaluation of `representativeHaarFunctional G`. -/
@[simp, grind =]
theorem representativeHaarFunctional_apply (f : TauCeti.representativeStarSubalgebra ℂ G) :
    representativeHaarFunctional G f = ∫ g : G, (f : C(G, ℂ)) g ∂TauCeti.haarProb G :=
  rfl

/-- Normalization of `representativeHaarFunctional G` at `1`. -/
@[grind =]
theorem representativeHaarFunctional_one :
    representativeHaarFunctional G 1 = 1 := by
  have hprob : IsProbabilityMeasure (TauCeti.haarProb G) := TauCeti.isProbabilityMeasure_haarProb G
  simp [representativeHaarFunctional_apply]

/-- `representativeHaarFunctional G` is a two-sided invariant integral on the bialgebra
`TauCeti.representativeStarSubalgebra ℂ G`. -/
theorem isTwoSidedInvariantIntegral_representativeHaarFunctional :
    (representativeHaarFunctional G).toLinearMap.IsTwoSidedInvariantIntegral := by
  let _ : Measure.IsHaarMeasure (TauCeti.haarProb G) := TauCeti.isHaarMeasure_haarProb G
  let _ : (TauCeti.haarProb G).IsMulRightInvariant := TauCeti.isMulRightInvariant_haarProb G
  rw [LinearMap.isTwoSidedInvariantIntegral_iff, LinearMap.isLeftInvariantIntegral_iff,
    LinearMap.isRightInvariantIntegral_iff]
  constructor
  · intro f
    ext x
    let ev : C(G, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun h ↦ h x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let L : TauCeti.representativeStarSubalgebra ℂ G ⊗[ℂ]
        TauCeti.representativeStarSubalgebra ℂ G →ₗ[ℂ] ℂ :=
      ev.comp ((TauCeti.representativeStarSubalgebra ℂ G).toSubmodule.subtype.comp
        ((TensorProduct.rid ℂ (TauCeti.representativeStarSubalgebra ℂ G)).toLinearMap.comp
          (LinearMap.lTensor (TauCeti.representativeStarSubalgebra ℂ G)
            (representativeHaarFunctional G).toLinearMap)))
    have hL : ∀ z, L z = ∫ y : G, TauCeti.representativeTensorEval ℂ G z (x, y)
        ∂TauCeti.haarProb G := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        dsimp only [L, ev, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, Submodule.coe_subtype]
        simp only [TauCeti.representativeTensorEval_tmul]
        change (representativeHaarFunctional G b • (a : C(G, ℂ))) x = _
        rw [ContinuousMap.smul_apply, smul_eq_mul, mul_comm, representativeHaarFunctional_apply,
          ← integral_const_mul]
      | add u v hu hv =>
        have hcont (w : TauCeti.representativeStarSubalgebra ℂ G ⊗[ℂ]
            TauCeti.representativeStarSubalgebra ℂ G) :
            Integrable (fun y : G ↦ TauCeti.representativeTensorEval ℂ G w (x, y))
              (TauCeti.haarProb G) :=
          ((TauCeti.representativeTensorEval ℂ G w).continuous.comp
            (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        rw [map_add, hu, hv, ← integral_add (hcont u) (hcont v)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp
    change L (Coalgebra.comul (R := ℂ) f) = _
    rw [hL, TauCeti.coalgebra_comul_eq_representativeComul, AlgHom.toLinearMap_apply]
    have hpt : ∀ y : G,
        TauCeti.representativeTensorEval ℂ G (TauCeti.representativeComul ℂ G f) (x, y) =
          (f : C(G, ℂ)) (x * y) :=
      fun y ↦ TauCeti.representativeTensorEval_representativeComul f x y
    simp_rw [hpt, integral_mul_left_eq_self]
    simp [representativeHaarFunctional_apply]
  · intro f
    ext y
    let ev : C(G, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun h ↦ h y
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let R : TauCeti.representativeStarSubalgebra ℂ G ⊗[ℂ]
        TauCeti.representativeStarSubalgebra ℂ G →ₗ[ℂ] ℂ :=
      ev.comp ((TauCeti.representativeStarSubalgebra ℂ G).toSubmodule.subtype.comp
        ((TensorProduct.lid ℂ (TauCeti.representativeStarSubalgebra ℂ G)).toLinearMap.comp
          (LinearMap.rTensor (TauCeti.representativeStarSubalgebra ℂ G)
            (representativeHaarFunctional G).toLinearMap)))
    have hR : ∀ z, R z = ∫ x : G, TauCeti.representativeTensorEval ℂ G z (x, y)
        ∂TauCeti.haarProb G := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        dsimp only [R, ev, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, Submodule.coe_subtype]
        simp only [TauCeti.representativeTensorEval_tmul]
        change (representativeHaarFunctional G a • (b : C(G, ℂ))) y = _
        rw [ContinuousMap.smul_apply, smul_eq_mul, representativeHaarFunctional_apply,
          ← integral_mul_const]
      | add u v hu hv =>
        have hcont (w : TauCeti.representativeStarSubalgebra ℂ G ⊗[ℂ]
            TauCeti.representativeStarSubalgebra ℂ G) :
            Integrable (fun x : G ↦ TauCeti.representativeTensorEval ℂ G w (x, y))
              (TauCeti.haarProb G) :=
          ((TauCeti.representativeTensorEval ℂ G w).continuous.comp
            (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        rw [map_add, hu, hv, ← integral_add (hcont u) (hcont v)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp
    change R (Coalgebra.comul (R := ℂ) f) = _
    rw [hR, TauCeti.coalgebra_comul_eq_representativeComul, AlgHom.toLinearMap_apply]
    have hpt : ∀ x : G,
        TauCeti.representativeTensorEval ℂ G (TauCeti.representativeComul ℂ G f) (x, y) =
          (f : C(G, ℂ)) (x * y) :=
      fun x ↦ TauCeti.representativeTensorEval_representativeComul f x y
    simp_rw [hpt, integral_mul_right_eq_self]
    simp [representativeHaarFunctional_apply]

/-- For every compact topological group `G` (with Borel structure), `representativeHaarFunctional G`
is a Woronowicz Haar state on `TauCeti.representativeStarSubalgebra ℂ G`. -/
theorem isHaarState_representativeHaarFunctional :
    (representativeHaarFunctional G).IsHaarState :=
  ⟨representativeHaarFunctional_one, isTwoSidedInvariantIntegral_representativeHaarFunctional⟩

/-- For every compact topological group `G` (with Borel structure),
`TauCeti.representativeStarSubalgebra ℂ G` is an algebraic compact quantum group
(`HopfAlgebra.HasHaarState`). -/
theorem hasHaarState_representativeStarSubalgebra :
    HopfAlgebra.HasHaarState (TauCeti.representativeStarSubalgebra ℂ G) :=
  ⟨representativeHaarFunctional G, isHaarState_representativeHaarFunctional⟩

/-- Antipode invariance of `representativeHaarFunctional G`: `h_G(S f) = h_G(f)`. -/
@[grind =]
theorem representativeHaarFunctional_antipode (f : TauCeti.representativeStarSubalgebra ℂ G) :
    representativeHaarFunctional G (HopfAlgebra.antipode ℂ f) =
      representativeHaarFunctional G f := by
  let _ : (TauCeti.haarProb G).IsInvInvariant := TauCeti.isInvInvariant_haarProb G
  simp only [representativeHaarFunctional_apply,
    TauCeti.hopfAlgebra_antipode_apply_representativeStarSubalgebra,
    TauCeti.coe_representativeAntipode_apply]
  exact integral_inv_eq_self (fun g : G ↦ (f : C(G, ℂ)) g) (TauCeti.haarProb G)

/-- Faithfulness of the Haar state `representativeHaarFunctional G`:
`h_G(f* * f) = 0 ↔ f = 0`. -/
theorem representativeHaarFunctional_star_mul_self_eq_zero_iff
    (f : TauCeti.representativeStarSubalgebra ℂ G) :
    representativeHaarFunctional G (star f * f) = 0 ↔ f = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hcoe_fn : ((f : C(G, ℂ)) : G → ℂ) ≠ 0 :=
      fun h ↦ hne (Subtype.ext (DFunLike.coe_injective h))
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hcoe_fn
    have hnorm_pos : 0 < Complex.normSq ((f : C(G, ℂ)) x₀) := Complex.normSq_pos.mpr hx₀
    let U : Set G := {g : G | 0 < Complex.normSq ((f : C(G, ℂ)) g)}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (Complex.continuous_normSq.comp (f : C(G, ℂ)).continuous)
    have hU_ne : U.Nonempty := ⟨x₀, hnorm_pos⟩
    have hμU : 0 < TauCeti.haarProb G U :=
      pos_iff_ne_zero.mpr ((TauCeti.isHaarMeasure_haarProb G).open_pos U hU_open hU_ne)
    have hint_eq : ∫ g : G, Complex.normSq ((f : C(G, ℂ)) g) ∂TauCeti.haarProb G = 0 := by
      have hint : ∀ g : G,
          ((star f * f : TauCeti.representativeStarSubalgebra ℂ G) : C(G, ℂ)) g =
            ((Complex.normSq ((f : C(G, ℂ)) g) : ℝ) : ℂ) := fun g ↦ by
        change star ((f : C(G, ℂ)) g) * (f : C(G, ℂ)) g = _
        rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      have h0' := h0
      rw [representativeHaarFunctional_apply] at h0'
      simp_rw [hint] at h0'
      rw [integral_complex_ofReal] at h0'
      exact Complex.ofReal_eq_zero.mp h0'
    have hae : ∀ᵐ g ∂TauCeti.haarProb G, Complex.normSq ((f : C(G, ℂ)) g) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun g ↦ Complex.normSq_nonneg _)
        ((Complex.continuous_normSq.comp (f : C(G, ℂ)).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).mp hint_eq
    have hsub : U ⊆ {g : G | Complex.normSq ((f : C(G, ℂ)) g) ≠ 0} :=
      fun _ hg ↦ ne_of_gt hg
    have hzero : TauCeti.haarProb G U = 0 := measure_mono_null hsub (ae_iff.mp hae)
    exact hμU.ne' hzero
  · rintro rfl; simp

end HaarState

/-! ### 3. Peter–Weyl Uniform Density of `R(G)` in `C(G, 𝕜)` -/

section PeterWeylDensity

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- **Peter–Weyl uniform density (unitary matrix-coefficient span)**: for any compact topological
group `G`, the `𝕜`-span of finite-dimensional continuous unitary matrix coefficients is dense in
`C(G, 𝕜)` with respect to the supremum-norm topology. -/
theorem dense_unitaryMatrixCoeffSubmodule :
    Dense (unitaryMatrixCoeffSubmodule 𝕜 G : Set C(G, 𝕜)) := by
  rw [unitaryMatrixCoeffSubmodule_eq_representativeSubmodule]
  exact TauCeti.dense_representativeSubmodule 𝕜 G

/-- **Peter–Weyl uniform density (`⋆`-subalgebra form)**: `TauCeti.representativeStarSubalgebra 𝕜 G`
is dense in `C(G, 𝕜)`. -/
theorem dense_representativeStarSubalgebra :
    Dense (TauCeti.representativeStarSubalgebra 𝕜 G : Set C(G, 𝕜)) := by
  rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe,
    TauCeti.representativeStarSubalgebra_dense 𝕜 G, StarSubalgebra.coe_top]

/-- The subtype inclusion `TauCeti.representativeStarSubalgebra 𝕜 G → C(G, 𝕜)` has dense
range. -/
theorem denseRange_representativeSubtype :
    DenseRange (fun f : TauCeti.representativeStarSubalgebra 𝕜 G ↦ (f : C(G, 𝕜))) := by
  rw [DenseRange]
  have hr : Set.range (fun f : TauCeti.representativeStarSubalgebra 𝕜 G ↦ (f : C(G, 𝕜))) =
      (TauCeti.representativeStarSubalgebra 𝕜 G : Set C(G, 𝕜)) :=
    Subtype.range_coe
  rw [hr]
  exact dense_representativeStarSubalgebra

/-- **Peter–Weyl uniform `ε`-approximation in `C(G, 𝕜)`**: every continuous function `F : C(G, 𝕜)`
can be uniformly `ε`-approximated by an element of `TauCeti.representativeStarSubalgebra 𝕜 G`. -/
theorem peterWeyl_uniform_approx (F : C(G, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : TauCeti.representativeStarSubalgebra 𝕜 G, ‖F - (f : C(G, 𝕜))‖ < ε := by
  have hcl : closure (TauCeti.representativeStarSubalgebra 𝕜 G : Set C(G, 𝕜)) = Set.univ :=
    (dense_representativeStarSubalgebra (𝕜 := 𝕜) (G := G)).closure_eq
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (hcl ▸ Set.mem_univ F) ε hε
  exact ⟨⟨y, hy⟩, by simpa [dist_eq_norm] using hdist⟩

/-- **Peter–Weyl uniform `ε`-approximation by unitary matrix coefficients**: every `F : C(G, 𝕜)`
can be uniformly `ε`-approximated (and hence pointwise `ε`-approximated) by a finite `𝕜`-linear
combination of finite-dimensional continuous unitary matrix coefficients. -/
theorem peterWeyl_uniform_approx_unitary (F : C(G, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ unitaryMatrixCoeffSubmodule 𝕜 G, ‖F - f‖ < ε ∧ ∀ g : G, ‖F g - f g‖ < ε := by
  obtain ⟨f, hf⟩ := peterWeyl_uniform_approx F hε
  refine ⟨(f : C(G, 𝕜)),
    mem_representativeStarSubalgebra_iff_mem_unitaryMatrixCoeffSubmodule.mp f.2, hf, fun g ↦ ?_⟩
  exact (ContinuousMap.norm_coe_le_norm (F - (f : C(G, 𝕜))) g).trans_lt hf

/-- **Sequential Peter–Weyl uniform approximation**: every `F : C(G, 𝕜)` is the uniform limit of
a sequence in `TauCeti.representativeStarSubalgebra 𝕜 G`. -/
theorem peterWeyl_tendsto_seq (F : C(G, 𝕜)) :
    ∃ f : ℕ → TauCeti.representativeStarSubalgebra 𝕜 G,
      Tendsto (fun n ↦ (f n : C(G, 𝕜))) atTop (𝓝 F) := by
  choose f hf using fun n : ℕ ↦
    peterWeyl_uniform_approx F (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  exact (hf n).trans_le (hle.trans_lt (by simpa [one_div] using hN)).le

/-- **Peter–Weyl point separation**: on a compact `T1` (hence Hausdorff) topological group `G`,
`TauCeti.representativeStarSubalgebra 𝕜 G` separates points of `G`. -/
theorem peterWeyl_separatesPoints [T1Space G] {x y : G} (hxy : x ≠ y) :
    ∃ f : TauCeti.representativeStarSubalgebra 𝕜 G, (f : C(G, 𝕜)) x ≠ (f : C(G, 𝕜)) y := by
  obtain ⟨F, hF, hne⟩ := TauCeti.representativeStarSubalgebra_separatesPoints (𝕜 := 𝕜) x y hxy
  exact ⟨⟨F, hF⟩, hne⟩

/-- **Peter–Weyl uniform approximation from an irreducible unitary skeleton**: for any irreducible
unitary skeleton `models` of `G` over `𝕜` (`ℝ` or `ℂ`), every `F : C(G, 𝕜)` can be uniformly
`ε`-approximated by a finite `𝕜`-linear combination of matrix coefficients of the irreducible
unitary models `models i`. -/
theorem peterWeyl_uniform_approx_irrepSkeleton {ι : Type*}
    {models : ι → TauCeti.IrrepModel 𝕜 G} (hskel : TauCeti.IsIrrepSkeleton models)
    (F : C(G, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ TauCeti.modelSubmodule models, ‖F - f‖ < ε := by
  have hcl : closure (TauCeti.modelSubmodule models : Set C(G, 𝕜)) = Set.univ :=
    (hskel.dense_modelSubmodule (G := G)).closure_eq
  obtain ⟨f, hf, hdist⟩ := Metric.mem_closure_iff.mp (hcl ▸ Set.mem_univ F) ε hε
  exact ⟨f, hf, by simpa [dist_eq_norm] using hdist⟩

end PeterWeylDensity

/-! ### 4. Coordinate Hopf `*`-Algebra on `U(2)` and Counterexamples -/

section Witnesses

/-- The `(i, j)`-th matrix coordinate function `U ↦ U_{i, j}` on `Matrix.unitaryGroup (Fin 2) ℂ`,
bundled as an element of the unitary representative Hopf `*`-algebra `R_ℂ(U(2))`. -/
@[expose]
noncomputable def u2Entry (i j : Fin 2) :
    TauCeti.representativeStarSubalgebra ℂ (Matrix.unitaryGroup (Fin 2) ℂ) :=
  ⟨⟨fun U ↦ (U : Matrix (Fin 2) (Fin 2) ℂ) i j,
    (continuous_apply_apply i j).comp continuous_subtype_val⟩, by
    let e : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] (Fin 2 → ℂ) := EuclideanSpace.equiv (Fin 2) ℂ
    let act : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      { toFun U := e.symm.toContinuousLinearMap.comp
          ((Matrix.mulVecLin U).toContinuousLinearMap.comp e.toContinuousLinearMap)
        map_add' U V := by
          ext x k
          simp [e]
        map_smul' c U := by
          ext x k
          simp [e] }
    let π : ContRepresentation ℂ (Matrix.unitaryGroup (Fin 2) ℂ) (EuclideanSpace ℂ (Fin 2)) :=
      ContRepresentation.ofMonoidHom
        { toFun U := act (U : Matrix (Fin 2) (Fin 2) ℂ)
          map_one' := by
            ext x k
            simp [act, e]
          map_mul' U V := by
            ext x k
            change (((U : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
                x.ofLp) k =
              ((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((V : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x.ofLp)) k
            rw [Matrix.mulVec_mulVec] }
    have hπ : Continuous π :=
      (LinearMap.continuous_of_finiteDimensional act).comp continuous_subtype_val
    have heq : (⟨fun U ↦ (U : Matrix (Fin 2) (Fin 2) ℂ) i j,
          (continuous_apply_apply i j).comp continuous_subtype_val⟩ :
            C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) =
        star (ContRepresentation.matrixCoeff π hπ (EuclideanSpace.basisFun (Fin 2) ℂ j)
          (EuclideanSpace.basisFun (Fin 2) ℂ i)) := by
      ext U
      have happly : WithLp.ofLp (π U (EuclideanSpace.basisFun (Fin 2) ℂ j)) =
          (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            WithLp.ofLp (EuclideanSpace.basisFun (Fin 2) ℂ j) := rfl
      rw [ContinuousMap.star_apply, ContRepresentation.matrixCoeff_apply,
        RCLike.star_def, inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, happly]
      simp [EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq, TauCeti.mem_representativeStarSubalgebra_iff]
    exact TauCeti.star_mem_representativeSubmodule
      (TauCeti.matrixCoeff_mem_representativeSubmodule _ _ _ _)⟩

/-- Pointwise matrix-entry evaluation `(u2Entry i j : C(U(2), ℂ)) U = U_{i, j}`. -/
@[simp, grind =]
theorem coe_u2Entry_apply (i j : Fin 2) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (u2Entry i j : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) U =
      (U : Matrix (Fin 2) (Fin 2) ℂ) i j :=
  rfl

/-- Matrix comultiplication law in `R_ℂ(U(2))`: `Δ(u_{i,j}) = ∑ k, u_{i,k} ⊗ₜ u_{k,j}`. -/
theorem comul_u2Entry (i j : Fin 2) :
    Coalgebra.comul (R := ℂ) (u2Entry i j) = ∑ k : Fin 2, u2Entry i k ⊗ₜ[ℂ] u2Entry k j := by
  rw [TauCeti.coalgebra_comul_apply_representativeStarSubalgebra]
  refine TauCeti.representativeComul_eq_of_tensorEval_eq fun U V ↦ ?_
  rw [map_sum]
  change ∑ k : Fin 2, TauCeti.representativeTensorEval ℂ (Matrix.unitaryGroup (Fin 2) ℂ)
      (u2Entry i k ⊗ₜ[ℂ] u2Entry k j) (U, V) =
    (u2Entry i j : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) (U * V)
  simp only [TauCeti.representativeTensorEval_tmul, coe_u2Entry_apply]
  change ∑ k : Fin 2, (U : Matrix (Fin 2) (Fin 2) ℂ) i k * (V : Matrix (Fin 2) (Fin 2) ℂ) k j =
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)) i j
  rw [Matrix.mul_apply]

/-- Counit evaluation on `R_ℂ(U(2))` coordinates: `ε(u_{i,j}) = δ_{i,j}`. -/
@[grind =]
theorem counit_u2Entry (i j : Fin 2) :
    Coalgebra.counit (R := ℂ) (u2Entry i j) = if i = j then 1 else 0 := by
  rw [TauCeti.coalgebra_counit_apply_representativeStarSubalgebra,
    TauCeti.representativeCounit_apply, coe_u2Entry_apply, OneMemClass.coe_one, Matrix.one_apply]

/-- Antipode conjugate-transpose law on `R_ℂ(U(2))`: `S(u_{i,j}) = star (u_{j,i})`. -/
@[grind =]
theorem antipode_u2Entry (i j : Fin 2) :
    HopfAlgebra.antipode ℂ (u2Entry i j) = star (u2Entry j i) := by
  ext U
  rw [TauCeti.hopfAlgebra_antipode_apply_representativeStarSubalgebra,
    TauCeti.coe_representativeAntipode_apply]
  change (u2Entry i j : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) U⁻¹ =
    star ((u2Entry j i : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) U)
  rw [coe_u2Entry_apply, coe_u2Entry_apply]
  rfl

/-- The coordinate function `u2Entry 0 1` in `R_ℂ(U(2))` is not a scalar multiple of `1`. -/
theorem u2Entry_zero_one_ne_algebraMap (c : ℂ) :
    u2Entry 0 1 ≠ algebraMap ℂ
      (TauCeti.representativeStarSubalgebra ℂ (Matrix.unitaryGroup (Fin 2) ℂ)) c := by
  intro h
  have h1 := congrArg (fun f : TauCeti.representativeStarSubalgebra ℂ
      (Matrix.unitaryGroup (Fin 2) ℂ) ↦ (f : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) 1) h
  simp only [coe_u2Entry_apply, OneMemClass.coe_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h1
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.submatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) (Equiv.swap 0 1) id
  have hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  have h2 := congrArg (fun f : TauCeti.representativeStarSubalgebra ℂ
      (Matrix.unitaryGroup (Fin 2) ℂ) ↦ (f : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) ⟨S, hS⟩) h
  have hS01 : S 0 1 = 1 := by simp [S, Matrix.one_apply]
  have hc : (algebraMap ℂ (TauCeti.representativeStarSubalgebra ℂ
      (Matrix.unitaryGroup (Fin 2) ℂ)) c : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) 1 = c := rfl
  have hc' : (algebraMap ℂ (TauCeti.representativeStarSubalgebra ℂ
      (Matrix.unitaryGroup (Fin 2) ℂ)) c : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) ⟨S, hS⟩ = c := rfl
  rw [hc] at h1
  rw [coe_u2Entry_apply] at h2
  change S 0 1 = _ at h2
  rw [hS01, hc', ← h1] at h2
  exact one_ne_zero h2

private noncomputable def multiplicativeRealUnipotentRep :
    ContRepresentation ℂ (Multiplicative ℝ) (EuclideanSpace ℂ (Fin 2)) :=
  ContRepresentation.ofMonoidHom
    { toFun t := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        !![1, ((Multiplicative.toAdd t : ℝ) : ℂ); 0, 1]
      map_one' := by
        have h : (!![1, (0 : ℂ); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        simp only [toAdd_one, Complex.ofReal_zero]
        rw [h, map_one]
      map_mul' s t := by
        have hmul : (!![1, ((Multiplicative.toAdd (s * t) : ℝ) : ℂ); 0, 1] :
              Matrix (Fin 2) (Fin 2) ℂ) =
            !![1, ((Multiplicative.toAdd s : ℝ) : ℂ); 0, 1] *
              !![1, ((Multiplicative.toAdd t : ℝ) : ℂ); 0, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [toAdd_mul, add_comm]
        rw [hmul, map_mul] }

private lemma continuous_multiplicativeRealUnipotentRep :
    Continuous multiplicativeRealUnipotentRep := by
  let e := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv
  have heq : ⇑multiplicativeRealUnipotentRep = fun t : Multiplicative ℝ ↦
      e.toContinuousLinearEquiv !![1, ((Multiplicative.toAdd t : ℝ) : ℂ); 0, 1] := rfl
  rw [heq]
  refine e.toContinuousLinearEquiv.continuous.comp ?_
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp continuous_toAdd
  · exact continuous_const
  · exact continuous_const

/-- On the non-compact topological group `Multiplicative ℝ`,
`unitaryMatrixCoeffSubmodule ℂ (Multiplicative ℝ)` is strictly smaller than
`TauCeti.representativeSubmodule ℂ (Multiplicative ℝ)`: the unbounded coordinate `t ↦ (t : ℂ)` of
the `2`-dimensional unipotent representation belongs to `representativeSubmodule` but not to
`unitaryMatrixCoeffSubmodule`. -/
theorem unitaryMatrixCoeffSubmodule_ne_representativeSubmodule_multiplicativeReal :
    unitaryMatrixCoeffSubmodule ℂ (Multiplicative ℝ) ≠
      TauCeti.representativeSubmodule ℂ (Multiplicative ℝ) := by
  let f : C(Multiplicative ℝ, ℂ) :=
    ContRepresentation.matrixCoeff multiplicativeRealUnipotentRep
      continuous_multiplicativeRealUnipotentRep
      (EuclideanSpace.basisFun (Fin 2) ℂ 1) (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  have hf_rep : f ∈ TauCeti.representativeSubmodule ℂ (Multiplicative ℝ) :=
    TauCeti.matrixCoeff_mem_representativeSubmodule _ _ _ _
  have hf_val (t : Multiplicative ℝ) : f t = ((Multiplicative.toAdd t : ℝ) : ℂ) := by
    have happly : WithLp.ofLp
          (multiplicativeRealUnipotentRep t (EuclideanSpace.basisFun (Fin 2) ℂ 1)) =
        (!![1, ((Multiplicative.toAdd t : ℝ) : ℂ); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          WithLp.ofLp (EuclideanSpace.basisFun (Fin 2) ℂ 1) := rfl
    rw [ContRepresentation.matrixCoeff_apply, EuclideanSpace.inner_eq_star_dotProduct, happly]
    simp [EuclideanSpace.basisFun_apply, dotProduct]
  have hf_not : f ∉ unitaryMatrixCoeffSubmodule ℂ (Multiplicative ℝ) := by
    intro hmem
    unfold unitaryMatrixCoeffSubmodule at hmem
    have hbdd : ∃ C : ℝ, ∀ t : Multiplicative ℝ, ‖(f : C(Multiplicative ℝ, ℂ)) t‖ ≤ C := by
      refine Submodule.span_induction ?_ ⟨0, fun _ ↦ by simp⟩ ?_ ?_ hmem
      · rintro _ ⟨n, π, hπ, hu, v, w, rfl⟩
        refine ⟨‖v‖ * ‖w‖, fun t ↦ ?_⟩
        rw [ContRepresentation.matrixCoeff_apply]
        exact hu.norm_inner_map_le t v w
      · rintro g₁ g₂ _ _ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
        exact ⟨C₁ + C₂, fun t ↦ (norm_add_le _ _).trans (add_le_add (hC₁ t) (hC₂ t))⟩
      · rintro c g _ ⟨C, hC⟩
        exact ⟨‖c‖ * C, fun t ↦ by
          simpa [ContinuousMap.smul_apply, norm_smul] using
            mul_le_mul_of_nonneg_left (hC t) (norm_nonneg c)⟩
    obtain ⟨C, hC⟩ := hbdd
    obtain ⟨m, hm⟩ := exists_nat_gt C
    have hm' := hC (Multiplicative.ofAdd (m : ℝ))
    rw [hf_val] at hm'
    simp only [toAdd_ofAdd, Complex.norm_real, Real.norm_natCast] at hm'
    exact hm.not_ge hm'
  intro heq
  exact hf_not (heq ▸ hf_rep)

private lemma fourier_coeff_eventually_zero_of_mem_representativeSubmodule
    {f : C(Multiplicative (AddCircle (1 : ℝ)), ℂ)}
    (hf : f ∈ TauCeti.representativeSubmodule ℂ (Multiplicative (AddCircle (1 : ℝ)))) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ∫ x : Multiplicative (AddCircle (1 : ℝ)),
        f x * star (fourier (T := (1 : ℝ)) (k : ℤ) (Multiplicative.toAdd x))
        ∂TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ))) = 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let S : Submodule ℂ C(Multiplicative (AddCircle (1 : ℝ)), ℂ) :=
    { carrier := {g | ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        ∫ x : Multiplicative (AddCircle (1 : ℝ)),
          g x * star (fourier (T := (1 : ℝ)) (k : ℤ) (Multiplicative.toAdd x))
          ∂TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ))) = 0}
      zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
      add_mem' := by
        rintro g₁ g₂ ⟨N₁, h1⟩ ⟨N₂, h2⟩
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        have hint (g : C(Multiplicative (AddCircle (1 : ℝ)), ℂ)) :
            Integrable (fun x ↦ g x * star (fourier (T := (1 : ℝ)) (k : ℤ)
              (Multiplicative.toAdd x)))
              (TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ)))) :=
          (g.continuous.mul (continuous_star.comp ((fourier (T := (1 : ℝ)) (k : ℤ)).continuous.comp
            continuous_toAdd))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        have hadd : (fun x ↦ (g₁ + g₂) x *
              star (fourier (T := (1 : ℝ)) (k : ℤ) (Multiplicative.toAdd x))) =
            (fun x ↦ g₁ x * star (fourier (T := (1 : ℝ)) (k : ℤ) (Multiplicative.toAdd x)) +
              g₂ x * star (fourier (T := (1 : ℝ)) (k : ℤ) (Multiplicative.toAdd x))) := by
          ext x; simp [add_mul]
        rw [hadd, integral_add (hint g₁) (hint g₂), h1 k ((le_max_left N₁ N₂).trans hk),
          h2 k ((le_max_right N₁ N₂).trans hk), add_zero]
      smul_mem' := by
        rintro c g ⟨N, hg⟩
        refine ⟨N, fun k hk ↦ ?_⟩
        have hsmul : (fun x ↦ (c • g) x *
              star (fourier (T := (1 : ℝ)) (k : ℤ) (Multiplicative.toAdd x))) =
            (fun x ↦ c * (g x *
              star (fourier (T := (1 : ℝ)) (k : ℤ) (Multiplicative.toAdd x)))) := by
          ext x; simp [mul_assoc]
        rw [hsmul, integral_const_mul, hg k hk, mul_zero] }
  have hle : TauCeti.representativeSubmodule ℂ (Multiplicative (AddCircle (1 : ℝ))) ≤ S := by
    rw [TauCeti.representativeSubmodule_eq_span, Submodule.span_le]
    intro g hg
    rw [Set.mem_ofPred_eq, TauCeti.isRepresentative_iff_exists_isUnitary] at hg
    obtain ⟨d, π, hπ, hunit, v, w, rfl⟩ := hg
    obtain ⟨m, U, hirr, -, hint, -⟩ := hunit.exists_orthogonal_irreducible_decomposition
    have hsub (r : Fin m) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        ∀ x y : (U r).toSubmodule,
          ∫ z : Multiplicative (AddCircle (1 : ℝ)),
            ContRepresentation.matrixCoeff
                (ContRepresentation.subrepresentation π (U r).toSubmodule
                  fun g z hz ↦ (U r).apply_mem_toSubmodule g hz)
                (ContRepresentation.continuous_subrepresentation
                  (hW := fun g z hz ↦ (U r).apply_mem_toSubmodule g hz) hπ) x y z *
              star (fourier (T := (1 : ℝ)) (k : ℤ) (Multiplicative.toAdd z))
            ∂TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ))) = 0 := by
      have hU : ∀ g, ∀ z ∈ (U r).toSubmodule, π g z ∈ (U r).toSubmodule :=
        fun g z hz ↦ (U r).apply_mem_toSubmodule g hz
      let πr := ContRepresentation.subrepresentation π (U r).toSubmodule hU
      have hπr : Continuous πr := ContRepresentation.continuous_subrepresentation (hW := hU) hπ
      have hirr' : πr.toRepresentation.IsIrreducible := by
        rw [ContRepresentation.toRepresentation_subrepresentation]; exact hirr r
      obtain ⟨nr, -, hnr_uniq⟩ :=
        ContRepresentation.existsUnique_nonempty_equiv_fourierRep (T := (1 : ℝ)) πr hπr hirr'
      refine ⟨nr.natAbs + 1, fun k hk x y ↦ ?_⟩
      have hne_neg : (- (k : ℤ)) ≠ nr := by
        intro heq
        have hnat : (- (k : ℤ)).natAbs = k := by simp
        rw [heq] at hnat
        omega
      have hempty : IsEmpty (πr.Equiv (TauCeti.fourierRep (1 : ℝ) (-(k : ℤ)))) := by
        refine ⟨fun e ↦ hne_neg (hnr_uniq (-(k : ℤ)) ⟨e⟩)⟩
      have horth := ContRepresentation.schur_orthogonality πr hπr
        (TauCeti.fourierRep (1 : ℝ) (-(k : ℤ))) (TauCeti.continuous_fourierRep (1 : ℝ) (-(k : ℤ)))
        (TauCeti.isUnitary_fourierRep (1 : ℝ) (-(k : ℤ))) hirr'
        (TauCeti.isIrreducible_fourierRep (1 : ℝ) (-(k : ℤ))) hempty x y (1 : ℂ) (1 : ℂ)
      have hinner_eq :
          ⟪πr.matrixCoeffLp hπr x y,
            (TauCeti.fourierRep (1 : ℝ) (-(k : ℤ))).matrixCoeffLp
              (TauCeti.continuous_fourierRep (1 : ℝ) (-(k : ℤ))) 1 1⟫_ℂ =
          starRingEnd ℂ (∫ z : Multiplicative (AddCircle (1 : ℝ)),
            ContRepresentation.matrixCoeff πr hπr x y z *
              star (fourier (T := (1 : ℝ)) (k : ℤ) (Multiplicative.toAdd z))
            ∂TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ)))) := by
        rw [ContRepresentation.matrixCoeffLp_def, ContRepresentation.matrixCoeffLp_def,
          L2.inner_def]
        rw [← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
            (TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ)))) (𝕜 := ℂ)
            (ContRepresentation.matrixCoeff πr hπr x y),
          ContinuousMap.coeFn_toLp (p := 2)
            (TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ)))) (𝕜 := ℂ)
            (ContRepresentation.matrixCoeff (TauCeti.fourierRep (1 : ℝ) (-(k : ℤ)))
              (TauCeti.continuous_fourierRep (1 : ℝ) (-(k : ℤ))) 1 1)] with z hz1 hz2
        rw [hz1, hz2, ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply,
          TauCeti.fourierRep_apply, RCLike.inner_apply',
          ← ContRepresentation.matrixCoeff_apply πr hπr x y z]
        have hfc : ⟪fourier (T := (1 : ℝ)) (-(k : ℤ)) (Multiplicative.toAdd z) * (1 : ℂ),
            (1 : ℂ)⟫_ℂ = fourier (T := (1 : ℝ)) (k : ℤ) (Multiplicative.toAdd z) := by
          rw [mul_one, RCLike.inner_apply', mul_one, fourier_neg, starRingEnd_self_apply]
        rw [hfc, map_mul, ← RCLike.star_def, star_star]
      have h0 := congrArg (starRingEnd ℂ) (hinner_eq.symm.trans horth)
      simpa using h0
    choose N_r hN_r using hsub
    change ContRepresentation.matrixCoeff π hπ v w ∈ S
    have hsub_mem : ∀ r : Fin m, ∀ x ∈ (U r).toSubmodule, ∀ y : EuclideanSpace ℂ (Fin d),
        ContRepresentation.matrixCoeff π hπ x y ∈ S := fun r x hx y ↦ by
      have hU : ∀ g, ∀ z ∈ (U r).toSubmodule, π g z ∈ (U r).toSubmodule :=
        fun g z hz ↦ (U r).apply_mem_toSubmodule g hz
      have hproj : ContRepresentation.matrixCoeff π hπ x y =
          ContRepresentation.matrixCoeff π hπ x ((U r).toSubmodule.starProjection y) := by
        ext g
        rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply]
        calc ⟪π g x, y⟫_ℂ = ⟪(U r).toSubmodule.starProjection (π g x), y⟫_ℂ := by
              rw [Submodule.starProjection_eq_self_iff.2 (hU g x hx)]
          _ = ⟪π g x, (U r).toSubmodule.starProjection y⟫_ℂ :=
              Submodule.inner_starProjection_left_eq_right _ _ _
      rw [hproj, ← ContRepresentation.matrixCoeff_subrepresentation (π := π) (hπ := hπ) hU
        (⟨x, hx⟩ : (U r).toSubmodule)
        ⟨(U r).toSubmodule.starProjection y, (U r).toSubmodule.starProjection_apply_mem y⟩]
      exact ⟨N_r r, fun k hk ↦ hN_r r k hk _ _⟩
    let S_V : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
      { carrier := {x | ∀ y, ContRepresentation.matrixCoeff π hπ x y ∈ S}
        add_mem' := fun ha hb y ↦ by
          rw [ContRepresentation.matrixCoeff_add_left]; exact S.add_mem (ha y) (hb y)
        zero_mem' := fun y ↦ by rw [ContRepresentation.matrixCoeff_zero_left]; exact S.zero_mem
        smul_mem' := fun c _ ha y ↦ by
          rw [ContRepresentation.matrixCoeff_smul_left]
          exact S.smul_mem (starRingEnd ℂ c) (ha y) }
    have hle_V : ∀ r : Fin m, (U r).toSubmodule ≤ S_V := fun r x hx y ↦ hsub_mem r x hx y
    exact (hint.submodule_iSup_eq_top ▸ iSup_le hle_V) Submodule.mem_top w
  exact hle hf

/-- Negative strict-inclusion witness: on the compact circle group
`Multiplicative (AddCircle (1 : ℝ))`, Peter–Weyl uniform density is strictly topological, i.e.
`TauCeti.representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ))) ≠ ⊤`. -/
theorem representativeStarSubalgebra_ne_top_circle :
    TauCeti.representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ))) ≠ ⊤ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let term : ℕ → Multiplicative (AddCircle (1 : ℝ)) → ℂ := fun n x ↦
    ((2 : ℝ)⁻¹ ^ n : ℂ) * fourier (T := (1 : ℝ)) (n : ℤ) (Multiplicative.toAdd x)
  have hcont_term (n : ℕ) : Continuous (term n) :=
    continuous_const.mul ((fourier (T := (1 : ℝ)) (n : ℤ)).continuous.comp continuous_toAdd)
  have hnorm_term (n : ℕ) (x : Multiplicative (AddCircle (1 : ℝ))) :
      ‖term n x‖ ≤ (2 : ℝ)⁻¹ ^ n := by
    simp only [term, norm_mul, norm_pow, fourier_apply, Circle.norm_coe, mul_one]
    norm_num
  have hsum_geom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  let F : C(Multiplicative (AddCircle (1 : ℝ)), ℂ) :=
    ⟨fun x ↦ ∑' n : ℕ, term n x, continuous_tsum hcont_term hsum_geom hnorm_term⟩
  intro htop
  have hmem : F ∈ TauCeti.representativeSubmodule ℂ (Multiplicative (AddCircle (1 : ℝ))) :=
    (TauCeti.mem_representativeStarSubalgebra_iff).mp (htop ▸ StarSubalgebra.mem_top)
  obtain ⟨N, hN⟩ := fourier_coeff_eventually_zero_of_mem_representativeSubmodule hmem
  let μ := TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ)))
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.isProbabilityMeasure_haarProb (Multiplicative (AddCircle (1 : ℝ)))
  have hsum_x (x : Multiplicative (AddCircle (1 : ℝ))) : Summable (fun n : ℕ ↦ term n x) :=
    hsum_geom.of_norm_bounded fun n ↦ hnorm_term n x
  have hprod_eq (x : Multiplicative (AddCircle (1 : ℝ))) :
      F x * star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x)) =
        ∑' n : ℕ, term n x * star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x)) :=
    ((hsum_x x).tsum_mul_right _).symm
  have hae (n : ℕ) : AEStronglyMeasurable
      (fun x ↦ term n x * star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x))) μ :=
    ((hcont_term n).mul (continuous_star.comp
      ((fourier (T := (1 : ℝ)) (N : ℤ)).continuous.comp continuous_toAdd))).aestronglyMeasurable
  have hle_enorm :
      ∑' n : ℕ, ∫⁻ x, ‖term n x *
          star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x))‖ₑ ∂μ ≠ ⊤ := by
    have hbound (n : ℕ) :
        ∫⁻ x, ‖term n x *
            star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x))‖ₑ ∂μ ≤
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
      calc ∫⁻ x, ‖term n x *
              star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x))‖ₑ ∂μ
          ≤ ∫⁻ _, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) ∂μ := by
            refine lintegral_mono fun x ↦ ?_
            rw [← ofReal_norm, norm_mul, norm_star, fourier_apply, Circle.norm_coe, mul_one]
            exact ENNReal.ofReal_le_ofReal (hnorm_term n x)
        _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by simp [measure_univ]
    have htsum_ne_top : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_geom]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htsum_ne_top (tsum_le_tsum hbound)
  have hint_F :
      ∫ x, F x * star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x)) ∂μ =
        ∑' n : ℕ, ∫ x, term n x *
          star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x)) ∂μ := by
    simp_rw [hprod_eq]
    exact integral_tsum hae hle_enorm
  have hterm_int (n : ℕ) :
      ∫ x, term n x * star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x)) ∂μ =
        if n = N then ((2 : ℝ)⁻¹ ^ N : ℂ) else 0 := by
    have hpt : (fun x ↦ term n x *
          star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x))) =
        (fun x ↦ ((2 : ℝ)⁻¹ ^ n : ℂ) *
          (fourier (T := (1 : ℝ)) (n : ℤ) (Multiplicative.toAdd x) *
            star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x)))) := by
      ext x; simp only [term, mul_assoc]
    rw [hpt, integral_const_mul]
    have hinner :
        ∫ x, fourier (T := (1 : ℝ)) (n : ℤ) (Multiplicative.toAdd x) *
            star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x)) ∂μ =
          ⟪(TauCeti.fourierRep (1 : ℝ) (N : ℤ)).characterLp
              (TauCeti.continuous_fourierRep (1 : ℝ) (N : ℤ)),
            (TauCeti.fourierRep (1 : ℝ) (n : ℤ)).characterLp
              (TauCeti.continuous_fourierRep (1 : ℝ) (n : ℤ))⟫_ℂ := by
      rw [ContRepresentation.characterLp_def, ContRepresentation.characterLp_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℂ)
          ((TauCeti.fourierRep (1 : ℝ) (N : ℤ)).character
            (TauCeti.continuous_fourierRep (1 : ℝ) (N : ℤ))),
        ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℂ)
          ((TauCeti.fourierRep (1 : ℝ) (n : ℤ)).character
            (TauCeti.continuous_fourierRep (1 : ℝ) (n : ℤ)))] with x hx1 hx2
      rw [hx1, hx2, TauCeti.character_fourierRep, TauCeti.character_fourierRep, RCLike.inner_apply',
        ← RCLike.star_def, mul_comm]
      rfl
    rw [hinner, TauCeti.inner_characterLp_fourierRep (1 : ℝ) (N : ℤ) (n : ℤ)]
    by_cases h : n = N
    · subst h; simp
    · have hne : (N : ℤ) ≠ (n : ℤ) := fun heq ↦ h (Int.ofNat.inj heq.symm)
      simp [hne, h]
  have hsum_val :
      (∑' n : ℕ, ∫ x, term n x *
          star (fourier (T := (1 : ℝ)) (N : ℤ) (Multiplicative.toAdd x)) ∂μ) =
        ((2 : ℝ)⁻¹ ^ N : ℂ) := by
    simp_rw [hterm_int]
    exact tsum_ite_eq N _
  have hzero := hN N le_rfl
  rw [hint_F, hsum_val] at hzero
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
  have hne : ((2 : ℝ)⁻¹ ^ N : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  exact hne hzero

end Witnesses

end PaperLib.RepresentationTheory.Compact
