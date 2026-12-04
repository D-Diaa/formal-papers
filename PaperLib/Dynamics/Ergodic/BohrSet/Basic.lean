module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.ZMod

/-!
# Bohr Sets, Aperiodic $\mathrm{Bohr}_0$ Sets, and Irrational Rotations

Bohr sets, aperiodic Bohr sets, and aperiodic $\mathrm{Bohr}_0$ sets in $\mathbb{Z}^N$
(`Fin N → ℤ`) and $\mathbb{Z}$ via dense homomorphisms into compact Hausdorff second-countable
topological additive abelian groups with normalized Haar probability measure, together with
negation invariance, difference-set containment ($C - C \subseteq B$), finite Cartesian products,
irrational rotations on `AddCircle (1 : ℝ)`, and separation and properness witnesses.

In this file, `IsBohrSet` (and hence `IsAperiodicBohrSet` and `IsAperiodicBohrZeroSet`) enforces
the Haar zero-boundary / continuity-set condition `m_K (closure U) = m_K U` on the defining open
set `U ⊆ K`. This is strictly stronger than the general open-preimage definition of Bohr sets in
the references below, where the zero-boundary condition is not always required.

## Main definitions

- `PaperLib.Dynamics.IsBohrSet`, `PaperLib.Dynamics.IsAperiodicBohrSet`,
  `PaperLib.Dynamics.IsAperiodicBohrZeroSet`, `PaperLib.Dynamics.IsAperiodicBohrSetInt`,
  `PaperLib.Dynamics.IsAperiodicBohrZeroSetInt`
- `PaperLib.Dynamics.irrationalRotationHom`, `PaperLib.Dynamics.irrationalRotationPiHom`

## Main results

- `PaperLib.Dynamics.IsBohrSet.nonempty`, `PaperLib.Dynamics.IsBohrSet.infinite`,
  `PaperLib.Dynamics.IsBohrSet.infinite_of_ne_univ`,
  `PaperLib.Dynamics.IsAperiodicBohrSet.infinite`,
  `PaperLib.Dynamics.IsAperiodicBohrSetInt.infinite`,
  `PaperLib.Dynamics.IsBohrSet.comp_addEquiv`
- `PaperLib.Dynamics.IsBohrSet.neg`, `PaperLib.Dynamics.IsAperiodicBohrSet.neg`,
  `PaperLib.Dynamics.IsAperiodicBohrZeroSet.neg`,
  `PaperLib.Dynamics.IsAperiodicBohrZeroSet.exists_symm_sub_subset`,
  `PaperLib.Dynamics.IsAperiodicBohrZeroSetInt.exists_symm_sub_subset`
- `PaperLib.Dynamics.IsBohrSet.pi`, `PaperLib.Dynamics.IsAperiodicBohrSet.pi`,
  `PaperLib.Dynamics.IsAperiodicBohrZeroSet.pi`,
  `PaperLib.Dynamics.IsAperiodicBohrZeroSetInt.pi_const`
- `PaperLib.Dynamics.denseRange_irrationalRotationHom`,
  `PaperLib.Dynamics.denseRange_irrationalRotationPiHom`,
  `PaperLib.Dynamics.isAperiodicBohrSetInt_preimage_irrationalRotationHom`,
  `PaperLib.Dynamics.isAperiodicBohrZeroSetInt_preimage_irrationalRotationHom`,
  `PaperLib.Dynamics.isAperiodicBohrZeroSetInt_preimage_irrationalRotationHom_ball`,
  `PaperLib.Dynamics.isAperiodicBohrZeroSet_preimage_irrationalRotationPiHom`,
  `PaperLib.Dynamics.isAperiodicBohrZeroSet_preimage_irrationalRotationPiHom_ball`,
  `PaperLib.Dynamics.not_isBohrSet_empty`,
  `PaperLib.Dynamics.not_isAperiodicBohrSet_singleton`,
  `PaperLib.Dynamics.not_isAperiodicBohrSetInt_singleton`,
  `PaperLib.Dynamics.isBohrSet_even_int`,
  `PaperLib.Dynamics.not_isAperiodicBohrSetInt_even_int`,
  `PaperLib.Dynamics.exists_isAperiodicBohrSetInt_and_not_isAperiodicBohrZeroSetInt`,
  `PaperLib.Dynamics.exists_isAperiodicBohrZeroSetInt_ne_univ`,
  `PaperLib.Dynamics.exists_isAperiodicBohrZeroSet_ne_univ`

## References

- Terence Tao and Van H. Vu, *Additive Combinatorics*, Cambridge University Press (2006),
  DOI `10.1017/cbo9780511755149`.
- Harry Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*,
  Princeton University Press (1981), DOI `10.1515/9781400855162`.
- Vitaly Bergelson, Hillel Furstenberg, and Benjamin Weiss, *Piecewise-Bohr Sets of Integers and
  Combinatorial Number Theory*, Topics in Discrete Mathematics, Springer (2007), pp. 13–37,
  DOI `10.1007/3-540-33700-8_2`.
-/

public section

namespace PaperLib.Dynamics

open MeasureTheory TopologicalSpace
open scoped Pointwise Topology

section DefinitionsAndBasic

/-- A subset `E ⊆ Fin N → ℤ` is a *Bohr set* (in the zero-boundary / continuity-set sense) if
there exist a compact Hausdorff second-countable topological additive abelian group `K`, a
dense-range homomorphism `τ : (Fin N → ℤ) →+ K`, and a nonempty open set `U ⊆ K` with
`m_K (closure U) = m_K U` for `m_K = Measure.addHaarMeasure ⊤` such that `E = τ ⁻¹' U`.

The zero-boundary condition `m_K (closure U) = m_K U` is strictly stronger than the general
open-preimage Bohr set definition in Tao–Vu, Furstenberg, and Bergelson–Furstenberg–Weiss. -/
@[expose] def IsBohrSet {N : ℕ} (E : Set (Fin N → ℤ)) : Prop :=
  ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
    (_ : CompactSpace K) (_ : T2Space K) (_ : SecondCountableTopology K) (_ : MeasurableSpace K)
    (_ : BorelSpace K) (τ : (Fin N → ℤ) →+ K) (U : Set K),
    DenseRange τ ∧ U.Nonempty ∧ IsOpen U ∧
      Measure.addHaarMeasure (⊤ : PositiveCompacts K) (closure U) =
        Measure.addHaarMeasure ⊤ U ∧ E = τ ⁻¹' U

/-- A subset `E ⊆ Fin N → ℤ` is an *aperiodic Bohr set* if it is a Bohr set (including the
zero-boundary condition `m_K (closure U) = m_K U`) realized on a connected compact Hausdorff
second-countable topological additive abelian group `K`. -/
@[expose] def IsAperiodicBohrSet {N : ℕ} (E : Set (Fin N → ℤ)) : Prop :=
  ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
    (_ : CompactSpace K) (_ : T2Space K) (_ : SecondCountableTopology K) (_ : ConnectedSpace K)
    (_ : MeasurableSpace K) (_ : BorelSpace K) (τ : (Fin N → ℤ) →+ K) (U : Set K),
    DenseRange τ ∧ U.Nonempty ∧ IsOpen U ∧
      Measure.addHaarMeasure (⊤ : PositiveCompacts K) (closure U) =
        Measure.addHaarMeasure ⊤ U ∧ E = τ ⁻¹' U

/-- A subset `B ⊆ Fin N → ℤ` is an *aperiodic $\mathrm{Bohr}_0$ set* if it is an aperiodic Bohr
set (including the zero-boundary condition `m_K (closure U) = m_K U`) realized by a defining open
set `U` containing `0 : K`. -/
@[expose] def IsAperiodicBohrZeroSet {N : ℕ} (B : Set (Fin N → ℤ)) : Prop :=
  ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
    (_ : CompactSpace K) (_ : T2Space K) (_ : SecondCountableTopology K) (_ : ConnectedSpace K)
    (_ : MeasurableSpace K) (_ : BorelSpace K) (τ : (Fin N → ℤ) →+ K) (U : Set K),
    DenseRange τ ∧ (0 : K) ∈ U ∧ IsOpen U ∧
      Measure.addHaarMeasure (⊤ : PositiveCompacts K) (closure U) =
        Measure.addHaarMeasure ⊤ U ∧ B = τ ⁻¹' U

/-- A subset `E₀ ⊆ ℤ` is an *aperiodic Bohr set in $\mathbb{Z}$* if its preimage in `Fin 1 → ℤ`
under coordinate `0` projection is an aperiodic Bohr set. -/
@[expose] def IsAperiodicBohrSetInt (E₀ : Set ℤ) : Prop :=
  IsAperiodicBohrSet ((fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' E₀)

/-- A subset `B₀ ⊆ ℤ` is an *aperiodic $\mathrm{Bohr}_0$ set in $\mathbb{Z}$* if its preimage
in `Fin 1 → ℤ` under coordinate `0` projection is an aperiodic $\mathrm{Bohr}_0$ set. -/
@[expose] def IsAperiodicBohrZeroSetInt (B₀ : Set ℤ) : Prop :=
  IsAperiodicBohrZeroSet ((fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' B₀)

lemma isBohrSet_def {N : ℕ} (E : Set (Fin N → ℤ)) :
    IsBohrSet E = ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K)
      (_ : IsTopologicalAddGroup K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : SecondCountableTopology K) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (τ : (Fin N → ℤ) →+ K) (U : Set K), DenseRange τ ∧ U.Nonempty ∧ IsOpen U ∧
        Measure.addHaarMeasure (⊤ : PositiveCompacts K) (closure U) =
          Measure.addHaarMeasure ⊤ U ∧ E = τ ⁻¹' U := rfl

lemma isAperiodicBohrSet_def {N : ℕ} (E : Set (Fin N → ℤ)) :
    IsAperiodicBohrSet E = ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K)
      (_ : IsTopologicalAddGroup K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : SecondCountableTopology K) (_ : ConnectedSpace K) (_ : MeasurableSpace K)
      (_ : BorelSpace K) (τ : (Fin N → ℤ) →+ K) (U : Set K), DenseRange τ ∧ U.Nonempty ∧
        IsOpen U ∧ Measure.addHaarMeasure (⊤ : PositiveCompacts K) (closure U) =
          Measure.addHaarMeasure ⊤ U ∧ E = τ ⁻¹' U := rfl

lemma isAperiodicBohrZeroSet_def {N : ℕ} (B : Set (Fin N → ℤ)) :
    IsAperiodicBohrZeroSet B = ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K)
      (_ : IsTopologicalAddGroup K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : SecondCountableTopology K) (_ : ConnectedSpace K) (_ : MeasurableSpace K)
      (_ : BorelSpace K) (τ : (Fin N → ℤ) →+ K) (U : Set K), DenseRange τ ∧ (0 : K) ∈ U ∧
        IsOpen U ∧ Measure.addHaarMeasure (⊤ : PositiveCompacts K) (closure U) =
          Measure.addHaarMeasure ⊤ U ∧ B = τ ⁻¹' U := rfl

lemma isAperiodicBohrSetInt_def (E₀ : Set ℤ) :
    IsAperiodicBohrSetInt E₀ = IsAperiodicBohrSet ((fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' E₀) := rfl

lemma isAperiodicBohrZeroSetInt_def (B₀ : Set ℤ) :
    IsAperiodicBohrZeroSetInt B₀ = IsAperiodicBohrZeroSet ((fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' B₀) := rfl

lemma isBohrSet_iff {N : ℕ} {E : Set (Fin N → ℤ)} :
    IsBohrSet E ↔ ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K)
      (_ : IsTopologicalAddGroup K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : SecondCountableTopology K) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (τ : (Fin N → ℤ) →+ K) (U : Set K), DenseRange τ ∧ U.Nonempty ∧ IsOpen U ∧
        Measure.addHaarMeasure (⊤ : PositiveCompacts K) (closure U) =
          Measure.addHaarMeasure ⊤ U ∧ E = τ ⁻¹' U := Iff.rfl

lemma isAperiodicBohrSet_iff {N : ℕ} {E : Set (Fin N → ℤ)} :
    IsAperiodicBohrSet E ↔ ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K)
      (_ : IsTopologicalAddGroup K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : SecondCountableTopology K) (_ : ConnectedSpace K) (_ : MeasurableSpace K)
      (_ : BorelSpace K) (τ : (Fin N → ℤ) →+ K) (U : Set K), DenseRange τ ∧ U.Nonempty ∧
        IsOpen U ∧ Measure.addHaarMeasure (⊤ : PositiveCompacts K) (closure U) =
          Measure.addHaarMeasure ⊤ U ∧ E = τ ⁻¹' U := Iff.rfl

lemma isAperiodicBohrZeroSet_iff {N : ℕ} {B : Set (Fin N → ℤ)} :
    IsAperiodicBohrZeroSet B ↔ ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K)
      (_ : IsTopologicalAddGroup K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : SecondCountableTopology K) (_ : ConnectedSpace K) (_ : MeasurableSpace K)
      (_ : BorelSpace K) (τ : (Fin N → ℤ) →+ K) (U : Set K), DenseRange τ ∧ (0 : K) ∈ U ∧
        IsOpen U ∧ Measure.addHaarMeasure (⊤ : PositiveCompacts K) (closure U) =
          Measure.addHaarMeasure ⊤ U ∧ B = τ ⁻¹' U := Iff.rfl

@[grind =] lemma isAperiodicBohrSetInt_iff {E₀ : Set ℤ} :
    IsAperiodicBohrSetInt E₀ ↔ IsAperiodicBohrSet ((fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' E₀) := Iff.rfl

@[grind =] lemma isAperiodicBohrZeroSetInt_iff {B₀ : Set ℤ} :
    IsAperiodicBohrZeroSetInt B₀ ↔ IsAperiodicBohrZeroSet ((fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' B₀) :=
  Iff.rfl

/-- Every aperiodic $\mathrm{Bohr}_0$ set is an aperiodic Bohr set. -/
theorem IsAperiodicBohrZeroSet.isAperiodicBohrSet {N : ℕ} {B : Set (Fin N → ℤ)}
    (hB : IsAperiodicBohrZeroSet B) : IsAperiodicBohrSet B := by
  rcases hB with ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, τ, U, hτ, h0U, hU_open, hU_cl, rfl⟩
  exact ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, τ, U, hτ, ⟨0, h0U⟩, hU_open, hU_cl, rfl⟩

/-- Every aperiodic Bohr set is a Bohr set. -/
theorem IsAperiodicBohrSet.isBohrSet {N : ℕ} {E : Set (Fin N → ℤ)} (hE : IsAperiodicBohrSet E) :
    IsBohrSet E := by
  rcases hE with ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, _, i₈, i₉, τ, U, hτ, hU_ne, hU_open, hU_cl, rfl⟩
  exact ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₈, i₉, τ, U, hτ, hU_ne, hU_open, hU_cl, rfl⟩

/-- Every aperiodic $\mathrm{Bohr}_0$ set is a Bohr set. -/
theorem IsAperiodicBohrZeroSet.isBohrSet {N : ℕ} {B : Set (Fin N → ℤ)}
    (hB : IsAperiodicBohrZeroSet B) : IsBohrSet B :=
  hB.isAperiodicBohrSet.isBohrSet

/-- Every aperiodic $\mathrm{Bohr}_0$ set in $\mathbb{Z}$ is an aperiodic Bohr set in
$\mathbb{Z}$. -/
theorem IsAperiodicBohrZeroSetInt.isAperiodicBohrSetInt {B₀ : Set ℤ}
    (hB₀ : IsAperiodicBohrZeroSetInt B₀) : IsAperiodicBohrSetInt B₀ :=
  IsAperiodicBohrZeroSet.isAperiodicBohrSet hB₀

/-- Every aperiodic $\mathrm{Bohr}_0$ set contains `0`. -/
theorem IsAperiodicBohrZeroSet.zero_mem {N : ℕ} {B : Set (Fin N → ℤ)}
    (hB : IsAperiodicBohrZeroSet B) : (0 : Fin N → ℤ) ∈ B := by
  rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, τ, U, _, h0U, _, _, rfl⟩
  simpa using h0U

/-- Every aperiodic $\mathrm{Bohr}_0$ set in $\mathbb{Z}$ contains `0`. -/
theorem IsAperiodicBohrZeroSetInt.zero_mem {B₀ : Set ℤ} (hB₀ : IsAperiodicBohrZeroSetInt B₀) :
    (0 : ℤ) ∈ B₀ :=
  IsAperiodicBohrZeroSet.zero_mem hB₀

/-- Every Bohr set is nonempty. -/
theorem IsBohrSet.nonempty {N : ℕ} {E : Set (Fin N → ℤ)} (hE : IsBohrSet E) : E.Nonempty := by
  rcases hE with ⟨K, _, _, _, _, _, _, _, _, τ, U, hτ, hU_ne, hU_open, _, rfl⟩
  exact hτ.exists_mem_open hU_open hU_ne

/-- Every aperiodic Bohr set is nonempty. -/
theorem IsAperiodicBohrSet.nonempty {N : ℕ} {E : Set (Fin N → ℤ)} (hE : IsAperiodicBohrSet E) :
    E.Nonempty :=
  hE.isBohrSet.nonempty

/-- Every aperiodic Bohr set in $\mathbb{Z}$ is nonempty. -/
theorem IsAperiodicBohrSetInt.nonempty {E₀ : Set ℤ} (hE₀ : IsAperiodicBohrSetInt E₀) :
    E₀.Nonempty :=
  let ⟨x, hx⟩ := IsAperiodicBohrSet.nonempty hE₀; ⟨x 0, hx⟩

/-- The empty subset of `Fin N → ℤ` is not a Bohr set. -/
@[simp] theorem not_isBohrSet_empty {N : ℕ} : ¬ IsBohrSet (∅ : Set (Fin N → ℤ)) :=
  fun h ↦ by simpa using h.nonempty

@[simp] theorem not_isAperiodicBohrSet_empty {N : ℕ} :
    ¬ IsAperiodicBohrSet (∅ : Set (Fin N → ℤ)) :=
  fun h ↦ not_isBohrSet_empty h.isBohrSet

@[simp] theorem not_isAperiodicBohrZeroSet_empty {N : ℕ} :
    ¬ IsAperiodicBohrZeroSet (∅ : Set (Fin N → ℤ)) :=
  fun h ↦ not_isBohrSet_empty h.isBohrSet

@[simp] theorem not_isAperiodicBohrSetInt_empty : ¬ IsAperiodicBohrSetInt ∅ :=
  fun h ↦ by simpa using IsAperiodicBohrSetInt.nonempty h

@[simp] theorem not_isAperiodicBohrZeroSetInt_empty : ¬ IsAperiodicBohrZeroSetInt ∅ :=
  fun h ↦ not_isAperiodicBohrSetInt_empty h.isAperiodicBohrSetInt

private lemma discreteTopology_of_isOpen_finite {K : Type} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [T2Space K] {U : Set K} (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hU_fin : U.Finite) : DiscreteTopology K := by
  rw [discreteTopology_iff_isOpen_singleton]
  rcases hU_ne with ⟨u, hu⟩
  have hu_open : IsOpen ({u} : Set K) := by
    have hs : ({u} : Set K) = U \ (U \ {u}) := by
      ext y; exact ⟨by rintro rfl; exact ⟨hu, fun h ↦ h.2 rfl⟩,
        fun ⟨hyU, hny⟩ ↦ by by_contra hne; exact hny ⟨hyU, hne⟩⟩
    exact hs ▸ hU_open.sdiff (hU_fin.subset Set.sdiff_subset).isClosed
  intro x
  rw [show ({x} : Set K) = (fun y ↦ y + (u - x)) ⁻¹' {u} by ext y; simp]
  exact hu_open.preimage (continuous_id.add continuous_const)

/-- Every Bohr set in $\mathbb{Z}^N$ with $N > 0$ is infinite. -/
theorem IsBohrSet.infinite {N : ℕ} (hN : 0 < N) {E : Set (Fin N → ℤ)} (hE : IsBohrSet E) :
    E.Infinite := by
  rcases hE with ⟨K, _, _, _, _, _, _, _, _, τ, U, hτ, hU_ne, hU_open, _, rfl⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  by_cases hK_fin : Finite K
  · obtain ⟨a, ha⟩ := hτ.exists_mem_open hU_open hU_ne
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber τ
    obtain ⟨b, hb⟩ := (Set.infinite_coe_iff.mp hy).nonempty
    have hsub : (fun z : Fin N → ℤ ↦ z + (a - b)) '' (τ ⁻¹' {y}) ⊆ τ ⁻¹' U := by
      rintro _ ⟨z, hz, rfl⟩
      have hzb : τ z = y := hz; have hby : τ b = y := hb
      simpa [map_add, map_sub, hzb, hby] using ha
    exact ((Set.infinite_coe_iff.mp hy).image (add_left_injective (a - b)).injOn).mono hsub
  · by_contra hE_fin
    let F : Set K := τ '' (τ ⁻¹' U)
    have hF_fin : F.Finite := (Set.not_infinite.mp hE_fin).image τ
    have hUF_empty : U \ F = ∅ := by
      by_contra hne
      obtain ⟨c, hcU, hcF⟩ :=
        hτ.exists_mem_open (hU_open.sdiff hF_fin.isClosed) (Set.nonempty_iff_ne_empty.mpr hne)
      exact hcF ⟨c, hcU, rfl⟩
    have hU_fin : U.Finite := hF_fin.subset (Set.sdiff_eq_empty.mp hUF_empty)
    have : DiscreteTopology K := discreteTopology_of_isOpen_finite hU_ne hU_open hU_fin
    exact hK_fin (Finite.of_finite_univ isCompact_univ.finite_of_discrete)

/-- Every Bohr set in $\mathbb{Z}^N$ not equal to `Set.univ` is infinite (for all `N : ℕ`). -/
theorem IsBohrSet.infinite_of_ne_univ {N : ℕ} {E : Set (Fin N → ℤ)} (hE : IsBohrSet E)
    (hne : E ≠ Set.univ) : E.Infinite := by
  have hN : 0 < N := by
    by_contra hN0; have h0 : N = 0 := Nat.eq_zero_of_not_pos hN0; subst h0
    obtain ⟨a, ha⟩ := hE.nonempty
    exact hne (Set.eq_univ_iff_forall.mpr fun b ↦ Subsingleton.elim b a ▸ ha)
  exact hE.infinite hN

/-- Every aperiodic Bohr set in $\mathbb{Z}^N$ with $N > 0$ is infinite. -/
theorem IsAperiodicBohrSet.infinite {N : ℕ} (hN : 0 < N) {E : Set (Fin N → ℤ)}
    (hE : IsAperiodicBohrSet E) : E.Infinite :=
  hE.isBohrSet.infinite hN

/-- Every aperiodic Bohr set in $\mathbb{Z}^N$ not equal to `Set.univ` is infinite. -/
theorem IsAperiodicBohrSet.infinite_of_ne_univ {N : ℕ} {E : Set (Fin N → ℤ)}
    (hE : IsAperiodicBohrSet E) (hne : E ≠ Set.univ) : E.Infinite :=
  hE.isBohrSet.infinite_of_ne_univ hne

/-- Every aperiodic Bohr set in $\mathbb{Z}$ is infinite. -/
theorem IsAperiodicBohrSetInt.infinite {E₀ : Set ℤ} (hE₀ : IsAperiodicBohrSetInt E₀) :
    E₀.Infinite := by
  have hinf := IsAperiodicBohrSet.infinite (N := 1) one_pos hE₀
  have hinj : Function.Injective (fun x : Fin 1 → ℤ ↦ x 0) :=
    fun x y h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h
  exact (hinf.image hinj.injOn).mono (Set.image_preimage_subset _ _)

/-- Every aperiodic $\mathrm{Bohr}_0$ set in $\mathbb{Z}$ is infinite. -/
theorem IsAperiodicBohrZeroSetInt.infinite {B₀ : Set ℤ} (hB₀ : IsAperiodicBohrZeroSetInt B₀) :
    B₀.Infinite :=
  hB₀.isAperiodicBohrSetInt.infinite

@[simp] theorem isAperiodicBohrZeroSet_univ {N : ℕ} :
    IsAperiodicBohrZeroSet (Set.univ : Set (Fin N → ℤ)) :=
  ⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, (0 : (Fin N → ℤ) →+ Unit), Set.univ,
    fun _ ↦ by simp, trivial, isOpen_univ, by rw [closure_univ], rfl⟩

@[simp] theorem isAperiodicBohrSet_univ {N : ℕ} :
    IsAperiodicBohrSet (Set.univ : Set (Fin N → ℤ)) :=
  isAperiodicBohrZeroSet_univ.isAperiodicBohrSet

@[simp] theorem isBohrSet_univ {N : ℕ} : IsBohrSet (Set.univ : Set (Fin N → ℤ)) :=
  isAperiodicBohrSet_univ.isBohrSet

@[simp] theorem isAperiodicBohrZeroSetInt_univ : IsAperiodicBohrZeroSetInt Set.univ := by
  simp [IsAperiodicBohrZeroSetInt]

@[simp] theorem isAperiodicBohrSetInt_univ : IsAperiodicBohrSetInt Set.univ :=
  isAperiodicBohrZeroSetInt_univ.isAperiodicBohrSetInt

/-- Pulling back a Bohr set along an additive group isomorphism yields a Bohr set. -/
theorem IsBohrSet.comp_addEquiv {M N : ℕ} {E : Set (Fin N → ℤ)} (hE : IsBohrSet E)
    (e : (Fin M → ℤ) ≃+ (Fin N → ℤ)) : IsBohrSet (e ⁻¹' E) := by
  rcases hE with ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, τ, U, hτ, hU_ne, hU_open, hU_cl, rfl⟩
  refine ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, τ.comp e.toAddMonoidHom, U, ?_, hU_ne, hU_open, hU_cl,
    rfl⟩
  simpa [DenseRange, AddMonoidHom.coe_comp, e.surjective.range_comp] using hτ

/-- Pulling back an aperiodic Bohr set along an additive group isomorphism yields an aperiodic
Bohr set. -/
theorem IsAperiodicBohrSet.comp_addEquiv {M N : ℕ} {E : Set (Fin N → ℤ)}
    (hE : IsAperiodicBohrSet E) (e : (Fin M → ℤ) ≃+ (Fin N → ℤ)) :
    IsAperiodicBohrSet (e ⁻¹' E) := by
  rcases hE with ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, τ, U, hτ, hU_ne, hU_open, hU_cl, rfl⟩
  refine ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, τ.comp e.toAddMonoidHom, U, ?_, hU_ne, hU_open,
    hU_cl, rfl⟩
  simpa [DenseRange, AddMonoidHom.coe_comp, e.surjective.range_comp] using hτ

/-- Pulling back an aperiodic $\mathrm{Bohr}_0$ set along an additive group isomorphism yields an
aperiodic $\mathrm{Bohr}_0$ set. -/
theorem IsAperiodicBohrZeroSet.comp_addEquiv {M N : ℕ} {B : Set (Fin N → ℤ)}
    (hB : IsAperiodicBohrZeroSet B) (e : (Fin M → ℤ) ≃+ (Fin N → ℤ)) :
    IsAperiodicBohrZeroSet (e ⁻¹' B) := by
  rcases hB with ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, τ, U, hτ, h0U, hU_open, hU_cl, rfl⟩
  refine ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, τ.comp e.toAddMonoidHom, U, ?_, h0U, hU_open,
    hU_cl, rfl⟩
  simpa [DenseRange, AddMonoidHom.coe_comp, e.surjective.range_comp] using hτ

end DefinitionsAndBasic

section NegationAndDifference

/-- The negation `-E` of a Bohr set `E` is a Bohr set. -/
theorem IsBohrSet.neg {N : ℕ} {E : Set (Fin N → ℤ)} (hE : IsBohrSet E) : IsBohrSet (-E) :=
  hE.comp_addEquiv (AddEquiv.neg (Fin N → ℤ))

/-- The negation `-E` of an aperiodic Bohr set `E` is an aperiodic Bohr set. -/
theorem IsAperiodicBohrSet.neg {N : ℕ} {E : Set (Fin N → ℤ)} (hE : IsAperiodicBohrSet E) :
    IsAperiodicBohrSet (-E) :=
  hE.comp_addEquiv (AddEquiv.neg (Fin N → ℤ))

/-- The negation `-B` of an aperiodic $\mathrm{Bohr}_0$ set `B` is an aperiodic $\mathrm{Bohr}_0$
set. -/
theorem IsAperiodicBohrZeroSet.neg {N : ℕ} {B : Set (Fin N → ℤ)} (hB : IsAperiodicBohrZeroSet B) :
    IsAperiodicBohrZeroSet (-B) :=
  hB.comp_addEquiv (AddEquiv.neg (Fin N → ℤ))

/-- The negation `-E₀` of an aperiodic Bohr set `E₀` in $\mathbb{Z}$ is an aperiodic Bohr set in
$\mathbb{Z}$. -/
theorem IsAperiodicBohrSetInt.neg {E₀ : Set ℤ} (hE₀ : IsAperiodicBohrSetInt E₀) :
    IsAperiodicBohrSetInt (-E₀) :=
  IsAperiodicBohrSet.neg hE₀

/-- The negation `-B₀` of an aperiodic $\mathrm{Bohr}_0$ set `B₀` in $\mathbb{Z}$ is an aperiodic
$\mathrm{Bohr}_0$ set in $\mathbb{Z}$. -/
theorem IsAperiodicBohrZeroSetInt.neg {B₀ : Set ℤ} (hB₀ : IsAperiodicBohrZeroSetInt B₀) :
    IsAperiodicBohrZeroSetInt (-B₀) :=
  IsAperiodicBohrZeroSet.neg hB₀

@[simp] theorem isBohrSet_neg_iff {N : ℕ} {E : Set (Fin N → ℤ)} :
    IsBohrSet (-E) ↔ IsBohrSet E :=
  ⟨fun h ↦ neg_neg E ▸ h.neg, IsBohrSet.neg⟩

@[simp] theorem isAperiodicBohrSet_neg_iff {N : ℕ} {E : Set (Fin N → ℤ)} :
    IsAperiodicBohrSet (-E) ↔ IsAperiodicBohrSet E :=
  ⟨fun h ↦ neg_neg E ▸ h.neg, IsAperiodicBohrSet.neg⟩

@[simp] theorem isAperiodicBohrZeroSet_neg_iff {N : ℕ} {B : Set (Fin N → ℤ)} :
    IsAperiodicBohrZeroSet (-B) ↔ IsAperiodicBohrZeroSet B :=
  ⟨fun h ↦ neg_neg B ▸ h.neg, IsAperiodicBohrZeroSet.neg⟩

@[simp] theorem isAperiodicBohrSetInt_neg_iff {E₀ : Set ℤ} :
    IsAperiodicBohrSetInt (-E₀) ↔ IsAperiodicBohrSetInt E₀ :=
  ⟨fun h ↦ neg_neg E₀ ▸ h.neg, IsAperiodicBohrSetInt.neg⟩

@[simp] theorem isAperiodicBohrZeroSetInt_neg_iff {B₀ : Set ℤ} :
    IsAperiodicBohrZeroSetInt (-B₀) ↔ IsAperiodicBohrZeroSetInt B₀ :=
  ⟨fun h ↦ neg_neg B₀ ▸ h.neg, IsAperiodicBohrZeroSetInt.neg⟩

private lemma exists_open_symm_sub_subset_of_addHaarMeasure {K : Type} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {U : Set K}
    (h0U : (0 : K) ∈ U) (hU_open : IsOpen U) :
    ∃ V : Set K, (0 : K) ∈ V ∧ IsOpen V ∧ -V = V ∧ V - V ⊆ U ∧
      Measure.addHaarMeasure (⊤ : PositiveCompacts K) (closure V) =
        Measure.addHaarMeasure ⊤ V := by
  have hsub_nhds : U ∈ 𝓝 ((0 : K) - 0) := by simpa only [sub_zero] using hU_open.mem_nhds h0U
  obtain ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩ :=
    mem_nhds_prod_iff.mp ((continuous_sub.continuousAt (x := (0, 0))).preimage_mem_nhds hsub_nhds)
  let W : Set K := interior (W₁ ∩ W₂)
  have h0W : (0 : K) ∈ W := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hW₁_nhds hW₂_nhds)
  obtain ⟨f₀, hf₀_zero, hf₀_one, hf₀_Icc⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isOpen_interior.isClosed_compl (Set.disjoint_singleton_left.mpr (by simpa))
  let f : C(K, ℝ) :=
    ⟨fun x ↦ max (f₀ x) (f₀ (-x)), f₀.continuous.max (f₀.continuous.comp continuous_neg)⟩
  have hf_zero : f 0 = 0 := by simp [f, hf₀_zero rfl]
  have hf_symm : ∀ x : K, f (-x) = f x := fun x ↦ by
    simp only [f, ContinuousMap.coe_mk, neg_neg]; exact max_comm _ _
  have hf_one : ∀ x ∉ W, f x = 1 := fun x hx ↦ by
    have hx1 : f₀ x = 1 := hf₀_one hx
    exact le_antisymm (max_le (hf₀_Icc x).2 (hf₀_Icc (-x)).2) (hx1 ▸ le_max_left _ _)
  let m : Measure K := Measure.addHaarMeasure (⊤ : PositiveCompacts K)
  have hex_t : ∃ t ∈ Set.Ioo (0 : ℝ) 1, m {x : K | f x = t} = 0 := by
    by_contra! hpos
    have h_cnt : Set.Countable {t : ℝ | 0 < m {x : K | f x = t}} :=
      Measure.countable_meas_level_set_pos f.continuous.measurable
    have hIoo_cnt : (Set.Ioo (0 : ℝ) 1).Countable :=
      h_cnt.mono fun t ht ↦ zero_lt_iff.mpr (hpos t ht)
    have hvol : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 0 := hIoo_cnt.measure_zero volume
    simp at hvol
  rcases hex_t with ⟨t, ht_Ioo, ht_zero⟩
  let V : Set K := {x : K | f x < t}
  refine ⟨V, by simpa [V, hf_zero] using ht_Ioo.1, isOpen_lt f.continuous continuous_const,
    by ext x; simp [V, hf_symm], ?_, ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    change f x < t at hx; change f y < t at hy
    have hxW : x ∈ W := by by_contra hx'; linarith [hf_one x hx', ht_Ioo.2]
    have hyW : y ∈ W := by by_contra hy'; linarith [hf_one y hy', ht_Ioo.2]
    exact hW_sub (Set.mk_mem_prod (interior_subset hxW).1 (interior_subset hyW).2)
  · refine le_antisymm ?_ (measure_mono subset_closure)
    have hcl_sub : closure V ⊆ V ∪ {x : K | f x = t} :=
      ((isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
        fun _ hx ↦ le_of_lt (show f _ < t from hx)).trans
        fun _ hx ↦ lt_or_eq_of_le (show f _ ≤ t from hx)
    calc m (closure V) ≤ m (V ∪ {x : K | f x = t}) := measure_mono hcl_sub
      _ ≤ m V + m {x : K | f x = t} := measure_union_le _ _
      _ = m V := by rw [ht_zero, add_zero]

/-- If `B ⊆ Fin N → ℤ` is an aperiodic $\mathrm{Bohr}_0$ set, then there exists a symmetric
aperiodic $\mathrm{Bohr}_0$ set `C ⊆ Fin N → ℤ` (`-C = C`) such that `C - C ⊆ B`. -/
theorem IsAperiodicBohrZeroSet.exists_symm_sub_subset {N : ℕ} {B : Set (Fin N → ℤ)}
    (hB : IsAperiodicBohrZeroSet B) :
    ∃ C : Set (Fin N → ℤ), IsAperiodicBohrZeroSet C ∧ -C = C ∧ C - C ⊆ B := by
  rcases hB with ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, τ, U, hτ, h0U, hU_open, _, rfl⟩
  obtain ⟨V, h0V, hV_open, hV_symm, hVV_sub, hV_cl⟩ :=
    exists_open_symm_sub_subset_of_addHaarMeasure h0U hU_open
  refine ⟨τ ⁻¹' V, ⟨K, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, τ, V, hτ, h0V, hV_open, hV_cl, rfl⟩,
    ?_, ?_⟩
  · ext x; change τ (-x) ∈ V ↔ τ x ∈ V; rw [map_neg, ← Set.mem_neg, hV_symm]
  · rintro _ ⟨x, hx, y, hy, rfl⟩; exact hVV_sub ⟨τ x, hx, τ y, hy, (map_sub τ x y).symm⟩

/-- If `B₀ ⊆ ℤ` is an aperiodic $\mathrm{Bohr}_0$ set in $\mathbb{Z}$, then there exists a
symmetric aperiodic $\mathrm{Bohr}_0$ set `C₀ ⊆ ℤ` (`-C₀ = C₀`) such that `C₀ - C₀ ⊆ B₀`. -/
theorem IsAperiodicBohrZeroSetInt.exists_symm_sub_subset {B₀ : Set ℤ}
    (hB₀ : IsAperiodicBohrZeroSetInt B₀) :
    ∃ C₀ : Set ℤ, IsAperiodicBohrZeroSetInt C₀ ∧ -C₀ = C₀ ∧ C₀ - C₀ ⊆ B₀ := by
  obtain ⟨C, hC, hC_symm, hC_sub⟩ := IsAperiodicBohrZeroSet.exists_symm_sub_subset hB₀
  let ι : ℤ →+ (Fin 1 → ℤ) := AddMonoidHom.mk' (fun z _ ↦ z) fun _ _ ↦ rfl
  let C₀ : Set ℤ := ι ⁻¹' C
  have hpre : (fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' C₀ = C := by
    ext x; have hιx : ι (x 0) = x := funext fun i ↦ congrArg x (Fin.eq_zero i).symm
    change ι (x 0) ∈ C ↔ x ∈ C; rw [hιx]
  refine ⟨C₀, by simpa [IsAperiodicBohrZeroSetInt, hpre] using hC, ?_, ?_⟩
  · ext z; change ι (-z) ∈ C ↔ ι z ∈ C; rw [map_neg, ← Set.mem_neg, hC_symm]
  · rintro _ ⟨a, ha, b, hb, rfl⟩; exact hC_sub ⟨ι a, ha, ι b, hb, rfl⟩

end NegationAndDifference

section Products

private lemma pi_bohr_aux {N : ℕ} {E : Fin N → Set ℤ} (K : Fin N → Type)
    [∀ i, AddCommGroup (K i)] [∀ i, TopologicalSpace (K i)] [∀ i, IsTopologicalAddGroup (K i)]
    [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)] [∀ i, SecondCountableTopology (K i)]
    [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]
    (τ : ∀ i, (Fin 1 → ℤ) →+ K i) (U : ∀ i, Set (K i))
    (hτ : ∀ i, DenseRange (τ i)) (hU_open : ∀ i, IsOpen (U i))
    (hU_cl : ∀ i, Measure.addHaarMeasure (⊤ : PositiveCompacts (K i)) (closure (U i)) =
      Measure.addHaarMeasure ⊤ (U i))
    (hE : ∀ i, (fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' E i = τ i ⁻¹' U i) :
    ∃ (τ_pi : (Fin N → ℤ) →+ (∀ i, K i)),
      DenseRange τ_pi ∧ IsOpen (Set.pi Set.univ U) ∧
        Measure.addHaarMeasure (⊤ : PositiveCompacts (∀ i, K i)) (closure (Set.pi Set.univ U)) =
          Measure.addHaarMeasure ⊤ (Set.pi Set.univ U) ∧
        Set.pi Set.univ E = τ_pi ⁻¹' Set.pi Set.univ U := by
  let g : ∀ i : Fin N, ℤ → K i := fun i z ↦ τ i (fun _ ↦ z)
  let τ_pi : (Fin N → ℤ) →+ (∀ i, K i) :=
    { toFun := fun a i ↦ g i (a i)
      map_zero' := by ext i; exact (τ i).map_zero
      map_add' := fun a b ↦ by ext i; exact (τ i).map_add _ _ }
  have hg_dense : ∀ i, DenseRange (g i) := fun i ↦ by
    have hrng : Set.range (g i) = Set.range (τ i) := by
      ext y; exact ⟨fun ⟨z, hz⟩ ↦ ⟨_, hz⟩, fun ⟨x, hx⟩ ↦
        ⟨x 0, hx ▸ congrArg (τ i) (funext fun j ↦ congrArg x (Fin.eq_zero j).symm)⟩⟩
    simpa [DenseRange, hrng] using hτ i
  let μ : ∀ i : Fin N, Measure (K i) := fun i ↦ Measure.addHaarMeasure (⊤ : PositiveCompacts (K i))
  have : ∀ i : Fin N, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨by rw [← PositiveCompacts.coe_top]; exact Measure.addHaarMeasure_self⟩
  have : ∀ i : Fin N, Measure.IsAddHaarMeasure (μ i) := fun _ ↦ inferInstance
  have : ∀ i : Fin N, MeasurableAdd (K i) := fun _ ↦ ContinuousAdd.measurableAdd
  have : IsProbabilityMeasure (Measure.addHaarMeasure (⊤ : PositiveCompacts (∀ i, K i))) :=
    ⟨by rw [← PositiveCompacts.coe_top]; exact Measure.addHaarMeasure_self⟩
  have hm_eq : Measure.addHaarMeasure (⊤ : PositiveCompacts (∀ i, K i)) = Measure.pi μ :=
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  refine ⟨τ_pi, DenseRange.piMap hg_dense, isOpen_set_pi Set.finite_univ fun i _ ↦ hU_open i, ?_,
    ?_⟩
  · rw [hm_eq, closure_pi_set, Measure.pi_pi, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ hU_cl i
  · ext a; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact forall_congr' fun i ↦ by simpa [τ_pi, g] using Set.ext_iff.mp (hE i) (fun _ : Fin 1 ↦ a i)

/-- A finite Cartesian product of Bohr sets in $\mathbb{Z}$ is a Bohr set in `Fin N → ℤ`. -/
theorem IsBohrSet.pi {N : ℕ} {E : Fin N → Set ℤ}
    (hE : ∀ i : Fin N, IsBohrSet ((fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' E i)) :
    IsBohrSet (Set.pi Set.univ E) := by
  classical
  choose K _ _ _ _ _ _ _ _ τ U hτ hU_ne hU_open hU_cl hpre using hE
  obtain ⟨τ_pi, hτ_pi, hU_pi_open, hU_pi_cl, h_eq⟩ := pi_bohr_aux K τ U hτ hU_open hU_cl hpre
  exact ⟨∀ i, K i, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, τ_pi, Set.pi Set.univ U, hτ_pi,
    Set.univ_pi_nonempty_iff.mpr hU_ne, hU_pi_open, hU_pi_cl, h_eq⟩

/-- A finite Cartesian product of aperiodic Bohr sets in $\mathbb{Z}$ is an aperiodic Bohr set in
`Fin N → ℤ`. -/
theorem IsAperiodicBohrSet.pi {N : ℕ} {E : Fin N → Set ℤ}
    (hE : ∀ i : Fin N, IsAperiodicBohrSetInt (E i)) :
    IsAperiodicBohrSet (Set.pi Set.univ E) := by
  classical
  choose K _ _ _ _ _ _ _ _ _ τ U hτ hU_ne hU_open hU_cl hpre using hE
  obtain ⟨τ_pi, hτ_pi, hU_pi_open, hU_pi_cl, h_eq⟩ := pi_bohr_aux K τ U hτ hU_open hU_cl hpre
  exact ⟨∀ i, K i, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, τ_pi, Set.pi Set.univ U, hτ_pi,
    Set.univ_pi_nonempty_iff.mpr hU_ne, hU_pi_open, hU_pi_cl, h_eq⟩

/-- A finite Cartesian product of aperiodic $\mathrm{Bohr}_0$ sets in $\mathbb{Z}$ is an aperiodic
$\mathrm{Bohr}_0$ set in `Fin N → ℤ`. -/
theorem IsAperiodicBohrZeroSet.pi {N : ℕ} {B : Fin N → Set ℤ}
    (hB : ∀ i : Fin N, IsAperiodicBohrZeroSetInt (B i)) :
    IsAperiodicBohrZeroSet (Set.pi Set.univ B) := by
  classical
  choose K _ _ _ _ _ _ _ _ _ τ U hτ h0U hU_open hU_cl hpre using hB
  obtain ⟨τ_pi, hτ_pi, hU_pi_open, hU_pi_cl, h_eq⟩ := pi_bohr_aux K τ U hτ hU_open hU_cl hpre
  exact ⟨∀ i, K i, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, τ_pi, Set.pi Set.univ U, hτ_pi,
    fun i _ ↦ h0U i, hU_pi_open, hU_pi_cl, h_eq⟩

/-- The `N`-fold Cartesian power of an aperiodic $\mathrm{Bohr}_0$ set in $\mathbb{Z}$ is an
aperiodic $\mathrm{Bohr}_0$ set in `Fin N → ℤ`. -/
theorem IsAperiodicBohrZeroSetInt.pi_const (N : ℕ) {B₀ : Set ℤ}
    (hB₀ : IsAperiodicBohrZeroSetInt B₀) :
    IsAperiodicBohrZeroSet (Set.pi Set.univ fun _ : Fin N ↦ B₀) :=
  IsAperiodicBohrZeroSet.pi fun _ ↦ hB₀

end Products

section IrrationalRotationAndWitnesses

/-- The rotation homomorphism `ℤ →+ AddCircle (1 : ℝ)` sending `a` to `a • (α : AddCircle 1)`. -/
@[expose] noncomputable def irrationalRotationHom (α : ℝ) : ℤ →+ AddCircle (1 : ℝ) where
  toFun a := a • (α : AddCircle (1 : ℝ))
  map_zero' := zero_zsmul _
  map_add' a b := add_zsmul _ a b

lemma irrationalRotationHom_def (α : ℝ) :
    irrationalRotationHom α = AddMonoidHom.mk' (fun a : ℤ ↦ a • (α : AddCircle (1 : ℝ)))
      (fun a b ↦ add_zsmul _ a b) := rfl

@[simp, grind =] lemma irrationalRotationHom_apply (α : ℝ) (a : ℤ) :
    irrationalRotationHom α a = a • (α : AddCircle (1 : ℝ)) := rfl

/-- Real-cast evaluation of `PaperLib.Dynamics.irrationalRotationHom α` at `a : ℤ`. -/
lemma irrationalRotationHom_apply_coe (α : ℝ) (a : ℤ) :
    irrationalRotationHom α a = (((a : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
  change a • (QuotientAddGroup.mk α : AddCircle (1 : ℝ)) = _
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]

/-- The product rotation homomorphism `(Fin N → ℤ) →+ (Fin N → AddCircle (1 : ℝ))` applying
`PaperLib.Dynamics.irrationalRotationHom α` coordinatewise. -/
@[expose] noncomputable def irrationalRotationPiHom (N : ℕ) (α : ℝ) :
    (Fin N → ℤ) →+ (Fin N → AddCircle (1 : ℝ)) where
  toFun a i := irrationalRotationHom α (a i)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp [add_zsmul]

lemma irrationalRotationPiHom_def (N : ℕ) (α : ℝ) :
    irrationalRotationPiHom N α = AddMonoidHom.mk' (fun a i ↦ irrationalRotationHom α (a i))
      (fun a b ↦ by ext i; simp [add_zsmul]) := rfl

@[simp, grind =] lemma irrationalRotationPiHom_apply (N : ℕ) (α : ℝ) (a : Fin N → ℤ)
    (i : Fin N) : irrationalRotationPiHom N α a i = a i • (α : AddCircle (1 : ℝ)) := rfl

/-- If `α : ℝ` is irrational, then `PaperLib.Dynamics.irrationalRotationHom α` has dense range in
`AddCircle (1 : ℝ)`. -/
theorem denseRange_irrationalRotationHom {α : ℝ} (hα : Irrational α) :
    DenseRange (irrationalRotationHom α) :=
  AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa [div_one] using hα)

/-- If `α : ℝ` is irrational, then `PaperLib.Dynamics.irrationalRotationPiHom N α` has dense range
in `Fin N → AddCircle (1 : ℝ)`. -/
theorem denseRange_irrationalRotationPiHom (N : ℕ) {α : ℝ} (hα : Irrational α) :
    DenseRange (irrationalRotationPiHom N α) :=
  DenseRange.piMap fun _ ↦ denseRange_irrationalRotationHom hα

private lemma addHaarMeasure_top_addCircle_unit :
    Measure.addHaarMeasure (⊤ : PositiveCompacts (AddCircle (1 : ℝ))) = volume := by
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  have : IsProbabilityMeasure
      (Measure.addHaarMeasure (⊤ : PositiveCompacts (AddCircle (1 : ℝ)))) :=
    ⟨by rw [← PositiveCompacts.coe_top]; exact Measure.addHaarMeasure_self⟩
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- On `AddCircle (1 : ℝ)`, the closure of every metric ball has the same `volume` as the ball. -/
theorem volume_closure_ball_addCircle_unit (x : AddCircle (1 : ℝ)) (r : ℝ) :
    volume (closure (Metric.ball x r)) = volume (Metric.ball x r) := by
  refine le_antisymm ?_ (measure_mono subset_closure)
  have hcl : closure (Metric.ball x r) ⊆ Metric.closedBall x r :=
    Metric.isClosed_closedBall.closure_subset_iff.mpr Metric.ball_subset_closedBall
  exact (measure_mono hcl).trans_eq (measure_congr AddCircle.closedBall_ae_eq_ball)

private def coordZeroHom : (Fin 1 → ℤ) →+ ℤ where
  toFun x := x 0
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma denseRange_irrationalRotationHom_comp {α : ℝ} (hα : Irrational α) :
    DenseRange ((irrationalRotationHom α).comp coordZeroHom) := by
  have hsurj : Function.Surjective coordZeroHom := fun z ↦ ⟨fun _ ↦ z, rfl⟩
  simpa [DenseRange, AddMonoidHom.coe_comp, hsurj.range_comp] using
    denseRange_irrationalRotationHom hα

/-- For irrational `α` and any nonempty open `U ⊆ AddCircle (1 : ℝ)` with
`volume (closure U) = volume U`, `irrationalRotationHom α ⁻¹' U` is an aperiodic Bohr set in
$\mathbb{Z}$. -/
theorem isAperiodicBohrSetInt_preimage_irrationalRotationHom {α : ℝ} (hα : Irrational α)
    {U : Set (AddCircle (1 : ℝ))} (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hU_cl : volume (closure U) = volume U) :
    IsAperiodicBohrSetInt (irrationalRotationHom α ⁻¹' U) :=
  ⟨AddCircle (1 : ℝ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    (irrationalRotationHom α).comp coordZeroHom, U, denseRange_irrationalRotationHom_comp hα,
    hU_ne, hU_open, by simpa [addHaarMeasure_top_addCircle_unit] using hU_cl, rfl⟩

/-- For irrational `α` and any open neighborhood `U ⊆ AddCircle (1 : ℝ)` of `0` with
`volume (closure U) = volume U`, `irrationalRotationHom α ⁻¹' U` is an aperiodic $\mathrm{Bohr}_0$
set in $\mathbb{Z}$. -/
theorem isAperiodicBohrZeroSetInt_preimage_irrationalRotationHom {α : ℝ} (hα : Irrational α)
    {U : Set (AddCircle (1 : ℝ))} (hU_open : IsOpen U) (h0U : (0 : AddCircle (1 : ℝ)) ∈ U)
    (hU_cl : volume (closure U) = volume U) :
    IsAperiodicBohrZeroSetInt (irrationalRotationHom α ⁻¹' U) :=
  ⟨AddCircle (1 : ℝ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    (irrationalRotationHom α).comp coordZeroHom, U, denseRange_irrationalRotationHom_comp hα,
    h0U, hU_open, by simpa [addHaarMeasure_top_addCircle_unit] using hU_cl, rfl⟩

/-- For irrational `α` and `r > 0`, `irrationalRotationHom α ⁻¹' Metric.ball 0 r` is an aperiodic
$\mathrm{Bohr}_0$ set in $\mathbb{Z}$. -/
theorem isAperiodicBohrZeroSetInt_preimage_irrationalRotationHom_ball {α : ℝ} (hα : Irrational α)
    {r : ℝ} (hr : 0 < r) :
    IsAperiodicBohrZeroSetInt (irrationalRotationHom α ⁻¹' Metric.ball (0 : AddCircle (1 : ℝ)) r) :=
  isAperiodicBohrZeroSetInt_preimage_irrationalRotationHom hα Metric.isOpen_ball
    (Metric.mem_ball_self hr) (volume_closure_ball_addCircle_unit 0 r)

/-- For irrational `α` and an open neighborhood `U ⊆ AddCircle (1 : ℝ)` of `0` with
`volume (closure U) = volume U`, `irrationalRotationPiHom N α ⁻¹' Set.pi Set.univ (fun _ ↦ U)` is
an aperiodic $\mathrm{Bohr}_0$ set in `Fin N → ℤ`. -/
theorem isAperiodicBohrZeroSet_preimage_irrationalRotationPiHom (N : ℕ) {α : ℝ}
    (hα : Irrational α) {U : Set (AddCircle (1 : ℝ))} (hU_open : IsOpen U)
    (h0U : (0 : AddCircle (1 : ℝ)) ∈ U) (hU_cl : volume (closure U) = volume U) :
    IsAperiodicBohrZeroSet
      (irrationalRotationPiHom N α ⁻¹' Set.pi Set.univ fun _ : Fin N ↦ U) := by
  have heq : irrationalRotationPiHom N α ⁻¹' (Set.pi Set.univ fun _ : Fin N ↦ U) =
      Set.pi Set.univ fun _ : Fin N ↦ irrationalRotationHom α ⁻¹' U := by ext a; simp [Set.mem_pi]
  rw [heq]
  exact IsAperiodicBohrZeroSetInt.pi_const N
    (isAperiodicBohrZeroSetInt_preimage_irrationalRotationHom hα hU_open h0U hU_cl)

/-- For irrational `α` and `r > 0`, the box preimage
`irrationalRotationPiHom N α ⁻¹' Set.pi Set.univ (fun _ ↦ Metric.ball 0 r)` is an aperiodic
$\mathrm{Bohr}_0$ set in `Fin N → ℤ`. -/
theorem isAperiodicBohrZeroSet_preimage_irrationalRotationPiHom_ball (N : ℕ) {α : ℝ}
    (hα : Irrational α) {r : ℝ} (hr : 0 < r) :
    IsAperiodicBohrZeroSet
      (irrationalRotationPiHom N α ⁻¹'
        Set.pi Set.univ fun _ : Fin N ↦ Metric.ball (0 : AddCircle (1 : ℝ)) r) :=
  isAperiodicBohrZeroSet_preimage_irrationalRotationPiHom N hα Metric.isOpen_ball
    (Metric.mem_ball_self hr) (volume_closure_ball_addCircle_unit 0 r)

/-- No singleton `{a}` in `Fin N → ℤ` with `0 < N` is an aperiodic Bohr set. -/
theorem not_isAperiodicBohrSet_singleton {N : ℕ} (hN : 0 < N) (a : Fin N → ℤ) :
    ¬ IsAperiodicBohrSet ({a} : Set (Fin N → ℤ)) :=
  fun h ↦ (h.infinite hN).not_finite (Set.finite_singleton a)

/-- No singleton `{a}` in $\mathbb{Z}$ is an aperiodic Bohr set in $\mathbb{Z}$. -/
theorem not_isAperiodicBohrSetInt_singleton (a : ℤ) : ¬ IsAperiodicBohrSetInt ({a} : Set ℤ) :=
  fun h ↦ h.infinite.not_finite (Set.finite_singleton a)

/-- The set of even integers (pulled back to `Fin 1 → ℤ`) is a Bohr set, witnessed on `ZMod 2`. -/
theorem isBohrSet_even_int :
    IsBohrSet ((fun x : Fin 1 → ℤ ↦ x 0) ⁻¹' {a : ℤ | Even a}) := by
  let τ : (Fin 1 → ℤ) →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp coordZeroHom
  refine ⟨ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, τ, {0},
    fun y ↦ subset_closure ⟨fun _ ↦ y.val, by simp [τ, coordZeroHom]⟩, Set.singleton_nonempty 0,
    isOpen_discrete {0}, by rw [IsClosed.closure_eq (isClosed_discrete {0})], ?_⟩
  ext x; simp [τ, coordZeroHom, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]

/-- The set of even integers is not an aperiodic Bohr set in $\mathbb{Z}$. -/
theorem not_isAperiodicBohrSetInt_even_int : ¬ IsAperiodicBohrSetInt {a : ℤ | Even a} := by
  rintro ⟨K, _, _, _, _, _, _, _, _, _, τ, U, hτ, hU_ne, hU_open, _, hpre⟩
  let τ₁ : ℤ →+ K := AddMonoidHom.mk' (fun a ↦ τ fun _ ↦ a) fun _ _ ↦ τ.map_add _ _
  let H : AddSubgroup K := AddSubgroup.zmultiples (τ₁ 2)
  let C : Set K := (H.topologicalClosure : Set K)
  have hC_closed : IsClosed C := H.isClosed_topologicalClosure
  have h2_mul : ∀ k : ℤ, τ₁ (2 * k) = k • τ₁ 2 := fun k ↦ by
    rw [← map_zsmul τ₁ k 2, smul_eq_mul, mul_comm]
  have h_cover : Set.univ ⊆ C ∪ ((fun y ↦ τ₁ 1 + y) '' C) := by
    have hrng_eq : Set.range τ₁ = Set.range τ := by
      ext y; exact ⟨fun ⟨a, ha⟩ ↦ ⟨_, ha⟩, fun ⟨x, hx⟩ ↦
        ⟨x 0, hx ▸ congrArg τ (funext fun i ↦ congrArg x (Fin.eq_zero i).symm)⟩⟩
    have hrng_sub : Set.range τ₁ ⊆ C ∪ ((fun y ↦ τ₁ 1 + y) '' C) := by
      rintro _ ⟨a, rfl⟩
      rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inl (H.le_topologicalClosure ⟨k, by rw [← two_mul, h2_mul]⟩)
      · exact Or.inr ⟨τ₁ (2 * k), H.le_topologicalClosure ⟨k, (h2_mul k).symm⟩,
          by dsimp only; rw [← map_add, add_comm 1]⟩
    have hcl := hC_closed.union ((Homeomorph.addLeft (τ₁ 1)).isClosed_image.mpr hC_closed)
    rw [DenseRange, ← hrng_eq] at hτ
    exact hτ.closure_eq ▸ hcl.closure_subset_iff.mpr hrng_sub
  have hC_univ : C = Set.univ := by
    by_cases h1 : τ₁ 1 ∈ C
    · exact Set.eq_univ_of_univ_subset (h_cover.trans (Set.union_subset Set.Subset.rfl
        (by rintro _ ⟨y, hy, rfl⟩; exact H.topologicalClosure.add_mem h1 hy)))
    · have hdisj : Disjoint C ((fun y ↦ τ₁ 1 + y) '' C) := by
        rw [Set.disjoint_left]; rintro y hy ⟨z, hz, rfl⟩
        exact h1 (by simpa [sub_eq_add_neg] using H.topologicalClosure.sub_mem hy hz :
          τ₁ 1 ∈ H.topologicalClosure)
      have hC_compl : Cᶜ = (fun y ↦ τ₁ 1 + y) '' C := by
        ext y; exact ⟨fun hy ↦ (h_cover (Set.mem_univ y)).resolve_left hy,
          fun ⟨z, hz, heq⟩ h ↦ hdisj.le_bot ⟨h, z, hz, heq⟩⟩
      have hC_open : IsOpen C := by
        rw [← isClosed_compl_iff, hC_compl]
        exact (Homeomorph.addLeft (τ₁ 1)).isClosed_image.mpr hC_closed
      exact IsClopen.eq_univ ⟨hC_closed, hC_open⟩ ⟨0, H.topologicalClosure.zero_mem⟩
  have h1H_dense : Dense ((fun y ↦ τ₁ 1 + y) '' (H : Set K)) := by
    have hcl : closure ((Homeomorph.addLeft (τ₁ 1)) '' (H : Set K)) = Set.univ := by
      rw [← Homeomorph.image_closure]; change (Homeomorph.addLeft (τ₁ 1)) '' C = Set.univ
      rw [hC_univ, Set.image_univ, (Homeomorph.addLeft (τ₁ 1)).surjective.range_eq]
    simpa [dense_iff_closure_eq] using hcl
  obtain ⟨y, hyU, z, hz, hy_eq⟩ := h1H_dense.inter_open_nonempty U hU_open hU_ne
  rcases AddSubgroup.mem_zmultiples_iff.mp hz with ⟨k, rfl⟩
  have hmem_odd : 1 + 2 * k ∈ (fun a ↦ τ₁ a) ⁻¹' U := by
    change τ₁ (1 + 2 * k) ∈ U; dsimp only at hy_eq; rw [map_add, h2_mul, hy_eq]; exact hyU
  have heven : Even (1 + 2 * k) := (Set.ext_iff.mp hpre (fun _ : Fin 1 ↦ 1 + 2 * k)).mpr hmem_odd
  obtain ⟨m, hm⟩ := heven; omega

/-- Not every aperiodic Bohr set in $\mathbb{Z}$ is an aperiodic $\mathrm{Bohr}_0$ set. -/
theorem exists_isAperiodicBohrSetInt_and_not_isAperiodicBohrZeroSetInt :
    ∃ E₀ : Set ℤ, IsAperiodicBohrSetInt E₀ ∧ ¬ IsAperiodicBohrZeroSetInt E₀ := by
  let U : Set (AddCircle (1 : ℝ)) := Metric.ball ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) (1 / 8)
  refine ⟨irrationalRotationHom √2 ⁻¹' U,
    isAperiodicBohrSetInt_preimage_irrationalRotationHom irrational_sqrt_two
      ⟨_, Metric.mem_ball_self (by norm_num)⟩ Metric.isOpen_ball
      (volume_closure_ball_addCircle_unit _ _), fun h0 ↦ ?_⟩
  have hdist : dist (0 : AddCircle (1 : ℝ)) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 1 / 2 := by
    rw [dist_zero_left]; simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have hlt : dist (0 : AddCircle (1 : ℝ)) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) < 1 / 8 := h0.zero_mem
  linarith

/-- There exists a proper aperiodic $\mathrm{Bohr}_0$ set in $\mathbb{Z}$ (strictly smaller than
`Set.univ`). -/
theorem exists_isAperiodicBohrZeroSetInt_ne_univ :
    ∃ B₀ : Set ℤ, IsAperiodicBohrZeroSetInt B₀ ∧ B₀ ≠ Set.univ := by
  let U : Set (AddCircle (1 : ℝ)) := Metric.ball (0 : AddCircle (1 : ℝ)) (1 / 4)
  let V : Set (AddCircle (1 : ℝ)) := Metric.ball ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) (1 / 8)
  refine ⟨irrationalRotationHom √2 ⁻¹' U,
    isAperiodicBohrZeroSetInt_preimage_irrationalRotationHom_ball irrational_sqrt_two (by norm_num),
    fun huniv ↦ ?_⟩
  obtain ⟨a, ha⟩ := (denseRange_irrationalRotationHom irrational_sqrt_two).exists_mem_open
    (Metric.isOpen_ball : IsOpen V) ⟨_, Metric.mem_ball_self (by norm_num)⟩
  have haU : dist (0 : AddCircle (1 : ℝ)) (irrationalRotationHom √2 a) < 1 / 4 := by
    rw [dist_comm]; exact (huniv ▸ Set.mem_univ a : a ∈ irrationalRotationHom √2 ⁻¹' U)
  have haV : dist (irrationalRotationHom √2 a) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) < 1 / 8 := ha
  have hdist : dist (0 : AddCircle (1 : ℝ)) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 1 / 2 := by
    rw [dist_zero_left]; simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  linarith [dist_triangle (0 : AddCircle (1 : ℝ)) (irrationalRotationHom √2 a)
    ((1 / 2 : ℝ) : AddCircle (1 : ℝ))]

/-- For `0 < N`, there exists a proper aperiodic $\mathrm{Bohr}_0$ set in `Fin N → ℤ` (strictly
smaller than `Set.univ`). -/
theorem exists_isAperiodicBohrZeroSet_ne_univ {N : ℕ} (hN : 0 < N) :
    ∃ B : Set (Fin N → ℤ), IsAperiodicBohrZeroSet B ∧ B ≠ Set.univ := by
  obtain ⟨B₀, hB₀, hne⟩ := exists_isAperiodicBohrZeroSetInt_ne_univ
  refine ⟨Set.pi Set.univ fun _ : Fin N ↦ B₀, hB₀.pi_const N, fun huniv ↦ hne ?_⟩
  ext a
  have ha : (fun _ : Fin N ↦ a) ∈ Set.pi Set.univ fun _ : Fin N ↦ B₀ := huniv ▸ Set.mem_univ _
  exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ha ⟨0, hN⟩ (Set.mem_univ _)⟩

end IrrationalRotationAndWitnesses

end PaperLib.Dynamics
