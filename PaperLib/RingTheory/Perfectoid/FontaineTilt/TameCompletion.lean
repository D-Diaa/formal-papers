module

public import PaperLib.RingTheory.Perfectoid.FontaineTilt.TameTower
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Algebra.Valued.ValuedField

/-!
# Directed Tame Unions, Tame Completions, and Dense Tilted Tower Subfields

Fix a prime `p` and a perfectoid field `K` at `p`. Starting from `PerfectoidField.TameTower p K`
inside `SpectralAlgClosure K`, this module constructs:

1. **The directed union `TameUnion p K` and its completion `TameCompletion p K`**, proving that
   `TameCompletion p K` is a characteristic-zero perfectoid field at `p` whenever `K` has
   characteristic zero (`isPerfectoidFieldTameCompletion`).
2. **The directed union `TameTiltUnion p K` of tilted tower subfields `Tilt p E` inside
   `Tilt p (TameCompletion p K)`**, proving perfection, algebraicity over `Tilt p K`, and norm
   density inside `Tilt p (TameCompletion p K)` (`denseRange_tameTiltUnion`).
-/

@[expose] public section

noncomputable section

universe u

open Filter Topology Polynomial IsLocalRing TauCeti.Huber TauCeti.Perfectoid
open scoped IntermediateField NNReal

namespace PerfectoidField

/-! ### 1. The Directed Tame Union `TameUnion` and its Completion `TameCompletion` -/

section TameUnionAndCompletion

attribute [local instance]
  nontriviallyNormedFieldSpectralAlgClosure
  normedAlgebraSpectralAlgClosure
  isUltrametricDistSpectralAlgClosure
  isAlgClosedSpectralAlgClosure
  isAlgebraicSpectralAlgClosure
  charZeroSpectralAlgClosure
  isUltrametricDistIntermediateField
  completeSpaceIntermediateField
  charZeroIntermediateField
  normedAlgebraSpectralAlgClosureOfIntermediateField

/-- The directed union of all finite tame extensions `E ∈ TameTower p K` inside
`SpectralAlgClosure K`. -/
def TameUnion (p : ℕ) [Fact p.Prime] (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    IntermediateField K (SpectralAlgClosure K) where
  carrier := {x | ∃ E, TameTower p K E ∧ x ∈ E}
  add_mem' := by
    rintro x y ⟨E₁, hE₁, hx⟩ ⟨E₂, hE₂, hy⟩
    exact ⟨E₁ ⊔ E₂, hE₁.sup hE₂, (E₁ ⊔ E₂).add_mem
      (IsConcreteLE.le_iff.mp le_sup_left hx) (IsConcreteLE.le_iff.mp le_sup_right hy)⟩
  mul_mem' := by
    rintro x y ⟨E₁, hE₁, hx⟩ ⟨E₂, hE₂, hy⟩
    exact ⟨E₁ ⊔ E₂, hE₁.sup hE₂, (E₁ ⊔ E₂).mul_mem
      (IsConcreteLE.le_iff.mp le_sup_left hx) (IsConcreteLE.le_iff.mp le_sup_right hy)⟩
  inv_mem' := by
    rintro x ⟨E, hE, hx⟩
    exact ⟨E, hE, E.inv_mem hx⟩
  algebraMap_mem' r := ⟨⊥, TameTower.bot,
    (⊥ : IntermediateField K (SpectralAlgClosure K)).algebraMap_mem r⟩

/-- Membership characterization for `TameUnion p K`. -/
@[simp]
theorem mem_tameUnion_iff {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {x : SpectralAlgClosure K} :
    x ∈ TameUnion p K ↔ ∃ E, TameTower p K E ∧ x ∈ E :=
  Iff.rfl

/-- Every `E` in `TameTower p K` is contained in `TameUnion p K`. -/
theorem le_tameUnion {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} (hE : TameTower p K E) :
    E ≤ TameUnion p K :=
  fun _ hx ↦ ⟨E, hE, hx⟩

/-- Canonical `Valued` structure on `TameUnion p K` induced by its ultrametric norm. -/
@[instance_reducible]
def valuedTameUnion (p : ℕ) [Fact p.Prime] (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    Valued (TameUnion p K) ℝ≥0 :=
  NormedField.toValued

attribute [local instance] valuedTameUnion

/-- Metric completion of `TameUnion p K`. -/
def TameCompletion (p : ℕ) [Fact p.Prime] (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] : Type u :=
  UniformSpace.Completion (TameUnion p K)

/-- `NontriviallyNormedField` structure on `TameCompletion p K`. -/
@[instance_reducible]
def nontriviallyNormedFieldTameCompletion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] :
    NontriviallyNormedField (TameCompletion p K) :=
  let nf : NormedField (TameCompletion p K) :=
    inferInstanceAs (NormedField (UniformSpace.Completion (TameUnion p K)))
  { nf with
    non_trivial := by
      obtain ⟨k, hk⟩ := NontriviallyNormedField.non_trivial (α := K)
      refine ⟨((algebraMap K (TameUnion p K) k : TameUnion p K) :
        UniformSpace.Completion (TameUnion p K)), ?_⟩
      change ‖((algebraMap K (TameUnion p K) k : TameUnion p K) :
        UniformSpace.Completion (TameUnion p K))‖ > 1
      rw [UniformSpace.Completion.norm_coe, norm_algebraMap']
      exact hk }

attribute [local instance] nontriviallyNormedFieldTameCompletion

/-- `CompleteSpace` structure on `TameCompletion p K`. -/
theorem completeSpaceTameCompletion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] :
    CompleteSpace (TameCompletion p K) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (TameUnion p K)))

attribute [local instance] completeSpaceTameCompletion

/-- `NormedAlgebra (TameUnion p K) (TameCompletion p K)` structure. -/
@[instance_reducible]
def normedAlgebraUnionTameCompletion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] :
    NormedAlgebra (TameUnion p K) (TameCompletion p K) :=
  let ι : TameUnion p K →+* TameCompletion p K :=
    (UniformSpace.Completion.coeRingHom :
      TameUnion p K →+* UniformSpace.Completion (TameUnion p K))
  { ι.toAlgebra with
    norm_smul_le := fun r x ↦ le_of_eq (by
      change ‖ι r * x‖ = ‖r‖ * ‖x‖
      rw [norm_mul]
      congr 1
      exact UniformSpace.Completion.norm_coe r) }

attribute [local instance] normedAlgebraUnionTameCompletion

/-- `NormedAlgebra K (TameCompletion p K)` structure. -/
@[instance_reducible]
def normedAlgebraBaseTameCompletion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] :
    NormedAlgebra K (TameCompletion p K) :=
  let ι : K →+* TameCompletion p K :=
    (algebraMap (TameUnion p K) (TameCompletion p K)).comp (algebraMap K (TameUnion p K))
  { ι.toAlgebra with
    norm_smul_le := fun r x ↦ le_of_eq (by
      change ‖algebraMap (TameUnion p K) (TameCompletion p K) (algebraMap K (TameUnion p K) r) *
        x‖ = ‖r‖ * ‖x‖
      rw [norm_mul, norm_algebraMap', norm_algebraMap']) }

attribute [local instance] normedAlgebraBaseTameCompletion

/-- Scalar tower `K → TameUnion p K → TameCompletion p K`. -/
theorem isScalarTowerTameCompletion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] :
    IsScalarTower K (TameUnion p K) (TameCompletion p K) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

attribute [local instance] isScalarTowerTameCompletion

/-- Norm density of `TameUnion p K` inside `TameCompletion p K`. -/
theorem denseRange_tameUnion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] :
    DenseRange (algebraMap (TameUnion p K) (TameCompletion p K)) :=
  UniformSpace.Completion.denseRange_coe

/-- Ultrametricity of `TameCompletion p K`. -/
theorem isUltrametricDistTameCompletion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] :
    IsUltrametricDist (TameCompletion p K) :=
  IsUltrametricDist.of_normedAlgebra K

attribute [local instance] isUltrametricDistTameCompletion

/-- Characteristic-zero inheritance for `TameCompletion p K`. -/
theorem charZeroTameCompletion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    CharZero (TameCompletion p K) :=
  (RingHom.charZero_iff (algebraMap K (TameCompletion p K)).injective).mp inferInstance

attribute [local instance] charZeroTameCompletion

/-- In characteristic zero, `TameCompletion p K` is a perfectoid field at `p`. -/
theorem isPerfectoidFieldTameCompletion (p : ℕ) [hp : Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    IsPerfectoidField p (TameCompletion p K) := by
  let C := TameCompletion p K
  have hp_norm_eq : ‖(p : C)‖ = ‖(p : K)‖ := by
    rw [← map_natCast (algebraMap K C) p, norm_algebraMap']
  have hp_pos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hp_lt1 : ‖(p : K)‖ < 1 := IsPerfectoidField.norm_natCast_lt_one p K
  refine isPerfectoidField_iff.mpr ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨x₀, hx₀1, hx₀ε⟩ := IsPerfectoidField.exists_one_lt_norm_lt p (K := K) hε
    refine ⟨algebraMap K C x₀, ?_, ?_⟩
    · rwa [norm_algebraMap']
    · rwa [norm_algebraMap']
  · rw [hp_norm_eq]
    exact hp_lt1
  · intro zMod
    obtain ⟨xPB, rfl⟩ := Ideal.Quotient.mk_surjective zMod
    have hx_le : ‖(xPB : C)‖ ≤ 1 :=
      isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp xPB.2)
    obtain ⟨u, hu_dist⟩ := Metric.denseRange_iff.mp (denseRange_tameUnion p K) (xPB : C) ‖(p : K)‖
      hp_pos
    rw [dist_eq_norm] at hu_dist
    have hu_le : ‖u‖ ≤ 1 := by
      rw [← norm_algebraMap' C u]
      have htri : ‖algebraMap (TameUnion p K) C u‖ ≤
          max ‖(xPB : C)‖ ‖(xPB : C) - algebraMap (TameUnion p K) C u‖ := by
        have h1 := IsUltrametricDist.norm_add_le_max (xPB : C)
          (-((xPB : C) - algebraMap (TameUnion p K) C u))
        rwa [norm_neg, neg_sub, add_sub_cancel] at h1
      exact htri.trans (max_le hx_le (hu_dist.le.trans hp_lt1.le))
    obtain ⟨E, hE, huE_mem⟩ := mem_tameUnion_iff.mp u.2
    have _instFinE : FiniteDimensional K E := hE.finiteDimensional
    have _instPerfE : IsPerfectoidField p E := hE.isPerfectoidField
    let uE : E := ⟨u.1, huE_mem⟩
    have huE_le : ‖uE‖ ≤ 1 := hu_le
    obtain ⟨vE, hvE_le, hvE_diff⟩ := exists_norm_sub_pow_le_natCast p E huE_le
    let vU : TameUnion p K := ⟨vE.1, le_tameUnion hE vE.2⟩
    let vC : C := algebraMap (TameUnion p K) C vU
    have hvC_le : ‖vC‖ ≤ 1 := by
      dsimp only [vC]
      rw [norm_algebraMap']
      exact hvE_le
    let I : Ideal (powerBoundedSubring C) := Ideal.span {(p : powerBoundedSubring C)}
    let vPB : powerBoundedSubring C :=
      ⟨vC, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hvC_le)⟩
    refine ⟨Ideal.Quotient.mk I vPB, ?_⟩
    change (Ideal.Quotient.mk I vPB) ^ p = Ideal.Quotient.mk I xPB
    rw [← (Ideal.Quotient.mk I).map_pow, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      powerBoundedSubring.dvd_iff_norm_le]
    change ‖(xPB : C) - vC ^ p‖ ≤ ‖(p : C)‖
    have huv_diff : ‖algebraMap (TameUnion p K) C u - vC ^ p‖ ≤ ‖(p : K)‖ := by
      dsimp only [vC]
      rw [← map_pow, ← map_sub, norm_algebraMap']
      have heq_norm : ‖u - vU ^ p‖ = ‖uE - vE ^ p‖ := rfl
      rw [heq_norm]
      refine hvE_diff.trans ?_
      rw [← map_natCast (algebraMap K E) p, norm_algebraMap']
    have hsplit : (xPB : C) - vC ^ p =
        ((xPB : C) - algebraMap (TameUnion p K) C u) +
          (algebraMap (TameUnion p K) C u - vC ^ p) := by
      ring
    rw [hsplit, hp_norm_eq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu_dist.le huv_diff)

end TameUnionAndCompletion

/-! ### 2. The Dense Tilted Tower Subfield `TameTiltUnion` -/

section TameTiltUnionSection

attribute [local instance]
  nontriviallyNormedFieldSpectralAlgClosure
  normedAlgebraSpectralAlgClosure
  isUltrametricDistSpectralAlgClosure
  isAlgClosedSpectralAlgClosure
  isAlgebraicSpectralAlgClosure
  charZeroSpectralAlgClosure
  isUltrametricDistIntermediateField
  completeSpaceIntermediateField
  charZeroIntermediateField
  normedAlgebraSpectralAlgClosureOfIntermediateField
  valuedTameUnion
  nontriviallyNormedFieldTameCompletion
  completeSpaceTameCompletion
  normedAlgebraUnionTameCompletion
  normedAlgebraBaseTameCompletion
  isScalarTowerTameCompletion
  isUltrametricDistTameCompletion
  charZeroTameCompletion
  isPerfectoidFieldTameCompletion

/-- Canonical isometric `NormedAlgebra (Tilt p K) (Tilt p (TameCompletion p K))` structure. -/
@[instance_reducible]
def normedAlgebraTiltTameCompletion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    NormedAlgebra (Tilt p K) (Tilt p (TameCompletion p K)) :=
  { (Tilt.mapAlgebra p K (TameCompletion p K)).toAlgebra with
    norm_smul_le := fun r x ↦ le_of_eq (by
      change ‖Tilt.mapAlgebra p K (TameCompletion p K) r * x‖ = ‖r‖ * ‖x‖
      rw [norm_mul, Tilt.norm_mapAlgebra]) }

/-- Canonical isometric `NormedAlgebra (Tilt p K) (Tilt p E)` structure for an intermediate field
`E` of `SpectralAlgClosure K`. -/
@[instance_reducible]
def normedAlgebraTiltStage (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K]
    (E : IntermediateField K (SpectralAlgClosure K)) [FiniteDimensional K E]
    [IsPerfectoidField p E] :
    NormedAlgebra (Tilt p K) (Tilt p E) :=
  { (Tilt.mapAlgebra p K E).toAlgebra with
    norm_smul_le := fun r x ↦ le_of_eq (by
      change ‖Tilt.mapAlgebra p K E r * x‖ = ‖r‖ * ‖x‖
      rw [norm_mul, Tilt.norm_mapAlgebra]) }

attribute [local instance] normedAlgebraTiltTameCompletion normedAlgebraTiltStage

/-- Isometric `NormedAlgebra E (TameCompletion p K)` structure for a stage `E ∈ TameTower p K`. -/
@[instance_reducible]
def normedAlgebraStageTameCompletion {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} (hE : TameTower p K E) :
    NormedAlgebra E (TameCompletion p K) :=
  let ι : E →+* TameCompletion p K :=
    (algebraMap (TameUnion p K) (TameCompletion p K)).comp
      (IntermediateField.inclusion (le_tameUnion hE)).toRingHom
  { ι.toAlgebra with
    norm_smul_le := fun r x ↦ le_of_eq (by
      change ‖algebraMap (TameUnion p K) (TameCompletion p K) ⟨r.1, le_tameUnion hE r.2⟩ * x‖ =
        ‖r‖ * ‖x‖
      rw [norm_mul, norm_algebraMap']
      rfl) }

/-- Canonical `Tilt p K`-algebra embedding `Tilt p E →ₐ[Tilt p K] Tilt p (TameCompletion p K)` for
a tower stage `E ∈ TameTower p K`. -/
def tiltStageAlgHom {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} [FiniteDimensional K E]
    [IsPerfectoidField p E] (hE : TameTower p K E) :
    Tilt p E →ₐ[Tilt p K] Tilt p (TameCompletion p K) :=
  let _instNAEC : NormedAlgebra E (TameCompletion p K) := normedAlgebraStageTameCompletion hE
  have _instSTKEC : IsScalarTower K E (TameCompletion p K) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ by
      change algebraMap K (TameCompletion p K) k =
        algebraMap (TameUnion p K) (TameCompletion p K) (algebraMap K (TameUnion p K) k)
      exact IsScalarTower.algebraMap_apply K (TameUnion p K) (TameCompletion p K) k
  { Tilt.mapAlgebra p E (TameCompletion p K) with
    commutes' := fun r ↦ by
      change (Tilt.mapAlgebra p E (TameCompletion p K)).comp (Tilt.mapAlgebra p K E) r =
        Tilt.mapAlgebra p K (TameCompletion p K) r
      rw [Tilt.mapAlgebra_comp p K E (TameCompletion p K)] }

/-- Functoriality of `tiltStageAlgHom` along inclusions `E ≤ F` in `TameTower p K`. -/
theorem tiltStageAlgHom_comp_of_le {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K]
    {E F : IntermediateField K (SpectralAlgClosure K)} [FiniteDimensional K E]
    [IsPerfectoidField p E] [FiniteDimensional K F] [IsPerfectoidField p F]
    (hE : TameTower p K E) (hF : TameTower p K F) (hEF : E ≤ F) :
    let _instNAEF : NormedAlgebra E F := normedAlgebraOfLe hEF
    ∀ x : Tilt p E, tiltStageAlgHom hF (Tilt.mapAlgebra p E F x) = tiltStageAlgHom hE x := by
  dsimp only
  let _instNAEF : NormedAlgebra E F := normedAlgebraOfLe hEF
  let _instNAEC : NormedAlgebra E (TameCompletion p K) := normedAlgebraStageTameCompletion hE
  let _instNAFC : NormedAlgebra F (TameCompletion p K) := normedAlgebraStageTameCompletion hF
  have _instSTEFC : IsScalarTower E F (TameCompletion p K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro x
  change (Tilt.mapAlgebra p F (TameCompletion p K)).comp (Tilt.mapAlgebra p E F) x =
    Tilt.mapAlgebra p E (TameCompletion p K) x
  rw [Tilt.mapAlgebra_comp p E F (TameCompletion p K)]

/-- `tiltStageAlgHom` is isometric. -/
theorem norm_tiltStageAlgHom {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} [FiniteDimensional K E]
    [IsPerfectoidField p E] (hE : TameTower p K E) (x : Tilt p E) :
    ‖tiltStageAlgHom hE x‖ = ‖x‖ := by
  let _instNAEC : NormedAlgebra E (TameCompletion p K) := normedAlgebraStageTameCompletion hE
  exact Tilt.norm_mapAlgebra p E (TameCompletion p K) x

private theorem sharp_tiltStageAlgHom {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} [FiniteDimensional K E]
    [IsPerfectoidField p E] (hE : TameTower p K E) (x : Tilt p E) :
    Tilt.sharp (tiltStageAlgHom hE x) =
      algebraMap (TameUnion p K) (TameCompletion p K)
        ⟨(Tilt.sharp x : E).1, le_tameUnion hE (Tilt.sharp x : E).2⟩ := by
  let _instNAEC : NormedAlgebra E (TameCompletion p K) := normedAlgebraStageTameCompletion hE
  exact Tilt.sharp_mapAlgebra p E (TameCompletion p K) x

/-- The directed union of the tilted tower subfields `Tilt p E` (`E ∈ TameTower p K`) inside
`Tilt p (TameCompletion p K)`. -/
def TameTiltUnion (p : ℕ) [Fact p.Prime] (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [IsPerfectoidField p K] :
    IntermediateField (Tilt p K) (Tilt p (TameCompletion p K)) where
  carrier := {y | ∃ (E : IntermediateField K (SpectralAlgClosure K))
    (_ : FiniteDimensional K E) (_ : IsPerfectoidField p E) (hE : TameTower p K E)
    (x : Tilt p E), tiltStageAlgHom hE x = y}
  add_mem' := by
    rintro y₁ y₂ ⟨E₁, _, _, hE₁, x₁, rfl⟩ ⟨E₂, _, _, hE₂, x₂, rfl⟩
    let ES : IntermediateField K (SpectralAlgClosure K) := E₁ ⊔ E₂
    have hsup : TameTower p K ES := hE₁.sup hE₂
    have _instFinS : FiniteDimensional K ES := hsup.finiteDimensional
    have _instPerfS : IsPerfectoidField p ES := hsup.isPerfectoidField
    let _instNA₁ : NormedAlgebra E₁ ES := normedAlgebraOfLe (le_sup_left : E₁ ≤ ES)
    let _instNA₂ : NormedAlgebra E₂ ES := normedAlgebraOfLe (le_sup_right : E₂ ≤ ES)
    refine ⟨ES, _instFinS, _instPerfS, hsup,
      Tilt.mapAlgebra p E₁ ES x₁ + Tilt.mapAlgebra p E₂ ES x₂, ?_⟩
    rw [map_add, tiltStageAlgHom_comp_of_le hE₁ hsup (le_sup_left : E₁ ≤ ES),
      tiltStageAlgHom_comp_of_le hE₂ hsup (le_sup_right : E₂ ≤ ES)]
  mul_mem' := by
    rintro y₁ y₂ ⟨E₁, _, _, hE₁, x₁, rfl⟩ ⟨E₂, _, _, hE₂, x₂, rfl⟩
    let ES : IntermediateField K (SpectralAlgClosure K) := E₁ ⊔ E₂
    have hsup : TameTower p K ES := hE₁.sup hE₂
    have _instFinS : FiniteDimensional K ES := hsup.finiteDimensional
    have _instPerfS : IsPerfectoidField p ES := hsup.isPerfectoidField
    let _instNA₁ : NormedAlgebra E₁ ES := normedAlgebraOfLe (le_sup_left : E₁ ≤ ES)
    let _instNA₂ : NormedAlgebra E₂ ES := normedAlgebraOfLe (le_sup_right : E₂ ≤ ES)
    refine ⟨ES, _instFinS, _instPerfS, hsup,
      Tilt.mapAlgebra p E₁ ES x₁ * Tilt.mapAlgebra p E₂ ES x₂, ?_⟩
    rw [map_mul, tiltStageAlgHom_comp_of_le hE₁ hsup (le_sup_left : E₁ ≤ ES),
      tiltStageAlgHom_comp_of_le hE₂ hsup (le_sup_right : E₂ ≤ ES)]
  inv_mem' := by
    rintro y ⟨E, _instFinE, _instPerfE, hE, x, rfl⟩
    exact ⟨E, _instFinE, _instPerfE, hE, x⁻¹, map_inv₀ _ x⟩
  algebraMap_mem' r := by
    let EB : IntermediateField K (SpectralAlgClosure K) := ⊥
    have hbot : TameTower p K EB := TameTower.bot
    have _instFinB : FiniteDimensional K EB := hbot.finiteDimensional
    have _instPerfB : IsPerfectoidField p EB := hbot.isPerfectoidField
    exact ⟨EB, _instFinB, _instPerfB, hbot, Tilt.mapAlgebra p K EB r,
      (tiltStageAlgHom hbot).commutes r⟩

/-- Membership characterization for `TameTiltUnion p K`. -/
@[simp]
theorem mem_tameTiltUnion_iff {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [IsPerfectoidField p K]
    {y : Tilt p (TameCompletion p K)} :
    y ∈ TameTiltUnion p K ↔
      ∃ (E : IntermediateField K (SpectralAlgClosure K))
        (_ : FiniteDimensional K E) (_ : IsPerfectoidField p E) (hE : TameTower p K E)
        (x : Tilt p E), tiltStageAlgHom hE x = y :=
  Iff.rfl

/-- Canonical `Tilt p K`-algebra embedding `Tilt p E →ₐ[Tilt p K] TameTiltUnion p K` for a tower
stage `E ∈ TameTower p K`. -/
def tiltStageToUnion {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} [FiniteDimensional K E]
    [IsPerfectoidField p E] (hE : TameTower p K E) :
    Tilt p E →ₐ[Tilt p K] TameTiltUnion p K :=
  { toFun := fun x ↦ ⟨tiltStageAlgHom hE x, ⟨E, inferInstance, inferInstance, hE, x, rfl⟩⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
    commutes' := fun r ↦ Subtype.ext ((tiltStageAlgHom hE).commutes r) }

/-- `tiltStageToUnion` is isometric. -/
theorem norm_tiltStageToUnion {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} [FiniteDimensional K E]
    [IsPerfectoidField p E] (hE : TameTower p K E) (x : Tilt p E) :
    ‖tiltStageToUnion hE x‖ = ‖x‖ :=
  norm_tiltStageAlgHom hE x

/-- Ultrametricity of `TameTiltUnion p K`. -/
theorem isUltrametricDistTameTiltUnion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    IsUltrametricDist (TameTiltUnion p K) :=
  IsUltrametricDist.of_normedAlgebra (Tilt p K)

attribute [local instance] isUltrametricDistTameTiltUnion

/-- Characteristic `p` witness for `TameTiltUnion p K`. -/
theorem charPTameTiltUnion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    CharP (TameTiltUnion p K) p :=
  charP_of_injective_ringHom (algebraMap (Tilt p K) (TameTiltUnion p K)).injective p

attribute [local instance] charPTameTiltUnion

/-- `PerfectRing` structure on `TameTiltUnion p K`. -/
theorem perfectRingTameTiltUnion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    PerfectRing (TameTiltUnion p K) p := by
  refine PerfectRing.ofSurjective (TameTiltUnion p K) p fun y ↦ ?_
  obtain ⟨E, _, _, hE, x, hx⟩ := mem_tameTiltUnion_iff.mp y.2
  obtain ⟨z, hz⟩ := surjective_frobenius (Tilt p E) p x
  refine ⟨tiltStageToUnion hE z, Subtype.ext ?_⟩
  change (tiltStageAlgHom hE z) ^ p = y.1
  rw [← map_pow, ← frobenius_def, hz, hx]

attribute [local instance] perfectRingTameTiltUnion

/-- `PerfectField` structure on `TameTiltUnion p K`. -/
theorem perfectFieldTameTiltUnion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    PerfectField (TameTiltUnion p K) :=
  PerfectRing.toPerfectField (TameTiltUnion p K) p

attribute [local instance] perfectFieldTameTiltUnion

/-- `TameTiltUnion p K` is algebraic over `Tilt p K`. -/
theorem isAlgebraicTameTiltUnion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    Algebra.IsAlgebraic (Tilt p K) (TameTiltUnion p K) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨E, _, _, hE, x, hx⟩ := mem_tameTiltUnion_iff.mp y.2
  have _instFinTilt : FiniteDimensional (Tilt p K) (Tilt p E) :=
    hE.tilt_finiteDimensional_and_finrank.1
  have hx_int : IsIntegral (Tilt p K) x := Algebra.IsIntegral.isIntegral x
  have hy_eq : tiltStageToUnion hE x = y := Subtype.ext hx
  rw [← hy_eq]
  exact (hx_int.map (tiltStageToUnion hE)).isAlgebraic

attribute [local instance] isAlgebraicTameTiltUnion

/-- Isometric `NormedAlgebra (TameTiltUnion p K) (Tilt p (TameCompletion p K))` structure. -/
@[instance_reducible]
def normedAlgebraTameTiltUnionCompletion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    NormedAlgebra (TameTiltUnion p K) (Tilt p (TameCompletion p K)) :=
  { (inferInstance : Algebra (TameTiltUnion p K) (Tilt p (TameCompletion p K))) with
    norm_smul_le := fun r x ↦ le_of_eq (norm_mul (r : Tilt p (TameCompletion p K)) x) }

attribute [local instance] normedAlgebraTameTiltUnionCompletion

private theorem exists_tameTiltUnion_approx_unit (p : ℕ) [hp : Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] {x : Tilt p (TameCompletion p K)} (hx : ‖x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : TameTiltUnion p K, ‖x - (u : Tilt p (TameCompletion p K))‖ < ε := by
  let C := TameCompletion p K
  have hp_norm_eq : ‖(p : C)‖ = ‖(p : K)‖ := by
    rw [← map_natCast (algebraMap K C) p, norm_algebraMap']
  have hp_pos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hp_lt1 : ‖(p : K)‖ < 1 := IsPerfectoidField.norm_natCast_lt_one p K
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε hp_lt1
  let N : ℕ := N₀ + 1
  have hsymm_pow : ∀ z : Tilt p C, ((frobeniusEquiv (Tilt p C) p).symm z) ^ p = z := fun z ↦ by
    rw [← frobeniusEquiv_def, RingEquiv.apply_symm_apply]
  have hfrob_iter : ∀ k : ℕ, (((frobeniusEquiv (Tilt p C) p).symm)^[k] x) ^ p ^ k = x := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', pow_mul, hsymm_pow, ih]
  let xN : Tilt p C := ((frobeniusEquiv (Tilt p C) p).symm)^[N] x
  have hxN_pow : xN ^ p ^ N = x := hfrob_iter N
  have hxN_le : ‖xN‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hpow_gt : 1 < ‖xN ^ p ^ N‖ := by
      rw [norm_pow]
      exact one_lt_pow₀ hgt (pow_ne_zero N hp.out.ne_zero)
    rw [hxN_pow] at hpow_gt
    exact hpow_gt.not_ge hx
  have hsharp_le : ‖Tilt.sharp xN‖ ≤ 1 := by
    rwa [← Tilt.norm_eq_norm_sharp]
  obtain ⟨u, hu_dist⟩ := Metric.denseRange_iff.mp (denseRange_tameUnion p K) (Tilt.sharp xN)
    ‖(p : K)‖ hp_pos
  rw [dist_eq_norm] at hu_dist
  have hu_le : ‖u‖ ≤ 1 := by
    rw [← norm_algebraMap' C u]
    have htri : ‖algebraMap (TameUnion p K) C u‖ ≤
        max ‖Tilt.sharp xN‖ ‖Tilt.sharp xN - algebraMap (TameUnion p K) C u‖ := by
      have h1 := IsUltrametricDist.norm_add_le_max (Tilt.sharp xN)
        (-(Tilt.sharp xN - algebraMap (TameUnion p K) C u))
      rwa [norm_neg, neg_sub, add_sub_cancel] at h1
    exact htri.trans (max_le hsharp_le (hu_dist.le.trans hp_lt1.le))
  obtain ⟨E, hE, huE_mem⟩ := mem_tameUnion_iff.mp u.2
  have _instFinE : FiniteDimensional K E := hE.finiteDimensional
  have _instPerfE : IsPerfectoidField p E := hE.isPerfectoidField
  let uE : E := ⟨u.1, huE_mem⟩
  obtain ⟨yE, hyE_le, hyE_diff⟩ := exists_tilt_sharp_approx p E (a := uE) hu_le
  let yU : TameTiltUnion p K := tiltStageToUnion hE yE
  let yN : Tilt p C := (yU : Tilt p C)
  have hyN_le : ‖yN‖ ≤ 1 := by
    dsimp only [yN, yU]
    change ‖tiltStageAlgHom hE yE‖ ≤ 1
    rw [norm_tiltStageAlgHom]
    exact hyE_le
  have hsharp_diff : ‖Tilt.sharp xN - Tilt.sharp yN‖ ≤ ‖(p : K)‖ := by
    have hyN_sharp : Tilt.sharp yN = algebraMap (TameUnion p K) C u +
        algebraMap (TameUnion p K) C
          ⟨(Tilt.sharp yE - uE : E).1, le_tameUnion hE (Tilt.sharp yE - uE : E).2⟩ := by
      dsimp only [yN, yU]
      change Tilt.sharp (tiltStageAlgHom hE yE) = _
      rw [sharp_tiltStageAlgHom, ← map_add]
      congr 1
      apply Subtype.ext
      change (Tilt.sharp yE : E).1 =
        (uE : SpectralAlgClosure K) + ((Tilt.sharp yE : E).1 - uE)
      ring
    have hsplit : Tilt.sharp xN - Tilt.sharp yN =
        (Tilt.sharp xN - algebraMap (TameUnion p K) C u) -
          algebraMap (TameUnion p K) C
            ⟨(Tilt.sharp yE - uE : E).1, le_tameUnion hE (Tilt.sharp yE - uE : E).2⟩ := by
      rw [hyN_sharp]
      ring
    rw [hsplit, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu_dist.le ?_)
    rw [norm_neg, norm_algebraMap']
    have heq_n : ‖(⟨(Tilt.sharp yE - uE : E).1, le_tameUnion hE (Tilt.sharp yE - uE : E).2⟩ :
        TameUnion p K)‖ = ‖Tilt.sharp yE - uE‖ := rfl
    rw [heq_n]
    refine hyE_diff.trans ?_
    rw [← map_natCast (algebraMap K E) p, norm_algebraMap']
  have hdiff_le : ‖xN - yN‖ ≤ ‖(p : K)‖ := by
    have hsub_le1 : ‖xN - yN‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxN_le ?_)
      rwa [norm_neg]
    have hadd_mod := norm_sharp_add_sub_le_natCast p C hsub_le1 hyN_le
    rw [sub_add_cancel, hp_norm_eq] at hadd_mod
    rw [Tilt.norm_eq_norm_sharp]
    have hsplit : Tilt.sharp (xN - yN) =
        (Tilt.sharp xN - Tilt.sharp yN) -
          (Tilt.sharp xN - (Tilt.sharp (xN - yN) + Tilt.sharp yN)) := by
      ring
    rw [hsplit, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsharp_diff ?_)
    rwa [norm_neg]
  refine ⟨yU ^ p ^ N, ?_⟩
  have hcoe_pow : ((yU ^ p ^ N : TameTiltUnion p K) : Tilt p C) = yN ^ p ^ N := rfl
  rw [hcoe_pow, ← hxN_pow, ← sub_pow_char_pow, norm_pow]
  have hN_le : N₀ ≤ p ^ N := le_trans (Nat.le_succ N₀) (Nat.lt_pow_self hp.out.one_lt).le
  calc
    ‖xN - yN‖ ^ p ^ N ≤ ‖(p : K)‖ ^ p ^ N :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff_le (p ^ N)
    _ ≤ ‖(p : K)‖ ^ N₀ := pow_le_pow_of_le_one hp_pos.le hp_lt1.le hN_le
    _ < ε := hN₀

/-- `TameTiltUnion p K` is norm-dense inside `Tilt p (TameCompletion p K)`. -/
theorem denseRange_tameTiltUnion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    DenseRange (algebraMap (TameTiltUnion p K) (Tilt p (TameCompletion p K))) := by
  let C := TameCompletion p K
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨s, hs⟩ := NormedField.exists_lt_norm (Tilt p K) ‖x‖
  have hs_pos : 0 < ‖s‖ := lt_of_le_of_lt (norm_nonneg x) hs
  let sC : Tilt p C := algebraMap (Tilt p K) (Tilt p C) s
  have hsC_norm : ‖sC‖ = ‖s‖ := norm_algebraMap' (Tilt p C) s
  have hsC_ne : sC ≠ 0 := norm_pos_iff.mp (hsC_norm.symm ▸ hs_pos)
  let x₀ : Tilt p C := sC⁻¹ * x
  have hx₀_le : ‖x₀‖ ≤ 1 := by
    dsimp only [x₀]
    rw [norm_mul, norm_inv, hsC_norm]
    exact inv_mul_le_one_of_le₀ hs.le hs_pos.le
  obtain ⟨u₀, hu₀⟩ := exists_tameTiltUnion_approx_unit p K hx₀_le (div_pos hε hs_pos)
  refine ⟨algebraMap (Tilt p K) (TameTiltUnion p K) s * u₀, ?_⟩
  rw [dist_eq_norm]
  have hcoe : algebraMap (TameTiltUnion p K) (Tilt p C)
      (algebraMap (Tilt p K) (TameTiltUnion p K) s * u₀) = sC * (u₀ : Tilt p C) := by
    rw [map_mul]
    rfl
  have hx_eq : x = sC * x₀ := by
    dsimp only [x₀]
    rw [← mul_assoc, mul_inv_cancel₀ hsC_ne, one_mul]
  rw [hcoe, hx_eq, ← mul_sub, norm_mul, hsC_norm]
  calc
    ‖s‖ * ‖x₀ - (u₀ : Tilt p C)‖ < ‖s‖ * (ε / ‖s‖) :=
      mul_lt_mul_of_pos_left hu₀ hs_pos
    _ = ε := mul_div_cancel₀ ε hs_pos.ne'

end TameTiltUnionSection

end PerfectoidField
