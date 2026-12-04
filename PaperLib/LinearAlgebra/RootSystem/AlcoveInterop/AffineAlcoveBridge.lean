module

public import TauCeti.LinearAlgebra.RootSystem.Basic
public import TauCeti.LinearAlgebra.RootSystem.AffineCartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating
public import PaperLib.LinearAlgebra.RootSystem.AlcovePath
public import PaperLib.LinearAlgebra.RootSystem.IteratedReflection
public import PaperLib.LinearAlgebra.RootSystem.KostantQPartition
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# Affine Weyl Group, Alcove Path, Cartan Kernel, and Kostant Partition Bridges

This module establishes interoperability bridges connecting `TauCeti`'s affine root system,
affine Cartan matrix, affine Weyl group, and dot-alternating Weyl numerator machinery with
`PaperLib`'s weight-space alcove paths, iterated root reflections, and `q`-analog Kostant
partition polynomials.

## Main declarations

* `LinearAlgebra.RootSystem.AlcoveInterop.alcoveStepRefl`,
  `LinearAlgebra.RootSystem.AlcoveInterop.alcoveHyperplaneCrossings`,
  `LinearAlgebra.RootSystem.AlcoveInterop.alcovePathReflProd`,
  `LinearAlgebra.RootSystem.AlcoveInterop.alcovePathReflProd_linear_root`,
  `LinearAlgebra.RootSystem.AlcoveInterop.alcovePath_endAlcove_in_affineWeylGroup`:
  explicit sequence of affine hyperplane crossings `(γ_t, l_t)` and folded product of affine
  reflections in `P.flip.affineWeylGroup` transporting an alcove along an alcove walk, whose
  linear part acts on roots via `RootPairing.listReflect`.
* `LinearAlgebra.RootSystem.AlcoveInterop.affineLength_le_length_hyperplaneCrossings`,
  `LinearAlgebra.RootSystem.AlcoveInterop.exists_hyperplaneCrossings_walk_eq_affineLength`,
  and `LinearAlgebra.RootSystem.AlcoveInterop.hyperplaneCrossings_eq_affineLength`:
  lower bound and attainment of `RootPairing.AffineCoxeter.alcoveLength` by affine
  hyperplane-crossing walks, and exact equivalence with reducedness for alcove paths to
  weight-lattice translates.
* `LinearAlgebra.RootSystem.AlcoveInterop.affineCartanLeftKernel`,
  `LinearAlgebra.RootSystem.AlcoveInterop.affineMarks_nullVector_cartanKernel`:
  characterization of the left null space of `b.affineCartanMatrix` as the rank-one `ℤ`-submodule
  spanned by the positive primitive null-root vector `b.affineMarks`.
* `LinearAlgebra.RootSystem.AlcoveInterop.kostantQAlternatingPairing`,
  `LinearAlgebra.RootSystem.AlcoveInterop.weylAlternating_kostantPartition_formula`:
  compatibility of `TauCeti.weylNumeratorBasis` and `TauCeti.IsDotAlternating` with
  `RootPairing.kostantQPartition` and `RootPairing.kostantQMultiplicity` at `q = 1`.
-/

public section

open Set Matrix

namespace LinearAlgebra.RootSystem.AlcoveInterop

/-! ### 1. Affine Hyperplane Crossings and Reflected Alcove Endpoints -/

section AlcoveCrossings

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The weight-space affine reflection across `H_{α_γ, l}` packaged as an element of
`P.flip.affineWeylGroup`. -/
def alcoveStepRefl (γ : ι) (l : ℤ) : P.flip.affineWeylGroup :=
  ⟨RootPairing.AlcovePath.weightAffineRefl P γ l,
    RootPairing.AlcovePath.weightAffineRefl_mem_affineWeylGroup P γ l⟩

/-- Definitional unfolding of `alcoveStepRefl`. -/
lemma alcoveStepRefl_def (γ : ι) (l : ℤ) :
    alcoveStepRefl P γ l =
      ⟨RootPairing.AlcovePath.weightAffineRefl P γ l,
        RootPairing.AlcovePath.weightAffineRefl_mem_affineWeylGroup P γ l⟩ := (rfl)

@[simp, grind =] theorem coe_alcoveStepRefl (γ : ι) (l : ℤ) :
    ((alcoveStepRefl P γ l : P.flip.affineWeylGroup) : M ≃ᵃ[R] M) =
      RootPairing.AlcovePath.weightAffineRefl P γ l := (rfl)

@[simp] theorem alcoveStepRefl_mul_self (γ : ι) (l : ℤ) :
    alcoveStepRefl P γ l * alcoveStepRefl P γ l = 1 :=
  Subtype.ext (RootPairing.AlcovePath.weightAffineRefl_mul_self P γ l)

/-- Coercing `alcoveStepRefl P γ l` to `M ≃ᵃ[R] M` recovers `P.flip.affineCoreflection γ l`. -/
theorem coe_alcoveStepRefl_eq_affineCoreflection (γ : ι) (l : ℤ) :
    ((alcoveStepRefl P γ l : P.flip.affineWeylGroup) : M ≃ᵃ[R] M) =
      P.flip.affineCoreflection γ (l : R) :=
  RootPairing.AlcovePath.weightAffineRefl_def P γ l

/-- The linear part of `alcoveStepRefl P γ l` is the root reflection `P.reflection γ`. -/
theorem linear_alcoveStepRefl (γ : ι) (l : ℤ) :
    ((alcoveStepRefl P γ l : P.flip.affineWeylGroup) : M ≃ᵃ[R] M).linear =
      P.reflection γ := by
  rw [coe_alcoveStepRefl_eq_affineCoreflection, RootPairing.linear_affineCoreflection]
  rfl

end AlcoveCrossings

section WithBase

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι] [Nonempty ι]

/-- The sequence of affine hyperplane labels `(γ_t, l_t) ∈ ι × ℤ` crossed by a root sequence `Γ`
starting from an alcove `A`. -/
noncomputable def alcoveHyperplaneCrossings (P : RootPairing ι R M N) (b : P.Base)
    (A : Set M) (Γ : List ι) : List (ι × ℤ) :=
  List.zip Γ (RootPairing.AlcovePath.alcoveStepLevelsFrom P b A Γ)

/-- Definitional unfolding of `alcoveHyperplaneCrossings`. -/
theorem alcoveHyperplaneCrossings_def (P : RootPairing ι R M N) (b : P.Base)
    (A : Set M) (Γ : List ι) :
    alcoveHyperplaneCrossings P b A Γ =
      List.zip Γ (RootPairing.AlcovePath.alcoveStepLevelsFrom P b A Γ) := (rfl)

@[simp, grind =] theorem alcoveHyperplaneCrossings_nil (P : RootPairing ι R M N) (b : P.Base)
    (A : Set M) :
    alcoveHyperplaneCrossings P b A [] = [] := by
  simp [alcoveHyperplaneCrossings_def]

@[simp, grind =] theorem length_alcoveHyperplaneCrossings (P : RootPairing ι R M N) (b : P.Base)
    (A : Set M) (Γ : List ι) :
    (alcoveHyperplaneCrossings P b A Γ).length = Γ.length := by
  simp [alcoveHyperplaneCrossings_def, RootPairing.AlcovePath.length_alcoveStepLevelsFrom]

/-- Folded product in `P.flip.affineWeylGroup` of the affine hyperplane reflections along `Γ`
starting from `A`, ordered so that `(alcovePathReflProd P b A Γ).1 '' A` is the terminal alcove. -/
noncomputable def alcovePathReflProd (P : RootPairing ι R M N) (b : P.Base)
    (A : Set M) (Γ : List ι) : P.flip.affineWeylGroup :=
  ((alcoveHyperplaneCrossings P b A Γ).map fun p ↦ alcoveStepRefl P p.1 p.2).reverse.prod

/-- Definitional unfolding of `alcovePathReflProd`. -/
theorem alcovePathReflProd_def (P : RootPairing ι R M N) (b : P.Base)
    (A : Set M) (Γ : List ι) :
    alcovePathReflProd P b A Γ =
      ((alcoveHyperplaneCrossings P b A Γ).map fun p ↦ alcoveStepRefl P p.1 p.2).reverse.prod :=
  (rfl)

@[simp, grind =] theorem alcovePathReflProd_nil (P : RootPairing ι R M N) (b : P.Base)
    (A : Set M) :
    alcovePathReflProd P b A [] = 1 := by
  simp [alcovePathReflProd_def]

@[simp, grind =] theorem map_fst_alcoveHyperplaneCrossings (P : RootPairing ι R M N)
    (b : P.Base) (A : Set M) (Γ : List ι) :
    (alcoveHyperplaneCrossings P b A Γ).map Prod.fst = Γ := by
  rw [alcoveHyperplaneCrossings_def, List.map_fst_zip]
  rw [RootPairing.AlcovePath.length_alcoveStepLevelsFrom]

/-- **Iterated reflection bridge**: the linear part of the folded affine reflection product
`alcovePathReflProd P b A Γ` acts on every root `P.root k` via `RootPairing.listReflect` along
the reversed root sequence `Γ.reverse`. -/
theorem alcovePathReflProd_linear_root (P : RootPairing ι R M N) (b : P.Base)
    (A : Set M) (Γ : List ι) (k : ι) :
    (alcovePathReflProd P b A Γ).1.linear (P.root k) =
      P.root (P.listReflect Γ.reverse k) := by
  rw [alcovePathReflProd_def]
  conv_rhs => rw [← map_fst_alcoveHyperplaneCrossings P b A Γ]
  generalize alcoveHyperplaneCrossings P b A Γ = L
  induction L generalizing k with
  | nil =>
    change (AffineEquiv.linearHom (1 : M ≃ᵃ[R] M)) (P.root k) = P.root (P.listReflect [] k)
    rw [map_one, RootPairing.listReflect_nil]
    rfl
  | cons p L ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, Subgroup.coe_mul]
    change (AffineEquiv.linearHom
      (((L.map fun q ↦ alcoveStepRefl P q.1 q.2).reverse.prod : P.flip.affineWeylGroup).1 *
        (alcoveStepRefl P p.1 p.2).1)) (P.root k) =
      P.root (P.listReflect ((L.map Prod.fst).reverse ++ [p.1]) k)
    rw [map_mul, mul_apply_eq_comp]
    change (((L.map fun q ↦ alcoveStepRefl P q.1 q.2).reverse.prod :
      P.flip.affineWeylGroup).1.linear) ((alcoveStepRefl P p.1 p.2).1.linear (P.root k)) = _
    rw [linear_alcoveStepRefl, ← RootPairing.root_reflectionPerm,
      RootPairing.listReflect_append, RootPairing.listReflect_cons, RootPairing.listReflect_nil]
    exact ih (P.reflectionPerm p.1 k)

end WithBase

section ArchimedeanWalks

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- Along an alcove step `A →[γ, l] A'`, the hyperplane crossings list prepends `(γ, l)`. -/
theorem alcoveHyperplaneCrossings_cons_of_step {A A' : Set M} {γ : ι} {l : ℤ}
    (hstep : RootPairing.AlcovePath.IsAlcoveStep P b A A' γ l) (Γ : List ι) :
    alcoveHyperplaneCrossings P b A (γ :: Γ) =
      (γ, l) :: alcoveHyperplaneCrossings P b A' Γ := by
  rw [alcoveHyperplaneCrossings_def,
    RootPairing.AlcovePath.alcoveStepLevelsFrom_cons_of_step P b hstep Γ,
    List.zip_cons_cons, alcoveHyperplaneCrossings_def]

/-- Concatenation compatibility of `alcoveHyperplaneCrossings` along consecutive alcove walks. -/
theorem alcoveHyperplaneCrossings_append {A B : Set M} {Γ₁ : List ι}
    (h₁ : RootPairing.AlcovePath.IsAlcovePathFrom P b A B Γ₁) (Γ₂ : List ι) :
    alcoveHyperplaneCrossings P b A (Γ₁ ++ Γ₂) =
      alcoveHyperplaneCrossings P b A Γ₁ ++ alcoveHyperplaneCrossings P b B Γ₂ := by
  rw [alcoveHyperplaneCrossings_def,
    RootPairing.AlcovePath.alcoveStepLevelsFrom_append P b h₁ Γ₂,
    List.zip_append (by simp [RootPairing.AlcovePath.length_alcoveStepLevelsFrom]),
    alcoveHyperplaneCrossings_def, alcoveHyperplaneCrossings_def]

/-- Along an alcove step `A →[γ, l] A'`, the folded affine reflection product right-multiplies
by `alcoveStepRefl P γ l`. -/
theorem alcovePathReflProd_cons_of_step {A A' : Set M} {γ : ι} {l : ℤ}
    (hstep : RootPairing.AlcovePath.IsAlcoveStep P b A A' γ l) (Γ : List ι) :
    alcovePathReflProd P b A (γ :: Γ) =
      alcovePathReflProd P b A' Γ * alcoveStepRefl P γ l := by
  simp [alcovePathReflProd_def, alcoveHyperplaneCrossings_cons_of_step P b hstep Γ]

/-- Every alcove walk `Γ` starting at `A` transports `A` to its terminal alcove `B` via the
folded affine reflection product `alcovePathReflProd P b A Γ ∈ P.flip.affineWeylGroup`. -/
theorem isAlcovePathFrom_endAlcove_eq_reflProd {A B : Set M} {Γ : List ι}
    (hΓ : RootPairing.AlcovePath.IsAlcovePathFrom P b A B Γ) :
    B = (alcovePathReflProd P b A Γ).1 '' A := by
  induction Γ generalizing A B with
  | nil =>
    obtain ⟨_, rfl⟩ := (RootPairing.AlcovePath.isAlcovePathFrom_nil P b A B).mp hΓ
    simp
  | cons γ Γ ih =>
    obtain ⟨A', l, hstep, hrest⟩ :=
      (RootPairing.AlcovePath.isAlcovePathFrom_cons P b A B γ Γ).mp hΓ
    have hA' : A' = RootPairing.AlcovePath.weightAffineRefl P γ l '' A :=
      hstep.eq_image_weightAffineRefl P b
    rw [ih hrest, alcovePathReflProd_cons_of_step P b hstep Γ, hA', Subgroup.coe_mul,
      AffineEquiv.coe_mul, Set.image_comp, coe_alcoveStepRefl]

/-- Every hyperplane crossing `(γ, l)` along an alcove walk `IsAlcovePathFrom P b A B Γ`
separates a pair of consecutive alcoves across the affine wall `weightAffineWall P γ l`. -/
theorem hyperplaneCrossings_step_wall_separation {A B : Set M} {Γ : List ι}
    (hΓ : RootPairing.AlcovePath.IsAlcovePathFrom P b A B Γ) {p : ι × ℤ}
    (hp : p ∈ alcoveHyperplaneCrossings P b A Γ) :
    ∃ A₁ A₂ : Set M, RootPairing.AlcovePath.IsAlcoveStep P b A₁ A₂ p.1 p.2 ∧
      (∀ ν ∈ A₁, P.coroot' p.1 ν < (p.2 : R)) ∧
      (∀ ν ∈ A₂, (p.2 : R) < P.coroot' p.1 ν) ∧
      A₂ = RootPairing.AlcovePath.weightAffineRefl P p.1 p.2 '' A₁ := by
  induction Γ generalizing A B with
  | nil =>
    simp at hp
  | cons γ Γ ih =>
    obtain ⟨A', l, hstep, hrest⟩ :=
      (RootPairing.AlcovePath.isAlcovePathFrom_cons P b A B γ Γ).mp hΓ
    rw [alcoveHyperplaneCrossings_cons_of_step P b hstep Γ, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · have hdef := (RootPairing.AlcovePath.isAlcoveStep_def P b A A' γ l).mp hstep
      exact ⟨A, A', hstep, hdef.2.2.1, hdef.2.2.2.1, hstep.eq_image_weightAffineRefl P b⟩
    · exact ih hrest hp'

/-- **Alcove-walk endpoint theorem in the affine Weyl group**: every alcove walk `Γ` starting at
the fundamental weight alcove `weightAlcove P b` terminates at `g.1 '' weightAlcove P b` for a
unique `g ∈ P.flip.affineWeylGroup`, given explicitly by `g = alcovePathReflProd P b _ Γ`.
For a walk to `weightAlcoveShift P b lam` (`lam ∈ P.weightLattice`), `g` coincides with
`alcoveTranslation P b hlam`. -/
theorem alcovePath_endAlcove_in_affineWeylGroup {B : Set M} {Γ : List ι}
    (hΓ : RootPairing.AlcovePath.IsAlcovePathFrom P b
      (RootPairing.AlcovePath.weightAlcove P b) B Γ) :
    (∃! g : P.flip.affineWeylGroup,
        B = g.1 '' RootPairing.AlcovePath.weightAlcove P b) ∧
      B = (alcovePathReflProd P b (RootPairing.AlcovePath.weightAlcove P b) Γ).1 ''
        RootPairing.AlcovePath.weightAlcove P b ∧
      ∀ {lam : M} (hlam : lam ∈ P.weightLattice),
        B = RootPairing.AlcovePath.weightAlcoveShift P b lam →
        alcovePathReflProd P b (RootPairing.AlcovePath.weightAlcove P b) Γ =
          RootPairing.AlcovePath.alcoveTranslation P b hlam := by
  have hB : B = (alcovePathReflProd P b (RootPairing.AlcovePath.weightAlcove P b) Γ).1 ''
      RootPairing.AlcovePath.weightAlcove P b :=
    isAlcovePathFrom_endAlcove_eq_reflProd P b hΓ
  refine ⟨⟨alcovePathReflProd P b (RootPairing.AlcovePath.weightAlcove P b) Γ, hB,
    fun g' hg' ↦ RootPairing.AlcovePath.eq_of_image_weightAlcove_eq P b (hg'.symm.trans hB)⟩,
    hB, fun {lam} hlam hshift ↦ ?_⟩
  exact RootPairing.AlcovePath.eq_alcoveTranslation_of_image_weightAlcove P b hlam
    (hB.symm.trans hshift)

/-- An alcove walk `Γ` to `weightAlcoveShift P b lam` exists if and only if `Γ` is the root
crossing sequence `wordToAlcoveRoots P b ω` of an affine Coxeter word `ω` representing
`alcoveTranslation P b hlam`. -/
theorem isAlcovePath_iff_exists_affineWordProd {lam : M} (hlam : lam ∈ P.weightLattice)
    (Γ : List ι) :
    RootPairing.AlcovePath.IsAlcovePath P b lam Γ ↔
      ∃ ω : List (Option b.flip.support),
        RootPairing.AffineCoxeter.affineWordProd P.flip b.flip ω =
          RootPairing.AlcovePath.alcoveTranslation P b hlam ∧
        RootPairing.AlcovePath.wordToAlcoveRoots P b ω = Γ := by
  constructor
  · intro hΓ
    let e := RootPairing.AlcovePath.alcovePathEquivAffineWord P b hlam
    refine ⟨(e ⟨Γ, hΓ⟩).1, (e ⟨Γ, hΓ⟩).2, ?_⟩
    exact RootPairing.AlcovePath.wordToAlcoveRoots_alcovePathEquivAffineWord P b hlam ⟨Γ, hΓ⟩
  · rintro ⟨ω, hω, rfl⟩
    exact RootPairing.AlcovePath.isAlcovePath_wordToAlcoveRoots P b hlam hω

end ArchimedeanWalks

/-! ### 2. Hyperplane Crossing Count vs. Affine Coxeter Length -/

section AffineLengthBridge

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- The number of affine hyperplane crossings along any alcove walk from `weightAlcove P b`
to `g.1 '' weightAlcove P b` is bounded below by the affine Coxeter length. -/
theorem affineLength_le_length_hyperplaneCrossings {g : P.flip.affineWeylGroup} {Γ : List ι}
    (hΓ : RootPairing.AlcovePath.IsAlcovePathFrom P b (RootPairing.AlcovePath.weightAlcove P b)
      (g.1 '' RootPairing.AlcovePath.weightAlcove P b) Γ) :
    RootPairing.AffineCoxeter.alcoveLength P.flip b.flip g.1 ≤
      (alcoveHyperplaneCrossings P b (RootPairing.AlcovePath.weightAlcove P b) Γ).length := by
  obtain ⟨ω, hω, rfl⟩ :=
    RootPairing.AlcovePath.exists_wordToAlcoveRootsFrom_of_isAlcovePathFrom P b 1 g
      (by simpa using hΓ)
  rw [one_mul] at hω
  rw [length_alcoveHyperplaneCrossings, RootPairing.AlcovePath.length_wordToAlcoveRootsFrom, ← hω]
  exact RootPairing.AffineCoxeter.alcoveLength_affineWordProd_le P.flip b.flip ω

/-- Every element `g ∈ P.flip.affineWeylGroup` admits an alcove walk from `weightAlcove P b`
to `g.1 '' weightAlcove P b` whose hyperplane crossing count attains `alcoveLength`. -/
theorem exists_hyperplaneCrossings_walk_eq_affineLength (g : P.flip.affineWeylGroup) :
    ∃ Γ : List ι,
      RootPairing.AlcovePath.IsAlcovePathFrom P b (RootPairing.AlcovePath.weightAlcove P b)
        (g.1 '' RootPairing.AlcovePath.weightAlcove P b) Γ ∧
      (alcoveHyperplaneCrossings P b (RootPairing.AlcovePath.weightAlcove P b) Γ).length =
        RootPairing.AffineCoxeter.alcoveLength P.flip b.flip g.1 := by
  obtain ⟨ω, hω, hlen⟩ :=
    RootPairing.AffineCoxeter.exists_affineWordProd_eq_length P.flip b.flip g
  refine ⟨RootPairing.AlcovePath.wordToAlcoveRoots P b ω, ?_, ?_⟩
  · have h0 := RootPairing.AlcovePath.isAlcovePathFrom_wordToAlcoveRootsFrom P b 1 ω
    simpa [RootPairing.AlcovePath.wordToAlcoveRoots_def, hω] using h0
  · rw [length_alcoveHyperplaneCrossings, RootPairing.AlcovePath.length_wordToAlcoveRoots, hlen]

/-- **Reduced alcove walks vs. minimal-length affine hyperplane-crossing expressions**:
for `lam ∈ P.weightLattice`, an alcove path `Γ` to `weightAlcoveShift P b lam` is reduced if and
only if its hyperplane crossing sequence `alcoveHyperplaneCrossings P b (weightAlcove P b) Γ` has
length equal to the affine Coxeter length of `alcoveTranslation P b hlam`. -/
theorem hyperplaneCrossings_eq_affineLength {lam : M} (hlam : lam ∈ P.weightLattice)
    (Γ : List ι) :
    RootPairing.AlcovePath.IsReducedAlcovePath P b lam Γ ↔
      RootPairing.AlcovePath.IsAlcovePath P b lam Γ ∧
      (alcoveHyperplaneCrossings P b (RootPairing.AlcovePath.weightAlcove P b) Γ).length =
        RootPairing.AffineCoxeter.alcoveLength P.flip b.flip
          (RootPairing.AlcovePath.alcoveTranslation P b hlam).1 := by
  rw [RootPairing.AlcovePath.isReducedAlcovePath_iff]
  constructor
  · rintro ⟨hΓ, hmin⟩
    refine ⟨hΓ, le_antisymm ?_ ?_⟩
    · obtain ⟨Γ₀, hΓ₀, hlen₀⟩ :=
        exists_hyperplaneCrossings_walk_eq_affineLength P b
          (RootPairing.AlcovePath.alcoveTranslation P b hlam)
      rw [RootPairing.AlcovePath.image_alcoveTranslation_weightAlcove] at hΓ₀
      rw [← RootPairing.AlcovePath.isAlcovePath_def] at hΓ₀
      have hle := hmin Γ₀ hΓ₀
      rw [length_alcoveHyperplaneCrossings] at hlen₀ ⊢
      omega
    · have hΓ' : RootPairing.AlcovePath.IsAlcovePathFrom P b
          (RootPairing.AlcovePath.weightAlcove P b)
          ((RootPairing.AlcovePath.alcoveTranslation P b hlam).1 ''
            RootPairing.AlcovePath.weightAlcove P b) Γ := by
        rw [RootPairing.AlcovePath.image_alcoveTranslation_weightAlcove]
        exact (RootPairing.AlcovePath.isAlcovePath_def P b lam Γ).mp hΓ
      exact affineLength_le_length_hyperplaneCrossings P b hΓ'
  · rintro ⟨hΓ, hlen⟩
    refine ⟨hΓ, fun Γ' hΓ' ↦ ?_⟩
    have hΓ'' : RootPairing.AlcovePath.IsAlcovePathFrom P b
        (RootPairing.AlcovePath.weightAlcove P b)
        ((RootPairing.AlcovePath.alcoveTranslation P b hlam).1 ''
          RootPairing.AlcovePath.weightAlcove P b) Γ' := by
      rw [RootPairing.AlcovePath.image_alcoveTranslation_weightAlcove]
      exact (RootPairing.AlcovePath.isAlcovePath_def P b lam Γ').mp hΓ'
    have h1 := affineLength_le_length_hyperplaneCrossings P b hΓ''
    rw [length_alcoveHyperplaneCrossings] at hlen h1
    omega

/-- Corollary: every reduced alcove walk `Γ` to `weightAlcoveShift P b lam` crosses exactly
`alcoveLength P.flip b.flip (alcoveTranslation P b hlam).1` affine root hyperplanes. -/
theorem hyperplaneCrossings_length_of_isReducedAlcovePath {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ : List ι} (hΓ : RootPairing.AlcovePath.IsReducedAlcovePath P b lam Γ) :
    (alcoveHyperplaneCrossings P b (RootPairing.AlcovePath.weightAlcove P b) Γ).length =
      RootPairing.AffineCoxeter.alcoveLength P.flip b.flip
        (RootPairing.AlcovePath.alcoveTranslation P b hlam).1 :=
  ((hyperplaneCrossings_eq_affineLength P b hlam Γ).mp hΓ).2

end AffineLengthBridge

/-! ### 3. Affine Marks, Imaginary Null Root, and Affine Cartan Kernel -/

section AffineCartanKernel

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] [Nonempty ι]

/-- The left null space `{v : Option b.support → ℤ | v ᵥ* b.affineCartanMatrix = 0}` of the
untwisted affine Cartan matrix `b.affineCartanMatrix`, realized as the kernel of
`Matrix.mulVecLin b.affineCartanMatrix.transpose`. -/
noncomputable def affineCartanLeftKernel (P : RootPairing ι R M N) (b : P.Base)
    [P.IsCrystallographic] : Submodule ℤ (Option b.support → ℤ) :=
  LinearMap.ker (Matrix.mulVecLin b.affineCartanMatrix.transpose)

/-- Definitional unfolding of `affineCartanLeftKernel`. -/
lemma affineCartanLeftKernel_def (P : RootPairing ι R M N) (b : P.Base)
    [P.IsCrystallographic] :
    affineCartanLeftKernel P b =
      LinearMap.ker (Matrix.mulVecLin b.affineCartanMatrix.transpose) := (rfl)

@[simp, grind =] theorem mem_affineCartanLeftKernel_iff (P : RootPairing ι R M N) (b : P.Base)
    [P.IsCrystallographic] {v : Option b.support → ℤ} :
    v ∈ affineCartanLeftKernel P b ↔ v ᵥ* b.affineCartanMatrix = 0 := by
  rw [affineCartanLeftKernel_def, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.mulVec_transpose]

/-- The primitive affine mark vector `b.affineMarks` belongs to `affineCartanLeftKernel P b`. -/
theorem affineMarks_mem_affineCartanLeftKernel (P : RootPairing ι R M N) (b : P.Base)
    [P.IsCrystallographic] :
    b.affineMarks ∈ affineCartanLeftKernel P b :=
  (mem_affineCartanLeftKernel_iff P b).mpr b.affineMarks_vecMul_affineCartanMatrix

/-- Pairing the affine simple roots `b.affineSimpleRootIndex k` weighted by `b.affineMarks k`
against any affine simple coroot yields zero. -/
theorem affineSimpleRootIndex_null_pairing (P : RootPairing ι R M N) (b : P.Base)
    [P.IsCrystallographic] (l : Option b.support) :
    ∑ k : Option b.support,
      b.affineMarks k * P.pairingIn ℤ (b.affineSimpleRootIndex k) (b.affineSimpleRootIndex l) =
      0 := by
  have h0 := congrFun b.affineMarks_vecMul_affineCartanMatrix l
  simpa [vecMul, dotProduct, b.affineCartanMatrix_apply] using h0

/-- **Imaginary null-root and affine Cartan kernel bridge**:
for a crystallographic root system `P` with base `b` over an integral domain `R` of
characteristic zero:
1. `b.affineMarks` satisfies `b.affineMarks ᵥ* b.affineCartanMatrix = 0` and
   `b.affineCartanMatrix.transpose *ᵥ b.affineMarks = 0`, with `b.affineMarks none = 1` and
   `P.root b.highestRoot = ∑ i : b.support, b.affineMarks (some i) • P.root i`.
2. The left kernel of `b.affineCartanMatrix` is spanned by `b.affineMarks`:
   `v ∈ affineCartanLeftKernel P b ↔ v = v none • b.affineMarks`.
(Strict positivity `0 < b.affineMarks k` in the reduced irreducible case is recorded in
`affineMarks_pos_of_isIrreducible`.) -/
theorem affineMarks_nullVector_cartanKernel (P : RootPairing ι R M N) (b : P.Base)
    [P.IsCrystallographic] [IsDomain R] [P.IsRootSystem] :
    b.affineMarks ᵥ* b.affineCartanMatrix = 0 ∧
      b.affineCartanMatrix.transpose *ᵥ b.affineMarks = 0 ∧
      b.affineMarks none = 1 ∧
      P.root b.highestRoot = ∑ i : b.support, b.affineMarks (some i) • P.root i ∧
      (∀ v : Option b.support → ℤ,
        v ∈ affineCartanLeftKernel P b ↔ v = v none • b.affineMarks) ∧
      affineCartanLeftKernel P b = Submodule.span ℤ {b.affineMarks} := by
  refine ⟨b.affineMarks_vecMul_affineCartanMatrix,
    by rw [Matrix.mulVec_transpose]; exact b.affineMarks_vecMul_affineCartanMatrix,
    b.affineMarks_none, b.root_highestRoot_eq_sum_affineMarks,
    fun v ↦ (mem_affineCartanLeftKernel_iff P b).trans b.vecMul_affineCartanMatrix_eq_zero_iff, ?_⟩
  ext v
  rw [mem_affineCartanLeftKernel_iff, b.vecMul_affineCartanMatrix_eq_zero_iff,
    Submodule.mem_span_singleton]
  exact ⟨fun hv ↦ ⟨v none, hv.symm⟩, fun ⟨c, hc⟩ ↦ by
    subst hc; simp [b.affineMarks_none]⟩

/-- Positivity of every mark component in an irreducible reduced crystallographic root pairing. -/
theorem affineMarks_pos_of_isIrreducible (P : RootPairing ι R M N) (b : P.Base)
    [P.IsCrystallographic] [IsDomain R] [P.IsReduced] [P.IsIrreducible]
    (k : Option b.support) : 0 < b.affineMarks k :=
  b.affineMarks_pos k

end AffineCartanKernel

/-! ### 4. Dot-Alternating Weyl Numerator Basis and Kostant Partition Formula -/

section WeylAlternatingKostant

section RingBase

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι]

/-- The alternating `q`-Kostant partition pairing of an element `f : AddMonoidAlgebra ℤ M`
at weight `mu : M`: `∑ x, f.coeff x • kostantQPartition P b (x - mu)`. -/
noncomputable def kostantQAlternatingPairing (P : RootPairing ι R M N) (b : P.Base)
    (f : AddMonoidAlgebra ℤ M) (mu : M) : Polynomial ℤ :=
  f.coeff.sum fun x c ↦ c • RootPairing.kostantQPartition (P := P) b (x - mu)

/-- Definitional unfolding of `kostantQAlternatingPairing`. -/
lemma kostantQAlternatingPairing_def (P : RootPairing ι R M N) (b : P.Base)
    (f : AddMonoidAlgebra ℤ M) (mu : M) :
    kostantQAlternatingPairing P b f mu =
      f.coeff.sum fun x c ↦ c • RootPairing.kostantQPartition (P := P) b (x - mu) := (rfl)

@[simp] theorem kostantQAlternatingPairing_zero (P : RootPairing ι R M N) (b : P.Base)
    (mu : M) :
    kostantQAlternatingPairing P b 0 mu = 0 := by
  simp [kostantQAlternatingPairing_def]

/-- Evaluating `kostantQAlternatingPairing P b f mu` at `q = 1` recovers the integer Kostant
partition pairing `f.coeff.sum fun x c ↦ c * (kostantPartition P b (x - mu) : ℤ)`. -/
@[simp, grind =] theorem eval_one_kostantQAlternatingPairing (P : RootPairing ι R M N) (b : P.Base)
    (f : AddMonoidAlgebra ℤ M) (mu : M) :
    (kostantQAlternatingPairing P b f mu).eval 1 =
      f.coeff.sum fun x c ↦ c * (TauCeti.kostantPartition (P := P) b (x - mu) : ℤ) := by
  rw [kostantQAlternatingPairing_def, Finsupp.sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, zsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_intCast,
    RootPairing.eval_one_kostantQPartition]
  rfl

/-- For `weylNumerator P b lam`, evaluating `kostantQAlternatingPairing` at `q = 1` recovers
`(kostantQMultiplicity P b lam mu).eval 1 = kostantMultiplicity P b lam mu`. -/
theorem eval_one_kostantQAlternatingPairing_weylNumerator (P : RootPairing ι R M N) (b : P.Base)
    [IsDomain R] [Invertible (2 : R)] [P.IsCrystallographic] [P.IsReduced]
    [Fintype P.weylGroup] (lam mu : M) :
    (kostantQAlternatingPairing P b (TauCeti.weylNumerator P b lam) mu).eval 1 =
      (RootPairing.kostantQMultiplicity P b lam mu).eval 1 := by
  rw [eval_one_kostantQAlternatingPairing,
    RootPairing.sum_coeff_weylNumerator_mul_kostantPartition,
    RootPairing.eval_one_kostantQMultiplicity]

end RingBase

section FieldBase

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]

/-- **Dot-alternating Weyl numerator basis and Kostant partition formula**:
1. Every dot-alternating element `f ∈ TauCeti.dotAlternatingSubmodule P b` is a finite `ℤ`-linear
   combination of `TauCeti.weylNumeratorBasis P b` on `TauCeti.openDotDominantChamber P b`, and
   pairing `f * weylDenominator P b` with `kostantQPartition` evaluated at `q = 1` extracts
   `f.coeff mu`.
2. On every basis element `TauCeti.weylNumeratorBasis P b ⟨lam, hlam⟩`, the `q = 1` specialization
   of `kostantQAlternatingPairing` equals the alternating Weyl-group sum over
   `RootPairing.weylAlternationSet P b lam mu` of `(kostantQPartition P b (w •_ρ lam - mu)).eval 1`.
3. Whenever `χ * TauCeti.weylDenominator P b` equals
   `(TauCeti.weylNumeratorBasis P b ⟨lam, hlam⟩ : AddMonoidAlgebra ℤ M)`,
   Kostant's weight multiplicity formula holds:
   `χ.coeff mu = (kostantQMultiplicity P b lam mu).eval 1`. -/
theorem weylAlternating_kostantPartition_formula (P : RootPairing ι R M N) (b : P.Base)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [Fintype P.weylGroup] :
    (∀ f : TauCeti.dotAlternatingSubmodule P b,
      (f : AddMonoidAlgebra ℤ M) =
        ∑ mu ∈ @Finset.filter M (· ∈ TauCeti.openDotDominantChamber P b)
            (Classical.decPred _) (f : AddMonoidAlgebra ℤ M).coeff.support,
          (f : AddMonoidAlgebra ℤ M).coeff mu • TauCeti.weylNumerator P b mu) ∧
    (∀ (f : AddMonoidAlgebra ℤ M) (mu : M),
      (kostantQAlternatingPairing P b (f * TauCeti.weylDenominator P b) mu).eval 1 =
        f.coeff mu) ∧
    (∀ (lam : TauCeti.openDotDominantChamber P b) (mu : M),
      (kostantQAlternatingPairing P b
          (TauCeti.weylNumeratorBasis P b lam : AddMonoidAlgebra ℤ M) mu).eval 1 =
        ∑ w ∈ RootPairing.weylAlternationSet P b lam.1 mu,
          (TauCeti.weylSign P b w : ℤ) *
            (RootPairing.kostantQPartition (P := P) b
              (TauCeti.dotAction P b w lam.1 - mu)).eval 1) ∧
    (∀ (χ : AddMonoidAlgebra ℤ M) (lam : TauCeti.openDotDominantChamber P b),
      χ * TauCeti.weylDenominator P b =
        (TauCeti.weylNumeratorBasis P b lam : AddMonoidAlgebra ℤ M) →
      ∀ mu : M, χ.coeff mu = (RootPairing.kostantQMultiplicity P b lam.1 mu).eval 1) := by
  refine ⟨fun f ↦ ?_, fun f mu ↦ ?_, fun lam mu ↦ ?_, fun χ lam hχ mu ↦ ?_⟩
  · convert (TauCeti.mem_dotAlternatingSubmodule.mp f.2).eq_sum_weylNumerator
  · rw [eval_one_kostantQAlternatingPairing,
      RootPairing.sum_coeff_mul_weylDenominator_mul_kostantPartition]
  · rw [TauCeti.coe_weylNumeratorBasis, eval_one_kostantQAlternatingPairing_weylNumerator,
      RootPairing.kostantQMultiplicity_eq_sum_weylAlternationSet,
      ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, zsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_intCast]
    rfl
  · rw [TauCeti.coe_weylNumeratorBasis] at hχ
    rw [RootPairing.coeff_eq_kostantMultiplicity_of_mul_weylDenominator_eq_weylNumerator P b hχ mu,
      RootPairing.eval_one_kostantQMultiplicity]

end FieldBase

end WeylAlternatingKostant

/-! ### 5. Non-Vacuity Witnesses on Rational `A₁` and `A₂` -/

section Witnesses

local instance instNonemptyNumRootsA2 : Nonempty (Fin (TauCeti.DynkinType.A 2).numRoots) :=
  ⟨⟨0, by decide⟩⟩

local instance instNonemptyNumRootsA1 : Nonempty (Fin (TauCeti.DynkinType.A 1).numRoots) :=
  ⟨⟨0, by decide⟩⟩

/-- Non-vacuity witness for Section 1 & Section 2: in the rational `A₂` root system on `Fin 2 → ℚ`,
the empty alcove walk `[]` at `0 ∈ P.weightLattice` is a reduced alcove path whose hyperplane
crossing list is empty and matches `alcoveLength = 0`, with `alcoveTranslation = 1`. -/
theorem nonvacuity_alcovePath_and_hyperplaneCrossings_A_two
    (ht : (TauCeti.DynkinType.A 2).Valid := by decide) :
    let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 2).rationalBase ht
    let h0 : (0 : Fin (TauCeti.DynkinType.A 2).rank → ℚ) ∈ P.weightLattice :=
      zero_mem P.weightLattice
    RootPairing.AlcovePath.IsReducedAlcovePath P b 0 [] ∧
      (alcoveHyperplaneCrossings P b (RootPairing.AlcovePath.weightAlcove P b) []).length = 0 ∧
      RootPairing.AffineCoxeter.alcoveLength P.flip b.flip
        (RootPairing.AlcovePath.alcoveTranslation P b h0).1 = 0 ∧
      alcovePathReflProd P b (RootPairing.AlcovePath.weightAlcove P b) [] =
        RootPairing.AlcovePath.alcoveTranslation P b h0 := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
  let b := (TauCeti.DynkinType.A 2).rationalBase ht
  have h0 : (0 : Fin (TauCeti.DynkinType.A 2).rank → ℚ) ∈ P.weightLattice :=
    zero_mem P.weightLattice
  have hwalk : RootPairing.AlcovePath.IsAlcovePath P b 0 [] :=
    RootPairing.AlcovePath.isAlcovePath_zero_nil P b
  have htr : RootPairing.AlcovePath.alcoveTranslation P b h0 = 1 :=
    RootPairing.AlcovePath.alcoveTranslation_zero P b
  have hlen : RootPairing.AffineCoxeter.alcoveLength P.flip b.flip
      (RootPairing.AlcovePath.alcoveTranslation P b h0).1 = 0 := by
    rw [htr, Subgroup.coe_one, RootPairing.AffineCoxeter.alcoveLength_one]
  have hlen0 :
      (alcoveHyperplaneCrossings P b (RootPairing.AlcovePath.weightAlcove P b) []).length = 0 :=
    by rw [length_alcoveHyperplaneCrossings, List.length_nil]
  have hred : RootPairing.AlcovePath.IsReducedAlcovePath P b 0 [] :=
    (hyperplaneCrossings_eq_affineLength P b h0 []).mpr ⟨hwalk, hlen0.trans hlen.symm⟩
  have hprod : alcovePathReflProd P b (RootPairing.AlcovePath.weightAlcove P b) [] =
      RootPairing.AlcovePath.alcoveTranslation P b h0 := by
    rw [alcovePathReflProd_nil, htr]
  exact ⟨hred, hlen0, hlen, hprod⟩

/-- Non-vacuity witness for Section 3: in the rational `A₂` root system, the affine mark vector
`b.affineMarks` lies in `affineCartanLeftKernel P b`, satisfies `b.affineMarks none = 1`, and is
strictly positive on every affine Dynkin node. -/
theorem nonvacuity_affineMarks_cartanKernel_A_two
    (ht : (TauCeti.DynkinType.A 2).Valid := by decide) :
    let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 2).rationalBase ht
    b.affineMarks ∈ affineCartanLeftKernel P b ∧
      b.affineMarks none = 1 ∧
      ∀ k : Option b.support, 0 < b.affineMarks k := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
  let b := (TauCeti.DynkinType.A 2).rationalBase ht
  exact ⟨affineMarks_mem_affineCartanLeftKernel P b, b.affineMarks_none,
    affineMarks_pos_of_isIrreducible P b⟩

/-- Non-vacuity witness for Section 4: in the rational `A₁` root system, the zero weight lies in
`openDotDominantChamber`, `weylDenominator` lies in `dotAlternatingSubmodule`, and pairing `1 * D`
with `kostantQPartition` at `q = 1` evaluates to `1`. -/
theorem nonvacuity_weylAlternating_kostantQPartition_A_one
    (ht : (TauCeti.DynkinType.A 1).Valid := by decide) :
    let P := (TauCeti.DynkinType.A 1).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 1).rationalBase ht
    (0 : Fin (TauCeti.DynkinType.A 1).rank → ℚ) ∈ TauCeti.openDotDominantChamber P b ∧
      TauCeti.weylDenominator P b ∈ TauCeti.dotAlternatingSubmodule P b ∧
      (kostantQAlternatingPairing P b (1 * TauCeti.weylDenominator P b) 0).eval 1 = 1 := by
  let P := (TauCeti.DynkinType.A 1).rationalRootSystem ht
  let b := (TauCeti.DynkinType.A 1).rationalBase ht
  have hfin : Finite P.weylGroup :=
    Finite.of_injective _ (RootPairing.weylGroupToPerm_injective P)
  cases nonempty_fintype P.weylGroup
  have hmem : (0 : Fin (TauCeti.DynkinType.A 1).rank → ℚ) ∈ TauCeti.openDotDominantChamber P b := by
    rw [TauCeti.mem_openDotDominantChamber, zero_add]
    exact TauCeti.weylVector_mem_openDominantChamber P b
  have halt : TauCeti.weylDenominator P b ∈ TauCeti.dotAlternatingSubmodule P b :=
    TauCeti.mem_dotAlternatingSubmodule.mpr (TauCeti.isDotAlternating_weylDenominator P b)
  have hm := (weylAlternating_kostantPartition_formula P b).2.1 1 0
  have hcoeff1 : (1 : AddMonoidAlgebra ℤ (Fin (TauCeti.DynkinType.A 1).rank → ℚ)).coeff 0 = 1 := by
    rw [AddMonoidAlgebra.one_def]
    exact Finsupp.single_eq_same
  exact ⟨hmem, halt, hm.trans hcoeff1⟩

/-- Non-degenerate length-1 witness for Sections 1 & 2: in the rational `A₂` root system,
crossing the affine highest-root wall `none` from `weightAlcove P b` produces a length-1 alcove
walk `Γ = wordToAlcoveRoots P b [none]` to `g.1 '' weightAlcove P b` with `g ≠ 1`,
hyperplane crossing count `1 = alcoveLength P.flip b.flip g.1`, and `alcovePathReflProd = g`. -/
theorem nonvacuity_nontrivial_alcoveWalk_A_two
    (ht : (TauCeti.DynkinType.A 2).Valid := by decide) :
    let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 2).rationalBase ht
    let g := RootPairing.AffineCoxeter.affineSimpleRefl P.flip b.flip none
    let Γ := RootPairing.AlcovePath.wordToAlcoveRoots P b [none]
    g ≠ 1 ∧
      RootPairing.AlcovePath.IsAlcovePathFrom P b
        (RootPairing.AlcovePath.weightAlcove P b)
        (g.1 '' RootPairing.AlcovePath.weightAlcove P b) Γ ∧
      (alcoveHyperplaneCrossings P b (RootPairing.AlcovePath.weightAlcove P b) Γ).length = 1 ∧
      RootPairing.AffineCoxeter.alcoveLength P.flip b.flip g.1 = 1 ∧
      alcovePathReflProd P b (RootPairing.AlcovePath.weightAlcove P b) Γ = g := by
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
  let b := (TauCeti.DynkinType.A 2).rationalBase ht
  let g := RootPairing.AffineCoxeter.affineSimpleRefl P.flip b.flip none
  let Γ := RootPairing.AlcovePath.wordToAlcoveRoots P b [none]
  have hg_word : RootPairing.AffineCoxeter.affineWordProd P.flip b.flip [none] = g := by
    rw [RootPairing.AffineCoxeter.affineWordProd_cons,
      RootPairing.AffineCoxeter.affineWordProd_nil, mul_one]
  have hΓ : RootPairing.AlcovePath.IsAlcovePathFrom P b
      (RootPairing.AlcovePath.weightAlcove P b)
      (g.1 '' RootPairing.AlcovePath.weightAlcove P b) Γ := by
    have h0 := RootPairing.AlcovePath.isAlcovePathFrom_wordToAlcoveRootsFrom P b 1 [none]
    rw [one_mul, hg_word, Subgroup.coe_one, AffineEquiv.coe_one, Set.image_id] at h0
    simpa [Γ, RootPairing.AlcovePath.wordToAlcoveRoots_def] using h0
  have hprod : alcovePathReflProd P b (RootPairing.AlcovePath.weightAlcove P b) Γ = g :=
    RootPairing.AlcovePath.eq_of_image_weightAlcove_eq P b
      (isAlcovePathFrom_endAlcove_eq_reflProd P b hΓ).symm
  have hlenΓ : Γ.length = 1 := RootPairing.AlcovePath.length_wordToAlcoveRoots P b [none]
  have hcross : (alcoveHyperplaneCrossings P b
      (RootPairing.AlcovePath.weightAlcove P b) Γ).length = 1 := by
    rw [length_alcoveHyperplaneCrossings, hlenΓ]
  have hg_ne : g ≠ 1 := by
    intro hg1
    obtain ⟨γ, hγ⟩ := List.length_eq_one_iff.mp hlenΓ
    have hlin := alcovePathReflProd_linear_root P b
      (RootPairing.AlcovePath.weightAlcove P b) Γ γ
    rw [hprod, hg1, Subgroup.coe_one, hγ] at hlin
    change (AffineEquiv.linearHom (1 : (Fin (TauCeti.DynkinType.A 2).rank → ℚ) ≃ᵃ[ℚ] _))
      (P.root γ) = P.root (P.listReflect [γ].reverse γ) at hlin
    rw [map_one] at hlin
    change P.root γ = P.root (P.listReflect [γ].reverse γ) at hlin
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, RootPairing.listReflect_cons,
      RootPairing.listReflect_nil, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self] at hlin
    have h2 : (2 : ℚ) • P.root γ = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hlin
    have h0 : P.root γ = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    exact P.ne_zero γ h0
  have hlen_le : RootPairing.AffineCoxeter.alcoveLength P.flip b.flip g.1 ≤ 1 := by
    rw [← hg_word]
    exact RootPairing.AffineCoxeter.alcoveLength_affineWordProd_le P.flip b.flip [none]
  have hlen_ne : RootPairing.AffineCoxeter.alcoveLength P.flip b.flip g.1 ≠ 0 :=
    fun h0 ↦ hg_ne (RootPairing.AffineCoxeter.eq_one_of_alcoveLength_eq_zero P.flip b.flip h0)
  have hlen_eq : RootPairing.AffineCoxeter.alcoveLength P.flip b.flip g.1 = 1 :=
    le_antisymm hlen_le (Nat.pos_of_ne_zero hlen_ne)
  exact ⟨hg_ne, hΓ, hcross, hlen_eq, hprod⟩

end Witnesses

end LinearAlgebra.RootSystem.AlcoveInterop
