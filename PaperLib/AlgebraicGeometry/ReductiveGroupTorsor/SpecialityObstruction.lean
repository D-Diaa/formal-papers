module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.CohomologicalInvariant.ReductiveComparison
public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.HopfGaloisTorsor.ConstantGroup
public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.QuasiAlgClosed
public import PaperLib.FieldTheory.Galois.PClosedField

import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Representation
import TauCeti.RingTheory.Etale.Torsor.Basic

/-!
# Speciality, Grothendieck–Merkurjev Torsion Primes, and Smooth-Reduction Obstructions

Develops speciality, $C_1$-triviality, Grothendieck and Merkurjev torsion-prime predicates, and
the Reichstein–Vistoli smooth-reduction obstruction theorem over `PointedFieldFunctor`,
`TorsorFunctorMorphism`, `hopfTorsorFunctor`, `Field.IsC1`, and `Field.IsPClosed`.

## Main declarations (in `namespace AlgebraicGeometry`)

- **Predicates**: `PointedFieldFunctor.IsSepClosedTrivial`, `PointedFieldFunctor.IsSpecial`,
  `PointedFieldFunctor.IsC1Trivial`, `TorsorFunctorMorphism.AdmitsStructureReduction`,
  `PointedFieldFunctor.HasGrothendieckTorsionPrimes`,
  `PointedFieldFunctor.HasMerkurjevTorsionPrimes` (`_def`/`_iff` APIs).
- **Vanishing, TFAE & Obstruction**: `PointedFieldFunctor.IsC1Trivial.of_isSpecial`,
  `PointedFieldFunctor.hopfTorsorFunctor_isSepClosedTrivial`,
  `PointedFieldFunctor.IsC1Trivial.eq_triv_of_finite`,
  `PointedFieldFunctor.IsC1Trivial.eq_triv_of_trdeg_le_one`,
  `PointedFieldFunctor.IsC1Trivial.eq_triv_of_toENat_trdeg_le_one`,
  `TorsorFunctorMorphism.app_eq_triv_of_descendsTo_trdeg_le_one`,
  `TorsorFunctorMorphism.app_eq_triv_of_descendsTo_toENat_trdeg_le_one`,
  `TorsorFunctorMorphism.app_eq_triv_of_forall_descendsTo_trdeg_le_one`,
  `PointedFieldFunctor.HasGrothendieckTorsionPrimes.eq_triv_of_isPClosed_of_notMem`,
  `PointedFieldFunctor.isSpecial_tfae`,
  `TorsorFunctorMorphism.not_admitsStructureReduction_of_forall_pClosed_descendsTo`,
  `TorsorFunctorMorphism.not_admitsStructureReduction_of_hasMerkurjevTorsionPrimes`,
  `TorsorFunctorMorphism.not_admitsStructureReduction_constantZMod_of_charP`.
- **Witnesses**: `PointedFieldFunctor.trivial`, `PointedFieldFunctor.trivial_isSpecial`,
  `PointedFieldFunctor.trivial_isC1Trivial`,
  `PointedFieldFunctor.trivial_hasGrothendieckTorsionPrimes_empty`,
  `PointedFieldFunctor.trivial_hasMerkurjevTorsionPrimes_empty`,
  `hopfTorsorFunctor_algClosure_rat_zmodTwo_isSepClosedTrivial`,
  `hopfTorsorFunctor_algClosure_rat_zmodTwo_not_isC1Trivial`,
  `hopfTorsorFunctor_algClosure_rat_zmodTwo_not_isSpecial`, `exists_not_isSepClosedTrivial`,
  `exists_admitsStructureReduction`, `exists_not_admitsStructureReduction`.
-/

@[expose] public section

universe u v

namespace AlgebraicGeometry

open scoped IntermediateField PaperLib.HopfAlgebra
open PaperLib.AlgebraicGeometry (HopfGaloisTorsor HopfTorsorClass)

/-! ### 1. Intrinsic Speciality and Torsion-Prime Predicates -/

namespace PointedFieldFunctor

section Predicates

variable {F : Type u} [Field F]

/-- `ℋ` is *separably closed trivial* if `ℋ.obj K = {ℋ.triv K}` for every separably closed
extension `K / F`. -/
def IsSepClosedTrivial (ℋ : PointedFieldFunctor.{u, v} F) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra F K] [IsSepClosed K] (x : ℋ.obj K), x = ℋ.triv K

theorem isSepClosedTrivial_def (ℋ : PointedFieldFunctor.{u, v} F) : ℋ.IsSepClosedTrivial =
    ∀ (K : Type u) [Field K] [Algebra F K] [IsSepClosed K] (x : ℋ.obj K), x = ℋ.triv K := rfl

@[simp, grind =] theorem isSepClosedTrivial_iff (ℋ : PointedFieldFunctor.{u, v} F) :
    ℋ.IsSepClosedTrivial ↔ ∀ (K : Type u) [Field K] [Algebra F K] [IsSepClosed K]
      (x : ℋ.obj K), x = ℋ.triv K := Iff.rfl

/-- `ℋ` is *special* (Serre–Grothendieck) if `ℋ.obj K = {ℋ.triv K}` for all `K / F`. -/
def IsSpecial (ℋ : PointedFieldFunctor.{u, v} F) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra F K] (x : ℋ.obj K), x = ℋ.triv K

theorem isSpecial_def (ℋ : PointedFieldFunctor.{u, v} F) :
    ℋ.IsSpecial = ∀ (K : Type u) [Field K] [Algebra F K] (x : ℋ.obj K), x = ℋ.triv K := rfl

@[simp, grind =] theorem isSpecial_iff (ℋ : PointedFieldFunctor.{u, v} F) :
    ℋ.IsSpecial ↔ ∀ (K : Type u) [Field K] [Algebra F K] (x : ℋ.obj K), x = ℋ.triv K := Iff.rfl

/-- `ℋ` is *$C_1$-trivial* (Serre's Conjecture I) if `ℋ.obj K = {ℋ.triv K}` for $C_1$ `K / F`. -/
def IsC1Trivial (ℋ : PointedFieldFunctor.{u, v} F) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra F K] [Field.IsC1 K] (x : ℋ.obj K), x = ℋ.triv K

theorem isC1Trivial_def (ℋ : PointedFieldFunctor.{u, v} F) : ℋ.IsC1Trivial =
    ∀ (K : Type u) [Field K] [Algebra F K] [Field.IsC1 K] (x : ℋ.obj K), x = ℋ.triv K := rfl

@[simp, grind =] theorem isC1Trivial_iff (ℋ : PointedFieldFunctor.{u, v} F) : ℋ.IsC1Trivial ↔
    ∀ (K : Type u) [Field K] [Algebra F K] [Field.IsC1 K] (x : ℋ.obj K), x = ℋ.triv K := Iff.rfl

/-- Every special pointed field functor is $C_1$-trivial. -/
theorem IsC1Trivial.of_isSpecial {ℋ : PointedFieldFunctor.{u, v} F} (h : ℋ.IsSpecial) :
    ℋ.IsC1Trivial := fun K _ _ _ x ↦ h K x

/-- Every special pointed field functor is separably closed trivial. -/
theorem IsSepClosedTrivial.of_isSpecial {ℋ : PointedFieldFunctor.{u, v} F} (h : ℋ.IsSpecial) :
    ℋ.IsSepClosedTrivial := fun K _ _ _ x ↦ h K x

/-- `ℋ` satisfies the *Grothendieck torsion-prime property* relative to `P : Set ℕ` if every
`x : ℋ.obj K` splits over a finite extension `L / K` whose prime degree divisors lie in `P`. -/
def HasGrothendieckTorsionPrimes (ℋ : PointedFieldFunctor.{u, v} F) (P : Set ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra F K] (x : ℋ.obj K),
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower F K L),
      FiniteDimensional K L ∧ (∀ q : ℕ, q.Prime → q ∣ Module.finrank K L → q ∈ P) ∧
      ℋ.map (IsScalarTower.toAlgHom F K L) x = ℋ.triv L

theorem hasGrothendieckTorsionPrimes_def (ℋ : PointedFieldFunctor.{u, v} F) (P : Set ℕ) :
    ℋ.HasGrothendieckTorsionPrimes P = ∀ (K : Type u) [Field K] [Algebra F K] (x : ℋ.obj K),
      ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower F K L),
        FiniteDimensional K L ∧ (∀ q : ℕ, q.Prime → q ∣ Module.finrank K L → q ∈ P) ∧
        ℋ.map (IsScalarTower.toAlgHom F K L) x = ℋ.triv L := rfl

@[simp, grind =] theorem hasGrothendieckTorsionPrimes_iff
    (ℋ : PointedFieldFunctor.{u, v} F) (P : Set ℕ) : ℋ.HasGrothendieckTorsionPrimes P ↔
    ∀ (K : Type u) [Field K] [Algebra F K] (x : ℋ.obj K),
      ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower F K L),
        FiniteDimensional K L ∧ (∀ q : ℕ, q.Prime → q ∣ Module.finrank K L → q ∈ P) ∧
        ℋ.map (IsScalarTower.toAlgHom F K L) x = ℋ.triv L := Iff.rfl

theorem HasGrothendieckTorsionPrimes.mono {ℋ : PointedFieldFunctor.{u, v} F} {P₁ P₂ : Set ℕ}
    (h : ℋ.HasGrothendieckTorsionPrimes P₁) (hsub : P₁ ⊆ P₂) :
    ℋ.HasGrothendieckTorsionPrimes P₂ := fun K _ _ x ↦
  let ⟨L, _, _, _, _, hfin, hprimes, htriv⟩ := h K x
  ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    hfin, fun q hq hdvd ↦ hsub (hprimes q hq hdvd), htriv⟩

/-- `ℋ` satisfies the *Merkurjev torsion-prime property* relative to `P : Set ℕ` if every `p ∈ P`
admits a $p$-closed extension `K / F` with a non-trivial class in `ℋ.obj K`. -/
def HasMerkurjevTorsionPrimes (ℋ : PointedFieldFunctor.{u, v} F) (P : Set ℕ) : Prop :=
  ∀ p ∈ P, ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
    Field.IsPClosed p K ∧ ∃ x : ℋ.obj K, x ≠ ℋ.triv K

theorem hasMerkurjevTorsionPrimes_def (ℋ : PointedFieldFunctor.{u, v} F) (P : Set ℕ) :
    ℋ.HasMerkurjevTorsionPrimes P = ∀ p ∈ P, ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
      Field.IsPClosed p K ∧ ∃ x : ℋ.obj K, x ≠ ℋ.triv K := rfl

@[simp, grind =] theorem hasMerkurjevTorsionPrimes_iff
    (ℋ : PointedFieldFunctor.{u, v} F) (P : Set ℕ) : ℋ.HasMerkurjevTorsionPrimes P ↔
    ∀ p ∈ P, ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
      Field.IsPClosed p K ∧ ∃ x : ℋ.obj K, x ≠ ℋ.triv K := Iff.rfl

theorem HasMerkurjevTorsionPrimes.anti {ℋ : PointedFieldFunctor.{u, v} F} {P₁ P₂ : Set ℕ}
    (h : ℋ.HasMerkurjevTorsionPrimes P₂) (hsub : P₁ ⊆ P₂) :
    ℋ.HasMerkurjevTorsionPrimes P₁ := fun p hp ↦ h p (hsub hp)

end Predicates

end PointedFieldFunctor

namespace TorsorFunctorMorphism

section Reduction

variable {F : Type u} [Field F] {T₁ T₂ T₃ : PointedFieldFunctor.{u, v} F}

/-- `φ : TorsorFunctorMorphism T₁ T₂` *admits reduction of structure* if `φ.app K` is surjective
for every field extension `K / F`. -/
def AdmitsStructureReduction (φ : TorsorFunctorMorphism T₁ T₂) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K)

theorem admitsStructureReduction_def (φ : TorsorFunctorMorphism T₁ T₂) :
    φ.AdmitsStructureReduction =
      ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K) := rfl

@[simp, grind =] theorem admitsStructureReduction_iff (φ : TorsorFunctorMorphism T₁ T₂) :
    φ.AdmitsStructureReduction ↔
      ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K) := Iff.rfl

theorem admitsStructureReduction_id (T : PointedFieldFunctor.{u, v} F) :
    (TorsorFunctorMorphism.id T).AdmitsStructureReduction := fun _ _ _ x ↦ ⟨x, rfl⟩

theorem AdmitsStructureReduction.comp {ψ : TorsorFunctorMorphism T₂ T₃}
    {φ : TorsorFunctorMorphism T₁ T₂} (hψ : ψ.AdmitsStructureReduction)
    (hφ : φ.AdmitsStructureReduction) : (ψ.comp φ).AdmitsStructureReduction :=
  fun K _ _ ↦ (hψ K).comp (hφ K)

end Reduction

end TorsorFunctorMorphism

/-! ### 2. Vanishing Theorems, Speciality TFAE, and Reichstein–Vistoli Obstruction -/

namespace PointedFieldFunctor

/-- The Hopf–Galois torsor functor `hopfTorsorFunctor F H` of a smooth finite commutative Hopf
algebra `H` over `F` is separably closed trivial. -/
theorem hopfTorsorFunctor_isSepClosedTrivial (F H : Type u) [Field F] [CommRing H]
    [HopfAlgebra F H] [PaperLib.HopfAlgebra.IsSmoothFinite F H] :
    (hopfTorsorFunctor F H).IsSepClosedTrivial := by
  intro K _ _ _ x; rw [hopfTorsorFunctor_triv]
  exact Subsingleton.elim (α := HopfTorsorClass F H K) x 1

section CoreTheorems

variable {F : Type u} [Field F]

/-- **Lang vanishing**: a $C_1$-trivial pointed field functor vanishes over every finite `K / F`. -/
theorem IsC1Trivial.eq_triv_of_finite {ℋ : PointedFieldFunctor.{u, v} F}
    (h : ℋ.IsC1Trivial) (K : Type u) [Field K] [Algebra F K] [Finite K]
    (x : ℋ.obj K) : x = ℋ.triv K := have : Field.IsC1 K := Field.IsC1.of_finite K; h K x

/-- **Tsen curve-field vanishing**: over an algebraically closed field `F`, a $C_1$-trivial
pointed field functor vanishes over every `K₀ / F` with `Algebra.trdeg F K₀ ≤ 1`. -/
theorem IsC1Trivial.eq_triv_of_trdeg_le_one [IsAlgClosed F]
    {ℋ : PointedFieldFunctor.{u, v} F} (h : ℋ.IsC1Trivial) (K₀ : Type u) [Field K₀]
    [Algebra F K₀] (htr : Algebra.trdeg F K₀ ≤ 1) (x : ℋ.obj K₀) : x = ℋ.triv K₀ :=
  have : Field.IsC1 K₀ := Field.IsC1.of_trdeg_le_one htr; h K₀ x

/-- `ℕ∞`-valued transcendence-degree formulation of Tsen curve-field vanishing over `F`. -/
theorem IsC1Trivial.eq_triv_of_toENat_trdeg_le_one [IsAlgClosed F]
    {ℋ : PointedFieldFunctor.{u, v} F} (h : ℋ.IsC1Trivial) (K₀ : Type u) [Field K₀]
    [Algebra F K₀] (htr : (Algebra.trdeg F K₀).toENat ≤ 1) (x : ℋ.obj K₀) : x = ℋ.triv K₀ :=
  have : Field.IsC1 K₀ := Field.IsC1.of_toENat_trdeg_le_one htr; h K₀ x

private lemma eq_triv_of_finrank_eq_one {ℋ : PointedFieldFunctor.{u, v} F}
    {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K)
    {L : Type u} [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (hfd : FiniteDimensional K L) (hfin : Module.finrank K L = 1)
    (hmap : ℋ.map (IsScalarTower.toAlgHom F K L) x = ℋ.triv L) : x = ℋ.triv K := by
  have : FiniteDimensional K L := hfd
  let σ : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
  have hinj : Function.Injective (Algebra.linearMap K L) := (algebraMap K L).injective
  have htop : LinearMap.range (Algebra.linearMap K L) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((LinearMap.finrank_range_of_inj hinj).trans ((Module.finrank_self K).trans hfin.symm))
  let e : K ≃ₐ[F] L := AlgEquiv.ofBijective σ ⟨hinj, LinearMap.range_eq_top.mp htop⟩
  have hcomp : e.symm.toAlgHom.comp σ = AlgHom.id F K := AlgHom.ext fun z ↦ e.symm_apply_apply z
  rw [← ℋ.map_id K x, ← hcomp, ℋ.map_comp, hmap, ℋ.map_triv]

/-- Under `HasGrothendieckTorsionPrimes P`, `ℋ` vanishes over every $p$-closed `K / F` for
every prime `p ∉ P`. -/
theorem HasGrothendieckTorsionPrimes.eq_triv_of_isPClosed_of_notMem
    {ℋ : PointedFieldFunctor.{u, v} F} {P : Set ℕ}
    (hGroth : ℋ.HasGrothendieckTorsionPrimes P) {p : ℕ} (hp_prime : p.Prime)
    (hp : p ∉ P) (K : Type u) [Field K] [Algebra F K] (hKp : Field.IsPClosed p K)
    (x : ℋ.obj K) : x = ℋ.triv K := by
  obtain ⟨L, _, _, _, _, hfin, hprimes, hmap⟩ := hGroth K x
  obtain ⟨k, hk⟩ := hKp.exists_finrank_eq_pow L
  rcases k with _ | k
  · exact eq_triv_of_finrank_eq_one x hfin (by simpa using hk) hmap
  · exact absurd (hprimes p hp_prime ⟨p ^ k, by rw [hk, pow_succ']⟩) hp

/-- If `ℋ` satisfies `HasGrothendieckTorsionPrimes ∅`, then `ℋ` is special. -/
theorem HasGrothendieckTorsionPrimes.isSpecial_of_empty {ℋ : PointedFieldFunctor.{u, v} F}
    (hGroth : ℋ.HasGrothendieckTorsionPrimes ∅) : ℋ.IsSpecial := by
  intro K _ _ x; obtain ⟨L, _, _, _, _, hfin, hprimes, hmap⟩ := hGroth K x
  exact eq_triv_of_finrank_eq_one x hfin (by
    by_contra hne
    exact hprimes (Module.finrank K L).minFac (Nat.minFac_prime hne)
      (Nat.minFac_dvd (Module.finrank K L))) hmap

/-- Every special pointed field functor satisfies `HasGrothendieckTorsionPrimes ∅`. -/
theorem IsSpecial.hasGrothendieckTorsionPrimes_empty {ℋ : PointedFieldFunctor.{u, v} F}
    (hSpec : ℋ.IsSpecial) : ℋ.HasGrothendieckTorsionPrimes ∅ := fun K _ _ x ↦
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun q hq hdvd ↦ False.elim (hq.not_dvd_one ((Module.finrank_self K).symm ▸ hdvd)),
    by rw [show IsScalarTower.toAlgHom F K K = AlgHom.id F K from AlgHom.ext fun _ ↦ rfl,
      ℋ.map_id, hSpec K x]⟩

theorem hasGrothendieckTorsionPrimes_empty_iff (ℋ : PointedFieldFunctor.{u, v} F) :
    ℋ.HasGrothendieckTorsionPrimes ∅ ↔ ℋ.IsSpecial :=
  ⟨HasGrothendieckTorsionPrimes.isSpecial_of_empty, IsSpecial.hasGrothendieckTorsionPrimes_empty⟩

/-- **Grothendieck–Serre–Merkurjev Speciality Equivalence**: if `ℋ` satisfies both the
Grothendieck and Merkurjev torsion-prime properties for a set `P` of primes, then `ℋ` is special
iff `P = ∅`, iff `ℋ` vanishes over all $p$-closed extensions for all primes `p`. -/
theorem isSpecial_tfae (ℋ : PointedFieldFunctor.{u, v} F) {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hGroth : ℋ.HasGrothendieckTorsionPrimes P) (hMerk : ℋ.HasMerkurjevTorsionPrimes P) :
    List.TFAE [ℋ.IsSpecial, P = ∅, ∀ p : ℕ, p.Prime → ∀ (K : Type u) [Field K] [Algebra F K],
      Field.IsPClosed p K → ∀ x : ℋ.obj K, x = ℋ.triv K] := by
  tfae_have 1 → 3 := fun h _ _ K _ _ _ x ↦ h K x
  tfae_have 3 → 2 := fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
    let ⟨K, _, _, hKp, x, hx⟩ := hMerk p hp; hx (h p (hP p hp) K hKp x)
  tfae_have 2 → 1 := fun hEmpty ↦ by rw [hEmpty] at hGroth; exact hGroth.isSpecial_of_empty
  tfae_finish

end CoreTheorems

end PointedFieldFunctor

namespace TorsorFunctorMorphism

section Obstruction

variable {F H : Type u} [Field F] [IsAlgClosed F] [CommRing H] [HopfAlgebra F H]
  {ℋ : PointedFieldFunctor.{u, u + 1} F}

/-- **Curve-descent vanishing**: over an algebraically closed field `F`, if `ℋ` is $C_1$-trivial
and `η : HopfTorsorClass F H K` descends to `K₀` with `trdeg ≤ 1`, then `φ.app K η = ℋ.triv K`. -/
theorem app_eq_triv_of_descendsTo_trdeg_le_one
    (φ : TorsorFunctorMorphism (hopfTorsorFunctor F H) ℋ) (hC1 : ℋ.IsC1Trivial)
    {K : Type u} [Field K] [Algebra F K] {K₀ : IntermediateField F K} {η : HopfTorsorClass F H K}
    (hDesc : η.DescendsTo K₀) (htr : Algebra.trdeg F K₀ ≤ 1) : φ.app K η = ℋ.triv K := by
  obtain ⟨η₀, hη₀⟩ := (HopfTorsorClass.descendsTo_iff η K₀).mp hDesc
  rw [← hη₀, ← hopfTorsorFunctor_map F H K₀.val η₀, φ.naturality K₀.val η₀,
    hC1.eq_triv_of_trdeg_le_one K₀ htr (φ.app K₀ η₀), ℋ.map_triv K₀.val]

/-- `ℕ∞`-valued transcendence-degree variant of curve-descent vanishing. -/
theorem app_eq_triv_of_descendsTo_toENat_trdeg_le_one
    (φ : TorsorFunctorMorphism (hopfTorsorFunctor F H) ℋ) (hC1 : ℋ.IsC1Trivial)
    {K : Type u} [Field K] [Algebra F K] {K₀ : IntermediateField F K} {η : HopfTorsorClass F H K}
    (hDesc : η.DescendsTo K₀) (htr : (Algebra.trdeg F K₀).toENat ≤ 1) : φ.app K η = ℋ.triv K :=
  app_eq_triv_of_descendsTo_trdeg_le_one φ hC1 hDesc (Cardinal.toENat_le_one.mp htr)

/-- If every class in `HopfTorsorClass F H K` descends to transcendence degree at most `1`, then
`φ.app K` vanishes identically whenever `F` is algebraically closed and `ℋ` is $C_1$-trivial. -/
theorem app_eq_triv_of_forall_descendsTo_trdeg_le_one
    (φ : TorsorFunctorMorphism (hopfTorsorFunctor F H) ℋ) (hC1 : ℋ.IsC1Trivial)
    (K : Type u) [Field K] [Algebra F K] (hDesc : ∀ η : HopfTorsorClass F H K,
      ∃ K₀ : IntermediateField F K, η.DescendsTo K₀ ∧ Algebra.trdeg F K₀ ≤ 1)
    (η : HopfTorsorClass F H K) : φ.app K η = ℋ.triv K :=
  let ⟨_, hη, htr⟩ := hDesc η; app_eq_triv_of_descendsTo_trdeg_le_one φ hC1 hη htr

/-- **General Reichstein–Vistoli Obstruction Theorem** (direct $p$-closed witness form): over
`F` algebraically closed, if `ℋ` is $C_1$-trivial, non-trivial over a $p$-closed extension, and all
`H`-torsors over $p$-closed extensions descend to `trdeg ≤ 1`, structure reduction fails. -/
theorem not_admitsStructureReduction_of_forall_pClosed_descendsTo
    (φ : TorsorFunctorMorphism (hopfTorsorFunctor F H) ℋ) (hC1 : ℋ.IsC1Trivial) {p : ℕ}
    (hWitness : ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
      Field.IsPClosed p K ∧ ∃ x : ℋ.obj K, x ≠ ℋ.triv K)
    (hDesc : ∀ (K : Type u) [Field K] [Algebra F K], Field.IsPClosed p K →
      ∀ η : HopfTorsorClass F H K,
        ∃ K₀ : IntermediateField F K, η.DescendsTo K₀ ∧ Algebra.trdeg F K₀ ≤ 1) :
    ¬ φ.AdmitsStructureReduction := fun hRed ↦
  let ⟨K, _, _, hKp, x, hx⟩ := hWitness; let ⟨η, hη⟩ := hRed K x
  hx (hη.symm.trans (φ.app_eq_triv_of_forall_descendsTo_trdeg_le_one hC1 K (hDesc K hKp) η))

/-- **General Reichstein–Vistoli Obstruction Theorem** (`HasMerkurjevTorsionPrimes` form). -/
theorem not_admitsStructureReduction_of_hasMerkurjevTorsionPrimes
    (φ : TorsorFunctorMorphism (hopfTorsorFunctor F H) ℋ) (hC1 : ℋ.IsC1Trivial)
    {P : Set ℕ} (hMerk : ℋ.HasMerkurjevTorsionPrimes P) {p : ℕ} (hp : p ∈ P)
    (hDesc : ∀ (K : Type u) [Field K] [Algebra F K], Field.IsPClosed p K →
      ∀ η : HopfTorsorClass F H K,
        ∃ K₀ : IntermediateField F K, η.DescendsTo K₀ ∧ Algebra.trdeg F K₀ ≤ 1) :
    ¬ φ.AdmitsStructureReduction :=
  φ.not_admitsStructureReduction_of_forall_pClosed_descendsTo hC1 (hMerk p hp) hDesc

end Obstruction

/-- **Characteristic-$p$ constant-cyclic obstruction**: over an algebraically closed field `F` of
prime characteristic `p`, no morphism from $\underline{\mathbb{Z}/p\mathbb{Z}}_F$ into a
$C_1$-trivial functor `ℋ` with Merkurjev torsion prime `p ∈ P` admits structure reduction. -/
theorem not_admitsStructureReduction_constantZMod_of_charP
    {F : Type u} [Field F] [IsAlgClosed F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {ℋ : PointedFieldFunctor.{u, u + 1} F}
    (φ : TorsorFunctorMorphism
      (hopfTorsorFunctor F (TauCeti.ConstantGroup.coordinateRing F (Multiplicative (ZMod p)))) ℋ)
    (hC1 : ℋ.IsC1Trivial) {P : Set ℕ} (hMerk : ℋ.HasMerkurjevTorsionPrimes P) (hp : p ∈ P) :
    ¬ φ.AdmitsStructureReduction :=
  φ.not_admitsStructureReduction_of_hasMerkurjevTorsionPrimes hC1 hMerk hp
    fun _ _ _ _ η ↦ TauCeti.ConstantGroup.exists_descendsTo_trdeg_le_one_of_charP p η

end TorsorFunctorMorphism

/-! ### 3. Positive and Negative Non-Vacuity Witnesses -/

namespace PointedFieldFunctor

/-- The trivial singleton pointed field functor over `F`, sending every `K / F` to `PUnit`. -/
def trivial (F : Type u) [Field F] : PointedFieldFunctor.{u, v} F where
  obj _ _ _ := PUnit.{v + 1}; triv _ _ _ := PUnit.unit; map _ z := z
  map_triv _ := rfl; map_id _ _ _ _ := rfl; map_comp _ _ _ := rfl

theorem trivial_def (F : Type u) [Field F] :
    (trivial.{u, v} F).obj = fun _ _ _ ↦ PUnit.{v + 1} := rfl

@[simp, grind =] theorem trivial_obj (F : Type u) [Field F] (K : Type u) [Field K] [Algebra F K] :
    (trivial.{u, v} F).obj K = PUnit.{v + 1} := rfl

@[simp, grind =] theorem trivial_triv (F : Type u) [Field F] (K : Type u) [Field K] [Algebra F K] :
    (trivial.{u, v} F).triv K = PUnit.unit := rfl

@[simp, grind =] theorem trivial_map (F : Type u) [Field F] {K L : Type u} [Field K] [Algebra F K]
    [Field L] [Algebra F L] (σ : K →ₐ[F] L) (z : PUnit.{v + 1}) :
    (trivial.{u, v} F).map σ z = z := rfl

/-- Positive witness: `PointedFieldFunctor.trivial F` is special. -/
theorem trivial_isSpecial (F : Type u) [Field F] : (trivial.{u, v} F).IsSpecial := fun _ _ _ _ ↦ rfl

/-- Positive witness: `PointedFieldFunctor.trivial F` is $C_1$-trivial. -/
theorem trivial_isC1Trivial (F : Type u) [Field F] : (trivial.{u, v} F).IsC1Trivial :=
  IsC1Trivial.of_isSpecial (trivial_isSpecial F)

/-- Positive witness: `PointedFieldFunctor.trivial F` is separably closed trivial. -/
theorem trivial_isSepClosedTrivial (F : Type u) [Field F] : (trivial.{u, v} F).IsSepClosedTrivial :=
  IsSepClosedTrivial.of_isSpecial (trivial_isSpecial F)

/-- Positive witness: `PointedFieldFunctor.trivial F` satisfies `HasGrothendieckTorsionPrimes ∅`. -/
theorem trivial_hasGrothendieckTorsionPrimes_empty (F : Type u) [Field F] :
    (trivial.{u, v} F).HasGrothendieckTorsionPrimes ∅ :=
  (trivial_isSpecial F).hasGrothendieckTorsionPrimes_empty

/-- Positive witness: `PointedFieldFunctor.trivial F` satisfies `HasMerkurjevTorsionPrimes ∅`. -/
theorem trivial_hasMerkurjevTorsionPrimes_empty (F : Type u) [Field F] :
    (trivial.{u, v} F).HasMerkurjevTorsionPrimes ∅ := fun _ hp ↦ False.elim hp

end PointedFieldFunctor

section Witnesses

open Polynomial
open scoped TensorProduct

private noncomputable def coordTensorEquiv (R : Type u) (Γ : Type) (A : Type*)
    [CommRing R] [Finite Γ] [CommRing A] [Algebra R A] :
    A ⊗[R] TauCeti.ConstantGroup.coordinateRing R Γ ≃ₐ[A] (Γ → A) := by
  classical
  let _ := Fintype.ofFinite Γ
  exact (AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[R] A)
      (TauCeti.ConstantGroup.functionAlgEquiv R Γ)).toRingEquiv) (fun _ ↦ by simp)).trans
    ((Algebra.TensorProduct.piRight R A A fun _ : Γ ↦ R).trans
      (AlgEquiv.piCongrRight fun _ ↦ Algebra.TensorProduct.rid R A A))

private lemma coordTensorEquiv_tmul (R : Type u) (Γ : Type) (A : Type*)
    [CommRing R] [Finite Γ] [CommRing A] [Algebra R A] (a : A)
    (f : TauCeti.ConstantGroup.coordinateRing R Γ) (g : Γ) :
    coordTensorEquiv R Γ A (a ⊗ₜ[R] f) g =
      a * algebraMap R A (TauCeti.ConstantGroup.functionAlgEquiv R Γ f g) := by
  classical
  let _ := Fintype.ofFinite Γ; dsimp only [coordTensorEquiv]
  change Algebra.TensorProduct.rid R A A (Algebra.TensorProduct.piRight R A A (fun _ : Γ ↦ R)
    (a ⊗ₜ[R] TauCeti.ConstantGroup.functionAlgEquiv R Γ f) g) = _
  simp [Algebra.smul_def, mul_comm]

private lemma exists_nontrivial_zmodTwo_ratFunc :
    ∃ τ : HopfTorsorClass (AlgebraicClosure ℚ)
      (TauCeti.ConstantGroup.coordinateRing (AlgebraicClosure ℚ) (Multiplicative (ZMod 2)))
      (RatFunc (AlgebraicClosure ℚ)), τ ≠ 1 := by
  classical
  let F : Type := AlgebraicClosure ℚ; let K : Type := RatFunc F; let f : K[X] := X ^ 2 - C RatFunc.X
  have hno_sq : ∀ y : K, y ^ 2 ≠ (RatFunc.X : K) := fun y hy ↦ by
    have hy0 : y ≠ 0 := fun h0 ↦ RatFunc.X_ne_zero (by simpa [h0] using hy.symm)
    have hdeg := congrArg RatFunc.intDegree hy
    rw [sq, RatFunc.intDegree_mul hy0 hy0, RatFunc.intDegree_X] at hdeg; omega
  have hirr : Irreducible f := irreducible_X_pow_sub_C_of_prime Nat.prime_two hno_sq
  have _ : Fact (Irreducible f) := ⟨hirr⟩; let L : Type := AdjoinRoot f
  have _ : CharZero F := AlgebraicClosure.instCharZero ℚ
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hfin : Module.finrank K L = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C (n := 2) _
  have _ : Algebra.IsQuadraticExtension K L := ⟨hfin⟩
  have _ : FiniteDimensional K L := Module.finite_of_finrank_pos (hfin ▸ zero_lt_two)
  have _ : IsGalois K L := Algebra.IsQuadraticExtension.isGalois K L
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let Γ := Multiplicative (ZMod 2)
  let e : Γ ≃* Gal(L / K) := mulEquivOfPrimeCardEq (p := 2)
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    ((IsGalois.card_aut_eq_finrank K L).trans hfin)
  let _ : MulSemiringAction Γ L := MulSemiringAction.compHom L e.toMonoidHom
  have _ : SMulCommClass Γ K L := ⟨fun g c x ↦ map_smul (e g) c x⟩
  have _ : SMulCommClass Γ F L := ⟨fun g c x ↦ by
    rw [← IsScalarTower.algebraMap_smul K c x, smul_comm, IsScalarTower.algebraMap_smul]⟩
  have _ : IsGaloisGroup Γ K L := IsGaloisGroup.of_mulEquiv e fun _ _ ↦ rfl
  let ρ : Representation F Γ L :=
    { toFun g := { toFun x := g • x, map_add' := smul_add g, map_smul' r x := by simp [smul_comm] }
      map_one' := by ext x; simp
      map_mul' g h := by ext x; simp [mul_smul] }
  let _ : TauCeti.Comodule F (TauCeti.ConstantGroup.coordinateRing F Γ) L :=
    TauCeti.ConstantGroup.representationComodule F ρ
  have hcoact (x : L) : coordTensorEquiv F Γ L
      (TauCeti.Comodule.coact (R := F) (C := TauCeti.ConstantGroup.coordinateRing F Γ) x) =
      fun g ↦ g • x := by
    ext h; rw [TauCeti.ConstantGroup.representationComodule_coact_apply, map_sum, Finset.sum_apply]
    simp [ρ, coordTensorEquiv_tmul]
  let _ : TauCeti.ComoduleAlgebra F (TauCeti.ConstantGroup.coordinateRing F Γ) L :=
    { toComodule := inferInstance
      coact_one := (coordTensorEquiv F Γ L).injective (by rw [hcoact, map_one]; ext g; simp)
      coact_mul := fun x y ↦ (coordTensorEquiv F Γ L).injective (by
        rw [hcoact, map_mul, hcoact, hcoact]; ext g; simp [smul_mul']) }
  have hK (c : K) : algebraMap K L c ∈
      TauCeti.ComoduleAlgebra.coinvariants F (TauCeti.ConstantGroup.coordinateRing F Γ) L := by
    rw [TauCeti.ComoduleAlgebra.mem_coinvariants]; apply (coordTensorEquiv F Γ L).injective; ext g
    change coordTensorEquiv F Γ L (TauCeti.Comodule.coact (algebraMap K L c)) g = _
    rw [hcoact, coordTensorEquiv_tmul, map_one, Pi.one_apply, map_one, mul_one]; dsimp only
    rw [smul_algebraMap]
  have hgal : (coordTensorEquiv F Γ L).toAlgHom.comp (TauCeti.ComoduleAlgebra.galoisMap K hK) =
      TauCeti.MulSemiringAction.tensorToPi K L Γ := by
    apply Algebra.TensorProduct.ext'; intro a b; ext g
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, TauCeti.ComoduleAlgebra.galoisMap_tmul,
      map_mul, Pi.mul_apply, coordTensorEquiv_tmul, map_one, Pi.one_apply, mul_one,
      TauCeti.MulSemiringAction.tensorToPi_tmul]
    change _ * coordTensorEquiv F Γ L (TauCeti.Comodule.coact b) g = _; rw [hcoact]
  let T : HopfGaloisTorsor F (TauCeti.ConstantGroup.coordinateRing F Γ) K :=
    { carrier := L
      isHopfGaloisOver := ⟨inferInstance, hK,
        (EquivLike.comp_bijective _ (coordTensorEquiv F Γ L)).mp
          ((congrArg Function.Bijective (congrArg DFunLike.coe hgal)).mpr
            (TauCeti.Algebra.IsFiniteEtaleTorsor.iff_isGaloisGroup.mpr
              inferInstance).bijective_tensorToPi)⟩ }
  refine ⟨HopfTorsorClass.mk T, fun h1 ↦ ?_⟩
  obtain ⟨φ⟩ := HopfTorsorClass.mk_eq_one_iff_nonempty_algHom.mp h1
  have hroot : f.eval (φ (AdjoinRoot.root f)) = 0 := by
    rw [← coe_aeval_eq_eval]
    exact (aeval_algHom_apply φ (AdjoinRoot.root f) f).trans
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero])
  exact hno_sq (φ (AdjoinRoot.root f)) (sub_eq_zero.mp (by simpa [f] using hroot))

/-- Positive separably-closed witness: the constant `ZMod 2`-torsor functor over
`AlgebraicClosure ℚ` satisfies `IsSepClosedTrivial`. -/
theorem hopfTorsorFunctor_algClosure_rat_zmodTwo_isSepClosedTrivial :
    (hopfTorsorFunctor (AlgebraicClosure ℚ)
      (TauCeti.ConstantGroup.coordinateRing (AlgebraicClosure ℚ)
        (Multiplicative (ZMod 2)))).IsSepClosedTrivial :=
  PointedFieldFunctor.hopfTorsorFunctor_isSepClosedTrivial _ _

/-- Negative $C_1$-triviality witness: the constant `ZMod 2`-torsor functor over
`AlgebraicClosure ℚ` is not $C_1$-trivial, witnessed by `RatFunc (AlgebraicClosure ℚ)` and
$X^2 - t$. -/
theorem hopfTorsorFunctor_algClosure_rat_zmodTwo_not_isC1Trivial :
    ¬ (hopfTorsorFunctor (AlgebraicClosure ℚ)
        (TauCeti.ConstantGroup.coordinateRing (AlgebraicClosure ℚ)
          (Multiplicative (ZMod 2)))).IsC1Trivial := by
  intro hC1; obtain ⟨τ, hτ⟩ := exists_nontrivial_zmodTwo_ratFunc
  have _ : Field.IsC1 (RatFunc (AlgebraicClosure ℚ)) := Field.IsC1.ratFunc _
  have htriv := hC1 (RatFunc (AlgebraicClosure ℚ)) τ
  rw [hopfTorsorFunctor_triv] at htriv; exact hτ htriv

/-- Negative speciality witness: the constant `ZMod 2`-torsor functor over `AlgebraicClosure ℚ`
is not special (while still being `IsSepClosedTrivial`). -/
theorem hopfTorsorFunctor_algClosure_rat_zmodTwo_not_isSpecial :
    ¬ (hopfTorsorFunctor (AlgebraicClosure ℚ)
        (TauCeti.ConstantGroup.coordinateRing (AlgebraicClosure ℚ)
          (Multiplicative (ZMod 2)))).IsSpecial :=
  fun hSpec ↦ hopfTorsorFunctor_algClosure_rat_zmodTwo_not_isC1Trivial
    (PointedFieldFunctor.IsC1Trivial.of_isSpecial hSpec)

/-- Negative witness for `IsSepClosedTrivial`: constant `ZMod 2` over `ℚ` is non-trivial over
`AlgebraicClosure ℚ`. -/
theorem exists_not_isSepClosedTrivial : ∃ (ℋ : PointedFieldFunctor.{0, 0} ℚ),
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K), Nontrivial (ℋ.obj K)) ∧
    ¬ ℋ.IsSepClosedTrivial :=
  ⟨{ obj := fun _ _ _ ↦ ZMod 2, triv := fun _ _ _ ↦ 0, map := fun _ x ↦ x,
     map_triv := fun _ ↦ rfl, map_id := fun _ _ _ _ ↦ rfl, map_comp := fun _ _ _ ↦ rfl },
   ⟨ℚ, inferInstance, inferInstance, inferInstance⟩,
   fun hSep ↦ one_ne_zero (hSep (AlgebraicClosure ℚ) (1 : ZMod 2))⟩

/-- Positive witness for `TorsorFunctorMorphism.AdmitsStructureReduction`. -/
theorem exists_admitsStructureReduction :
    ∃ (T₁ T₂ : PointedFieldFunctor.{0, 1} (AlgebraicClosure ℚ)) (φ : TorsorFunctorMorphism T₁ T₂),
      (∃ (K : Type) (_ : Field K) (_ : Algebra (AlgebraicClosure ℚ) K), Nontrivial (T₂.obj K)) ∧
      φ.AdmitsStructureReduction := by
  obtain ⟨τ, hτ⟩ := exists_nontrivial_zmodTwo_ratFunc
  let T := hopfTorsorFunctor (AlgebraicClosure ℚ)
    (TauCeti.ConstantGroup.coordinateRing (AlgebraicClosure ℚ) (Multiplicative (ZMod 2)))
  have hne : (τ : T.obj (RatFunc (AlgebraicClosure ℚ))) ≠ T.triv _ := by
    dsimp only [T]; rw [hopfTorsorFunctor_triv]; exact hτ
  exact ⟨T, T, TorsorFunctorMorphism.id T, ⟨RatFunc (AlgebraicClosure ℚ), inferInstance,
    inferInstance, ⟨⟨τ, T.triv _, hne⟩⟩⟩, TorsorFunctorMorphism.admitsStructureReduction_id T⟩

/-- Negative witness for `TorsorFunctorMorphism.AdmitsStructureReduction`. -/
theorem exists_not_admitsStructureReduction :
    ∃ (T₁ T₂ : PointedFieldFunctor.{0, 1} (AlgebraicClosure ℚ)) (φ : TorsorFunctorMorphism T₁ T₂),
      (∃ (K : Type) (_ : Field K) (_ : Algebra (AlgebraicClosure ℚ) K), Nontrivial (T₂.obj K)) ∧
      ¬ φ.AdmitsStructureReduction := by
  obtain ⟨τ, hτ⟩ := exists_nontrivial_zmodTwo_ratFunc
  let T₁ := PointedFieldFunctor.trivial.{0, 1} (AlgebraicClosure ℚ)
  let T₂ := hopfTorsorFunctor (AlgebraicClosure ℚ)
    (TauCeti.ConstantGroup.coordinateRing (AlgebraicClosure ℚ) (Multiplicative (ZMod 2)))
  let φ : TorsorFunctorMorphism T₁ T₂ :=
    { app := fun K _ _ _ ↦ T₂.triv K, map_triv := fun _ _ _ ↦ rfl,
      naturality := fun σ _ ↦ (T₂.map_triv σ).symm }
  have hne : (τ : T₂.obj (RatFunc (AlgebraicClosure ℚ))) ≠ T₂.triv _ := by
    dsimp only [T₂]; rw [hopfTorsorFunctor_triv]; exact hτ
  refine ⟨T₁, T₂, φ, ⟨RatFunc (AlgebraicClosure ℚ), inferInstance, inferInstance,
    ⟨⟨τ, T₂.triv _, hne⟩⟩⟩, fun hRed ↦ ?_⟩
  obtain ⟨_, hη⟩ := hRed (RatFunc (AlgebraicClosure ℚ)) τ; exact hne hη.symm

end Witnesses

end AlgebraicGeometry
