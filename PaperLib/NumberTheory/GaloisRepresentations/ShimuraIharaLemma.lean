module

public import Mathlib.RingTheory.Ideal.Operations
public import PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.CrossedGroupCocycle
public import PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.AmalgamMayerVietoris
public import
  PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.CongruenceSubgroupIndex
public import PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.RegularShimuraGraph
public import PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.BruhatTitsDegeneracy
public import
  PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.EisensteinLocalization

/-!
# Ihara's Lemma on Shimura Curves and Non-Eisenstein Multiplicity Control

Graduate-textbook synthesis of Ihara's lemma for modular and quaternionic Shimura curves,
non-Eisenstein multiplicity doubling, modulo-`I` saturation of the `p`-old submodule, and the
character-group Gram--Steinberg level-raising bridge (Ribet, *Invent. Math.* **100** (1990),
431--476, Diamond--Taylor, *Invent. Math.* **115** (1994), 435--462, Ihara (1975), Shimura (1971)):
1. **Congruence Amalgam (`§1`)**: `gamma0DegHom`, `Gamma0Amalgam`, `gamma0TwoDegeneracy`,
   `gamma0TwoDegeneracyTrivial`, and `gamma0_unramified_index_and_diamond_cover`.
2. **Cohomological Shimura--Ihara (`§2`)**: `ShimuraIharaAmalgam`, localized/torsion injectivity,
   and multiplicity doubling (`shimura_ihara_rank_doubling`, `shimura_ihara_finrank_doubling`).
3. **Modulo-`I` Saturation (`§3`)**: `IsIdealSaturated`, `modIdealMap`, and splitting criteria.
4. **Character-Group Dual Gram & Level-Raising Bridge (`§4`)**: `degreeZeroSubmodule`, cuspidal
   old/new splitting, `p`-old saturation, and `T_p f = ±(p + 1) f` Steinberg/symmetric bridges.
5. **Concrete Realizations & Sharpness (`§5`)**: `(N, p) = (11, 7)` at `ℓ = 3`, mixed `B₅ × C₃`
   amalgam, Jordan-block amalgam, `K₄` (`p = 2`), and sharpness failure modes (a)--(d).
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.ShimuraIharaLemma

open NumberTheory.GaloisRepresentations
open NumberTheory.GaloisRepresentations.CrossedGroupCocycle
  NumberTheory.GaloisRepresentations.AmalgamMayerVietoris
  NumberTheory.GaloisRepresentations.CongruenceSubgroupIndex
  NumberTheory.GaloisRepresentations.RegularShimuraGraph
  NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy
  NumberTheory.GaloisRepresentations.EisensteinLocalization
open scoped BigOperators Matrix MatrixGroups

universe u

/-! ## 1. Concrete Congruence-Subgroup Amalgam and Two-Degeneracy Cohomology -/

section CongruenceAmalgam

/-- `Bool`-indexed pair of degeneracy embeddings `Γ₀(Np) →* Γ₀(N)` (`degInl` and `degInr`). -/
def gamma0DegHom (N p : ℕ) [NeZero p] :
    (b : Bool) → CongruenceSubgroup.Gamma0 (N * p) →* CongruenceSubgroup.Gamma0 N
  | false => degInl N p
  | true => degInr N p

/-- The `false` leg of `gamma0DegHom N p` is the standard inclusion `degInl N p`. -/
@[simp] theorem gamma0DegHom_false (N p : ℕ) [NeZero p] : gamma0DegHom N p false = degInl N p := rfl
/-- The `true` leg of `gamma0DegHom N p` is the `p`-degeneracy embedding `degInr N p`. -/
@[simp] theorem gamma0DegHom_true (N p : ℕ) [NeZero p] : gamma0DegHom N p true = degInr N p := rfl

/-- Both legs `gamma0DegHom N p false` and `gamma0DegHom N p true` are injective. -/
theorem gamma0DegHom_injective (N p : ℕ) [NeZero p] (b : Bool) :
    Function.Injective (gamma0DegHom N p b) := by
  cases b with
  | false => exact degInl_injective N p
  | true => exact degInr_injective N p

/-- Whenever `1 < p`, `gamma0DegHom N p false` and `gamma0DegHom N p true` have distinct images. -/
theorem range_gamma0DegHom_false_ne_true (N p : ℕ) [NeZero p] (hp : 1 < p) :
    (gamma0DegHom N p false).range ≠ (gamma0DegHom N p true).range :=
  range_degInl_ne_range_degInr N p hp

/-- Concrete Ihara amalgamated pushout group `Γ₀(N) *_{Γ₀(Np)} Γ₀(N)` along `gamma0DegHom N p`. -/
def Gamma0Amalgam (N p : ℕ) [NeZero p] : Type := Monoid.PushoutI (gamma0DegHom N p)
/-- Scoped group structure on `Gamma0Amalgam N p` inherited from `Monoid.PushoutI`. -/
scoped instance instGroupGamma0Amalgam (N p : ℕ) [NeZero p] : Group (Gamma0Amalgam N p) := by
  delta Gamma0Amalgam
  infer_instance
/-- Canonical factor homomorphism `Γ₀(N) →* Gamma0Amalgam N p` for `b : Bool`. -/
def gamma0AmalgamOf (N p : ℕ) [NeZero p] (b : Bool) :
    CongruenceSubgroup.Gamma0 N →* Gamma0Amalgam N p :=
  Monoid.PushoutI.of (φ := gamma0DegHom N p) b
/-- Canonical base homomorphism `Γ₀(Np) →* Gamma0Amalgam N p` along the amalgamated subgroup. -/
def gamma0AmalgamBase (N p : ℕ) [NeZero p] :
    CongruenceSubgroup.Gamma0 (N * p) →* Gamma0Amalgam N p :=
  Monoid.PushoutI.base (gamma0DegHom N p)

/-- Amalgamation relation `(gamma0AmalgamOf N p b) ∘ (gamma0DegHom N p b) = gamma0AmalgamBase`. -/
theorem gamma0AmalgamOf_comp_degHom (N p : ℕ) [NeZero p] (b : Bool) :
    (gamma0AmalgamOf N p b).comp (gamma0DegHom N p b) = gamma0AmalgamBase N p := by
  ext h
  exact Monoid.PushoutI.of_apply_eq_base (gamma0DegHom N p) b h

section CompatibleGamma0Coeffs
variable (R : Type*) {N p : ℕ} [CommRing R] [NeZero p] {M : Type*} [AddCommGroup M] [Module R M]
  [DistribMulAction (CongruenceSubgroup.Gamma0 (N * p)) M]
  [SMulCommClass (CongruenceSubgroup.Gamma0 (N * p)) R M]
  [DistribMulAction (CongruenceSubgroup.Gamma0 N) M]
  [SMulCommClass (CongruenceSubgroup.Gamma0 N) R M]
  [DistribMulAction (Monoid.PushoutI (gamma0DegHom N p)) M]
  [SMulCommClass (Monoid.PushoutI (gamma0DegHom N p)) R M]

/-- Mayer--Vietoris connecting homomorphism `M^{Γ₀(Np)} →ₗ[R] H¹(Δ₀(N, p), M)`. -/
noncomputable def gamma0ConnectingMap
    (h_of : ∀ b g (m : M), Monoid.PushoutI.of (φ := gamma0DegHom N p) b g • m = g • m)
    (h_base : ∀ h (m : M), Monoid.PushoutI.base (gamma0DegHom N p) h • m = h • m) :
    invariantSubmodule R (CongruenceSubgroup.Gamma0 (N * p)) M →ₗ[R]
      FirstCohomology R (Monoid.PushoutI (gamma0DegHom N p)) M :=
  connectingMap R (gamma0DegHom N p) h_of h_base
/-- Amalgam restriction pair `H¹(Δ₀(N, p), M) →ₗ[R] H¹(Γ₀(N), M) × H¹(Γ₀(N), M)`. -/
def gamma0AmalgamResPair
    (h_of : ∀ b g (m : M), Monoid.PushoutI.of (φ := gamma0DegHom N p) b g • m = g • m) :
    FirstCohomology R (Monoid.PushoutI (gamma0DegHom N p)) M →ₗ[R]
      FirstCohomology R (CongruenceSubgroup.Gamma0 N) M ×
        FirstCohomology R (CongruenceSubgroup.Gamma0 N) M :=
  amalgamResPair R (gamma0DegHom N p) h_of
/-- Congruence two-degeneracy difference map `H¹(Γ₀(N), M)² →ₗ[R] H¹(Γ₀(Np), M)`. -/
def gamma0TwoDegeneracyDiff
    (h_of : ∀ b g (m : M), Monoid.PushoutI.of (φ := gamma0DegHom N p) b g • m = g • m)
    (h_base : ∀ h (m : M), Monoid.PushoutI.base (gamma0DegHom N p) h • m = h • m) :
    (FirstCohomology R (CongruenceSubgroup.Gamma0 N) M ×
        FirstCohomology R (CongruenceSubgroup.Gamma0 N) M) →ₗ[R]
      FirstCohomology R (CongruenceSubgroup.Gamma0 (N * p)) M :=
  twoDegeneracyDiff R (gamma0DegHom N p) h_of h_base
/-- Concrete congruence two-degeneracy cohomology sum map `H¹(Γ₀(N), M)² →ₗ[R] H¹(Γ₀(Np), M)`. -/
def gamma0TwoDegeneracy
    (h_of : ∀ b g (m : M), Monoid.PushoutI.of (φ := gamma0DegHom N p) b g • m = g • m)
    (h_base : ∀ h (m : M), Monoid.PushoutI.base (gamma0DegHom N p) h • m = h • m) :
    (FirstCohomology R (CongruenceSubgroup.Gamma0 N) M ×
        FirstCohomology R (CongruenceSubgroup.Gamma0 N) M) →ₗ[R]
      FirstCohomology R (CongruenceSubgroup.Gamma0 (N * p)) M :=
  twoDegeneracySum R (gamma0DegHom N p) h_of h_base
variable {R} in
omit [SMulCommClass (Monoid.PushoutI (gamma0DegHom N p)) R M] in
/-- Pointwise evaluation formula for `gamma0TwoDegeneracy`. -/
@[simp] theorem gamma0TwoDegeneracy_apply
    (h_of : ∀ b g (m : M), Monoid.PushoutI.of (φ := gamma0DegHom N p) b g • m = g • m)
    (h_base : ∀ h (m : M), Monoid.PushoutI.base (gamma0DegHom N p) h • m = h • m)
    (c : FirstCohomology R (CongruenceSubgroup.Gamma0 N) M ×
      FirstCohomology R (CongruenceSubgroup.Gamma0 N) M) :
    gamma0TwoDegeneracy R h_of h_base c =
      resH1 R (degInl N p) (smul_phi_eq_base_smul (gamma0DegHom N p) h_of h_base false) c.1 +
        resH1 R (degInr N p) (smul_phi_eq_base_smul (gamma0DegHom N p) h_of h_base true) c.2 :=
  rfl
variable {R} in
/-- Mayer--Vietoris exactness `ker(gamma0AmalgamResPair) = range(gamma0ConnectingMap)`. -/
theorem ker_gamma0AmalgamResPair_eq_range_connectingMap
    (h_of : ∀ b g (m : M), Monoid.PushoutI.of (φ := gamma0DegHom N p) b g • m = g • m)
    (h_base : ∀ h (m : M), Monoid.PushoutI.base (gamma0DegHom N p) h • m = h • m) :
    LinearMap.ker (gamma0AmalgamResPair R h_of) =
      LinearMap.range (gamma0ConnectingMap R h_of h_base) :=
  ker_amalgamResPair_eq_range_connectingMap (gamma0DegHom N p) h_of h_base
variable {R} in
/-- Mayer--Vietoris exactness `ker(gamma0TwoDegeneracyDiff) = range(gamma0AmalgamResPair)`. -/
theorem ker_gamma0TwoDegeneracyDiff_eq_range_amalgamResPair
    (h_of : ∀ b g (m : M), Monoid.PushoutI.of (φ := gamma0DegHom N p) b g • m = g • m)
    (h_base : ∀ h (m : M), Monoid.PushoutI.base (gamma0DegHom N p) h • m = h • m) :
    LinearMap.ker (gamma0TwoDegeneracyDiff R h_of h_base) =
      LinearMap.range (gamma0AmalgamResPair R h_of) :=
  ker_twoDegeneracyDiff_eq_range_amalgamResPair (gamma0DegHom N p) h_of h_base
/-- Canonical `R`-linear isomorphism `ker(gamma0TwoDegeneracy) ≃ₗ[R] H¹(Δ₀(N, p), M)` when
`M^{Γ₀(Np)} = M^{Γ₀(N)}`. -/
noncomputable def kerGamma0TwoDegeneracyEquivAmalgamH1
    (h_of : ∀ b g (m : M), Monoid.PushoutI.of (φ := gamma0DegHom N p) b g • m = g • m)
    (h_base : ∀ h (m : M), Monoid.PushoutI.base (gamma0DegHom N p) h • m = h • m)
    (h_inv : invariantSubmodule R (CongruenceSubgroup.Gamma0 (N * p)) M =
      invariantSubmodule R (CongruenceSubgroup.Gamma0 N) M) :
    LinearMap.ker (gamma0TwoDegeneracy R h_of h_base) ≃ₗ[R]
      FirstCohomology R (Monoid.PushoutI (gamma0DegHom N p)) M :=
  kerTwoDegeneracySumEquivAmalgamH1 R (gamma0DegHom N p) h_of h_base (h_inv.trans (sup_idem _).symm)
variable {R} in
/-- Exact Ihara vanishing criterion for `gamma0TwoDegeneracy` when `M^{Γ₀(Np)} = M^{Γ₀(N)}`. -/
theorem gamma0TwoDegeneracy_injective_iff
    (h_of : ∀ b g (m : M), Monoid.PushoutI.of (φ := gamma0DegHom N p) b g • m = g • m)
    (h_base : ∀ h (m : M), Monoid.PushoutI.base (gamma0DegHom N p) h • m = h • m)
    (h_inv : invariantSubmodule R (CongruenceSubgroup.Gamma0 (N * p)) M =
      invariantSubmodule R (CongruenceSubgroup.Gamma0 N) M) :
    Function.Injective (gamma0TwoDegeneracy R h_of h_base) ↔
      Subsingleton (FirstCohomology R (Monoid.PushoutI (gamma0DegHom N p)) M) :=
  twoDegeneracySum_injective_iff (gamma0DegHom N p) h_of h_base (h_inv.trans (sup_idem _).symm)
end CompatibleGamma0Coeffs

/-- Constant-coefficient congruence two-degeneracy cohomology map on `TrivialMod M`. -/
def gamma0TwoDegeneracyTrivial (R : Type*) (N p : ℕ) [CommRing R] [NeZero p]
    (M : Type*) [AddCommGroup M] [Module R M] :
    (FirstCohomology R (CongruenceSubgroup.Gamma0 N) (TrivialMod M) ×
        FirstCohomology R (CongruenceSubgroup.Gamma0 N) (TrivialMod M)) →ₗ[R]
      FirstCohomology R (CongruenceSubgroup.Gamma0 (N * p)) (TrivialMod M) :=
  gamma0TwoDegeneracy R (N := N) (p := p) (M := TrivialMod M) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Pointwise evaluation of `gamma0TwoDegeneracyTrivial` via `degInl` and `degInr`. -/
@[simp] theorem gamma0TwoDegeneracyTrivial_apply {R : Type*} (N p : ℕ) [CommRing R] [NeZero p]
    {M : Type*} [AddCommGroup M] [Module R M]
    (c : FirstCohomology R (CongruenceSubgroup.Gamma0 N) (TrivialMod M) ×
      FirstCohomology R (CongruenceSubgroup.Gamma0 N) (TrivialMod M)) :
    gamma0TwoDegeneracyTrivial R N p M c =
      resH1 R (degInl N p) (fun _ _ ↦ rfl) c.1 + resH1 R (degInr N p) (fun _ _ ↦ rfl) c.2 :=
  rfl
/-- Unconditional `R`-linear isomorphism `ker(gamma0TwoDegeneracyTrivial) ≃ₗ[R]
FirstCohomology R (Gamma0Amalgam N p) (TrivialMod M)`. -/
noncomputable def kerGamma0TwoDegeneracyTrivialEquiv (R : Type*) (N p : ℕ) [CommRing R] [NeZero p]
    (M : Type*) [AddCommGroup M] [Module R M] :
    LinearMap.ker (gamma0TwoDegeneracyTrivial R N p M) ≃ₗ[R]
      FirstCohomology R (Gamma0Amalgam N p) (TrivialMod M) :=
  kerGamma0TwoDegeneracyEquivAmalgamH1 R (N := N) (p := p) (M := TrivialMod M)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    ((invariantSubmodule_eq_top_of_trivial (fun _ _ ↦ rfl)).trans
      (invariantSubmodule_eq_top_of_trivial (fun _ _ ↦ rfl)).symm)
/-- Unconditional Ihara criterion for constant coefficients on `Gamma0Amalgam N p`. -/
theorem gamma0TwoDegeneracyTrivial_injective_iff (R : Type*) (N p : ℕ) [CommRing R] [NeZero p]
    (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Injective (gamma0TwoDegeneracyTrivial R N p M) ↔
      Subsingleton (FirstCohomology R (Gamma0Amalgam N p) (TrivialMod M)) :=
  gamma0TwoDegeneracy_injective_iff (N := N) (p := p) (M := TrivialMod M)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    ((invariantSubmodule_eq_top_of_trivial (fun _ _ ↦ rfl)).trans
      (invariantSubmodule_eq_top_of_trivial (fun _ _ ↦ rfl)).symm)

/-- **Unramified Congruence-Subgroup Index and Nebentypus Cover Theorem**: for prime `p` coprime to
`N`, `[Γ₀(N) : Γ₀(Np)] = |ℙ¹(𝔽ₚ)| = p + 1` and `[Γ₀(Np) : Γ₀(N) ⊓ Γ₁(p)] = p - 1`. -/
theorem gamma0_unramified_index_and_diamond_cover {N p : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime N p) :
    (CongruenceSubgroup.Gamma0 (N * p)).relIndex (CongruenceSubgroup.Gamma0 N) =
        Fintype.card (ProjLineFp p) ∧
      (CongruenceSubgroup.Gamma0 (N * p)).relIndex (CongruenceSubgroup.Gamma0 N) = p + 1 ∧
      (gamma0DegHom N p false).range ≠ (gamma0DegHom N p true).range ∧
      (Gamma0Gamma1Aux N p).relIndex (CongruenceSubgroup.Gamma0 (N * p)) = p - 1 ∧
      (Gamma0Gamma1Aux N p).relIndex (CongruenceSubgroup.Gamma0 N) = (p - 1) * (p + 1) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, relIndex_gamma0_mul_prime hcop, range_gamma0DegHom_false_ne_true N p hp.one_lt,
    relIndex_gamma0Gamma1Aux_gamma0Mul hcop, relIndex_gamma0Gamma1Aux_gamma0 hcop⟩
  rw [relIndex_gamma0_mul_prime hcop, card_projLineFp p]

end CongruenceAmalgam

/-! ## 2. Cohomological Shimura--Ihara Lemma (Localized and Torsion Forms) -/

section CohomologicalShimuraIhara

/-- Pointwise transport of `IsEisensteinAnnihilated` to `CrossedCocycle 𝕋 G M`. -/
theorem isEisensteinAnnihilated_crossedCocycle {𝕋 ι G M : Type*} [CommRing 𝕋] [Group G]
    [AddCommGroup M] [Module 𝕋 M] [DistribMulAction G M] [SMulCommClass G 𝕋 M]
    {H : HeckeOperatorAlgebra 𝕋 ι} (hM : IsEisensteinAnnihilated H M) :
    IsEisensteinAnnihilated H (CrossedCocycle 𝕋 G M) := by
  intro i z
  ext g
  rw [CrossedCocycle.smul_apply, hM i (z g), CrossedCocycle.zero_apply]
/-- Transport of `IsEisensteinAnnihilated` to `FirstCohomology 𝕋 G M`. -/
theorem isEisensteinAnnihilated_firstCohomology {𝕋 ι G M : Type*} [CommRing 𝕋] [Group G]
    [AddCommGroup M] [Module 𝕋 M] [DistribMulAction G M] [SMulCommClass G 𝕋 M]
    {H : HeckeOperatorAlgebra 𝕋 ι} (hM : IsEisensteinAnnihilated H M) :
    IsEisensteinAnnihilated H (FirstCohomology 𝕋 G M) := by
  intro i c
  rcases mkH1_surjective 𝕋 G M c with ⟨z, rfl⟩
  rw [← map_smul, isEisensteinAnnihilated_crossedCocycle hM i z, map_zero]
/-- Transport of `IsEisensteinAnnihilated` to `FirstCohomology 𝕋 G (TrivialMod M)`. -/
theorem isEisensteinAnnihilated_firstCohomology_trivialMod {𝕋 ι G M : Type*} [CommRing 𝕋]
    [Group G] [AddCommGroup M] [Module 𝕋 M] {H : HeckeOperatorAlgebra 𝕋 ι}
    (hM : IsEisensteinAnnihilated H M) :
    IsEisensteinAnnihilated H (FirstCohomology 𝕋 G (TrivialMod M)) :=
  isEisensteinAnnihilated_firstCohomology (fun i m ↦ TrivialMod.ext (hM i m.val))
/-- Transport of `IsLocallyEisensteinNilpotent` to `H¹(Multiplicative ℤ, TrivialMod M)`. -/
theorem isLocallyEisensteinNilpotent_firstCohomology_mulInt {𝕋 ι M : Type*} [CommRing 𝕋]
    [AddCommGroup M] [Module 𝕋 M] {H : HeckeOperatorAlgebra 𝕋 ι}
    (hM : IsLocallyEisensteinNilpotent H M) :
    IsLocallyEisensteinNilpotent H (FirstCohomology 𝕋 (Multiplicative ℤ) (TrivialMod M)) :=
  hM.of_linearEquiv (firstCohomologyMulIntEquiv 𝕋 M).symm

/-- Hecke-equivariant group-amalgam data for the cohomological Shimura--Ihara lemma (with zero
smuggled conclusion fields): compatible actions on `Δ = G₁ *_{G₀} G₁`, `M^{G₀} = M^{G₁}`, and local
Eisenstein nilpotence of `H¹(Δ, M)`. -/
structure ShimuraIharaAmalgam (𝕋 ι : Type*) [CommRing 𝕋] {G₀ G₁ : Type*} [Group G₀] [Group G₁]
    (φ : (b : Bool) → G₀ →* G₁) (M : Type*) [AddCommGroup M] [Module 𝕋 M]
    [DistribMulAction G₀ M] [SMulCommClass G₀ 𝕋 M] [DistribMulAction G₁ M] [SMulCommClass G₁ 𝕋 M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) 𝕋 M] where
  /-- Good-prime Hecke operator algebra over `𝕋`. -/
  hecke : HeckeOperatorAlgebra 𝕋 ι
  /-- Action compatibility along `Monoid.PushoutI.of b : G₁ →* Δ`. -/
  smul_of : ∀ (b : Bool) (g : G₁) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m
  /-- Action compatibility along `Monoid.PushoutI.base φ : G₀ →* Δ`. -/
  smul_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m
  /-- Mayer--Vietoris `H⁰` invariant-equality hypothesis `M^{G₀} = M^{G₁}`. -/
  invariant_eq : invariantSubmodule 𝕋 G₀ M = invariantSubmodule 𝕋 G₁ M
  /-- Local Eisenstein nilpotence of `FirstCohomology 𝕋 (Monoid.PushoutI φ) M` under `hecke`. -/
  amalgam_eisenstein :
    IsLocallyEisensteinNilpotent hecke (FirstCohomology 𝕋 (Monoid.PushoutI φ) M)

namespace ShimuraIharaAmalgam

variable {𝕋 ι : Type*} [CommRing 𝕋] {G₀ G₁ : Type*} [Group G₀] [Group G₁]
  {φ : (b : Bool) → G₀ →* G₁}

/-- Constructor building a `ShimuraIharaAmalgam` on constant coefficients `TrivialMod M`. -/
def ofTrivialMod {M : Type*} [AddCommGroup M] [Module 𝕋 M] (H : HeckeOperatorAlgebra 𝕋 ι)
    (φ : (b : Bool) → G₀ →* G₁)
    (hE : IsLocallyEisensteinNilpotent H (FirstCohomology 𝕋 (Monoid.PushoutI φ) (TrivialMod M))) :
    ShimuraIharaAmalgam 𝕋 ι φ (TrivialMod M) where
  hecke := H
  smul_of _ _ _ := rfl
  smul_base _ _ := rfl
  invariant_eq := (invariantSubmodule_eq_top_of_trivial (fun _ _ ↦ rfl)).trans
    (invariantSubmodule_eq_top_of_trivial (fun _ _ ↦ rfl)).symm
  amalgam_eisenstein := hE

section GeneralCoeff

variable {M : Type*} [AddCommGroup M] [Module 𝕋 M]
  [DistribMulAction G₀ M] [SMulCommClass G₀ 𝕋 M] [DistribMulAction G₁ M] [SMulCommClass G₁ 𝕋 M]
  [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) 𝕋 M]

/-- The `𝕋`-linear two-degeneracy cohomology sum `H¹(G₁, M) × H¹(G₁, M) →ₗ[𝕋] H¹(G₀, M)`. -/
def twoDegeneracy (A : ShimuraIharaAmalgam 𝕋 ι φ M) :
    (FirstCohomology 𝕋 G₁ M × FirstCohomology 𝕋 G₁ M) →ₗ[𝕋] FirstCohomology 𝕋 G₀ M :=
  twoDegeneracySum 𝕋 φ A.smul_of A.smul_base
/-- Pointwise evaluation formula for `ShimuraIharaAmalgam.twoDegeneracy`. -/
@[simp] theorem twoDegeneracy_apply (A : ShimuraIharaAmalgam 𝕋 ι φ M)
    (c : FirstCohomology 𝕋 G₁ M × FirstCohomology 𝕋 G₁ M) :
    A.twoDegeneracy c =
      resH1 𝕋 (φ false) (smul_phi_eq_base_smul φ A.smul_of A.smul_base false) c.1 +
        resH1 𝕋 (φ true) (smul_phi_eq_base_smul φ A.smul_of A.smul_base true) c.2 :=
  rfl
/-- Canonical `𝕋`-linear isomorphism `ker(A.twoDegeneracy) ≃ₗ[𝕋] H¹(Monoid.PushoutI φ, M)`. -/
noncomputable def kerEquivAmalgamH1 (A : ShimuraIharaAmalgam 𝕋 ι φ M) :
    LinearMap.ker A.twoDegeneracy ≃ₗ[𝕋] FirstCohomology 𝕋 (Monoid.PushoutI φ) M :=
  kerTwoDegeneracySumEquivAmalgamH1 𝕋 φ A.smul_of A.smul_base
    (A.invariant_eq.trans (sup_idem _).symm)
/-- Local Eisenstein nilpotence of `ker(A.twoDegeneracy)` deduced via `A.kerEquivAmalgamH1`. -/
theorem isLocallyEisensteinNilpotent_ker (A : ShimuraIharaAmalgam 𝕋 ι φ M) :
    IsLocallyEisensteinNilpotent A.hecke (LinearMap.ker A.twoDegeneracy) :=
  A.amalgam_eisenstein.of_linearEquiv A.kerEquivAmalgamH1.symm
/-- Composite `(𝕋 ⧸ 𝔪)`-linear `𝔪`-torsion map `H¹(G₁, M)[𝔪]² →ₗ[𝕋 ⧸ 𝔪] H¹(G₀, M)[𝔪]`. -/
def torsionProdMap (A : ShimuraIharaAmalgam 𝕋 ι φ M) (𝔪 : Ideal 𝕋) :
    (maximalTorsion 𝔪 (FirstCohomology 𝕋 G₁ M) ×
        maximalTorsion 𝔪 (FirstCohomology 𝕋 G₁ M)) →ₗ[𝕋 ⧸ 𝔪]
      maximalTorsion 𝔪 (FirstCohomology 𝕋 G₀ M) :=
  (maximalTorsionLinearMap 𝔪 A.twoDegeneracy).comp
    (maximalTorsionProdEquiv 𝔪 (FirstCohomology 𝕋 G₁ M) (FirstCohomology 𝕋 G₁ M)).symm.toLinearMap

end GeneralCoeff
end ShimuraIharaAmalgam

section MainCohomologicalTheorems
variable {𝕋 ι : Type*} [CommRing 𝕋] {G₀ G₁ : Type*} [Group G₀] [Group G₁]
  {φ : (b : Bool) → G₀ →* G₁}

section FixedGroupCoeffs
variable {M : Type*} [AddCommGroup M] [Module 𝕋 M]
  [DistribMulAction G₀ M] [SMulCommClass G₀ 𝕋 M] [DistribMulAction G₁ M] [SMulCommClass G₁ 𝕋 M]
  [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) 𝕋 M]

/-- **Theorem 1 (Localized Cohomological Shimura--Ihara Lemma)**: `H¹(Δ, M)_𝔪 = 0` and
`(A.twoDegeneracy)_𝔪` is injective at every non-Eisenstein maximal ideal `𝔪`. -/
theorem shimura_ihara_localized_injective (A : ShimuraIharaAmalgam 𝕋 ι φ M) (𝔪 : Ideal 𝕋)
    [𝔪.IsPrime] (h𝔪 : IsNonEisensteinMaximal A.hecke 𝔪) :
    Subsingleton (LocalizedModule 𝔪.primeCompl (FirstCohomology 𝕋 (Monoid.PushoutI φ) M)) ∧
      Function.Injective (LocalizedModule.map 𝔪.primeCompl A.twoDegeneracy) :=
  ⟨subsingleton_localizedModule_of_nonEisenstein A.hecke _ A.amalgam_eisenstein 𝔪 h𝔪,
    localizedModule_map_injective_of_ker_eisenstein A.hecke A.twoDegeneracy
      A.isLocallyEisensteinNilpotent_ker 𝔪 h𝔪⟩
/-- **Theorem 2a (Flatness-Free `𝔪`-Torsion Shimura--Ihara Lemma)**: both `maximalTorsionLinearMap 𝔪
A.twoDegeneracy` and `A.torsionProdMap 𝔪` are injective at non-Eisenstein `𝔪`. -/
theorem shimura_ihara_maximalTorsion_injective (A : ShimuraIharaAmalgam 𝕋 ι φ M) {𝔪 : Ideal 𝕋}
    (h𝔪 : IsNonEisensteinMaximal A.hecke 𝔪) :
    Function.Injective (maximalTorsionLinearMap 𝔪 A.twoDegeneracy) ∧
      Function.Injective (A.torsionProdMap 𝔪) :=
  ⟨injective_maximalTorsionLinearMap_of_nonEisenstein A.hecke A.twoDegeneracy
      A.isLocallyEisensteinNilpotent_ker h𝔪,
    injective_prod_maximalTorsion_of_nonEisenstein A.hecke A.twoDegeneracy
      A.isLocallyEisensteinNilpotent_ker h𝔪⟩
/-- **Theorem 2c (Finite-Dimensional Multiplicity Doubling)**: `2 * finrank H¹(G₁, M)[𝔪] ≤ finrank
H¹(G₀, M)[𝔪]` at every non-Eisenstein maximal ideal `𝔪`. -/
theorem shimura_ihara_finrank_doubling (A : ShimuraIharaAmalgam 𝕋 ι φ M) (𝔪 : Ideal 𝕋) [𝔪.IsMaximal]
    (h𝔪 : IsNonEisensteinMaximal A.hecke 𝔪)
    [Module.Finite (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 (FirstCohomology 𝕋 G₀ M))] :
    2 * Module.finrank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 (FirstCohomology 𝕋 G₁ M)) ≤
      Module.finrank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 (FirstCohomology 𝕋 G₀ M)) :=
  two_mul_finrank_maximalTorsion_le_of_nonEisenstein A.hecke A.twoDegeneracy
    A.isLocallyEisensteinNilpotent_ker 𝔪 h𝔪
/-- Failure of multiplicity one at level `G₀` when `0 < finrank H¹(G₁, M)[𝔪]`. -/
theorem shimura_ihara_two_le_finrank (A : ShimuraIharaAmalgam 𝕋 ι φ M) (𝔪 : Ideal 𝕋) [𝔪.IsMaximal]
    (h𝔪 : IsNonEisensteinMaximal A.hecke 𝔪)
    [Module.Finite (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 (FirstCohomology 𝕋 G₀ M))]
    (hpos : 0 < Module.finrank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 (FirstCohomology 𝕋 G₁ M))) :
    2 ≤ Module.finrank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 (FirstCohomology 𝕋 G₀ M)) :=
  two_le_finrank_maximalTorsion_of_nonEisenstein A.hecke A.twoDegeneracy
    A.isLocallyEisensteinNilpotent_ker 𝔪 h𝔪 hpos
end FixedGroupCoeffs

/-- **Theorem 2b (Cardinal Multiplicity Doubling)**: `2 * rank H¹(G₁, M)[𝔪] ≤ rank H¹(G₀, M)[𝔪]`. -/
theorem shimura_ihara_rank_doubling {G₀' G₁' : Type u} [Group G₀'] [Group G₁']
    {φ' : (b : Bool) → G₀' →* G₁'} {M : Type u} [AddCommGroup M] [Module 𝕋 M]
    [DistribMulAction G₀' M] [SMulCommClass G₀' 𝕋 M]
    [DistribMulAction G₁' M] [SMulCommClass G₁' 𝕋 M]
    [DistribMulAction (Monoid.PushoutI φ') M] [SMulCommClass (Monoid.PushoutI φ') 𝕋 M]
    (A : ShimuraIharaAmalgam 𝕋 ι φ' M) (𝔪 : Ideal 𝕋) [𝔪.IsMaximal]
    (h𝔪 : IsNonEisensteinMaximal A.hecke 𝔪) :
    (2 : Cardinal.{u}) * Module.rank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 (FirstCohomology 𝕋 G₁' M)) ≤
      Module.rank (𝕋 ⧸ 𝔪) (maximalTorsion 𝔪 (FirstCohomology 𝕋 G₀' M)) :=
  two_mul_rank_maximalTorsion_le_of_nonEisenstein A.hecke A.twoDegeneracy
    A.isLocallyEisensteinNilpotent_ker 𝔪 h𝔪

/-- Direct congruence-subgroup specialization of localized and `𝔪`-torsion Shimura--Ihara
injectivity for `gamma0TwoDegeneracyTrivial 𝕋 N p M`. -/
theorem gamma0_ihara_injective_of_nonEisenstein (H : HeckeOperatorAlgebra 𝕋 ι) (N p : ℕ) [NeZero p]
    {M : Type*} [AddCommGroup M] [Module 𝕋 M]
    (hE : IsLocallyEisensteinNilpotent H (FirstCohomology 𝕋 (Gamma0Amalgam N p) (TrivialMod M)))
    (𝔪 : Ideal 𝕋) [𝔪.IsPrime] (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Function.Injective (LocalizedModule.map 𝔪.primeCompl (gamma0TwoDegeneracyTrivial 𝕋 N p M)) ∧
      Function.Injective (maximalTorsionLinearMap 𝔪 (gamma0TwoDegeneracyTrivial 𝕋 N p M)) := by
  let A := ShimuraIharaAmalgam.ofTrivialMod H (gamma0DegHom N p) hE
  exact ⟨(shimura_ihara_localized_injective A 𝔪 h𝔪).2,
    (shimura_ihara_maximalTorsion_injective A h𝔪).1⟩

end MainCohomologicalTheorems
end CohomologicalShimuraIhara

/-! ## 3. Modulo-`I` Saturation of the `p`-Old Submodule -/

section IdealSaturation

variable {𝕋 N M : Type*} [CommRing 𝕋] [AddCommGroup N] [Module 𝕋 N] [AddCommGroup M] [Module 𝕋 M]

/-- A `𝕋`-submodule `L ≤ M` is **`I`-saturated** if `(I • ⊤) ⊓ L ≤ I • L`. -/
def IsIdealSaturated (I : Ideal 𝕋) (L : Submodule 𝕋 M) : Prop :=
  (I • (⊤ : Submodule 𝕋 M)) ⊓ L ≤ I • L
/-- For any ideal `I` and submodule `L ≤ M`, `I • L ≤ (I • ⊤) ⊓ L`. -/
theorem smul_le_inf_top (I : Ideal 𝕋) (L : Submodule 𝕋 M) :
    I • L ≤ (I • (⊤ : Submodule 𝕋 M)) ⊓ L :=
  le_inf (fun _ hx ↦ Submodule.smul_induction_on hx
    (fun _ hr _ _ ↦ Submodule.smul_mem_smul hr trivial) (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂))
    Submodule.smul_le_right
/-- `IsIdealSaturated I L` holds if and only if `(I • ⊤) ⊓ L = I • L`. -/
theorem isIdealSaturated_iff_inf_eq (I : Ideal 𝕋) (L : Submodule 𝕋 M) :
    IsIdealSaturated I L ↔ (I • (⊤ : Submodule 𝕋 M)) ⊓ L = I • L :=
  ⟨fun h ↦ le_antisymm h (smul_le_inf_top I L), fun h ↦ le_of_eq h⟩
/-- The whole module `⊤ : Submodule 𝕋 M` is `I`-saturated for every ideal `I`. -/
theorem isIdealSaturated_top (I : Ideal 𝕋) : IsIdealSaturated I (⊤ : Submodule 𝕋 M) :=
  fun _ hx ↦ hx.1
/-- The zero submodule `⊥ : Submodule 𝕋 M` is `I`-saturated for every ideal `I`. -/
theorem isIdealSaturated_bot (I : Ideal 𝕋) : IsIdealSaturated I (⊥ : Submodule 𝕋 M) := by
  rintro x ⟨_, rfl⟩
  exact zero_mem (I • ⊥)

/-- Every `𝕋`-linear map `f : N →ₗ[𝕋] M` sends `I • ⊤` into `I • LinearMap.range f`. -/
theorem map_smul_top_le_smul_range (I : Ideal 𝕋) (f : N →ₗ[𝕋] M) :
    Submodule.map f (I • (⊤ : Submodule 𝕋 N)) ≤ I • LinearMap.range f := by
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.smul_induction_on hx (fun r hr n _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr ⟨n, rfl⟩
  · rw [map_add]
    exact add_mem h₁ h₂

/-- Modulo-`I` reduction `N ⧸ (I • ⊤) →ₗ[𝕋] M ⧸ (I • ⊤)` induced by `f : N →ₗ[𝕋] M`. -/
def modIdealMap (I : Ideal 𝕋) (f : N →ₗ[𝕋] M) :
    (N ⧸ (I • (⊤ : Submodule 𝕋 N))) →ₗ[𝕋] (M ⧸ (I • (⊤ : Submodule 𝕋 M))) :=
  Submodule.mapQ (I • (⊤ : Submodule 𝕋 N)) (I • (⊤ : Submodule 𝕋 M)) f
    (fun x hx ↦ (smul_le_inf_top I (LinearMap.range f)
      (map_smul_top_le_smul_range I f ⟨x, hx, rfl⟩)).1)
/-- Action of `modIdealMap I f` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp] theorem modIdealMap_mkQ (I : Ideal 𝕋) (f : N →ₗ[𝕋] M) (x : N) :
    modIdealMap I f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  rfl

/-- Image of `I • (⊤ : Submodule 𝕋 L)` under `L.subtype` equals `I • L`. -/
theorem map_subtype_smul_top_eq (I : Ideal 𝕋) (L : Submodule 𝕋 M) :
    Submodule.map L.subtype (I • (⊤ : Submodule 𝕋 L)) = I • L := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_induction_on hx (fun _ hr l _ ↦ Submodule.smul_mem_smul hr l.2)
      (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
  · intro x hx
    refine Submodule.smul_induction_on hx
      (fun r hr l hl ↦ ⟨r • ⟨l, hl⟩, Submodule.smul_mem_smul hr trivial, rfl⟩) ?_
    rintro _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
    exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [map_add, h₁, h₂]⟩

/-- Exact characterization of `IsIdealSaturated I L` as injectivity of `modIdealMap I L.subtype`. -/
theorem isIdealSaturated_iff_modIdealMap_subtype_injective (I : Ideal 𝕋) (L : Submodule 𝕋 M) :
    IsIdealSaturated I L ↔ Function.Injective (modIdealMap I L.subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro hsat q
    refine Submodule.Quotient.induction_on _ q fun x hker ↦ ?_
    rw [LinearMap.mem_ker, modIdealMap_mkQ, Submodule.Quotient.mk_eq_zero] at hker
    have hmem : (x : M) ∈ I • L := hsat ⟨hker, x.2⟩
    rw [← map_subtype_smul_top_eq I L] at hmem
    rcases hmem with ⟨y, hy, hyx⟩
    rw [← Subtype.ext hyx]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  · intro hinj m hm
    let x : L := ⟨m, hm.2⟩
    have hker : (Submodule.Quotient.mk x : L ⧸ (I • (⊤ : Submodule 𝕋 L))) ∈
        LinearMap.ker (modIdealMap I L.subtype) := by
      rw [LinearMap.mem_ker, modIdealMap_mkQ, Submodule.Quotient.mk_eq_zero]
      exact hm.1
    rw [← map_subtype_smul_top_eq I L]
    exact ⟨x, (Submodule.Quotient.mk_eq_zero _).mp (hinj _ hker), rfl⟩

/-- Whenever `modIdealMap I f` is injective, `LinearMap.range f` is `I`-saturated in `M`. -/
theorem isIdealSaturated_range_of_modIdealMap_injective (I : Ideal 𝕋) (f : N →ₗ[𝕋] M)
    (hinj : Function.Injective (modIdealMap I f)) :
    IsIdealSaturated I (LinearMap.range f) := by
  rintro y ⟨hyI, ⟨x, rfl⟩⟩
  have hmk : modIdealMap I f (Submodule.Quotient.mk x) = 0 := by
    rw [modIdealMap_mkQ]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hyI
  have hx0 : (Submodule.Quotient.mk x : N ⧸ (I • (⊤ : Submodule 𝕋 N))) = 0 :=
    hinj (hmk.trans (map_zero _).symm)
  exact map_smul_top_le_smul_range I f ⟨x, (Submodule.Quotient.mk_eq_zero _).mp hx0, rfl⟩

/-- **Coprime Left-Multiplier Criterion for Modulo-`I` Injectivity and Saturation**: if `m ∈ I`,
`b * u + m = 1`, and `g (f x) - u • x ∈ I • ⊤` for all `x`, then `modIdealMap I f` is injective and
`LinearMap.range f` is `I`-saturated. -/
theorem modIdealMap_injective_and_range_saturated_of_leftInverse_mod
    (I : Ideal 𝕋) (f : N →ₗ[𝕋] M) (g : M →ₗ[𝕋] N) {u b m : 𝕋}
    (hm : m ∈ I) (hbu : b * u + m = 1)
    (hleft : ∀ x : N, g (f x) - u • x ∈ I • (⊤ : Submodule 𝕋 N)) :
    Function.Injective (modIdealMap I f) ∧ IsIdealSaturated I (LinearMap.range f) := by
  have hinj : Function.Injective (modIdealMap I f) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q
    refine Submodule.Quotient.induction_on _ q fun x hker ↦ ?_
    rw [LinearMap.mem_ker, modIdealMap_mkQ, Submodule.Quotient.mk_eq_zero] at hker
    have hgfx : g (f x) ∈ I • (⊤ : Submodule 𝕋 N) :=
      (smul_le_inf_top I (LinearMap.range g)
        (map_smul_top_le_smul_range I g ⟨f x, hker, rfl⟩)).1
    have hux : u • x ∈ I • (⊤ : Submodule 𝕋 N) := by
      have hdiff := sub_mem hgfx (hleft x)
      rwa [sub_sub_cancel] at hdiff
    have hbux : (b * u) • x ∈ I • (⊤ : Submodule 𝕋 N) := by
      rw [mul_smul]
      exact Submodule.smul_mem _ b hux
    have hx : x ∈ I • (⊤ : Submodule 𝕋 N) := by
      have hsum := add_mem hbux (Submodule.smul_mem_smul hm (trivial : x ∈ ⊤))
      rwa [← add_smul, hbu, one_smul] at hsum
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  exact ⟨hinj, isIdealSaturated_range_of_modIdealMap_injective I f hinj⟩

/-- Exact retraction specialization: if `g ∘ f = id`, then `modIdealMap I f` is injective and
`LinearMap.range f` is `I`-saturated for every ideal `I : Ideal 𝕋`. -/
theorem isIdealSaturated_range_of_leftInverse (I : Ideal 𝕋) (f : N →ₗ[𝕋] M) (g : M →ₗ[𝕋] N)
    (hgf : ∀ x : N, g (f x) = x) :
    Function.Injective (modIdealMap I f) ∧ IsIdealSaturated I (LinearMap.range f) :=
  modIdealMap_injective_and_range_saturated_of_leftInverse_mod I f g (u := 1) (b := 1) (m := 0)
    (zero_mem I) (by ring) (fun x ↦ by
      rw [hgf x, one_smul, sub_self]
      exact zero_mem _)

/-- Principal-ideal cokernel torsion-freeness criterion: if `M ⧸ LinearMap.range f` has no nonzero
`ϖ`-torsion, then `LinearMap.range f` is `(ϖ)`-saturated. -/
theorem isIdealSaturated_span_singleton_of_torsionFree_coker (ϖ : 𝕋) (f : N →ₗ[𝕋] M)
    (hcoker : ∀ q : M ⧸ LinearMap.range f, ϖ • q = 0 → q = 0) :
    IsIdealSaturated (Ideal.span {ϖ}) (LinearMap.range f) := by
  rintro y ⟨hyI, hyR⟩
  have hy_mul : ∃ z : M, y = ϖ • z :=
    Submodule.smul_induction_on hyI
      (fun r hr m _ ↦ let ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hr
        ⟨c • m, hc ▸ mul_smul ϖ c m⟩)
      (fun _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₁ + z₂, by rw [hz₁, hz₂, smul_add]⟩)
  rcases hy_mul with ⟨z, rfl⟩
  have hqz : ϖ • Submodule.mkQ (LinearMap.range f) z = 0 := by
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hyR
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ)
    ((Submodule.Quotient.mk_eq_zero _).mp (hcoker _ hqz))

end IdealSaturation

/-! ## 4. Character-Group Shimura Curve Dual Gram & Steinberg Level-Raising Bridge -/

section CharacterGroupAndSteinbergBridge

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {p : ℕ}

/-- Factorization `oldspaceDiscriminant G = ((p + 1) • id - T_p) ∘ ((p + 1) • id + T_p)`. -/
theorem oldspaceDiscriminant_eq_comp_factors {R : Type*} [CommRing R]
    (G : RegularShimuraGraph V E p) :
    oldspaceDiscriminant (R := R) G =
      ((((p + 1 : ℕ) : R) • (LinearMap.id : (V → R) →ₗ[R] (V → R)) - vertexHecke G).comp
        (((p + 1 : ℕ) : R) • (LinearMap.id : (V → R) →ₗ[R] (V → R)) + vertexHecke G)) := by
  apply LinearMap.ext
  intro f
  ext v
  have h1 : oldspaceDiscriminant (R := R) G f v =
      (((p + 1 : ℕ) : R) ^ 2) * f v - vertexHecke G (vertexHecke G f) v := rfl
  simp only [h1, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Canonical `R`-linear embedding `ker(twoDegeneracy G) →ₗ[R] ker(oldspaceDiscriminant G)²`. -/
def kerTwoDegeneracyToKerDiscriminant {R : Type*} [CommRing R] (G : RegularShimuraGraph V E p) :
    LinearMap.ker (RegularShimuraGraph.twoDegeneracy (R := R) G) →ₗ[R]
      LinearMap.ker (oldspaceDiscriminant (R := R) G) ×
        LinearMap.ker (oldspaceDiscriminant (R := R) G) where
  toFun x :=
    have hadj : (oldspaceDiscriminant G x.1.1, oldspaceDiscriminant G x.1.2) = 0 := by
      rw [← ribetGramAdjugate_dualDegeneracy_twoDegeneracy G x.1.1 x.1.2,
        LinearMap.mem_ker.mp x.2, map_zero, map_zero]
    (⟨x.1.1, LinearMap.mem_ker.mpr (Prod.mk.inj hadj).1⟩,
      ⟨x.1.2, LinearMap.mem_ker.mpr (Prod.mk.inj hadj).2⟩)
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_smul' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
/-- `kerTwoDegeneracyToKerDiscriminant G` is injective over every commutative ring `R`. -/
theorem kerTwoDegeneracyToKerDiscriminant_injective {R : Type*} [CommRing R]
    (G : RegularShimuraGraph V E p) :
    Function.Injective (kerTwoDegeneracyToKerDiscriminant (R := R) G) :=
  fun _ _ hxy ↦ Subtype.ext (Prod.ext
    (congrArg Subtype.val (Prod.mk.inj hxy).1) (congrArg Subtype.val (Prod.mk.inj hxy).2))

/-- **Character-Group Non-Eisenstein Localization & Torsion Theorem**: if `ker(oldspaceDiscriminant
G)` is locally Eisenstein-nilpotent under `H`, then `G.twoDegeneracy` is injective after localizing
at `𝔪` and on `𝔪`-torsion for every non-Eisenstein maximal ideal `𝔪`. -/
theorem shimuraGraph_localized_and_torsion_injective_of_discriminant_eisenstein
    {𝕋 ι : Type*} [CommRing 𝕋] (H : HeckeOperatorAlgebra 𝕋 ι) (G : RegularShimuraGraph V E p)
    (hΔ : IsLocallyEisensteinNilpotent H (LinearMap.ker (oldspaceDiscriminant (R := 𝕋) G)))
    (𝔪 : Ideal 𝕋) [𝔪.IsPrime] (h𝔪 : IsNonEisensteinMaximal H 𝔪) :
    Function.Injective
        (LocalizedModule.map 𝔪.primeCompl (RegularShimuraGraph.twoDegeneracy (R := 𝕋) G)) ∧
      Function.Injective
        (maximalTorsionLinearMap 𝔪 (RegularShimuraGraph.twoDegeneracy (R := 𝕋) G)) := by
  have hprod := hΔ.prod hΔ
  have hker : IsLocallyEisensteinNilpotent H
      (LinearMap.ker (RegularShimuraGraph.twoDegeneracy (R := 𝕋) G)) := fun i x ↦ by
    rcases hprod i (kerTwoDegeneracyToKerDiscriminant G x) with ⟨k, hk⟩
    refine ⟨k, kerTwoDegeneracyToKerDiscriminant_injective G ?_⟩
    rw [map_smul, hk, map_zero]
  exact ⟨localizedModule_map_injective_of_ker_eisenstein H _ hker 𝔪 h𝔪,
    injective_maximalTorsionLinearMap_of_nonEisenstein H _ hker h𝔪⟩

/-- Raynaud's degree-zero toric character submodule `{ f : X → R | ∑ x : X, f x = 0 }`. -/
def degreeZeroSubmodule (X R : Type*) [Fintype X] [CommRing R] : Submodule R (X → R) where
  carrier := { f : X → R | ∑ x : X, f x = 0 }
  add_mem' {f₁ f₂} h₁ h₂ := by
    change ∑ x : X, (f₁ x + f₂ x) = 0
    rw [Finset.sum_add_distrib, h₁, h₂, add_zero]
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    change ∑ x : X, c * f x = 0
    rw [← Finset.mul_sum, hf, mul_zero]
/-- Membership in `degreeZeroSubmodule X R` is equivalent to `∑ x : X, f x = 0`. -/
theorem mem_degreeZeroSubmodule_iff {X R : Type*} [Fintype X] [CommRing R] (f : X → R) :
    f ∈ degreeZeroSubmodule X R ↔ ∑ x : X, f x = 0 :=
  Iff.rfl

/-- Source-sum scaling law `∑ e : E, f (G.src e) = (p + 1) * ∑ v : V, f v`. -/
theorem sum_src_eq {R : Type*} [CommRing R] (G : RegularShimuraGraph V E p) (f : V → R) :
    (∑ e : E, f (G.src e)) = ((p + 1 : ℕ) : R) * ∑ v : V, f v := by
  rw [G.sum_univ_eq_sum_outEdges, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_congr rfl (fun e he ↦ by rw [(G.mem_outEdges v e).mp he]), Finset.sum_const,
    G.card_outEdges_eq v, nsmul_eq_mul]
/-- Target-sum scaling law `∑ e : E, f (G.tgt e) = (p + 1) * ∑ v : V, f v`. -/
theorem sum_tgt_eq {R : Type*} [CommRing R] (G : RegularShimuraGraph V E p) (f : V → R) :
    (∑ e : E, f (G.tgt e)) = ((p + 1 : ℕ) : R) * ∑ v : V, f v := by
  rw [G.sum_univ_eq_sum_inEdges, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_congr rfl (fun e he ↦ by rw [(G.mem_inEdges v e).mp he]), Finset.sum_const,
    G.card_inEdges_eq v, nsmul_eq_mul]
/-- Vertex-sum scaling law `∑ v, (vertexHecke G f) v = (p + 1) * ∑ v, f v`. -/
theorem sum_vertexHecke_eq {R : Type*} [CommRing R] (G : RegularShimuraGraph V E p) (f : V → R) :
    (∑ v : V, vertexHecke G f v) = ((p + 1 : ℕ) : R) * ∑ v : V, f v := by
  rw [← sum_tgt_eq G f]
  exact (G.sum_univ_eq_sum_outEdges (fun e ↦ f (G.tgt e))).symm
/-- For every vertex function `g : V → R`, `G.twoDegeneracy (g, -g)` has total edge sum `0`. -/
theorem twoDegeneracy_neg_mem_degreeZero {R : Type*} [CommRing R] (G : RegularShimuraGraph V E p)
    (g : V → R) : G.twoDegeneracy (g, -g) ∈ degreeZeroSubmodule E R := by
  change (∑ e : E, (g (G.src e) + (-g) (G.tgt e))) = 0
  rw [Finset.sum_add_distrib, sum_src_eq G g, sum_tgt_eq G (-g)]
  have hneg : (∑ v : V, (-g) v) = -∑ v : V, g v := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  rw [hneg, mul_neg, add_neg_cancel]
/-- Restriction of `vertexHecke G` to an endomorphism of `degreeZeroSubmodule V R`. -/
def cuspidalVertexHecke (G : RegularShimuraGraph V E p) (R : Type*) [CommRing R] :
    degreeZeroSubmodule V R →ₗ[R] degreeZeroSubmodule V R where
  toFun f := ⟨vertexHecke G f.1, by
    rw [mem_degreeZeroSubmodule_iff, sum_vertexHecke_eq, f.2, mul_zero]⟩
  map_add' f₁ f₂ := Subtype.ext (map_add (vertexHecke G) f₁.1 f₂.1)
  map_smul' c f := Subtype.ext (map_smul (vertexHecke G) c f.1)
/-- Restriction of `twoDegeneracy G` to degree-zero submodules. -/
def cuspidalTwoDegeneracy (G : RegularShimuraGraph V E p) (R : Type*) [CommRing R] :
    (degreeZeroSubmodule V R × degreeZeroSubmodule V R) →ₗ[R] degreeZeroSubmodule E R where
  toFun x := ⟨G.twoDegeneracy (x.1.1, x.2.1), by
    change (∑ e : E, (x.1.1 (G.src e) + x.2.1 (G.tgt e))) = 0
    rw [Finset.sum_add_distrib, sum_src_eq G x.1.1, sum_tgt_eq G x.2.1, x.1.2, x.2.2,
      mul_zero, add_zero]⟩
  map_add' x y := Subtype.ext (map_add G.twoDegeneracy (x.1.1, x.2.1) (y.1.1, y.2.1))
  map_smul' c x := Subtype.ext (map_smul G.twoDegeneracy c (x.1.1, x.2.1))
/-- Restriction of `dualDegeneracy G` to degree-zero submodules. -/
def cuspidalDualDegeneracy (G : RegularShimuraGraph V E p) (R : Type*) [CommRing R] :
    degreeZeroSubmodule E R →ₗ[R] (degreeZeroSubmodule V R × degreeZeroSubmodule V R) where
  toFun φ := (⟨(G.dualDegeneracy φ.1).1, by
      change (∑ v : V, ∑ e ∈ G.outEdges v, φ.1 e) = 0
      rw [← G.sum_univ_eq_sum_outEdges]
      exact φ.2⟩,
    ⟨(G.dualDegeneracy φ.1).2, by
      change (∑ v : V, ∑ e ∈ G.inEdges v, φ.1 e) = 0
      rw [← G.sum_univ_eq_sum_inEdges]
      exact φ.2⟩)
  map_add' φ₁ φ₂ := Prod.ext (Subtype.ext (congrArg Prod.fst (map_add G.dualDegeneracy φ₁.1 φ₂.1)))
    (Subtype.ext (congrArg Prod.snd (map_add G.dualDegeneracy φ₁.1 φ₂.1)))
  map_smul' c φ := Prod.ext (Subtype.ext (congrArg Prod.fst (map_smul G.dualDegeneracy c φ.1)))
    (Subtype.ext (congrArg Prod.snd (map_smul G.dualDegeneracy c φ.1)))
/-- Restriction of `ribetGramAdjugate G` to `(degreeZeroSubmodule V R)²`. -/
def cuspidalRibetGramAdjugate (G : RegularShimuraGraph V E p) (R : Type*) [CommRing R] :
    (degreeZeroSubmodule V R × degreeZeroSubmodule V R) →ₗ[R]
      (degreeZeroSubmodule V R × degreeZeroSubmodule V R) where
  toFun x := (⟨(G.ribetGramAdjugate (x.1.1, x.2.1)).1,
      (((p + 1 : ℕ) : R) • x.1 - cuspidalVertexHecke G R x.2).2⟩,
    ⟨(G.ribetGramAdjugate (x.1.1, x.2.1)).2,
      (-cuspidalVertexHecke G R x.1 + ((p + 1 : ℕ) : R) • x.2).2⟩)
  map_add' x y := Prod.ext
    (Subtype.ext (congrArg Prod.fst (map_add G.ribetGramAdjugate (x.1.1, x.2.1) (y.1.1, y.2.1))))
    (Subtype.ext (congrArg Prod.snd (map_add G.ribetGramAdjugate (x.1.1, x.2.1) (y.1.1, y.2.1))))
  map_smul' c x := Prod.ext
    (Subtype.ext (congrArg Prod.fst (map_smul G.ribetGramAdjugate c (x.1.1, x.2.1))))
    (Subtype.ext (congrArg Prod.snd (map_smul G.ribetGramAdjugate c (x.1.1, x.2.1))))
/-- Restriction of `oldspaceDiscriminant G` to `degreeZeroSubmodule V R`. -/
def cuspidalOldspaceDiscriminant (G : RegularShimuraGraph V E p) (R : Type*) [CommRing R] :
    degreeZeroSubmodule V R →ₗ[R] degreeZeroSubmodule V R where
  toFun f := ⟨oldspaceDiscriminant G f.1, by
    have h1 : ∑ v : V, vertexHecke G f.1 v = 0 := by rw [sum_vertexHecke_eq, f.2, mul_zero]
    have h2 : ∑ v : V, vertexHecke G (vertexHecke G f.1) v = 0 := by
      rw [sum_vertexHecke_eq, h1, mul_zero]
    change ∑ v : V, ((((p + 1 : ℕ) : R) ^ 2) * f.1 v - vertexHecke G (vertexHecke G f.1) v) = 0
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, f.2, h2, mul_zero, sub_zero]⟩
  map_add' f₁ f₂ := Subtype.ext (map_add (oldspaceDiscriminant G) f₁.1 f₂.1)
  map_smul' c f := Subtype.ext (map_smul (oldspaceDiscriminant G) c f.1)
/-- Left cuspidal Gram-adjugate identity on `degreeZeroSubmodule V R`. -/
theorem cuspidalRibetGramAdjugate_dual_twoDegeneracy {R : Type*} [CommRing R]
    (G : RegularShimuraGraph V E p) (x : degreeZeroSubmodule V R × degreeZeroSubmodule V R) :
    cuspidalRibetGramAdjugate G R (cuspidalDualDegeneracy G R (cuspidalTwoDegeneracy G R x)) =
      (cuspidalOldspaceDiscriminant G R x.1, cuspidalOldspaceDiscriminant G R x.2) :=
  Prod.ext
    (Subtype.ext (congrArg Prod.fst (ribetGramAdjugate_dualDegeneracy_twoDegeneracy G x.1.1 x.2.1)))
    (Subtype.ext (congrArg Prod.snd (ribetGramAdjugate_dualDegeneracy_twoDegeneracy G x.1.1 x.2.1)))
/-- Right cuspidal Gram-adjugate identity on `degreeZeroSubmodule V R`. -/
theorem cuspidalDual_twoDegeneracy_adjugate {R : Type*} [CommRing R]
    (G : RegularShimuraGraph V E p) (x : degreeZeroSubmodule V R × degreeZeroSubmodule V R) :
    cuspidalDualDegeneracy G R (cuspidalTwoDegeneracy G R (cuspidalRibetGramAdjugate G R x)) =
      (cuspidalOldspaceDiscriminant G R x.1, cuspidalOldspaceDiscriminant G R x.2) :=
  Prod.ext
    (Subtype.ext (congrArg Prod.fst (ribetGramOperator_comp_ribetGramAdjugate G (x.1.1, x.2.1))))
    (Subtype.ext (congrArg Prod.snd (ribetGramOperator_comp_ribetGramAdjugate G (x.1.1, x.2.1))))

/-- **Toric Character-Group Ihara Splitting Theorem**: when `cuspidalOldspaceDiscriminant G R` is
bijective, `cuspidalTwoDegeneracy G R` is injective and `degreeZeroSubmodule E R` splits as
`range(cuspidalTwoDegeneracy) ⊕ ker(cuspidalDualDegeneracy)`. -/
theorem cuspidalTwoDegeneracy_injective_and_isCompl_of_bijective {R : Type*} [CommRing R]
    (G : RegularShimuraGraph V E p) (hbij : Function.Bijective (cuspidalOldspaceDiscriminant G R)) :
    Function.Injective (cuspidalTwoDegeneracy G R) ∧
      IsCompl (LinearMap.range (cuspidalTwoDegeneracy G R))
        (LinearMap.ker (cuspidalDualDegeneracy G R)) := by
  have hinj : Function.Injective (cuspidalTwoDegeneracy G R) := fun x y hxy ↦ by
    have hadj := congrArg (fun z ↦ cuspidalRibetGramAdjugate G R (cuspidalDualDegeneracy G R z)) hxy
    rw [cuspidalRibetGramAdjugate_dual_twoDegeneracy,
      cuspidalRibetGramAdjugate_dual_twoDegeneracy] at hadj
    exact Prod.ext (hbij.1 (Prod.mk.inj hadj).1) (hbij.1 (Prod.mk.inj hadj).2)
  refine ⟨hinj, ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩⟩
  · rw [Submodule.eq_bot_iff]
    rintro ψ ⟨⟨x, rfl⟩, hker⟩
    have hadj : cuspidalRibetGramAdjugate G R
        (cuspidalDualDegeneracy G R (cuspidalTwoDegeneracy G R x)) = 0 := by
      rw [LinearMap.mem_ker.mp hker, map_zero]
    rw [cuspidalRibetGramAdjugate_dual_twoDegeneracy] at hadj
    have hx : x = 0 := Prod.ext (hbij.1 ((Prod.mk.inj hadj).1.trans (map_zero _).symm))
      (hbij.1 ((Prod.mk.inj hadj).2.trans (map_zero _).symm))
    rw [hx, map_zero]
  · rw [eq_top_iff]
    intro φ _
    let eΔ := Equiv.ofBijective (cuspidalOldspaceDiscriminant G R) hbij
    let y := cuspidalRibetGramAdjugate G R (cuspidalDualDegeneracy G R φ)
    let x : degreeZeroSubmodule V R × degreeZeroSubmodule V R := (eΔ.symm y.1, eΔ.symm y.2)
    have hadj_inj : Function.Injective (cuspidalRibetGramAdjugate G R) := fun u w huw ↦ by
      have hprod := congrArg (fun z ↦ cuspidalDualDegeneracy G R (cuspidalTwoDegeneracy G R z)) huw
      rw [cuspidalDual_twoDegeneracy_adjugate, cuspidalDual_twoDegeneracy_adjugate] at hprod
      exact Prod.ext (hbij.1 (Prod.mk.inj hprod).1) (hbij.1 (Prod.mk.inj hprod).2)
    have hgram : cuspidalDualDegeneracy G R (cuspidalTwoDegeneracy G R x) =
        cuspidalDualDegeneracy G R φ := by
      apply hadj_inj
      rw [cuspidalRibetGramAdjugate_dual_twoDegeneracy]
      exact Prod.ext (eΔ.apply_symm_apply y.1) (eΔ.apply_symm_apply y.2)
    have hdecomp : φ = cuspidalTwoDegeneracy G R x + (φ - cuspidalTwoDegeneracy G R x) := by abel
    rw [hdecomp]
    refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
    rw [LinearMap.mem_ker, map_sub, hgram, sub_self]

/-- **Saturation of the `p`-Old Character Submodule**: if `cuspidalOldspaceDiscriminant G 𝕋 = u •
id` with `b * u + m = 1` (`m ∈ I`), then `modIdealMap I (cuspidalTwoDegeneracy G 𝕋)` is injective
and `range (cuspidalTwoDegeneracy G 𝕋)` is `I`-saturated. -/
theorem isIdealSaturated_cuspidalOldspace_of_coprime_discriminant {𝕋 : Type*} [CommRing 𝕋]
    (G : RegularShimuraGraph V E p) (I : Ideal 𝕋) {u b m : 𝕋} (hm : m ∈ I) (hbu : b * u + m = 1)
    (hΔ : ∀ f : degreeZeroSubmodule V 𝕋, cuspidalOldspaceDiscriminant G 𝕋 f = u • f) :
    Function.Injective (modIdealMap I (cuspidalTwoDegeneracy G 𝕋)) ∧
      IsIdealSaturated I (LinearMap.range (cuspidalTwoDegeneracy G 𝕋)) :=
  modIdealMap_injective_and_range_saturated_of_leftInverse_mod I (cuspidalTwoDegeneracy G 𝕋)
    ((cuspidalRibetGramAdjugate G 𝕋).comp (cuspidalDualDegeneracy G 𝕋)) hm hbu (fun x ↦ by
      rw [LinearMap.comp_apply, cuspidalRibetGramAdjugate_dual_twoDegeneracy, hΔ x.1, hΔ x.2]
      have heq : (u • x.1, u • x.2) - u • x = 0 := sub_self (u • x)
      rw [heq]
      exact zero_mem _)

/-- **Steinberg Level-Raising Degeneration Bridge (`+1` Sign)**: when `T_p f = (p + 1) • f`,
`oldspaceDiscriminant G f = 0`, `ribetGramOperator G (f, -f) = 0`, and `α(f, -f)` lies in
`range(twoDegeneracy) ⊓ steinbergHarmonicSubmodule` with `U_p = +1`. -/
theorem levelRaising_steinberg_gram_bridge_plus {R : Type*} [CommRing R]
    (G : RegularShimuraGraph V E p) {f : V → R} (hf : vertexHecke G f = ((p + 1 : ℕ) : R) • f) :
    oldspaceDiscriminant G f = 0 ∧
      ribetGramOperator G (f, -f) = 0 ∧
      (ribetScalarGramMatrix p ((p + 1 : ℕ) : R)).det = 0 ∧
      G.twoDegeneracy (f, -f) ∈
        LinearMap.range (RegularShimuraGraph.twoDegeneracy (R := R) G) ⊓
          steinbergHarmonicSubmodule G R ∧
      iwahoriUq G (G.twoDegeneracy (f, -f)) = G.twoDegeneracy (f, -f) := by
  have hgram : ribetGramOperator G (f, -f) = 0 := levelRaising_plus_dualDegeneracy_eq_zero G hf
  have hΔ : oldspaceDiscriminant G f = 0 := by
    have hadj := ribetGramAdjugate_dualDegeneracy_twoDegeneracy G f (-f)
    have hz : dualDegeneracy G (G.twoDegeneracy (f, -f)) = 0 := hgram
    rw [hz, map_zero] at hadj
    exact (Prod.mk.inj hadj.symm).1
  refine ⟨hΔ, hgram, ?_, ⟨⟨(f, -f), rfl⟩, levelRaising_plus_mem_steinberg G hf⟩,
    levelRaising_plus_iwahoriUq_eq_self G hf⟩
  rw [det_ribetScalarGramMatrix_factored, sub_self, zero_mul]

/-- **Symmetric Harmonic Level-Raising Degeneration Bridge (`-1` Sign)**: when `T_p f = -(p + 1) •
f`, `oldspaceDiscriminant G f = 0`, `ribetGramOperator G (f, f) = 0`, and `α(f, f)` lies in
`range(twoDegeneracy) ⊓ symmetricHarmonicSubmodule` with `U_p = -1`. -/
theorem levelRaising_symmetric_gram_bridge_minus {R : Type*} [CommRing R]
    (G : RegularShimuraGraph V E p) {f : V → R} (hf : vertexHecke G f = -(((p + 1 : ℕ) : R) • f)) :
    oldspaceDiscriminant G f = 0 ∧
      ribetGramOperator G (f, f) = 0 ∧
      (ribetScalarGramMatrix p (-((p + 1 : ℕ) : R))).det = 0 ∧
      G.twoDegeneracy (f, f) ∈
        LinearMap.range (RegularShimuraGraph.twoDegeneracy (R := R) G) ⊓
          symmetricHarmonicSubmodule G R ∧
      iwahoriUq G (G.twoDegeneracy (f, f)) = -G.twoDegeneracy (f, f) := by
  have hgram : ribetGramOperator G (f, f) = 0 := levelRaising_minus_dualDegeneracy_eq_zero G hf
  have hΔ : oldspaceDiscriminant G f = 0 := by
    have hadj := ribetGramAdjugate_dualDegeneracy_twoDegeneracy G f f
    have hz : dualDegeneracy G (G.twoDegeneracy (f, f)) = 0 := hgram
    rw [hz, map_zero] at hadj
    exact (Prod.mk.inj hadj.symm).1
  refine ⟨hΔ, hgram, ?_, ⟨⟨(f, f), rfl⟩, levelRaising_minus_mem_symmetric G hf⟩,
    levelRaising_minus_iwahoriUq_eq_neg G hf⟩
  rw [det_ribetScalarGramMatrix_factored, add_neg_cancel, mul_zero]

end CharacterGroupAndSteinbergBridge

/-! ## 5. Concrete Numerical Realizations and Four-Mode Sharpness Suite -/

section ConcreteRealizationsAndSharpness

/-- Concrete unramified congruence-subgroup and Nebentypus cover indices on `Γ₀(11)` at `p = 7`:
`[Γ₀(11) : Γ₀(77)] = 8`, `[Γ₀(77) : Γ₀(11) ⊓ Γ₁(7)] = 6`, `[Γ₀(11) : Γ₀(11) ⊓ Γ₁(7)] = 48`. -/
theorem level11_aux7_congruence_package :
    Nat.Coprime 11 7 ∧
      (CongruenceSubgroup.Gamma0 77).relIndex (CongruenceSubgroup.Gamma0 11) = 8 ∧
      (Gamma0Gamma1Aux 11 7).relIndex (CongruenceSubgroup.Gamma0 77) = 6 ∧
      (Gamma0Gamma1Aux 11 7).relIndex (CongruenceSubgroup.Gamma0 11) = 48 ∧
      (degInl 11 7).range ≠ (degInr 11 7).range := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcop : Nat.Coprime 11 7 := by decide
  have hpkg := gamma0_unramified_index_and_diamond_cover hcop
  exact ⟨hcop, hpkg.2.1, hpkg.2.2.2.1, hpkg.2.2.2.2, hpkg.2.2.1⟩

/-- **Producer 1A (`level11Gamma077Amalgam`)**: concrete `ShimuraIharaAmalgam` on `Γ₀(77) →* Γ₀(11)`
(`gamma0DegHom 11 7`) over `EisensteinCuspRing 5` with `level11HeckeSystem`. -/
def level11Gamma077Amalgam :
    ShimuraIharaAmalgam (EisensteinCuspRing 5) Level11Prime (gamma0DegHom 11 7)
      (TrivialMod Level11Boundary5) :=
  ShimuraIharaAmalgam.ofTrivialMod level11HeckeSystem (gamma0DegHom 11 7)
    (isEisensteinAnnihilated_firstCohomology_trivialMod
      isEisensteinAnnihilated_level11Boundary5).isLocallyEisensteinNilpotent
/-- Concrete `ℓ = 3` non-Eisenstein Shimura--Ihara injectivity for `level11Gamma077Amalgam`. -/
theorem level11Gamma077Amalgam_injective_at_3 :
    IsNonEisensteinMaximal level11Gamma077Amalgam.hecke level11CuspMaximal3 ∧
      Function.Injective (LocalizedModule.map level11CuspMaximal3.primeCompl
        level11Gamma077Amalgam.twoDegeneracy) ∧
      Function.Injective (maximalTorsionLinearMap level11CuspMaximal3
        level11Gamma077Amalgam.twoDegeneracy) :=
  ⟨isNonEisensteinMaximal_level11CuspMaximal3,
    (shimura_ihara_localized_injective level11Gamma077Amalgam level11CuspMaximal3
      isNonEisensteinMaximal_level11CuspMaximal3).2,
    (shimura_ihara_maximalTorsion_injective level11Gamma077Amalgam
      isNonEisensteinMaximal_level11CuspMaximal3).1⟩

private theorem three_zsmul_quot_cusp3 (y : EisensteinCuspRing 5 ⧸ level11CuspMaximal3) :
    (3 : ℤ) • y = 0 := by
  refine Submodule.Quotient.induction_on level11CuspMaximal3 y fun r ↦ ?_
  have hcast : ((3 : ℤ) • r : EisensteinCuspRing 5) = (3 : EisensteinCuspRing 5) * r :=
    Subtype.ext (Prod.ext rfl rfl)
  change Ideal.Quotient.mk level11CuspMaximal3 ((3 : ℤ) • r) = 0
  rw [hcast, Ideal.Quotient.eq_zero_iff_mem]
  change level11CuspMod3Hom ((3 : EisensteinCuspRing 5) * r) = 0
  rw [map_mul]
  have h3 : level11CuspMod3Hom 3 = 0 := by decide
  rw [h3, zero_mul]
private theorem five_zsmul_level11Boundary5 (x : Level11Boundary5) : (5 : ℤ) • x = 0 := by
  refine Submodule.Quotient.induction_on level11EisensteinMaximal5 x fun r ↦ ?_
  have hcast : ((5 : ℤ) • r : EisensteinCuspRing 5) = (5 : EisensteinCuspRing 5) * r :=
    Subtype.ext (Prod.ext rfl rfl)
  change Ideal.Quotient.mk level11EisensteinMaximal5 ((5 : ℤ) • r) = 0
  rw [hcast, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right r _ ((mem_level11EisensteinMaximal5_iff 5).mpr ⟨dvd_rfl, dvd_rfl⟩)

/-- Explicit two-degeneracy group homomorphisms `Multiplicative (ℤ × ℤ) →* Multiplicative ℤ`
sending `(a, b)` to `a + 5b` (`b = false`) and `a` (`b = true`). -/
def level11MixedDegHom : (b : Bool) → Multiplicative (ℤ × ℤ) →* Multiplicative ℤ
  | false =>
    { toFun := fun x ↦
        Multiplicative.ofAdd ((Multiplicative.toAdd x).1 + 5 * (Multiplicative.toAdd x).2)
      map_one' := rfl
      map_mul' := fun x y ↦ congrArg Multiplicative.ofAdd (by
        simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add]
        ring) }
  | true => ⟨⟨fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x).1, rfl⟩, fun _ _ ↦ rfl⟩

/-- Eisenstein annihilation of `H¹(Δ, TrivialMod (Level11Boundary5 × (EisensteinCuspRing 5 ⧸
level11CuspMaximal3)))` along `level11MixedDegHom`. -/
theorem isEisensteinAnnihilated_level11MixedAmalgamH1 :
    IsEisensteinAnnihilated level11HeckeSystem
      (FirstCohomology (EisensteinCuspRing 5) (Monoid.PushoutI level11MixedDegHom)
        (TrivialMod (Level11Boundary5 × (EisensteinCuspRing 5 ⧸ level11CuspMaximal3)))) := by
  intro q c
  rcases mkH1_surjective (EisensteinCuspRing 5) (Monoid.PushoutI level11MixedDegHom)
    (TrivialMod (Level11Boundary5 × (EisensteinCuspRing 5 ⧸ level11CuspMaximal3))) c with ⟨Z, rfl⟩
  rw [← map_smul]
  suffices hZ : level11HeckeSystem.eisensteinElt q • Z = 0 by rw [hZ, map_zero]
  have heq_legs : ∀ g : Multiplicative ℤ,
      Z (Monoid.PushoutI.of (φ := level11MixedDegHom) false g) =
        Z (Monoid.PushoutI.of (φ := level11MixedDegHom) true g) := fun g ↦ by
    let h : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (Multiplicative.toAdd g, 0)
    have hf : level11MixedDegHom false h = g := by
      change Multiplicative.ofAdd (Multiplicative.toAdd g + 5 * 0) = g
      rw [mul_zero, add_zero, ofAdd_toAdd]
    have ht : level11MixedDegHom true h = g := ofAdd_toAdd g
    have h1 := congrArg Z (Monoid.PushoutI.of_apply_eq_base level11MixedDegHom false h)
    have h2 := congrArg Z (Monoid.PushoutI.of_apply_eq_base level11MixedDegHom true h)
    rw [hf] at h1
    rw [ht] at h2
    exact h1.trans h2.symm
  let zf := resCocycle (EisensteinCuspRing 5)
    (Monoid.PushoutI.of (φ := level11MixedDegHom) false) (fun _ _ ↦ rfl) Z
  have h5_zero : (5 : ℤ) • (zf (Multiplicative.ofAdd 1)).val.2 = 0 := by
    let h0 : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1)
    have hrel : zf (Multiplicative.ofAdd 5) = Z (Monoid.PushoutI.of true 1) :=
      (congrArg Z (Monoid.PushoutI.of_apply_eq_base level11MixedDegHom false h0)).trans
        (congrArg Z (Monoid.PushoutI.of_apply_eq_base level11MixedDegHom true h0)).symm
    have htr1 : Z (Monoid.PushoutI.of (φ := level11MixedDegHom) true 1) = 0 := by
      rw [map_one]
      exact Z.map_one
    have hval5 := crossedCocycle_mulInt_eq_zsmul zf (Multiplicative.ofAdd 5)
    rw [hrel, htr1] at hval5
    exact (Prod.mk.inj hval5.symm).2
  have hcusp_zero : ∀ g : Multiplicative ℤ, (zf g).val.2 = 0 := fun g ↦ by
    let y := (zf (Multiplicative.ofAdd 1)).val.2
    have hy0 : y = 0 := by
      have hlin : y = (2 : ℤ) • ((3 : ℤ) • y) - (5 : ℤ) • y := by abel
      rw [hlin, three_zsmul_quot_cusp3 y, h5_zero, smul_zero, sub_self]
    have hg := congrArg Prod.snd (crossedCocycle_mulInt_eq_zsmul zf g)
    change (zf g).val.2 = Multiplicative.toAdd g • y at hg
    rw [hg, hy0, smul_zero]
  have hkill_zf : ∀ g : Multiplicative ℤ, level11HeckeSystem.eisensteinElt q • (zf g).val = 0 :=
    fun g ↦ Prod.ext (isEisensteinAnnihilated_level11Boundary5 q (zf g).val.1) (by
      change level11HeckeSystem.eisensteinElt q • (zf g).val.2 = 0
      rw [hcusp_zero g, smul_zero])
  apply crossedCocycle_pushoutI_ext level11MixedDegHom (fun g ↦ TrivialMod.ext (hkill_zf g))
  intro g
  rw [CrossedCocycle.smul_apply, ← heq_legs g]
  exact TrivialMod.ext (hkill_zf g)

/-- **Producer 1B (`level11MixedCuspAmalgam`)**: concrete `ShimuraIharaAmalgam` over
`level11HeckeSystem` with nontrivial global kernel and nontrivial `ℓ = 3` torsion doubling. -/
def level11MixedCuspAmalgam :
    ShimuraIharaAmalgam (EisensteinCuspRing 5) Level11Prime level11MixedDegHom
      (TrivialMod (Level11Boundary5 × (EisensteinCuspRing 5 ⧸ level11CuspMaximal3))) :=
  ShimuraIharaAmalgam.ofTrivialMod level11HeckeSystem level11MixedDegHom
    isEisensteinAnnihilated_level11MixedAmalgamH1.isLocallyEisensteinNilpotent

/-- On `level11MixedCuspAmalgam`, `H¹(G₁, M)[𝔪₃]` is nontrivial and embeds injectively via
`torsionProdMap level11CuspMaximal3`, whereas global `twoDegeneracy` and its `𝔪₅`-torsion
restriction are both NOT injective. -/
theorem level11MixedCuspAmalgam_mod3_injective_vs_mod5_not_injective :
    Nontrivial (maximalTorsion level11CuspMaximal3
      (FirstCohomology (EisensteinCuspRing 5) (Multiplicative ℤ)
        (TrivialMod (Level11Boundary5 × (EisensteinCuspRing 5 ⧸ level11CuspMaximal3))))) ∧
      Function.Injective (level11MixedCuspAmalgam.torsionProdMap level11CuspMaximal3) ∧
      ¬ Function.Injective level11MixedCuspAmalgam.twoDegeneracy ∧
      ¬ Function.Injective
        (maximalTorsionLinearMap level11EisensteinMaximal5
          level11MixedCuspAmalgam.twoDegeneracy) := by
  have h1_mod3 : (1 : EisensteinCuspRing 5 ⧸ level11CuspMaximal3) ≠ 0 := fun h10 ↦
    isMaximal_level11CuspMaximal3.ne_top (Ideal.eq_top_of_isUnit_mem level11CuspMaximal3
      (Ideal.Quotient.eq_zero_iff_mem.mp h10) isUnit_one)
  have h1_mod5 : (1 : Level11Boundary5) ≠ 0 := fun h10 ↦
    isMaximal_level11EisensteinMaximal5.ne_top (Ideal.eq_top_of_isUnit_mem
      level11EisensteinMaximal5 (Ideal.Quotient.eq_zero_iff_mem.mp h10) isUnit_one)
  let e1 := firstCohomologyMulIntEquiv (EisensteinCuspRing 5)
    (Level11Boundary5 × (EisensteinCuspRing 5 ⧸ level11CuspMaximal3))
  let c3 := e1.symm (0, 1)
  have hc3_ne : c3 ≠ 0 := fun h0 ↦ h1_mod3 (by
    have hv := congrArg (fun x ↦ (e1 x).2) h0
    rwa [e1.apply_symm_apply, map_zero] at hv)
  have hc3_tor : c3 ∈ maximalTorsion level11CuspMaximal3 _ := fun t ht ↦ by
    have ht0 : t • ((0 : Level11Boundary5), (1 : EisensteinCuspRing 5 ⧸ level11CuspMaximal3)) = 0 :=
      Prod.ext (smul_zero t) (by
        change Ideal.Quotient.mk level11CuspMaximal3 t * 1 = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact ht)
    change t • e1.symm (0, 1) = 0
    rw [← map_smul, ht0, map_zero]
  let p5 : Level11Boundary5 × (EisensteinCuspRing 5 ⧸ level11CuspMaximal3) := (1, 0)
  let c5 := e1.symm p5
  have hc5_ne : c5 ≠ 0 := fun h0 ↦ h1_mod5 (by
    have hv := congrArg (fun x ↦ (e1 x).1) h0
    rwa [e1.apply_symm_apply, map_zero] at hv)
  have hpair_ker : level11MixedCuspAmalgam.twoDegeneracy (c5, -c5) = 0 := by
    change resH1 (EisensteinCuspRing 5) (level11MixedDegHom false) (fun _ _ ↦ rfl)
        (mkH1 (freeIntCocycle _ _ p5)) +
      resH1 (EisensteinCuspRing 5) (level11MixedDegHom true) (fun _ _ ↦ rfl)
        (-mkH1 (freeIntCocycle _ _ p5)) = 0
    rw [map_neg, resH1_mkH1, resH1_mkH1, ← sub_eq_add_neg, ← map_sub]
    suffices hcoc : resCocycle (EisensteinCuspRing 5) (level11MixedDegHom false)
        (fun _ _ ↦ rfl) (freeIntCocycle _ _ p5) -
        resCocycle (EisensteinCuspRing 5) (level11MixedDegHom true)
        (fun _ _ ↦ rfl) (freeIntCocycle _ _ p5) = 0 by rw [hcoc, map_zero]
    apply CrossedCocycle.ext
    intro g
    rw [CrossedCocycle.sub_apply, resCocycle_apply, resCocycle_apply, CrossedCocycle.zero_apply]
    apply TrivialMod.ext
    change ((Multiplicative.toAdd g).1 + 5 * (Multiplicative.toAdd g).2) • p5 -
      (Multiplicative.toAdd g).1 • p5 = 0
    rw [add_zsmul, add_sub_cancel_left, mul_comm (5 : ℤ), mul_zsmul]
    have h50 : (5 : ℤ) • p5 = 0 := Prod.ext (five_zsmul_level11Boundary5 1) (smul_zero (5 : ℤ))
    rw [h50, smul_zero]
  have hnot_tor5 : ¬ Function.Injective
      (maximalTorsionLinearMap level11EisensteinMaximal5 level11MixedCuspAmalgam.twoDegeneracy) :=
    fun hinj ↦ by
      have hp_mem : (c5, -c5) ∈ maximalTorsion level11EisensteinMaximal5 _ := fun t ht ↦ by
        have ht5 : t • c5 = 0 := by
          have ht0 : t • p5 = 0 := Prod.ext (by
            change Ideal.Quotient.mk level11EisensteinMaximal5 t * 1 = 0
            rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
            exact ht) (smul_zero t)
          change t • e1.symm p5 = 0
          rw [← map_smul, ht0, map_zero]
        refine Prod.ext ht5 ?_
        change t • (-c5) = 0
        rw [smul_neg, ht5, neg_zero]
      have hmap : maximalTorsionLinearMap level11EisensteinMaximal5
          level11MixedCuspAmalgam.twoDegeneracy ⟨(c5, -c5), hp_mem⟩ = 0 := Subtype.ext hpair_ker
      exact hc5_ne (congrArg (fun u ↦ u.1.1) (hinj (hmap.trans (map_zero _).symm)))
  exact ⟨⟨⟨c3, hc3_tor⟩, 0, fun h ↦ hc3_ne (congrArg Subtype.val h)⟩,
    (shimura_ihara_maximalTorsion_injective level11MixedCuspAmalgam
      isNonEisensteinMaximal_level11CuspMaximal3).2,
    fun hinj ↦ hc5_ne (congrArg Prod.fst (hinj (hpair_ker.trans (map_zero _).symm))), hnot_tor5⟩

/-- Canonical `R`-linear equivalence `H¹(Multiplicative ℤ, TrivialMod M) ≃ₗ[R]
H¹(Monoid.PushoutI diagIntPushoutHom, TrivialMod M)`. -/
noncomputable def firstCohomologyDiagIntEquiv (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] :
    FirstCohomology R (Multiplicative ℤ) (TrivialMod M) ≃ₗ[R]
      FirstCohomology R (Monoid.PushoutI diagIntPushoutHom) (TrivialMod M) where
  toFun := resH1 R diagIntAmalgamMulEquiv.toMonoidHom (fun _ _ ↦ rfl)
  invFun := resH1 R diagIntAmalgamMulEquiv.symm.toMonoidHom (fun _ _ ↦ rfl)
  left_inv c := by
    rcases mkH1_surjective R (Multiplicative ℤ) (TrivialMod M) c with ⟨z, rfl⟩
    rw [resH1_mkH1, resH1_mkH1]
    exact congrArg mkH1 (CrossedCocycle.ext fun g ↦
      congrArg z (diagIntAmalgamMulEquiv.apply_symm_apply g))
  right_inv c := by
    rcases mkH1_surjective R (Monoid.PushoutI diagIntPushoutHom) (TrivialMod M) c with ⟨z, rfl⟩
    rw [resH1_mkH1, resH1_mkH1]
    exact congrArg mkH1 (CrossedCocycle.ext fun x ↦
      congrArg z (diagIntAmalgamMulEquiv.symm_apply_apply x))
  map_add' := map_add _
  map_smul' := map_smul _

/-- **Producer 1C (`polyJordan2Amalgam`)**: concrete `ShimuraIharaAmalgam` over `Polynomial ℤ` with
`polyUniversalHeckeSystem 2` and rank-`2` Jordan-block coefficients `PolyEisensteinJordan2`. -/
noncomputable def polyJordan2Amalgam :
    ShimuraIharaAmalgam (Polynomial ℤ) PUnit diagIntPushoutHom
      (TrivialMod PolyEisensteinJordan2) :=
  ShimuraIharaAmalgam.ofTrivialMod (polyUniversalHeckeSystem 2) diagIntPushoutHom
    ((isLocallyEisensteinNilpotent_firstCohomology_mulInt
      isLocallyEisensteinNilpotent_polyEisensteinJordan2).of_linearEquiv
      (firstCohomologyDiagIntEquiv (Polynomial ℤ) PolyEisensteinJordan2))
/-- `polyJordan2Amalgam` has locally Eisenstein-nilpotent kernel even though `PolyEisensteinJordan2`
is NOT Eisenstein-annihilated. -/
theorem polyJordan2Amalgam_ker_nilpotent_not_annihilated :
    IsLocallyEisensteinNilpotent polyJordan2Amalgam.hecke
      (LinearMap.ker polyJordan2Amalgam.twoDegeneracy) ∧
      ¬ IsEisensteinAnnihilated polyJordan2Amalgam.hecke PolyEisensteinJordan2 :=
  ⟨polyJordan2Amalgam.isLocallyEisensteinNilpotent_ker,
    not_isEisensteinAnnihilated_polyEisensteinJordan2⟩

/-- Explicit nonzero cuspidal character `f₀₁ = ![1, -1, 0, 0]` on `tetrahedralShimuraGraph`. -/
def tetrahedralZeroSumBasis01 (R : Type*) [CommRing R] : Fin 4 → R := ![1, -1, 0, 0]
/-- `tetrahedralZeroSumBasis01 R` lies in `degreeZeroSubmodule (Fin 4) R`. -/
theorem tetrahedralZeroSumBasis01_mem_degreeZero (R : Type*) [CommRing R] :
    tetrahedralZeroSumBasis01 R ∈ degreeZeroSubmodule (Fin 4) R := by
  rw [mem_degreeZeroSubmodule_iff, Fin.sum_univ_four]
  dsimp [tetrahedralZeroSumBasis01]
  ring

/-- On `tetrahedralShimuraGraph` (`K₄`, `p = 2`), `cuspidalOldspaceDiscriminant = 8 • id`. -/
theorem cuspidalOldspaceDiscriminant_tetrahedral_eq_eight {R : Type*} [CommRing R]
    (f : degreeZeroSubmodule (Fin 4) R) :
    cuspidalOldspaceDiscriminant tetrahedralShimuraGraph R f = (8 : R) • f := by
  have hT1 : vertexHecke tetrahedralShimuraGraph f.1 = -f.1 :=
    vertexHecke_completeShimuraGraph_eq_neg_of_sum_zero 2 f.2
  have hT2 : vertexHecke tetrahedralShimuraGraph (vertexHecke tetrahedralShimuraGraph f.1) = f.1 :=
    by rw [hT1, map_neg, hT1, neg_neg]
  apply Subtype.ext
  ext u
  change (((2 + 1 : ℕ) : R) ^ 2) * f.1 u -
    vertexHecke tetrahedralShimuraGraph (vertexHecke tetrahedralShimuraGraph f.1) u = 8 * f.1 u
  rw [hT2]
  push_cast
  ring

/-- **Concrete `K₄` Toric Character-Group Splitting over `ZMod 5`**: `8 ≡ 3 ∈ (ZMod 5)ˣ` yields
cuspidal two-degeneracy injectivity and `range ⊕ ker` splitting on `tetrahedralShimuraGraph`. -/
theorem tetrahedral_cuspidal_ihara_splitting_zmod5 :
    Nontrivial (degreeZeroSubmodule (Fin 4) (ZMod 5)) ∧
      Function.Bijective (cuspidalOldspaceDiscriminant tetrahedralShimuraGraph (ZMod 5)) ∧
      Function.Injective (cuspidalTwoDegeneracy tetrahedralShimuraGraph (ZMod 5)) ∧
      IsCompl (LinearMap.range (cuspidalTwoDegeneracy tetrahedralShimuraGraph (ZMod 5)))
        (LinearMap.ker (cuspidalDualDegeneracy tetrahedralShimuraGraph (ZMod 5))) := by
  have hnt : Nontrivial (degreeZeroSubmodule (Fin 4) (ZMod 5)) :=
    ⟨⟨tetrahedralZeroSumBasis01 (ZMod 5), tetrahedralZeroSumBasis01_mem_degreeZero (ZMod 5)⟩, 0,
      fun h ↦ by
        have h0 : (1 : ZMod 5) = 0 := congrFun (congrArg Subtype.val h) 0
        revert h0
        decide⟩
  have hbij : Function.Bijective (cuspidalOldspaceDiscriminant tetrahedralShimuraGraph (ZMod 5)) :=
    ⟨fun x y hxy ↦ by
      rw [cuspidalOldspaceDiscriminant_tetrahedral_eq_eight,
        cuspidalOldspaceDiscriminant_tetrahedral_eq_eight] at hxy
      have hmul : (2 : ZMod 5) • ((8 : ZMod 5) • x) = (2 : ZMod 5) • ((8 : ZMod 5) • y) :=
        congrArg (fun z ↦ (2 : ZMod 5) • z) hxy
      rw [smul_smul, smul_smul] at hmul
      have h16 : (2 * 8 : ZMod 5) = 1 := by decide
      rwa [h16, one_smul, one_smul] at hmul,
     fun y ↦ ⟨(2 : ZMod 5) • y, by
      rw [cuspidalOldspaceDiscriminant_tetrahedral_eq_eight, smul_smul]
      have h16 : (8 * 2 : ZMod 5) = 1 := by decide
      rw [h16, one_smul]⟩⟩
  have hsplit := cuspidalTwoDegeneracy_injective_and_isCompl_of_bijective
    tetrahedralShimuraGraph hbij
  exact ⟨hnt, hbij, hsplit.1, hsplit.2⟩

/-- **Saturation Producer 1 (`ℓ = 3` on `K₄` over `ℤ`)**: `(3)`-saturation of `K₄` `2`-old space. -/
theorem isIdealSaturated_cuspidalOldspace_tetrahedral_three :
    IsIdealSaturated (Ideal.span {(3 : ℤ)})
      (LinearMap.range (cuspidalTwoDegeneracy tetrahedralShimuraGraph ℤ)) :=
  (isIdealSaturated_cuspidalOldspace_of_coprime_discriminant
    tetrahedralShimuraGraph (Ideal.span {(3 : ℤ)}) (u := 8) (b := -1) (m := 9)
    (Ideal.mem_span_singleton.mpr ⟨3, by ring⟩) (by ring)
    cuspidalOldspaceDiscriminant_tetrahedral_eq_eight).2
/-- **Saturation Producer 2 (`ℓ = 5` on `K₄` over `ℤ`)**: `(5)`-saturation of `K₄` `2`-old space. -/
theorem isIdealSaturated_cuspidalOldspace_tetrahedral_five :
    IsIdealSaturated (Ideal.span {(5 : ℤ)})
      (LinearMap.range (cuspidalTwoDegeneracy tetrahedralShimuraGraph ℤ)) :=
  (isIdealSaturated_cuspidalOldspace_of_coprime_discriminant
    tetrahedralShimuraGraph (Ideal.span {(5 : ℤ)}) (u := 8) (b := 2) (m := -15)
    (Ideal.mem_span_singleton.mpr ⟨-3, by ring⟩) (by ring)
    cuspidalOldspaceDiscriminant_tetrahedral_eq_eight).2

/-- Parity cuspidal character `f_par = (1, 1, -1, -1)` on `K₄` over `ℤ`. -/
def tetrahedralParityCuspidal : degreeZeroSubmodule (Fin 4) ℤ :=
  ⟨fun u ↦ if u.val < 2 then 1 else -1, by
    rw [mem_degreeZeroSubmodule_iff, Fin.sum_univ_four]
    decide⟩
/-- Half-difference integral edge cochain `ψ_half = α((1, 1, 0, 0), -(1, 1, 0, 0))` on `K₄`. -/
def tetrahedralHalfEdgeCochain : degreeZeroSubmodule (CompleteGraphEdge 2) ℤ :=
  ⟨tetrahedralShimuraGraph.twoDegeneracy
      ((fun u : Fin 4 ↦ if u.val < 2 then 1 else 0),
        -(fun u : Fin 4 ↦ if u.val < 2 then 1 else 0)),
    twoDegeneracy_neg_mem_degreeZero tetrahedralShimuraGraph _⟩

/-- **Sharpness of Saturation at Level-Raising Prime `2 ∣ Δ₂ = 8` on `K₄`**: `LinearMap.range
(cuspidalTwoDegeneracy tetrahedralShimuraGraph ℤ)` is NOT `(2)`-saturated. -/
theorem not_isIdealSaturated_cuspidalOldspace_tetrahedral_two :
    ¬ IsIdealSaturated (Ideal.span {(2 : ℤ)})
      (LinearMap.range (cuspidalTwoDegeneracy tetrahedralShimuraGraph ℤ)) := by
  intro hsat
  let y := cuspidalTwoDegeneracy tetrahedralShimuraGraph ℤ
    (tetrahedralParityCuspidal, -tetrahedralParityCuspidal)
  have hite : ∀ u : Fin 4,
      (if u.val < 2 then (1 : ℤ) else -1) = 2 * (if u.val < 2 then 1 else 0) - 1 := fun u ↦ by
    by_cases h : u.val < 2
    · simp only [h, ↓reduceIte]
      ring
    · simp only [h, ↓reduceIte]
      ring
  have hy_eq : y = (2 : ℤ) • tetrahedralHalfEdgeCochain := by
    apply Subtype.ext
    ext e
    change (if (tetrahedralShimuraGraph.src e).val < 2 then (1 : ℤ) else -1) +
        -(if (tetrahedralShimuraGraph.tgt e).val < 2 then (1 : ℤ) else -1) =
      2 * ((if (tetrahedralShimuraGraph.src e).val < 2 then (1 : ℤ) else 0) +
        -(if (tetrahedralShimuraGraph.tgt e).val < 2 then (1 : ℤ) else 0))
    rw [hite, hite]
    ring
  have hy_top : y ∈ Ideal.span {(2 : ℤ)} • (⊤ : Submodule ℤ _) := by
    rw [hy_eq]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (2 : ℤ)) trivial
  have hy_smul := hsat ⟨hy_top, ⟨(tetrahedralParityCuspidal, -tetrahedralParityCuspidal), rfl⟩⟩
  have hex_x : ∃ x : degreeZeroSubmodule (Fin 4) ℤ × degreeZeroSubmodule (Fin 4) ℤ,
      y = (2 : ℤ) • cuspidalTwoDegeneracy tetrahedralShimuraGraph ℤ x :=
    Submodule.smul_induction_on hy_smul
      (fun r hr _ ⟨x, hx⟩ ↦ let ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hr
        ⟨k • x, by rw [← hx, hk, map_smul, mul_smul]⟩)
      (fun _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, by rw [h₁, h₂, map_add, smul_add]⟩)
  rcases hex_x with ⟨x, hx⟩
  have hadj1 := congrArg Prod.fst (congrArg (fun z ↦ cuspidalRibetGramAdjugate
    tetrahedralShimuraGraph ℤ (cuspidalDualDegeneracy tetrahedralShimuraGraph ℤ z)) hx)
  rw [map_smul, map_smul, cuspidalRibetGramAdjugate_dual_twoDegeneracy,
    cuspidalRibetGramAdjugate_dual_twoDegeneracy] at hadj1
  change cuspidalOldspaceDiscriminant tetrahedralShimuraGraph ℤ tetrahedralParityCuspidal =
    (2 : ℤ) • cuspidalOldspaceDiscriminant tetrahedralShimuraGraph ℤ x.1 at hadj1
  rw [cuspidalOldspaceDiscriminant_tetrahedral_eq_eight,
    cuspidalOldspaceDiscriminant_tetrahedral_eq_eight, smul_smul] at hadj1
  have h0 : (8 : ℤ) • (tetrahedralParityCuspidal.1 0) = ((2 * 8 : ℤ)) • (x.1.1 0) :=
    congrFun (congrArg Subtype.val hadj1) 0
  have hp0 : tetrahedralParityCuspidal.1 0 = 1 := rfl
  simp only [hp0, smul_eq_mul] at h0
  omega
/-- Nonzero mod-`4` Steinberg level-raising intersection cocycle `ψ₄ = α(f₀₁, -f₀₁)` on `K₄`. -/
def tetrahedralMod4SteinbergWitness : CompleteGraphEdge 2 → ZMod 4 :=
  tetrahedralShimuraGraph.twoDegeneracy
    (tetrahedralZeroSumBasis01 (ZMod 4), -tetrahedralZeroSumBasis01 (ZMod 4))
/-- **Concrete `K₄` Mod-`4` Steinberg Level-Raising Realization**: over `ZMod 4`, `-1 = 3 = 2 + 1`
lifts `f₀₁` to nonzero `ψ₄ ∈ range(twoDegeneracy) ⊓ steinbergHarmonicSubmodule` (`U₂ ψ₄ = ψ₄`). -/
theorem tetrahedralMod4Steinberg_bridge_realization :
    tetrahedralMod4SteinbergWitness ≠ 0 ∧
      ribetGramOperator tetrahedralShimuraGraph
        (tetrahedralZeroSumBasis01 (ZMod 4), -tetrahedralZeroSumBasis01 (ZMod 4)) = 0 ∧
      tetrahedralMod4SteinbergWitness ∈
        LinearMap.range (RegularShimuraGraph.twoDegeneracy (R := ZMod 4) tetrahedralShimuraGraph) ⊓
          steinbergHarmonicSubmodule tetrahedralShimuraGraph (ZMod 4) ∧
      iwahoriUq tetrahedralShimuraGraph tetrahedralMod4SteinbergWitness =
        tetrahedralMod4SteinbergWitness := by
  have hf_neg : vertexHecke tetrahedralShimuraGraph (tetrahedralZeroSumBasis01 (ZMod 4)) =
      -tetrahedralZeroSumBasis01 (ZMod 4) :=
    vertexHecke_completeShimuraGraph_eq_neg_of_sum_zero 2
      (tetrahedralZeroSumBasis01_mem_degreeZero (ZMod 4))
  have hf_lr : vertexHecke tetrahedralShimuraGraph (tetrahedralZeroSumBasis01 (ZMod 4)) =
      ((2 + 1 : ℕ) : ZMod 4) • tetrahedralZeroSumBasis01 (ZMod 4) := by
    rw [hf_neg]
    ext u
    have h3 : (-1 : ZMod 4) = ((2 + 1 : ℕ) : ZMod 4) := by decide
    change -tetrahedralZeroSumBasis01 (ZMod 4) u =
      ((2 + 1 : ℕ) : ZMod 4) * tetrahedralZeroSumBasis01 (ZMod 4) u
    rw [← h3, neg_one_mul]
  have hbr := levelRaising_steinberg_gram_bridge_plus tetrahedralShimuraGraph hf_lr
  refine ⟨?_, hbr.2.1, hbr.2.2.2.1, hbr.2.2.2.2⟩
  intro hzero
  have hev : tetrahedralMod4SteinbergWitness ⟨(0, 1), by decide⟩ = 0 := congrFun hzero _
  revert hev
  decide
/-- **Sharpness Mode (a) — Failure at Mazur's `ℓ = 5` Eisenstein Prime on `Γ₀(11)`**: at
`level11EisensteinMaximal5`, both `level11SharpnessMap` and `level11MixedCuspAmalgam.twoDegeneracy`
fail to be injective on `𝔪₅`-torsion. -/
theorem sharpness_mode_a_mazur_eisenstein_5 :
    IsEisensteinIdeal level11HeckeSystem level11EisensteinMaximal5 ∧
      ¬ Function.Injective (maximalTorsionMap level11EisensteinMaximal5 level11SharpnessMap) ∧
      ¬ Function.Injective
        (LocalizedModule.map level11EisensteinMaximal5.primeCompl level11SharpnessMap) ∧
      ¬ Function.Injective
        (maximalTorsionLinearMap level11EisensteinMaximal5
          level11MixedCuspAmalgam.twoDegeneracy) :=
  ⟨isEisensteinIdeal_level11EisensteinMaximal5,
    not_injective_maximalTorsion_level11SharpnessMap,
    not_injective_localizedModule_level11SharpnessMap,
    level11MixedCuspAmalgam_mod3_injective_vs_mod5_not_injective.2.2.2⟩
/-- **Sharpness Mode (b) — Failure on Unconstrained Free Amalgam `ℤ * ℤ`**: without Eisenstein
annihilation of `H¹(Δ, M)`, `H¹(ℤ * ℤ, ZMod p)` is nontrivial and `twoDegeneracySum` is not
injective for every prime `p`. -/
theorem sharpness_mode_b_free_amalgam (p : ℕ) [Fact p.Prime] :
    Nontrivial (FirstCohomology (ZMod p) FreeTwoAmalgam (TrivialMod (ZMod p))) ∧
      ¬ Function.Injective (twoDegeneracySum (ZMod p) freeTwoPushoutHom
        (M := TrivialMod (ZMod p)) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)) :=
  not_injective_twoDegeneracySum_freeTwoZMod p
/-- **Sharpness Mode (c) — Failure when `M^{G₀} ≠ M^{G₁} ⊔ M^{G₂}`**: on dihedral `SignInt`,
`M^{G₁} ⊔ M^{G₂} ≠ M^{G₀}` and `dihedralConnectingClass ≠ 0` lies in `ker(amalgamResPair)`. -/
theorem sharpness_mode_c_dihedral_invariants :
    invariantSubmodule ℤ (Multiplicative (ZMod 2)) SignInt ⊔
        invariantSubmodule ℤ (Multiplicative (ZMod 2)) SignInt ≠
      invariantSubmodule ℤ Unit SignInt ∧
      dihedralConnectingClass ≠ 0 ∧
      dihedralConnectingClass ∈
        LinearMap.ker (amalgamResPair ℤ dihedralPushoutHom dihedral_smul_of_signInt) ∧
      ¬ Function.Injective (amalgamResPair ℤ dihedralPushoutHom dihedral_smul_of_signInt) :=
  ⟨sup_invariantSubmodule_ne_base_dihedral_signInt,
    dihedralConnectingClass_ne_zero_and_mem_ker_amalgamResPair.1,
    dihedralConnectingClass_ne_zero_and_mem_ker_amalgamResPair.2.1,
    dihedralConnectingClass_ne_zero_and_mem_ker_amalgamResPair.2.2⟩
/-- **Sharpness Mode (d) — Bipartite Sign Kernel on `Θ₂` Mod `5` and Ramified Congruence Index**:
on bipartite `thetaShimuraGraph 2` over `ZMod 5`, `cuspidalTwoDegeneracy` is NOT injective, while
for every prime `p`, `[Γ₀(p) : Γ₀(p²)] = p ≠ p + 1`. -/
theorem sharpness_mode_d_bipartite_and_ramified (p : ℕ) [Fact p.Prime] :
    thetaSignFn (ZMod 5) ∈ degreeZeroSubmodule Bool (ZMod 5) ∧
      ¬ Function.Injective (cuspidalTwoDegeneracy (thetaShimuraGraph 2) (ZMod 5)) ∧
      bipartiteSignKernelPair (ZMod 5) ≠ 0 ∧
      (thetaShimuraGraph 2).twoDegeneracy (bipartiteSignKernelPair (ZMod 5)) = 0 ∧
      (CongruenceSubgroup.Gamma0 (p ^ 2)).relIndex (CongruenceSubgroup.Gamma0 p) = p ∧
      (CongruenceSubgroup.Gamma0 (p ^ 2)).relIndex (CongruenceSubgroup.Gamma0 p) ≠ p + 1 := by
  have hsign_mem : thetaSignFn (ZMod 5) ∈ degreeZeroSubmodule Bool (ZMod 5) := by
    rw [mem_degreeZeroSubmodule_iff, Fintype.sum_bool, thetaSignFn_true, thetaSignFn_false,
      neg_add_cancel]
  have hbip := bipartite_vs_nonbipartite_kernel_sharpness_zmod5
  have hnot_cusp : ¬ Function.Injective
      (cuspidalTwoDegeneracy (thetaShimuraGraph 2) (ZMod 5)) := fun hinj ↦ by
    let s : degreeZeroSubmodule Bool (ZMod 5) := ⟨thetaSignFn (ZMod 5), hsign_mem⟩
    have hmap : cuspidalTwoDegeneracy (thetaShimuraGraph 2) (ZMod 5) (s, s) = 0 :=
      Subtype.ext (LinearMap.mem_ker.1
        ((mem_ker_twoDegeneracy_theta_iff 2 (thetaSignFn (ZMod 5)) (thetaSignFn (ZMod 5))).2
          (by
            rw [thetaSignFn_false, thetaSignFn_true, neg_neg]
            exact ⟨rfl, rfl⟩)))
    have h10 : (1 : ZMod 5) = 0 :=
      congrFun (congrArg (fun u ↦ u.1.1) (hinj (hmap.trans (map_zero _).symm))) false
    revert h10
    decide
  exact ⟨hsign_mem, hnot_cusp, hbip.2.1, hbip.2.2.1,
    relIndex_gamma0_sq_prime p, relIndex_gamma0_sq_prime_ne_succ p⟩

end ConcreteRealizationsAndSharpness

end NumberTheory.GaloisRepresentations.ShimuraIharaLemma
