module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.Algebra.Group.ConjFinite
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.RepresentationTheory.Semisimple

/-!
# Chebotarev Frobenius Rigidity for Finite-Image Galois Representations

Let `L / K` be a finite Galois extension of number fields and `S : Set (HeightOneSpectrum (𝓞 K))`
be any finite set of excluded prime ideals of `𝓞 K`. Following J.-P. Serre (1968), Ch. I, §2,
J. Neukirch (1999), Ch. VII, §13, and S. W. Shin (2011), §6.3, we combine the Chebotarev density
theorem with Newton's power-trace recurrence, Brauer–Nesbitt, and Maschke's theorem:

1. **Chebotarev prime supply outside finite `S`**: `frobeniusPrimeSet K L C \ S` is infinite,
   nonempty, and has Dirichlet density `#C / #Gal(L/K) ≥ 1 / #Gal(L/K) > 0`.
2. **Class-function and conjugacy-invariant polynomial determination**: maps on
   `ConjClasses (L ≃ₐ[K] L)` and `IsConjInvariant` maps on `L ≃ₐ[K] L` are determined outside `S`.
3. **Brauer–Nesbitt, Newton `charpoly`, and Maschke rigidity**: over `[Field E] [CharZero E]`,
   matching `conjClassTrace` outside finite `S` forces `ρ₁.character = ρ₂.character`, equal
   `Module.finrank`, unconditional `(ρ₁ σ).charpoly = (ρ₂ σ).charpoly` on all of `L ≃ₐ[K] L`
   (including inertia), and `Nonempty (ρ₁.Equiv ρ₂)`.
4. **Concrete `0`-axiom ground producers and sharpness**: `ℚ / ℚ` witnesses on `Fin n → ℚ`,
   omitted-fiber sharpness on `Multiplicative (ZMod 2)` and `Equiv.Perm (Fin 3)`, and an
   infinite-group unipotent shear on `Multiplicative ℤ`.

## Main declarations

- `ChebotarevFrobeniusRigidity.chebotarevDensityWeight`,
  `ChebotarevFrobeniusRigidity.puncturedFrobeniusPrimeSet`,
  `ChebotarevFrobeniusRigidity.infinite_frobeniusPrimeSet_diff`,
  `ChebotarevFrobeniusRigidity.nonempty_frobeniusPrimeSet_diff`,
  `ChebotarevFrobeniusRigidity.hasDirichletDensity_frobeniusPrimeSet_diff_iff`,
  `ChebotarevFrobeniusRigidity.hasDirichletDensity_frobeniusPrimeSet_diff`.
- `ChebotarevFrobeniusRigidity.IsConjInvariant`, `ChebotarevFrobeniusRigidity.descendConjClass`,
  `ChebotarevFrobeniusRigidity.conjClasses_funext_of_frobeniusPrimeSet_diff`,
  `ChebotarevFrobeniusRigidity.poly_eq_of_isConjInvariant_of_exists_isArithFrobAt_outside`.
- `ChebotarevFrobeniusRigidity.conjClassTrace`, `ChebotarevFrobeniusRigidity.conjClassCharpoly`,
  `ChebotarevFrobeniusRigidity.charpoly_eq_of_character_eq`,
  `ChebotarevFrobeniusRigidity.charpoly_eq_of_conjClassTrace_eq_outside`,
  `ChebotarevFrobeniusRigidity.nonempty_equiv_of_conjClassTrace_eq_outside_of_isSemisimple`,
  `ChebotarevFrobeniusRigidity.nonempty_equiv_of_conjClassTrace_eq_outside`,
  `ChebotarevFrobeniusRigidity.equiv_or_exists_positive_density_frobeniusTrace_ne`.
- `ChebotarevFrobeniusRigidity.ratGaloisTrivialRep`,
  `ChebotarevFrobeniusRigidity.ratGaloisSwappedRep`, `ChebotarevFrobeniusRigidity.zmod2SignRep`,
  `ChebotarevFrobeniusRigidity.permFin3SignRep`, `ChebotarevFrobeniusRigidity.intUnipotentShearRep`.

## Source correspondence

- Companion `ChebotarevRigidity.tex` (`\label{subsec:cfr-rigidity}`):
  `\label{thm:cfr-prime-supply-outside-bad}`, `\label{thm:cfr-class-function-rigidity}`,
  `\label{thm:cfr-newton-charpoly-rigidity}`, `\label{thm:cfr-brauer-nesbitt-maschke}`,
  `\label{thm:cfr-positive-density-dichotomy}`, `\label{prop:cfr-sharpness-counterexamples}`.
-/

@[expose] public section

open scoped NumberField Polynomial symmDiff
open IsDedekindDomain (HeightOneSpectrum)

namespace ChebotarevFrobeniusRigidity

/-! ### Section 1: Chebotarev Class Weights and Punctured Frobenius Prime Supply -/

section ClassWeightsAndSetCalculus

private lemma symmDiff_diff_self {α : Type*} (A S : Set α) : (A \ S) ∆ A = A ∩ S := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_inter_iff]
  tauto

private lemma finite_symmDiff_diff_self {α : Type*} (A : Set α) {S : Set α} (hS : S.Finite) :
    ((A \ S) ∆ A).Finite := by
  rw [symmDiff_diff_self]
  exact hS.subset Set.inter_subset_right

/-- **Chebotarev density weight** `#C / #G` attached to a conjugacy class `C` of a group `G`. -/
noncomputable def chebotarevDensityWeight (G : Type*) [Group G] (C : ConjClasses G) : ℝ :=
  (Nat.card C.carrier : ℝ) / (Nat.card G : ℝ)

/-- Ratio formula for `chebotarevDensityWeight`. -/
@[scoped simp] theorem chebotarevDensityWeight_apply (G : Type*) [Group G] (C : ConjClasses G) :
    chebotarevDensityWeight G C = (Nat.card C.carrier : ℝ) / (Nat.card G : ℝ) := rfl

/-- Every conjugacy class of a finite group has strictly positive Chebotarev weight. -/
theorem chebotarevDensityWeight_pos {G : Type*} [Group G] [Finite G] (C : ConjClasses G) :
    0 < chebotarevDensityWeight G C := by
  rw [chebotarevDensityWeight_apply]
  exact div_pos (Nat.cast_pos.mpr C.card_carrier_pos) (Nat.cast_pos.mpr Nat.card_pos)

/-- Every conjugacy class of a finite group has nonzero Chebotarev weight. -/
theorem chebotarevDensityWeight_ne_zero {G : Type*} [Group G] [Finite G] (C : ConjClasses G) :
    chebotarevDensityWeight G C ≠ 0 := (chebotarevDensityWeight_pos C).ne'

/-- In a finite group `G`, every Chebotarev class weight is at least `1 / #G`. -/
theorem one_div_card_le_chebotarevDensityWeight {G : Type*} [Group G] [Finite G]
    (C : ConjClasses G) : 1 / (Nat.card G : ℝ) ≤ chebotarevDensityWeight G C := by
  rw [chebotarevDensityWeight_apply]
  have hC : (1 : ℝ) ≤ (Nat.card C.carrier : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt C.card_carrier_pos
  exact div_le_div_of_nonneg_right hC (Nat.cast_nonneg _)

/-- Every Chebotarev class weight is bounded above by `1`. -/
theorem chebotarevDensityWeight_le_one {G : Type*} [Group G] (C : ConjClasses G) :
    chebotarevDensityWeight G C ≤ 1 := by
  rw [chebotarevDensityWeight_apply]
  rcases finite_or_infinite G with hfin | hinf
  · have hle : Nat.card C.carrier ≤ Nat.card G :=
      Nat.le_of_dvd Nat.card_pos (ConjClasses.card_carrier_dvd_card C)
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)
  · simp [Nat.card_eq_zero_of_infinite]

/-- The Chebotarev weight of the identity conjugacy class `1` is `1 / #G`. -/
@[scoped simp] theorem chebotarevDensityWeight_one (G : Type*) [Group G] :
    chebotarevDensityWeight G 1 = 1 / (Nat.card G : ℝ) := by
  rw [chebotarevDensityWeight_apply, ConjClasses.one_eq_mk_one, ConjClasses.card_carrier_mk_one,
    Nat.cast_one]

/-- Inversion of conjugacy classes preserves the Chebotarev density weight. -/
@[scoped simp] theorem chebotarevDensityWeight_inv {G : Type*} [Group G] (C : ConjClasses G) :
    chebotarevDensityWeight G C⁻¹ = chebotarevDensityWeight G C := by
  rw [chebotarevDensityWeight_apply, chebotarevDensityWeight_apply, ConjClasses.card_carrier_inv]

end ClassWeightsAndSetCalculus

section PrimeSupplyOutsideBadSet

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- **Punctured Frobenius prime fiber**: unramified primes of `𝓞 K` outside `S` with Artin
symbol `C`. -/
def puncturedFrobeniusPrimeSet (S : Set (HeightOneSpectrum (𝓞 K)))
    (C : ConjClasses (L ≃ₐ[K] L)) : Set (HeightOneSpectrum (𝓞 K)) :=
  NumberField.Chebotarev.frobeniusPrimeSet K L C \ S

/-- Unfolding `puncturedFrobeniusPrimeSet` to `frobeniusPrimeSet K L C \ S`. -/
@[scoped simp] theorem puncturedFrobeniusPrimeSet_eq (S : Set (HeightOneSpectrum (𝓞 K)))
    (C : ConjClasses (L ≃ₐ[K] L)) :
    puncturedFrobeniusPrimeSet K L S C = NumberField.Chebotarev.frobeniusPrimeSet K L C \ S := rfl

/-- Membership characterization for `puncturedFrobeniusPrimeSet`. -/
theorem mem_puncturedFrobeniusPrimeSet_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {C : ConjClasses (L ≃ₐ[K] L)} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ puncturedFrobeniusPrimeSet K L S C ↔
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C ∧ 𝔭 ∉ S := Iff.rfl

/-- **Realized Frobenius classes outside `S`**: conjugacy classes of `Gal(L/K)` carried by at
least one unramified prime of `𝓞 K` outside `S`. -/
def realizedFrobeniusClasses (S : Set (HeightOneSpectrum (𝓞 K))) :
    Set (ConjClasses (L ≃ₐ[K] L)) :=
  {C | (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty}

/-- Membership in `realizedFrobeniusClasses` says the punctured Frobenius fiber is nonempty. -/
@[scoped simp] theorem mem_realizedFrobeniusClasses_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {C : ConjClasses (L ≃ₐ[K] L)} :
    C ∈ realizedFrobeniusClasses K L S ↔
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty := Iff.rfl

omit [IsGalois K L] in
/-- Strictly positive Chebotarev density ratio `#C / #Gal(L/K) > 0`. -/
theorem frobeniusDensityRatio_pos (C : ConjClasses (L ≃ₐ[K] L)) :
    0 < (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) := chebotarevDensityWeight_pos C

omit [IsGalois K L] in
/-- Uniform lower bound `1 / #Gal(L/K) ≤ #C / #Gal(L/K)` on Frobenius class densities. -/
theorem one_div_card_le_frobeniusDensityRatio (C : ConjClasses (L ≃ₐ[K] L)) :
    1 / (Nat.card (L ≃ₐ[K] L) : ℝ) ≤ (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) :=
  one_div_card_le_chebotarevDensityWeight C

variable {K L}

/-- **Chebotarev prime supply (infinitude) outside a finite bad-prime set `S`.** -/
theorem infinite_frobeniusPrimeSet_diff (C : ConjClasses (L ≃ₐ[K] L))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Infinite :=
  (NumberField.Chebotarev.infinite_frobeniusPrimeSet K L C).sdiff hS

/-- **Chebotarev prime supply (nonemptiness) outside a finite bad-prime set `S`.** -/
theorem nonempty_frobeniusPrimeSet_diff (C : ConjClasses (L ≃ₐ[K] L))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty :=
  (infinite_frobeniusPrimeSet_diff C hS).nonempty

/-- **Exact Dirichlet density iff outside a finite bad-prime set `S`.** -/
theorem hasDirichletDensity_frobeniusPrimeSet_diff_iff (C : ConjClasses (L ≃ₐ[K] L))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {δ : ℝ} :
    NumberField.Set.HasDirichletDensity (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S) δ ↔
      δ = (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) :=
  NumberField.Chebotarev.hasDirichletDensity_iff_of_finite_symmDiff_frobeniusPrimeSet
    (finite_symmDiff_diff_self (NumberField.Chebotarev.frobeniusPrimeSet K L C) hS)

/-- **Chebotarev Dirichlet density outside a finite bad-prime set `S`.** -/
theorem hasDirichletDensity_frobeniusPrimeSet_diff (C : ConjClasses (L ≃ₐ[K] L))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    NumberField.Set.HasDirichletDensity (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S)
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) :=
  (hasDirichletDensity_frobeniusPrimeSet_diff_iff C hS).mpr rfl

/-- Value of `NumberField.Set.dirichletDensity` on `frobeniusPrimeSet K L C \ S` for finite `S`. -/
theorem dirichletDensity_frobeniusPrimeSet_diff (C : ConjClasses (L ≃ₐ[K] L))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    NumberField.Set.dirichletDensity (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S) =
      (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) :=
  (hasDirichletDensity_frobeniusPrimeSet_diff C hS).dirichletDensity_eq

/-- Completely split primes outside a finite bad set `S` have Dirichlet density `1 / #Gal(L/K)`. -/
theorem hasDirichletDensity_splitCompletely_diff {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) :
    NumberField.Set.HasDirichletDensity (NumberField.Chebotarev.frobeniusPrimeSet K L 1 \ S)
      (1 / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  have h1 := hasDirichletDensity_frobeniusPrimeSet_diff (K := K) (L := L) 1 hS
  rwa [ConjClasses.one_eq_mk_one, ConjClasses.card_carrier_mk_one, Nat.cast_one,
    ← ConjClasses.one_eq_mk_one] at h1

/-- Infinitely many primes of `𝓞 K` outside any finite bad set `S` split completely in `L`. -/
theorem infinite_splitCompletely_diff {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    (NumberField.Chebotarev.frobeniusPrimeSet K L 1 \ S).Infinite :=
  infinite_frobeniusPrimeSet_diff 1 hS

/-- When `S` is finite, `realizedFrobeniusClasses K L S` is all of `ConjClasses (L ≃ₐ[K] L)`. -/
theorem realizedFrobeniusClasses_eq_univ {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    realizedFrobeniusClasses K L S = Set.univ :=
  Set.eq_univ_of_forall fun C ↦ nonempty_frobeniusPrimeSet_diff C hS

/-- Distinct conjugacy classes have disjoint `S`-punctured Frobenius prime fibers. -/
theorem disjoint_frobeniusPrimeSet_diff {C D : ConjClasses (L ≃ₐ[K] L)} (h : C ≠ D)
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    Disjoint (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S)
      (NumberField.Chebotarev.frobeniusPrimeSet K L D \ S) :=
  (NumberField.Chebotarev.disjoint_frobeniusPrimeSet h).mono Set.sdiff_subset Set.sdiff_subset

variable (K L) in
/-- Pairwise disjointness of `S`-punctured Frobenius fibers across `ConjClasses (L ≃ₐ[K] L)`. -/
theorem pairwise_disjoint_frobeniusPrimeSet_diff (S : Set (HeightOneSpectrum (𝓞 K))) :
    Pairwise (Function.onFun Disjoint fun C : ConjClasses (L ≃ₐ[K] L) ↦
      NumberField.Chebotarev.frobeniusPrimeSet K L C \ S) :=
  fun _ _ h ↦ disjoint_frobeniusPrimeSet_diff h S

variable (K L) in
/-- The `S`-punctured Frobenius fibers cover the complement of `ramifiedPrimes K L ∪ S`. -/
theorem iUnion_frobeniusPrimeSet_diff (S : Set (HeightOneSpectrum (𝓞 K))) :
    (⋃ C : ConjClasses (L ≃ₐ[K] L), (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S)) =
      ((↑(NumberField.Chebotarev.ramifiedPrimes K L) : Set (HeightOneSpectrum (𝓞 K))) ∪ S)ᶜ := by
  ext 𝔭
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union, not_or]
  refine ⟨fun ⟨C, hC, hnotS⟩ ↦
    ⟨NumberField.Chebotarev.frobeniusPrimeSet_subset_compl_ramifiedPrimes C hC, hnotS⟩, ?_⟩
  rintro ⟨hnotRam, hnotS⟩
  have hmem : 𝔭 ∈ ⋃ C : ConjClasses (L ≃ₐ[K] L),
      NumberField.Chebotarev.frobeniusPrimeSet K L C := by
    rw [NumberField.Chebotarev.iUnion_frobeniusPrimeSet]
    exact hnotRam
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hmem
  exact ⟨C, hC, hnotS⟩

/-- Cofiniteness of the union of all `S`-punctured Frobenius fibers for finite `S`. -/
theorem finite_compl_iUnion_frobeniusPrimeSet_diff {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) :
    (⋃ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S))ᶜ.Finite := by
  rw [iUnion_frobeniusPrimeSet_diff, compl_compl]
  exact (NumberField.Chebotarev.ramifiedPrimes K L).finite_toSet.union hS

/-- Unique `S`-punctured Frobenius fiber membership for unramified primes outside `S`. -/
theorem existsUnique_mem_frobeniusPrimeSet_diff {S : Set (HeightOneSpectrum (𝓞 K))}
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hRam : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes K L)
    (hS : 𝔭 ∉ S) :
    ∃! C : ConjClasses (L ≃ₐ[K] L),
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C \ S := by
  obtain ⟨C, hC, huniq⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet
    (K := K) (L := L) hRam
  exact ⟨C, ⟨hC, hS⟩, fun D hD ↦ huniq D hD.1⟩

/-- **Individual Frobenius realization outside `S`.** Every `σ : L ≃ₐ[K] L` is an arithmetic
Frobenius at some prime `Q` of `𝓞 L` above an unramified prime `𝔭 ∉ S`. -/
theorem exists_unramified_prime_notMem_isArithFrobAt {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) (σ : L ≃ₐ[K] L) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K),
      𝔭 ∉ S ∧ 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes K L ∧
        ∃ Q : 𝔭.asIdeal.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q.1 := by
  obtain ⟨𝔭, h𝔭C, h𝔭S⟩ := nonempty_frobeniusPrimeSet_diff (K := K) (L := L) (ConjClasses.mk σ) hS
  have hnotRam : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes K L := fun hmem ↦
    NumberField.Chebotarev.frobeniusPrimeSet_subset_compl_ramifiedPrimes
      (ConjClasses.mk σ) h𝔭C (Finset.mem_coe.mpr hmem)
  exact ⟨𝔭, h𝔭S, hnotRam,
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭C⟩

end PrimeSupplyOutsideBadSet

/-! ### Section 2: Conjugation Invariance, Quotient Descent, and Class-Function Determination -/

section ConjugationInvarianceAndDescent

variable {G α β : Type*} [Group G]

/-- **Conjugation invariance**: `∀ g σ : G, φ (g * σ * g⁻¹) = φ σ`. -/
def IsConjInvariant (φ : G → α) : Prop := ∀ g σ : G, φ (g * σ * g⁻¹) = φ σ

/-- Unfolding `IsConjInvariant`. -/
@[scoped simp] theorem isConjInvariant_iff {φ : G → α} :
    IsConjInvariant φ ↔ ∀ g σ : G, φ (g * σ * g⁻¹) = φ σ := Iff.rfl

/-- Conjugation-invariant maps agree on conjugate elements. -/
theorem IsConjInvariant.eq_of_isConj {φ : G → α} (hφ : IsConjInvariant φ) {a b : G}
    (hab : IsConj a b) : φ a = φ b := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hab
  exact (hφ g a).symm

/-- Every pullback from `ConjClasses G` is conjugation-invariant. -/
theorem isConjInvariant_comp_mk (f : ConjClasses G → α) :
    IsConjInvariant (fun σ ↦ f (ConjClasses.mk σ)) := by
  intro g σ
  have hconj : IsConj (g * σ * g⁻¹) σ := isConj_iff.mpr ⟨g⁻¹, by group⟩
  exact congrArg f (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)

/-- Constant maps are conjugation-invariant. -/
theorem isConjInvariant_const (c : α) : IsConjInvariant (fun _ : G ↦ c) := fun _ _ ↦ rfl

/-- Post-composition preserves conjugation invariance. -/
theorem IsConjInvariant.comp {φ : G → α} (hφ : IsConjInvariant φ) (h : α → β) :
    IsConjInvariant (fun σ ↦ h (φ σ)) := fun g σ ↦ congrArg h (hφ g σ)

/-- Adams power shifts `σ ↦ φ (σ ^ j)` preserve conjugation invariance. -/
theorem IsConjInvariant.pow_shift {φ : G → α} (hφ : IsConjInvariant φ) (j : ℕ) :
    IsConjInvariant (fun σ ↦ φ (σ ^ j)) := by
  intro g σ
  change φ ((g * σ * g⁻¹) ^ j) = φ (σ ^ j)
  rw [conj_pow, hφ g (σ ^ j)]

/-- Inversion shifts `σ ↦ φ σ⁻¹` preserve conjugation invariance. -/
theorem IsConjInvariant.inv_shift {φ : G → α} (hφ : IsConjInvariant φ) :
    IsConjInvariant (fun σ ↦ φ σ⁻¹) := by
  intro g σ
  change φ (g * σ * g⁻¹)⁻¹ = φ σ⁻¹
  rw [conj_inv, hφ g σ⁻¹]

/-- Pointwise sum of conjugation-invariant maps is conjugation-invariant. -/
theorem IsConjInvariant.add [Add α] {φ ψ : G → α} (hφ : IsConjInvariant φ)
    (hψ : IsConjInvariant ψ) : IsConjInvariant (fun σ ↦ φ σ + ψ σ) :=
  fun g σ ↦ congrArg₂ (· + ·) (hφ g σ) (hψ g σ)

/-- Pointwise negation of a conjugation-invariant map is conjugation-invariant. -/
theorem IsConjInvariant.neg [Neg α] {φ : G → α} (hφ : IsConjInvariant φ) :
    IsConjInvariant (fun σ ↦ -φ σ) := fun g σ ↦ congrArg Neg.neg (hφ g σ)

/-- Pointwise difference of conjugation-invariant maps is conjugation-invariant. -/
theorem IsConjInvariant.sub [Sub α] {φ ψ : G → α} (hφ : IsConjInvariant φ)
    (hψ : IsConjInvariant ψ) : IsConjInvariant (fun σ ↦ φ σ - ψ σ) :=
  fun g σ ↦ congrArg₂ (· - ·) (hφ g σ) (hψ g σ)

/-- Pointwise product of conjugation-invariant maps is conjugation-invariant. -/
theorem IsConjInvariant.mul [Mul α] {φ ψ : G → α} (hφ : IsConjInvariant φ)
    (hψ : IsConjInvariant ψ) : IsConjInvariant (fun σ ↦ φ σ * ψ σ) :=
  fun g σ ↦ congrArg₂ (· * ·) (hφ g σ) (hψ g σ)

/-- **Quotient descent to conjugacy classes** via `Quotient.liftOn'`. -/
def descendConjClass (φ : G → α) (hφ : IsConjInvariant φ) (C : ConjClasses G) : α :=
  Quotient.liftOn' C φ fun _ _ hab ↦ hφ.eq_of_isConj hab

/-- Evaluating `descendConjClass` on `ConjClasses.mk σ` gives `φ σ`. -/
@[scoped simp] theorem descendConjClass_mk (φ : G → α) (hφ : IsConjInvariant φ) (σ : G) :
    descendConjClass φ hφ (ConjClasses.mk σ) = φ σ := rfl

/-- Evaluating `descendConjClass` at `1` gives `φ 1`. -/
@[scoped simp] theorem descendConjClass_one (φ : G → α) (hφ : IsConjInvariant φ) :
    descendConjClass φ hφ 1 = φ 1 := rfl

/-- Uniqueness of quotient descent along `ConjClasses.mk`. -/
theorem descendConjClass_unique {φ : G → α} (hφ : IsConjInvariant φ) {f : ConjClasses G → α}
    (hf : ∀ σ : G, f (ConjClasses.mk σ) = φ σ) : f = descendConjClass φ hφ := by
  funext C
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
  rw [descendConjClass_mk, hf σ]

/-- Equality of descended class functions is equivalent to equality of conjugation-invariant
maps. -/
theorem descendConjClass_eq_iff {φ₁ φ₂ : G → α} (hφ₁ : IsConjInvariant φ₁)
    (hφ₂ : IsConjInvariant φ₂) :
    descendConjClass φ₁ hφ₁ = descendConjClass φ₂ hφ₂ ↔ φ₁ = φ₂ := by
  constructor
  · intro h
    funext σ
    simpa only [descendConjClass_mk] using congrFun h (ConjClasses.mk σ)
  · rintro rfl
    rfl

/-- Descending `σ ↦ φ (σ ^ j)` evaluates `descendConjClass φ hφ` at `C ^ j`. -/
theorem descendConjClass_pow_shift {φ : G → α} (hφ : IsConjInvariant φ) (j : ℕ)
    (C : ConjClasses G) :
    descendConjClass (fun σ ↦ φ (σ ^ j)) (hφ.pow_shift j) C = descendConjClass φ hφ (C ^ j) := by
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
  rw [ConjClasses.mk_pow, descendConjClass_mk, descendConjClass_mk]

/-- **Abstract surjective-fiber determination on `ConjClasses G`.** -/
theorem conjClasses_eq_of_nonempty_fibers_diff {ι : Type*} {F : ConjClasses G → Set ι}
    {S : Set ι} (hsurj : ∀ C : ConjClasses G, (F C \ S).Nonempty) {f₁ f₂ : ConjClasses G → α}
    (heq : ∀ C : ConjClasses G, (F C \ S).Nonempty → f₁ C = f₂ C) : f₁ = f₂ :=
  funext fun C ↦ heq C (hsurj C)

/-- **Abstract surjective-fiber determination for conjugation-invariant maps on `G`.** -/
theorem eq_of_isConjInvariant_of_nonempty_fibers_diff {ι : Type*} {F : ConjClasses G → Set ι}
    {S : Set ι} (hsurj : ∀ C : ConjClasses G, (F C \ S).Nonempty) {φ₁ φ₂ : G → α}
    (hφ₁ : IsConjInvariant φ₁) (hφ₂ : IsConjInvariant φ₂)
    (heq : ∀ C : ConjClasses G, (F C \ S).Nonempty →
      descendConjClass φ₁ hφ₁ C = descendConjClass φ₂ hφ₂ C) : φ₁ = φ₂ := by
  rw [← descendConjClass_eq_iff hφ₁ hφ₂]
  exact conjClasses_eq_of_nonempty_fibers_diff hsurj heq

end ConjugationInvarianceAndDescent

section GaloisClassFunctionDetermination

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- **Global class-function determination on `Gal(L/K)`.** For finite `S`, two class functions
agreeing on `{C | (frobeniusPrimeSet K L C \ S).Nonempty}` agree everywhere. -/
theorem conjClasses_funext_of_frobeniusPrimeSet_diff {α : Type*}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    {f₁ f₂ : ConjClasses (L ≃ₐ[K] L) → α}
    (heq : ∀ C ∈ {C : ConjClasses (L ≃ₐ[K] L) |
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty}, f₁ C = f₂ C) :
    f₁ = f₂ :=
  conjClasses_eq_of_nonempty_fibers_diff
    (fun C ↦ nonempty_frobeniusPrimeSet_diff (K := K) (L := L) C hS) heq

/-- **Artin-symbol prime-wise determination of class functions on `Gal(L/K)`.** -/
theorem conjClasses_funext_of_artinSymbol_outside {α : Type*}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    {f₁ f₂ : ConjClasses (L ≃ₐ[K] L) → α}
    (heq : ∀ (𝔭 : HeightOneSpectrum (𝓞 K))
      (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q),
      𝔭 ∉ S → f₁ (NumberField.artinSymbol 𝔭.asIdeal hur) =
        f₂ (NumberField.artinSymbol 𝔭.asIdeal hur)) :
    f₁ = f₂ := by
  refine conjClasses_funext_of_frobeniusPrimeSet_diff hS ?_
  rintro C ⟨𝔭, h𝔭C, h𝔭S⟩
  obtain ⟨hur, rfl⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp h𝔭C
  exact heq 𝔭 hur h𝔭S

/-- **Conjugation-invariant determination via Frobenius fibers outside `S`.** -/
theorem eq_of_isConjInvariant_of_frobeniusPrimeSet_diff {α : Type*}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    {φ₁ φ₂ : (L ≃ₐ[K] L) → α} (hφ₁ : IsConjInvariant φ₁) (hφ₂ : IsConjInvariant φ₂)
    (heq : ∀ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
        descendConjClass φ₁ hφ₁ C = descendConjClass φ₂ hφ₂ C) :
    φ₁ = φ₂ :=
  eq_of_isConjInvariant_of_nonempty_fibers_diff
    (fun C ↦ nonempty_frobeniusPrimeSet_diff (K := K) (L := L) C hS) hφ₁ hφ₂ heq

/-- **Conjugation-invariant determination from one Frobenius representative per good prime.** -/
theorem eq_of_isConjInvariant_of_exists_isArithFrobAt_outside {α : Type*}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    {φ₁ φ₂ : (L ≃ₐ[K] L) → α} (hφ₁ : IsConjInvariant φ₁) (hφ₂ : IsConjInvariant φ₂)
    (heq : ∀ (𝔭 : HeightOneSpectrum (𝓞 K)),
      (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q) →
      𝔭 ∉ S →
      ∃ (Q : 𝔭.asIdeal.primesOver (𝓞 L)) (σ : L ≃ₐ[K] L),
        IsArithFrobAt (𝓞 K) σ Q.1 ∧ φ₁ σ = φ₂ σ) :
    φ₁ = φ₂ := by
  rw [← descendConjClass_eq_iff hφ₁ hφ₂]
  refine conjClasses_funext_of_artinSymbol_outside hS fun 𝔭 hur h𝔭S ↦ ?_
  obtain ⟨Q, σ, hFrob, hσeq⟩ := heq 𝔭 hur h𝔭S
  have hart : NumberField.artinSymbol 𝔭.asIdeal hur = ConjClasses.mk σ :=
    NumberField.artinSymbol_eq_mk_of_isArithFrobAt 𝔭.asIdeal hur Q.1 σ hFrob
  rw [hart, descendConjClass_mk, descendConjClass_mk, hσeq]

/-- **Pointwise determination from all good arithmetic Frobenius elements.** -/
theorem eq_of_forall_isArithFrobAt_outside {α : Type*}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    {φ₁ φ₂ : (L ≃ₐ[K] L) → α}
    (heq : ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : 𝔭.asIdeal.primesOver (𝓞 L)) (σ : L ≃ₐ[K] L),
      𝔭 ∉ S → 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes K L → IsArithFrobAt (𝓞 K) σ Q.1 →
        φ₁ σ = φ₂ σ) :
    φ₁ = φ₂ := by
  funext σ
  obtain ⟨𝔭, h𝔭S, hnotRam, Q, hFrob⟩ := exists_unramified_prime_notMem_isArithFrobAt hS σ
  exact heq 𝔭 Q σ h𝔭S hnotRam hFrob

/-- **Conjugacy-invariant polynomial family rigidity on `Gal(L/K)`.** -/
theorem poly_eq_of_isConjInvariant_of_exists_isArithFrobAt_outside {R : Type*} [Semiring R]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    {P₁ P₂ : (L ≃ₐ[K] L) → R[X]} (hP₁ : IsConjInvariant P₁) (hP₂ : IsConjInvariant P₂)
    (heq : ∀ (𝔭 : HeightOneSpectrum (𝓞 K)),
      (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q) →
      𝔭 ∉ S →
      ∃ (Q : 𝔭.asIdeal.primesOver (𝓞 L)) (σ : L ≃ₐ[K] L),
        IsArithFrobAt (𝓞 K) σ Q.1 ∧ P₁ σ = P₂ σ) :
    P₁ = P₂ :=
  eq_of_isConjInvariant_of_exists_isArithFrobAt_outside hS hP₁ hP₂ heq

end GaloisClassFunctionDetermination

/-! ### Section 3: Conjugacy-Class Traces, Characteristic Polynomials, and Newton Bridge -/

section CommRingCharpolyConj

variable {R M M₁ M₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup M₁] [Module R M₁] [Module.Free R M₁] [Module.Finite R M₁]
  [AddCommGroup M₂] [Module R M₂] [Module.Free R M₂] [Module.Finite R M₂]

/-- Group-element conjugation acts on `ρ σ` via `LinearEquiv.conj` and preserves `charpoly`. -/
theorem charpoly_apply_conj {G : Type*} [Group G] (ρ : Representation R G M) (g σ : G) :
    (ρ (g * σ * g⁻¹)).charpoly = (ρ σ).charpoly := by
  let e : M ≃ₗ[R] M := LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id])
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id])
  have hconj : ρ (g * σ * g⁻¹) = e.conj (ρ σ) := by
    ext v
    simp [e, LinearEquiv.conj_apply]
  rw [hconj, LinearEquiv.charpoly_conj]

/-- The characteristic polynomial map `σ ↦ (ρ σ).charpoly` is conjugation-invariant. -/
theorem isConjInvariant_charpoly {G : Type*} [Group G] (ρ : Representation R G M) :
    IsConjInvariant (fun σ ↦ (ρ σ).charpoly) := fun g σ ↦ charpoly_apply_conj ρ g σ

private lemma charpoly_eq_of_equiv {G : Type*} [Monoid G]
    {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} (φ : ρ₁.Equiv ρ₂) (σ : G) :
    (ρ₁ σ).charpoly = (ρ₂ σ).charpoly := by
  rw [← φ.conj_apply_self σ, LinearEquiv.charpoly_conj]

private lemma finrank_eq_of_linearMap_charpoly_eq [StrongRankCondition R]
    {f : Module.End R M₁} {g : Module.End R M₂} (hfg : f.charpoly = g.charpoly) :
    Module.finrank R M₁ = Module.finrank R M₂ := by
  rw [← f.charpoly_natDegree, ← g.charpoly_natDegree, hfg]

/-- Over any commutative ring, equal characteristic polynomials force equal traces via degree `1`
of Newton's identity on the reversed characteristic polynomial. -/
theorem trace_eq_of_linearMap_charpoly_eq
    {f : Module.End R M₁} {g : Module.End R M₂} (hfg : f.charpoly = g.charpoly) :
    LinearMap.trace R M₁ f = LinearMap.trace R M₂ g := by
  let b₁ := Module.Free.chooseBasis R M₁
  let b₂ := Module.Free.chooseBasis R M₂
  have hrev : (LinearMap.toMatrix b₁ b₁ f).charpolyRev =
      (LinearMap.toMatrix b₂ b₂ g).charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, ← LinearMap.charpoly_def,
      ← LinearMap.charpoly_def, hfg]
  have htr1 := Matrix.trace_pow_eq_of_charpolyRev_eq hrev (by omega : 0 < 1)
  simpa only [pow_one, LinearMap.trace_eq_matrix_trace R b₁,
    LinearMap.trace_eq_matrix_trace R b₂] using htr1

/-- Under `StrongRankCondition`, equal characteristic polynomials force equal determinants. -/
theorem det_eq_of_linearMap_charpoly_eq [StrongRankCondition R]
    {f : Module.End R M₁} {g : Module.End R M₂} (hfg : f.charpoly = g.charpoly) :
    LinearMap.det f = LinearMap.det g := by
  have hdim : Module.finrank R M₁ = Module.finrank R M₂ := finrank_eq_of_linearMap_charpoly_eq hfg
  have heval : f.charpoly.eval 0 = g.charpoly.eval 0 := congrArg (Polynomial.eval 0) hfg
  rw [LinearMap.eval_charpoly, LinearMap.eval_charpoly, map_zero, map_zero, zero_sub, zero_sub,
    ← neg_one_smul R f, ← neg_one_smul R g, LinearMap.det_smul, LinearMap.det_smul, hdim] at heval
  calc
    LinearMap.det f =
        (-1 : R) ^ Module.finrank R M₂ * ((-1 : R) ^ Module.finrank R M₂ * LinearMap.det f) := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : R) ^ Module.finrank R M₂ * ((-1 : R) ^ Module.finrank R M₂ * LinearMap.det g) := by
      rw [heval]
    _ = LinearMap.det g := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end CommRingCharpolyConj

section FieldConjClassInvariants

variable {G V V₁ V₂ E : Type*} [Group G] [Field E]
  [AddCommGroup V] [Module E V] [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]

/-- The character `ρ.character` of a group representation is conjugation-invariant. -/
theorem isConjInvariant_character (ρ : Representation E G V) : IsConjInvariant ρ.character :=
  fun g σ ↦ ρ.char_conj σ g

/-- **Conjugacy-class trace** of `ρ`, defined via `Quotient.liftOn'` on `ConjClasses G`. -/
noncomputable def conjClassTrace (ρ : Representation E G V) (C : ConjClasses G) : E :=
  Quotient.liftOn' C ρ.character fun _ _ hab ↦ (isConjInvariant_character ρ).eq_of_isConj hab

/-- `conjClassTrace ρ` on `ConjClasses.mk σ` evaluates to `ρ.character σ`. -/
@[scoped simp] theorem conjClassTrace_mk (ρ : Representation E G V) (σ : G) :
    conjClassTrace ρ (ConjClasses.mk σ) = ρ.character σ := rfl

/-- `conjClassTrace ρ` agrees with `descendConjClass ρ.character`. -/
theorem conjClassTrace_eq_descendConjClass (ρ : Representation E G V) :
    conjClassTrace ρ = descendConjClass ρ.character (isConjInvariant_character ρ) := rfl

/-- At `1 : ConjClasses G`, `conjClassTrace ρ 1 = (Module.finrank E V : E)`. -/
@[scoped simp] theorem conjClassTrace_one [FiniteDimensional E V] (ρ : Representation E G V) :
    conjClassTrace ρ 1 = (Module.finrank E V : E) := by
  rw [ConjClasses.one_eq_mk_one, conjClassTrace_mk, Representation.char_one]

/-- On `ConjClasses.mk σ ^ j`, `conjClassTrace ρ` equals `trace ((ρ σ) ^ j)`. -/
theorem conjClassTrace_mk_pow (ρ : Representation E G V) (σ : G) (j : ℕ) :
    conjClassTrace ρ (ConjClasses.mk σ ^ j) = LinearMap.trace E V ((ρ σ) ^ j) := by
  rw [ConjClasses.mk_pow, conjClassTrace_mk, Representation.character, map_pow]

/-- Contragredient compatibility `conjClassTrace ρ.dual C = conjClassTrace ρ C⁻¹`. -/
@[scoped simp] theorem conjClassTrace_dual [FiniteDimensional E V] (ρ : Representation E G V)
    (C : ConjClasses G) : conjClassTrace ρ.dual C = conjClassTrace ρ C⁻¹ := by
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
  rw [ConjClasses.inv_mk, conjClassTrace_mk, conjClassTrace_mk, Representation.char_dual]

/-- Multiplicativity of `conjClassTrace` under tensor products. -/
@[scoped simp] theorem conjClassTrace_tprod [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) (C : ConjClasses G) :
    conjClassTrace (Representation.tprod ρ₁ ρ₂) C =
      conjClassTrace ρ₁ C * conjClassTrace ρ₂ C := by
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
  rw [conjClassTrace_mk, conjClassTrace_mk, conjClassTrace_mk, Representation.char_tensor,
    Pi.mul_apply]

/-- `conjClassTrace ρ₁ = conjClassTrace ρ₂` iff `ρ₁.character = ρ₂.character`. -/
theorem conjClassTrace_eq_iff_character_eq (ρ₁ : Representation E G V₁)
    (ρ₂ : Representation E G V₂) : conjClassTrace ρ₁ = conjClassTrace ρ₂ ↔
      ρ₁.character = ρ₂.character :=
  descendConjClass_eq_iff (isConjInvariant_character ρ₁) (isConjInvariant_character ρ₂)

/-- Equivalent representations have identical `conjClassTrace` functions. -/
theorem conjClassTrace_eq_of_equiv {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂}
    (φ : ρ₁.Equiv ρ₂) : conjClassTrace ρ₁ = conjClassTrace ρ₂ :=
  (conjClassTrace_eq_iff_character_eq ρ₁ ρ₂).mpr (Representation.char_iso φ)

/-- **Conjugacy-class characteristic polynomial** of `ρ`, defined via `Quotient.liftOn'`. -/
noncomputable def conjClassCharpoly [FiniteDimensional E V] (ρ : Representation E G V)
    (C : ConjClasses G) : E[X] :=
  Quotient.liftOn' C (fun σ ↦ (ρ σ).charpoly) fun _ _ hab ↦
    (isConjInvariant_charpoly ρ).eq_of_isConj hab

/-- `conjClassCharpoly ρ` on `ConjClasses.mk σ` evaluates to `(ρ σ).charpoly`. -/
@[scoped simp] theorem conjClassCharpoly_mk [FiniteDimensional E V] (ρ : Representation E G V)
    (σ : G) : conjClassCharpoly ρ (ConjClasses.mk σ) = (ρ σ).charpoly := rfl

/-- `conjClassCharpoly ρ` agrees with `descendConjClass (fun σ ↦ (ρ σ).charpoly)`. -/
theorem conjClassCharpoly_eq_descendConjClass [FiniteDimensional E V] (ρ : Representation E G V) :
    conjClassCharpoly ρ =
      descendConjClass (fun σ ↦ (ρ σ).charpoly) (isConjInvariant_charpoly ρ) := rfl

/-- At `1 : ConjClasses G`, `conjClassCharpoly ρ 1 = (X - 1) ^ finrank E V`. -/
@[scoped simp] theorem conjClassCharpoly_one [FiniteDimensional E V] (ρ : Representation E G V) :
    conjClassCharpoly ρ 1 = (Polynomial.X - 1) ^ Module.finrank E V := by
  rw [ConjClasses.one_eq_mk_one, conjClassCharpoly_mk, map_one, LinearMap.charpoly_one]

/-- Every `conjClassCharpoly ρ C` is monic. -/
theorem conjClassCharpoly_monic [FiniteDimensional E V] (ρ : Representation E G V)
    (C : ConjClasses G) : (conjClassCharpoly ρ C).Monic :=
  Quotient.inductionOn' C fun σ ↦ (ρ σ).charpoly_monic

/-- The degree of `conjClassCharpoly ρ C` equals `Module.finrank E V`. -/
theorem conjClassCharpoly_natDegree [FiniteDimensional E V] (ρ : Representation E G V)
    (C : ConjClasses G) : (conjClassCharpoly ρ C).natDegree = Module.finrank E V :=
  Quotient.inductionOn' C fun σ ↦ (ρ σ).charpoly_natDegree

/-- Equivalent representations have identical `conjClassCharpoly` functions. -/
theorem conjClassCharpoly_eq_of_equiv [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂} (φ : ρ₁.Equiv ρ₂) :
    conjClassCharpoly ρ₁ = conjClassCharpoly ρ₂ :=
  funext fun C ↦ Quotient.inductionOn' C fun σ ↦ charpoly_eq_of_equiv φ σ

/-- `conjClassCharpoly ρ₁ = conjClassCharpoly ρ₂` iff `(ρ₁ σ).charpoly = (ρ₂ σ).charpoly` for
all `σ : G`. -/
theorem conjClassCharpoly_eq_iff_forall_charpoly_eq [FiniteDimensional E V₁]
    [FiniteDimensional E V₂] (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) :
    conjClassCharpoly ρ₁ = conjClassCharpoly ρ₂ ↔
      ∀ σ : G, (ρ₁ σ).charpoly = (ρ₂ σ).charpoly := by
  rw [conjClassCharpoly_eq_descendConjClass, conjClassCharpoly_eq_descendConjClass,
    descendConjClass_eq_iff, funext_iff]

/-- Pointwise recovery of `conjClassTrace` from `conjClassCharpoly` at a single class `C`. -/
theorem conjClassTrace_eq_of_conjClassCharpoly_eq_at [FiniteDimensional E V₁]
    [FiniteDimensional E V₂] {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂}
    {C : ConjClasses G} (hC : conjClassCharpoly ρ₁ C = conjClassCharpoly ρ₂ C) :
    conjClassTrace ρ₁ C = conjClassTrace ρ₂ C := by
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
  rw [conjClassTrace_mk, conjClassTrace_mk]
  exact trace_eq_of_linearMap_charpoly_eq hC

end FieldConjClassInvariants

section MonoidNewtonRigidity

variable {M V₁ V₂ E : Type*} [Monoid M] [Field E]
  [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]

/-- Equal characters give equal traces of all endomorphism powers `(ρᵢ σ) ^ j`. -/
theorem trace_pow_eq_of_character_eq {ρ₁ : Representation E M V₁} {ρ₂ : Representation E M V₂}
    (hchar : ρ₁.character = ρ₂.character) (σ : M) (j : ℕ) :
    LinearMap.trace E V₁ ((ρ₁ σ) ^ j) = LinearMap.trace E V₂ ((ρ₂ σ) ^ j) := by
  rw [← map_pow, ← map_pow]
  exact congrFun hchar (σ ^ j)

/-- Over `[CharZero E]`, equal characters force `Module.finrank E V₁ = Module.finrank E V₂`. -/
theorem finrank_eq_of_character_eq [CharZero E] [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    {ρ₁ : Representation E M V₁} {ρ₂ : Representation E M V₂}
    (hchar : ρ₁.character = ρ₂.character) : Module.finrank E V₁ = Module.finrank E V₂ := by
  have h1 : ρ₁.character 1 = ρ₂.character 1 := congrFun hchar 1
  rw [Representation.char_one, Representation.char_one] at h1
  exact Nat.cast_injective h1

/-- **Unconditional Newton `charpoly` rigidity from character equality** (no semisimplicity or
finiteness of `M` assumed). -/
theorem charpoly_eq_of_character_eq [CharZero E] [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    {ρ₁ : Representation E M V₁} {ρ₂ : Representation E M V₂}
    (hchar : ρ₁.character = ρ₂.character) (σ : M) : (ρ₁ σ).charpoly = (ρ₂ σ).charpoly :=
  LinearMap.charpoly_eq_of_trace_pow_eq (finrank_eq_of_character_eq hchar)
    fun j _ _ ↦ trace_pow_eq_of_character_eq hchar σ j

/-- Equal characters over `[CharZero E]` force equal determinants everywhere. -/
theorem det_eq_of_character_eq [CharZero E] [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    {ρ₁ : Representation E M V₁} {ρ₂ : Representation E M V₂}
    (hchar : ρ₁.character = ρ₂.character) (σ : M) : LinearMap.det (ρ₁ σ) = LinearMap.det (ρ₂ σ) :=
  det_eq_of_linearMap_charpoly_eq (charpoly_eq_of_character_eq hchar σ)

/-- **Character vs. characteristic-polynomial equivalence** over `[CharZero E]`. -/
theorem character_eq_iff_forall_charpoly_eq [CharZero E] [FiniteDimensional E V₁]
    [FiniteDimensional E V₂] (ρ₁ : Representation E M V₁) (ρ₂ : Representation E M V₂) :
    ρ₁.character = ρ₂.character ↔ ∀ σ : M, (ρ₁ σ).charpoly = (ρ₂ σ).charpoly :=
  ⟨fun h σ ↦ charpoly_eq_of_character_eq h σ,
    fun h ↦ funext fun σ ↦ trace_eq_of_linearMap_charpoly_eq (h σ)⟩

end MonoidNewtonRigidity

/-- Over `[CharZero E]`, `conjClassTrace` equality is equivalent to `conjClassCharpoly` equality. -/
theorem conjClassTrace_eq_iff_conjClassCharpoly_eq {G V₁ V₂ E : Type*} [Group G] [Field E]
    [CharZero E] [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) :
    conjClassTrace ρ₁ = conjClassTrace ρ₂ ↔ conjClassCharpoly ρ₁ = conjClassCharpoly ρ₂ := by
  rw [conjClassTrace_eq_iff_character_eq, conjClassCharpoly_eq_iff_forall_charpoly_eq,
    character_eq_iff_forall_charpoly_eq]

/-! ### Section 4: Global Brauer–Nesbitt, Maschke Rigidity, and Positive-Density Dichotomy -/

section MaschkeFiniteGroupRigidity

/-- **Maschke's theorem in characteristic zero**: every representation of a finite group `G` over a
characteristic-zero field `E` is semisimple. -/
theorem isSemisimpleRepresentation_of_finite_charZero {G V E : Type*} [Group G] [Finite G]
    [Field E] [CharZero E] [AddCommGroup V] [Module E V] (ρ : Representation E G V) :
    ρ.IsSemisimpleRepresentation := by
  have hNeZero : NeZero (Nat.card G : E) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  infer_instance

/-- **Finite-group Brauer–Nesbitt + Maschke equivalence** in characteristic zero. -/
theorem nonempty_equiv_of_character_eq_of_finite {G V₁ V₂ E : Type*} [Group G] [Finite G]
    [Field E] [CharZero E] [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂}
    (hchar : ρ₁.character = ρ₂.character) : Nonempty (ρ₁.Equiv ρ₂) := by
  have hss₁ : ρ₁.IsSemisimpleRepresentation := isSemisimpleRepresentation_of_finite_charZero ρ₁
  have hss₂ : ρ₂.IsSemisimpleRepresentation := isSemisimpleRepresentation_of_finite_charZero ρ₂
  exact Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρ₁ ρ₂ hchar

/-- For a finite group in characteristic zero, equivalence is equivalent to character equality. -/
theorem nonempty_equiv_iff_character_eq_of_finite {G V₁ V₂ E : Type*} [Group G] [Finite G]
    [Field E] [CharZero E] [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) :
    Nonempty (ρ₁.Equiv ρ₂) ↔ ρ₁.character = ρ₂.character :=
  ⟨fun ⟨φ⟩ ↦ Representation.char_iso φ, nonempty_equiv_of_character_eq_of_finite⟩

end MaschkeFiniteGroupRigidity

section GlobalGaloisTraceDetermination

variable {K L E V₁ V₂ : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [Field E] [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]

/-- **Global character rigidity outside a finite bad-prime set `S`** (over any field `E`). -/
theorem character_eq_of_conjClassTrace_eq_outside
    {ρ₁ : Representation E (L ≃ₐ[K] L) V₁} {ρ₂ : Representation E (L ≃ₐ[K] L) V₂}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrace : ∀ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
        conjClassTrace ρ₁ C = conjClassTrace ρ₂ C) : ρ₁.character = ρ₂.character := by
  rw [← conjClassTrace_eq_iff_character_eq]
  exact conjClasses_funext_of_frobeniusPrimeSet_diff hS htrace

/-- Agreement of `conjClassTrace` outside finite `S` implies agreement on all conjugacy classes. -/
theorem conjClassTrace_eq_of_conjClassTrace_eq_outside
    {ρ₁ : Representation E (L ≃ₐ[K] L) V₁} {ρ₂ : Representation E (L ≃ₐ[K] L) V₂}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrace : ∀ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
        conjClassTrace ρ₁ C = conjClassTrace ρ₂ C) : conjClassTrace ρ₁ = conjClassTrace ρ₂ :=
  conjClasses_funext_of_frobeniusPrimeSet_diff hS htrace

end GlobalGaloisTraceDetermination

section GlobalGaloisCharZeroRigidity

variable {K L E V₁ V₂ : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [Field E] [CharZero E]
  [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
  [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]

/-- **Automatic dimension equality** from Frobenius trace agreement outside a finite set `S`. -/
theorem finrank_eq_of_conjClassTrace_eq_outside
    {ρ₁ : Representation E (L ≃ₐ[K] L) V₁} {ρ₂ : Representation E (L ≃ₐ[K] L) V₂}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrace : ∀ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
        conjClassTrace ρ₁ C = conjClassTrace ρ₂ C) : Module.finrank E V₁ = Module.finrank E V₂ :=
  finrank_eq_of_character_eq (character_eq_of_conjClassTrace_eq_outside hS htrace)

/-- **Unconditional `charpoly` rigidity across all of `Gal(L/K)`** (including ramified inertia
elements, without assuming semisimplicity). -/
theorem charpoly_eq_of_conjClassTrace_eq_outside
    {ρ₁ : Representation E (L ≃ₐ[K] L) V₁} {ρ₂ : Representation E (L ≃ₐ[K] L) V₂}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrace : ∀ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
        conjClassTrace ρ₁ C = conjClassTrace ρ₂ C)
    (σ : L ≃ₐ[K] L) : (ρ₁ σ).charpoly = (ρ₂ σ).charpoly :=
  charpoly_eq_of_character_eq (character_eq_of_conjClassTrace_eq_outside hS htrace) σ

/-- Class-level `conjClassCharpoly` equality from Frobenius trace agreement outside finite `S`. -/
theorem conjClassCharpoly_eq_of_conjClassTrace_eq_outside
    {ρ₁ : Representation E (L ≃ₐ[K] L) V₁} {ρ₂ : Representation E (L ≃ₐ[K] L) V₂}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrace : ∀ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
        conjClassTrace ρ₁ C = conjClassTrace ρ₂ C) : conjClassCharpoly ρ₁ = conjClassCharpoly ρ₂ :=
  (conjClassCharpoly_eq_iff_forall_charpoly_eq ρ₁ ρ₂).mpr
    (charpoly_eq_of_conjClassTrace_eq_outside hS htrace)

/-- Determinant rigidity across all of `Gal(L/K)` from Frobenius trace agreement outside `S`. -/
theorem det_eq_of_conjClassTrace_eq_outside
    {ρ₁ : Representation E (L ≃ₐ[K] L) V₁} {ρ₂ : Representation E (L ≃ₐ[K] L) V₂}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrace : ∀ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
        conjClassTrace ρ₁ C = conjClassTrace ρ₂ C)
    (σ : L ≃ₐ[K] L) : LinearMap.det (ρ₁ σ) = LinearMap.det (ρ₂ σ) :=
  det_eq_of_linearMap_charpoly_eq (charpoly_eq_of_conjClassTrace_eq_outside hS htrace σ)

/-- **Global Brauer–Nesbitt rigidity (semisimple hypothesis form).** -/
theorem nonempty_equiv_of_conjClassTrace_eq_outside_of_isSemisimple
    (ρ₁ : Representation E (L ≃ₐ[K] L) V₁) (ρ₂ : Representation E (L ≃ₐ[K] L) V₂)
    [ρ₁.IsSemisimpleRepresentation] [ρ₂.IsSemisimpleRepresentation]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrace : ∀ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
        conjClassTrace ρ₁ C = conjClassTrace ρ₂ C) : Nonempty (ρ₁.Equiv ρ₂) :=
  Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρ₁ ρ₂
    (character_eq_of_conjClassTrace_eq_outside hS htrace)

/-- **Unconditional Chebotarev–Brauer–Nesbitt–Maschke rigidity.** -/
theorem nonempty_equiv_of_conjClassTrace_eq_outside
    {ρ₁ : Representation E (L ≃ₐ[K] L) V₁} {ρ₂ : Representation E (L ≃ₐ[K] L) V₂}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrace : ∀ C : ConjClasses (L ≃ₐ[K] L),
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
        conjClassTrace ρ₁ C = conjClassTrace ρ₂ C) : Nonempty (ρ₁.Equiv ρ₂) :=
  nonempty_equiv_of_character_eq_of_finite (character_eq_of_conjClassTrace_eq_outside hS htrace)

/-- **Artin-symbol prime-by-prime rigidity** away from a finite bad-prime set `S`. -/
theorem nonempty_equiv_of_artinSymbol_trace_eq_outside
    {ρ₁ : Representation E (L ≃ₐ[K] L) V₁} {ρ₂ : Representation E (L ≃ₐ[K] L) V₂}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (htrace : ∀ (𝔭 : HeightOneSpectrum (𝓞 K))
      (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q),
      𝔭 ∉ S → conjClassTrace ρ₁ (NumberField.artinSymbol 𝔭.asIdeal hur) =
        conjClassTrace ρ₂ (NumberField.artinSymbol 𝔭.asIdeal hur)) : Nonempty (ρ₁.Equiv ρ₂) :=
  nonempty_equiv_of_character_eq_of_finite
    ((conjClassTrace_eq_iff_character_eq ρ₁ ρ₂).mp
      (conjClasses_funext_of_artinSymbol_outside hS htrace))

/-- **Full iff characterization via good Frobenius traces.** -/
theorem nonempty_equiv_iff_conjClassTrace_eq_outside
    (ρ₁ : Representation E (L ≃ₐ[K] L) V₁) (ρ₂ : Representation E (L ≃ₐ[K] L) V₂)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    Nonempty (ρ₁.Equiv ρ₂) ↔
      ∀ C : ConjClasses (L ≃ₐ[K] L),
        (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
          conjClassTrace ρ₁ C = conjClassTrace ρ₂ C :=
  ⟨fun ⟨φ⟩ C _ ↦ congrFun (conjClassTrace_eq_of_equiv φ) C,
    nonempty_equiv_of_conjClassTrace_eq_outside hS⟩

/-- **Full iff characterization via good Frobenius characteristic polynomials.** -/
theorem nonempty_equiv_iff_conjClassCharpoly_eq_outside
    (ρ₁ : Representation E (L ≃ₐ[K] L) V₁) (ρ₂ : Representation E (L ≃ₐ[K] L) V₂)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    Nonempty (ρ₁.Equiv ρ₂) ↔
      ∀ C : ConjClasses (L ≃ₐ[K] L),
        (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
          conjClassCharpoly ρ₁ C = conjClassCharpoly ρ₂ C := by
  rw [nonempty_equiv_iff_conjClassTrace_eq_outside ρ₁ ρ₂ hS]
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ conjClassTrace_eq_of_conjClassCharpoly_eq_at (h C hC)⟩
  exact congrFun (conjClassCharpoly_eq_of_conjClassTrace_eq_outside hS h) C

/-- **Positive-Density Frobenius Disagreement Dichotomy.** Either `Nonempty (ρ₁.Equiv ρ₂)`, or
`IsEmpty (ρ₁.Equiv ρ₂)` and some conjugacy class `C` separates `conjClassTrace ρ₁ C` from
`conjClassTrace ρ₂ C` on the infinite set `frobeniusPrimeSet K L C \ S` of strictly positive
Dirichlet density `#C / #Gal(L/K) ≥ 1 / #Gal(L/K) > 0`. -/
theorem equiv_or_exists_positive_density_frobeniusTrace_ne
    (ρ₁ : Representation E (L ≃ₐ[K] L) V₁) (ρ₂ : Representation E (L ≃ₐ[K] L) V₂)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    Nonempty (ρ₁.Equiv ρ₂) ∨
      (IsEmpty (ρ₁.Equiv ρ₂) ∧
        ∃ C : ConjClasses (L ≃ₐ[K] L),
          conjClassTrace ρ₁ C ≠ conjClassTrace ρ₂ C ∧
          (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Infinite ∧
          NumberField.Set.HasDirichletDensity
            (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S)
            ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) ∧
          1 / (Nat.card (L ≃ₐ[K] L) : ℝ) ≤
            (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) ∧
          0 < (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  rcases isEmpty_or_nonempty (ρ₁.Equiv ρ₂) with hemp | hne
  · right
    refine ⟨hemp, ?_⟩
    by_contra hall
    have htr : ∀ C : ConjClasses (L ≃ₐ[K] L),
        (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Nonempty →
          conjClassTrace ρ₁ C = conjClassTrace ρ₂ C := by
      intro C _
      by_contra hneC
      exact hall ⟨C, hneC,
        infinite_frobeniusPrimeSet_diff (K := K) (L := L) C hS,
        hasDirichletDensity_frobeniusPrimeSet_diff (K := K) (L := L) C hS,
        one_div_card_le_frobeniusDensityRatio K L C,
        frobeniusDensityRatio_pos K L C⟩
    obtain ⟨φ⟩ := nonempty_equiv_of_conjClassTrace_eq_outside hS htr
    exact hemp.false φ
  · exact Or.inl hne

/-- Direct positive-density disagreement witness when `IsEmpty (ρ₁.Equiv ρ₂)`. -/
theorem exists_positive_density_frobeniusTrace_ne_of_isEmpty_equiv
    (ρ₁ : Representation E (L ≃ₐ[K] L) V₁) (ρ₂ : Representation E (L ≃ₐ[K] L) V₂)
    [hemp : IsEmpty (ρ₁.Equiv ρ₂)] {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ C : ConjClasses (L ≃ₐ[K] L),
      conjClassTrace ρ₁ C ≠ conjClassTrace ρ₂ C ∧
      (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S).Infinite ∧
      NumberField.Set.HasDirichletDensity
        (NumberField.Chebotarev.frobeniusPrimeSet K L C \ S)
        ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) ∧
      0 < (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) := by
  rcases equiv_or_exists_positive_density_frobeniusTrace_ne ρ₁ ρ₂ hS with
    ⟨⟨φ⟩⟩ | ⟨_, C, h1, h2, h3, _, h5⟩
  · exact (hemp.false φ).elim
  · exact ⟨C, h1, h2, h3, h5⟩

end GlobalGaloisCharZeroRigidity

/-! ### Section 5: Concrete `0`-Axiom Ground Producers and Sharpness Counterexamples -/

section RationalNumberFieldGroundWitnesses

/-- **Ground Producer 1**: `n`-dimensional trivial representation of `Gal(ℚ/ℚ)` on `Fin n → ℚ`. -/
def ratGaloisTrivialRep (n : ℕ) : Representation ℚ (ℚ ≃ₐ[ℚ] ℚ) (Fin n → ℚ) := 1

/-- `conjClassTrace` of `ratGaloisTrivialRep n` equals `(n : ℚ)`. -/
@[scoped simp] theorem conjClassTrace_ratGaloisTrivialRep (n : ℕ) (C : ConjClasses (ℚ ≃ₐ[ℚ] ℚ)) :
    conjClassTrace (ratGaloisTrivialRep n) C = (n : ℚ) := by
  have hsub : Subsingleton (ConjClasses (ℚ ≃ₐ[ℚ] ℚ)) := Quot.Subsingleton
  rw [Subsingleton.elim C 1, conjClassTrace_one, Module.finrank_fin_fun]

/-- `conjClassCharpoly` of `ratGaloisTrivialRep n` equals `(X - 1) ^ n`. -/
@[scoped simp] theorem conjClassCharpoly_ratGaloisTrivialRep (n : ℕ)
    (C : ConjClasses (ℚ ≃ₐ[ℚ] ℚ)) :
    conjClassCharpoly (ratGaloisTrivialRep n) C = (Polynomial.X - 1) ^ n := by
  have hsub : Subsingleton (ConjClasses (ℚ ≃ₐ[ℚ] ℚ)) := Quot.Subsingleton
  rw [Subsingleton.elim C 1, conjClassCharpoly_one, Module.finrank_fin_fun]

/-- Concrete prime supply over `ℚ / ℚ` outside any finite bad-prime set `S`. -/
theorem ratGalois_prime_supply_outside_finite {S : Set (HeightOneSpectrum (𝓞 ℚ))} (hS : S.Finite) :
    (NumberField.Chebotarev.frobeniusPrimeSet ℚ ℚ 1 \ S).Infinite ∧
      NumberField.Set.HasDirichletDensity
        (NumberField.Chebotarev.frobeniusPrimeSet ℚ ℚ 1 \ S) 1 := by
  refine ⟨infinite_splitCompletely_diff hS, ?_⟩
  have hdens := hasDirichletDensity_splitCompletely_diff (K := ℚ) (L := ℚ) hS
  have hcard : Nat.card (ℚ ≃ₐ[ℚ] ℚ) = 1 := Nat.card_unique
  rwa [hcard, Nat.cast_one, div_one] at hdens

/-- Ground specialization at `S = ∅` over `ℚ / ℚ`. -/
theorem ratGalois_prime_supply_empty_bad_set :
    (NumberField.Chebotarev.frobeniusPrimeSet ℚ ℚ 1 \ ∅).Infinite ∧
      NumberField.Set.HasDirichletDensity (NumberField.Chebotarev.frobeniusPrimeSet ℚ ℚ 1 \ ∅) 1 :=
  ratGalois_prime_supply_outside_finite Set.finite_empty

/-- Coordinate-swap linear equivalence on `Fin 2 → ℚ`. -/
def ratSwapLinearEquiv : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap 0 1)

/-- **Ground Producer 2**: Conjugated `Gal(ℚ/ℚ)` representation on `Fin 2 → ℚ`. -/
def ratGaloisSwappedRep : Representation ℚ (ℚ ≃ₐ[ℚ] ℚ) (Fin 2 → ℚ) where
  toFun _ := ratSwapLinearEquiv.conj LinearMap.id
  map_one' := by
    ext v i
    simp [ratSwapLinearEquiv, LinearEquiv.conj_apply]
  map_mul' _ _ := by
    ext v i
    simp [ratSwapLinearEquiv, LinearEquiv.conj_apply]

/-- Global Chebotarev–Maschke rigidity witnessed on `ratGaloisTrivialRep 2` and
`ratGaloisSwappedRep` away from any finite bad-prime set `S`. -/
theorem nonempty_equiv_ratGaloisTrivialRep_swapped {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hS : S.Finite) : Nonempty ((ratGaloisTrivialRep 2).Equiv ratGaloisSwappedRep) := by
  refine nonempty_equiv_of_conjClassTrace_eq_outside hS fun C _ ↦ ?_
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
  rw [conjClassTrace_ratGaloisTrivialRep, conjClassTrace_mk, Representation.character]
  have hid : ratGaloisSwappedRep σ = LinearMap.id := by
    ext v i
    simp [ratGaloisSwappedRep, ratSwapLinearEquiv, LinearEquiv.conj_apply]
  rw [hid, LinearMap.trace_id, Module.finrank_fin_fun]

/-- **Ground Producer 3**: Concrete positive-density disagreement over `ℚ / ℚ` between
`ratGaloisTrivialRep 1` and `ratGaloisTrivialRep 2`. -/
theorem ratGalois_positive_density_disagreement_one_two {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hS : S.Finite) :
    IsEmpty ((ratGaloisTrivialRep 1).Equiv (ratGaloisTrivialRep 2)) ∧
      conjClassTrace (ratGaloisTrivialRep 1) 1 ≠ conjClassTrace (ratGaloisTrivialRep 2) 1 ∧
      (NumberField.Chebotarev.frobeniusPrimeSet ℚ ℚ 1 \ S).Infinite ∧
      NumberField.Set.HasDirichletDensity
        (NumberField.Chebotarev.frobeniusPrimeSet ℚ ℚ 1 \ S) 1 := by
  have hemp : IsEmpty ((ratGaloisTrivialRep 1).Equiv (ratGaloisTrivialRep 2)) := by
    refine ⟨fun φ ↦ ?_⟩
    have hdim := φ.toLinearEquiv.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hdim
    omega
  have hneq : conjClassTrace (ratGaloisTrivialRep 1) 1 ≠
      conjClassTrace (ratGaloisTrivialRep 2) 1 := by
    rw [conjClassTrace_ratGaloisTrivialRep, conjClassTrace_ratGaloisTrivialRep]
    norm_num
  obtain ⟨hinf, hdens⟩ := ratGalois_prime_supply_outside_finite hS
  exact ⟨hemp, hneq, hinf, hdens⟩

end RationalNumberFieldGroundWitnesses

section FiniteGroupOmittedFiberSharpness

/-- Multiplicative sign character `Multiplicative (ZMod 2) →* ℤˣ`. -/
def zmod2SignUnitsHom : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := (-1 : ℤˣ) ^ (Multiplicative.toAdd g).val
  map_one' := by decide
  map_mul' := by decide

/-- Trivial `1`-dimensional representation of `Multiplicative (ZMod 2)` over `ℚ`. -/
def zmod2TrivialRep : Representation ℚ (Multiplicative (ZMod 2)) (Fin 1 → ℚ) := 1

/-- **Ground Producer 4**: Sign representation of `Multiplicative (ZMod 2)` on `Fin 1 → ℚ`. -/
def zmod2SignRep : Representation ℚ (Multiplicative (ZMod 2)) (Fin 1 → ℚ) where
  toFun g := (((zmod2SignUnitsHom g : ℤˣ) : ℤ) : ℚ) • LinearMap.id
  map_one' := by
    ext v i
    simp
  map_mul' a b := by
    ext v i
    simp [map_mul]
    ring

/-- Prime-index parity model mapping `n : ℕ` into `ConjClasses (Multiplicative (ZMod 2))`. -/
def zmod2ParityFibers (C : ConjClasses (Multiplicative (ZMod 2))) : Set ℕ :=
  {n : ℕ | ConjClasses.mk (Multiplicative.ofAdd (n : ZMod 2)) = C}

private lemma trace_smul_id_fin_one (c : ℚ) :
    LinearMap.trace ℚ (Fin 1 → ℚ) (c • LinearMap.id) = c := by
  rw [map_smul, LinearMap.trace_id, Module.finrank_fin_fun, Nat.cast_one, smul_eq_mul, mul_one]

/-- Every parity fiber in `ℕ` remains nonempty after removing any finite set `S : Set ℕ`. -/
theorem zmod2ParityFibers_diff_nonempty_of_finite {S : Set ℕ} (hS : S.Finite)
    (C : ConjClasses (Multiplicative (ZMod 2))) :
    (zmod2ParityFibers C \ S).Nonempty := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  let r : ℕ := (Multiplicative.toAdd g).val
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + r) := by
    intro a b hk
    dsimp only at hk
    omega
  have hsub : (Set.range fun k : ℕ ↦ 2 * k + r) ⊆
      zmod2ParityFibers (ConjClasses.mk g) := by
    rintro _ ⟨k, rfl⟩
    change ConjClasses.mk (Multiplicative.ofAdd ((2 * k + r : ℕ) : ZMod 2)) = ConjClasses.mk g
    congr 1
    have hcast : ((2 * k + r : ℕ) : ZMod 2) = Multiplicative.toAdd g := by
      push_cast
      have htwo : (2 : ZMod 2) = 0 := rfl
      rw [htwo, zero_mul, zero_add, ZMod.natCast_zmod_val]
    rw [hcast, ofAdd_toAdd]
  exact (((Set.infinite_range_of_injective hinj).mono hsub).sdiff hS).nonempty

/-- **Cyclic order-`2` omitted-fiber sharpness** when `S = {n | Odd n}` discards a full class. -/
theorem zmod2_omitted_fiber_sharpness :
    let S : Set ℕ := {n : ℕ | Odd n}
    (zmod2ParityFibers 1 \ S).Infinite ∧
      (∀ C : ConjClasses (Multiplicative (ZMod 2)),
        (zmod2ParityFibers C \ S).Nonempty →
          conjClassTrace zmod2TrivialRep C = conjClassTrace zmod2SignRep C ∧
            conjClassCharpoly zmod2TrivialRep C = conjClassCharpoly zmod2SignRep C) ∧
      IsEmpty (zmod2TrivialRep.Equiv zmod2SignRep) ∧
      (zmod2TrivialRep (Multiplicative.ofAdd 1)).charpoly ≠
        (zmod2SignRep (Multiplicative.ofAdd 1)).charpoly := by
  intro S
  have hinf1 : (zmod2ParityFibers 1 \ S).Infinite := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := by
      intro a b h
      dsimp only at h
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · change ConjClasses.mk (Multiplicative.ofAdd ((2 * k : ℕ) : ZMod 2)) = 1
      rw [Nat.cast_mul, ConjClasses.one_eq_mk_one, ZMod.natCast_self, zero_mul, ofAdd_zero]
    · change ¬ Odd (2 * k)
      rw [Nat.not_odd_iff_even]
      exact ⟨k, by ring⟩
  have hagree : ∀ C : ConjClasses (Multiplicative (ZMod 2)),
      (zmod2ParityFibers C \ S).Nonempty →
        conjClassTrace zmod2TrivialRep C = conjClassTrace zmod2SignRep C ∧
          conjClassCharpoly zmod2TrivialRep C = conjClassCharpoly zmod2SignRep C := by
    rintro C ⟨n, hnC, hnS⟩
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnS
    have hC1 : C = 1 := by
      rw [← hnC, ConjClasses.one_eq_mk_one]
      congr 1
      have hcast : ((k + k : ℕ) : ZMod 2) = 0 := by
        rw [← two_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [hcast, ofAdd_zero]
    rw [hC1, conjClassTrace_one, conjClassTrace_one, conjClassCharpoly_one, conjClassCharpoly_one]
    exact ⟨rfl, rfl⟩
  have htr_ne : (zmod2TrivialRep (Multiplicative.ofAdd 1)).charpoly ≠
      (zmod2SignRep (Multiplicative.ofAdd 1)).charpoly := by
    intro hcp
    have htr := trace_eq_of_linearMap_charpoly_eq hcp
    have htr1 : LinearMap.trace ℚ (Fin 1 → ℚ) (zmod2TrivialRep (Multiplicative.ofAdd 1)) = 1 := by
      change LinearMap.trace ℚ (Fin 1 → ℚ) LinearMap.id = 1
      rw [LinearMap.trace_id, Module.finrank_fin_fun, Nat.cast_one]
    have htr2 : LinearMap.trace ℚ (Fin 1 → ℚ) (zmod2SignRep (Multiplicative.ofAdd 1)) = -1 := by
      change LinearMap.trace ℚ (Fin 1 → ℚ)
        ((((zmod2SignUnitsHom (Multiplicative.ofAdd 1) : ℤˣ) : ℤ) : ℚ) • LinearMap.id) = -1
      have hval : zmod2SignUnitsHom (Multiplicative.ofAdd 1) = -1 := by decide
      rw [hval]
      simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] using
        trace_smul_id_fin_one (-1 : ℚ)
    linarith
  exact ⟨hinf1, hagree, ⟨fun φ ↦ htr_ne (charpoly_eq_of_equiv φ (Multiplicative.ofAdd 1))⟩,
    htr_ne⟩

/-- Trivial `1`-dimensional representation of `Equiv.Perm (Fin 3)` over `ℚ`. -/
def permFin3TrivialRep : Representation ℚ (Equiv.Perm (Fin 3)) (Fin 1 → ℚ) := 1

/-- **Ground Producer 5**: Alternating sign representation of `Equiv.Perm (Fin 3)` on
`Fin 1 → ℚ`. -/
def permFin3SignRep : Representation ℚ (Equiv.Perm (Fin 3)) (Fin 1 → ℚ) where
  toFun σ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) • LinearMap.id
  map_one' := by
    ext v i
    simp
  map_mul' σ τ := by
    ext v i
    simp [map_mul]
    ring

/-- Concrete `3`-cycle `swap 0 1 * swap 1 2` in `Equiv.Perm (Fin 3)`. -/
def permFin3ThreeCycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Concrete transposition `swap 0 1` in `Equiv.Perm (Fin 3)`. -/
def permFin3Transposition : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private lemma sign_eq_one_of_conjClasses_ne_transposition (σ : Equiv.Perm (Fin 3))
    (hσ : ConjClasses.mk σ ≠ ConjClasses.mk permFin3Transposition) :
    Equiv.Perm.sign σ = 1 := by
  have hall : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = -1 →
      ∃ g : Equiv.Perm (Fin 3), g * τ * g⁻¹ = permFin3Transposition := by
    decide
  by_contra hne1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
  · exact hne1 hpos
  · exact hσ (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr (hall σ hneg)))

/-- **Non-abelian `S₃` transposition-omission sharpness**: agreement on two of the three conjugacy
classes (`1` and `[permFin3ThreeCycle]`) fails to force equivalence when the transposition class is
omitted. -/
theorem permFin3_omitted_transposition_sharpness :
    (1 : ConjClasses (Equiv.Perm (Fin 3))) ≠ ConjClasses.mk permFin3ThreeCycle ∧
      (1 : ConjClasses (Equiv.Perm (Fin 3))) ≠ ConjClasses.mk permFin3Transposition ∧
      ConjClasses.mk permFin3ThreeCycle ≠ ConjClasses.mk permFin3Transposition ∧
      (∀ C : ConjClasses (Equiv.Perm (Fin 3)),
        C ≠ ConjClasses.mk permFin3Transposition →
          conjClassTrace permFin3TrivialRep C = conjClassTrace permFin3SignRep C ∧
            conjClassCharpoly permFin3TrivialRep C = conjClassCharpoly permFin3SignRep C) ∧
      conjClassTrace permFin3TrivialRep (ConjClasses.mk permFin3Transposition) ≠
        conjClassTrace permFin3SignRep (ConjClasses.mk permFin3Transposition) ∧
      IsEmpty (permFin3TrivialRep.Equiv permFin3SignRep) := by
  have h1c : (1 : ConjClasses (Equiv.Perm (Fin 3))) ≠ ConjClasses.mk permFin3ThreeCycle := by
    rw [ConjClasses.one_eq_mk_one]
    intro heq
    have h1 := isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq.symm)
    revert h1
    decide
  have h1t : (1 : ConjClasses (Equiv.Perm (Fin 3))) ≠ ConjClasses.mk permFin3Transposition := by
    rw [ConjClasses.one_eq_mk_one]
    intro heq
    have h1 := isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq.symm)
    revert h1
    decide
  have hct : ConjClasses.mk permFin3ThreeCycle ≠ ConjClasses.mk permFin3Transposition := by
    intro heq
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
    have hsign := congrArg Equiv.Perm.sign hg
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul] at hsign
    revert hsign
    decide
  have hagree : ∀ C : ConjClasses (Equiv.Perm (Fin 3)),
      C ≠ ConjClasses.mk permFin3Transposition →
        conjClassTrace permFin3TrivialRep C = conjClassTrace permFin3SignRep C ∧
          conjClassCharpoly permFin3TrivialRep C = conjClassCharpoly permFin3SignRep C := by
    intro C hCne
    obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
    have hsign : Equiv.Perm.sign σ = 1 := sign_eq_one_of_conjClasses_ne_transposition σ hCne
    have hmap : permFin3SignRep σ = permFin3TrivialRep σ := by
      ext v i
      simp [permFin3SignRep, permFin3TrivialRep, hsign]
    rw [conjClassTrace_mk, conjClassTrace_mk, Representation.character, Representation.character,
      conjClassCharpoly_mk, conjClassCharpoly_mk, hmap]
    exact ⟨rfl, rfl⟩
  have hdisagree : conjClassTrace permFin3TrivialRep (ConjClasses.mk permFin3Transposition) ≠
      conjClassTrace permFin3SignRep (ConjClasses.mk permFin3Transposition) := by
    rw [conjClassTrace_mk, conjClassTrace_mk, Representation.character, Representation.character]
    have htr1 : LinearMap.trace ℚ (Fin 1 → ℚ) (permFin3TrivialRep permFin3Transposition) = 1 := by
      change LinearMap.trace ℚ (Fin 1 → ℚ) LinearMap.id = 1
      rw [LinearMap.trace_id, Module.finrank_fin_fun, Nat.cast_one]
    have hsign_t : Equiv.Perm.sign permFin3Transposition = -1 :=
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
    have htr2 : LinearMap.trace ℚ (Fin 1 → ℚ) (permFin3SignRep permFin3Transposition) = -1 := by
      change LinearMap.trace ℚ (Fin 1 → ℚ)
        ((((Equiv.Perm.sign permFin3Transposition : ℤˣ) : ℤ) : ℚ) • LinearMap.id) = -1
      rw [hsign_t]
      simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] using
        trace_smul_id_fin_one (-1 : ℚ)
    rw [htr1, htr2]
    norm_num
  exact ⟨h1c, h1t, hct, hagree, hdisagree,
    ⟨fun φ ↦ hdisagree (congrFun (conjClassTrace_eq_of_equiv φ)
      (ConjClasses.mk permFin3Transposition))⟩⟩

end FiniteGroupOmittedFiberSharpness

section InfiniteGroupShearSharpness

/-- Upper-triangular unipotent shear matrix `[[1, m], [0, 1]]` over `ℚ` for `m : ℤ`. -/
def intShearMatrix (m : ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => (m : ℚ)
    | 1, 0 => 0
    | 1, 1 => 1

private lemma intShearMatrix_zero : intShearMatrix 0 = 1 := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [intShearMatrix]
    · simp [intShearMatrix]
  · fin_cases j
    · simp [intShearMatrix]
    · simp [intShearMatrix]

private lemma intShearMatrix_add (a b : ℤ) :
    intShearMatrix (a + b) = intShearMatrix a * intShearMatrix b := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [intShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [intShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · fin_cases j
    · simp [intShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [intShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Trivial `2`-dimensional representation of `Multiplicative ℤ` on `Fin 2 → ℚ`. -/
def intTrivialRep2 : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) := 1

/-- **Ground Producer 6**: Non-semisimple unipotent shear representation of `Multiplicative ℤ` on
`Fin 2 → ℚ`. -/
def intUnipotentShearRep : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) where
  toFun m := Matrix.toLin' (intShearMatrix (Multiplicative.toAdd m))
  map_one' := by
    change Matrix.toLin' (intShearMatrix 0) = 1
    rw [intShearMatrix_zero, Matrix.toLin'_one]
    rfl
  map_mul' a b := by
    change Matrix.toLin' (intShearMatrix (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
      Matrix.toLin' (intShearMatrix (Multiplicative.toAdd a)) *
        Matrix.toLin' (intShearMatrix (Multiplicative.toAdd b))
    rw [intShearMatrix_add, Matrix.toLin'_mul]
    rfl

/-- **Sharpness of Maschke semisimplicity vs. unconditional Newton `charpoly` equality** on
`Multiplicative ℤ` over `ℚ`. -/
theorem int_unipotent_shear_sharpness :
    intTrivialRep2.character = intUnipotentShearRep.character ∧
      (∀ m : Multiplicative ℤ,
        (intTrivialRep2 m).charpoly = (intUnipotentShearRep m).charpoly ∧
          (intUnipotentShearRep m).charpoly = (Polynomial.X - 1) ^ 2) ∧
      IsEmpty (intTrivialRep2.Equiv intUnipotentShearRep) := by
  have hchar : intTrivialRep2.character = intUnipotentShearRep.character := by
    funext m
    rw [Representation.character, Representation.character]
    have htr1 : LinearMap.trace ℚ (Fin 2 → ℚ) (intTrivialRep2 m) = 2 := by
      change LinearMap.trace ℚ (Fin 2 → ℚ) LinearMap.id = 2
      rw [LinearMap.trace_id, Module.finrank_fin_fun]
      norm_num
    have htr2 : LinearMap.trace ℚ (Fin 2 → ℚ) (intUnipotentShearRep m) = 2 := by
      change LinearMap.trace ℚ (Fin 2 → ℚ)
        (Matrix.toLin' (intShearMatrix (Multiplicative.toAdd m))) = 2
      rw [Matrix.trace_toLin'_eq, Matrix.trace, Fin.sum_univ_two]
      simp [intShearMatrix]
      norm_num
    rw [htr1, htr2]
  have hcp : ∀ m : Multiplicative ℤ,
      (intTrivialRep2 m).charpoly = (intUnipotentShearRep m).charpoly ∧
        (intUnipotentShearRep m).charpoly = (Polynomial.X - 1) ^ 2 := by
    intro m
    have heq := charpoly_eq_of_character_eq hchar m
    have htriv : (intTrivialRep2 m).charpoly = (Polynomial.X - 1) ^ 2 := by
      change (1 : Module.End ℚ (Fin 2 → ℚ)).charpoly = (Polynomial.X - 1) ^ 2
      rw [LinearMap.charpoly_one, Module.finrank_fin_fun]
    exact ⟨heq, heq.symm.trans htriv⟩
  have hemp : IsEmpty (intTrivialRep2.Equiv intUnipotentShearRep) := by
    refine ⟨fun φ ↦ ?_⟩
    let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
    let e₁ : Fin 2 → ℚ := Pi.single 1 1
    have hconj := congrFun (LinearMap.congr_fun (φ.conj_apply_self g₁) e₁) 0
    have hlhs : (φ.toLinearEquiv.conj (intTrivialRep2 g₁)) e₁ 0 = 0 := by
      change (φ.toLinearEquiv.conj LinearMap.id) e₁ 0 = 0
      rw [LinearEquiv.conj_apply_apply, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
      simp [e₁]
    have hrhs : intUnipotentShearRep g₁ e₁ 0 = 1 := by
      change Matrix.mulVec (intShearMatrix 1) e₁ 0 = 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, intShearMatrix, e₁]
    rw [hlhs, hrhs] at hconj
    norm_num at hconj
  exact ⟨hchar, hcp, hemp⟩

end InfiniteGroupShearSharpness

end ChebotarevFrobeniusRigidity
