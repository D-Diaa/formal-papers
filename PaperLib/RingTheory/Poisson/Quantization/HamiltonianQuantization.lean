module

public import PaperLib.Algebra.QuantizationMomentumMap.Basic
public import PaperLib.RingTheory.Poisson.Quantization.FilteredQuantization
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Hamiltonian Quantizations, Comomentum Kernels, and Central Uniqueness

This module develops the theory of Hamiltonian quantizations of `ℕ`-graded commutative Poisson
`R`-algebras `(A, 𝒜, B_P)` of homogeneous bracket degree `-d` (`1 ≤ d`) with respect to a Lie
`R`-algebra `L`, built on `Algebra.Filtration.FilteredQuantization`
(`PaperLib.RingTheory.Poisson.Quantization.FilteredQuantization`) and
`LieHom.IsQuantumMomentumMap` (`PaperLib.Algebra.QuantizationMomentumMap.Basic`).

All results are proved under standard Lean axioms.

## Main declarations

- `Algebra.Filtration.HamiltonianQuantization`,
  `Algebra.Filtration.HamiltonianQuantization.envelopingMap`,
  `Algebra.Filtration.HamiltonianQuantization.comomentKernel`,
  `Algebra.Filtration.HamiltonianQuantization.comomentKernel_isCompletelyPrime_of_isDomain`,
  `Algebra.Filtration.HamiltonianQuantizationEquiv`,
  `Algebra.Filtration.HamiltonianQuantization.comomentKernel_eq_of_equiv`,
  `Algebra.Filtration.HamiltonianQuantization.Isomorphic`,
  `Algebra.Filtration.HamiltonianQuantization.isomorphic_equivalence`.
- `Algebra.Filtration.comomentMap_sub_mem_center`,
  `Algebra.Filtration.comomentMap_eq_on_lie`,
  `Algebra.Filtration.comomentMapDiffCenter`,
  `Algebra.Filtration.comomentMapDiffCharacter`,
  `Algebra.Filtration.eq_comomentMapDiffCharacter`,
  `Algebra.Filtration.existsUnique_comomentMapDiffCharacter_of_field`.
- `Algebra.Filtration.HamiltonianQuantization.ofGradedAlgebra`,
  `Algebra.Filtration.nonempty_hamiltonianQuantization_mvPolynomial`.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Algebra.Filtration

/-! ### Section 1: Hamiltonian quantizations, comomentum kernels, and equivalences -/

section HamiltonianQuantization

universe u uL v w w₁ w₂ w₃

/-- A **Hamiltonian quantization** of `(A, 𝒜, B_P, d)` with respect to a Lie `R`-algebra `L`: a
filtered quantization equipped with a filtered Lie algebra action by `R`-derivations
`derivationAction : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R Carrier` and a quantum comomentum map
`comomentMap : L →ₗ⁅R⁆ Carrier` landing in filtration degree `d` that implements
`derivationAction` via inner commutators. -/
structure HamiltonianQuantization (R : Type u) (L : Type uL) (A : Type v) [CommRing R]
    [LieRing L] [LieAlgebra R L] [CommRing A] [_root_.Algebra R A]
    (𝒜 : ℕ → Submodule R A) [DirectSum.Decomposition 𝒜] (B_P : A →ₗ[R] A →ₗ[R] A) (d : ℕ) :
    Type (max u uL v (w + 1)) extends FilteredQuantization.{u, v, w} R A 𝒜 B_P d where
  /-- Lie algebra action of `L` by `R`-derivations on `Carrier`. -/
  derivationAction : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R Carrier
  /-- Every derivation `derivationAction ξ` preserves each filtration step. -/
  derivation_filtered : ∀ (ξ : L) (n : ℕ) ⦃a : Carrier⦄,
    a ∈ filtration n → (derivationAction ξ : Module.End R Carrier) a ∈ filtration n
  /-- Quantum comomentum map `L →ₗ⁅R⁆ Carrier`. -/
  comomentMap : L →ₗ⁅R⁆ Carrier
  /-- The image of the quantum comomentum map lies in filtration degree `d`. -/
  comomentMap_mem : ∀ ξ : L, comomentMap ξ ∈ filtration d
  /-- `comomentMap` implements `derivationAction` via inner commutators. -/
  isQuantumMomentum : comomentMap.IsQuantumMomentumMap derivationAction

namespace HamiltonianQuantization

variable {R : Type u} {L : Type uL} {A : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  [CommRing A] [_root_.Algebra R A] {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜]
  {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}

/-- Associative lift `U(L) →ₐ[R] Q.Carrier` of the quantum comomentum map `Q.comomentMap`. -/
noncomputable def envelopingMap (Q : HamiltonianQuantization.{u, uL, v, w} R L A 𝒜 B_P d) :
    UniversalEnvelopingAlgebra R L →ₐ[R] Q.Carrier :=
  UniversalEnvelopingAlgebra.lift R Q.comomentMap

/-- Definitional unfolding of `HamiltonianQuantization.envelopingMap`. -/
theorem envelopingMap_def (Q : HamiltonianQuantization.{u, uL, v, w} R L A 𝒜 B_P d) :
    Q.envelopingMap = UniversalEnvelopingAlgebra.lift R Q.comomentMap := by rfl

/-- On Lie algebra generators `UniversalEnvelopingAlgebra.ι R ξ`, `Q.envelopingMap` recovers
`Q.comomentMap ξ`. -/
@[grind =]
theorem envelopingMap_ι (Q : HamiltonianQuantization.{u, uL, v, w} R L A 𝒜 B_P d) (ξ : L) :
    Q.envelopingMap (UniversalEnvelopingAlgebra.ι R ξ) = Q.comomentMap ξ :=
  UniversalEnvelopingAlgebra.lift_ι_apply R Q.comomentMap ξ

/-- `Q.envelopingMap` is an enveloping momentum map for `Q.derivationAction`. -/
@[simp]
theorem isEnvelopingMomentumMap (Q : HamiltonianQuantization.{u, uL, v, w} R L A 𝒜 B_P d) :
    Q.envelopingMap.IsEnvelopingMomentumMap Q.derivationAction :=
  (AlgHom.isEnvelopingMomentumMap_lift_iff Q.derivationAction Q.comomentMap).mpr Q.isQuantumMomentum

/-- Two-sided kernel ideal `ker (Q.envelopingMap) ⊆ U(L)` of the quantum comomentum map. -/
noncomputable def comomentKernel (Q : HamiltonianQuantization.{u, uL, v, w} R L A 𝒜 B_P d) :
    TwoSidedIdeal (UniversalEnvelopingAlgebra R L) :=
  TwoSidedIdeal.ker Q.envelopingMap.toRingHom

/-- Definitional unfolding of `HamiltonianQuantization.comomentKernel`. -/
theorem comomentKernel_def (Q : HamiltonianQuantization.{u, uL, v, w} R L A 𝒜 B_P d) :
    Q.comomentKernel = TwoSidedIdeal.ker Q.envelopingMap.toRingHom := by rfl

/-- An element `u : U(L)` belongs to `Q.comomentKernel` iff `Q.envelopingMap u = 0`. -/
@[simp, grind =]
theorem mem_comomentKernel_iff (Q : HamiltonianQuantization.{u, uL, v, w} R L A 𝒜 B_P d)
    (u : UniversalEnvelopingAlgebra R L) :
    u ∈ Q.comomentKernel ↔ Q.envelopingMap u = 0 :=
  TwoSidedIdeal.mem_ker Q.envelopingMap.toRingHom

/-- Whenever `Q.Carrier` is an integral domain, `Q.comomentKernel` is a completely prime two-sided
ideal of `U(L)`. -/
theorem comomentKernel_isCompletelyPrime_of_isDomain
    (Q : HamiltonianQuantization.{u, uL, v, w} R L A 𝒜 B_P d) [IsDomain Q.Carrier] :
    Q.comomentKernel.IsCompletelyPrime := by
  rw [TwoSidedIdeal.isCompletelyPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : (1 : UniversalEnvelopingAlgebra R L) ∈ Q.comomentKernel := by
      rw [htop]; exact TwoSidedIdeal.mem_top _
    rw [mem_comomentKernel_iff, map_one] at h1
    exact one_ne_zero h1
  · rw [mem_comomentKernel_iff, map_mul, mul_eq_zero] at hab
    simpa only [mem_comomentKernel_iff] using hab

end HamiltonianQuantization

/-- An **equivalence of Hamiltonian quantizations** between `Q₁` and `Q₂`: a
`FilteredQuantizationEquiv` intertwining the quantum comomentum maps. -/
structure HamiltonianQuantizationEquiv {R : Type u} {L : Type uL} {A : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] [CommRing A] [_root_.Algebra R A]
    {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜] {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}
    (Q₁ : HamiltonianQuantization.{u, uL, v, w₁} R L A 𝒜 B_P d)
    (Q₂ : HamiltonianQuantization.{u, uL, v, w₂} R L A 𝒜 B_P d) :
    Type (max u uL v w₁ w₂) extends
    FilteredQuantizationEquiv Q₁.toFilteredQuantization Q₂.toFilteredQuantization where
  /-- Intertwining of the quantum comomentum maps. -/
  map_comomentMap : ∀ ξ : L, toAlgEquiv (Q₁.comomentMap ξ) = Q₂.comomentMap ξ

namespace HamiltonianQuantizationEquiv

variable {R : Type u} {L : Type uL} {A : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  [CommRing A] [_root_.Algebra R A] {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜]
  {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}
  {Q₁ : HamiltonianQuantization.{u, uL, v, w₁} R L A 𝒜 B_P d}
  {Q₂ : HamiltonianQuantization.{u, uL, v, w₂} R L A 𝒜 B_P d}
  {Q₃ : HamiltonianQuantization.{u, uL, v, w₃} R L A 𝒜 B_P d}

/-- Extensionality for `HamiltonianQuantizationEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : HamiltonianQuantizationEquiv Q₁ Q₂}
    (h : ∀ x : Q₁.Carrier, e₁.toAlgEquiv x = e₂.toAlgEquiv x) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; exact FilteredQuantizationEquiv.ext h

/-- Any `HamiltonianQuantizationEquiv` automatically intertwines the derivation actions. -/
theorem map_derivationAction (e : HamiltonianQuantizationEquiv Q₁ Q₂) (ξ : L) (a : Q₁.Carrier) :
    e.toAlgEquiv ((Q₁.derivationAction ξ : Module.End R Q₁.Carrier) a) =
      (Q₂.derivationAction ξ : Module.End R Q₂.Carrier) (e.toAlgEquiv a) := by
  rw [← Q₁.isQuantumMomentum.mul_sub_mul ξ a, map_sub, map_mul, map_mul, e.map_comomentMap ξ,
    Q₂.isQuantumMomentum.mul_sub_mul ξ (e.toAlgEquiv a)]

/-- Reflexivity of `HamiltonianQuantizationEquiv`. -/
def refl (Q : HamiltonianQuantization.{u, uL, v, w} R L A 𝒜 B_P d) :
    HamiltonianQuantizationEquiv Q Q where
  toFilteredQuantizationEquiv := FilteredQuantizationEquiv.refl Q.toFilteredQuantization
  map_comomentMap _ := by simp

/-- The underlying equivalence of `HamiltonianQuantizationEquiv.refl` is `AlgEquiv.refl`. -/
@[simp, grind =]
theorem refl_toAlgEquiv (Q : HamiltonianQuantization.{u, uL, v, w} R L A 𝒜 B_P d) :
    (refl Q).toAlgEquiv = AlgEquiv.refl :=
  FilteredQuantizationEquiv.refl_toAlgEquiv Q.toFilteredQuantization

/-- Symmetry (inverse) of `HamiltonianQuantizationEquiv`. -/
def symm (e : HamiltonianQuantizationEquiv Q₁ Q₂) : HamiltonianQuantizationEquiv Q₂ Q₁ where
  toFilteredQuantizationEquiv := e.toFilteredQuantizationEquiv.symm
  map_comomentMap ξ := e.toAlgEquiv.injective <| by
    rw [FilteredQuantizationEquiv.symm_toAlgEquiv, e.toAlgEquiv.apply_symm_apply,
      e.map_comomentMap ξ]

/-- The underlying equivalence of `e.symm` is `e.toAlgEquiv.symm`. -/
@[simp, grind =]
theorem symm_toAlgEquiv (e : HamiltonianQuantizationEquiv Q₁ Q₂) :
    e.symm.toAlgEquiv = e.toAlgEquiv.symm :=
  FilteredQuantizationEquiv.symm_toAlgEquiv e.toFilteredQuantizationEquiv

/-- Transitivity (composition) of `HamiltonianQuantizationEquiv`. -/
def trans (e₁ : HamiltonianQuantizationEquiv Q₁ Q₂) (e₂ : HamiltonianQuantizationEquiv Q₂ Q₃) :
    HamiltonianQuantizationEquiv Q₁ Q₃ where
  toFilteredQuantizationEquiv :=
    e₁.toFilteredQuantizationEquiv.trans e₂.toFilteredQuantizationEquiv
  map_comomentMap ξ := by
    rw [FilteredQuantizationEquiv.trans_toAlgEquiv, AlgEquiv.trans_apply,
      e₁.map_comomentMap ξ, e₂.map_comomentMap ξ]

/-- The underlying equivalence of `e₁.trans e₂` is `e₁.toAlgEquiv.trans e₂.toAlgEquiv`. -/
@[simp, grind =]
theorem trans_toAlgEquiv (e₁ : HamiltonianQuantizationEquiv Q₁ Q₂)
    (e₂ : HamiltonianQuantizationEquiv Q₂ Q₃) :
    (e₁.trans e₂).toAlgEquiv = e₁.toAlgEquiv.trans e₂.toAlgEquiv :=
  FilteredQuantizationEquiv.trans_toAlgEquiv e₁.toFilteredQuantizationEquiv
    e₂.toFilteredQuantizationEquiv

/-- A `HamiltonianQuantizationEquiv` intertwines the universal enveloping algebra lifts. -/
theorem comp_envelopingMap (e : HamiltonianQuantizationEquiv Q₁ Q₂) :
    e.toAlgEquiv.toAlgHom.comp Q₁.envelopingMap = Q₂.envelopingMap := by
  apply (UniversalEnvelopingAlgebra.lift R).symm.injective
  ext ξ
  change e.toAlgEquiv (Q₁.envelopingMap (UniversalEnvelopingAlgebra.ι R ξ)) =
    Q₂.envelopingMap (UniversalEnvelopingAlgebra.ι R ξ)
  rw [HamiltonianQuantization.envelopingMap_ι, HamiltonianQuantization.envelopingMap_ι,
    e.map_comomentMap ξ]

/-- Pointwise intertwining of `envelopingMap` under a `HamiltonianQuantizationEquiv`. -/
@[simp]
theorem map_envelopingMap (e : HamiltonianQuantizationEquiv Q₁ Q₂)
    (u : UniversalEnvelopingAlgebra R L) :
    e.toAlgEquiv (Q₁.envelopingMap u) = Q₂.envelopingMap u :=
  AlgHom.congr_fun e.comp_envelopingMap u

end HamiltonianQuantizationEquiv

namespace HamiltonianQuantization

variable {R : Type u} {L : Type uL} {A : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  [CommRing A] [_root_.Algebra R A] {𝒜 : ℕ → Submodule R A} [DirectSum.Decomposition 𝒜]
  {B_P : A →ₗ[R] A →ₗ[R] A} {d : ℕ}
  {Q₁ : HamiltonianQuantization.{u, uL, v, w₁} R L A 𝒜 B_P d}
  {Q₂ : HamiltonianQuantization.{u, uL, v, w₂} R L A 𝒜 B_P d}

/-- Equivalent Hamiltonian quantizations have identical comomentum kernels in `U(L)`. -/
theorem comomentKernel_eq_of_equiv (e : HamiltonianQuantizationEquiv Q₁ Q₂) :
    Q₁.comomentKernel = Q₂.comomentKernel := by
  ext u
  rw [mem_comomentKernel_iff, mem_comomentKernel_iff, ← e.map_envelopingMap u]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ e.toAlgEquiv.injective (by rw [h, map_zero])⟩

/-- Two Hamiltonian quantizations `Q₁` and `Q₂` are isomorphic if there exists a
`HamiltonianQuantizationEquiv Q₁ Q₂`. -/
def Isomorphic (Q₁ : HamiltonianQuantization.{u, uL, v, w₁} R L A 𝒜 B_P d)
    (Q₂ : HamiltonianQuantization.{u, uL, v, w₂} R L A 𝒜 B_P d) : Prop :=
  Nonempty (HamiltonianQuantizationEquiv Q₁ Q₂)

/-- Definitional unfolding of `HamiltonianQuantization.Isomorphic`. -/
theorem isomorphic_def (Q₁ : HamiltonianQuantization.{u, uL, v, w₁} R L A 𝒜 B_P d)
    (Q₂ : HamiltonianQuantization.{u, uL, v, w₂} R L A 𝒜 B_P d) :
    Isomorphic Q₁ Q₂ = Nonempty (HamiltonianQuantizationEquiv Q₁ Q₂) := by rfl

/-- Characterization of `HamiltonianQuantization.Isomorphic`. -/
@[simp, grind =]
theorem isomorphic_iff (Q₁ : HamiltonianQuantization.{u, uL, v, w₁} R L A 𝒜 B_P d)
    (Q₂ : HamiltonianQuantization.{u, uL, v, w₂} R L A 𝒜 B_P d) :
    Isomorphic Q₁ Q₂ ↔ Nonempty (HamiltonianQuantizationEquiv Q₁ Q₂) := Iff.rfl

/-- `HamiltonianQuantization.Isomorphic` is an equivalence relation in a fixed carrier universe. -/
theorem isomorphic_equivalence :
    Equivalence (Isomorphic.{u, uL, v, w, w} (R := R) (L := L) (A := A) (𝒜 := 𝒜)
      (B_P := B_P) (d := d)) where
  refl Q := ⟨HamiltonianQuantizationEquiv.refl Q⟩
  symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
  trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩

end HamiltonianQuantization

/-! ### Section 2: Uniqueness of quantum comomentum maps up to central characters -/

section ComomentumUniqueness

variable {R L B : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring B] [_root_.Algebra R B]

/-- **Central uniqueness of quantum comomentum maps**: if `Φ₁, Φ₂ : L →ₗ⁅R⁆ B` are both quantum
momentum maps for the same derivation action `δ`, then `Φ₁ ξ - Φ₂ ξ ∈ Subalgebra.center R B` for
every `ξ : L`. -/
theorem comomentMap_sub_mem_center {δ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {Φ₁ Φ₂ : L →ₗ⁅R⁆ B} (h₁ : Φ₁.IsQuantumMomentumMap δ) (h₂ : Φ₂.IsQuantumMomentumMap δ)
    (ξ : L) : Φ₁ ξ - Φ₂ ξ ∈ Subalgebra.center R B := by
  rw [Subalgebra.mem_center_iff]
  intro b
  have heq : Φ₁ ξ * b - b * Φ₁ ξ = Φ₂ ξ * b - b * Φ₂ ξ :=
    (h₁.mul_sub_mul ξ b).trans (h₂.mul_sub_mul ξ b).symm
  have hsub : (Φ₁ ξ - Φ₂ ξ) * b - b * (Φ₁ ξ - Φ₂ ξ) = 0 := by
    calc (Φ₁ ξ - Φ₂ ξ) * b - b * (Φ₁ ξ - Φ₂ ξ)
        = (Φ₁ ξ * b - b * Φ₁ ξ) - (Φ₂ ξ * b - b * Φ₂ ξ) := by
          simp only [sub_mul, mul_sub]; abel
      _ = 0 := sub_eq_zero.mpr heq
  exact (sub_eq_zero.mp hsub).symm

/-- Two quantum momentum maps for the same derivation action agree on all Lie commutators. -/
theorem comomentMap_eq_on_lie {δ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {Φ₁ Φ₂ : L →ₗ⁅R⁆ B} (h₁ : Φ₁.IsQuantumMomentumMap δ) (h₂ : Φ₂.IsQuantumMomentumMap δ)
    (ξ η : L) : Φ₁ ⁅ξ, η⁆ = Φ₂ ⁅ξ, η⁆ := by
  have hdiff : Φ₁ ⁅ξ, η⁆ - Φ₂ ⁅ξ, η⁆ = 0 := by
    rw [← h₁.apply_map_eq_map_lie ξ η, ← h₂.apply_map_eq_map_lie ξ η, ← map_sub]
    exact h₁.apply_eq_zero_of_mem_center ξ (comomentMap_sub_mem_center h₁ h₂ η)
  exact sub_eq_zero.mp hdiff

/-- The difference of two quantum momentum maps for `δ` defines a Lie algebra homomorphism
`L →ₗ⁅R⁆ Subalgebra.center R B`. -/
def comomentMapDiffCenter {δ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {Φ₁ Φ₂ : L →ₗ⁅R⁆ B} (h₁ : Φ₁.IsQuantumMomentumMap δ) (h₂ : Φ₂.IsQuantumMomentumMap δ) :
    L →ₗ⁅R⁆ Subalgebra.center R B where
  toFun ξ := ⟨Φ₁ ξ - Φ₂ ξ, comomentMap_sub_mem_center h₁ h₂ ξ⟩
  map_add' ξ η := Subtype.ext <| by simp [map_add]; abel
  map_smul' r ξ := Subtype.ext <| by simp [map_smul, smul_sub]
  map_lie' {ξ η} := Subtype.ext <| by
    change Φ₁ ⁅ξ, η⁆ - Φ₂ ⁅ξ, η⁆ =
      (Φ₁ ξ - Φ₂ ξ) * (Φ₁ η - Φ₂ η) - (Φ₁ η - Φ₂ η) * (Φ₁ ξ - Φ₂ ξ)
    rw [comomentMap_eq_on_lie h₁ h₂ ξ η, sub_self,
      Subalgebra.mem_center_iff.mp (comomentMap_sub_mem_center h₁ h₂ η) (Φ₁ ξ - Φ₂ ξ), sub_self]

/-- Definitional evaluation of `comomentMapDiffCenter`. -/
theorem comomentMapDiffCenter_def {δ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {Φ₁ Φ₂ : L →ₗ⁅R⁆ B} (h₁ : Φ₁.IsQuantumMomentumMap δ) (h₂ : Φ₂.IsQuantumMomentumMap δ)
    (ξ : L) :
    comomentMapDiffCenter h₁ h₂ ξ = ⟨Φ₁ ξ - Φ₂ ξ, comomentMap_sub_mem_center h₁ h₂ ξ⟩ := by rfl

/-- Coercion to `B` of `comomentMapDiffCenter h₁ h₂ ξ` equals `Φ₁ ξ - Φ₂ ξ`. -/
@[simp, grind =]
theorem coe_comomentMapDiffCenter_apply {δ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {Φ₁ Φ₂ : L →ₗ⁅R⁆ B} (h₁ : Φ₁.IsQuantumMomentumMap δ) (h₂ : Φ₂.IsQuantumMomentumMap δ)
    (ξ : L) : (comomentMapDiffCenter h₁ h₂ ξ : B) = Φ₁ ξ - Φ₂ ξ := by rfl

private lemma range_ofId_eq_bot : (_root_.Algebra.ofId R B).range = ⊥ :=
  le_antisymm (by rintro _ ⟨r, rfl⟩; exact Subalgebra.algebraMap_mem ⊥ r) bot_le

/-- **Character uniqueness of quantum comomentum maps**: when `Subalgebra.center R B = ⊥` and
`algebraMap R B` is injective, the difference of two quantum momentum maps for `δ` defines a unique
Lie algebra character `L →ₗ⁅R⁆ R` whose image under `algebraMap R B` is `Φ₁ ξ - Φ₂ ξ`. -/
noncomputable def comomentMapDiffCharacter {δ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {Φ₁ Φ₂ : L →ₗ⁅R⁆ B} (h₁ : Φ₁.IsQuantumMomentumMap δ) (h₂ : Φ₂.IsQuantumMomentumMap δ)
    (hcenter : Subalgebra.center R B = ⊥) (hinj : Function.Injective (algebraMap R B)) :
    L →ₗ⁅R⁆ R :=
  let e : R ≃ₐ[R] Subalgebra.center R B :=
    (AlgEquiv.ofInjective (_root_.Algebra.ofId R B) hinj).trans
      (Subalgebra.equivOfEq (_root_.Algebra.ofId R B).range (Subalgebra.center R B)
        (range_ofId_eq_bot.trans hcenter.symm))
  e.symm.toLieEquiv.toLieHom.comp (comomentMapDiffCenter h₁ h₂)

/-- Pushing `comomentMapDiffCharacter` forward along `algebraMap R B` recovers `Φ₁ ξ - Φ₂ ξ`. -/
@[simp, grind =]
theorem algebraMap_comomentMapDiffCharacter {δ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {Φ₁ Φ₂ : L →ₗ⁅R⁆ B} (h₁ : Φ₁.IsQuantumMomentumMap δ) (h₂ : Φ₂.IsQuantumMomentumMap δ)
    (hcenter : Subalgebra.center R B = ⊥) (hinj : Function.Injective (algebraMap R B))
    (ξ : L) :
    algebraMap R B (comomentMapDiffCharacter h₁ h₂ hcenter hinj ξ) = Φ₁ ξ - Φ₂ ξ := by
  let e : R ≃ₐ[R] Subalgebra.center R B :=
    (AlgEquiv.ofInjective (_root_.Algebra.ofId R B) hinj).trans
      (Subalgebra.equivOfEq (_root_.Algebra.ofId R B).range (Subalgebra.center R B)
        (range_ofId_eq_bot.trans hcenter.symm))
  have hval : ∀ r : R, (e r : B) = algebraMap R B r := fun _ ↦ rfl
  change algebraMap R B (e.symm (comomentMapDiffCenter h₁ h₂ ξ)) = Φ₁ ξ - Φ₂ ξ
  rw [← hval, e.apply_symm_apply, coe_comomentMapDiffCenter_apply]

/-- `comomentMapDiffCharacter` vanishes on every Lie commutator `⁅ξ, η⁆`. -/
theorem comomentMapDiffCharacter_lie {δ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {Φ₁ Φ₂ : L →ₗ⁅R⁆ B} (h₁ : Φ₁.IsQuantumMomentumMap δ) (h₂ : Φ₂.IsQuantumMomentumMap δ)
    (hcenter : Subalgebra.center R B = ⊥) (hinj : Function.Injective (algebraMap R B))
    (ξ η : L) : comomentMapDiffCharacter h₁ h₂ hcenter hinj ⁅ξ, η⁆ = 0 :=
  hinj <| by
    rw [algebraMap_comomentMapDiffCharacter, map_zero, comomentMap_eq_on_lie h₁ h₂ ξ η, sub_self]

/-- Uniqueness of the Lie character lifting `Φ₁ - Φ₂`. -/
theorem eq_comomentMapDiffCharacter {δ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R B}
    {Φ₁ Φ₂ : L →ₗ⁅R⁆ B} (h₁ : Φ₁.IsQuantumMomentumMap δ) (h₂ : Φ₂.IsQuantumMomentumMap δ)
    (hcenter : Subalgebra.center R B = ⊥) (hinj : Function.Injective (algebraMap R B))
    {χ : L →ₗ⁅R⁆ R} (hχ : ∀ ξ : L, algebraMap R B (χ ξ) = Φ₁ ξ - Φ₂ ξ) :
    χ = comomentMapDiffCharacter h₁ h₂ hcenter hinj := by
  ext ξ
  exact hinj ((hχ ξ).trans (algebraMap_comomentMapDiffCharacter h₁ h₂ hcenter hinj ξ).symm)

/-- Existence and uniqueness of the Lie character `χ : L →ₗ⁅k⁆ k` implementing `Φ₁ - Φ₂` over any
field `k` and nontrivial `k`-algebra `B` with scalar center `Subalgebra.center k B = ⊥`. -/
theorem existsUnique_comomentMapDiffCharacter_of_field {k : Type*} [Field k]
    [LieAlgebra k L] [_root_.Algebra k B] [Nontrivial B]
    {δ : L →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k B} {Φ₁ Φ₂ : L →ₗ⁅k⁆ B}
    (h₁ : Φ₁.IsQuantumMomentumMap δ) (h₂ : Φ₂.IsQuantumMomentumMap δ)
    (hcenter : Subalgebra.center k B = ⊥) :
    ∃! χ : L →ₗ⁅k⁆ k, ∀ ξ : L, algebraMap k B (χ ξ) = Φ₁ ξ - Φ₂ ξ :=
  ⟨comomentMapDiffCharacter h₁ h₂ hcenter (RingHom.injective (algebraMap k B)),
    algebraMap_comomentMapDiffCharacter h₁ h₂ hcenter (RingHom.injective (algebraMap k B)),
    fun _ hχ ↦ eq_comomentMapDiffCharacter h₁ h₂ hcenter (RingHom.injective (algebraMap k B)) hχ⟩

end ComomentumUniqueness

end HamiltonianQuantization

/-! ### Section 3: Canonical Hamiltonian quantization witness -/

section CanonicalWitness

universe u uL v

section GradedAlgebraCanonical

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [_root_.Algebra R A]

/-- Canonical (trivial) Hamiltonian quantization of any commutative `ℕ`-graded `R`-algebra `(A, 𝒜)`
with the zero Poisson bracket, any degree `1 ≤ d`, and trivial `L`-action and comomentum map. -/
noncomputable def HamiltonianQuantization.ofGradedAlgebra (L : Type uL) [LieRing L]
    [LieAlgebra R L] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    HamiltonianQuantization.{u, uL, v, v} R L A 𝒜 0 d where
  toFilteredQuantization := FilteredQuantization.ofGradedAlgebra 𝒜 hd
  derivationAction := 0
  derivation_filtered _ _ _ _ := zero_mem _
  comomentMap := 0
  comomentMap_mem _ := zero_mem _
  isQuantumMomentum := LieHom.isQuantumMomentumMap_iff.mpr fun _ a ↦ by
    change (0 : (FilteredQuantization.ofGradedAlgebra 𝒜 hd).Carrier) * a - a * 0 = 0
    simp

/-- Carrier of `HamiltonianQuantization.ofGradedAlgebra L 𝒜 hd` is `A`. -/
theorem HamiltonianQuantization.ofGradedAlgebra_carrier (L : Type uL) [LieRing L] [LieAlgebra R L]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    (HamiltonianQuantization.ofGradedAlgebra L 𝒜 hd).Carrier = A :=
  FilteredQuantization.ofGradedAlgebra_carrier 𝒜 hd

/-- Underlying filtered quantization of `HamiltonianQuantization.ofGradedAlgebra L 𝒜 hd`. -/
@[simp]
theorem HamiltonianQuantization.ofGradedAlgebra_toFilteredQuantization (L : Type uL) [LieRing L]
    [LieAlgebra R L] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    (HamiltonianQuantization.ofGradedAlgebra L 𝒜 hd).toFilteredQuantization =
      FilteredQuantization.ofGradedAlgebra 𝒜 hd := by rfl

/-- Derivation action of `HamiltonianQuantization.ofGradedAlgebra L 𝒜 hd` is zero. -/
@[simp]
theorem HamiltonianQuantization.ofGradedAlgebra_derivationAction (L : Type uL) [LieRing L]
    [LieAlgebra R L] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    (HamiltonianQuantization.ofGradedAlgebra L 𝒜 hd).derivationAction = 0 := by rfl

/-- Quantum co-moment map of `HamiltonianQuantization.ofGradedAlgebra L 𝒜 hd` is zero. -/
@[simp]
theorem HamiltonianQuantization.ofGradedAlgebra_comomentMap (L : Type uL) [LieRing L]
    [LieAlgebra R L] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {d : ℕ} (hd : 1 ≤ d) :
    (HamiltonianQuantization.ofGradedAlgebra L 𝒜 hd).comomentMap = 0 := by rfl

end GradedAlgebraCanonical

section MvPolynomialWitness

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Non-triviality witness for `HamiltonianQuantization` on `MvPolynomial PUnit R`. -/
theorem nonempty_hamiltonianQuantization_mvPolynomial (R : Type u) (L : Type uL) [CommRing R]
    [Nontrivial R] [LieRing L] [LieAlgebra R L] {d : ℕ} (hd : 1 ≤ d) :
    ∃ Q : HamiltonianQuantization.{u, uL, u, u} R L (MvPolynomial PUnit R)
      (MvPolynomial.homogeneousSubmodule PUnit R) 0 d, Nontrivial Q.Carrier :=
  ⟨HamiltonianQuantization.ofGradedAlgebra L (MvPolynomial.homogeneousSubmodule PUnit R) hd,
    (HamiltonianQuantization.ofGradedAlgebra_carrier L
      (MvPolynomial.homogeneousSubmodule PUnit R) hd).symm ▸ inferInstance⟩

end MvPolynomialWitness

end CanonicalWitness

end Algebra.Filtration
