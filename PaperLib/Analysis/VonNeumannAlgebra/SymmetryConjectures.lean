module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeClasses

/-!
# Four-Symmetry Factorization Conjectures and Haar Unitaries in Type $\mathrm{II}_1$ Algebras

Foundations (under standard Lean axioms) for four-symmetry factorizations in $\star$-monoids and
concrete von Neumann algebras, Haar unitaries with respect to center-valued traces and positive
tracial states, concrete group von Neumann algebra Haar-unitary witnesses, and the open
four-symmetry factorization conjectures for Type $\mathrm{II}_1$ von Neumann algebras, $2 \times 2$
self-matrix Type $\mathrm{II}_1$ algebras, approximately finite-dimensional Type $\mathrm{II}_1$
factors, Haar unitaries in Type $\mathrm{II}_1$ factors, and von Neumann algebras without finite
Type $\mathrm{I}_n$ direct summands.

## Main declarations

* Four-symmetry factorizations and Haar unitaries:
  `VonNeumannAlgebra.IsProductOfFourSymmetries`,
  `VonNeumannAlgebra.isProductOfFourSymmetries_def`,
  `VonNeumannAlgebra.isProductOfFourSymmetries_iff`,
  `VonNeumannAlgebra.IsHaarUnitary`,
  `VonNeumannAlgebra.isHaarUnitary_def`,
  `VonNeumannAlgebra.isHaarUnitary_iff`,
  `VonNeumannAlgebra.IsScalarHaarUnitary`,
  `VonNeumannAlgebra.isScalarHaarUnitary_def`,
  `VonNeumannAlgebra.isScalarHaarUnitary_iff`.
* Open four-symmetry conjectures:
  `VonNeumannAlgebra.NoTypeIFiniteFourSymmetriesConjecture`,
  `VonNeumannAlgebra.noTypeIFiniteFourSymmetriesConjecture_def`,
  `VonNeumannAlgebra.noTypeIFiniteFourSymmetriesConjecture_iff`,
  `VonNeumannAlgebra.TypeII1FourSymmetriesConjecture`,
  `VonNeumannAlgebra.typeII1FourSymmetriesConjecture_def`,
  `VonNeumannAlgebra.typeII1FourSymmetriesConjecture_iff`,
  `VonNeumannAlgebra.SelfMatrixTypeII1FourSymmetriesConjecture`,
  `VonNeumannAlgebra.selfMatrixTypeII1FourSymmetriesConjecture_def`,
  `VonNeumannAlgebra.selfMatrixTypeII1FourSymmetriesConjecture_iff`,
  `VonNeumannAlgebra.HyperfiniteII1FourSymmetriesConjecture`,
  `VonNeumannAlgebra.hyperfiniteII1FourSymmetriesConjecture_def`,
  `VonNeumannAlgebra.hyperfiniteII1FourSymmetriesConjecture_iff`,
  `VonNeumannAlgebra.HaarUnitaryFourSymmetriesConjecture`,
  `VonNeumannAlgebra.haarUnitaryFourSymmetriesConjecture_def`,
  `VonNeumannAlgebra.haarUnitaryFourSymmetriesConjecture_iff`.
* Implications and group von Neumann algebra Haar-unitary witnesses:
  `VonNeumannAlgebra.NoTypeIFiniteFourSymmetriesConjecture.typeII1`,
  `VonNeumannAlgebra.TypeII1FourSymmetriesConjecture.selfMatrix`,
  `VonNeumannAlgebra.TypeII1FourSymmetriesConjecture.hyperfiniteFactor`,
  `VonNeumannAlgebra.TypeII1FourSymmetriesConjecture.haarUnitary`,
  `VonNeumannAlgebra.isScalarHaarUnitary_leftRegularElem_of_pow_ne_one`,
  `VonNeumannAlgebra.isScalarHaarUnitary_freeGroupTwo_gen`.
-/

open scoped ComplexOrder
open TauCeti

universe u

namespace VonNeumannAlgebra

public section

/-! ### Section 1: Four-Symmetry Products and Haar Unitaries -/

section FourSymmetriesAndHaar

/-- An element `u` of a `⋆`-monoid `A` is a **product of four symmetries** if `u` factors as
`S 0 * S 1 * S 2 * S 3` for four self-adjoint unitaries `S i ∈ unitary A`. -/
def IsProductOfFourSymmetries {A : Type*} [Monoid A] [StarMul A] (u : A) : Prop :=
  ∃ S : Fin 4 → A, (∀ i, S i ∈ unitary A ∧ IsSelfAdjoint (S i)) ∧ u = S 0 * S 1 * S 2 * S 3

/-- Definitional unfolding of `VonNeumannAlgebra.IsProductOfFourSymmetries`. -/
theorem isProductOfFourSymmetries_def {A : Type*} [Monoid A] [StarMul A] (u : A) :
    IsProductOfFourSymmetries u =
      (∃ S : Fin 4 → A,
        (∀ i, S i ∈ unitary A ∧ IsSelfAdjoint (S i)) ∧ u = S 0 * S 1 * S 2 * S 3) := by
  rw [IsProductOfFourSymmetries]

/-- Characterization of `VonNeumannAlgebra.IsProductOfFourSymmetries`. -/
theorem isProductOfFourSymmetries_iff {A : Type*} [Monoid A] [StarMul A] {u : A} :
    IsProductOfFourSymmetries u ↔
      ∃ S : Fin 4 → A,
        (∀ i, S i ∈ unitary A ∧ IsSelfAdjoint (S i)) ∧ u = S 0 * S 1 * S 2 * S 3 :=
  Iff.rfl

/-- A unitary `U` in a concrete von Neumann algebra `M` is a **Haar unitary** with respect to a
linear map `τ : M →ₗ[ℂ] M.center` (such as the canonical center-valued trace) if `U ∈ unitary M`
and `τ (U ^ n) = 0` for every positive integer `n ≥ 1`. -/
def IsHaarUnitary {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M →ₗ[ℂ] M.center) (U : M) : Prop :=
  U ∈ unitary M ∧ ∀ n : ℕ, 1 ≤ n → τ (U ^ n) = 0

/-- Definitional unfolding of `VonNeumannAlgebra.IsHaarUnitary`. -/
theorem isHaarUnitary_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : M →ₗ[ℂ] M.center) (U : M) :
    M.IsHaarUnitary τ U = (U ∈ unitary M ∧ ∀ n : ℕ, 1 ≤ n → τ (U ^ n) = 0) := by
  rw [IsHaarUnitary]

/-- Characterization of `VonNeumannAlgebra.IsHaarUnitary`. -/
theorem isHaarUnitary_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₗ[ℂ] M.center} {U : M} :
    M.IsHaarUnitary τ U ↔ U ∈ unitary M ∧ ∀ n : ℕ, 1 ≤ n → τ (U ^ n) = 0 :=
  Iff.rfl

/-- A unitary `U` in a concrete von Neumann algebra `M` is a **scalar Haar unitary** with respect
to a positive linear functional `φ : M →ₚ[ℂ] ℂ` (such as a tracial state on a finite factor) if
`U ∈ unitary M` and `φ (U ^ n) = 0` for every positive integer `n ≥ 1`. -/
def IsScalarHaarUnitary {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (φ : M →ₚ[ℂ] ℂ) (U : M) : Prop :=
  U ∈ unitary M ∧ ∀ n : ℕ, 1 ≤ n → φ (U ^ n) = 0

/-- Definitional unfolding of `VonNeumannAlgebra.IsScalarHaarUnitary`. -/
theorem isScalarHaarUnitary_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (φ : M →ₚ[ℂ] ℂ) (U : M) :
    M.IsScalarHaarUnitary φ U = (U ∈ unitary M ∧ ∀ n : ℕ, 1 ≤ n → φ (U ^ n) = 0) := by
  rw [IsScalarHaarUnitary]

/-- Characterization of `VonNeumannAlgebra.IsScalarHaarUnitary`. -/
theorem isScalarHaarUnitary_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : M →ₚ[ℂ] ℂ} {U : M} :
    M.IsScalarHaarUnitary φ U ↔ U ∈ unitary M ∧ ∀ n : ℕ, 1 ≤ n → φ (U ^ n) = 0 :=
  Iff.rfl

end FourSymmetriesAndHaar

/-! ### Section 2: Open Four-Symmetry Conjectures in Operator Algebras -/

section Conjectures

/-- **Four-symmetry conjecture for von Neumann algebras without finite Type $\mathrm{I}$ summands**:
in every concrete von Neumann algebra `M` on a Hilbert space in `Type u` having no finite
Type $\mathrm{I}_n$ direct summand (`M.HasNoTypeIFiniteSummand`), every unitary in `M` is a product
of four symmetries in `M`. -/
def NoTypeIFiniteFourSymmetriesConjecture : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H), M.HasNoTypeIFiniteSummand →
      ∀ U ∈ unitary M, IsProductOfFourSymmetries U

/-- Definitional unfolding of `VonNeumannAlgebra.NoTypeIFiniteFourSymmetriesConjecture`. -/
theorem noTypeIFiniteFourSymmetriesConjecture_def :
    NoTypeIFiniteFourSymmetriesConjecture.{u} =
      (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H), M.HasNoTypeIFiniteSummand →
          ∀ U ∈ unitary M, IsProductOfFourSymmetries U) := by
  rw [NoTypeIFiniteFourSymmetriesConjecture]

/-- Characterization of `VonNeumannAlgebra.NoTypeIFiniteFourSymmetriesConjecture`. -/
theorem noTypeIFiniteFourSymmetriesConjecture_iff :
    NoTypeIFiniteFourSymmetriesConjecture.{u} ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H), M.HasNoTypeIFiniteSummand →
          ∀ U ∈ unitary M, IsProductOfFourSymmetries U :=
  Iff.rfl

/-- **Four-symmetry conjecture for Type $\mathrm{II}_1$ von Neumann algebras**: in every concrete
Type $\mathrm{II}_1$ von Neumann algebra `R` on a Hilbert space in `Type u`, every unitary in `R`
is a product of four symmetries in `R`. -/
def TypeII1FourSymmetriesConjecture : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : VonNeumannAlgebra H), R.IsTypeII1 → ∀ U ∈ unitary R, IsProductOfFourSymmetries U

/-- Definitional unfolding of `VonNeumannAlgebra.TypeII1FourSymmetriesConjecture`. -/
theorem typeII1FourSymmetriesConjecture_def :
    TypeII1FourSymmetriesConjecture.{u} =
      (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R : VonNeumannAlgebra H), R.IsTypeII1 →
          ∀ U ∈ unitary R, IsProductOfFourSymmetries U) := by
  rw [TypeII1FourSymmetriesConjecture]

/-- Characterization of `VonNeumannAlgebra.TypeII1FourSymmetriesConjecture`. -/
theorem typeII1FourSymmetriesConjecture_iff :
    TypeII1FourSymmetriesConjecture.{u} ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R : VonNeumannAlgebra H), R.IsTypeII1 →
          ∀ U ∈ unitary R, IsProductOfFourSymmetries U :=
  Iff.rfl

/-- **Four-symmetry conjecture for $2 \times 2$ self-similar Type $\mathrm{II}_1$ algebras**: in
every concrete Type $\mathrm{II}_1$ von Neumann algebra `R` satisfying $R \cong M_2(R)$ as complex
$\star$-algebras, every unitary in `R` is a product of four symmetries in `R`. -/
def SelfMatrixTypeII1FourSymmetriesConjecture : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : VonNeumannAlgebra H), R.IsTypeII1 →
      Nonempty (R ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) R) →
      ∀ U ∈ unitary R, IsProductOfFourSymmetries U

/-- Definitional unfolding of `VonNeumannAlgebra.SelfMatrixTypeII1FourSymmetriesConjecture`. -/
theorem selfMatrixTypeII1FourSymmetriesConjecture_def :
    SelfMatrixTypeII1FourSymmetriesConjecture.{u} =
      (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R : VonNeumannAlgebra H), R.IsTypeII1 →
          Nonempty (R ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) R) →
          ∀ U ∈ unitary R, IsProductOfFourSymmetries U) := by
  rw [SelfMatrixTypeII1FourSymmetriesConjecture]

/-- Characterization of `VonNeumannAlgebra.SelfMatrixTypeII1FourSymmetriesConjecture`. -/
theorem selfMatrixTypeII1FourSymmetriesConjecture_iff :
    SelfMatrixTypeII1FourSymmetriesConjecture.{u} ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R : VonNeumannAlgebra H), R.IsTypeII1 →
          Nonempty (R ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) R) →
          ∀ U ∈ unitary R, IsProductOfFourSymmetries U :=
  Iff.rfl

/-- **Four-symmetry conjecture for hyperfinite (AFD) Type $\mathrm{II}_1$ factors**: in every
approximately finite-dimensional (`IsAFD`) Type $\mathrm{II}_1$ factor `R` on a Hilbert space in
`Type u`, every unitary in `R` is a product of four symmetries in `R`. -/
def HyperfiniteII1FourSymmetriesConjecture : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : VonNeumannAlgebra H), R.IsTypeII1 → R.IsFactor → R.IsAFD →
      ∀ U ∈ unitary R, IsProductOfFourSymmetries U

/-- Definitional unfolding of `VonNeumannAlgebra.HyperfiniteII1FourSymmetriesConjecture`. -/
theorem hyperfiniteII1FourSymmetriesConjecture_def :
    HyperfiniteII1FourSymmetriesConjecture.{u} =
      (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R : VonNeumannAlgebra H), R.IsTypeII1 → R.IsFactor → R.IsAFD →
          ∀ U ∈ unitary R, IsProductOfFourSymmetries U) := by
  rw [HyperfiniteII1FourSymmetriesConjecture]

/-- Characterization of `VonNeumannAlgebra.HyperfiniteII1FourSymmetriesConjecture`. -/
theorem hyperfiniteII1FourSymmetriesConjecture_iff :
    HyperfiniteII1FourSymmetriesConjecture.{u} ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R : VonNeumannAlgebra H), R.IsTypeII1 → R.IsFactor → R.IsAFD →
          ∀ U ∈ unitary R, IsProductOfFourSymmetries U :=
  Iff.rfl

/-- **Four-symmetry conjecture for Haar unitaries in Type $\mathrm{II}_1$ factors**: in every
concrete Type $\mathrm{II}_1$ factor `R` with canonical center-valued trace `τ`, every Haar unitary
`U` in `R` (`R.IsHaarUnitary τ U`) is a product of four symmetries in `R`. -/
def HaarUnitaryFourSymmetriesConjecture : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : VonNeumannAlgebra H) (τ : R →ₗ[ℂ] R.center),
      R.IsTypeII1 → R.IsFactor → R.IsCenterValuedTrace τ →
      ∀ U : R, R.IsHaarUnitary τ U → IsProductOfFourSymmetries U

/-- Definitional unfolding of `VonNeumannAlgebra.HaarUnitaryFourSymmetriesConjecture`. -/
theorem haarUnitaryFourSymmetriesConjecture_def :
    HaarUnitaryFourSymmetriesConjecture.{u} =
      (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R : VonNeumannAlgebra H) (τ : R →ₗ[ℂ] R.center),
          R.IsTypeII1 → R.IsFactor → R.IsCenterValuedTrace τ →
          ∀ U : R, R.IsHaarUnitary τ U → IsProductOfFourSymmetries U) := by
  rw [HaarUnitaryFourSymmetriesConjecture]

/-- Characterization of `VonNeumannAlgebra.HaarUnitaryFourSymmetriesConjecture`. -/
theorem haarUnitaryFourSymmetriesConjecture_iff :
    HaarUnitaryFourSymmetriesConjecture.{u} ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R : VonNeumannAlgebra H) (τ : R →ₗ[ℂ] R.center),
          R.IsTypeII1 → R.IsFactor → R.IsCenterValuedTrace τ →
          ∀ U : R, R.IsHaarUnitary τ U → IsProductOfFourSymmetries U :=
  Iff.rfl

end Conjectures

/-! ### Section 3: Logical Implications and Group von Neumann Algebra Haar Unitaries -/

section ImplicationsAndWitnesses

/-- `NoTypeIFiniteFourSymmetriesConjecture` implies `TypeII1FourSymmetriesConjecture`, because
every Type $\mathrm{II}_1$ von Neumann algebra has no finite Type $\mathrm{I}_n$ direct summand. -/
theorem NoTypeIFiniteFourSymmetriesConjecture.typeII1
    (h : NoTypeIFiniteFourSymmetriesConjecture.{u}) : TypeII1FourSymmetriesConjecture.{u} :=
  fun H _ _ _ R hR U hU ↦ h H R hR.hasNoTypeIFiniteSummand U hU

/-- `TypeII1FourSymmetriesConjecture` implies `SelfMatrixTypeII1FourSymmetriesConjecture`. -/
theorem TypeII1FourSymmetriesConjecture.selfMatrix
    (h : TypeII1FourSymmetriesConjecture.{u}) : SelfMatrixTypeII1FourSymmetriesConjecture.{u} :=
  fun H _ _ _ R hR _ U hU ↦ h H R hR U hU

/-- `TypeII1FourSymmetriesConjecture` implies `HyperfiniteII1FourSymmetriesConjecture`. -/
theorem TypeII1FourSymmetriesConjecture.hyperfiniteFactor
    (h : TypeII1FourSymmetriesConjecture.{u}) : HyperfiniteII1FourSymmetriesConjecture.{u} :=
  fun H _ _ _ R hR _ _ U hU ↦ h H R hR U hU

/-- `TypeII1FourSymmetriesConjecture` implies `HaarUnitaryFourSymmetriesConjecture`. -/
theorem TypeII1FourSymmetriesConjecture.haarUnitary
    (h : TypeII1FourSymmetriesConjecture.{u}) : HaarUnitaryFourSymmetriesConjecture.{u} :=
  fun H _ _ _ R _ hR _ _ U hHaar ↦ h H R hR U hHaar.1

private lemma leftRegularElem_pow {G : Type*} [Group G] (g : G) (n : ℕ) :
    leftRegularElem G g ^ n = leftRegularElem G (g ^ n) := by
  induction n with
  | zero =>
    apply Subtype.ext
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    apply Subtype.ext
    exact (leftRegularCLM_mul (g ^ k) g).symm

/-- For any group element `g : G` of infinite order (`∀ n ≥ 1, g ^ n ≠ 1`), the left regular
unitary `leftRegularElem G g` in the discrete group von Neumann algebra $L(G)$ is a scalar Haar
unitary with respect to the canonical tracial state `groupTrace G`. -/
theorem isScalarHaarUnitary_leftRegularElem_of_pow_ne_one {G : Type*} [Group G] {g : G}
    (hg : ∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1) :
    (groupVonNeumannAlgebra G).IsScalarHaarUnitary (groupTrace G) (leftRegularElem G g) := by
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [Unitary.mem_iff]
    exact ⟨Subtype.ext (leftRegularCLM_mem_unitary g).1,
      Subtype.ext (leftRegularCLM_mem_unitary g).2⟩
  · rw [leftRegularElem_pow, groupTrace_apply, coe_leftRegularElem, leftRegularCLM_groupDelta,
      mul_one, inner_groupDelta_left]
    classical
    rw [groupDelta_eq_single, lp.single_apply]
    exact Pi.single_eq_of_ne (Ne.symm (hg n hn)) 1

/-- In the group von Neumann algebra $L(\mathbb{F}_2)$, the left regular unitary associated
with the first free generator is a scalar Haar unitary with respect to the canonical faithful
tracial state `groupTrace (FreeGroup (Fin 2))`. -/
theorem isScalarHaarUnitary_freeGroupTwo_gen :
    (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsScalarHaarUnitary
      (groupTrace (FreeGroup (Fin 2)))
      (leftRegularElem (FreeGroup (Fin 2)) (FreeGroup.of (0 : Fin 2))) := by
  refine isScalarHaarUnitary_leftRegularElem_of_pow_ne_one fun n hn h1 ↦ ?_
  have hlift := congrArg
    (FreeGroup.lift fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ)) h1
  simp only [map_pow, FreeGroup.lift_apply_of, map_one] at hlift
  have hpow : Multiplicative.ofAdd (1 : ℤ) ^ n = Multiplicative.ofAdd (n : ℤ) := by
    rw [← ofAdd_nsmul]; simp
  rw [hpow] at hlift
  have hn0 : (n : ℤ) = 0 := Multiplicative.ofAdd.injective hlift
  omega

end ImplicationsAndWitnesses

end

end VonNeumannAlgebra
