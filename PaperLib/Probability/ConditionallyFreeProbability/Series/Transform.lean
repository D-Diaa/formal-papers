module

public import PaperLib.Probability.ConditionallyFreeProbability.Series.Convolution

/-!
# Conditionally Free and Monotone Convolutions and Two-State Transforms

This module builds on `Series.Convolution` to define and establish the algebraic laws of:

- **Conditionally free convolution** `cFreeConv` ($\boxplus_c$) on
  `StarAlgebra.SelfAdjointFreeAlgebra R ι →ₗ[R] R`, characterized by additivity of the multivariate
  c-free cumulant series $R^{\varphi_1,\psi_1} + R^{\varphi_2,\psi_2}$ relative to
  $\psi_1 \boxplus \psi_2$.
- **Monotone convolution** `monotoneConv` ($\triangleright$), defined via left multiplicative shift
  composition $M^{\tau \triangleright \psi} = \mathrm{substLeft}(M^\tau, M^\psi) \cdot M^\psi$,
  associative with unit $\delta_0$, satisfying Anshelevich's point-mass Boolean identity
  $\delta_{\mathbf{a}} \triangleright \psi = \delta_{\mathbf{a}} \uplus \psi$, and proven
  non-commutative via an explicit witness.
- **Two-state transformation** `twoStatePhi` ($\Phi[\rho, \psi]$), mapping a pair of functionals to
  the unique normalized functional whose c-free cumulant series relative to $\psi$ equals the free
  cumulant series $R^\rho$, intertwining free and c-free convolution and recovering the
  Boolean–free correspondence at $\psi = \delta_0$.

## Main declarations

* `ProbabilityTheory.cFreeConv`: multivariate conditionally free convolution, with cumulant
  additivity, uniqueness, commutativity, associativity, free and Boolean specializations, and unit.
* `ProbabilityTheory.monotoneConv`: multivariate monotone convolution, with associativity, unit
  `deltaFunctional 0`, point-mass Boolean identity `δ_a ▷ ψ = δ_a ⊎ ψ`, and non-commutativity
  witness `exists_monotoneConv_ne_comm`.
* `ProbabilityTheory.twoStatePhi`: two-state transformation `Φ[ρ, ψ]`, with cumulant
  characterization, uniqueness, diagonal/Boolean specializations, and c-free/free intertwining.
* `ProbabilityTheory.exists_monotoneConv_ne_comm`,
  `ProbabilityTheory.exists_freeConv_ne_boolConv`: explicit non-commutativity and separation
  witnesses on `SelfAdjointFreeAlgebra ℚ (Fin 1)`.
-/

@[expose] public section

noncomputable section

open Finset TauCeti StarAlgebra

namespace ProbabilityTheory

/-! ### Conditionally Free Convolution, Monotone Convolution, and Two-State Transform -/

section Transforms

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- *Multivariate conditionally free convolution* `φ₁ _{ψ₁}⊞_{ψ₂} φ₂` on
`SelfAdjointFreeAlgebra R ι`: the unique normalized first-state functional whose c-free cumulant
series relative to `freeConv ψ₁ ψ₂` equals `R^{φ₁,ψ₁} + R^{φ₂,ψ₂}`. -/
def cFreeConv (φ₁ ψ₁ φ₂ ψ₂ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    SelfAdjointFreeAlgebra R ι →ₗ[R] R :=
  let S := jointMomentSeries (freeConv ψ₁ ψ₂) SelfAdjointFreeAlgebra.X
  let r := jointCFreeCumulantSeries φ₁ ψ₁ SelfAdjointFreeAlgebra.X +
    jointCFreeCumulantSeries φ₂ ψ₂ SelfAdjointFreeAlgebra.X
  functionalEquivWordSeries.symm
    (WordSeries.invOneSub (WordSeries.invUnit S * WordSeries.substLeft r S))

private lemma constantCoeff_invUnit_mul_substLeft (S r : WordSeries ι R)
    (hr : WordSeries.constantCoeff r = 0) :
    WordSeries.constantCoeff (WordSeries.invUnit S * WordSeries.substLeft r S) = 0 := by
  simp [hr]

@[simp]
lemma cFreeConv_one (φ₁ ψ₁ φ₂ ψ₂ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    cFreeConv φ₁ ψ₁ φ₂ ψ₂ 1 = 1 := by
  simp [cFreeConv]

/-- *Conditionally free cumulant additivity*:
`R^{cFreeConv φ₁ ψ₁ φ₂ ψ₂, freeConv ψ₁ ψ₂} = R^{φ₁,ψ₁} + R^{φ₂,ψ₂}`. -/
@[simp]
theorem jointCFreeCumulantSeries_cFreeConv (φ₁ ψ₁ φ₂ ψ₂ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    jointCFreeCumulantSeries (cFreeConv φ₁ ψ₁ φ₂ ψ₂) (freeConv ψ₁ ψ₂) SelfAdjointFreeAlgebra.X =
      jointCFreeCumulantSeries φ₁ ψ₁ SelfAdjointFreeAlgebra.X +
        jointCFreeCumulantSeries φ₂ ψ₂ SelfAdjointFreeAlgebra.X := by
  set S := jointMomentSeries (freeConv ψ₁ ψ₂) SelfAdjointFreeAlgebra.X
  set r := jointCFreeCumulantSeries φ₁ ψ₁ SelfAdjointFreeAlgebra.X +
    jointCFreeCumulantSeries φ₂ ψ₂ SelfAdjointFreeAlgebra.X
  have hr : WordSeries.constantCoeff r = 0 := by simp [r]
  have hS : WordSeries.constantCoeff S = 1 := by simp [S]
  have hη : jointBooleanCumulantSeries (cFreeConv φ₁ ψ₁ φ₂ ψ₂) SelfAdjointFreeAlgebra.X =
      WordSeries.invUnit S * WordSeries.substLeft r S :=
    jointBooleanCumulantSeries_of_jointMomentSeries_eq_invOneSub (cFreeConv φ₁ ψ₁ φ₂ ψ₂)
      (constantCoeff_invUnit_mul_substLeft S r hr)
      (jointMomentSeries_functionalEquivWordSeries_symm _)
  rw [jointCFreeCumulantSeries_eq_substLeft_invLeft (cFreeConv φ₁ ψ₁ φ₂ ψ₂) (freeConv ψ₁ ψ₂)
    (freeConv_one ψ₁ ψ₂), hη, ← mul_assoc, WordSeries.mul_invUnit hS, one_mul,
    WordSeries.substLeft_substLeft_invLeft r hS]

/-- Uniqueness of conditionally free convolution. -/
theorem cFreeConv_unique {φ₁ ψ₁ φ₂ ψ₂ χ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hχ : χ 1 = 1)
    (hR : jointCFreeCumulantSeries χ (freeConv ψ₁ ψ₂) SelfAdjointFreeAlgebra.X =
      jointCFreeCumulantSeries φ₁ ψ₁ SelfAdjointFreeAlgebra.X +
        jointCFreeCumulantSeries φ₂ ψ₂ SelfAdjointFreeAlgebra.X) :
    χ = cFreeConv φ₁ ψ₁ φ₂ ψ₂ := by
  apply functional_ext_jointMomentSeries
  rw [jointMomentSeries_eq_invOneSub_jointBooleanCumulantSeries χ hχ,
    jointBooleanCumulantSeries_eq_invUnit_mul_substLeft χ (freeConv ψ₁ ψ₂) (freeConv_one ψ₁ ψ₂),
    hR]
  exact (jointMomentSeries_functionalEquivWordSeries_symm _).symm

theorem cFreeConv_comm (φ₁ ψ₁ φ₂ ψ₂ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    cFreeConv φ₁ ψ₁ φ₂ ψ₂ = cFreeConv φ₂ ψ₂ φ₁ ψ₁ := by
  simp [cFreeConv, freeConv_comm, add_comm]

theorem cFreeConv_assoc (φ₁ ψ₁ φ₂ ψ₂ φ₃ ψ₃ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    cFreeConv (cFreeConv φ₁ ψ₁ φ₂ ψ₂) (freeConv ψ₁ ψ₂) φ₃ ψ₃ =
      cFreeConv φ₁ ψ₁ (cFreeConv φ₂ ψ₂ φ₃ ψ₃) (freeConv ψ₂ ψ₃) := by
  refine cFreeConv_unique (cFreeConv_one _ _ _ _) ?_
  rw [← freeConv_assoc, jointCFreeCumulantSeries_cFreeConv, jointCFreeCumulantSeries_cFreeConv,
    jointCFreeCumulantSeries_cFreeConv, add_assoc]

/-- On equal pairs `(ψ₁, ψ₁)` and `(ψ₂, ψ₂)`, c-free convolution reduces to free convolution. -/
theorem cFreeConv_self (ψ₁ ψ₂ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    cFreeConv ψ₁ ψ₁ ψ₂ ψ₂ = freeConv ψ₁ ψ₂ := by
  symm
  refine cFreeConv_unique (freeConv_one ψ₁ ψ₂) ?_
  simp [jointCFreeCumulantSeries_self]

/-- Relative to `deltaFunctional 0`, c-free convolution reduces to Boolean convolution. -/
theorem cFreeConv_eq_boolConv_of_deltaZero (φ₁ φ₂ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    cFreeConv φ₁ (deltaFunctional 0) φ₂ (deltaFunctional 0) = boolConv φ₁ φ₂ := by
  symm
  refine cFreeConv_unique (boolConv_one φ₁ φ₂) ?_
  rw [freeConv_deltaZero_left (deltaFunctional_one 0),
    jointCFreeCumulantSeries_deltaZero_right, jointCFreeCumulantSeries_deltaZero_right,
    jointCFreeCumulantSeries_deltaZero_right, jointBooleanCumulantSeries_boolConv]

@[simp]
theorem cFreeConv_deltaZero_left {φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hφ : φ 1 = 1)
    (hψ : ψ 1 = 1) :
    cFreeConv (deltaFunctional 0) (deltaFunctional 0) φ ψ = φ := by
  symm
  refine cFreeConv_unique hφ ?_
  rw [freeConv_deltaZero_left hψ, jointCFreeCumulantSeries_self, jointRSeries_deltaZero, zero_add]

@[simp]
theorem cFreeConv_deltaZero_right {φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hφ : φ 1 = 1)
    (hψ : ψ 1 = 1) :
    cFreeConv φ ψ (deltaFunctional 0) (deltaFunctional 0) = φ := by
  rw [cFreeConv_comm, cFreeConv_deltaZero_left hφ hψ]

/-- *Multivariate monotone convolution* `τ ▷ ψ` on `SelfAdjointFreeAlgebra R ι`, defined via the
left multiplicative shift composition
`M^{τ ▷ ψ} = substLeft M^τ M^ψ * M^ψ`. -/
def monotoneConv (τ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    SelfAdjointFreeAlgebra R ι →ₗ[R] R :=
  functionalEquivWordSeries.symm
    (WordSeries.substLeft (jointMomentSeries τ SelfAdjointFreeAlgebra.X)
      (jointMomentSeries ψ SelfAdjointFreeAlgebra.X) *
      jointMomentSeries ψ SelfAdjointFreeAlgebra.X)

lemma jointMomentSeries_monotoneConv (τ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    jointMomentSeries (monotoneConv τ ψ) SelfAdjointFreeAlgebra.X =
      WordSeries.substLeft (jointMomentSeries τ SelfAdjointFreeAlgebra.X)
        (jointMomentSeries ψ SelfAdjointFreeAlgebra.X) *
        jointMomentSeries ψ SelfAdjointFreeAlgebra.X :=
  jointMomentSeries_functionalEquivWordSeries_symm _

@[simp]
lemma monotoneConv_one {τ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hτ : τ 1 = 1) (hψ : ψ 1 = 1) :
    monotoneConv τ ψ 1 = 1 := by
  simp [monotoneConv, hτ, hψ]

/-- *Associativity of multivariate monotone convolution*: `(ρ ▷ τ) ▷ ψ = ρ ▷ (τ ▷ ψ)`. -/
theorem monotoneConv_assoc (ρ τ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    monotoneConv (monotoneConv ρ τ) ψ = monotoneConv ρ (monotoneConv τ ψ) := by
  apply functional_ext_jointMomentSeries
  simp only [jointMomentSeries_monotoneConv, WordSeries.substLeft_mul,
    WordSeries.substLeft_substLeft, mul_assoc]

@[simp]
theorem monotoneConv_deltaZero_left (ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    monotoneConv (deltaFunctional 0) ψ = ψ := by
  apply functional_ext_jointMomentSeries
  rw [jointMomentSeries_monotoneConv, jointMomentSeries_deltaZero, WordSeries.substLeft_one,
    one_mul]

@[simp]
theorem monotoneConv_deltaZero_right (τ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    monotoneConv τ (deltaFunctional 0) = τ := by
  apply functional_ext_jointMomentSeries
  rw [jointMomentSeries_monotoneConv, jointMomentSeries_deltaZero,
    WordSeries.substLeft_one_right, mul_one]

/-- *Point-mass monotone equals Boolean convolution*: for any point mass `δ_a` and any normalized
functional `ψ`, `δ_a ▷ ψ = δ_a ⊎ ψ`. -/
theorem monotoneConv_deltaFunctional_left (a : ι → R)
    {ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hψ : ψ 1 = 1) :
    monotoneConv (deltaFunctional a) ψ = boolConv (deltaFunctional a) ψ := by
  apply functional_ext_jointMomentSeries
  set L := ∑ i : ι, WordSeries.C (a i) * WordSeries.X i
  set M := jointMomentSeries ψ SelfAdjointFreeAlgebra.X
  set η := jointBooleanCumulantSeries ψ SelfAdjointFreeAlgebra.X
  have hL0 : WordSeries.constantCoeff L = 0 := constantCoeff_sum_C_mul_X a
  have hLη0 : WordSeries.constantCoeff (L + η) = 0 := by simp [hL0, η]
  have hηM : (1 - η) * M = 1 :=
    one_sub_jointBooleanCumulantSeries_mul_jointMomentSeries ψ hψ SelfAdjointFreeAlgebra.X
  have hsubL : WordSeries.substLeft (1 - L) M = 1 - M * L := by
    rw [← WordSeries.substLeftAlgHom_apply, map_sub, map_one, WordSeries.substLeftAlgHom_apply,
      substLeft_sum_C_mul_X]
  have hsub_inv : (1 - M * L) * WordSeries.substLeft (WordSeries.invOneSub L) M = 1 := by
    rw [← hsubL, ← WordSeries.substLeft_mul, WordSeries.one_sub_mul_invOneSub hL0,
      WordSeries.substLeft_one]
  have hprod : (1 - η) * (1 - M * L) = 1 - (L + η) := by
    rw [mul_sub, mul_one, ← mul_assoc, hηM, one_mul]; abel
  have hfactor : (1 - (L + η)) * (WordSeries.substLeft (WordSeries.invOneSub L) M * M) = 1 := by
    calc (1 - (L + η)) * (WordSeries.substLeft (WordSeries.invOneSub L) M * M)
        = (1 - η) * ((1 - M * L) * WordSeries.substLeft (WordSeries.invOneSub L) M) * M := by
          rw [← hprod]; simp only [mul_assoc]
      _ = (1 - η) * M := by rw [hsub_inv, mul_one]
      _ = 1 := hηM
  rw [jointMomentSeries_monotoneConv, jointMomentSeries_boolConv,
    jointMomentSeries_deltaFunctional, jointBooleanCumulantSeries_deltaFunctional]
  have h := congrArg (WordSeries.invOneSub (L + η) * ·) hfactor
  rwa [← mul_assoc, WordSeries.invOneSub_mul_one_sub hLη0, one_mul, mul_one] at h

/-- *Two-state transformation* `Φ[ρ, ψ]` on `SelfAdjointFreeAlgebra R ι`: the unique normalized
functional whose c-free cumulant series relative to `ψ` equals the free cumulant series `R^ρ`. -/
def twoStatePhi (ρ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    SelfAdjointFreeAlgebra R ι →ₗ[R] R :=
  let S := jointMomentSeries ψ SelfAdjointFreeAlgebra.X
  functionalEquivWordSeries.symm
    (WordSeries.invOneSub (WordSeries.invUnit S *
      WordSeries.substLeft (jointRSeries ρ SelfAdjointFreeAlgebra.X) S))

@[simp]
lemma twoStatePhi_one (ρ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    twoStatePhi ρ ψ 1 = 1 := by
  simp [twoStatePhi]

/-- *Cumulant characterization of `Φ[ρ, ψ]`*: for normalized `ψ`, `R^{Φ[ρ, ψ], ψ} = R^ρ`. -/
@[simp]
theorem jointCFreeCumulantSeries_twoStatePhi (ρ : SelfAdjointFreeAlgebra R ι →ₗ[R] R)
    {ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hψ : ψ 1 = 1) :
    jointCFreeCumulantSeries (twoStatePhi ρ ψ) ψ SelfAdjointFreeAlgebra.X =
      jointRSeries ρ SelfAdjointFreeAlgebra.X := by
  set S := jointMomentSeries ψ SelfAdjointFreeAlgebra.X
  set r := jointRSeries ρ SelfAdjointFreeAlgebra.X
  have hr : WordSeries.constantCoeff r = 0 := constantCoeff_jointRSeries _ _
  have hS : WordSeries.constantCoeff S = 1 := by simp [S, hψ]
  have hη : jointBooleanCumulantSeries (twoStatePhi ρ ψ) SelfAdjointFreeAlgebra.X =
      WordSeries.invUnit S * WordSeries.substLeft r S :=
    jointBooleanCumulantSeries_of_jointMomentSeries_eq_invOneSub (twoStatePhi ρ ψ)
      (constantCoeff_invUnit_mul_substLeft S r hr)
      (jointMomentSeries_functionalEquivWordSeries_symm _)
  rw [jointCFreeCumulantSeries_eq_substLeft_invLeft (twoStatePhi ρ ψ) ψ hψ, hη, ← mul_assoc,
    WordSeries.mul_invUnit hS, one_mul, WordSeries.substLeft_substLeft_invLeft r hS]

/-- Uniqueness of `Φ[ρ, ψ]`: any normalized functional whose c-free cumulant series relative to
normalized `ψ` equals `R^ρ` is `twoStatePhi ρ ψ`. -/
theorem twoStatePhi_unique {ρ ψ χ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hχ : χ 1 = 1)
    (hψ : ψ 1 = 1)
    (hR : jointCFreeCumulantSeries χ ψ SelfAdjointFreeAlgebra.X =
      jointRSeries ρ SelfAdjointFreeAlgebra.X) :
    χ = twoStatePhi ρ ψ := by
  apply functional_ext_jointMomentSeries
  rw [jointMomentSeries_eq_invOneSub_jointBooleanCumulantSeries χ hχ,
    jointBooleanCumulantSeries_eq_invUnit_mul_substLeft χ ψ hψ, hR]
  exact (jointMomentSeries_functionalEquivWordSeries_symm _).symm

/-- Diagonal specialization: `Φ[ψ, ψ] = ψ` for normalized `ψ`. -/
@[simp]
theorem twoStatePhi_self {ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hψ : ψ 1 = 1) :
    twoStatePhi ψ ψ = ψ :=
  (twoStatePhi_unique hψ hψ (jointCFreeCumulantSeries_self ψ SelfAdjointFreeAlgebra.X)).symm

/-- Zero-point-mass specialization: `Φ[δ_0, ψ] = δ_0` for normalized `ψ`. -/
@[simp]
theorem twoStatePhi_deltaZero_left {ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hψ : ψ 1 = 1) :
    twoStatePhi (deltaFunctional 0) ψ = deltaFunctional 0 := by
  symm
  refine twoStatePhi_unique (deltaFunctional_one 0) hψ ?_
  rw [jointRSeries_deltaZero, jointCFreeCumulantSeries_eq_substLeft_invLeft _ ψ hψ,
    jointBooleanCumulantSeries_deltaZero, mul_zero, WordSeries.substLeft_zero]

/-- Boolean–free correspondence at `ψ = δ_0`: the Boolean cumulant series of `Φ[ρ, δ_0]` equals
the free cumulant series `R^ρ`. -/
@[simp]
theorem jointBooleanCumulantSeries_twoStatePhi_deltaZero (ρ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    jointBooleanCumulantSeries (twoStatePhi ρ (deltaFunctional 0)) SelfAdjointFreeAlgebra.X =
      jointRSeries ρ SelfAdjointFreeAlgebra.X := by
  rw [← jointCFreeCumulantSeries_deltaZero_right,
    jointCFreeCumulantSeries_twoStatePhi ρ (deltaFunctional_one 0)]

/-- *Intertwining of c-free and free convolution by `Φ`*:
`cFreeConv (Φ[ρ₁, ψ₁]) ψ₁ (Φ[ρ₂, ψ₂]) ψ₂ = Φ[ρ₁ ⊞ ρ₂, ψ₁ ⊞ ψ₂]` for normalized `ψ₁, ψ₂`. -/
theorem cFreeConv_twoStatePhi (ρ₁ ρ₂ : SelfAdjointFreeAlgebra R ι →ₗ[R] R)
    {ψ₁ ψ₂ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hψ₁ : ψ₁ 1 = 1) (hψ₂ : ψ₂ 1 = 1) :
    cFreeConv (twoStatePhi ρ₁ ψ₁) ψ₁ (twoStatePhi ρ₂ ψ₂) ψ₂ =
      twoStatePhi (freeConv ρ₁ ρ₂) (freeConv ψ₁ ψ₂) := by
  refine twoStatePhi_unique (cFreeConv_one _ _ _ _) (freeConv_one ψ₁ ψ₂) ?_
  rw [jointCFreeCumulantSeries_cFreeConv, jointCFreeCumulantSeries_twoStatePhi ρ₁ hψ₁,
    jointCFreeCumulantSeries_twoStatePhi ρ₂ hψ₂, jointRSeries_freeConv]

end Transforms

/-! ### Non-Commutativity and Separation Witnesses -/

section Witnesses

private lemma wordSeries_pow_X (n : ℕ) :
    ((WordSeries.X (0 : Fin 1) : WordSeries (Fin 1) ℚ) ^ n) =
      WordSeries.monomial (FreeMonoid.ofList (List.replicate n (0 : Fin 1))) 1 := by
  induction n with
  | zero =>
    ext w; rw [pow_zero, List.replicate_zero, FreeMonoid.ofList_nil, WordSeries.coeff_one,
      WordSeries.coeff_monomial]
  | succ k ih =>
    rw [pow_succ', ih, List.replicate_succ, FreeMonoid.ofList_cons,
      show (WordSeries.X (0 : Fin 1) : WordSeries (Fin 1) ℚ) =
        WordSeries.monomial (FreeMonoid.of 0) 1 by ext v; simp,
      WordSeries.monomial_mul_monomial, one_mul]

/-- *Non-commutativity witness for monotone convolution*: there exist normalized functionals
`τ, ψ` on `SelfAdjointFreeAlgebra ℚ (Fin 1)` with `monotoneConv τ ψ ≠ monotoneConv ψ τ`. -/
theorem exists_monotoneConv_ne_comm :
    ∃ τ ψ : SelfAdjointFreeAlgebra ℚ (Fin 1) →ₗ[ℚ] ℚ,
      τ 1 = 1 ∧ ψ 1 = 1 ∧ monotoneConv τ ψ ≠ monotoneConv ψ τ := by
  let x : WordSeries (Fin 1) ℚ := WordSeries.X 0
  let τ : SelfAdjointFreeAlgebra ℚ (Fin 1) →ₗ[ℚ] ℚ := functionalEquivWordSeries.symm (1 + x)
  let ψ : SelfAdjointFreeAlgebra ℚ (Fin 1) →ₗ[ℚ] ℚ :=
    functionalEquivWordSeries.symm (1 + (2 : ℚ) • x)
  refine ⟨τ, ψ, by simp [τ, x], by simp [ψ, x, WordSeries.constantCoeff_apply], fun hEq ↦ ?_⟩
  have hM := congrArg functionalEquivWordSeries hEq
  simp only [functionalEquivWordSeries_apply, jointMomentSeries_monotoneConv, τ, ψ,
    jointMomentSeries_functionalEquivWordSeries_symm, WordSeries.substLeft_add,
    WordSeries.substLeft_one, WordSeries.substLeft_smul, WordSeries.substLeft_X, x] at hM
  have hL : (1 + (1 + (2 : ℚ) • WordSeries.X (0 : Fin 1)) * WordSeries.X 0) *
      (1 + (2 : ℚ) • WordSeries.X 0) =
      1 + (3 : ℚ) • x + (4 : ℚ) • (x ^ 2) + (4 : ℚ) • (x ^ 3) := by
    ext w
    simp only [x, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← pow_two,
      ← pow_succ, WordSeries.coeff_add, WordSeries.coeff_smul, smul_eq_mul]
    ring
  have hR : (1 + (2 : ℚ) • ((1 + WordSeries.X (0 : Fin 1)) * WordSeries.X 0)) *
      (1 + WordSeries.X 0) =
      1 + (3 : ℚ) • x + (4 : ℚ) • (x ^ 2) + (2 : ℚ) • (x ^ 3) := by
    ext w
    simp only [x, mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, ← pow_two,
      ← pow_succ, WordSeries.coeff_add, WordSeries.coeff_smul, smul_eq_mul]
    ring
  rw [hL, hR] at hM
  let w₃ : FreeMonoid (Fin 1) := FreeMonoid.ofList [(0 : Fin 1), 0, 0]
  have hc := congrArg (WordSeries.coeff w₃) hM
  have hpow : ∀ k : ℕ, WordSeries.coeff w₃ ((WordSeries.X (0 : Fin 1) : WordSeries (Fin 1) ℚ) ^ k) =
      if k = 3 then 1 else 0 := fun k ↦ by
    rw [wordSeries_pow_X k, WordSeries.coeff_monomial]
    by_cases hk : k = 3
    · subst hk; simp [w₃]
    · have hne : w₃ ≠ FreeMonoid.ofList (List.replicate k (0 : Fin 1)) := fun h ↦
        hk (by simpa [w₃] using (congrArg (fun v : FreeMonoid (Fin 1) ↦ v.toList.length) h).symm)
      simp [hk, hne]
  have h0 := hpow 0; rw [pow_zero] at h0
  have h1 := hpow 1; rw [pow_one] at h1
  simp only [x, WordSeries.coeff_add, WordSeries.coeff_smul, smul_eq_mul, h0, h1, hpow 2,
    hpow 3] at hc
  norm_num at hc

/-- *Separation witness for free vs Boolean convolution*: there exists a normalized functional `φ`
on `SelfAdjointFreeAlgebra ℚ (Fin 1)` with `freeConv φ φ ≠ boolConv φ φ`. -/
theorem exists_freeConv_ne_boolConv :
    ∃ φ : SelfAdjointFreeAlgebra ℚ (Fin 1) →ₗ[ℚ] ℚ,
      φ 1 = 1 ∧ freeConv φ φ ≠ boolConv φ φ := by
  let x : WordSeries (Fin 1) ℚ := WordSeries.X 0
  let φ : SelfAdjointFreeAlgebra ℚ (Fin 1) →ₗ[ℚ] ℚ :=
    functionalEquivWordSeries.symm (momentSeriesOfRSeries (x ^ 2))
  have hx2_0 : WordSeries.constantCoeff (x ^ 2) = 0 := by simp [x]
  have hφ : φ 1 = 1 := by simp [φ]
  refine ⟨φ, hφ, fun hEq ↦ ?_⟩
  have hRφ : jointRSeries φ SelfAdjointFreeAlgebra.X = x ^ 2 :=
    jointRSeries_of_jointMomentSeries_eq_momentSeriesOfRSeries φ hx2_0
      (jointMomentSeries_functionalEquivWordSeries_symm _)
  have hmul_x : ∀ (f : WordSeries (Fin 1) ℚ) (l : List (Fin 1)),
      WordSeries.coeff (FreeMonoid.ofList (l ++ [0])) (f * x) =
        WordSeries.coeff (FreeMonoid.ofList l) f := fun f l ↦ by
    have heq : FreeMonoid.ofList (l ++ [0]) = FreeMonoid.ofList l * FreeMonoid.of 0 :=
      FreeMonoid.ext (by simp)
    rw [heq, show x = WordSeries.monomial (FreeMonoid.of 0) 1 by ext v; simp [x],
      WordSeries.coeff_mul_monomial, mul_one]
  have hM_coeff : ∀ c : ℚ, ∀ M : WordSeries (Fin 1) ℚ,
      M = 1 + c • WordSeries.substLeft (x ^ 2) M →
      WordSeries.coeff (FreeMonoid.ofList []) M = 1 ∧
      WordSeries.coeff (FreeMonoid.ofList [0]) M = 0 ∧
      WordSeries.coeff (FreeMonoid.ofList [0, 0]) M = c ∧
      WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0]) M = 2 * c ^ 2 := by
    intro c M hM
    have hsub : WordSeries.substLeft (x ^ 2) M = M * x * (M * x) := by simp [x, pow_two]
    rw [hsub] at hM
    have h0 : WordSeries.coeff (FreeMonoid.ofList []) M = 1 := by
      have h := congrArg (WordSeries.coeff 1) hM
      rw [WordSeries.coeff_add, WordSeries.coeff_one, ite_eq_left rfl,
        WordSeries.coeff_smul, smul_eq_mul,
        show WordSeries.coeff 1 (M * x * (M * x)) = WordSeries.constantCoeff (M * x * (M * x))
          from (WordSeries.constantCoeff_apply _).symm,
        map_mul, map_mul, WordSeries.constantCoeff_X, mul_zero, zero_mul, mul_zero, add_zero] at h
      simpa [FreeMonoid.ofList_nil] using h
    have ht0 : WordSeries.coeff (FreeMonoid.ofList []) (M * x) = 0 := by
      rw [FreeMonoid.ofList_nil, ← WordSeries.constantCoeff_apply]; simp [x]
    have ht1 : WordSeries.coeff (FreeMonoid.ofList [0]) (M * x) = 1 := by
      have h := hmul_x M []
      rw [h0] at h
      exact h
    have h1 : WordSeries.coeff (FreeMonoid.ofList [0]) M = 0 := by
      have h := congrArg (WordSeries.coeff (FreeMonoid.ofList [0])) hM
      have hne : (FreeMonoid.ofList [(0 : Fin 1)]) ≠ 1 := fun e ↦ by
        simpa using congrArg (fun v : FreeMonoid (Fin 1) ↦ v.toList.length) e
      rw [WordSeries.coeff_add, WordSeries.coeff_one, ite_eq_right hne, zero_add,
        WordSeries.coeff_smul, smul_eq_mul,
        show FreeMonoid.ofList [(0 : Fin 1)] = FreeMonoid.ofList ([] ++ [0]) from rfl,
        ← mul_assoc, hmul_x, FreeMonoid.ofList_nil, ← WordSeries.constantCoeff_apply,
        map_mul, map_mul, WordSeries.constantCoeff_X, mul_zero, zero_mul, mul_zero] at h
      exact h
    have ht2 : WordSeries.coeff (FreeMonoid.ofList [0, 0]) (M * x) = 0 := by
      have h := hmul_x M [0]; rw [h1] at h; exact h
    have h2 : WordSeries.coeff (FreeMonoid.ofList [0, 0]) M = c := by
      have h := congrArg (WordSeries.coeff (FreeMonoid.ofList [0, 0])) hM
      have hne : (FreeMonoid.ofList [(0 : Fin 1), 0]) ≠ 1 := fun e ↦ by
        simpa using congrArg (fun v : FreeMonoid (Fin 1) ↦ v.toList.length) e
      rw [WordSeries.coeff_add, WordSeries.coeff_one, ite_eq_right hne, zero_add,
        WordSeries.coeff_smul, smul_eq_mul,
        show FreeMonoid.ofList [(0 : Fin 1), 0] = FreeMonoid.ofList ([0] ++ [0]) from rfl,
        ← mul_assoc, hmul_x, WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.length_cons,
        List.length_nil, List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
        ht0, ht1, h0] at h
      change WordSeries.coeff (FreeMonoid.ofList [0, 0]) M =
        c * (0 * WordSeries.coeff (FreeMonoid.ofList [0]) M + 1 * 1) at h
      linarith
    have ht3 : WordSeries.coeff (FreeMonoid.ofList [0, 0, 0]) (M * x) = c := by
      have h := hmul_x M [0, 0]; rw [h2] at h; exact h
    have h4 : WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0]) M = 2 * c ^ 2 := by
      have h := congrArg (WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0])) hM
      have hne : (FreeMonoid.ofList [(0 : Fin 1), 0, 0, 0]) ≠ 1 := fun e ↦ by
        simpa using congrArg (fun v : FreeMonoid (Fin 1) ↦ v.toList.length) e
      rw [WordSeries.coeff_add, WordSeries.coeff_one, ite_eq_right hne, zero_add,
        WordSeries.coeff_smul, smul_eq_mul,
        show FreeMonoid.ofList [(0 : Fin 1), 0, 0, 0] =
          FreeMonoid.ofList ([0, 0, 0] ++ [0]) from rfl,
        ← mul_assoc, hmul_x, WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal] at h
      simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
        ht0, ht1, ht2, ht3, h0, h1, h2] at h
      change WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0]) M =
        c * (0 * WordSeries.coeff (FreeMonoid.ofList [0, 0, 0]) M + 1 * c + 0 * 0 + c * 1) at h
      linarith
    exact ⟨h0, h1, h2, h4⟩
  have hMφ := hM_coeff 1 (jointMomentSeries φ SelfAdjointFreeAlgebra.X) <| by
    simpa [hRφ, one_smul] using
      jointMomentSeries_eq_one_add_substLeft_jointRSeries φ hφ SelfAdjointFreeAlgebra.X
  have hMfree := hM_coeff 2 (jointMomentSeries (freeConv φ φ) SelfAdjointFreeAlgebra.X) <| by
    have h := jointMomentSeries_eq_one_add_substLeft_jointRSeries (freeConv φ φ)
      (freeConv_one φ φ) SelfAdjointFreeAlgebra.X
    rw [jointRSeries_freeConv, hRφ, show x ^ 2 + x ^ 2 = (2 : ℚ) • x ^ 2 by rw [two_smul],
      WordSeries.substLeft_smul] at h
    exact h
  have hη_coeff : ∀ (f : SelfAdjointFreeAlgebra ℚ (Fin 1) →ₗ[ℚ] ℚ), f 1 = 1 →
      WordSeries.coeff (FreeMonoid.ofList [0]) (jointMomentSeries f SelfAdjointFreeAlgebra.X) = 0 →
      WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0])
          (jointBooleanCumulantSeries f SelfAdjointFreeAlgebra.X) =
        WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0])
          (jointMomentSeries f SelfAdjointFreeAlgebra.X) -
        WordSeries.coeff (FreeMonoid.ofList [0, 0])
          (jointMomentSeries f SelfAdjointFreeAlgebra.X) ^ 2 := by
    intro f hf hf1
    have hrec := jointMomentSeries_eq_one_add_jointBooleanCumulantSeries_mul f hf
      SelfAdjointFreeAlgebra.X
    have hf0 : WordSeries.coeff (FreeMonoid.ofList [])
        (jointMomentSeries f SelfAdjointFreeAlgebra.X) = 1 := by
      simpa [FreeMonoid.ofList_nil, WordSeries.constantCoeff_apply] using hf
    have hη0 : WordSeries.coeff (FreeMonoid.ofList [])
        (jointBooleanCumulantSeries f SelfAdjointFreeAlgebra.X) = 0 := by
      simp [FreeMonoid.ofList_nil, ← WordSeries.constantCoeff_apply]
    have hη1 : WordSeries.coeff (FreeMonoid.ofList [0])
        (jointBooleanCumulantSeries f SelfAdjointFreeAlgebra.X) = 0 := by
      have h := congrArg (WordSeries.coeff (FreeMonoid.ofList [0])) hrec
      have hne : (FreeMonoid.ofList [(0 : Fin 1)]) ≠ 1 := fun e ↦ by
        simpa using congrArg (fun v : FreeMonoid (Fin 1) ↦ v.toList.length) e
      rw [WordSeries.coeff_add, WordSeries.coeff_one, ite_eq_right hne, zero_add,
        WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal] at h
      simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
        hη0, hf0, hf1] at h
      linarith
    have hη2 : WordSeries.coeff (FreeMonoid.ofList [0, 0])
        (jointBooleanCumulantSeries f SelfAdjointFreeAlgebra.X) =
        WordSeries.coeff (FreeMonoid.ofList [0, 0])
          (jointMomentSeries f SelfAdjointFreeAlgebra.X) := by
      have h := congrArg (WordSeries.coeff (FreeMonoid.ofList [0, 0])) hrec
      have hne : (FreeMonoid.ofList [(0 : Fin 1), 0]) ≠ 1 := fun e ↦ by
        simpa using congrArg (fun v : FreeMonoid (Fin 1) ↦ v.toList.length) e
      rw [WordSeries.coeff_add, WordSeries.coeff_one, ite_eq_right hne, zero_add,
        WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal] at h
      simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
        hη0, hη1, hf0, hf1] at h
      linarith
    have h := congrArg (WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0])) hrec
    have hne : (FreeMonoid.ofList [(0 : Fin 1), 0, 0, 0]) ≠ 1 := fun e ↦ by
      simpa using congrArg (fun v : FreeMonoid (Fin 1) ↦ v.toList.length) e
    rw [WordSeries.coeff_add, WordSeries.coeff_one, ite_eq_right hne, zero_add,
      WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal] at h
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
      hη0, hη1, hη2, hf0, hf1] at h
    linarith
  have hηφ4 : WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0])
      (jointBooleanCumulantSeries φ SelfAdjointFreeAlgebra.X) = 1 := by
    rw [hη_coeff φ hφ hMφ.2.1, hMφ.2.2.1, hMφ.2.2.2]; norm_num
  have hηfree4 : WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0])
      (jointBooleanCumulantSeries (freeConv φ φ) SelfAdjointFreeAlgebra.X) = 4 := by
    rw [hη_coeff (freeConv φ φ) (freeConv_one φ φ) hMfree.2.1, hMfree.2.2.1, hMfree.2.2.2]
    norm_num
  have hc : WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0])
      (jointBooleanCumulantSeries (freeConv φ φ) SelfAdjointFreeAlgebra.X) =
      WordSeries.coeff (FreeMonoid.ofList [0, 0, 0, 0])
        (jointBooleanCumulantSeries (boolConv φ φ) SelfAdjointFreeAlgebra.X) := by
    rw [hEq]
  rw [hηfree4, jointBooleanCumulantSeries_boolConv, WordSeries.coeff_add, hηφ4] at hc
  norm_num at hc

end Witnesses

end ProbabilityTheory
