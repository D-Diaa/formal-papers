module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite Sesquilinear Gram Representations Across Split, Inert, and Ramified Quotients

Formalizes finite $\sigma$-sesquilinear Gram representation sets and counts over commutative rings
with involution, following Shimura (1997, Section 19.1-19.3) and Kudla and Rallis (1988,
Section 1-2):

1. The $\sigma$-sesquilinear adjoint $X^\sigma = (\sigma(X))^\top$, $\sigma$-Hermitian predicate
   `IsSigmaHermitian`, Gram operator $\mathcal{G}_\sigma(S, X) = X^\sigma S X$, finite
   representation locus `gramRepFinset`, and representation count `gramRepCount` ($A_\sigma(S, T)$),
   together with fiber partition $\sum_T A_\sigma(S, T) = |R|^{n m}$, left/right $\mathrm{GL}$
   congruence invariance, and functoriality under $\sigma$-equivariant ring isomorphisms.
2. Split-place product quotients $(\mathbb{Z}/N\mathbb{Z}) \times (\mathbb{Z}/N\mathbb{Z})$ with
   coordinate-swap involution `splitSwapInvolution`, proving the exact split-place equivalence
   $A_{\tau_N}(\iota_{\mathrm{sp}}(S_0), \iota_{\mathrm{sp}}(T_0)) = B_N(S_0, T_0)$ reducing
   Hermitian representations to bilinear matrix factorizations $X_2^\top S_0 X_1 = T_0$.
3. The unified rank-two quadratic order quotient ring
   `QuadQuotient t ν N` $= (\mathbb{Z}/N\mathbb{Z})[\theta] / (\theta^2 - t\theta + \nu)$ with
   Galois conjugation `quadConj`, trace, norm, reduction tower homomorphisms `quadReduce`, the
   split Chinese Remainder isomorphism `quadSplitEquiv`, and concrete rank-$1$ counts across split
   ($p = 5$), inert ($p = 3$), and ramified ($\theta^2 + 3 = 0 \pmod 3$) regimes, including a
   ramified norm-obstruction sharpness counterexample.

All results are proved under standard Lean axioms.

## Main declarations

- `UnitaryShimura.HenselHermitianDensity.sesquilinearAdjoint`
- `UnitaryShimura.HenselHermitianDensity.IsSigmaHermitian`
- `UnitaryShimura.HenselHermitianDensity.sesquilinearGram`
- `UnitaryShimura.HenselHermitianDensity.gramRepFinset`
- `UnitaryShimura.HenselHermitianDensity.gramRepCount`
- `UnitaryShimura.HenselHermitianDensity.gramRepCount_left_congr`
- `UnitaryShimura.HenselHermitianDensity.gramRepCount_right_congr`
- `UnitaryShimura.HenselHermitianDensity.gramRepCount_equiv`
- `UnitaryShimura.HenselHermitianDensity.splitSwapInvolution`
- `UnitaryShimura.HenselHermitianDensity.splitBilinearFactorCount`
- `UnitaryShimura.HenselHermitianDensity.gramRepCount_split_eq_bilinearFactorCount`
- `UnitaryShimura.HenselHermitianDensity.QuadQuotient`
- `UnitaryShimura.HenselHermitianDensity.quadConj`
- `UnitaryShimura.HenselHermitianDensity.quadSplitEquiv`
- `UnitaryShimura.HenselHermitianDensity.ramified_mod3_norm_obstruction`

## Source correspondence

- G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS, Section 19.1-19.3 (`\label{sec:hhd-sesquilinear-gram-count}`).
- S. S. Kudla and S. Rallis (1988), *On the Weil-Siegel formula*, *J. Reine Angew. Math.* 387,
  1-68, Section 1-2.
-/

@[expose] public section
noncomputable section

namespace UnitaryShimura.HenselHermitianDensity

open Matrix

/-! ### 1. Sesquilinear Adjoints, Gram Operators, and Congruence Invariance -/

/-- The `σ`-sesquilinear adjoint `X^σ = (X.map σ)ᵀ` over a ring with endomorphism `σ`. -/
def sesquilinearAdjoint {R : Type*} [CommRing R] (σ : R →+* R)
    {α β : Type*} (X : Matrix α β R) : Matrix β α R :=
  (X.map σ).transpose

theorem sesquilinearAdjoint_def {R : Type*} [CommRing R] (σ : R →+* R)
    {α β : Type*} (X : Matrix α β R) :
    sesquilinearAdjoint σ X = (X.map σ).transpose :=
  rfl

@[scoped simp]
theorem sesquilinearAdjoint_apply {R : Type*} [CommRing R] (σ : R →+* R)
    {α β : Type*} (X : Matrix α β R) (j : β) (i : α) :
    sesquilinearAdjoint σ X j i = σ (X i j) :=
  rfl

@[scoped simp]
theorem sesquilinearAdjoint_zero {R : Type*} [CommRing R] (σ : R →+* R) (α β : Type*) :
    sesquilinearAdjoint σ (0 : Matrix α β R) = 0 := by
  ext j i
  simp

@[scoped simp]
theorem sesquilinearAdjoint_one {R : Type*} [CommRing R] (σ : R →+* R)
    (α : Type*) [DecidableEq α] :
    sesquilinearAdjoint σ (1 : Matrix α α R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · have hsymm : j ≠ i := Ne.symm h
    simp [h, hsymm]

theorem sesquilinearAdjoint_add {R : Type*} [CommRing R] (σ : R →+* R)
    {α β : Type*} (X Y : Matrix α β R) :
    sesquilinearAdjoint σ (X + Y) = sesquilinearAdjoint σ X + sesquilinearAdjoint σ Y := by
  ext j i
  simp

theorem sesquilinearAdjoint_sub {R : Type*} [CommRing R] (σ : R →+* R)
    {α β : Type*} (X Y : Matrix α β R) :
    sesquilinearAdjoint σ (X - Y) = sesquilinearAdjoint σ X - sesquilinearAdjoint σ Y := by
  ext j i
  simp

theorem sesquilinearAdjoint_neg {R : Type*} [CommRing R] (σ : R →+* R)
    {α β : Type*} (X : Matrix α β R) :
    sesquilinearAdjoint σ (-X) = -sesquilinearAdjoint σ X := by
  ext j i
  simp

/-- Multiplicative anti-homomorphism law `(X * Y)^σ = Y^σ * X^σ`. -/
theorem sesquilinearAdjoint_mul {R : Type*} [CommRing R] (σ : R →+* R)
    {α β γ : Type*} [Fintype β] (X : Matrix α β R) (Y : Matrix β γ R) :
    sesquilinearAdjoint σ (X * Y) = sesquilinearAdjoint σ Y * sesquilinearAdjoint σ X := by
  ext k i
  simp [Matrix.mul_apply, mul_comm]

/-- Involutivity `(X^σ)^σ = X` whenever `σ` is involutive. -/
theorem sesquilinearAdjoint_involutive {R : Type*} [CommRing R] {σ : R →+* R}
    (hσ : Function.Involutive σ) {α β : Type*} (X : Matrix α β R) :
    sesquilinearAdjoint σ (sesquilinearAdjoint σ X) = X := by
  ext i j
  simp [hσ (X i j)]

/-- Predicate that a square matrix `S` is `σ`-Hermitian (`S^σ = S`). -/
def IsSigmaHermitian {R : Type*} [CommRing R] (σ : R →+* R)
    {α : Type*} (S : Matrix α α R) : Prop :=
  sesquilinearAdjoint σ S = S

theorem isSigmaHermitian_iff {R : Type*} [CommRing R] (σ : R →+* R)
    {α : Type*} (S : Matrix α α R) :
    IsSigmaHermitian σ S ↔ sesquilinearAdjoint σ S = S :=
  Iff.rfl

/-- Zero matrix is `σ`-Hermitian (first producer). -/
theorem isSigmaHermitian_zero {R : Type*} [CommRing R] (σ : R →+* R) (α : Type*) :
    IsSigmaHermitian σ (0 : Matrix α α R) :=
  sesquilinearAdjoint_zero σ α α

/-- Identity matrix is `σ`-Hermitian (second producer). -/
theorem isSigmaHermitian_one {R : Type*} [CommRing R] (σ : R →+* R)
    (α : Type*) [DecidableEq α] :
    IsSigmaHermitian σ (1 : Matrix α α R) :=
  sesquilinearAdjoint_one σ α

theorem IsSigmaHermitian.add {R : Type*} [CommRing R] {σ : R →+* R} {α : Type*}
    {S₁ S₂ : Matrix α α R} (h₁ : IsSigmaHermitian σ S₁) (h₂ : IsSigmaHermitian σ S₂) :
    IsSigmaHermitian σ (S₁ + S₂) := by
  rw [isSigmaHermitian_iff, sesquilinearAdjoint_add, h₁, h₂]

theorem IsSigmaHermitian.sub {R : Type*} [CommRing R] {σ : R →+* R} {α : Type*}
    {S₁ S₂ : Matrix α α R} (h₁ : IsSigmaHermitian σ S₁) (h₂ : IsSigmaHermitian σ S₂) :
    IsSigmaHermitian σ (S₁ - S₂) := by
  rw [isSigmaHermitian_iff, sesquilinearAdjoint_sub, h₁, h₂]

/-- The `σ`-sesquilinear Gram matrix `𝒢_σ(S, X) = X^σ * S * X`. -/
def sesquilinearGram {R : Type*} [CommRing R] (σ : R →+* R)
    {n m : ℕ} (S : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  sesquilinearAdjoint σ X * S * X

theorem sesquilinearGram_def {R : Type*} [CommRing R] (σ : R →+* R)
    {n m : ℕ} (S : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    sesquilinearGram σ S X = sesquilinearAdjoint σ X * S * X :=
  rfl

@[scoped simp]
theorem sesquilinearGram_zero_right {R : Type*} [CommRing R] (σ : R →+* R)
    {n m : ℕ} (S : Matrix (Fin n) (Fin n) R) :
    sesquilinearGram σ S (0 : Matrix (Fin n) (Fin m) R) = 0 := by
  simp [sesquilinearGram]

@[scoped simp]
theorem sesquilinearGram_zero_form {R : Type*} [CommRing R] (σ : R →+* R)
    {n m : ℕ} (X : Matrix (Fin n) (Fin m) R) :
    sesquilinearGram σ (0 : Matrix (Fin n) (Fin n) R) X = 0 := by
  simp [sesquilinearGram]

@[scoped simp]
theorem sesquilinearGram_one_right {R : Type*} [CommRing R] (σ : R →+* R)
    {n : ℕ} (S : Matrix (Fin n) (Fin n) R) :
    sesquilinearGram σ S (1 : Matrix (Fin n) (Fin n) R) = S := by
  simp [sesquilinearGram]

/-- Right congruence law `𝒢_σ(S, X * Y) = Y^σ * 𝒢_σ(S, X) * Y`. -/
theorem sesquilinearGram_mul_right {R : Type*} [CommRing R] (σ : R →+* R)
    {n m k : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (X : Matrix (Fin n) (Fin m) R) (Y : Matrix (Fin m) (Fin k) R) :
    sesquilinearGram σ S (X * Y) =
      sesquilinearAdjoint σ Y * sesquilinearGram σ S X * Y := by
  rw [sesquilinearGram_def, sesquilinearGram_def, sesquilinearAdjoint_mul]
  simp only [Matrix.mul_assoc]

/-- Left congruence law `𝒢_σ(U^σ * S * U, X) = 𝒢_σ(S, U * X)`. -/
theorem sesquilinearGram_left_congr {R : Type*} [CommRing R] (σ : R →+* R)
    {n m : ℕ} (S U : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    sesquilinearGram σ (sesquilinearAdjoint σ U * S * U) X =
      sesquilinearGram σ S (U * X) := by
  rw [sesquilinearGram_def, sesquilinearGram_def, sesquilinearAdjoint_mul]
  simp only [Matrix.mul_assoc]

/-- Whenever `σ` is involutive and `S` is `σ`-Hermitian, `𝒢_σ(S, X)` is `σ`-Hermitian. -/
theorem isSigmaHermitian_sesquilinearGram {R : Type*} [CommRing R] {σ : R →+* R}
    (hσ : Function.Involutive σ) {n m : ℕ} {S : Matrix (Fin n) (Fin n) R}
    (hS : IsSigmaHermitian σ S) (X : Matrix (Fin n) (Fin m) R) :
    IsSigmaHermitian σ (sesquilinearGram σ S X) := by
  rw [isSigmaHermitian_iff, sesquilinearGram_def, sesquilinearAdjoint_mul,
    sesquilinearAdjoint_mul, sesquilinearAdjoint_involutive hσ, hS]
  simp only [Matrix.mul_assoc]

/-- Functoriality of `sesquilinearGram` under any `σ`-equivariant ring homomorphism. -/
theorem sesquilinearGram_map_ringHom {R R' : Type*} [CommRing R] [CommRing R']
    {σ : R →+* R} {σ' : R' →+* R'} (φ : R →+* R')
    (hφ : ∀ r : R, φ (σ r) = σ' (φ r))
    {n m : ℕ} (S : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    (sesquilinearGram σ S X).map φ =
      sesquilinearGram σ' (S.map φ) (X.map φ) := by
  ext i j
  simp [sesquilinearGram, Matrix.mul_apply, hφ]

/-- Finite representation locus `ℛ_σ(S, T) = {X ∈ M_{n, m}(R) | X^σ S X = T}`. -/
def gramRepFinset {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin m) (Fin m) R) : Finset (Matrix (Fin n) (Fin m) R) :=
  Finset.univ.filter (fun X => sesquilinearGram σ S X = T)

theorem gramRepFinset_def {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin m) (Fin m) R) :
    gramRepFinset σ S T = Finset.univ.filter (fun X => sesquilinearGram σ S X = T) :=
  rfl

@[scoped simp]
theorem mem_gramRepFinset_iff {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin m) (Fin m) R) (X : Matrix (Fin n) (Fin m) R) :
    X ∈ gramRepFinset σ S T ↔ sesquilinearGram σ S X = T := by
  simp [gramRepFinset]

/-- Zero matrix lies in `gramRepFinset σ S 0` (first producer). -/
theorem zero_mem_gramRepFinset_zero {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R) :
    (0 : Matrix (Fin n) (Fin m) R) ∈ gramRepFinset σ S 0 := by
  simp

/-- Identity matrix lies in `gramRepFinset σ S S` (second producer). -/
theorem one_mem_gramRepFinset_self {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n : ℕ} (S : Matrix (Fin n) (Fin n) R) :
    (1 : Matrix (Fin n) (Fin n) R) ∈ gramRepFinset σ S S := by
  simp

/-- Finite representation count `A_σ(S, T) = #(gramRepFinset σ S T)`. -/
def gramRepCount {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin m) (Fin m) R) : ℕ :=
  (gramRepFinset σ S T).card

theorem gramRepCount_def {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin m) (Fin m) R) :
    gramRepCount σ S T = (gramRepFinset σ S T).card :=
  rfl

/-- Positivity of the zero-target representation count `1 ≤ A_σ(S, 0)` (first producer). -/
theorem gramRepCount_zero_pos {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R) :
    1 ≤ gramRepCount σ S (0 : Matrix (Fin m) (Fin m) R) :=
  Finset.card_pos.mpr ⟨0, zero_mem_gramRepFinset_zero σ S⟩

/-- Positivity of the self-representation count `1 ≤ A_σ(S, S)` (second producer). -/
theorem gramRepCount_self_pos {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n : ℕ} (S : Matrix (Fin n) (Fin n) R) :
    1 ≤ gramRepCount σ S S :=
  Finset.card_pos.mpr ⟨1, one_mem_gramRepFinset_self σ S⟩

/-- Exhaustive fiber partition: `∑_T A_σ(S, T) = |R|^{n m}`. -/
theorem sum_gramRepCount_eq_card {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R) :
    (∑ T : Matrix (Fin m) (Fin m) R, gramRepCount σ S T) =
      Fintype.card R ^ (n * m) := by
  have hpart : (∑ T : Matrix (Fin m) (Fin m) R, gramRepCount σ S T) =
      Fintype.card (Matrix (Fin n) (Fin m) R) := by
    simp only [gramRepCount_def, gramRepFinset_def, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ X : Matrix (Fin n) (Fin m) R,
        (∑ T : Matrix (Fin m) (Fin m) R, if sesquilinearGram σ S X = T then 1 else 0) = 1 := by
      intro X
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [hpart]
  change Fintype.card (Fin n → Fin m → R) = Fintype.card R ^ (n * m)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, mul_comm]

/-- Left congruence invariance: for `U ∈ GL_n(R)`, `A_σ(U^σ S U, T) = A_σ(S, T)`. -/
theorem gramRepCount_left_congr {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin m) (Fin m) R) (U : GL (Fin n) R) :
    gramRepCount σ (sesquilinearAdjoint σ U.val * S * U.val) T =
      gramRepCount σ S T := by
  rw [gramRepCount_def, gramRepCount_def]
  refine Finset.card_bij (fun X _ => U.val * X) ?_ ?_ ?_
  · intro X hX
    rw [mem_gramRepFinset_iff] at hX ⊢
    rwa [← sesquilinearGram_left_congr]
  · intro X₁ _ X₂ _ h
    calc
      X₁ = ((U⁻¹).val * U.val) * X₁ := by rw [U.inv_mul, Matrix.one_mul]
      _ = (U⁻¹).val * (U.val * X₁) := by rw [Matrix.mul_assoc]
      _ = (U⁻¹).val * (U.val * X₂) := by rw [h]
      _ = ((U⁻¹).val * U.val) * X₂ := by rw [← Matrix.mul_assoc]
      _ = X₂ := by rw [U.inv_mul, Matrix.one_mul]
  · intro Y hY
    refine ⟨(U⁻¹).val * Y, ?_, ?_⟩
    · rw [mem_gramRepFinset_iff] at hY ⊢
      rw [sesquilinearGram_left_congr, ← Matrix.mul_assoc, U.mul_inv, Matrix.one_mul]
      exact hY
    · rw [← Matrix.mul_assoc, U.mul_inv, Matrix.one_mul]

/-- Right congruence invariance: for `V ∈ GL_m(R)`, `A_σ(S, V^σ T V) = A_σ(S, T)`. -/
theorem gramRepCount_right_congr {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin m) (Fin m) R) (V : GL (Fin m) R) :
    gramRepCount σ S (sesquilinearAdjoint σ V.val * T * V.val) =
      gramRepCount σ S T := by
  symm
  rw [gramRepCount_def, gramRepCount_def]
  refine Finset.card_bij (fun X _ => X * V.val) ?_ ?_ ?_
  · intro X hX
    rw [mem_gramRepFinset_iff] at hX ⊢
    rw [sesquilinearGram_mul_right, hX]
  · intro X₁ _ X₂ _ h
    calc
      X₁ = X₁ * (V.val * (V⁻¹).val) := by rw [V.mul_inv, Matrix.mul_one]
      _ = (X₁ * V.val) * (V⁻¹).val := by rw [← Matrix.mul_assoc]
      _ = (X₂ * V.val) * (V⁻¹).val := by rw [h]
      _ = X₂ * (V.val * (V⁻¹).val) := by rw [Matrix.mul_assoc]
      _ = X₂ := by rw [V.mul_inv, Matrix.mul_one]
  · intro Y hY
    refine ⟨Y * (V⁻¹).val, ?_, ?_⟩
    · rw [mem_gramRepFinset_iff] at hY ⊢
      have hadj_inv : sesquilinearAdjoint σ (V⁻¹).val * sesquilinearAdjoint σ V.val = 1 := by
        rw [← sesquilinearAdjoint_mul, V.mul_inv, sesquilinearAdjoint_one]
      rw [sesquilinearGram_mul_right, hY]
      calc
        sesquilinearAdjoint σ (V⁻¹).val * (sesquilinearAdjoint σ V.val * T * V.val) * (V⁻¹).val
            = (sesquilinearAdjoint σ (V⁻¹).val * sesquilinearAdjoint σ V.val) * T *
                (V.val * (V⁻¹).val) := by
              simp only [Matrix.mul_assoc]
        _ = T := by rw [hadj_inv, Matrix.one_mul, V.mul_inv, Matrix.mul_one]
    · rw [Matrix.mul_assoc, V.inv_mul, Matrix.mul_one]

/-- Functorial invariance of `gramRepCount` under any `σ`-equivariant ring isomorphism. -/
theorem gramRepCount_equiv {R R' : Type*} [CommRing R] [CommRing R']
    [Fintype R] [Fintype R'] [DecidableEq R] [DecidableEq R']
    {σ : R →+* R} {σ' : R' →+* R'} (e : R ≃+* R')
    (he : ∀ r : R, e (σ r) = σ' (e r))
    {n m : ℕ} (S : Matrix (Fin n) (Fin n) R) (T : Matrix (Fin m) (Fin m) R) :
    gramRepCount σ' (S.map e.toRingHom) (T.map e.toRingHom) = gramRepCount σ S T := by
  symm
  rw [gramRepCount_def, gramRepCount_def]
  refine Finset.card_bij (fun X _ => X.map e.toRingHom) ?_ ?_ ?_
  · intro X hX
    rw [mem_gramRepFinset_iff] at hX ⊢
    rw [← sesquilinearGram_map_ringHom e.toRingHom he, hX]
  · intro X₁ _ X₂ _ h
    ext i j
    exact e.injective (congrFun (congrFun h i) j)
  · intro Y hY
    let X : Matrix (Fin n) (Fin m) R := Y.map e.symm.toRingHom
    have hXY : X.map e.toRingHom = Y := by
      ext i j
      simp [X]
    refine ⟨X, ?_, hXY⟩
    rw [mem_gramRepFinset_iff] at hY ⊢
    have hmap : (sesquilinearGram σ S X).map e.toRingHom = T.map e.toRingHom := by
      rw [sesquilinearGram_map_ringHom e.toRingHom he, hXY, hY]
    ext i j
    exact e.injective (congrFun (congrFun hmap i) j)

/-! ### 2. Split-Place Product Quotients and Bilinear Matrix Factorizations -/

/-- Coordinate-swap ring involution `τ_N(a, b) = (b, a)` on `ZMod N × ZMod N`. -/
def splitSwapInvolution (N : ℕ) : ZMod N × ZMod N →+* ZMod N × ZMod N where
  toFun p := (p.2, p.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[scoped simp]
theorem splitSwapInvolution_apply (N : ℕ) (p : ZMod N × ZMod N) :
    splitSwapInvolution N p = (p.2, p.1) :=
  rfl

theorem splitSwapInvolution_involutive (N : ℕ) :
    Function.Involutive (splitSwapInvolution N) := by
  intro p
  ext
  · rfl
  · rfl

/-- Split Hermitian embedding `ι_sp(M₀) = (M₀, M₀ᵀ)` into `M_k(ZMod N × ZMod N)`. -/
def splitHermitianEmbed {N k : ℕ} (M₀ : Matrix (Fin k) (Fin k) (ZMod N)) :
    Matrix (Fin k) (Fin k) (ZMod N × ZMod N) :=
  fun i j => (M₀ i j, M₀ j i)

theorem splitHermitianEmbed_def {N k : ℕ} (M₀ : Matrix (Fin k) (Fin k) (ZMod N)) :
    splitHermitianEmbed M₀ = fun i j => (M₀ i j, M₀ j i) :=
  rfl

@[scoped simp]
theorem splitHermitianEmbed_zero (N k : ℕ) :
    splitHermitianEmbed (0 : Matrix (Fin k) (Fin k) (ZMod N)) = 0 := by
  ext i j
  · simp [splitHermitianEmbed]
  · simp [splitHermitianEmbed]

@[scoped simp]
theorem splitHermitianEmbed_one (N k : ℕ) :
    splitHermitianEmbed (1 : Matrix (Fin k) (Fin k) (ZMod N)) = 1 := by
  ext i j
  · by_cases h : i = j
    · subst h
      simp [splitHermitianEmbed]
    · simp [splitHermitianEmbed, h]
  · by_cases h : i = j
    · subst h
      simp [splitHermitianEmbed]
    · have hsymm : j ≠ i := Ne.symm h
      simp [splitHermitianEmbed, h, hsymm]

/-- Every embedded matrix `ι_sp(M₀)` is `splitSwapInvolution`-Hermitian. -/
theorem isSigmaHermitian_splitHermitianEmbed {N k : ℕ}
    (M₀ : Matrix (Fin k) (Fin k) (ZMod N)) :
    IsSigmaHermitian (splitSwapInvolution N) (splitHermitianEmbed M₀) := by
  ext i j
  · rfl
  · rfl

/-- Bilinear matrix factorization locus `{(X₁, X₂) ∈ M_{n, m}(ZMod N)² | X₂ᵀ S₀ X₁ = T₀}`. -/
def splitBilinearFactorFinset {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N)) (T₀ : Matrix (Fin m) (Fin m) (ZMod N)) :
    Finset (Matrix (Fin n) (Fin m) (ZMod N) × Matrix (Fin n) (Fin m) (ZMod N)) :=
  Finset.univ.filter (fun P => P.2.transpose * S₀ * P.1 = T₀)

theorem splitBilinearFactorFinset_def {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N)) (T₀ : Matrix (Fin m) (Fin m) (ZMod N)) :
    splitBilinearFactorFinset S₀ T₀ =
      Finset.univ.filter (fun P => P.2.transpose * S₀ * P.1 = T₀) :=
  rfl

@[scoped simp]
theorem mem_splitBilinearFactorFinset_iff {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N)) (T₀ : Matrix (Fin m) (Fin m) (ZMod N))
    (P : Matrix (Fin n) (Fin m) (ZMod N) × Matrix (Fin n) (Fin m) (ZMod N)) :
    P ∈ splitBilinearFactorFinset S₀ T₀ ↔ P.2.transpose * S₀ * P.1 = T₀ := by
  simp [splitBilinearFactorFinset]

/-- Zero pair lies in `splitBilinearFactorFinset S₀ 0` (first producer). -/
theorem zero_mem_splitBilinearFactorFinset {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N)) :
    ((0, 0) : Matrix (Fin n) (Fin m) (ZMod N) × Matrix (Fin n) (Fin m) (ZMod N)) ∈
      splitBilinearFactorFinset S₀ 0 := by
  simp

/-- Identity pair lies in `splitBilinearFactorFinset S₀ S₀` (second producer). -/
theorem one_mem_splitBilinearFactorFinset {N n : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N)) :
    ((1, 1) : Matrix (Fin n) (Fin n) (ZMod N) × Matrix (Fin n) (Fin n) (ZMod N)) ∈
      splitBilinearFactorFinset S₀ S₀ := by
  simp

/-- Bilinear matrix factorization count `B_N(S₀, T₀) = #(splitBilinearFactorFinset S₀ T₀)`. -/
def splitBilinearFactorCount {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N)) (T₀ : Matrix (Fin m) (Fin m) (ZMod N)) : ℕ :=
  (splitBilinearFactorFinset S₀ T₀).card

theorem splitBilinearFactorCount_def {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N)) (T₀ : Matrix (Fin m) (Fin m) (ZMod N)) :
    splitBilinearFactorCount S₀ T₀ = (splitBilinearFactorFinset S₀ T₀).card :=
  rfl

/-- Positivity `1 ≤ B_N(S₀, 0)` (first producer). -/
theorem splitBilinearFactorCount_zero_pos {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N)) :
    1 ≤ splitBilinearFactorCount S₀ (0 : Matrix (Fin m) (Fin m) (ZMod N)) :=
  Finset.card_pos.mpr ⟨(0, 0), zero_mem_splitBilinearFactorFinset S₀⟩

/-- Positivity `1 ≤ B_N(S₀, S₀)` (second producer). -/
theorem splitBilinearFactorCount_self_pos {N n : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N)) :
    1 ≤ splitBilinearFactorCount S₀ S₀ :=
  Finset.card_pos.mpr ⟨(1, 1), one_mem_splitBilinearFactorFinset S₀⟩

/-- **Split-Place Gram Equivalence**: Over `ZMod N × ZMod N` with `splitSwapInvolution N`,
`A_{τ_N}(ι_sp(S₀), ι_sp(T₀)) = B_N(S₀, T₀)`. -/
theorem gramRepCount_split_eq_bilinearFactorCount {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N)) (T₀ : Matrix (Fin m) (Fin m) (ZMod N)) :
    gramRepCount (splitSwapInvolution N) (splitHermitianEmbed S₀) (splitHermitianEmbed T₀) =
      splitBilinearFactorCount S₀ T₀ := by
  rw [gramRepCount_def, splitBilinearFactorCount_def]
  refine Finset.card_bij
    (fun X _ => (Matrix.of (fun i j => (X i j).1), Matrix.of (fun i j => (X i j).2))) ?_ ?_ ?_
  · intro X hX
    rw [mem_gramRepFinset_iff] at hX
    rw [mem_splitBilinearFactorFinset_iff]
    ext a b
    have hent := congrArg Prod.fst (congrFun (congrFun hX a) b)
    simpa [sesquilinearGram, Matrix.mul_apply, splitHermitianEmbed,
      Prod.fst_sum, Prod.fst_mul] using hent
  · intro X₁ _ X₂ _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    ext i j
    · exact congrFun (congrFun h₁ i) j
    · exact congrFun (congrFun h₂ i) j
  · intro P hP
    rw [mem_splitBilinearFactorFinset_iff] at hP
    let X : Matrix (Fin n) (Fin m) (ZMod N × ZMod N) := Matrix.of (fun i j => (P.1 i j, P.2 i j))
    refine ⟨X, ?_, ?_⟩
    · rw [mem_gramRepFinset_iff]
      have hP_tr : P.1.transpose * S₀.transpose * P.2 = T₀.transpose := by
        calc
          P.1.transpose * S₀.transpose * P.2 = (P.2.transpose * S₀ * P.1).transpose := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = T₀.transpose := by rw [hP]
      ext a b
      · have h1 := congrFun (congrFun hP a) b
        simpa [X, sesquilinearGram, Matrix.mul_apply, splitHermitianEmbed,
          Prod.fst_sum, Prod.fst_mul] using h1
      · have h2 := congrFun (congrFun hP_tr a) b
        simpa [X, sesquilinearGram, Matrix.mul_apply, splitHermitianEmbed,
          Prod.snd_sum, Prod.snd_mul] using h2
    · ext
      · rfl
      · rfl

/-! ### 3. Quadratic Order Quotients and Ramified Norm Obstructions -/

/-- Free rank-two quadratic order quotient `(ℤ/Nℤ)[θ] / (θ² - t θ + ν)` represented on `{1, θ}`. -/
@[ext]
structure QuadQuotient (t ν : ℤ) (N : ℕ) where
  /-- Scalar `1`-component in `ZMod N`. -/
  re : ZMod N
  /-- Generator `θ`-component in `ZMod N`. -/
  im : ZMod N

/-- Coordinate equivalence `QuadQuotient t ν N ≃ ZMod N × ZMod N`. -/
def quadCoordEquiv (t ν : ℤ) (N : ℕ) : QuadQuotient t ν N ≃ ZMod N × ZMod N where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by
    cases x
    rfl
  right_inv p := by
    cases p
    rfl

/-- Decidable equality on `QuadQuotient t ν N` via coordinate comparison. -/
scoped instance instDecidableEqQuadQuotient (t ν : ℤ) (N : ℕ) :
    DecidableEq (QuadQuotient t ν N) :=
  fun x y => decidable_of_iff (x.re = y.re ∧ x.im = y.im) QuadQuotient.ext_iff.symm

/-- Finite-type instance on `QuadQuotient t ν N` for nonzero modulus `N`. -/
scoped instance instFintypeQuadQuotient (t ν : ℤ) (N : ℕ) [NeZero N] :
    Fintype (QuadQuotient t ν N) :=
  Fintype.ofEquiv (ZMod N × ZMod N) (quadCoordEquiv t ν N).symm

/-- Commutative ring structure on `QuadQuotient t ν N` modeling `(ℤ/Nℤ)[X]/(X² - t X + ν)`. -/
scoped instance instCommRingQuadQuotient (t ν : ℤ) (N : ℕ) :
    CommRing (QuadQuotient t ν N) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re - (ν : ZMod N) * x.im * y.im,
    x.re * y.im + x.im * y.re + (t : ZMod N) * x.im * y.im⟩
  nsmul k x := ⟨k • x.re, k • x.im⟩
  zsmul k x := ⟨k • x.re, k • x.im⟩
  natCast k := ⟨(k : ZMod N), 0⟩
  intCast k := ⟨(k : ZMod N), 0⟩
  add_assoc a b c := QuadQuotient.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := QuadQuotient.ext (zero_add _) (zero_add _)
  add_zero a := QuadQuotient.ext (add_zero _) (add_zero _)
  add_comm a b := QuadQuotient.ext (add_comm _ _) (add_comm _ _)
  nsmul_zero a := QuadQuotient.ext ( zero_nsmul _) (zero_nsmul _)
  nsmul_succ k a := QuadQuotient.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := QuadQuotient.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' k a := QuadQuotient.ext (SubNegMonoid.zsmul_succ' k a.re)
    (SubNegMonoid.zsmul_succ' k a.im)
  zsmul_neg' k a := QuadQuotient.ext (SubNegMonoid.zsmul_neg' k a.re)
    (SubNegMonoid.zsmul_neg' k a.im)
  neg_add_cancel a := QuadQuotient.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := QuadQuotient.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  natCast_zero := QuadQuotient.ext Nat.cast_zero rfl
  natCast_succ k := QuadQuotient.ext (Nat.cast_succ k) (add_zero 0).symm
  intCast_ofNat k := QuadQuotient.ext (Int.cast_natCast k) rfl
  intCast_negSucc k := QuadQuotient.ext (Int.cast_negSucc k) neg_zero.symm
  mul_assoc a b c := by
    apply QuadQuotient.ext
    · change (a.re * b.re - (ν : ZMod N) * a.im * b.im) * c.re -
          (ν : ZMod N) * (a.re * b.im + a.im * b.re + (t : ZMod N) * a.im * b.im) * c.im =
        a.re * (b.re * c.re - (ν : ZMod N) * b.im * c.im) -
          (ν : ZMod N) * a.im * (b.re * c.im + b.im * c.re + (t : ZMod N) * b.im * c.im)
      ring
    · change (a.re * b.re - (ν : ZMod N) * a.im * b.im) * c.im +
          (a.re * b.im + a.im * b.re + (t : ZMod N) * a.im * b.im) * c.re +
          (t : ZMod N) * (a.re * b.im + a.im * b.re + (t : ZMod N) * a.im * b.im) * c.im =
        a.re * (b.re * c.im + b.im * c.re + (t : ZMod N) * b.im * c.im) +
          a.im * (b.re * c.re - (ν : ZMod N) * b.im * c.im) +
          (t : ZMod N) * a.im * (b.re * c.im + b.im * c.re + (t : ZMod N) * b.im * c.im)
      ring
  one_mul a := by
    apply QuadQuotient.ext
    · change 1 * a.re - (ν : ZMod N) * 0 * a.im = a.re
      ring
    · change 1 * a.im + 0 * a.re + (t : ZMod N) * 0 * a.im = a.im
      ring
  mul_one a := by
    apply QuadQuotient.ext
    · change a.re * 1 - (ν : ZMod N) * a.im * 0 = a.re
      ring
    · change a.re * 0 + a.im * 1 + (t : ZMod N) * a.im * 0 = a.im
      ring
  zero_mul a := by
    apply QuadQuotient.ext
    · change 0 * a.re - (ν : ZMod N) * 0 * a.im = 0
      ring
    · change 0 * a.im + 0 * a.re + (t : ZMod N) * 0 * a.im = 0
      ring
  mul_zero a := by
    apply QuadQuotient.ext
    · change a.re * 0 - (ν : ZMod N) * a.im * 0 = 0
      ring
    · change a.re * 0 + a.im * 0 + (t : ZMod N) * a.im * 0 = 0
      ring
  left_distrib a b c := by
    apply QuadQuotient.ext
    · change a.re * (b.re + c.re) - (ν : ZMod N) * a.im * (b.im + c.im) =
        (a.re * b.re - (ν : ZMod N) * a.im * b.im) +
          (a.re * c.re - (ν : ZMod N) * a.im * c.im)
      ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) +
          (t : ZMod N) * a.im * (b.im + c.im) =
        (a.re * b.im + a.im * b.re + (t : ZMod N) * a.im * b.im) +
          (a.re * c.im + a.im * c.re + (t : ZMod N) * a.im * c.im)
      ring
  right_distrib a b c := by
    apply QuadQuotient.ext
    · change (a.re + b.re) * c.re - (ν : ZMod N) * (a.im + b.im) * c.im =
        (a.re * c.re - (ν : ZMod N) * a.im * c.im) +
          (b.re * c.re - (ν : ZMod N) * b.im * c.im)
      ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re +
          (t : ZMod N) * (a.im + b.im) * c.im =
        (a.re * c.im + a.im * c.re + (t : ZMod N) * a.im * c.im) +
          (b.re * c.im + b.im * c.re + (t : ZMod N) * b.im * c.im)
      ring
  mul_comm a b := by
    apply QuadQuotient.ext
    · change a.re * b.re - (ν : ZMod N) * a.im * b.im =
        b.re * a.re - (ν : ZMod N) * b.im * a.im
      ring
    · change a.re * b.im + a.im * b.re + (t : ZMod N) * a.im * b.im =
        b.re * a.im + b.im * a.re + (t : ZMod N) * b.im * a.im
      ring

@[scoped simp]
theorem quadQuotient_zero_re (t ν : ℤ) (N : ℕ) : (0 : QuadQuotient t ν N).re = 0 := rfl

@[scoped simp]
theorem quadQuotient_zero_im (t ν : ℤ) (N : ℕ) : (0 : QuadQuotient t ν N).im = 0 := rfl

@[scoped simp]
theorem quadQuotient_one_re (t ν : ℤ) (N : ℕ) : (1 : QuadQuotient t ν N).re = 1 := rfl

@[scoped simp]
theorem quadQuotient_one_im (t ν : ℤ) (N : ℕ) : (1 : QuadQuotient t ν N).im = 0 := rfl

@[scoped simp]
theorem quadQuotient_add_re {t ν : ℤ} {N : ℕ} (x y : QuadQuotient t ν N) :
    (x + y).re = x.re + y.re := rfl

@[scoped simp]
theorem quadQuotient_add_im {t ν : ℤ} {N : ℕ} (x y : QuadQuotient t ν N) :
    (x + y).im = x.im + y.im := rfl

@[scoped simp]
theorem quadQuotient_neg_re {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) :
    (-x).re = -x.re := rfl

@[scoped simp]
theorem quadQuotient_neg_im {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) :
    (-x).im = -x.im := rfl

@[scoped simp]
theorem quadQuotient_sub_re {t ν : ℤ} {N : ℕ} (x y : QuadQuotient t ν N) :
    (x - y).re = x.re - y.re := rfl

@[scoped simp]
theorem quadQuotient_sub_im {t ν : ℤ} {N : ℕ} (x y : QuadQuotient t ν N) :
    (x - y).im = x.im - y.im := rfl

@[scoped simp]
theorem quadQuotient_mul_re {t ν : ℤ} {N : ℕ} (x y : QuadQuotient t ν N) :
    (x * y).re = x.re * y.re - (ν : ZMod N) * x.im * y.im := rfl

@[scoped simp]
theorem quadQuotient_mul_im {t ν : ℤ} {N : ℕ} (x y : QuadQuotient t ν N) :
    (x * y).im = x.re * y.im + x.im * y.re + (t : ZMod N) * x.im * y.im := rfl

@[scoped simp]
theorem quadQuotient_intCast_re (t ν : ℤ) (N : ℕ) (k : ℤ) :
    ((k : QuadQuotient t ν N)).re = (k : ZMod N) := rfl

@[scoped simp]
theorem quadQuotient_intCast_im (t ν : ℤ) (N : ℕ) (k : ℤ) :
    ((k : QuadQuotient t ν N)).im = 0 := rfl

/-- Exact cardinality `|QuadQuotient t ν N| = N^2` for `N ≥ 1`. -/
theorem card_quadQuotient (t ν : ℤ) (N : ℕ) [NeZero N] :
    Fintype.card (QuadQuotient t ν N) = N ^ 2 := by
  rw [Fintype.card_congr (quadCoordEquiv t ν N), Fintype.card_prod, ZMod.card, sq]

/-- Canonical generator `θ = 0 + 1·θ` of `QuadQuotient t ν N` (producer #1). -/
def quadTheta (t ν : ℤ) (N : ℕ) : QuadQuotient t ν N :=
  ⟨0, 1⟩

theorem quadTheta_def (t ν : ℤ) (N : ℕ) :
    quadTheta t ν N = ⟨0, 1⟩ :=
  rfl

/-- Scalar ring homomorphism `ι_N : ZMod N →+* QuadQuotient t ν N` (producer #2). -/
def quadScalar (t ν : ℤ) (N : ℕ) : ZMod N →+* QuadQuotient t ν N where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by
    ext
    · simp
    · simp
  map_zero' := rfl
  map_add' a b := by
    ext
    · simp
    · simp

theorem quadScalar_def (t ν : ℤ) (N : ℕ) (a : ZMod N) :
    quadScalar t ν N a = ⟨a, 0⟩ :=
  rfl

@[scoped simp]
theorem quadScalar_re (t ν : ℤ) (N : ℕ) (a : ZMod N) :
    (quadScalar t ν N a).re = a := rfl

@[scoped simp]
theorem quadScalar_im (t ν : ℤ) (N : ℕ) (a : ZMod N) :
    (quadScalar t ν N a).im = 0 := rfl

/-- Defining quadratic equation `θ² - t θ + ν = 0` in `QuadQuotient t ν N`. -/
theorem quadTheta_charPoly (t ν : ℤ) (N : ℕ) :
    (quadTheta t ν N) ^ 2 - (t : QuadQuotient t ν N) * quadTheta t ν N +
      (ν : QuadQuotient t ν N) = 0 := by
  ext
  · simp [sq, quadTheta]
  · simp [sq, quadTheta]

/-- Galois conjugation `σ_{t, ν}(a + b θ) = (a + t b) - b θ` on `QuadQuotient t ν N`. -/
def quadConj (t ν : ℤ) (N : ℕ) : QuadQuotient t ν N →+* QuadQuotient t ν N where
  toFun x := ⟨x.re + (t : ZMod N) * x.im, -x.im⟩
  map_one' := by
    ext
    · simp
    · simp
  map_mul' x y := by
    ext
    · simp
      ring
    · simp
      ring
  map_zero' := by
    ext
    · simp
    · simp
  map_add' x y := by
    ext
    · simp
      ring
    · simp
      ring

theorem quadConj_def {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) :
    quadConj t ν N x = ⟨x.re + (t : ZMod N) * x.im, -x.im⟩ :=
  rfl

@[scoped simp]
theorem quadConj_re {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) :
    (quadConj t ν N x).re = x.re + (t : ZMod N) * x.im := rfl

@[scoped simp]
theorem quadConj_im {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) :
    (quadConj t ν N x).im = -x.im := rfl

/-- Involutivity `σ_{t, ν}(σ_{t, ν}(x)) = x`. -/
theorem quadConj_involutive (t ν : ℤ) (N : ℕ) :
    Function.Involutive (quadConj t ν N) := by
  intro x
  ext
  · simp
  · simp

@[scoped simp]
theorem quadConj_quadScalar (t ν : ℤ) (N : ℕ) (a : ZMod N) :
    quadConj t ν N (quadScalar t ν N a) = quadScalar t ν N a := by
  ext
  · simp
  · simp

/-- Identity matrix over `QuadQuotient t ν N` is `quadConj`-Hermitian (concrete ground
producer #2). -/
theorem isSigmaHermitian_quadConj_one (t ν : ℤ) (N n : ℕ) :
    IsSigmaHermitian (quadConj t ν N) (1 : Matrix (Fin n) (Fin n) (QuadQuotient t ν N)) :=
  isSigmaHermitian_one (quadConj t ν N) (Fin n)

/-- Quadratic trace `Tr_{t, ν}(a + b θ) = 2 a + t b` in `ZMod N`. -/
def quadTrace {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) : ZMod N :=
  2 * x.re + (t : ZMod N) * x.im

theorem quadTrace_def {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) :
    quadTrace x = 2 * x.re + (t : ZMod N) * x.im :=
  rfl

@[scoped simp]
theorem quadTrace_zero (t ν : ℤ) (N : ℕ) :
    quadTrace (0 : QuadQuotient t ν N) = 0 := by
  simp [quadTrace]

@[scoped simp]
theorem quadTrace_one (t ν : ℤ) (N : ℕ) :
    quadTrace (1 : QuadQuotient t ν N) = 2 := by
  simp [quadTrace]

theorem add_quadConj_eq_quadTrace {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) :
    x + quadConj t ν N x = quadScalar t ν N (quadTrace x) := by
  ext
  · simp [quadTrace]
    ring
  · simp

/-- Quadratic norm `Nm_{t, ν}(a + b θ) = a² + t a b + ν b²` in `ZMod N`. -/
def quadNorm {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) : ZMod N :=
  x.re ^ 2 + (t : ZMod N) * x.re * x.im + (ν : ZMod N) * x.im ^ 2

theorem quadNorm_def {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) :
    quadNorm x = x.re ^ 2 + (t : ZMod N) * x.re * x.im + (ν : ZMod N) * x.im ^ 2 :=
  rfl

@[scoped simp]
theorem quadNorm_zero (t ν : ℤ) (N : ℕ) :
    quadNorm (0 : QuadQuotient t ν N) = 0 := by
  simp [quadNorm]

@[scoped simp]
theorem quadNorm_one (t ν : ℤ) (N : ℕ) :
    quadNorm (1 : QuadQuotient t ν N) = 1 := by
  simp [quadNorm]

/-- Norm identity `x * σ_{t, ν}(x) = ι_N(Nm_{t, ν}(x))`. -/
theorem mul_quadConj_eq_quadNorm {t ν : ℤ} {N : ℕ} (x : QuadQuotient t ν N) :
    x * quadConj t ν N x = quadScalar t ν N (quadNorm x) := by
  ext
  · simp [quadNorm, sq]
    ring
  · simp
    ring

/-- Multiplicativity of the quadratic norm `Nm(x * y) = Nm(x) * Nm(y)`. -/
theorem quadNorm_mul {t ν : ℤ} {N : ℕ} (x y : QuadQuotient t ν N) :
    quadNorm (x * y) = quadNorm x * quadNorm y := by
  simp [quadNorm, sq]
  ring

/-- Tower reduction homomorphism `π_{L, M} : QuadQuotient t ν L →+* QuadQuotient t ν M`
whenever `M ∣ L`. -/
def quadReduce (t ν : ℤ) {L M : ℕ} (h : M ∣ L) :
    QuadQuotient t ν L →+* QuadQuotient t ν M :=
  let φ : ZMod L →+* ZMod M := ZMod.castHom h (ZMod M)
  { toFun := fun x => ⟨φ x.re, φ x.im⟩
    map_one' := by
      ext
      · exact map_one φ
      · exact map_zero φ
    map_mul' := fun x y => by
      ext
      · simp only [quadQuotient_mul_re, map_sub, map_mul, map_intCast]
      · simp only [quadQuotient_mul_im, map_add, map_mul, map_intCast]
    map_zero' := by
      ext
      · exact map_zero φ
      · exact map_zero φ
    map_add' := fun x y => by
      ext
      · exact map_add φ x.re y.re
      · exact map_add φ x.im y.im }

theorem quadReduce_def (t ν : ℤ) {L M : ℕ} (h : M ∣ L) (x : QuadQuotient t ν L) :
    quadReduce t ν h x = ⟨ZMod.castHom h (ZMod M) x.re, ZMod.castHom h (ZMod M) x.im⟩ :=
  rfl

@[scoped simp]
theorem quadReduce_refl (t ν : ℤ) (N : ℕ) (x : QuadQuotient t ν N) :
    quadReduce t ν (dvd_refl N) x = x := by
  ext
  · simp [quadReduce_def]
  · simp [quadReduce_def]

/-- `quadReduce` commutes with Galois conjugation `quadConj`. -/
theorem quadReduce_conj (t ν : ℤ) {L M : ℕ} (h : M ∣ L) (x : QuadQuotient t ν L) :
    quadReduce t ν h (quadConj t ν L x) =
      quadConj t ν M (quadReduce t ν h x) := by
  let φ : ZMod L →+* ZMod M := ZMod.castHom h (ZMod M)
  apply QuadQuotient.ext
  · change φ (x.re + (t : ZMod L) * x.im) = φ x.re + (t : ZMod M) * φ x.im
    simp only [map_add, map_mul, map_intCast]
  · change φ (-x.im) = -φ x.im
    exact map_neg φ x.im

/-- **Split Chinese Remainder Isomorphism**: When `r₁ + r₂ = t`, `r₁ * r₂ = ν`, and `r₁ - r₂` is
a unit in `ZMod N`, `QuadQuotient t ν N` is `σ`-equivariantly isomorphic to `ZMod N × ZMod N`. -/
def quadSplitEquiv {t ν : ℤ} {N : ℕ} {r₁ r₂ : ZMod N}
    (hsum : r₁ + r₂ = (t : ZMod N)) (hprod : r₁ * r₂ = (ν : ZMod N))
    (hu : IsUnit (r₁ - r₂)) :
    QuadQuotient t ν N ≃+* ZMod N × ZMod N :=
  let u := hu.unit
  let δinv : ZMod N := ↑(u⁻¹)
  { toFun := fun x => (x.re + x.im * r₁, x.re + x.im * r₂)
    invFun := fun p =>
      let b := δinv * (p.1 - p.2)
      ⟨p.1 - b * r₁, b⟩
    left_inv := fun x => by
      have hmul : δinv * (r₁ - r₂) = 1 := by
        simp [δinv, u]
      ext
      · dsimp only
        have hb : δinv * (x.re + x.im * r₁ - (x.re + x.im * r₂)) = x.im := by
          calc
            δinv * (x.re + x.im * r₁ - (x.re + x.im * r₂))
                = x.im * (δinv * (r₁ - r₂)) := by ring
            _ = x.im := by rw [hmul, mul_one]
        rw [hb]
        ring
      · dsimp only
        calc
          δinv * (x.re + x.im * r₁ - (x.re + x.im * r₂))
              = x.im * (δinv * (r₁ - r₂)) := by ring
          _ = x.im := by rw [hmul, mul_one]
    right_inv := fun p => by
      have hmul : (r₁ - r₂) * δinv = 1 := by
        simp [δinv, u]
      ext
      · dsimp only
        ring
      · dsimp only
        calc
          p.1 - δinv * (p.1 - p.2) * r₁ + δinv * (p.1 - p.2) * r₂
              = p.1 - ((r₁ - r₂) * δinv) * (p.1 - p.2) := by ring
          _ = p.1 - 1 * (p.1 - p.2) := by rw [hmul]
          _ = p.2 := by ring
    map_mul' := fun x y => by
      have hr₁ : r₁ ^ 2 = (t : ZMod N) * r₁ - (ν : ZMod N) := by
        rw [← hsum, ← hprod]
        ring
      have hr₂ : r₂ ^ 2 = (t : ZMod N) * r₂ - (ν : ZMod N) := by
        rw [← hsum, ← hprod]
        ring
      ext
      · dsimp only [quadQuotient_mul_re, quadQuotient_mul_im, Prod.fst_mul]
        calc
          x.re * y.re - (ν : ZMod N) * x.im * y.im +
              (x.re * y.im + x.im * y.re + (t : ZMod N) * x.im * y.im) * r₁
              = (x.re + x.im * r₁) * (y.re + y.im * r₁) -
                  x.im * y.im * (r₁ ^ 2 - ((t : ZMod N) * r₁ - (ν : ZMod N))) := by ring
          _ = (x.re + x.im * r₁) * (y.re + y.im * r₁) := by rw [hr₁, sub_self, mul_zero, sub_zero]
      · dsimp only [quadQuotient_mul_re, quadQuotient_mul_im, Prod.snd_mul]
        calc
          x.re * y.re - (ν : ZMod N) * x.im * y.im +
              (x.re * y.im + x.im * y.re + (t : ZMod N) * x.im * y.im) * r₂
              = (x.re + x.im * r₂) * (y.re + y.im * r₂) -
                  x.im * y.im * (r₂ ^ 2 - ((t : ZMod N) * r₂ - (ν : ZMod N))) := by ring
          _ = (x.re + x.im * r₂) * (y.re + y.im * r₂) := by rw [hr₂, sub_self, mul_zero, sub_zero]
    map_add' := fun x y => by
      ext
      · dsimp only [quadQuotient_add_re, quadQuotient_add_im, Prod.fst_add]
        ring
      · dsimp only [quadQuotient_add_re, quadQuotient_add_im, Prod.snd_add]
        ring }

/-- Equivariance of `quadSplitEquiv` intertwining `quadConj` with `splitSwapInvolution`. -/
theorem quadSplitEquiv_conj {t ν : ℤ} {N : ℕ} {r₁ r₂ : ZMod N}
    (hsum : r₁ + r₂ = (t : ZMod N)) (hprod : r₁ * r₂ = (ν : ZMod N))
    (hu : IsUnit (r₁ - r₂)) (x : QuadQuotient t ν N) :
    quadSplitEquiv hsum hprod hu (quadConj t ν N x) =
      splitSwapInvolution N (quadSplitEquiv hsum hprod hu x) := by
  ext
  · change x.re + (t : ZMod N) * x.im + (-x.im) * r₁ = x.re + x.im * r₂
    rw [← hsum]
    ring
  · change x.re + (t : ZMod N) * x.im + (-x.im) * r₂ = x.re + x.im * r₁
    rw [← hsum]
    ring

/-- At any split modulus, `A_{σ_{t, ν}}(I_n, ι_N(T₀)) = B_N(I_n, T₀)` for symmetric `T₀`. -/
theorem gramRepCount_quadQuotient_split_id {t ν : ℤ} {N n m : ℕ} [NeZero N]
    {r₁ r₂ : ZMod N}
    (hsum : r₁ + r₂ = (t : ZMod N)) (hprod : r₁ * r₂ = (ν : ZMod N))
    (hu : IsUnit (r₁ - r₂))
    {T₀ : Matrix (Fin m) (Fin m) (ZMod N)} (hT₀ : T₀.transpose = T₀) :
    gramRepCount (quadConj t ν N) (1 : Matrix (Fin n) (Fin n) (QuadQuotient t ν N))
        (T₀.map (quadScalar t ν N)) =
      splitBilinearFactorCount (1 : Matrix (Fin n) (Fin n) (ZMod N)) T₀ := by
  let e := quadSplitEquiv hsum hprod hu
  have h1 : (1 : Matrix (Fin n) (Fin n) (QuadQuotient t ν N)).map e.toRingHom =
      splitHermitianEmbed (1 : Matrix (Fin n) (Fin n) (ZMod N)) := by
    rw [splitHermitianEmbed_one]
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hT : (T₀.map (quadScalar t ν N)).map e.toRingHom = splitHermitianEmbed T₀ := by
    ext i j
    · change T₀ i j + 0 * r₁ = T₀ i j
      simp
    · change T₀ i j + 0 * r₂ = T₀ j i
      have htr : T₀ j i = T₀ i j := congrFun (congrFun hT₀ i) j
      simp [htr]
  rw [← gramRepCount_equiv e (quadSplitEquiv_conj hsum hprod hu), h1, hT,
    gramRepCount_split_eq_bilinearFactorCount]

/-- Rank-`1` Gram count over `QuadQuotient t ν N` equals the norm fiber count in `(ZMod N)²`. -/
theorem gramRepCount_quadQuotient_one_one (t ν : ℤ) (N : ℕ) [NeZero N] (c : ZMod N) :
    gramRepCount (quadConj t ν N) (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient t ν N))
        (Matrix.diagonal (fun _ : Fin 1 => quadScalar t ν N c)) =
      ((Finset.univ : Finset (ZMod N × ZMod N)).filter
        (fun p => p.1 ^ 2 + (t : ZMod N) * p.1 * p.2 + (ν : ZMod N) * p.2 ^ 2 = c)).card := by
  rw [gramRepCount_def]
  refine Finset.card_bij (fun X _ => ((X 0 0).re, (X 0 0).im)) ?_ ?_ ?_
  · intro X hX
    rw [mem_gramRepFinset_iff] at hX
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hent := congrArg QuadQuotient.re (congrFun (congrFun hX 0) 0)
    have hmul : (quadConj t ν N (X 0 0) * X 0 0).re = quadNorm (X 0 0) := by
      rw [mul_comm, mul_quadConj_eq_quadNorm, quadScalar_re]
    simpa [sesquilinearGram, Matrix.mul_apply, hmul, quadNorm_def] using hent
  · intro X₁ _ X₂ _ h
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    exact QuadQuotient.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro p hp
    rw [Finset.mem_filter] at hp
    let X : Matrix (Fin 1) (Fin 1) (QuadQuotient t ν N) := Matrix.of (fun _ _ => ⟨p.1, p.2⟩)
    refine ⟨X, ?_, rfl⟩
    rw [mem_gramRepFinset_iff]
    have h00 : sesquilinearGram (quadConj t ν N) 1 X 0 0 =
        quadScalar t ν N c := by
      have hcalc : sesquilinearGram (quadConj t ν N) 1 X 0 0 =
          quadConj t ν N ⟨p.1, p.2⟩ * ⟨p.1, p.2⟩ := by
        simp [X, sesquilinearGram, Matrix.mul_apply]
      rw [hcalc, mul_comm, mul_quadConj_eq_quadNorm]
      congr 1
      simpa [quadNorm_def] using hp.2
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    simpa using h00

/-- Concrete split-place count at `p = 5`: in `(ℤ/5ℤ)[i]`, `A(I_1, I_1) = 4 = 5 - 1`. -/
theorem split_mod5_unit_repCount :
    gramRepCount (quadConj 0 1 5) (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 5))
      (Matrix.diagonal (fun _ : Fin 1 => quadScalar 0 1 5 1)) = 4 := by
  rw [gramRepCount_quadQuotient_one_one]
  decide

/-- Concrete inert-place count at `p = 3`: in `(ℤ/3ℤ)[i]`, both unimodular targets `1` and `2`
have representation count `4 = 3 + 1`. -/
theorem inert_mod3_unit_repCount :
    gramRepCount (quadConj 0 1 3) (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 3))
        (Matrix.diagonal (fun _ : Fin 1 => quadScalar 0 1 3 1)) = 4 ∧
      gramRepCount (quadConj 0 1 3) (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 3))
        (Matrix.diagonal (fun _ : Fin 1 => quadScalar 0 1 3 2)) = 4 := by
  constructor
  · rw [gramRepCount_quadQuotient_one_one]
    decide
  · rw [gramRepCount_quadQuotient_one_one]
    decide

/-- **Ramified Norm-Obstruction Sharpness** at `p = 3` in `(ℤ/3ℤ)[√-3]`:
`T₂ = diag(ι_3(2))` is `σ_{0, 3}`-Hermitian and invertible in `M_1(QuadQuotient 0 3 3)`, yet
`A(I_1, T₂) = 0`, whereas `A(I_1, I_1) = 6`. -/
theorem ramified_mod3_norm_obstruction :
    let T₂ : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 3 3) :=
      Matrix.diagonal (fun _ : Fin 1 => quadScalar 0 3 3 2)
    IsSigmaHermitian (quadConj 0 3 3) T₂ ∧
      IsUnit T₂ ∧
      gramRepCount (quadConj 0 3 3) (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 3 3)) T₂ = 0 ∧
      gramRepCount (quadConj 0 3 3) (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 3 3))
        (Matrix.diagonal (fun _ : Fin 1 => quadScalar 0 3 3 1)) = 6 := by
  intro T₂
  have hT₂_herm : IsSigmaHermitian (quadConj 0 3 3) T₂ := by
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    apply QuadQuotient.ext
    · simp [T₂]
    · simp [T₂]
  have hT₂_sq : T₂ * T₂ = 1 := by
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    simp only [T₂, Matrix.diagonal_mul_diagonal, ← map_mul, h22, map_one, Matrix.diagonal_one]
  have hT₂_unit : IsUnit T₂ := ⟨⟨T₂, T₂, hT₂_sq, hT₂_sq⟩, rfl⟩
  have hcnt2 :
      gramRepCount (quadConj 0 3 3)
        (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 3 3)) T₂ = 0 := by
    rw [gramRepCount_quadQuotient_one_one]
    decide
  have hcnt1 :
      gramRepCount (quadConj 0 3 3)
        (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 3 3))
        (Matrix.diagonal (fun _ : Fin 1 => quadScalar 0 3 3 1)) = 6 := by
    rw [gramRepCount_quadQuotient_one_one]
    decide
  exact ⟨hT₂_herm, hT₂_unit, hcnt2, hcnt1⟩

end UnitaryShimura.HenselHermitianDensity
