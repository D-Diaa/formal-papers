module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianDensity.SesquilinearGramCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Jacobian Hensel Steps and Split-Place Density Stabilization

Formalizes universal sesquilinear Jacobian Taylor expansions, higher-precision Jacobian Hensel
lifting steps for $k \ge 2 d + 1$, smooth split-place Hensel fiber cardinality $p^{m(2n - m)}$,
all-level stabilization of split local representation densities, and singular $k = 1 \to 2$
non-stabilization sharpness across all primes $p$, following Shimura (1997, Proposition 19.2) and
Kudla and Rallis (1988, Section 2).

All results are proved under standard Lean axioms.

## Main declarations

- `UnitaryShimura.HenselHermitianDensity.sesquilinearJacobian`
- `UnitaryShimura.HenselHermitianDensity.sesquilinearGram_add_eq`
- `UnitaryShimura.HenselHermitianDensity.jacobian_hensel_step_split`
- `UnitaryShimura.HenselHermitianDensity.jacobian_hensel_step_quad`
- `UnitaryShimura.HenselHermitianDensity.splitLocalDensity`
- `UnitaryShimura.HenselHermitianDensity.zmodFiberEquiv`
- `UnitaryShimura.HenselHermitianDensity.zmodKernelEmbed`
- `UnitaryShimura.HenselHermitianDensity.card_leftMul_fiber_of_rightInv`
- `UnitaryShimura.HenselHermitianDensity.splitBilinearFactorCount_hensel_step`
- `UnitaryShimura.HenselHermitianDensity.splitLocalDensity_eq_level_one`
- `UnitaryShimura.HenselHermitianDensity.singular_zero_target_counts`
- `UnitaryShimura.HenselHermitianDensity.singular_zero_target_density_ne`

## Source correspondence

- G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS, Proposition 19.2 (`\label{sec:hhd-hensel-tower-lift}`).
- S. S. Kudla and S. Rallis (1988), *On the Weil-Siegel formula*, *J. Reine Angew. Math.* 387,
  1-68, Section 2.
-/

@[expose] public section
noncomputable section

namespace UnitaryShimura.HenselHermitianDensity

open Matrix

/-! ### 1. Sesquilinear Jacobian Operator and Higher-Precision Hensel Step (`k ≥ 2 d + 1`) -/

/-- First-order sesquilinear Jacobian operator
`𝒥_{σ, S, X₀}(Δ) = X₀^σ S Δ + (X₀^σ S Δ)^σ`. -/
def sesquilinearJacobian {R : Type*} [CommRing R] (σ : R →+* R)
    {n m : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (X₀ Δ : Matrix (Fin n) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  sesquilinearAdjoint σ X₀ * S * Δ +
    sesquilinearAdjoint σ (sesquilinearAdjoint σ X₀ * S * Δ)

theorem sesquilinearJacobian_def {R : Type*} [CommRing R] (σ : R →+* R)
    {n m : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (X₀ Δ : Matrix (Fin n) (Fin m) R) :
    sesquilinearJacobian σ S X₀ Δ =
      sesquilinearAdjoint σ X₀ * S * Δ +
        sesquilinearAdjoint σ (sesquilinearAdjoint σ X₀ * S * Δ) :=
  rfl

@[scoped simp]
theorem sesquilinearJacobian_zero_right {R : Type*} [CommRing R] (σ : R →+* R)
    {n m : ℕ} (S : Matrix (Fin n) (Fin n) R) (X₀ : Matrix (Fin n) (Fin m) R) :
    sesquilinearJacobian σ S X₀ 0 = 0 := by
  simp [sesquilinearJacobian]

@[scoped simp]
theorem sesquilinearJacobian_one_self {R : Type*} [CommRing R] (σ : R →+* R)
    {n : ℕ} (S : Matrix (Fin n) (Fin n) R) :
    sesquilinearJacobian σ S 1 1 = S + sesquilinearAdjoint σ S := by
  simp [sesquilinearJacobian]

theorem isSigmaHermitian_sesquilinearJacobian {R : Type*} [CommRing R] {σ : R →+* R}
    (hσ : Function.Involutive σ) {n m : ℕ} (S : Matrix (Fin n) (Fin n) R)
    (X₀ Δ : Matrix (Fin n) (Fin m) R) :
    IsSigmaHermitian σ (sesquilinearJacobian σ S X₀ Δ) := by
  rw [isSigmaHermitian_iff, sesquilinearJacobian_def, sesquilinearAdjoint_add,
    sesquilinearAdjoint_involutive hσ, add_comm]

/-- Universal sesquilinear Taylor expansion:
`𝒢_σ(S, X₀ + Δ) = 𝒢_σ(S, X₀) + 𝒥_{σ, S, X₀}(Δ) + 𝒢_σ(S, Δ)`. -/
theorem sesquilinearGram_add_eq {R : Type*} [CommRing R] {σ : R →+* R}
    (hσ : Function.Involutive σ) {n m : ℕ} {S : Matrix (Fin n) (Fin n) R}
    (hS : IsSigmaHermitian σ S) (X₀ Δ : Matrix (Fin n) (Fin m) R) :
    sesquilinearGram σ S (X₀ + Δ) =
      sesquilinearGram σ S X₀ + sesquilinearJacobian σ S X₀ Δ +
        sesquilinearGram σ S Δ := by
  have hcross : sesquilinearAdjoint σ (sesquilinearAdjoint σ X₀ * S * Δ) =
      sesquilinearAdjoint σ Δ * S * X₀ := by
    rw [sesquilinearAdjoint_mul, sesquilinearAdjoint_mul,
      sesquilinearAdjoint_involutive hσ, hS]
    simp only [Matrix.mul_assoc]
  rw [sesquilinearGram_def, sesquilinearGram_def, sesquilinearGram_def,
    sesquilinearJacobian_def, hcross, sesquilinearAdjoint_add]
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

/-- Helper vanishing of `p^e` in any `ZMod (p^M)`-algebra when `M ≤ e`. -/
private lemma natCast_pow_eq_zero_of_le {R : Type*} [CommRing R] {p M e : ℕ}
    (φ : ZMod (p ^ M) →+* R) (hle : M ≤ e) :
    ((p ^ e : ℕ) : R) = 0 := by
  have hdvd : p ^ M ∣ p ^ e := pow_dvd_pow p hle
  have hz : ((p ^ e : ℕ) : ZMod (p ^ M)) = 0 :=
    (ZMod.natCast_eq_zero_iff (p ^ e) (p ^ M)).mpr hdvd
  rw [← map_natCast φ (p ^ e), hz, map_zero]

/-- **Higher-Precision Split Jacobian Hensel Step (`k ≥ 2 d + 1`)**:
Whenever `T₀ M₀ = p^d I_m` and `X₂ᵀ S₀ X₁ - T₀ = p^k E` in `M_m(ZMod (p^{k+1}))` with
`k ≥ 2 d + 1`, the explicit Newton-Hensel correction `X̃₁ = X₁ - p^{k - d} X₁ M₀ E` satisfies
`X₂ᵀ S₀ X̃₁ = T₀` modulo `p^{k+1}` and reduces to `X₁` modulo `p^{k - d}`. -/
theorem jacobian_hensel_step_split {p d k n m : ℕ} (hk : 2 * d + 1 ≤ k)
    {S₀ : Matrix (Fin n) (Fin n) (ZMod (p ^ (k + 1)))}
    {T₀ M₀ E : Matrix (Fin m) (Fin m) (ZMod (p ^ (k + 1)))}
    {X₁ X₂ : Matrix (Fin n) (Fin m) (ZMod (p ^ (k + 1)))}
    (hTM : T₀ * M₀ = ((p ^ d : ℕ) : ZMod (p ^ (k + 1))) • 1)
    (herr : X₂.transpose * S₀ * X₁ - T₀ = ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • E) :
    let X₁' := X₁ - ((p ^ (k - d) : ℕ) : ZMod (p ^ (k + 1))) • (X₁ * M₀ * E)
    have hdvd : p ^ (k - d) ∣ p ^ (k + 1) := pow_dvd_pow p (by omega)
    X₂.transpose * S₀ * X₁' = T₀ ∧
      X₁'.map (ZMod.castHom hdvd (ZMod (p ^ (k - d)))) =
        X₁.map (ZMod.castHom hdvd (ZMod (p ^ (k - d)))) := by
  intro X₁' hdvd
  have hXprod : X₂.transpose * S₀ * X₁ =
      T₀ + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • E :=
    (sub_eq_iff_eq_add.mp herr).trans (add_comm _ _)
  have hpow_zero : ((p ^ (2 * k - d) : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
    natCast_pow_eq_zero_of_le (RingHom.id _) (by omega)
  have hkd_add : (k - d) + d = k := by omega
  have hkd_k : (k - d) + k = 2 * k - d := by omega
  constructor
  · have hterm : X₂.transpose * S₀ * X₁' =
        X₂.transpose * S₀ * X₁ -
          ((p ^ (k - d) : ℕ) : ZMod (p ^ (k + 1))) • ((X₂.transpose * S₀ * X₁) * M₀ * E) := by
      simp only [X₁', Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hterm, hXprod]
    have hcorr : ((p ^ (k - d) : ℕ) : ZMod (p ^ (k + 1))) •
          ((T₀ + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • E) * M₀ * E) =
        ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • E := by
      rw [Matrix.add_mul, Matrix.add_mul, hTM, smul_add]
      have h₁ : ((p ^ (k - d) : ℕ) : ZMod (p ^ (k + 1))) •
            ((((p ^ d : ℕ) : ZMod (p ^ (k + 1))) • (1 : Matrix (Fin m) (Fin m) _)) * E) =
          ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • E := by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Nat.cast_mul, ← pow_add, hkd_add]
      have h₂ : ((p ^ (k - d) : ℕ) : ZMod (p ^ (k + 1))) •
            ((((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • E) * M₀ * E) = 0 := by
        rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← Nat.cast_mul, ← pow_add,
          hkd_k, hpow_zero, zero_smul]
      rw [h₁, h₂, add_zero]
    rw [hcorr, add_sub_cancel_right]
  · let φ := ZMod.castHom hdvd (ZMod (p ^ (k - d)))
    have hφ0 : φ ((p ^ (k - d) : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
      rw [map_natCast]
      exact ZMod.natCast_self (p ^ (k - d))
    ext i j
    simp only [Matrix.map_apply]
    change φ (X₁' i j) = φ (X₁ i j)
    simp only [X₁', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      map_sub, map_mul, hφ0, zero_mul, sub_zero]

/-- **Higher-Precision Quadratic Jacobian Hensel Step (`k ≥ 2 d + 1`)**:
In `QuadQuotient t ν (p^{k+1})` with `k ≥ 2 d + 1` and `2 * u₂ = 1`, any approximate solution
`X₀` with `X₀^σ S X₀ - T = p^k E` where `T M₀ = p^d I_m` lifts to an exact solution `X̃₀`
congruent to `X₀` modulo `p^{k - d}`. -/
theorem jacobian_hensel_step_quad {t ν : ℤ} {p d k n m : ℕ} (hk : 2 * d + 1 ≤ k)
    {u₂ : ZMod (p ^ (k + 1))} (hu₂ : 2 * u₂ = 1)
    {S : Matrix (Fin n) (Fin n) (QuadQuotient t ν (p ^ (k + 1)))}
    {T M₀ E : Matrix (Fin m) (Fin m) (QuadQuotient t ν (p ^ (k + 1)))}
    {X₀ : Matrix (Fin n) (Fin m) (QuadQuotient t ν (p ^ (k + 1)))}
    (hS : IsSigmaHermitian (quadConj t ν (p ^ (k + 1))) S)
    (hT : IsSigmaHermitian (quadConj t ν (p ^ (k + 1))) T)
    (hTM : T * M₀ = ((p ^ d : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • 1)
    (herr : sesquilinearGram (quadConj t ν (p ^ (k + 1))) S X₀ - T =
      ((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E) :
    let c₂ : QuadQuotient t ν (p ^ (k + 1)) := quadScalar t ν (p ^ (k + 1)) u₂
    let Δ := -(((p ^ (k - d) : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • (X₀ * M₀ * (c₂ • E)))
    let X₁ := X₀ + Δ
    have hdvd : p ^ (k - d) ∣ p ^ (k + 1) := pow_dvd_pow p (by omega)
    sesquilinearGram (quadConj t ν (p ^ (k + 1))) S X₁ = T ∧
      X₁.map (quadReduce t ν hdvd) = X₀.map (quadReduce t ν hdvd) := by
  intro c₂ Δ X₁ hdvd
  set σ := quadConj t ν (p ^ (k + 1))
  have hσ : Function.Involutive σ := quadConj_involutive t ν (p ^ (k + 1))
  have hXgram : sesquilinearGram σ S X₀ =
      T + ((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E :=
    (sub_eq_iff_eq_add.mp herr).trans (add_comm _ _)
  have hpkE_herm : IsSigmaHermitian σ (((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E) := by
    rw [← herr]
    exact (isSigmaHermitian_sesquilinearGram hσ hS X₀).sub hT
  have hpow1 : ((p ^ (2 * k - d) : ℕ) : QuadQuotient t ν (p ^ (k + 1))) = 0 :=
    natCast_pow_eq_zero_of_le (quadScalar t ν (p ^ (k + 1))) (by omega)
  have hpow2 : ((p ^ (2 * (k - d)) : ℕ) : QuadQuotient t ν (p ^ (k + 1))) = 0 :=
    natCast_pow_eq_zero_of_le (quadScalar t ν (p ^ (k + 1))) (by omega)
  have hkd_add : (k - d) + d = k := by omega
  have hkd_k : (k - d) + k = 2 * k - d := by omega
  have hkd_two : (k - d) + (k - d) = 2 * (k - d) := by omega
  constructor
  · rw [sesquilinearGram_add_eq hσ hS X₀ Δ]
    have hquad_zero : sesquilinearGram σ S Δ = 0 := by
      set Y := X₀ * M₀ * (c₂ • E)
      have hΔ_eq : Δ = -(((p ^ (k - d) : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • Y) := rfl
      have hadj_pkd : sesquilinearAdjoint σ Δ =
          -(((p ^ (k - d) : ℕ) : QuadQuotient t ν (p ^ (k + 1))) •
            sesquilinearAdjoint σ Y) := by
        apply Matrix.ext
        intro i j
        simp [hΔ_eq, smul_eq_mul]
      rw [sesquilinearGram_def, hadj_pkd, hΔ_eq]
      simp only [Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← Nat.cast_mul, ← pow_add, hkd_two, hpow2, zero_smul]
    have hlin : sesquilinearAdjoint σ X₀ * S * Δ =
        -(c₂ • (((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E)) := by
      have hassoc : sesquilinearAdjoint σ X₀ * S * Δ =
          -(((p ^ (k - d) : ℕ) : QuadQuotient t ν (p ^ (k + 1))) •
            (sesquilinearGram σ S X₀ * M₀ * (c₂ • E))) := by
        simp only [Δ, sesquilinearGram_def, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc]
      rw [hassoc, hXgram, Matrix.add_mul, Matrix.add_mul, hTM, smul_add]
      have h₁ : ((p ^ (k - d) : ℕ) : QuadQuotient t ν (p ^ (k + 1))) •
            ((((p ^ d : ℕ) : QuadQuotient t ν (p ^ (k + 1))) •
              (1 : Matrix (Fin m) (Fin m) _)) * (c₂ • E)) =
          c₂ • (((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E) := by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Nat.cast_mul, ← pow_add,
          hkd_add, smul_comm]
      have h₂ : ((p ^ (k - d) : ℕ) : QuadQuotient t ν (p ^ (k + 1))) •
            ((((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E) * M₀ * (c₂ • E)) = 0 := by
        rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← Nat.cast_mul, ← pow_add,
          hkd_k, hpow1, zero_smul]
      rw [h₁, h₂, add_zero]
    have hjac : sesquilinearJacobian σ S X₀ Δ =
        -(((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E) := by
      rw [sesquilinearJacobian_def, hlin, sesquilinearAdjoint_neg]
      have hadj_c : sesquilinearAdjoint σ
            (c₂ • (((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E)) =
          c₂ • (((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E) := by
        have hc₂_fix : σ c₂ = c₂ := quadConj_quadScalar t ν (p ^ (k + 1)) u₂
        have hadj_smul : sesquilinearAdjoint σ
              (c₂ • (((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E)) =
            c₂ • sesquilinearAdjoint σ
              (((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E) := by
          apply Matrix.ext
          intro i j
          simp [smul_eq_mul, map_mul, hc₂_fix]
        rw [hadj_smul, hpkE_herm]
      rw [hadj_c]
      have htwo_c₂ : c₂ + c₂ = 1 := by
        apply QuadQuotient.ext
        · change u₂ + u₂ = 1
          calc
            u₂ + u₂ = 2 * u₂ := by ring
            _ = 1 := hu₂
        · simp [c₂]
      calc
        -(c₂ • (((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E)) +
            -(c₂ • (((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E))
            = -((c₂ + c₂) • (((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E)) := by
              rw [add_smul, neg_add]
        _ = -(((p ^ k : ℕ) : QuadQuotient t ν (p ^ (k + 1))) • E) := by
              rw [htwo_c₂, one_smul]
    rw [hXgram, hjac, hquad_zero, add_zero, add_neg_cancel_right]
  · have hred0 : quadReduce t ν hdvd ((p ^ (k - d) : ℕ) : QuadQuotient t ν (p ^ (k + 1))) = 0 := by
      rw [map_natCast]
      apply QuadQuotient.ext
      · change ((p ^ (k - d) : ℕ) : ZMod (p ^ (k - d))) = 0
        exact ZMod.natCast_self (p ^ (k - d))
      · rfl
    apply Matrix.ext
    intro i j
    simp only [X₁, Δ, Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_neg, map_mul, hred0, zero_mul,
      neg_zero, add_zero]

/-! ### 2. Modular Fiber Parametrization, Right-Inverse Kernel Cardinality, and Stabilization -/

/-- Normalized level-`k` split local representation density
`α_{p, k}^{sp}(S₀, T₀) = B_{p^k}(S₀ mod p^k, T₀ mod p^k) / p^{k m(2n - m)}`. -/
def splitLocalDensity (p n m k : ℕ) [NeZero (p ^ k)]
    (S₀ : Matrix (Fin n) (Fin n) ℤ) (T₀ : Matrix (Fin m) (Fin m) ℤ) : ℚ :=
  (splitBilinearFactorCount
      (S₀.map (Int.castRingHom (ZMod (p ^ k))))
      (T₀.map (Int.castRingHom (ZMod (p ^ k)))) : ℚ) /
    ((p : ℚ) ^ (k * m * (2 * n - m)))

theorem splitLocalDensity_def (p n m k : ℕ) [NeZero (p ^ k)]
    (S₀ : Matrix (Fin n) (Fin n) ℤ) (T₀ : Matrix (Fin m) (Fin m) ℤ) :
    splitLocalDensity p n m k S₀ T₀ =
      (splitBilinearFactorCount
          (S₀.map (Int.castRingHom (ZMod (p ^ k))))
          (T₀.map (Int.castRingHom (ZMod (p ^ k)))) : ℚ) /
        ((p : ℚ) ^ (k * m * (2 * n - m))) :=
  rfl

/-- Positivity `0 < splitLocalDensity p n m k S₀ 0` for `p ≥ 1` (producer #1). -/
theorem splitLocalDensity_zero_pos {p : ℕ} (hp : 0 < p) (n m k : ℕ)
    [NeZero (p ^ k)] (S₀ : Matrix (Fin n) (Fin n) ℤ) :
    0 < splitLocalDensity p n m k S₀ 0 := by
  rw [splitLocalDensity_def]
  have h0 : (0 : Matrix (Fin m) (Fin m) ℤ).map (Int.castRingHom (ZMod (p ^ k))) = 0 := by
    ext
    simp
  rw [h0]
  have hcnt : 1 ≤ splitBilinearFactorCount
      (S₀.map (Int.castRingHom (ZMod (p ^ k)))) (0 : Matrix (Fin m) (Fin m) (ZMod (p ^ k))) :=
    splitBilinearFactorCount_zero_pos _
  have hnum : (0 : ℚ) < (splitBilinearFactorCount
      (S₀.map (Int.castRingHom (ZMod (p ^ k))))
      (0 : Matrix (Fin m) (Fin m) (ZMod (p ^ k))) : ℚ) := by exact_mod_cast hcnt
  have hden : (0 : ℚ) < (p : ℚ) ^ (k * m * (2 * n - m)) :=
    pow_pos (by exact_mod_cast hp) _
  exact div_pos hnum hden

/-- Positivity `0 < splitLocalDensity p n n k S₀ S₀` for `p ≥ 1` (producer #2). -/
theorem splitLocalDensity_self_pos {p : ℕ} (hp : 0 < p) (n k : ℕ)
    [NeZero (p ^ k)] (S₀ : Matrix (Fin n) (Fin n) ℤ) :
    0 < splitLocalDensity p n n k S₀ S₀ := by
  rw [splitLocalDensity_def]
  have hcnt := splitBilinearFactorCount_self_pos (S₀.map (Int.castRingHom (ZMod (p ^ k))))
  have hnum : (0 : ℚ) < (splitBilinearFactorCount
      (S₀.map (Int.castRingHom (ZMod (p ^ k))))
      (S₀.map (Int.castRingHom (ZMod (p ^ k)))) : ℚ) := by exact_mod_cast hcnt
  have hden : (0 : ℚ) < (p : ℚ) ^ (k * n * (2 * n - n)) :=
    pow_pos (by exact_mod_cast hp) _
  exact div_pos hnum hden

/-- Canonical Euclidean division equivalence `ZMod (p^k) × ZMod p ≃ ZMod (p^{k+1})`. -/
def zmodFiberEquiv (p k : ℕ) [NeZero p] :
    ZMod (p ^ k) × ZMod p ≃ ZMod (p ^ (k + 1)) :=
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
  { toFun := fun q => ((q.1.val + p ^ k * q.2.val : ℕ) : ZMod (p ^ (k + 1)))
    invFun := fun z => (((z.val % p ^ k : ℕ) : ZMod (p ^ k)), ((z.val / p ^ k : ℕ) : ZMod p))
    left_inv := fun q => by
      have hbound : q.1.val + p ^ k * q.2.val < p ^ (k + 1) := by
        have h1 : q.1.val < p ^ k := ZMod.val_lt q.1
        have h2 : q.2.val + 1 ≤ p := Nat.succ_le_of_lt (ZMod.val_lt q.2)
        calc
          q.1.val + p ^ k * q.2.val < p ^ k + p ^ k * q.2.val := Nat.add_lt_add_right h1 _
          _ = p ^ k * (q.2.val + 1) := by ring
          _ ≤ p ^ k * p := Nat.mul_le_mul_left (p ^ k) h2
          _ = p ^ (k + 1) := (pow_succ p k).symm
      have hval : (((q.1.val + p ^ k * q.2.val : ℕ) : ZMod (p ^ (k + 1)))).val =
          q.1.val + p ^ k * q.2.val :=
        ZMod.val_natCast_of_lt hbound
      ext
      · dsimp only
        rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt q.1),
          ZMod.natCast_zmod_val]
      · dsimp only
        rw [hval, Nat.add_mul_div_left _ _ hpk_pos, Nat.div_eq_of_lt (ZMod.val_lt q.1),
          zero_add, ZMod.natCast_zmod_val]
    right_inv := fun z => by
      have hr_lt : z.val % p ^ k < p ^ k := Nat.mod_lt z.val hpk_pos
      have hq_lt : z.val / p ^ k < p := by
        rw [Nat.div_lt_iff_lt_mul hpk_pos, mul_comm p (p ^ k), ← pow_succ]
        exact ZMod.val_lt z
      dsimp only
      rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_natCast_of_lt hq_lt,
        Nat.mod_add_div, ZMod.natCast_zmod_val] }

@[scoped simp]
theorem zmodFiberEquiv_zero (p k : ℕ) [NeZero p] :
    zmodFiberEquiv p k (0, 0) = 0 := by
  simp [zmodFiberEquiv]

@[scoped simp]
theorem zmodFiberEquiv_symm_zero (p k : ℕ) [NeZero p] :
    (zmodFiberEquiv p k).symm 0 = (0, 0) := by
  simp [zmodFiberEquiv]

/-- Kernel embedding `u ↦ p^k u` from `ZMod p` into `ZMod (p^{k+1})`. -/
def zmodKernelEmbed (p k : ℕ) (u : ZMod p) : ZMod (p ^ (k + 1)) :=
  ((p ^ k * u.val : ℕ) : ZMod (p ^ (k + 1)))

theorem zmodKernelEmbed_def (p k : ℕ) (u : ZMod p) :
    zmodKernelEmbed p k u = ((p ^ k * u.val : ℕ) : ZMod (p ^ (k + 1))) :=
  rfl

theorem zmodFiberEquiv_eq_add_kernel (p k : ℕ) [NeZero p]
    (x : ZMod (p ^ k)) (u : ZMod p) :
    zmodFiberEquiv p k (x, u) =
      (x.val : ZMod (p ^ (k + 1))) + zmodKernelEmbed p k u := by
  change ((x.val + p ^ k * u.val : ℕ) : ZMod (p ^ (k + 1))) = _
  rw [Nat.cast_add]
  rfl

theorem castHom_zmodFiberEquiv (p k : ℕ) [NeZero p]
    (x : ZMod (p ^ k)) (u : ZMod p) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
      (zmodFiberEquiv p k (x, u)) = x := by
  let φ := ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
  change φ (((x.val + p ^ k * u.val : ℕ) : ZMod (p ^ (k + 1)))) = x
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem zmodKernelEmbed_injective (p k : ℕ) [NeZero p] :
    Function.Injective (zmodKernelEmbed p k) := by
  intro u₁ u₂ h
  have h0 : zmodFiberEquiv p k (0, u₁) = zmodFiberEquiv p k (0, u₂) := by
    rw [zmodFiberEquiv_eq_add_kernel, zmodFiberEquiv_eq_add_kernel, h]
  exact congrArg Prod.snd ((zmodFiberEquiv p k).injective h0)

@[scoped simp]
theorem zmodKernelEmbed_zero (p k : ℕ) :
    zmodKernelEmbed p k 0 = 0 := by
  simp [zmodKernelEmbed]

theorem zmodKernelEmbed_natCast_one (p k : ℕ) :
    zmodKernelEmbed (p + 2) k 1 = ((p + 2) ^ k : ZMod ((p + 2) ^ (k + 1))) := by
  have h1 : ((1 : ZMod (p + 2))).val = 1 := by
    have hlt : 1 < p + 2 := by omega
    exact ZMod.val_natCast_of_lt hlt
  simp [zmodKernelEmbed, h1]

theorem zmodKernelEmbed_add (p k : ℕ) [NeZero p] (u₁ u₂ : ZMod p) :
    zmodKernelEmbed p k (u₁ + u₂) =
      zmodKernelEmbed p k u₁ + zmodKernelEmbed p k u₂ := by
  have hdiv := Nat.mod_add_div (u₁.val + u₂.val) p
  rw [← ZMod.val_add] at hdiv
  have hmul : p ^ k * (u₁.val + u₂.val) =
      p ^ k * (u₁ + u₂).val + p ^ (k + 1) * ((u₁.val + u₂.val) / p) := by
    conv_lhs => rw [← hdiv]
    rw [pow_succ]
    ring
  calc
    zmodKernelEmbed p k (u₁ + u₂)
        = ((p ^ k * (u₁ + u₂).val : ℕ) : ZMod (p ^ (k + 1))) +
            ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 1))) *
              (((u₁.val + u₂.val) / p : ℕ) : ZMod (p ^ (k + 1))) := by
          rw [ZMod.natCast_self, zero_mul, add_zero]
          rfl
    _ = ((p ^ k * (u₁.val + u₂.val) : ℕ) : ZMod (p ^ (k + 1))) := by
          rw [← Nat.cast_mul, ← Nat.cast_add, ← hmul]
    _ = zmodKernelEmbed p k u₁ + zmodKernelEmbed p k u₂ := by
          rw [mul_add, Nat.cast_add]
          rfl

theorem zmodKernelEmbed_neg (p k : ℕ) [NeZero p] (u : ZMod p) :
    zmodKernelEmbed p k (-u) = -zmodKernelEmbed p k u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← zmodKernelEmbed_add, neg_add_cancel, zmodKernelEmbed_zero]

theorem zmodKernelEmbed_mul_left (p : ℕ) {k : ℕ} [NeZero p] (hk : 1 ≤ k)
    (a : ZMod (p ^ (k + 1))) (u : ZMod p) :
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (by omega)
    a * zmodKernelEmbed p k u =
      zmodKernelEmbed p k (ZMod.castHom hdvd (ZMod p) a * u) := by
  intro hdvd
  let ā : ZMod p := ZMod.castHom hdvd (ZMod p) a
  have hā_eq : ā = (a.val : ZMod p) := by
    dsimp only [ā]
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact map_natCast _ a.val
  have hdiv := Nat.mod_add_div (a.val * u.val) p
  have hmod : (ā * u).val = (a.val * u.val) % p := by
    rw [hā_eq]
    conv_lhs =>
      arg 1
      arg 2
      rw [← ZMod.natCast_zmod_val u]
    rw [← Nat.cast_mul, ZMod.val_natCast]
  rw [← hmod] at hdiv
  have hmul : p ^ k * (a.val * u.val) =
      p ^ k * (ā * u).val + p ^ (k + 1) * ((a.val * u.val) / p) := by
    calc
      p ^ k * (a.val * u.val) = p ^ k * ((ā * u).val + p * ((a.val * u.val) / p)) := by
        rw [hdiv]
      _ = p ^ k * (ā * u).val + (p ^ k * p) * ((a.val * u.val) / p) := by ring
      _ = p ^ k * (ā * u).val + p ^ (k + 1) * ((a.val * u.val) / p) := by rw [← pow_succ]
  calc
    a * zmodKernelEmbed p k u
        = (a.val : ZMod (p ^ (k + 1))) * ((p ^ k * u.val : ℕ) : ZMod (p ^ (k + 1))) := by
          rw [ZMod.natCast_zmod_val]
          rfl
    _ = ((p ^ k * (a.val * u.val) : ℕ) : ZMod (p ^ (k + 1))) := by
          push_cast
          ring
    _ = ((p ^ k * (ā * u).val + p ^ (k + 1) * ((a.val * u.val) / p) : ℕ) :
          ZMod (p ^ (k + 1))) := by rw [hmul]
    _ = zmodKernelEmbed p k (ā * u) := by
          rw [Nat.cast_add, Nat.cast_mul (p ^ (k + 1)), ZMod.natCast_self, zero_mul, add_zero]
          rfl

theorem zmodKernelEmbed_mul_right (p : ℕ) {k : ℕ} [NeZero p] (hk : 1 ≤ k)
    (u : ZMod p) (a : ZMod (p ^ (k + 1))) :
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (by omega)
    zmodKernelEmbed p k u * a =
      zmodKernelEmbed p k (u * ZMod.castHom hdvd (ZMod p) a) := by
  intro hdvd
  rw [mul_comm, zmodKernelEmbed_mul_left p hk a u, mul_comm (ZMod.castHom hdvd (ZMod p) a) u]

theorem zmodKernelEmbed_mul_kernel {p k : ℕ} (hk : 1 ≤ k)
    (u₁ u₂ : ZMod p) :
    zmodKernelEmbed p k u₁ * zmodKernelEmbed p k u₂ = 0 := by
  have hexp : k + 1 ≤ k + k := by omega
  have hz : ((p ^ (k + k) : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
    natCast_pow_eq_zero_of_le (RingHom.id _) hexp
  change ((p ^ k * u₁.val : ℕ) : ZMod (p ^ (k + 1))) *
      ((p ^ k * u₂.val : ℕ) : ZMod (p ^ (k + 1))) = 0
  calc
    ((p ^ k * u₁.val : ℕ) : ZMod (p ^ (k + 1))) *
        ((p ^ k * u₂.val : ℕ) : ZMod (p ^ (k + 1)))
        = ((p ^ (k + k) : ℕ) : ZMod (p ^ (k + 1))) *
            ((u₁.val * u₂.val : ℕ) : ZMod (p ^ (k + 1))) := by
          rw [pow_add]
          push_cast
          ring
    _ = 0 := by rw [hz, zero_mul]

theorem eq_zmodKernelEmbed_of_castHom_eq_zero {p k : ℕ} [NeZero p]
    {z : ZMod (p ^ (k + 1))}
    (hz : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) z = 0) :
    z = zmodKernelEmbed p k ((zmodFiberEquiv p k).symm z).2 := by
  set q := (zmodFiberEquiv p k).symm z
  have hzq : z = zmodFiberEquiv p k q := ((zmodFiberEquiv p k).apply_symm_apply z).symm
  have hq1 : q.1 = 0 := by
    have h1 := castHom_zmodFiberEquiv p k q.1 q.2
    rw [← Prod.eta q, ← hzq] at h1
    exact h1.symm.trans hz
  conv_lhs => rw [hzq, ← Prod.eta q, hq1]
  rw [zmodFiberEquiv_eq_add_kernel]
  simp

/-- Generic right-inverse linear fiber cardinality over any finite commutative ring `A`:
if `L * Rinv = 1` with `L : M_{m, n}(A)` and `m ≤ n`, then for every `W : M_m(A)`,
`#{U ∈ M_{n, m}(A) | L * U = W} = |A|^{m(n - m)}`. -/
theorem card_leftMul_fiber_of_rightInv {A : Type*} [CommRing A] [Fintype A] [DecidableEq A]
    (hcard_pos : 0 < Fintype.card A) {n m : ℕ} (hmn : m ≤ n)
    {L : Matrix (Fin m) (Fin n) A} {Rinv : Matrix (Fin n) (Fin m) A}
    (hLR : L * Rinv = 1) (W : Matrix (Fin m) (Fin m) A) :
    (Finset.univ.filter (fun U : Matrix (Fin n) (Fin m) A => L * U = W)).card =
      Fintype.card A ^ (m * (n - m)) := by
  let kerSet : Finset (Matrix (Fin n) (Fin m) A) :=
    Finset.univ.filter (fun K => L * K = 0)
  have hsplit : kerSet.card * Fintype.card (Matrix (Fin m) (Fin m) A) =
      Fintype.card (Matrix (Fin n) (Fin m) A) := by
    rw [← Finset.card_univ, ← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun PZ _ => PZ.1 + Rinv * PZ.2) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro PZ₁ h₁ PZ₂ h₂ heq
      rw [Finset.mem_product, Finset.mem_filter] at h₁ h₂
      have hL₁ : L * (PZ₁.1 + Rinv * PZ₁.2) = PZ₁.2 := by
        rw [Matrix.mul_add, h₁.1.2, zero_add, ← Matrix.mul_assoc, hLR, Matrix.one_mul]
      have hL₂ : L * (PZ₂.1 + Rinv * PZ₂.2) = PZ₂.2 := by
        rw [Matrix.mul_add, h₂.1.2, zero_add, ← Matrix.mul_assoc, hLR, Matrix.one_mul]
      have h2eq : PZ₁.2 = PZ₂.2 := by rw [← hL₁, heq, hL₂]
      have h1eq : PZ₁.1 = PZ₂.1 := by
        rw [h2eq] at heq
        exact add_right_cancel heq
      exact Prod.ext h1eq h2eq
    · intro U _
      let Z := L * U
      let K := U - Rinv * Z
      have hLK : L * K = 0 := by
        simp only [K, Z, Matrix.mul_sub, ← Matrix.mul_assoc, hLR, Matrix.one_mul, sub_self]
      refine ⟨(K, Z), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLK⟩,
        Finset.mem_univ _⟩, sub_add_cancel U (Rinv * Z)⟩
  have hcard_mm : Fintype.card (Matrix (Fin m) (Fin m) A) = Fintype.card A ^ (m * m) := by
    change Fintype.card (Fin m → Fin m → A) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  have hcard_nm : Fintype.card (Matrix (Fin n) (Fin m) A) = Fintype.card A ^ (m * n) := by
    change Fintype.card (Fin n → Fin m → A) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin m, Fintype.card_fin n, ← pow_mul]
  have hexp : m * n = m * (n - m) + m * m := by
    rw [← mul_add, Nat.sub_add_cancel hmn]
  rw [hcard_mm, hcard_nm, hexp, pow_add] at hsplit
  have hker_card : kerSet.card = Fintype.card A ^ (m * (n - m)) :=
    Nat.mul_right_cancel (pow_pos hcard_pos (m * m)) hsplit
  rw [← hker_card]
  symm
  refine Finset.card_bij (fun K _ => K + Rinv * W) ?_ ?_ ?_
  · intro K hK
    rw [Finset.mem_filter] at hK ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Matrix.mul_add, hK.2, zero_add, ← Matrix.mul_assoc, hLR, Matrix.one_mul]
  · intro K₁ _ K₂ _ h
    exact add_right_cancel h
  · intro U hU
    rw [Finset.mem_filter] at hU
    refine ⟨U - Rinv * W, ?_, sub_add_cancel U (Rinv * W)⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Matrix.mul_sub, hU.2, ← Matrix.mul_assoc, hLR, Matrix.one_mul, sub_self]

private lemma matrix_map_ringHom_mul {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {α β γ : Type*} [Fintype β]
    (A : Matrix α β R) (B : Matrix β γ R) :
    (A * B).map φ = A.map φ * B.map φ := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_ringHom_transpose {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {α β : Type*} (A : Matrix α β R) :
    A.transpose.map φ = (A.map φ).transpose :=
  rfl

/-- **Smooth Split Hensel Step**: For prime `p`, `k ≥ 1`, and `m ≤ n`, if `T_{k+1} mod p` is
invertible in `M_m(ZMod p)`, then
`B_{p^{k+1}}(S_{k+1}, T_{k+1}) = p^{m(2n - m)} B_{p^k}(S_k, T_k)`. -/
theorem splitBilinearFactorCount_hensel_step {p k n m : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hmn : m ≤ n)
    (S_next : Matrix (Fin n) (Fin n) (ZMod (p ^ (k + 1))))
    (T_next : Matrix (Fin m) (Fin m) (ZMod (p ^ (k + 1))))
    (hT_unit : IsUnit (T_next.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)))) :
    let hdvd_k : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
    let S_cur := S_next.map (ZMod.castHom hdvd_k (ZMod (p ^ k)))
    let T_cur := T_next.map (ZMod.castHom hdvd_k (ZMod (p ^ k)))
    splitBilinearFactorCount S_next T_next =
      p ^ (m * (2 * n - m)) * splitBilinearFactorCount S_cur T_cur := by
  intro hdvd_k S_cur T_cur
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let hdvd_p : p ∣ p ^ (k + 1) := dvd_pow_self p (by omega)
  let hdvd_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
  let φ_k := ZMod.castHom hdvd_k (ZMod (p ^ k))
  let φ_p := ZMod.castHom hdvd_p (ZMod p)
  let φ_kp := ZMod.castHom hdvd_pk (ZMod p)
  have hS_cur : S_cur = S_next.map φ_k := rfl
  have hT_cur : T_cur = T_next.map φ_k := rfl
  have hcomp_φ : ∀ z : ZMod (p ^ (k + 1)), φ_kp (φ_k z) = φ_p z := by
    intro z
    have hhom : φ_kp.comp φ_k = φ_p := Subsingleton.elim _ _
    exact congrFun (congrArg DFunLike.coe hhom) z
  let liftMat : Matrix (Fin n) (Fin m) (ZMod (p ^ k)) → Matrix (Fin n) (Fin m) (ZMod p) →
      Matrix (Fin n) (Fin m) (ZMod (p ^ (k + 1))) :=
    fun X U => Matrix.of (fun i j => zmodFiberEquiv p k (X i j, U i j))
  have hfiber_card : ∀ P ∈ splitBilinearFactorFinset S_cur T_cur,
      (Finset.univ.filter
        (fun Q : Matrix (Fin n) (Fin m) (ZMod p) × Matrix (Fin n) (Fin m) (ZMod p) =>
          (liftMat P.1 Q.1, liftMat P.2 Q.2) ∈ splitBilinearFactorFinset S_next T_next)).card =
        p ^ (m * (2 * n - m)) := by
    intro P hP
    rw [mem_splitBilinearFactorFinset_iff] at hP
    let X1_0 : Matrix (Fin n) (Fin m) (ZMod (p ^ (k + 1))) := liftMat P.1 0
    let X2_0 : Matrix (Fin n) (Fin m) (ZMod (p ^ (k + 1))) := liftMat P.2 0
    have hred1 : X1_0.map φ_k = P.1 := by
      ext i j
      exact castHom_zmodFiberEquiv p k (P.1 i j) 0
    have hred2 : X2_0.map φ_k = P.2 := by
      ext i j
      exact castHom_zmodFiberEquiv p k (P.2 i j) 0
    let E_raw : Matrix (Fin m) (Fin m) (ZMod (p ^ (k + 1))) :=
      X2_0.transpose * S_next * X1_0 - T_next
    have hE_zero_k : E_raw.map φ_k = 0 := by
      have hmap : (X2_0.transpose * S_next * X1_0).map φ_k = P.2.transpose * S_cur * P.1 := by
        rw [matrix_map_ringHom_mul, matrix_map_ringHom_mul, matrix_map_ringHom_transpose,
          hred1, hred2, ← hS_cur]
      rw [Matrix.map_sub φ_k (map_sub φ_k), hmap, hP, ← hT_cur, sub_self]
    let E_bar : Matrix (Fin m) (Fin m) (ZMod p) :=
      Matrix.of (fun a b => ((zmodFiberEquiv p k).symm (E_raw a b)).2)
    have hE_eq : ∀ a b, E_raw a b = zmodKernelEmbed p k (E_bar a b) := by
      intro a b
      exact eq_zmodKernelEmbed_of_castHom_eq_zero (congrFun (congrFun hE_zero_k a) b)
    let X₁_bar : Matrix (Fin n) (Fin m) (ZMod p) := X1_0.map φ_p
    let X₂_bar : Matrix (Fin n) (Fin m) (ZMod p) := X2_0.map φ_p
    let S_bar : Matrix (Fin n) (Fin n) (ZMod p) := S_next.map φ_p
    let T_bar : Matrix (Fin m) (Fin m) (ZMod p) := T_next.map φ_p
    have hbar_prod : X₂_bar.transpose * S_bar * X₁_bar = T_bar := by
      have hp_eq := congrArg (fun M => M.map φ_kp) hP
      ext a b
      have hent := congrFun (congrFun hp_eq a) b
      have hX1b : ∀ r c, φ_kp (P.1 r c) = X₁_bar r c := by
        intro r c
        rw [← congrFun (congrFun hred1 r) c]
        exact hcomp_φ (X1_0 r c)
      have hX2b : ∀ r c, φ_kp (P.2 r c) = X₂_bar r c := by
        intro r c
        rw [← congrFun (congrFun hred2 r) c]
        exact hcomp_φ (X2_0 r c)
      have hSb : ∀ r c, φ_kp (S_cur r c) = S_bar r c := by
        intro r c
        exact hcomp_φ (S_next r c)
      have hTb : φ_kp (T_cur a b) = T_bar a b := hcomp_φ (T_next a b)
      simpa [Matrix.mul_apply, hX1b, hX2b, hSb, hTb] using hent
    have heq_lin : ∀ Q : Matrix (Fin n) (Fin m) (ZMod p) × Matrix (Fin n) (Fin m) (ZMod p),
        (liftMat P.1 Q.1, liftMat P.2 Q.2) ∈ splitBilinearFactorFinset S_next T_next ↔
          (X₂_bar.transpose * S_bar) * Q.1 = -E_bar - Q.2.transpose * (S_bar * X₁_bar) := by
      intro Q
      rw [mem_splitBilinearFactorFinset_iff]
      have hdecomp1 : liftMat P.1 Q.1 =
          X1_0 + Matrix.of (fun i j => zmodKernelEmbed p k (Q.1 i j)) := by
        ext i j
        simp [liftMat, X1_0, zmodFiberEquiv_eq_add_kernel, zmodKernelEmbed_zero]
      have hdecomp2 : liftMat P.2 Q.2 =
          X2_0 + Matrix.of (fun i j => zmodKernelEmbed p k (Q.2 i j)) := by
        ext i j
        simp [liftMat, X2_0, zmodFiberEquiv_eq_add_kernel, zmodKernelEmbed_zero]
      rw [hdecomp1, hdecomp2, ← sub_eq_zero]
      let K₁ : Matrix (Fin n) (Fin m) (ZMod (p ^ (k + 1))) :=
        Matrix.of (fun i j => zmodKernelEmbed p k (Q.1 i j))
      let K₂ : Matrix (Fin n) (Fin m) (ZMod (p ^ (k + 1))) :=
        Matrix.of (fun i j => zmodKernelEmbed p k (Q.2 i j))
      change (X2_0 + K₂).transpose * S_next * (X1_0 + K₁) - T_next = 0 ↔ _
      have hexpand : (X2_0 + K₂).transpose * S_next * (X1_0 + K₁) - T_next =
          E_raw + X2_0.transpose * S_next * K₁ + K₂.transpose * S_next * X1_0 +
            K₂.transpose * S_next * K₁ := by
        dsimp only [E_raw]
        rw [Matrix.transpose_add]
        simp only [Matrix.add_mul, Matrix.mul_add, sub_eq_add_neg]
        abel
      have hKquad : K₂.transpose * S_next * K₁ = 0 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, K₁, K₂, Matrix.of_apply,
          Matrix.zero_apply, Finset.sum_mul]
        refine Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun c _ => ?_))
        rw [zmodKernelEmbed_mul_right p hk, zmodKernelEmbed_mul_kernel hk]
      have hKlin1 : ∀ a b, (X2_0.transpose * S_next * K₁) a b =
          zmodKernelEmbed p k (((X₂_bar.transpose * S_bar) * Q.1) a b) := by
        intro a b
        have hsum_emb : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod p),
            (∑ r ∈ s, zmodKernelEmbed p k (f r)) = zmodKernelEmbed p k (∑ r ∈ s, f r) := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => simp [zmodKernelEmbed_zero]
          | cons x s hxs ih => rw [Finset.sum_cons, Finset.sum_cons, ih, zmodKernelEmbed_add]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, K₁, Matrix.of_apply]
        have hstep : ∀ r : Fin n,
            (∑ c : Fin n, X2_0 c a * S_next c r) * zmodKernelEmbed p k (Q.1 r b) =
              zmodKernelEmbed p k
                ((∑ c : Fin n, X₂_bar c a * S_bar c r) * Q.1 r b) := by
          intro r
          rw [zmodKernelEmbed_mul_left p hk]
          congr 1
          simp [X₂_bar, S_bar, φ_p]
        simp_rw [hstep]
        exact hsum_emb Finset.univ _
      have hKlin2 : ∀ a b, (K₂.transpose * S_next * X1_0) a b =
          zmodKernelEmbed p k ((Q.2.transpose * (S_bar * X₁_bar)) a b) := by
        intro a b
        have hsum_emb : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod p),
            (∑ r ∈ s, zmodKernelEmbed p k (f r)) = zmodKernelEmbed p k (∑ r ∈ s, f r) := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => simp [zmodKernelEmbed_zero]
          | cons x s hxs ih => rw [Finset.sum_cons, Finset.sum_cons, ih, zmodKernelEmbed_add]
        have hassoc : K₂.transpose * S_next * X1_0 = K₂.transpose * (S_next * X1_0) := by
          rw [Matrix.mul_assoc]
        rw [hassoc]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, K₂, Matrix.of_apply]
        have hstep : ∀ r : Fin n,
            zmodKernelEmbed p k (Q.2 r a) * (∑ c : Fin n, S_next r c * X1_0 c b) =
              zmodKernelEmbed p k
                (Q.2 r a * (∑ c : Fin n, S_bar r c * X₁_bar c b)) := by
          intro r
          rw [zmodKernelEmbed_mul_right p hk]
          congr 1
          simp [X₁_bar, S_bar, φ_p]
        simp_rw [hstep]
        exact hsum_emb Finset.univ _
      rw [hexpand, hKquad, add_zero]
      constructor
      · intro hzero
        ext a b
        have hent := congrFun (congrFun hzero a) b
        simp only [Matrix.add_apply, Matrix.zero_apply] at hent
        rw [hE_eq a b, hKlin1 a b, hKlin2 a b, ← zmodKernelEmbed_add,
          ← zmodKernelEmbed_add, ← zmodKernelEmbed_zero p k] at hent
        have hinj := zmodKernelEmbed_injective p k hent
        calc
          ((X₂_bar.transpose * S_bar) * Q.1) a b
              = (E_bar a b + ((X₂_bar.transpose * S_bar) * Q.1) a b +
                  (Q.2.transpose * (S_bar * X₁_bar)) a b) - E_bar a b -
                  (Q.2.transpose * (S_bar * X₁_bar)) a b := by ring
          _ = 0 - E_bar a b - (Q.2.transpose * (S_bar * X₁_bar)) a b := by rw [hinj]
          _ = (-E_bar - Q.2.transpose * (S_bar * X₁_bar)) a b := by
                simp [sub_eq_add_neg]
      · intro hsol
        ext a b
        simp only [Matrix.add_apply, Matrix.zero_apply]
        rw [hE_eq a b, hKlin1 a b, hKlin2 a b, ← zmodKernelEmbed_add,
          ← zmodKernelEmbed_add, ← zmodKernelEmbed_zero p k]
        congr 1
        have hent := congrFun (congrFun hsol a) b
        rw [hent]
        simp only [Matrix.sub_apply, Matrix.neg_apply]
        ring
    let Tu := hT_unit.unit
    let Rinv : Matrix (Fin n) (Fin m) (ZMod p) := X₁_bar * (Tu⁻¹).val
    have hLR : (X₂_bar.transpose * S_bar) * Rinv = 1 := by
      dsimp only [Rinv]
      rw [← Matrix.mul_assoc, hbar_prod]
      exact Units.mul_inv Tu
    have hcard_Zp : Fintype.card (ZMod p) = p := ZMod.card p
    have hprod_filter :
        (Finset.univ.filter
          (fun Q : Matrix (Fin n) (Fin m) (ZMod p) × Matrix (Fin n) (Fin m) (ZMod p) =>
            (liftMat P.1 Q.1, liftMat P.2 Q.2) ∈ splitBilinearFactorFinset S_next T_next)).card =
          ∑ Q₂ : Matrix (Fin n) (Fin m) (ZMod p),
            (Finset.univ.filter (fun Q₁ : Matrix (Fin n) (Fin m) (ZMod p) =>
              (X₂_bar.transpose * S_bar) * Q₁ =
                -E_bar - Q₂.transpose * (S_bar * X₁_bar))).card := by
      simp_rw [heq_lin, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun Q _ => (Q.2, Q.1)) (fun _ _ => Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩) ?_ ?_ (fun _ _ => rfl)
      · intro Q₁ _ Q₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro QP _
        exact ⟨(QP.2, QP.1), Finset.mem_univ _, rfl⟩
    rw [hprod_filter]
    have hcard_Zp_pos : 0 < Fintype.card (ZMod p) := by
      rw [hcard_Zp]
      exact hp_pos
    have hinner_const : ∀ Q₂ : Matrix (Fin n) (Fin m) (ZMod p),
        (Finset.univ.filter (fun Q₁ : Matrix (Fin n) (Fin m) (ZMod p) =>
          (X₂_bar.transpose * S_bar) * Q₁ =
            -E_bar - Q₂.transpose * (S_bar * X₁_bar))).card = p ^ (m * (n - m)) := by
      intro Q₂
      rw [card_leftMul_fiber_of_rightInv hcard_Zp_pos hmn hLR, hcard_Zp]
    simp_rw [hinner_const]
    have hcard_mat : Fintype.card (Matrix (Fin n) (Fin m) (ZMod p)) = p ^ (m * n) := by
      change Fintype.card (Fin n → Fin m → ZMod p) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin m, Fintype.card_fin n,
        hcard_Zp, ← pow_mul]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_mat, ← pow_add]
    congr 1
    rw [← mul_add]
    congr 1
    omega
  rw [splitBilinearFactorCount_def, splitBilinearFactorCount_def]
  have htotal : (splitBilinearFactorFinset S_next T_next).card =
      ∑ P ∈ splitBilinearFactorFinset S_cur T_cur,
        (Finset.univ.filter
          (fun Q : Matrix (Fin n) (Fin m) (ZMod p) × Matrix (Fin n) (Fin m) (ZMod p) =>
            (liftMat P.1 Q.1, liftMat P.2 Q.2) ∈
              splitBilinearFactorFinset S_next T_next)).card := by
    let pairs := (splitBilinearFactorFinset S_cur T_cur).biUnion
      (fun P => (Finset.univ.filter
        (fun Q : Matrix (Fin n) (Fin m) (ZMod p) × Matrix (Fin n) (Fin m) (ZMod p) =>
          (liftMat P.1 Q.1, liftMat P.2 Q.2) ∈ splitBilinearFactorFinset S_next T_next)).image
        (fun Q => (P, Q)))
    have hbij : (splitBilinearFactorFinset S_next T_next).card = pairs.card := by
      refine Finset.card_bij
        (fun X _ =>
          ((X.1.map φ_k, X.2.map φ_k),
            (Matrix.of (fun i j => ((zmodFiberEquiv p k).symm (X.1 i j)).2),
              Matrix.of (fun i j => ((zmodFiberEquiv p k).symm (X.2 i j)).2)))) ?_ ?_ ?_
      · intro X hX
        rw [mem_splitBilinearFactorFinset_iff] at hX
        have hP_mem : (X.1.map φ_k, X.2.map φ_k) ∈ splitBilinearFactorFinset S_cur T_cur := by
          rw [mem_splitBilinearFactorFinset_iff, hS_cur, hT_cur,
            ← matrix_map_ringHom_transpose, ← matrix_map_ringHom_mul,
            ← matrix_map_ringHom_mul, hX]
        have hrec1 : liftMat (X.1.map φ_k)
            (Matrix.of (fun i j => ((zmodFiberEquiv p k).symm (X.1 i j)).2)) = X.1 := by
          ext i j
          set q := (zmodFiberEquiv p k).symm (X.1 i j)
          have hzq : X.1 i j = zmodFiberEquiv p k q :=
            ((zmodFiberEquiv p k).apply_symm_apply (X.1 i j)).symm
          have hq1 : φ_k (X.1 i j) = q.1 := by
            rw [hzq, ← Prod.eta q]
            exact castHom_zmodFiberEquiv p k q.1 q.2
          simp only [liftMat, Matrix.of_apply, Matrix.map_apply, hq1]
          rw [Prod.eta q, ← hzq]
        have hrec2 : liftMat (X.2.map φ_k)
            (Matrix.of (fun i j => ((zmodFiberEquiv p k).symm (X.2 i j)).2)) = X.2 := by
          ext i j
          set q := (zmodFiberEquiv p k).symm (X.2 i j)
          have hzq : X.2 i j = zmodFiberEquiv p k q :=
            ((zmodFiberEquiv p k).apply_symm_apply (X.2 i j)).symm
          have hq1 : φ_k (X.2 i j) = q.1 := by
            rw [hzq, ← Prod.eta q]
            exact castHom_zmodFiberEquiv p k q.1 q.2
          simp only [liftMat, Matrix.of_apply, Matrix.map_apply, hq1]
          rw [Prod.eta q, ← hzq]
        rw [Finset.mem_biUnion]
        refine ⟨(X.1.map φ_k, X.2.map φ_k), hP_mem, Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hrec1, hrec2, mem_splitBilinearFactorFinset_iff]
        exact hX
      · intro X₁ _ X₂ _ h
        have hP := congrArg Prod.fst h
        have hQ := congrArg Prod.snd h
        have hX1 : X₁.1 = X₂.1 := by
          ext i j
          apply (zmodFiberEquiv p k).symm.injective
          ext
          · have hq1 : ∀ z, ((zmodFiberEquiv p k).symm z).1 = φ_k z := by
              intro z
              set q := (zmodFiberEquiv p k).symm z
              have hzq : z = zmodFiberEquiv p k q := ((zmodFiberEquiv p k).apply_symm_apply z).symm
              rw [hzq, ← Prod.eta q, castHom_zmodFiberEquiv]
            rw [hq1, hq1]
            exact congrFun (congrFun (congrArg Prod.fst hP) i) j
          · exact congrFun (congrFun (congrArg Prod.fst hQ) i) j
        have hX2 : X₁.2 = X₂.2 := by
          ext i j
          apply (zmodFiberEquiv p k).symm.injective
          ext
          · have hq1 : ∀ z, ((zmodFiberEquiv p k).symm z).1 = φ_k z := by
              intro z
              set q := (zmodFiberEquiv p k).symm z
              have hzq : z = zmodFiberEquiv p k q := ((zmodFiberEquiv p k).apply_symm_apply z).symm
              rw [hzq, ← Prod.eta q, castHom_zmodFiberEquiv]
            rw [hq1, hq1]
            exact congrFun (congrFun (congrArg Prod.snd hP) i) j
          · exact congrFun (congrFun (congrArg Prod.snd hQ) i) j
        exact Prod.ext hX1 hX2
      · intro PQ hPQ
        rw [Finset.mem_biUnion] at hPQ
        rcases hPQ with ⟨P, _, himg⟩
        rw [Finset.mem_image] at himg
        rcases himg with ⟨Q, hQ, rfl⟩
        rw [Finset.mem_filter] at hQ
        refine ⟨(liftMat P.1 Q.1, liftMat P.2 Q.2), hQ.2, ?_⟩
        have hp1 : (liftMat P.1 Q.1).map φ_k = P.1 := by
          ext i j
          exact castHom_zmodFiberEquiv p k (P.1 i j) (Q.1 i j)
        have hp2 : (liftMat P.2 Q.2).map φ_k = P.2 := by
          ext i j
          exact castHom_zmodFiberEquiv p k (P.2 i j) (Q.2 i j)
        have hq1 : Matrix.of (fun i j => ((zmodFiberEquiv p k).symm (liftMat P.1 Q.1 i j)).2) =
            Q.1 := by
          ext i j
          simp [liftMat]
        have hq2 : Matrix.of (fun i j => ((zmodFiberEquiv p k).symm (liftMat P.2 Q.2 i j)).2) =
            Q.2 := by
          ext i j
          simp [liftMat]
        rw [hp1, hp2, Prod.eta P, hq1, hq2, Prod.eta Q]
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun P _ => ?_)
      exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    · intro P₁ _ P₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  rw [htotal, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Split Density Tower Stabilization**: For prime `p`, `m ≤ n`, `k ≥ 1`, and integral `S₀, T₀`
with `T₀ mod p` invertible, `splitLocalDensity p n m k S₀ T₀ = splitLocalDensity p n m 1 S₀ T₀`. -/
theorem splitLocalDensity_eq_level_one {p n m k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hmn : m ≤ n)
    (S₀ : Matrix (Fin n) (Fin n) ℤ) (T₀ : Matrix (Fin m) (Fin m) ℤ)
    (hT_unit : IsUnit (T₀.map (Int.castRingHom (ZMod p)))) :
    splitLocalDensity p n m k S₀ T₀ = splitLocalDensity p n m 1 S₀ T₀ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih, splitLocalDensity_def p n m (j + 1), splitLocalDensity_def p n m j]
    let hdvd_j : p ^ j ∣ p ^ (j + 1) := pow_dvd_pow p (Nat.le_succ j)
    let hdvd_p : p ∣ p ^ (j + 1) := dvd_pow_self p (by omega)
    have hmapS : (S₀.map (Int.castRingHom (ZMod (p ^ (j + 1))))).map
        (ZMod.castHom hdvd_j (ZMod (p ^ j))) =
        S₀.map (Int.castRingHom (ZMod (p ^ j))) := by
      ext a b
      simp
    have hmapT : (T₀.map (Int.castRingHom (ZMod (p ^ (j + 1))))).map
        (ZMod.castHom hdvd_j (ZMod (p ^ j))) =
        T₀.map (Int.castRingHom (ZMod (p ^ j))) := by
      ext a b
      simp
    have hmapTp : (T₀.map (Int.castRingHom (ZMod (p ^ (j + 1))))).map
        (ZMod.castHom hdvd_p (ZMod p)) =
        T₀.map (Int.castRingHom (ZMod p)) := by
      ext a b
      simp
    have hT_next_unit : IsUnit ((T₀.map (Int.castRingHom (ZMod (p ^ (j + 1))))).map
        (ZMod.castHom hdvd_p (ZMod p))) := by
      rwa [hmapTp]
    have hstep := splitBilinearFactorCount_hensel_step hj hmn
      (S₀.map (Int.castRingHom (ZMod (p ^ (j + 1)))))
      (T₀.map (Int.castRingHom (ZMod (p ^ (j + 1))))) hT_next_unit
    dsimp only at hstep
    rw [hmapS, hmapT] at hstep
    rw [hstep, Nat.cast_mul, Nat.cast_pow]
    have hexp : (j + 1) * m * (2 * n - m) =
        m * (2 * n - m) + j * m * (2 * n - m) := by ring
    rw [hexp, pow_add, mul_div_mul_left _ _ (ne_of_gt (pow_pos hp_pos _))]

/-! ### 3. Sharpness Counterexamples: Singular Non-Stabilization Across All Primes -/

/-- **Singular Sharpness Counts**: For every prime `p`, at `n = m = 1`, `B_p(I_1, 0) = 2 p - 1`
whereas `B_{p^2}(I_1, 0) = 3 p^2 - 2 p`. -/
theorem singular_zero_target_counts (p : ℕ) [Fact p.Prime] :
    splitBilinearFactorCount (1 : Matrix (Fin 1) (Fin 1) (ZMod p))
        (0 : Matrix (Fin 1) (Fin 1) (ZMod p)) = 2 * p - 1 ∧
      splitBilinearFactorCount (1 : Matrix (Fin 1) (Fin 1) (ZMod (p ^ 2)))
        (0 : Matrix (Fin 1) (Fin 1) (ZMod (p ^ 2))) = 3 * p ^ 2 - 2 * p := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1x1 : ∀ (N : ℕ) [NeZero N],
      splitBilinearFactorCount (1 : Matrix (Fin 1) (Fin 1) (ZMod N))
        (0 : Matrix (Fin 1) (Fin 1) (ZMod N)) =
        ((Finset.univ : Finset (ZMod N × ZMod N)).filter (fun q => q.2 * q.1 = 0)).card := by
    intro N _
    rw [splitBilinearFactorCount_def]
    refine Finset.card_bij (fun P _ => (P.1 0 0, P.2 0 0)) ?_ ?_ ?_
    · intro P hP
      rw [mem_splitBilinearFactorFinset_iff] at hP
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hent := congrFun (congrFun hP 0) 0
      simpa [Matrix.mul_apply] using hent
    · intro P₁ _ P₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      ext i j
      · fin_cases i
        fin_cases j
        exact h1
      · fin_cases i
        fin_cases j
        exact h2
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨(Matrix.of (fun _ _ => q.1), Matrix.of (fun _ _ => q.2)), ?_, rfl⟩
      rw [mem_splitBilinearFactorFinset_iff]
      ext i j
      fin_cases i
      fin_cases j
      simpa [Matrix.mul_apply] using hq.2
  constructor
  · rw [h1x1 p]
    have hpart : ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun q => q.2 * q.1 = 0)).card =
        ∑ x : ZMod p, ((Finset.univ : Finset (ZMod p)).filter (fun y => y * x = 0)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_product']
      refine Finset.sum_bij (fun q _ => q) (fun _ _ => Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun _ _ _ _ h => h)
        (fun q _ => ⟨q, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hpart]
    have hinner : ∀ x : ZMod p,
        ((Finset.univ : Finset (ZMod p)).filter (fun y => y * x = 0)).card =
          if x = 0 then p else 1 := by
      intro x
      by_cases hx : x = 0
      · subst hx
        simp [ZMod.card]
      · have hfilt : ((Finset.univ : Finset (ZMod p)).filter (fun y => y * x = 0)) = {0} := by
          ext y
          simp [mul_eq_zero, hx]
        rw [hfilt, Finset.card_singleton, ite_eq_right_iff.mpr (fun h => (hx h).elim)]
    simp_rw [hinner]
    rw [Finset.sum_ite]
    have h0 : (Finset.univ.filter (fun x : ZMod p => x = 0)) = {0} := by
      ext x
      simp
    have hne0 : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
      have herase : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)) =
          Finset.univ.erase 0 := by
        ext x
        simp
      rw [herase, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    rw [h0, Finset.sum_singleton, Finset.sum_const, hne0, smul_eq_mul, mul_one]
    omega
  · rw [h1x1 (p ^ 2)]
    let c : ZMod p ≃ ZMod (p ^ 1) :=
      { toFun := fun x => (x.val : ZMod (p ^ 1))
        invFun := fun y => (y.val : ZMod p)
        left_inv := fun x => by
          have hx : x.val < p ^ 1 := by
            rw [pow_one]
            exact ZMod.val_lt x
          dsimp only
          rw [ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
        right_inv := fun y => by
          have hy : y.val < p := lt_of_lt_of_eq (ZMod.val_lt y) (pow_one p)
          dsimp only
          rw [ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val] }
    have hc_val : ∀ x : ZMod p, (c x).val = x.val := by
      intro x
      have hx : x.val < p ^ 1 := by
        rw [pow_one]
        exact ZMod.val_lt x
      exact ZMod.val_natCast_of_lt hx
    let e : ZMod p × ZMod p ≃ ZMod (p ^ 2) :=
      (c.prodCongr (Equiv.refl (ZMod p))).trans (zmodFiberEquiv p 1)
    have hmul_zero_iff : ∀ q₁ q₂ : ZMod p × ZMod p,
        e q₂ * e q₁ = 0 ↔
          if q₁.1 = 0 then (if q₁.2 = 0 then True else q₂.1 = 0)
          else (q₂.1 = 0 ∧ q₂.2 = 0) := by
      intro q₁ q₂
      have he1 : e q₁ = (q₁.1.val : ZMod (p ^ 2)) + zmodKernelEmbed p 1 q₁.2 := by
        change zmodFiberEquiv p 1 (c q₁.1, q₁.2) = _
        rw [zmodFiberEquiv_eq_add_kernel p 1 (c q₁.1) q₁.2, hc_val]
      have he2 : e q₂ = (q₂.1.val : ZMod (p ^ 2)) + zmodKernelEmbed p 1 q₂.2 := by
        change zmodFiberEquiv p 1 (c q₂.1, q₂.2) = _
        rw [zmodFiberEquiv_eq_add_kernel p 1 (c q₂.1) q₂.2, hc_val]
      let hdvd : p ∣ p ^ 2 := dvd_pow_self p (by decide)
      let φ := ZMod.castHom hdvd (ZMod p)
      have hφ_e : ∀ q : ZMod p × ZMod p, φ (e q) = q.1 := by
        intro q
        change φ (zmodFiberEquiv p 1 (c q.1, q.2)) = q.1
        rw [zmodFiberEquiv_eq_add_kernel p 1 (c q.1) q.2, hc_val, zmodKernelEmbed_def,
          pow_one, map_add, map_natCast, map_natCast, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
      have hprod_expand : e q₂ * e q₁ =
          ((q₂.1.val * q₁.1.val : ℕ) : ZMod (p ^ 2)) +
            zmodKernelEmbed p 1 (q₂.1 * q₁.2 + q₂.2 * q₁.1) := by
        rw [he2, he1]
        have hk1 : (q₂.1.val : ZMod (p ^ 2)) * zmodKernelEmbed p 1 q₁.2 =
            zmodKernelEmbed p 1 (q₂.1 * q₁.2) := by
          rw [zmodKernelEmbed_mul_left p (le_refl 1)]
          simp
        have hk2 : zmodKernelEmbed p 1 q₂.2 * (q₁.1.val : ZMod (p ^ 2)) =
            zmodKernelEmbed p 1 (q₂.2 * q₁.1) := by
          rw [zmodKernelEmbed_mul_right p (le_refl 1)]
          simp
        have hk3 : zmodKernelEmbed p 1 q₂.2 * zmodKernelEmbed p 1 q₁.2 = 0 :=
          zmodKernelEmbed_mul_kernel (le_refl 1) q₂.2 q₁.2
        calc
          ((q₂.1.val : ZMod (p ^ 2)) + zmodKernelEmbed p 1 q₂.2) *
              ((q₁.1.val : ZMod (p ^ 2)) + zmodKernelEmbed p 1 q₁.2)
              = (q₂.1.val : ZMod (p ^ 2)) * (q₁.1.val : ZMod (p ^ 2)) +
                  ((q₂.1.val : ZMod (p ^ 2)) * zmodKernelEmbed p 1 q₁.2 +
                    zmodKernelEmbed p 1 q₂.2 * (q₁.1.val : ZMod (p ^ 2))) +
                  zmodKernelEmbed p 1 q₂.2 * zmodKernelEmbed p 1 q₁.2 := by ring
          _ = ((q₂.1.val * q₁.1.val : ℕ) : ZMod (p ^ 2)) +
                zmodKernelEmbed p 1 (q₂.1 * q₁.2 + q₂.2 * q₁.1) := by
                rw [hk1, hk2, hk3, add_zero, ← zmodKernelEmbed_add, Nat.cast_mul]
      by_cases hq11 : q₁.1 = 0
      · simp only [hq11, ite_true]
        by_cases hq12 : q₁.2 = 0
        · simp only [hq12, ite_true, iff_true]
          rw [hprod_expand, hq11, hq12]
          simp [zmodKernelEmbed_zero]
        · simp only [hq12, ite_false]
          rw [hprod_expand, hq11]
          simp only [ZMod.val_zero, mul_zero, Nat.cast_zero, zero_add, add_zero]
          rw [← zmodKernelEmbed_zero p 1, (zmodKernelEmbed_injective p 1).eq_iff,
            mul_eq_zero]
          exact ⟨fun h => h.resolve_right hq12, fun h => Or.inl h⟩
      · simp only [hq11, ite_false]
        constructor
        · intro hz
          have hmod_p : φ (e q₂ * e q₁) = 0 := by rw [hz, map_zero]
          rw [map_mul, hφ_e, hφ_e, mul_eq_zero] at hmod_p
          have hq21 : q₂.1 = 0 := hmod_p.resolve_right hq11
          refine ⟨hq21, ?_⟩
          rw [hprod_expand, hq21] at hz
          simp only [ZMod.val_zero, zero_mul, Nat.cast_zero, zero_add] at hz
          rw [← zmodKernelEmbed_zero p 1] at hz
          have hinj := zmodKernelEmbed_injective p 1 hz
          exact (mul_eq_zero.mp hinj).resolve_right hq11
        · rintro ⟨hq21, hq22⟩
          rw [hprod_expand, hq21, hq22]
          simp [zmodKernelEmbed_zero]
    have hbij_e : ((Finset.univ : Finset (ZMod (p ^ 2) × ZMod (p ^ 2))).filter
          (fun q => q.2 * q.1 = 0)).card =
        ∑ q₁ : ZMod p × ZMod p,
          ((Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun q₂ => e q₂ * e q₁ = 0)).card := by
      have h1 : ((Finset.univ : Finset (ZMod (p ^ 2) × ZMod (p ^ 2))).filter
            (fun q => q.2 * q.1 = 0)).card =
          ((Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
            (fun qq => e qq.2 * e qq.1 = 0)).card := by
        symm
        refine Finset.card_bij (fun qq _ => (e qq.1, e qq.2)) ?_ ?_ ?_
        · intro qq hqq
          rw [Finset.mem_filter] at hqq ⊢
          exact ⟨Finset.mem_univ _, hqq.2⟩
        · intro qq₁ _ qq₂ _ h
          exact Prod.ext (e.injective (congrArg Prod.fst h))
            (e.injective (congrArg Prod.snd h))
        · intro q hq
          rw [Finset.mem_filter] at hq
          refine ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
          rw [Finset.mem_filter]
          simpa using hq.2
      rw [h1]
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_product']
      refine Finset.sum_bij (fun qq _ => qq) (fun _ _ => Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun _ _ _ _ h => h)
        (fun qq _ => ⟨qq, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hbij_e]
    have hinner : ∀ q₁ : ZMod p × ZMod p,
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun q₂ => e q₂ * e q₁ = 0)).card =
          if q₁.1 = 0 then (if q₁.2 = 0 then p ^ 2 else p) else 1 := by
      intro q₁
      simp_rw [hmul_zero_iff]
      by_cases hq11 : q₁.1 = 0
      · simp only [hq11, ite_true]
        by_cases hq12 : q₁.2 = 0
        · simp [hq12, Fintype.card_prod, ZMod.card, sq]
        · simp only [hq12, ite_false]
          have hcard_z : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
              (fun q₂ => q₂.1 = 0)).card = (Finset.univ : Finset (ZMod p)).card := by
            refine Finset.card_bij (fun (q₂ : ZMod p × ZMod p) _ => q₂.2)
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro a ha b hb h
              rw [Finset.mem_filter] at ha hb
              exact Prod.ext (ha.2.trans hb.2.symm) h
            · intro b _
              exact ⟨(0, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          rw [hcard_z, Finset.card_univ, ZMod.card]
      · simp only [hq11, ite_false]
        have hsing : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun q₂ => q₂.1 = 0 ∧ q₂.2 = 0)) = {(0, 0)} := by
          ext q₂
          simp [Prod.ext_iff]
        rw [hsing, Finset.card_singleton]
    have hcard_p : (Finset.univ : Finset (ZMod p)).card = p := by simp [ZMod.card]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    have hsum1 : ∀ a : ZMod p,
        (∑ b : ZMod p, if a = 0 then (if b = 0 then p ^ 2 else p) else 1) =
          if a = 0 then (p ^ 2 + (p - 1) * p) else p := by
      intro a
      by_cases ha : a = 0
      · subst ha
        simp only [ite_true]
        rw [Finset.sum_ite]
        have hs0 : (Finset.univ.filter (fun b : ZMod p => b = 0)) = {0} := by
          ext b
          simp
        have hsne : (Finset.univ.filter (fun b : ZMod p => ¬ b = 0)).card = p - 1 := by
          have herase : (Finset.univ.filter (fun b : ZMod p => ¬ b = 0)) =
              Finset.univ.erase 0 := by
            ext b
            simp
          rw [herase, Finset.card_erase_of_mem (Finset.mem_univ 0), hcard_p]
        rw [hs0, Finset.sum_singleton, Finset.sum_const, hsne, smul_eq_mul]
      · simp [ha, ZMod.card]
    simp_rw [hsum1]
    rw [Finset.sum_ite]
    have hs0 : (Finset.univ.filter (fun a : ZMod p => a = 0)) = {0} := by
      ext a
      simp
    have hsne : (Finset.univ.filter (fun a : ZMod p => ¬ a = 0)).card = p - 1 := by
      have herase : (Finset.univ.filter (fun a : ZMod p => ¬ a = 0)) =
          Finset.univ.erase 0 := by
        ext a
        simp
      rw [herase, Finset.card_erase_of_mem (Finset.mem_univ 0), hcard_p]
    rw [hs0, Finset.sum_singleton, Finset.sum_const, hsne, smul_eq_mul]
    have h1p : 1 ≤ p := by omega
    have h2p : 2 * p ≤ 3 * p ^ 2 := by nlinarith
    zify [h1p, h2p]
    ring

/-- **Singular Density Non-Stabilization**: For every prime `p`, at `n = m = 1`,
`splitLocalDensity p 1 1 2 1 0 - splitLocalDensity p 1 1 1 1 0 = (p - 1) / p > 0`, so
`k = 1 → 2` stabilization fails whenever `T = 0`. -/
theorem singular_zero_target_density_ne (p : ℕ) [Fact p.Prime] :
    splitLocalDensity p 1 1 2 1 0 - splitLocalDensity p 1 1 1 1 0 =
        ((p : ℚ) - 1) / (p : ℚ) ∧
      0 < splitLocalDensity p 1 1 2 1 0 - splitLocalDensity p 1 1 1 1 0 ∧
      splitLocalDensity p 1 1 1 1 0 ≠ splitLocalDensity p 1 1 2 1 0 := by
  rcases singular_zero_target_counts p with ⟨hc1, hc2⟩
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge2
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have h1 : splitLocalDensity p 1 1 1 1 0 = (2 * (p : ℚ) - 1) / (p : ℚ) := by
    rw [splitLocalDensity_def]
    have hm1 : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom (ZMod (p ^ 1))) =
        (1 : Matrix (Fin 1) (Fin 1) (ZMod (p ^ 1))) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    have hm0 : (0 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom (ZMod (p ^ 1))) = 0 := by
      ext
      simp
    rw [hm1, hm0]
    have hcnt_eq : ∀ (N : ℕ) [NeZero N], N = p →
        splitBilinearFactorCount (1 : Matrix (Fin 1) (Fin 1) (ZMod N))
          (0 : Matrix (Fin 1) (Fin 1) (ZMod N)) = 2 * p - 1 := by
      intro N _ hN
      subst hN
      exact hc1
    rw [hcnt_eq (p ^ 1) (pow_one p), Nat.cast_sub (by omega)]
    push_cast
    norm_num
  have h2 : splitLocalDensity p 1 1 2 1 0 =
      (3 * (p : ℚ) ^ 2 - 2 * (p : ℚ)) / (p : ℚ) ^ 2 := by
    rw [splitLocalDensity_def]
    have hm1 : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom (ZMod (p ^ 2))) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    have hm0 : (0 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom (ZMod (p ^ 2))) = 0 := by
      ext
      simp
    have hle_cnt : 2 * p ≤ 3 * p ^ 2 := by nlinarith
    rw [hm1, hm0, hc2, Nat.cast_sub hle_cnt]
    push_cast
    norm_num
  have hdiff : splitLocalDensity p 1 1 2 1 0 - splitLocalDensity p 1 1 1 1 0 =
      ((p : ℚ) - 1) / (p : ℚ) := by
    rw [h1, h2]
    field_simp
    ring
  have hpos : 0 < ((p : ℚ) - 1) / (p : ℚ) :=
    div_pos (by linarith) (by linarith)
  refine ⟨hdiff, by linarith, ?_⟩
  intro heq
  linarith

end UnitaryShimura.HenselHermitianDensity

