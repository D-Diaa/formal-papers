module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianDensity.QuadraticHenselLift
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Gauss--Whittaker Character Sums and Local Whittaker--Weil Density Matching

Formalizes finite-ring additive character orthogonality on Hermitian matrices and proves the
Gauss--Whittaker orbital identity matching truncated local Whittaker--Weil singular integrals with
normalized local representation densities across split and unramified quadratic places, following
Shimura (1997, Section 19.5-19.7) and Kudla and Rallis (1988, Section 2-3).

All results are proved under standard Lean axioms.

## Main declarations

- `UnitaryShimura.HenselHermitianDensity.splitGaussWhittakerSum`
- `UnitaryShimura.HenselHermitianDensity.splitWhittakerIntegral`
- `UnitaryShimura.HenselHermitianDensity.sum_matrix_stdAddChar_trace`
- `UnitaryShimura.HenselHermitianDensity.splitGaussWhittakerSum_eq_count`
- `UnitaryShimura.HenselHermitianDensity.splitWhittakerIntegral_eq_density`
- `UnitaryShimura.HenselHermitianDensity.splitWhittakerIntegral_stabilizes`
- `UnitaryShimura.HenselHermitianDensity.quadMatrixPairing`
- `UnitaryShimura.HenselHermitianDensity.quadGaussWhittakerSum`
- `UnitaryShimura.HenselHermitianDensity.quadWhittakerIntegral`
- `UnitaryShimura.HenselHermitianDensity.sum_hermitian_stdAddChar_pairing`
- `UnitaryShimura.HenselHermitianDensity.quadGaussWhittakerSum_eq_count`
- `UnitaryShimura.HenselHermitianDensity.quadWhittakerIntegral_eq_density`
- `UnitaryShimura.HenselHermitianDensity.quadWhittakerIntegral_stabilizes`
- `UnitaryShimura.HenselHermitianDensity.ramified_trace_pairing_degenerate`

## Source correspondence

- G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS, Section 19.5-19.7 (`\label{sec:hhd-gauss-whittaker-sum}`).
- S. S. Kudla and S. Rallis (1988), *On the Weil-Siegel formula*, *J. Reine Angew. Math.* 387,
  1-68, Section 2-3.
-/

@[expose] public section
noncomputable section

namespace UnitaryShimura.HenselHermitianDensity

open Matrix

/-! ### 1. Split-Place Gauss--Whittaker Orbital Sums and Whittaker--Weil Matching -/

/-- Split Gauss--Whittaker orbital character sum over `Y₀ ∈ M_m(ZMod N)` and
`(P₁, P₂) ∈ M_{n, m}(ZMod N)²`. -/
def splitGaussWhittakerSum {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N))
    (T₀ : Matrix (Fin m) (Fin m) (ZMod N)) : ℂ :=
  ∑ Y₀ : Matrix (Fin m) (Fin m) (ZMod N),
    ∑ P : Matrix (Fin n) (Fin m) (ZMod N) × Matrix (Fin n) (Fin m) (ZMod N),
      ZMod.stdAddChar (Matrix.trace (Y₀.transpose * (P.2.transpose * S₀ * P.1 - T₀)))

theorem splitGaussWhittakerSum_def {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N))
    (T₀ : Matrix (Fin m) (Fin m) (ZMod N)) :
    splitGaussWhittakerSum S₀ T₀ =
      ∑ Y₀ : Matrix (Fin m) (Fin m) (ZMod N),
        ∑ P : Matrix (Fin n) (Fin m) (ZMod N) × Matrix (Fin n) (Fin m) (ZMod N),
          ZMod.stdAddChar (Matrix.trace (Y₀.transpose * (P.2.transpose * S₀ * P.1 - T₀))) :=
  rfl

/-- Truncated level-`k` split Whittaker--Weil singular integral
`W_{p, k}^{sp}(S₀, T₀) = GW_{p^k}^{sp}(S₀, T₀) / (p^k)^{2 n m}`. -/
def splitWhittakerIntegral (p n m k : ℕ) [NeZero (p ^ k)]
    (S₀ : Matrix (Fin n) (Fin n) ℤ) (T₀ : Matrix (Fin m) (Fin m) ℤ) : ℂ :=
  splitGaussWhittakerSum
      (S₀.map (Int.castRingHom (ZMod (p ^ k))))
      (T₀.map (Int.castRingHom (ZMod (p ^ k)))) /
    (((p ^ k : ℕ) : ℂ) ^ (2 * n * m))

theorem splitWhittakerIntegral_def (p n m k : ℕ) [NeZero (p ^ k)]
    (S₀ : Matrix (Fin n) (Fin n) ℤ) (T₀ : Matrix (Fin m) (Fin m) ℤ) :
    splitWhittakerIntegral p n m k S₀ T₀ =
      splitGaussWhittakerSum
          (S₀.map (Int.castRingHom (ZMod (p ^ k))))
          (T₀.map (Int.castRingHom (ZMod (p ^ k)))) /
        (((p ^ k : ℕ) : ℂ) ^ (2 * n * m)) :=
  rfl

/-- At `N = 1`, `splitGaussWhittakerSum` evaluates to `1` (producer #1). -/
@[scoped simp]
theorem splitGaussWhittakerSum_mod_one {n m : ℕ}
    (S₀ : Matrix (Fin n) (Fin n) (ZMod 1))
    (T₀ : Matrix (Fin m) (Fin m) (ZMod 1)) :
    splitGaussWhittakerSum S₀ T₀ = 1 := by
  have hsub : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  have hm_univ : (Finset.univ : Finset (Matrix (Fin m) (Fin m) (ZMod 1))) = {0} := by
    ext M
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Matrix.ext fun i j => Subsingleton.elim _ _
  have hnm_univ : (Finset.univ :
      Finset (Matrix (Fin n) (Fin m) (ZMod 1) × Matrix (Fin n) (Fin m) (ZMod 1))) =
      {(0, 0)} := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Prod.ext (Matrix.ext fun i j => Subsingleton.elim _ _)
      (Matrix.ext fun i j => Subsingleton.elim _ _)
  rw [splitGaussWhittakerSum_def, hm_univ, Finset.sum_singleton]
  change (∑ P ∈ Finset.univ, _) = 1
  rw [hnm_univ, Finset.sum_singleton,
    Subsingleton.elim (Matrix.trace _) (0 : ZMod 1), AddChar.map_zero_eq_one]

/-- Zero-dimension producer `splitGaussWhittakerSum` at `n = m = 0` (producer #2). -/
@[scoped simp]
theorem splitGaussWhittakerSum_zero_dim (N : ℕ) [NeZero N]
    (S₀ : Matrix (Fin 0) (Fin 0) (ZMod N))
    (T₀ : Matrix (Fin 0) (Fin 0) (ZMod N)) :
    splitGaussWhittakerSum S₀ T₀ = 1 := by
  have hm_univ : (Finset.univ : Finset (Matrix (Fin 0) (Fin 0) (ZMod N))) = {0} := by
    ext M
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Matrix.ext fun i _ => Fin.elim0 i
  have hnm_univ : (Finset.univ :
      Finset (Matrix (Fin 0) (Fin 0) (ZMod N) × Matrix (Fin 0) (Fin 0) (ZMod N))) =
      {(0, 0)} := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Prod.ext (Matrix.ext fun i _ => Fin.elim0 i)
      (Matrix.ext fun i _ => Fin.elim0 i)
  rw [splitGaussWhittakerSum_def, hm_univ, Finset.sum_singleton]
  change (∑ P ∈ Finset.univ, _) = 1
  rw [hnm_univ, Finset.sum_singleton]
  simp

/-- At `p = 1`, `splitWhittakerIntegral` evaluates to `1` (producer #1). -/
@[scoped simp]
theorem splitWhittakerIntegral_one_base (n m k : ℕ)
    (S₀ : Matrix (Fin n) (Fin n) ℤ) (T₀ : Matrix (Fin m) (Fin m) ℤ) :
    splitWhittakerIntegral 1 n m k S₀ T₀ = 1 := by
  rw [splitWhittakerIntegral_def]
  have hgw : ∀ (M : ℕ) [NeZero M], M = 1 →
      splitGaussWhittakerSum
        (S₀.map (Int.castRingHom (ZMod M)))
        (T₀.map (Int.castRingHom (ZMod M))) = 1 := by
    intro M _ hM
    subst hM
    exact splitGaussWhittakerSum_mod_one _ _
  rw [hgw (1 ^ k) (one_pow k)]
  simp

/-- Zero-dimension producer `splitWhittakerIntegral` at `n = m = 0` (producer #2). -/
@[scoped simp]
theorem splitWhittakerIntegral_zero_dim (p k : ℕ) [NeZero (p ^ k)]
    (S₀ : Matrix (Fin 0) (Fin 0) ℤ) (T₀ : Matrix (Fin 0) (Fin 0) ℤ) :
    splitWhittakerIntegral p 0 0 k S₀ T₀ = 1 := by
  rw [splitWhittakerIntegral_def]
  simp

/-- Character orthogonality on `M_m(ZMod N)`:
`∑_{Y₀} ψ_N(Tr(Y₀ᵀ E₀)) = N^{m^2}` if `E₀ = 0`, and `0` otherwise. -/
theorem sum_matrix_stdAddChar_trace {N m : ℕ} [NeZero N]
    (E₀ : Matrix (Fin m) (Fin m) (ZMod N)) :
    (∑ Y₀ : Matrix (Fin m) (Fin m) (ZMod N),
        ZMod.stdAddChar (Matrix.trace (Y₀.transpose * E₀))) =
      if E₀ = 0 then ((N : ℂ) ^ (m * m)) else 0 := by
  have hcard : Fintype.card (Matrix (Fin m) (Fin m) (ZMod N)) = N ^ (m * m) := by
    change Fintype.card (Fin m → Fin m → ZMod N) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, ← pow_mul]
  by_cases hE : E₀ = 0
  · subst hE
    simp [hcard]
  · simp only [hE, ite_false]
    have hex : ∃ i j : Fin m, E₀ i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hE (Matrix.ext hall)
    rcases hex with ⟨i₀, j₀, hij_ne⟩
    let Y_shift : Matrix (Fin m) (Fin m) (ZMod N) :=
      Matrix.of (fun r s => if r = i₀ ∧ s = j₀ then 1 else 0)
    have htr_shift : Matrix.trace (Y_shift.transpose * E₀) = E₀ i₀ j₀ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Y_shift, Matrix.of_apply]
      rw [Fintype.sum_eq_single j₀]
      · rw [Fintype.sum_eq_single i₀]
        · simp
        · intro r hr
          simp [hr]
      · intro s hs
        refine Finset.sum_eq_zero (fun r _ => ?_)
        simp [hs]
    have hchar_ne : ZMod.stdAddChar (Matrix.trace (Y_shift.transpose * E₀)) ≠ 1 := by
      rw [htr_shift]
      intro h1
      rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at h1
      exact hij_ne (ZMod.injective_stdAddChar h1)
    set S := ∑ Y₀ : Matrix (Fin m) (Fin m) (ZMod N),
      ZMod.stdAddChar (Matrix.trace (Y₀.transpose * E₀))
    have hbij : S = ZMod.stdAddChar (Matrix.trace (Y_shift.transpose * E₀)) * S := by
      have hshift : S = ∑ Y₀ : Matrix (Fin m) (Fin m) (ZMod N),
          ZMod.stdAddChar (Matrix.trace ((Y₀ + Y_shift).transpose * E₀)) := by
        symm
        refine Finset.sum_bij (fun Y₀ _ => Y₀ + Y_shift)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun Z _ => ⟨Z - Y_shift, Finset.mem_univ _, sub_add_cancel Z Y_shift⟩)
          (fun _ _ => rfl)
      conv_lhs => rw [hshift]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Y₀ _ => ?_)
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add,
        AddChar.map_add_eq_mul, mul_comm]
    have hzero : (1 - ZMod.stdAddChar (Matrix.trace (Y_shift.transpose * E₀))) * S = 0 := by
      calc
        (1 - ZMod.stdAddChar (Matrix.trace (Y_shift.transpose * E₀))) * S
            = S - ZMod.stdAddChar (Matrix.trace (Y_shift.transpose * E₀)) * S := by ring
        _ = 0 := sub_eq_zero.mpr hbij
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hchar_ne.symm)

/-- **Split Gauss--Whittaker Orbital Identity**:
`splitGaussWhittakerSum S₀ T₀ = N^{m^2} * splitBilinearFactorCount S₀ T₀`. -/
theorem splitGaussWhittakerSum_eq_count {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N))
    (T₀ : Matrix (Fin m) (Fin m) (ZMod N)) :
    splitGaussWhittakerSum S₀ T₀ =
      ((N : ℂ) ^ (m * m)) * (splitBilinearFactorCount S₀ T₀ : ℂ) := by
  rw [splitGaussWhittakerSum_def, Finset.sum_comm]
  simp_rw [sum_matrix_stdAddChar_trace, sub_eq_zero]
  rw [← Finset.sum_filter, ← splitBilinearFactorFinset_def, Finset.sum_const,
    nsmul_eq_mul, mul_comm, splitBilinearFactorCount_def]

/-- **Split Whittaker--Weil Density Matching**:
For all `p ≥ 1`, `k ≥ 1`, and `m ≤ 2 n`,
`splitWhittakerIntegral p n m k S₀ T₀ = (splitLocalDensity p n m k S₀ T₀ : ℂ)`. -/
theorem splitWhittakerIntegral_eq_density {p n m k : ℕ} [NeZero (p ^ k)]
    (hp : 0 < p) (hm : m ≤ 2 * n)
    (S₀ : Matrix (Fin n) (Fin n) ℤ) (T₀ : Matrix (Fin m) (Fin m) ℤ) :
    splitWhittakerIntegral p n m k S₀ T₀ =
      (splitLocalDensity p n m k S₀ T₀ : ℂ) := by
  rw [splitWhittakerIntegral_def, splitGaussWhittakerSum_eq_count, splitLocalDensity_def]
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have hexp : 2 * n * m = m * m + m * (2 * n - m) := by
    have hmul : m * (2 * n - m) = 2 * n * m - m * m := by
      rw [Nat.mul_sub_left_distrib]
      ring_nf
    have hle : m * m ≤ 2 * n * m := by
      calc
        m * m ≤ (2 * n) * m := Nat.mul_le_mul_right m hm
        _ = 2 * n * m := rfl
    omega
  push_cast
  rw [hexp, pow_add, ← pow_mul, ← pow_mul]
  have h2 : k * (m * (2 * n - m)) = k * m * (2 * n - m) := by ring
  have h3 : (p : ℂ) ^ (k * (m * m)) = ((p : ℂ) ^ k) ^ (m * m) := by
    rw [← pow_mul]
  rw [h2, h3]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ hp_c))

/-- **Stabilization of the Split Whittaker--Weil Integral**:
When `p` is prime, `m ≤ n`, `k ≥ 1`, and `T₀ mod p` is invertible, `splitWhittakerIntegral` is
independent of `k` and equals `(splitLocalDensity p n m 1 S₀ T₀ : ℂ)`. -/
theorem splitWhittakerIntegral_stabilizes {p n m k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hmn : m ≤ n)
    (S₀ : Matrix (Fin n) (Fin n) ℤ) (T₀ : Matrix (Fin m) (Fin m) ℤ)
    (hT_unit : IsUnit (T₀.map (Int.castRingHom (ZMod p)))) :
    splitWhittakerIntegral p n m k S₀ T₀ = splitWhittakerIntegral p n m 1 S₀ T₀ ∧
      splitWhittakerIntegral p n m k S₀ T₀ = (splitLocalDensity p n m 1 S₀ T₀ : ℂ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hm2 : m ≤ 2 * n := by omega
  have h_eq_k := splitWhittakerIntegral_eq_density hp hm2 (k := k) S₀ T₀
  have h_eq_1 := splitWhittakerIntegral_eq_density hp hm2 (k := 1) S₀ T₀
  have hstab := splitLocalDensity_eq_level_one hk hmn S₀ T₀ hT_unit
  rw [h_eq_k, h_eq_1, hstab]
  exact ⟨rfl, rfl⟩

/-! ### 2. Unramified Quadratic Gauss--Whittaker Sums and Ramified Sharpness -/

/-- `ZMod N`-valued Hermitian matrix trace pairing `⟨Y, E⟩_{t, ν} = quadTrace(Tr(Y * E))`. -/
def quadMatrixPairing {t ν : ℤ} {N m : ℕ}
    (Y E : Matrix (Fin m) (Fin m) (QuadQuotient t ν N)) : ZMod N :=
  quadTrace (Matrix.trace (Y * E))

theorem quadMatrixPairing_def {t ν : ℤ} {N m : ℕ}
    (Y E : Matrix (Fin m) (Fin m) (QuadQuotient t ν N)) :
    quadMatrixPairing Y E = quadTrace (Matrix.trace (Y * E)) :=
  rfl

@[scoped simp]
theorem quadMatrixPairing_zero_left {t ν : ℤ} {N m : ℕ}
    (E : Matrix (Fin m) (Fin m) (QuadQuotient t ν N)) :
    quadMatrixPairing 0 E = 0 := by
  simp [quadMatrixPairing]

@[scoped simp]
theorem quadMatrixPairing_zero_right {t ν : ℤ} {N m : ℕ}
    (Y : Matrix (Fin m) (Fin m) (QuadQuotient t ν N)) :
    quadMatrixPairing Y 0 = 0 := by
  simp [quadMatrixPairing]

theorem quadMatrixPairing_add_left {t ν : ℤ} {N m : ℕ}
    (Y₁ Y₂ E : Matrix (Fin m) (Fin m) (QuadQuotient t ν N)) :
    quadMatrixPairing (Y₁ + Y₂) E = quadMatrixPairing Y₁ E + quadMatrixPairing Y₂ E := by
  simp only [quadMatrixPairing_def, Matrix.add_mul, Matrix.trace_add, quadTrace_def,
    quadQuotient_add_re, quadQuotient_add_im]
  ring

/-- Quadratic Gauss--Whittaker orbital character sum over `Y ∈ Herm_m(QuadQuotient t ν N)`
and `X ∈ M_{n, m}(QuadQuotient t ν N)`. -/
def quadGaussWhittakerSum {t ν : ℤ} {N n m : ℕ} [NeZero N]
    (S : Matrix (Fin n) (Fin n) (QuadQuotient t ν N))
    (T : Matrix (Fin m) (Fin m) (QuadQuotient t ν N)) : ℂ :=
  let hermSet := Finset.univ.filter
    (fun Y : Matrix (Fin m) (Fin m) (QuadQuotient t ν N) =>
      sesquilinearAdjoint (quadConj t ν N) Y = Y)
  ∑ Y ∈ hermSet,
    ∑ X : Matrix (Fin n) (Fin m) (QuadQuotient t ν N),
      ZMod.stdAddChar (quadMatrixPairing Y (sesquilinearGram (quadConj t ν N) S X - T))

theorem quadGaussWhittakerSum_def {t ν : ℤ} {N n m : ℕ} [NeZero N]
    (S : Matrix (Fin n) (Fin n) (QuadQuotient t ν N))
    (T : Matrix (Fin m) (Fin m) (QuadQuotient t ν N)) :
    quadGaussWhittakerSum S T =
      ∑ Y ∈ Finset.univ.filter
          (fun Y : Matrix (Fin m) (Fin m) (QuadQuotient t ν N) =>
            sesquilinearAdjoint (quadConj t ν N) Y = Y),
        ∑ X : Matrix (Fin n) (Fin m) (QuadQuotient t ν N),
          ZMod.stdAddChar
            (quadMatrixPairing Y (sesquilinearGram (quadConj t ν N) S X - T)) :=
  rfl

/-- Truncated level-`k` quadratic Whittaker--Weil singular integral
`W_{p, k}^{t, ν}(S, T) = GW_{p^k}^{t, ν}(ι(S), ι(T)) / (p^k)^{2 n m}`. -/
def quadWhittakerIntegral (t ν : ℤ) (p n m k : ℕ) [NeZero (p ^ k)]
    (S : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin m) (Fin m) ℤ) : ℂ :=
  let φ := (quadScalar t ν (p ^ k)).comp (Int.castRingHom (ZMod (p ^ k)))
  quadGaussWhittakerSum (S.map φ) (T.map φ) / (((p ^ k : ℕ) : ℂ) ^ (2 * n * m))

theorem quadWhittakerIntegral_def (t ν : ℤ) (p n m k : ℕ) [NeZero (p ^ k)]
    (S : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin m) (Fin m) ℤ) :
    quadWhittakerIntegral t ν p n m k S T =
      quadGaussWhittakerSum
          (S.map ((quadScalar t ν (p ^ k)).comp (Int.castRingHom (ZMod (p ^ k)))))
          (T.map ((quadScalar t ν (p ^ k)).comp (Int.castRingHom (ZMod (p ^ k))))) /
        (((p ^ k : ℕ) : ℂ) ^ (2 * n * m)) :=
  rfl

/-- Zero-dimension producer `quadGaussWhittakerSum` at `n = m = 0` (producer #1). -/
@[scoped simp]
theorem quadGaussWhittakerSum_zero_dim (t ν : ℤ) (N : ℕ) [NeZero N]
    (S : Matrix (Fin 0) (Fin 0) (QuadQuotient t ν N))
    (T : Matrix (Fin 0) (Fin 0) (QuadQuotient t ν N)) :
    quadGaussWhittakerSum S T = 1 := by
  rw [quadGaussWhittakerSum_def]
  have huniv : Finset.univ.filter
      (fun Y : Matrix (Fin 0) (Fin 0) (QuadQuotient t ν N) =>
        sesquilinearAdjoint (quadConj t ν N) Y = Y) = {0} := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim Y 0, fun h => by rw [h, sesquilinearAdjoint_zero]⟩
  have hx_univ : (Finset.univ : Finset (Matrix (Fin 0) (Fin 0) (QuadQuotient t ν N))) = {0} := by
    ext X
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Matrix.ext fun i _ => Fin.elim0 i
  rw [huniv, Finset.sum_singleton]
  change (∑ X ∈ Finset.univ, _) = 1
  rw [hx_univ, Finset.sum_singleton]
  simp

/-- Mod-`1` producer `quadGaussWhittakerSum` at `N = 1` (producer #2). -/
@[scoped simp]
theorem quadGaussWhittakerSum_mod_one (t ν : ℤ) {n m : ℕ}
    (S : Matrix (Fin n) (Fin n) (QuadQuotient t ν 1))
    (T : Matrix (Fin m) (Fin m) (QuadQuotient t ν 1)) :
    quadGaussWhittakerSum S T = 1 := by
  have hsub_z : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  have hsub_q : Subsingleton (QuadQuotient t ν 1) :=
    ⟨fun x y => QuadQuotient.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  rw [quadGaussWhittakerSum_def]
  have huniv : Finset.univ.filter
      (fun Y : Matrix (Fin m) (Fin m) (QuadQuotient t ν 1) =>
        sesquilinearAdjoint (quadConj t ν 1) Y = Y) = {0} := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Matrix.ext fun i j => Subsingleton.elim _ _,
      fun h => by rw [h, sesquilinearAdjoint_zero]⟩
  have hx_univ : (Finset.univ : Finset (Matrix (Fin n) (Fin m) (QuadQuotient t ν 1))) = {0} := by
    ext X
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Matrix.ext fun i j => Subsingleton.elim _ _
  rw [huniv, Finset.sum_singleton]
  change (∑ X ∈ Finset.univ, _) = 1
  rw [hx_univ, Finset.sum_singleton]
  simp

/-- Zero-dimension producer `quadWhittakerIntegral` at `n = m = 0` (producer #1). -/
@[scoped simp]
theorem quadWhittakerIntegral_zero_dim (t ν : ℤ) (p k : ℕ) [NeZero (p ^ k)]
    (S : Matrix (Fin 0) (Fin 0) ℤ) (T : Matrix (Fin 0) (Fin 0) ℤ) :
    quadWhittakerIntegral t ν p 0 0 k S T = 1 := by
  rw [quadWhittakerIntegral_def]
  simp

/-- Base-`1` producer `quadWhittakerIntegral` at `p = 1` (producer #2). -/
@[scoped simp]
theorem quadWhittakerIntegral_one_base (t ν : ℤ) (n m k : ℕ)
    (S : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin m) (Fin m) ℤ) :
    quadWhittakerIntegral t ν 1 n m k S T = 1 := by
  rw [quadWhittakerIntegral_def]
  have hgw : ∀ (M : ℕ) [NeZero M], M = 1 →
      quadGaussWhittakerSum
        (S.map ((quadScalar t ν M).comp (Int.castRingHom (ZMod M))))
        (T.map ((quadScalar t ν M).comp (Int.castRingHom (ZMod M)))) = 1 := by
    intro M _ hM
    subst hM
    exact quadGaussWhittakerSum_mod_one t ν _ _
  rw [hgw (1 ^ k) (one_pow k)]
  simp

/-- **Unramified Hermitian Character Orthogonality**:
When `t² - 4 ν` is a unit in `ZMod N` and `2 * u₂ = 1`, for every `σ`-Hermitian `E`,
`∑_{Y ∈ Herm_m} ψ_N(⟨Y, E⟩) = N^{m^2}` if `E = 0`, and `0` otherwise. -/
theorem sum_hermitian_stdAddChar_pairing {t ν : ℤ} {N m : ℕ} [NeZero N]
    {u₂ : ZMod N} (hu₂ : 2 * u₂ = 1)
    (hdisc : IsUnit ((t : ZMod N) ^ 2 - 4 * (ν : ZMod N)))
    {E : Matrix (Fin m) (Fin m) (QuadQuotient t ν N)}
    (hE_herm : IsSigmaHermitian (quadConj t ν N) E) :
    (∑ Y ∈ Finset.univ.filter
        (fun Y : Matrix (Fin m) (Fin m) (QuadQuotient t ν N) =>
          sesquilinearAdjoint (quadConj t ν N) Y = Y),
      ZMod.stdAddChar (quadMatrixPairing Y E)) =
      if E = 0 then ((N : ℂ) ^ (m * m)) else 0 := by
  let hermSet := Finset.univ.filter
    (fun Y : Matrix (Fin m) (Fin m) (QuadQuotient t ν N) =>
      sesquilinearAdjoint (quadConj t ν N) Y = Y)
  by_cases hE0 : E = 0
  · subst hE0
    simp only [quadMatrixPairing_zero_right, AddChar.map_zero_eq_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, ite_true]
    exact_mod_cast (card_hermitian_quadQuotient t ν N m hu₂).1
  · simp only [hE0, ite_false]
    have hex_witness : ∃ Y₀ ∈ hermSet, quadMatrixPairing Y₀ E ≠ 0 := by
      have hex_ent : ∃ i j : Fin m, E i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hE0 (Matrix.ext hall)
      rcases hex_ent with ⟨i₀, j₀, hij_ne⟩
      by_cases hij_eq : i₀ = j₀
      · subst hij_eq
        have hdiag_eq : quadConj t ν N (E i₀ i₀) = E i₀ i₀ := by
          have hent := congrFun (congrFun ((isSigmaHermitian_iff _ _).mp hE_herm) i₀) i₀
          simpa [sesquilinearAdjoint_apply] using hent
        have him2 : 2 * (E i₀ i₀).im = 0 := by
          have him := congrArg QuadQuotient.im hdiag_eq
          simp only [quadConj_im] at him
          calc
            2 * (E i₀ i₀).im = (E i₀ i₀).im - (-(E i₀ i₀).im) := by ring
            _ = (E i₀ i₀).im - (E i₀ i₀).im := by rw [him]
            _ = 0 := sub_self _
        have him0 : (E i₀ i₀).im = 0 := by
          calc
            (E i₀ i₀).im = (2 * u₂) * (E i₀ i₀).im := by rw [hu₂, one_mul]
            _ = u₂ * (2 * (E i₀ i₀).im) := by ring
            _ = 0 := by rw [him2, mul_zero]
        have hre_ne : (E i₀ i₀).re ≠ 0 := by
          intro hr0
          exact hij_ne (QuadQuotient.ext hr0 him0)
        let Y₀ : Matrix (Fin m) (Fin m) (QuadQuotient t ν N) :=
          Matrix.of (fun r s => if r = i₀ ∧ s = i₀ then quadScalar t ν N u₂ else 0)
        have hY₀_herm : Y₀ ∈ hermSet := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          apply Matrix.ext
          intro r s
          by_cases hrs : s = i₀ ∧ r = i₀
          · rcases hrs with ⟨rfl, rfl⟩
            simp [Y₀]
          · have hsr : ¬ (r = i₀ ∧ s = i₀) := fun h => hrs ⟨h.2, h.1⟩
            simp [Y₀, hrs, hsr]
        have htr : Matrix.trace (Y₀ * E) = quadScalar t ν N u₂ * E i₀ i₀ := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Y₀, Matrix.of_apply]
          rw [Fintype.sum_eq_single i₀]
          · rw [Fintype.sum_eq_single i₀]
            · simp
            · intro k hk
              simp [hk]
          · intro r hr
            refine Finset.sum_eq_zero (fun k _ => ?_)
            simp [hr]
        have hpair : quadMatrixPairing Y₀ E = (E i₀ i₀).re := by
          rw [quadMatrixPairing_def, htr, quadTrace_def]
          simp only [quadQuotient_mul_re, quadQuotient_mul_im, quadScalar_re, quadScalar_im,
            him0, mul_zero, zero_mul, sub_zero, add_zero]
          calc
            2 * (u₂ * (E i₀ i₀).re) = (2 * u₂) * (E i₀ i₀).re := by ring
            _ = (E i₀ i₀).re := by rw [hu₂, one_mul]
        exact ⟨Y₀, hY₀_herm, hpair.symm ▸ hre_ne⟩
      · have hEji : E j₀ i₀ = quadConj t ν N (E i₀ j₀) := by
          have hent := congrFun (congrFun ((isSigmaHermitian_iff _ _).mp hE_herm) j₀) i₀
          simpa [sesquilinearAdjoint_apply] using hent.symm
        let mkOff : QuadQuotient t ν N → Matrix (Fin m) (Fin m) (QuadQuotient t ν N) :=
          fun w => Matrix.of (fun r s =>
            (if r = j₀ ∧ s = i₀ then w else 0) +
              (if r = i₀ ∧ s = j₀ then quadConj t ν N w else 0))
        have hmk_herm : ∀ w, mkOff w ∈ hermSet := by
          intro w
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          apply Matrix.ext
          intro r s
          simp only [mkOff, sesquilinearAdjoint_apply, Matrix.of_apply, map_add,
            apply_ite (quadConj t ν N), map_zero, quadConj_involutive t ν N w]
          by_cases h1 : s = j₀ ∧ r = i₀
          · rcases h1 with ⟨rfl, rfl⟩
            simp [hij_eq, Ne.symm hij_eq]
          · by_cases h2 : s = i₀ ∧ r = j₀
            · rcases h2 with ⟨rfl, rfl⟩
              simp [hij_eq, Ne.symm hij_eq]
            · have h1' : ¬ (r = j₀ ∧ s = i₀) := fun h => h2 ⟨h.2, h.1⟩
              have h2' : ¬ (r = i₀ ∧ s = j₀) := fun h => h1 ⟨h.2, h.1⟩
              simp [h1, h2, h1', h2']
        have hmk_pair : ∀ w, quadMatrixPairing (mkOff w) E =
            2 * quadTrace (w * E i₀ j₀) := by
          intro w
          have htr : Matrix.trace (mkOff w * E) =
              w * E i₀ j₀ + quadConj t ν N (w * E i₀ j₀) := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mkOff, Matrix.of_apply]
            have hji_ne : j₀ ≠ i₀ := Ne.symm hij_eq
            have hsum2 : ∀ f : Fin m → QuadQuotient t ν N,
                (∀ r, r ≠ i₀ → r ≠ j₀ → f r = 0) →
                (∑ r : Fin m, f r) = f j₀ + f i₀ := by
              intro f hf0
              have hsub : ({j₀, i₀} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hsub]
              · rw [Finset.sum_pair hji_ne]
              · intro r _ hr
                rw [Finset.mem_insert, Finset.mem_singleton] at hr
                push Not at hr
                exact hf0 r hr.2 hr.1
            rw [hsum2]
            · have hj_sum : (∑ k : Fin m,
                  ((if j₀ = j₀ ∧ k = i₀ then w else 0) +
                    (if j₀ = i₀ ∧ k = j₀ then quadConj t ν N w else 0)) * E k j₀) =
                  w * E i₀ j₀ := by
                rw [Fintype.sum_eq_single i₀]
                · simp [hji_ne]
                · intro k hk
                  simp [hji_ne, hk]
              have hi_sum : (∑ k : Fin m,
                  ((if i₀ = j₀ ∧ k = i₀ then w else 0) +
                    (if i₀ = i₀ ∧ k = j₀ then quadConj t ν N w else 0)) * E k i₀) =
                  quadConj t ν N (w * E i₀ j₀) := by
                rw [Fintype.sum_eq_single j₀]
                · simp [hij_eq, hEji, map_mul]
                · intro k hk
                  simp [hij_eq, hk]
              rw [hj_sum, hi_sum]
            · intro r hri hrj
              refine Finset.sum_eq_zero (fun k _ => ?_)
              simp [hri, hrj]
          rw [quadMatrixPairing_def, htr, add_quadConj_eq_quadTrace, quadTrace_def,
            quadScalar_re, quadScalar_im, mul_zero, add_zero]
        let c := (E i₀ j₀).re + u₂ * (t : ZMod N) * (E i₀ j₀).im
        by_cases hc : c ≠ 0
        · refine ⟨mkOff (quadScalar t ν N (u₂ * u₂)), hmk_herm _, ?_⟩
          have hval : 2 * quadTrace (quadScalar t ν N (u₂ * u₂) * E i₀ j₀) = c := by
            simp only [quadTrace_def, quadQuotient_mul_re, quadQuotient_mul_im,
              quadScalar_re, quadScalar_im, mul_zero, zero_mul, sub_zero, add_zero, c]
            calc
              2 * (2 * (u₂ * u₂ * (E i₀ j₀).re) +
                  (t : ZMod N) * (u₂ * u₂ * (E i₀ j₀).im))
                  = (2 * u₂) * (2 * u₂) * (E i₀ j₀).re +
                      (2 * u₂) * (u₂ * (t : ZMod N) * (E i₀ j₀).im) := by ring
              _ = 1 * 1 * (E i₀ j₀).re + 1 * (u₂ * (t : ZMod N) * (E i₀ j₀).im) := by
                    rw [hu₂]
              _ = (E i₀ j₀).re + u₂ * (t : ZMod N) * (E i₀ j₀).im := by ring
          rw [hmk_pair, hval]
          exact hc
        · push Not at hc
          have hb_ne : (E i₀ j₀).im ≠ 0 := by
            intro hb0
            have hr0 : (E i₀ j₀).re = 0 := by
              simp only [c, hb0, mul_zero, add_zero] at hc
              exact hc
            exact hij_ne (QuadQuotient.ext hr0 hb0)
          have hre_eq : (E i₀ j₀).re = -u₂ * (t : ZMod N) * (E i₀ j₀).im := by
            calc
              (E i₀ j₀).re = c - u₂ * (t : ZMod N) * (E i₀ j₀).im := by
                dsimp only [c]
                ring
              _ = -u₂ * (t : ZMod N) * (E i₀ j₀).im := by
                rw [hc]
                ring
          let η : QuadQuotient t ν N := ⟨-u₂ * (t : ZMod N), 1⟩
          refine ⟨mkOff η, hmk_herm η, ?_⟩
          have hval : 2 * quadTrace (η * E i₀ j₀) =
              ((t : ZMod N) ^ 2 - 4 * (ν : ZMod N)) * (E i₀ j₀).im := by
            simp only [η, quadTrace_def, quadQuotient_mul_re, quadQuotient_mul_im, hre_eq]
            have h4 : 4 * (u₂ * u₂) = 1 := by
              calc
                4 * (u₂ * u₂) = (2 * u₂) * (2 * u₂) := by ring
                _ = 1 := by rw [hu₂, mul_one]
            have h2 : 2 * u₂ = 1 := hu₂
            calc
              2 * (2 * (-u₂ * (t : ZMod N) * (-u₂ * (t : ZMod N) * (E i₀ j₀).im) -
                    (ν : ZMod N) * 1 * (E i₀ j₀).im) +
                  (t : ZMod N) * (-u₂ * (t : ZMod N) * (E i₀ j₀).im +
                    1 * (-u₂ * (t : ZMod N) * (E i₀ j₀).im) +
                    (t : ZMod N) * 1 * (E i₀ j₀).im))
                  = (4 * (u₂ * u₂) - 2 * (2 * u₂) + 2) * (t : ZMod N) ^ 2 * (E i₀ j₀).im -
                      4 * (ν : ZMod N) * (E i₀ j₀).im := by ring
              _ = (1 - 2 * 1 + 2) * (t : ZMod N) ^ 2 * (E i₀ j₀).im -
                    4 * (ν : ZMod N) * (E i₀ j₀).im := by rw [h4, h2]
              _ = ((t : ZMod N) ^ 2 - 4 * (ν : ZMod N)) * (E i₀ j₀).im := by ring
          rw [hmk_pair, hval]
          intro hz
          let du := hdisc.unit
          have hb0 : (E i₀ j₀).im = 0 := by
            calc
              (E i₀ j₀).im = ((du⁻¹).val * du.val) * (E i₀ j₀).im := by
                rw [Units.inv_mul, one_mul]
              _ = (du⁻¹).val * (((t : ZMod N) ^ 2 - 4 * (ν : ZMod N)) * (E i₀ j₀).im) := by
                dsimp only [du]
                rw [IsUnit.unit_spec, mul_assoc]
              _ = 0 := by rw [hz, mul_zero]
          exact hb_ne hb0
    rcases hex_witness with ⟨Y₀, hY₀_mem, hpair_ne⟩
    have hchar_ne : ZMod.stdAddChar (quadMatrixPairing Y₀ E) ≠ 1 := by
      intro h1
      rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at h1
      exact hpair_ne (ZMod.injective_stdAddChar h1)
    set S := ∑ Y ∈ hermSet, ZMod.stdAddChar (quadMatrixPairing Y E)
    have hbij : S = ZMod.stdAddChar (quadMatrixPairing Y₀ E) * S := by
      rw [Finset.mem_filter] at hY₀_mem
      have hshift : S = ∑ Y ∈ hermSet, ZMod.stdAddChar (quadMatrixPairing (Y + Y₀) E) := by
        symm
        refine Finset.sum_bij (fun Y _ => Y + Y₀) ?_
          (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
        · intro Y hY
          rw [Finset.mem_filter] at hY ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [sesquilinearAdjoint_add, hY.2, hY₀_mem.2]
        · intro Z hZ
          rw [Finset.mem_filter] at hZ
          refine ⟨Z - Y₀, ?_, sub_add_cancel Z Y₀⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [sesquilinearAdjoint_sub, hZ.2, hY₀_mem.2]
      conv_lhs => rw [hshift]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Y _ => ?_)
      rw [quadMatrixPairing_add_left, AddChar.map_add_eq_mul, mul_comm]
    have hzero : (1 - ZMod.stdAddChar (quadMatrixPairing Y₀ E)) * S = 0 := by
      calc
        (1 - ZMod.stdAddChar (quadMatrixPairing Y₀ E)) * S
            = S - ZMod.stdAddChar (quadMatrixPairing Y₀ E) * S := by ring
        _ = 0 := sub_eq_zero.mpr hbij
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hchar_ne.symm)

/-- **Unramified Quadratic Gauss--Whittaker Identity**:
When `t² - 4 ν` is a unit and `2 * u₂ = 1` in `ZMod N`,
`quadGaussWhittakerSum S T = N^{m^2} * gramRepCount (quadConj t ν N) S T`. -/
theorem quadGaussWhittakerSum_eq_count {t ν : ℤ} {N n m : ℕ} [NeZero N]
    {u₂ : ZMod N} (hu₂ : 2 * u₂ = 1)
    (hdisc : IsUnit ((t : ZMod N) ^ 2 - 4 * (ν : ZMod N)))
    {S : Matrix (Fin n) (Fin n) (QuadQuotient t ν N)}
    {T : Matrix (Fin m) (Fin m) (QuadQuotient t ν N)}
    (hS : IsSigmaHermitian (quadConj t ν N) S)
    (hT : IsSigmaHermitian (quadConj t ν N) T) :
    quadGaussWhittakerSum S T =
      ((N : ℂ) ^ (m * m)) * (gramRepCount (quadConj t ν N) S T : ℂ) := by
  rw [quadGaussWhittakerSum_def, Finset.sum_comm]
  have hterm : ∀ X : Matrix (Fin n) (Fin m) (QuadQuotient t ν N),
      (∑ Y ∈ Finset.univ.filter
          (fun Y : Matrix (Fin m) (Fin m) (QuadQuotient t ν N) =>
            sesquilinearAdjoint (quadConj t ν N) Y = Y),
        ZMod.stdAddChar
          (quadMatrixPairing Y (sesquilinearGram (quadConj t ν N) S X - T))) =
        if sesquilinearGram (quadConj t ν N) S X = T then ((N : ℂ) ^ (m * m)) else 0 := by
    intro X
    have hEherm : IsSigmaHermitian (quadConj t ν N)
        (sesquilinearGram (quadConj t ν N) S X - T) :=
      (isSigmaHermitian_sesquilinearGram (quadConj_involutive t ν N) hS X).sub hT
    rw [sum_hermitian_stdAddChar_pairing hu₂ hdisc hEherm]
    simp only [sub_eq_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← gramRepFinset_def, Finset.sum_const, nsmul_eq_mul,
    mul_comm, gramRepCount_def]

/-- Helper lifting of units from `ZMod p` to `ZMod (p^k)` via geometric nilpotent series. -/
private lemma isUnit_zmod_pow_of_isUnit_mod {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {a : ZMod (p ^ k)}
    (ha : IsUnit (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a)) :
    IsUnit a := by
  let hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  let φ := ZMod.castHom hdvd (ZMod p)
  let u := ha.unit
  let b : ZMod (p ^ k) := ((u⁻¹).val.val : ZMod (p ^ k))
  let r : ZMod (p ^ k) := 1 - a * b
  have hφ_r : φ r = 0 := by
    have hφ_b : φ b = (u⁻¹).val := by
      dsimp only [b]
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hφ_a : φ a = u.val := (IsUnit.unit_spec ha).symm
    simp only [r, map_sub, map_one, map_mul, hφ_a, hφ_b, Units.mul_inv, sub_self]
  have hdvd_r : p ∣ r.val := by
    have h0 : ((r.val : ℕ) : ZMod p) = 0 := by
      rw [← map_natCast φ r.val, ZMod.natCast_zmod_val]
      exact hφ_r
    exact (ZMod.natCast_eq_zero_iff r.val p).mp h0
  rcases hdvd_r with ⟨q, hq⟩
  have hr_pow : r ^ k = 0 := by
    have hr_cast : r = ((p * q : ℕ) : ZMod (p ^ k)) := by
      rw [← hq, ZMod.natCast_zmod_val]
    rw [hr_cast, Nat.cast_mul, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have hgeom : ∀ d : ℕ, (1 - r) * (∑ i ∈ Finset.range d, r ^ i) = 1 - r ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hinv_eq : a * (b * ∑ i ∈ Finset.range k, r ^ i) = 1 := by
    have h1mr : 1 - r = a * b := by
      dsimp only [r]
      ring
    calc
      a * (b * ∑ i ∈ Finset.range k, r ^ i)
          = (1 - r) * (∑ i ∈ Finset.range k, r ^ i) := by
            rw [h1mr, mul_assoc]
      _ = 1 - r ^ k := hgeom k
      _ = 1 := by rw [hr_pow, sub_zero]
  exact IsUnit.of_mul_eq_one _ hinv_eq

/-- **Unramified Quadratic Whittaker--Weil Density Matching**:
For odd prime `p ≠ 2` with `t² - 4 ν ∈ (ZMod p)ˣ`, `m ≤ n`, `k ≥ 1`, and symmetric `S, T`,
`quadWhittakerIntegral t ν p n m k S T = (quadLocalDensity t ν p n m k S T : ℂ)`. -/
theorem quadWhittakerIntegral_eq_density {t ν : ℤ} {p n m k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hmn : m ≤ n)
    (hdisc_p : IsUnit ((t : ZMod p) ^ 2 - 4 * (ν : ZMod p)))
    {S : Matrix (Fin n) (Fin n) ℤ} {T : Matrix (Fin m) (Fin m) ℤ}
    (hS_sym : S.transpose = S) (hT_sym : T.transpose = T) :
    quadWhittakerIntegral t ν p n m k S T =
      (quadLocalDensity t ν p n m k S T : ℂ) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have h2_unit_k : IsUnit (2 : ZMod (p ^ k)) := by
    refine isUnit_zmod_pow_of_isUnit_mod hk ?_
    simp only [map_ofNat]
    exact isUnit_iff_ne_zero.mpr h2_ne
  rcases h2_unit_k with ⟨u2k, hu2k_eq⟩
  have hu₂ : 2 * (u2k⁻¹).val = 1 := by
    rw [← hu2k_eq]
    exact Units.mul_inv u2k
  have hdisc_k : IsUnit ((t : ZMod (p ^ k)) ^ 2 - 4 * (ν : ZMod (p ^ k))) := by
    refine isUnit_zmod_pow_of_isUnit_mod hk ?_
    let hdvd_pk : p ∣ p ^ k := dvd_pow_self p (Nat.ne_of_gt hk)
    let ψ := ZMod.castHom hdvd_pk (ZMod p)
    have hd_eq : ψ ((t : ZMod (p ^ k)) ^ 2 - 4 * (ν : ZMod (p ^ k))) =
        (t : ZMod p) ^ 2 - 4 * (ν : ZMod p) := by
      simp only [map_sub, map_pow, map_mul, map_intCast, map_ofNat]
    change IsUnit (ψ _)
    rwa [hd_eq]
  let φ := (quadScalar t ν (p ^ k)).comp (Int.castRingHom (ZMod (p ^ k)))
  have hS_herm : IsSigmaHermitian (quadConj t ν (p ^ k)) (S.map φ) := by
    rw [isSigmaHermitian_iff]
    apply Matrix.ext
    intro i j
    have hij : S j i = S i j := congrFun (congrFun hS_sym i) j
    simp [φ, hij]
  have hT_herm : IsSigmaHermitian (quadConj t ν (p ^ k)) (T.map φ) := by
    rw [isSigmaHermitian_iff]
    apply Matrix.ext
    intro i j
    have hij : T j i = T i j := congrFun (congrFun hT_sym i) j
    simp [φ, hij]
  rw [quadWhittakerIntegral_def, quadGaussWhittakerSum_eq_count hu₂ hdisc_k hS_herm hT_herm,
    quadLocalDensity_def]
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp_pos)
  have hexp : 2 * n * m = m * m + m * (2 * n - m) := by
    have hmul : m * (2 * n - m) = 2 * n * m - m * m := by
      rw [Nat.mul_sub_left_distrib]
      ring_nf
    have hle : m * m ≤ 2 * n * m := by
      calc
        m * m ≤ (2 * n) * m := Nat.mul_le_mul_right m (by omega)
        _ = 2 * n * m := rfl
    omega
  push_cast
  rw [hexp, pow_add, ← pow_mul]
  have h2 : k * (m * (2 * n - m)) = k * m * (2 * n - m) := by ring
  have h3 : (p : ℂ) ^ (k * (m * m)) = ((p : ℂ) ^ k) ^ (m * m) := by
    rw [← pow_mul]
  rw [← pow_mul, h2, h3]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ hp_c))

/-- **Stabilization of the Unramified Quadratic Whittaker--Weil Integral**:
When `p ≠ 2` is unramified (`t² - 4 ν ∈ (ZMod p)ˣ`) and `ι_p(T mod p)` is invertible,
`quadWhittakerIntegral` stabilizes at `k = 1` for all `k ≥ 1`. -/
theorem quadWhittakerIntegral_stabilizes {t ν : ℤ} {p n m k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hmn : m ≤ n)
    (hdisc_p : IsUnit ((t : ZMod p) ^ 2 - 4 * (ν : ZMod p)))
    {S : Matrix (Fin n) (Fin n) ℤ} {T : Matrix (Fin m) (Fin m) ℤ}
    (hS_sym : S.transpose = S) (hT_sym : T.transpose = T)
    (hT_unit : IsUnit (T.map ((quadScalar t ν p).comp (Int.castRingHom (ZMod p))))) :
    quadWhittakerIntegral t ν p n m k S T = quadWhittakerIntegral t ν p n m 1 S T ∧
      quadWhittakerIntegral t ν p n m k S T = (quadLocalDensity t ν p n m 1 S T : ℂ) := by
  have h_eq_k := quadWhittakerIntegral_eq_density hp2 hk hmn hdisc_p hS_sym hT_sym
  have h_eq_1 := quadWhittakerIntegral_eq_density hp2 (le_refl 1) hmn hdisc_p hS_sym hT_sym
  have hstab := quadLocalDensity_eq_level_one hp2 hk hmn hS_sym hT_sym hT_unit
  rw [h_eq_k, h_eq_1, hstab]
  exact ⟨rfl, rfl⟩

/-- **Sharpness (Ramified Degeneracy of the Hermitian Trace Pairing)**:
For every odd prime `p ≠ 2`, in the ramified quotient `QuadQuotient 0 p p = (ℤ/pℤ)[√-p]` at
`m = 2`, the nonzero `σ_{0, p}`-Hermitian matrix `E_ram = [[0, θ], [-θ, 0]]` pairs trivially
(`quadMatrixPairing Y E_ram = 0`) with every Hermitian `Y`, so its character sum over `Herm_2`
evaluates to `p ^ 4 ≠ 0` instead of `0`. -/
theorem ramified_trace_pairing_degenerate {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ E_ram : Matrix (Fin 2) (Fin 2) (QuadQuotient 0 (p : ℤ) p),
      E_ram ≠ 0 ∧
      IsSigmaHermitian (quadConj 0 (p : ℤ) p) E_ram ∧
      (∀ Y : Matrix (Fin 2) (Fin 2) (QuadQuotient 0 (p : ℤ) p),
        sesquilinearAdjoint (quadConj 0 (p : ℤ) p) Y = Y →
        quadMatrixPairing Y E_ram = 0) ∧
      (∑ Y ∈ Finset.univ.filter
          (fun Y : Matrix (Fin 2) (Fin 2) (QuadQuotient 0 (p : ℤ) p) =>
            sesquilinearAdjoint (quadConj 0 (p : ℤ) p) Y = Y),
        ZMod.stdAddChar (quadMatrixPairing Y E_ram)) = (p : ℂ) ^ 4 := by
  let θ : QuadQuotient 0 (p : ℤ) p := quadTheta 0 (p : ℤ) p
  let E_ram : Matrix (Fin 2) (Fin 2) (QuadQuotient 0 (p : ℤ) p) :=
    Matrix.of (fun i j =>
      if i = 0 ∧ j = 1 then θ else if i = 1 ∧ j = 0 then -θ else 0)
  have hne : E_ram ≠ 0 := by
    intro h0
    have hent := congrArg QuadQuotient.im (congrFun (congrFun h0 0) 1)
    simp only [E_ram, Matrix.of_apply, and_self, ite_true, θ, quadTheta_def,
      Matrix.zero_apply, quadQuotient_zero_im] at hent
    exact one_ne_zero hent
  have hherm : IsSigmaHermitian (quadConj 0 (p : ℤ) p) E_ram := by
    rw [isSigmaHermitian_iff]
    apply Matrix.ext
    intro i j
    fin_cases i
    · fin_cases j
      · simp [E_ram]
      · apply QuadQuotient.ext
        · simp [E_ram, θ, quadTheta_def]
        · simp [E_ram, θ, quadTheta_def]
    · fin_cases j
      · apply QuadQuotient.ext
        · simp [E_ram, θ, quadTheta_def]
        · simp [E_ram, θ, quadTheta_def]
      · simp [E_ram]
  have hpair0 : ∀ Y : Matrix (Fin 2) (Fin 2) (QuadQuotient 0 (p : ℤ) p),
      sesquilinearAdjoint (quadConj 0 (p : ℤ) p) Y = Y →
      quadMatrixPairing Y E_ram = 0 := by
    intro Y hY
    have hY10 : Y 1 0 = quadConj 0 (p : ℤ) p (Y 0 1) := by
      have hent := congrFun (congrFun hY 1) 0
      simpa [sesquilinearAdjoint_apply] using hent.symm
    have htr : Matrix.trace (Y * E_ram) =
        Y 0 1 * (-θ) + quadConj 0 (p : ℤ) p (Y 0 1) * θ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
        E_ram, Matrix.of_apply]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [h01, h10, hY10]
    rw [quadMatrixPairing_def, htr, quadTrace_def]
    have hpz : ((p : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_self]
    simp only [θ, quadTheta_def, quadConj_re, quadConj_im, quadQuotient_neg_re,
      quadQuotient_neg_im, quadQuotient_add_re, quadQuotient_add_im,
      quadQuotient_mul_re, quadQuotient_mul_im, Int.cast_zero, hpz]
    ring
  refine ⟨E_ram, hne, hherm, hpair0, ?_⟩
  let hermSet := Finset.univ.filter
    (fun Y : Matrix (Fin 2) (Fin 2) (QuadQuotient 0 (p : ℤ) p) =>
      sesquilinearAdjoint (quadConj 0 (p : ℤ) p) Y = Y)
  have hsum1 : (∑ Y ∈ hermSet, ZMod.stdAddChar (quadMatrixPairing Y E_ram)) =
      (hermSet.card : ℂ) := by
    have h1 : ∀ Y ∈ hermSet, ZMod.stdAddChar (quadMatrixPairing Y E_ram) = 1 := by
      intro Y hY
      rw [Finset.mem_filter] at hY
      rw [hpair0 Y hY.2, AddChar.map_zero_eq_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hu₂ : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
  have hcard : hermSet.card = p ^ (2 * 2) := (card_hermitian_quadQuotient 0 (p : ℤ) p 2 hu₂).1
  rw [hsum1, hcard]
  push_cast
  rfl

end UnitaryShimura.HenselHermitianDensity
