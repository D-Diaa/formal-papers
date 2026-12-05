module

public import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.BombieriVinogradovAssembly
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.CharacterOrthogonality
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.CoprimeTotientSums
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.DiscreteVariableSeparation
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.DivisorMomentBounds
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.MultiplicativeLargeSieve
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.ProgressionHyperbola
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.SiegelWalfiszInput
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.TruncatedDirichletRing
public import PaperLib.NumberTheory.SieveMethods.VaughanMangoldtSplit

/-!
# Hyperbolic Bilinear Progression Sums and the Bombieri–Vinogradov Theorem

Synthesizes R. C. Vaughan (*C. R. Acad. Sci. Paris Sér. A* **285** (1977), A981–A983) and H.
Davenport (*Multiplicative Number Theory*, 3rd ed., GTM **74**, 2000, Ch. 28) in five sections:
1. Shell dispersion: `DiscreteVariableSeparation.hyperbolic_multiplicative_largeSieve_transfer`,
   `MultiplicativeLargeSieve.multiplicative_large_sieve_sharp`,
   `CoprimeTotientSums.sum_Ioc_dyadic_inv_totient_mul_le`, and
   `BombieriVinogradovAssembly.davenportBoxFactor_le_three_regime`.
2. Type II dispersion: `bilinearProgressionDispersion`, `largeConductorBilinearDispersion`,
   `TruncatedDirichletRing.mangoldtHigh`, and `TruncatedDirichletRing.typeIIKernel` (`L = 5`).
3. Assembly: `SiegelWalfiszInput.smallConductorErrorSum` and `Chebyshev.maxPsiModError`.
4. Equidistribution & BDH: `SiegelWalfiszInput.maxPsiLinearError`, `maxThetaLinearError`,
   `Chebyshev.maxThetaModError`, `Chebyshev.maxPsiModErrorInterval`,
   `Chebyshev.exists_bombieri_vinogradov_psiIntMod`,
   `BombieriVinogradovAssembly.weightedModulusVariance`.
5. Barriers: `DivisorMomentBounds.hyperbolicRegion`, `Q = 2 N`, `D > √x`, `U = 1`, `4 ∣ n - 2`.
-/

@[expose] public section

namespace NumberTheory.SieveMethods.BilinearProgressionSum

open Finset Real
open scoped DirichletCharacter
open NumberTheory.SieveMethods.VaughanDispersion
open BombieriVinogradovAssembly CharacterOrthogonality CoprimeTotientSums
open DiscreteVariableSeparation DivisorMomentBounds MultiplicativeLargeSieve
open ProgressionHyperbola SiegelWalfiszInput TruncatedDirichletRing
/-- Local classical decidability of `DirichletCharacter.IsPrimitive` modulo `q`. -/
noncomputable local instance instDecidablePredIsPrimitive (q : ℕ) :
    DecidablePred (DirichletCharacter.IsPrimitive (R := ℂ) (n := q)) := Classical.decPred _

/-- Local classical decidability of `IsUnit` in `ZMod q`. -/
noncomputable local instance instDecidableIsUnitZMod (q : ℕ) (x : ZMod q) :
    Decidable (IsUnit x) := Classical.propDecidable _

/-- Local classical decidable equality on `DirichletCharacter ℂ q`. -/
noncomputable local instance instDecidableEqDirichletCharacter (q : ℕ) :
    DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _

private lemma filter_prim_eq (d : ℕ) (i₁ i₂ : DecidablePred (DirichletCharacter.IsPrimitive (R :=
    ℂ) (n := d))) :
    @Finset.filter _ DirichletCharacter.IsPrimitive i₁ univ = @Finset.filter _
      DirichletCharacter.IsPrimitive i₂ univ := by
  ext χ
  simp

private lemma le_natFloor_of_le {n : ℕ} {y : ℝ} (hy : (n : ℝ) ≤ y) : n ≤ ⌊y⌋₊ :=
  (Nat.le_floor_iff ((Nat.cast_nonneg n).trans hy)).mpr hy

private lemma log_add_le_two_mul_log (z x : ℝ) (hz0 : 1 ≤ z) (hz : z ≤ x ^ 2) : Real.log z ≤ 2 *
    Real.log x := by
  have hl := Real.log_le_log (by linarith) hz
  rwa [Real.log_pow, Nat.cast_ofNat] at hl

/-! ### Section 1: Single-Shell Hyperbolic Bilinear Large-Sieve Dispersion -/

/-- Primitive-character $L^1$ dispersion of a dyadic hyperbolic bilinear shell $I = (M, 2 M]$, $J =
(V, \lfloor N / M \rfloor]$ across conductors $D < d \le B$. -/
noncomputable def hyperbolicShellCharDispersion (α β : ℕ → ℂ) (M V N D B : ℕ) : ℝ :=
  ∑ d ∈ Ioc D B, (d.totient : ℝ)⁻¹ * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
    DirichletCharacter.IsPrimitive, ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ (Ioc V (N / M)).filter (fun k ↦ m *
    k ≤ N), α m * β k * ψ ((m * k : ℕ) : ZMod d)‖

/-- Definitional unfolding of `hyperbolicShellCharDispersion`. -/
theorem hyperbolicShellCharDispersion_def (α β : ℕ → ℂ) (M V N D B : ℕ) :
    hyperbolicShellCharDispersion α β M V N D B = ∑ d ∈ Ioc D B, (d.totient : ℝ)⁻¹ * ∑ ψ ∈ (univ :
    Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive, ‖∑ m ∈ Ioc M (2 * M), ∑
    k ∈ (Ioc V (N / M)).filter (fun k ↦ m * k ≤ N), α m * β k * ψ ((m * k : ℕ) : ZMod d)‖ := rfl

/-- At upper conductor `B = 0`, `hyperbolicShellCharDispersion` vanishes. -/
@[simp] theorem hyperbolicShellCharDispersion_zero_right (α β : ℕ → ℂ) (M V N D : ℕ) :
    hyperbolicShellCharDispersion α β M V N D 0 = 0 := by simp [hyperbolicShellCharDispersion_def]

/-- On an empty conductor interval `D = B`, `hyperbolicShellCharDispersion` vanishes. -/
@[simp] theorem hyperbolicShellCharDispersion_self (α β : ℕ → ℂ) (M V N D : ℕ) :
    hyperbolicShellCharDispersion α β M V N D D = 0 := by simp [hyperbolicShellCharDispersion_def]

/-- At scale `M = 0`, `hyperbolicShellCharDispersion` vanishes. -/
@[simp] theorem hyperbolicShellCharDispersion_zero_scale (α β : ℕ → ℂ) (V N D B : ℕ) :
    hyperbolicShellCharDispersion α β 0 V N D B = 0 := by simp [hyperbolicShellCharDispersion_def]

/-- Nonnegativity of `hyperbolicShellCharDispersion`. -/
theorem hyperbolicShellCharDispersion_nonneg (α β : ℕ → ℂ) (M V N D B : ℕ) : 0 ≤
    hyperbolicShellCharDispersion α β M V N D B := by
  rw [hyperbolicShellCharDispersion_def]
  exact sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Monotonicity of `hyperbolicShellCharDispersion` in the upper conductor cutoff `B`. -/
theorem hyperbolicShellCharDispersion_mono_right (α β : ℕ → ℂ) (M V N D : ℕ) {B₁ B₂ : ℕ} (hB : B₁ ≤
    B₂) : hyperbolicShellCharDispersion α β M V N D B₁ ≤ hyperbolicShellCharDispersion α β M V N D
    B₂ := by
  rw [hyperbolicShellCharDispersion_def, hyperbolicShellCharDispersion_def]
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hB) fun _ _ _ ↦ mul_nonneg
    (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- For `1 ≤ M` and `m ∈ (M, 2 M]`, filtering `(V, N / M]` by `m * k ≤ N` recovers `(V, N / m]`. -/
theorem filter_Ioc_div_mul_le_eq {M V N m : ℕ} (hM : 1 ≤ M) (hm : m ∈ Ioc M (2 * M)) : (Ioc V (N /
    M)).filter (fun k ↦ m * k ≤ N) = Ioc V (N / m) := by
  have hm_gt : M < m := (mem_Ioc.mp hm).1
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hm_gt.le
  ext k
  simp only [mem_filter, mem_Ioc]
  refine ⟨fun ⟨⟨hVk, _⟩, hmk⟩ ↦ ⟨hVk, (Nat.le_div_iff_mul_le hm_pos).mpr (by rwa [mul_comm])⟩, fun
    ⟨hVk, hkm⟩ ↦ ⟨⟨hVk, hkm.trans (Nat.div_le_div_left hm_gt.le (by omega))⟩, mul_comm k m ▸
    (Nat.le_div_iff_mul_le hm_pos).mp hkm⟩⟩

private lemma sqrt_add_min_two_mul_sq_le {A : ℝ} (hA : 0 ≤ A) (D Q : ℕ) : Real.sqrt (A + ((min (2 *
    D) Q : ℕ) : ℝ) ^ 2) ≤ 2 * Real.sqrt (A + (D : ℝ) ^ 2) := by
  have hmin : ((min (2 * D) Q : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast min_le_left (2 * D) Q
  have hsq := (pow_le_pow_left₀ (Nat.cast_nonneg _) hmin 2).trans_eq (by ring : _ = 4 * (D : ℝ) ^ 2)
  rw [show (2 : ℝ) * Real.sqrt (A + (D : ℝ) ^ 2) = Real.sqrt (4 * (A + (D : ℝ) ^ 2)) by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **Davenport-Weighted Hyperbolic Shell Multiplicative Large Sieve**. -/
theorem davenportWeighted_hyperbolicShell_le (α β : ℕ → ℂ) {M : ℕ} (hM : 1 ≤ M) (V N D B : ℕ) : ∑ d
    ∈ Ioc D B, ((d : ℝ) / d.totient) * (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
    DirichletCharacter.IsPrimitive, ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ (Ioc V (N / M)).filter (fun k ↦ m *
    k ≤ N), α m * β k * ψ ((m * k : ℕ) : ZMod d)‖) ≤ (dyadicDepth (N / M) : ℝ) * Real.sqrt ((M : ℝ)
    + (B : ℝ) ^ 2) * Real.sqrt (((N / M : ℕ) : ℝ) + (B : ℝ) ^ 2) * Real.sqrt (∑ m ∈ Ioc M (2 * M),
    ‖α m‖ ^ 2) * Real.sqrt (∑ k ∈ Ioc V (N / M), ‖β k‖ ^ 2) := by
  let K : ℕ := N / M
  by_cases hVK : K ≤ V
  · rw [Ioc_eq_empty_of_le hVK]
    simp only [filter_empty, sum_empty, norm_zero, mul_zero, sum_const_zero]
    positivity
  · push Not at hVK
    let L : ℕ := K - V
    have hVL : V + L = K := Nat.add_sub_of_le hVK.le
    let Ω := (Ioc D B).sigma fun d ↦ (univ : Finset (DirichletCharacter ℂ d)).filter
      DirichletCharacter.IsPrimitive
    let w : (Σ d : ℕ, DirichletCharacter ℂ d) → ℝ := fun p ↦ (p.1 : ℝ) / (p.1.totient : ℝ)
    let ω : (Σ d : ℕ, DirichletCharacter ℂ d) → ℕ → ℂ := fun p n ↦ p.2 (n : ZMod p.1)
    have hsub : Ioc D B ⊆ Icc 1 B := fun d hd ↦ mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_lt
      (Nat.zero_le D) (mem_Ioc.mp hd).1), (mem_Ioc.mp hd).2⟩
    have hLS : ∀ (M₀ W : ℕ) (c : ℕ → ℂ), ∑ p ∈ Ω, w p * ‖∑ n ∈ Ioc M₀ (M₀ + W), c n * ω p n‖ ^ 2 ≤
      ((W : ℝ) + (B : ℝ) ^ 2) * ∑ n ∈ Ioc M₀ (M₀ + W), ‖c n‖ ^ 2 := fun M₀ W c ↦ by
      dsimp only [Ω, w, ω]
      simp_rw [sum_sigma, mul_sum, ← charPoly_def]
      refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg
        (by positivity) (sq_nonneg _)).trans ?_
      simp_rw [← mul_sum]
      refine (le_of_eq (sum_congr rfl fun (d : ℕ) _ ↦ congrArg (fun S : ℝ ↦ ((d : ℝ) / (d.totient :
        ℝ)) * S) (sum_congr (filter_prim_eq d _ _) fun _ _ ↦ rfl))).trans
        (multiplicative_large_sieve_sharp c M₀ W B)
    have htr := hyperbolic_multiplicative_largeSieve_transfer Ω w α β ω (Ioc M (2 * M)) (Ioc V K) K
      N (dyadicDepth K) ((M : ℝ) + (B : ℝ) ^ 2) ((L : ℝ) + (B : ℝ) ^ 2)
      (fun _ _ ↦ by positivity) (by positivity) (by positivity)
      (fun m hm ↦ lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (mem_Ioc.mp hm).1.le)
      (fun _ hk ↦ (mem_Ioc.mp hk).2) (succ_lt_two_pow_dyadicDepth K)
      (fun p _ _ _ _ _ ↦ by simp [ω, map_mul])
      (fun c ↦ by simpa only [(two_mul M).symm] using hLS M M c)
      (fun c ↦ by simpa only [hVL] using hLS V L c)
    dsimp only [Ω, w, ω] at htr
    simp_rw [sum_sigma, ← mul_sum] at htr
    have hsqrt_LK : Real.sqrt ((L : ℝ) + (B : ℝ) ^ 2) ≤ Real.sqrt ((K : ℝ) + (B : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [show (L : ℝ) ≤ (K : ℝ) by exact_mod_cast Nat.sub_le K V])
    exact htr.trans (by gcongr)

/-- **Single-Shell Hyperbolic Primitive-Character Dispersion Bound** on `D < d ≤ min (2 * D) Q`. -/
theorem hyperbolicShellCharDispersion_dyadic_le_boxFactor {α β : ℕ → ℂ} {M D : ℕ} (hM : 1 ≤ M) (hD
    : 1 ≤ D) (V N Q : ℕ) {Cα Cβ : ℝ} (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ) (hα : (∑ m ∈ Ioc M (2 * M), ‖α
    m‖ ^ 2) ≤ Cα * (M : ℝ)) (hβ : (∑ k ∈ Ioc V (N / M), ‖β k‖ ^ 2) ≤ Cβ * ((N / M : ℕ) : ℝ)) :
    hyperbolicShellCharDispersion α β M V N D (min (2 * D) Q) ≤ 4 * (dyadicDepth (N / M) : ℝ) *
    Real.sqrt (Cα * Cβ) * davenportBoxFactor (D : ℝ) (M : ℝ) ((N / M : ℕ) : ℝ) := by
  have h1 := sum_Ioc_dyadic_inv_totient_mul_le hD Q fun d ↦ sum_nonneg fun ψ (_ : ψ ∈ (univ :
    Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive) ↦ norm_nonneg (∑ m ∈
    Ioc M (2 * M), ∑ k ∈ (Ioc V (N / M)).filter (fun k ↦ m * k ≤ N), α m * β k * ψ ((m * k : ℕ) :
    ZMod d))
  rw [← hyperbolicShellCharDispersion_def] at h1
  have hM_sq := sqrt_add_min_two_mul_sq_le (Nat.cast_nonneg M) D Q
  have hK_sq := sqrt_add_min_two_mul_sq_le (Nat.cast_nonneg (N / M)) D Q
  have h2 := davenportWeightedShell_le_boxFactor (Nat.cast_nonneg D) (Nat.cast_nonneg M) hCα hCβ hα
    hβ
  rw [davenportWeightedShell_def] at h2
  refine ((h1.trans (mul_le_mul_of_nonneg_left (davenportWeighted_hyperbolicShell_le α β hM V N D
    (min (2 * D) Q)) (by positivity))).trans ?_).trans ((mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ 4 * (dyadicDepth (N / M) : ℝ))).trans_eq (by ring))
  rw [show 4 * (dyadicDepth (N / M) : ℝ) * (1 / (D : ℝ) * Real.sqrt ((M : ℝ) + (D : ℝ) ^ 2) *
    Real.sqrt (((N / M : ℕ) : ℝ) + (D : ℝ) ^ 2) * Real.sqrt (∑ m ∈ Ioc M (2 * M), ‖α m‖ ^ 2) *
    Real.sqrt (∑ k ∈ Ioc V (N / M), ‖β k‖ ^ 2)) = (1 / (D : ℝ)) * ((dyadicDepth (N / M) : ℝ) * (2 *
    Real.sqrt ((M : ℝ) + (D : ℝ) ^ 2)) * (2 * Real.sqrt (((N / M : ℕ) : ℝ) + (D : ℝ) ^ 2)) *
    Real.sqrt (∑ m ∈ Ioc M (2 * M), ‖α m‖ ^ 2) *
      Real.sqrt (∑ k ∈ Ioc V (N / M), ‖β k‖ ^ 2)) by ring]
  gcongr

private lemma shell_eq_zero_of_div_le (α β : ℕ → ℂ) {M V N : ℕ} (D B : ℕ) (hKV : N / M ≤ V) :
    hyperbolicShellCharDispersion α β M V N D B = 0 := by
  rw [hyperbolicShellCharDispersion_def, Ioc_eq_empty_of_le hKV]
  simp

/-- Single-shell three-regime hyperbolic dispersion bound across `D < d ≤ min (2 * D) Q`. -/
theorem hyperbolicShellCharDispersion_dyadic_le_three_regime {α β : ℕ → ℂ} {U V M D N Q : ℕ} {x Cα
    Cβ : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hUM : U ≤ M) (hD : 1 ≤ D) (hNx : (N : ℝ) ≤ x) (hCα : 0 ≤ Cα)
    (hCβ : 0 ≤ Cβ) (hα : (∑ m ∈ Ioc M (2 * M), ‖α m‖ ^ 2) ≤ Cα * (M : ℝ)) (hβ : (∑ k ∈ Ioc V (N /
    M), ‖β k‖ ^ 2) ≤ Cβ * ((N / M : ℕ) : ℝ)) : hyperbolicShellCharDispersion α β M V N D (min (2 *
    D) Q) ≤ 4 * (dyadicDepth (N / M) : ℝ) * Real.sqrt (Cα * Cβ) * (x / (D : ℝ) + x / Real.sqrt (U :
    ℝ) + x / Real.sqrt (V : ℝ) + (D : ℝ) * Real.sqrt x) := by
  have hx_nn : 0 ≤ x := (Nat.cast_nonneg N).trans hNx
  by_cases hKV : N / M ≤ V
  · rw [shell_eq_zero_of_div_le α β D (min (2 * D) Q) hKV]
    positivity
  · push Not at hKV
    have hMK : (M : ℝ) * ((N / M : ℕ) : ℝ) ≤ x :=
      (by exact_mod_cast (mul_comm (N / M) M ▸ Nat.div_mul_le_self N M) : _ ≤ (N : ℝ)).trans hNx
    exact (hyperbolicShellCharDispersion_dyadic_le_boxFactor (hU.trans hUM) hD V N Q hCα hCβ hα
      hβ).trans (mul_le_mul_of_nonneg_left (davenportBoxFactor_le_three_regime (Nat.cast_pos.mpr
      hD) (Nat.cast_pos.mpr hU) (Nat.cast_pos.mpr hV) (by exact_mod_cast hUM)
      (by exact_mod_cast hKV.le) hMK) (by positivity))

/-- **Dyadic Conductor-Shell Decomposition** of `hyperbolicShellCharDispersion` on `Q₀ < d ≤ Q`. -/
theorem hyperbolicShellCharDispersion_eq_sum_dyadicConductor (α β : ℕ → ℂ) (M V N : ℕ) {Q₀ Q : ℕ}
    (hQ₀ : 1 ≤ Q₀) : hyperbolicShellCharDispersion α β M V N Q₀ Q = ∑ j ∈ range (Nat.log 2 (Q / Q₀)
    + 1), hyperbolicShellCharDispersion α β M V N (dyadicScale Q₀ j) (min (2 * dyadicScale Q₀ j) Q)
    := by
  rw [hyperbolicShellCharDispersion_def, Ioc_eq_biUnion_dyadicShell_filter hQ₀, sum_biUnion fun _ _
    _ _ hij ↦ (disjoint_dyadicShell hij).mono (filter_subset _ _) (filter_subset _ _)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [dyadicShell_eq_Ioc_dyadicScale, hyperbolicShellCharDispersion_def]
  refine sum_congr (ext fun d ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, mem_Ioc, le_min_iff]
  tauto

/-- **Conductor-Summed Single-Shell Hyperbolic Dispersion Bound** over `Q₀ < d ≤ Q`. -/
theorem hyperbolicShellCharDispersion_le_dyadicConductorMajorant {α β : ℕ → ℂ} {U V M N Q₀ : ℕ} (Q
    : ℕ) {x Cα Cβ : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hUM : U ≤ M) (hQ₀ : 1 ≤ Q₀) (hNx : (N : ℝ) ≤ x)
    (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ) (hα : (∑ m ∈ Ioc M (2 * M), ‖α m‖ ^ 2) ≤ Cα * (M : ℝ)) (hβ : (∑ k
    ∈ Ioc V (N / M), ‖β k‖ ^ 2) ≤ Cβ * ((N / M : ℕ) : ℝ)) : hyperbolicShellCharDispersion α β M V N
    Q₀ Q ≤ 4 * (dyadicDepth (N / M) : ℝ) * Real.sqrt (Cα * Cβ) * dyadicConductorMajorant (Q₀ : ℝ)
    (Q : ℝ) x (U : ℝ) (V : ℝ) (Nat.log 2 (Q / Q₀) + 1) := by
  have hx_nn : 0 ≤ x := (Nat.cast_nonneg N).trans hNx
  have hmaj_nn : 0 ≤ dyadicConductorMajorant (Q₀ : ℝ) (Q : ℝ) x (U : ℝ) (V : ℝ) (Nat.log 2 (Q / Q₀)
    + 1) := by
    rw [dyadicConductorMajorant_def]
    positivity
  by_cases hQQ₀ : Q ≤ Q₀
  · rw [hyperbolicShellCharDispersion_def, Ioc_eq_empty_of_le hQQ₀, sum_empty]
    positivity
  · push Not at hQQ₀
    by_cases hKV : N / M ≤ V
    · rw [shell_eq_zero_of_div_le α β Q₀ Q hKV]
      positivity
    · push Not at hKV
      have hdiv_pos : Q / Q₀ ≠ 0 := Nat.pos_iff_ne_zero.mp ((Nat.le_div_iff_mul_le (by omega)).mpr
        (by omega))
      have hJ_top : ∀ j ∈ range (Nat.log 2 (Q / Q₀) + 1), (Q₀ : ℝ) * (2 : ℝ) ^ j ≤ (Q : ℝ) := fun j
        hj ↦ by
          have hpow := Nat.pow_le_of_le_log hdiv_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))
          exact_mod_cast (Nat.mul_le_mul_left Q₀ hpow).trans (mul_comm (Q / Q₀) Q₀ ▸
            Nat.div_mul_le_self Q Q₀)
      have hMK : (M : ℝ) * ((N / M : ℕ) : ℝ) ≤ x :=
        (by exact_mod_cast (mul_comm (N / M) M ▸ Nat.div_mul_le_self N M) : _ ≤ (N : ℝ)).trans hNx
      rw [hyperbolicShellCharDispersion_eq_sum_dyadicConductor α β M V N hQ₀]
      refine ((sum_le_sum (g := fun j ↦ 4 * (dyadicDepth (N / M) : ℝ) * Real.sqrt (Cα * Cβ) *
        davenportBoxFactor ((Q₀ : ℝ) * (2 : ℝ) ^ j) (M : ℝ) ((N / M : ℕ) : ℝ)) fun j _ ↦ ?_).trans
        (le_of_eq ?_)).trans (mul_le_mul_of_nonneg_left (dyadicConductorSum_le_majorant
        (Nat.cast_pos.mpr hQ₀) (Nat.cast_nonneg Q) (Nat.cast_pos.mpr hU) (Nat.cast_pos.mpr hV)
        (by exact_mod_cast hUM) (by exact_mod_cast hKV.le) hMK hJ_top) (by positivity))
      · simpa [dyadicScale_def] using hyperbolicShellCharDispersion_dyadic_le_boxFactor (hU.trans
          hUM) (dyadicScale_pos hQ₀ j) V N Q hCα hCβ hα hβ
      · rw [dyadicConductorSum_def, mul_sum]

/-! ### Section 2: Master Type II Bilinear Progression Dispersion over `(ZMod q)ˣ` -/

/-- Modulus-averaged reduced-residue maximum discrepancy of `bilinearSeq α β (hyperbolicRegion U V
N)` across `1 ≤ q ≤ Q`. -/
noncomputable def bilinearProgressionDispersion (α β : ℕ → ℂ) (U V N Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, natModMaxDiscrepancy (bilinearSeq α β (hyperbolicRegion U V N)) (Icc 1 N) q

/-- Definitional unfolding of `bilinearProgressionDispersion`. -/
theorem bilinearProgressionDispersion_def (α β : ℕ → ℂ) (U V N Q : ℕ) :
    bilinearProgressionDispersion α β U V N Q = ∑ q ∈ Icc 1 Q, natModMaxDiscrepancy (bilinearSeq α
    β (hyperbolicRegion U V N)) (Icc 1 N) q := rfl

/-- At `Q = 0`, `bilinearProgressionDispersion` vanishes. -/
@[simp] theorem bilinearProgressionDispersion_zero_Q (α β : ℕ → ℂ) (U V N : ℕ) :
    bilinearProgressionDispersion α β U V N 0 = 0 := by simp [bilinearProgressionDispersion_def]

/-- At `Q = 1`, `bilinearProgressionDispersion` vanishes since modulus `1` has zero discrepancy. -/
@[simp] theorem bilinearProgressionDispersion_one_Q (α β : ℕ → ℂ) (U V N : ℕ) :
    bilinearProgressionDispersion α β U V N 1 = 0 := by
  rw [bilinearProgressionDispersion_def, Icc_self, sum_singleton, natModMaxDiscrepancy_one]

/-- At `N = 0`, `bilinearProgressionDispersion` vanishes. -/
@[simp] theorem bilinearProgressionDispersion_zero_N (α β : ℕ → ℂ) (U V Q : ℕ) :
    bilinearProgressionDispersion α β U V 0 Q = 0 := by
  rw [bilinearProgressionDispersion_def]
  refine sum_eq_zero fun q hq ↦ ?_
  have hne : NeZero q := ⟨Nat.pos_iff_ne_zero.mp (mem_Icc.mp hq).1⟩
  rw [natModMaxDiscrepancy_eq_maxClassDiscrepancy]
  refine le_antisymm (maxClassDiscrepancy_le _ _ q le_rfl fun u ↦ ?_) (maxClassDiscrepancy_nonneg _
    _ q)
  rw [classDiscrepancy_def, classSum_def, coprimeTotal_def]
  simp

/-- Nonnegativity of `bilinearProgressionDispersion`. -/
theorem bilinearProgressionDispersion_nonneg (α β : ℕ → ℂ) (U V N Q : ℕ) : 0 ≤
    bilinearProgressionDispersion α β U V N Q := by
  rw [bilinearProgressionDispersion_def]
  exact sum_nonneg fun _ _ ↦ by
    rw [natModMaxDiscrepancy_def]
    exact NNReal.coe_nonneg _

/-- Exact pointwise identification on `1 ≤ n ≤ N` between Vaughan's Type II convolution
`mangoldtHigh U * typeIIKernel V` and `bilinearSeq` on `hyperbolicRegion U V N`. -/
theorem vaughanTypeII_eq_bilinearSeq_on_Icc (U V N : ℕ) {n : ℕ} (hn : n ∈ Icc 1 N) :
    (((mangoldtHigh (U : ℝ) * typeIIKernel (V : ℝ)) n : ℝ) : ℂ) = bilinearSeq (fun m ↦
    (ArithmeticFunction.vonMangoldt m : ℂ)) (fun k ↦ (typeIIKernel (V : ℝ) k : ℂ))
    (hyperbolicRegion U V N) n := by
  rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
  rw [ArithmeticFunction.mul_apply, bilinearSeq_def]
  push_cast
  have hset : (hyperbolicRegion U V N).filter (fun mk : ℕ × ℕ ↦ mk.1 * mk.2 = n) =
    n.divisorsAntidiagonal.filter (fun mk : ℕ × ℕ ↦ U < mk.1 ∧ V < mk.2) := by
    ext ⟨m, k⟩
    simp only [mem_filter, mem_hyperbolicRegion, Nat.mem_divisorsAntidiagonal]
    exact ⟨fun ⟨⟨hUm, hVk, _⟩, hmk⟩ ↦ ⟨⟨hmk, by omega⟩, hUm, hVk⟩,
      fun ⟨⟨hmk, _⟩, hUm, hVk⟩ ↦ ⟨⟨hUm, hVk, hmk ▸ hnN⟩, hmk⟩⟩
  rw [hset, ← sum_filter_add_sum_filter_not n.divisorsAntidiagonal (fun mk : ℕ × ℕ ↦ U < mk.1 ∧ V <
    mk.2)]
  have hzero : ∑ x ∈ n.divisorsAntidiagonal.filter (fun mk : ℕ × ℕ ↦ ¬ (U < mk.1 ∧ V < mk.2)),
    (mangoldtHigh (U : ℝ) x.1 : ℂ) * (typeIIKernel (V : ℝ) x.2 : ℂ) = 0 := sum_eq_zero fun mk hmk ↦
    by
      have hnot := (mem_filter.mp hmk).2
      by_cases hU_lt : U < mk.1
      · rw [typeIIKernel_eq_zero_of_le (by exact_mod_cast (by omega : mk.2 ≤ V)),
          Complex.ofReal_zero, mul_zero]
      · rw [mangoldtHigh_apply, ite_eq_right (by exact_mod_cast hU_lt), Complex.ofReal_zero,
          zero_mul]
  rw [hzero, add_zero]
  exact sum_congr rfl fun mk hmk ↦ by
    rw [mangoldtHigh_apply, ite_eq_left (by exact_mod_cast (mem_filter.mp hmk).2.1)]

/-- Outer-quotient `1 ≤ r ≤ Q` and inner large-conductor `Q₀ < d ≤ Q / r` primitive-character
dispersion majorant for hyperbolic Type II bilinear sums. -/
noncomputable def largeConductorBilinearDispersion (α β : ℕ → ℂ) (U V N Q₀ Q : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 Q, (1 / (r.totient : ℝ)) * ∑ d ∈ Ioc Q₀ (Q / r), (1 / (d.totient : ℝ)) * ∑ ψ ∈ (univ
    : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive, ‖bilinearTwistedSum
    (coprimeRestrict α r) (coprimeRestrict β r) (hyperbolicRegion U V N) ψ‖

/-- Definitional unfolding of `largeConductorBilinearDispersion`. -/
theorem largeConductorBilinearDispersion_def (α β : ℕ → ℂ) (U V N Q₀ Q : ℕ) :
    largeConductorBilinearDispersion α β U V N Q₀ Q = ∑ r ∈ Icc 1 Q, (1 / (r.totient : ℝ)) * ∑ d ∈
    Ioc Q₀ (Q / r), (1 / (d.totient : ℝ)) * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
    DirichletCharacter.IsPrimitive, ‖bilinearTwistedSum (coprimeRestrict α r) (coprimeRestrict β r)
    (hyperbolicRegion U V N) ψ‖ := rfl

/-- At `Q = 0`, `largeConductorBilinearDispersion` vanishes. -/
@[simp] theorem largeConductorBilinearDispersion_zero_Q (α β : ℕ → ℂ) (U V N Q₀ : ℕ) :
    largeConductorBilinearDispersion α β U V N Q₀ 0 = 0 := by
  simp [largeConductorBilinearDispersion_def]

/-- When `Q = Q₀`, `largeConductorBilinearDispersion` vanishes. -/
@[simp] theorem largeConductorBilinearDispersion_self (α β : ℕ → ℂ) (U V N Q₀ : ℕ) :
    largeConductorBilinearDispersion α β U V N Q₀ Q₀ = 0 := by
  rw [largeConductorBilinearDispersion_def]
  exact sum_eq_zero fun r _ ↦ by rw [Ioc_eq_empty_of_le (Nat.div_le_self Q₀ r), sum_empty, mul_zero]

/-- Nonnegativity of `largeConductorBilinearDispersion`. -/
theorem largeConductorBilinearDispersion_nonneg (α β : ℕ → ℂ) (U V N Q₀ Q : ℕ) : 0 ≤
    largeConductorBilinearDispersion α β U V N Q₀ Q := by
  rw [largeConductorBilinearDispersion_def]
  exact sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ mul_nonneg
    (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- At `Q₀ = 1`, `bilinearProgressionDispersion` is bounded (`≤`) by
`largeConductorBilinearDispersion`. -/
theorem bilinearProgressionDispersion_le_largeConductor_at_one (α β : ℕ → ℂ) (U V N Q : ℕ) :
    bilinearProgressionDispersion α β U V N Q ≤ largeConductorBilinearDispersion α β U V N 1 Q
    := by
  have hPS : ∀ mk ∈ hyperbolicRegion U V N, mk.1 * mk.2 ∈ Icc 1 N := fun mk hmk ↦ by
    rcases mem_hyperbolicRegion.mp hmk with ⟨hU, hV, hle⟩
    exact mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), hle⟩
  rw [bilinearProgressionDispersion_def, largeConductorBilinearDispersion_def]
  refine (sum_Icc_natModMaxDiscrepancy_bilinearSeq_le α β (hyperbolicRegion U V N) (Icc 1 N) hPS
    Q).trans_eq (sum_congr rfl fun r _ ↦ congrArg ((1 / (r.totient : ℝ)) * ·) ?_)
  have hset : Icc 2 (Q / r) = Ioc 1 (Q / r) := by
    ext d
    simp only [mem_Icc, mem_Ioc]
    omega
  exact sum_congr hset fun d _ ↦ congrArg ((1 / (d.totient : ℝ)) * ·)
    (sum_congr (filter_prim_eq d _ _) fun _ _ ↦ rfl)

/-- Dyadic `m`-shell decomposition of the inner sum of `largeConductorBilinearDispersion`. -/
theorem sum_Ioc_primitive_bilinearTwistedSum_le_sum_shells (α β : ℕ → ℂ) {U : ℕ} (hU : 1 ≤ U) (V N
    Q₀ B : ℕ) : (∑ d ∈ Ioc Q₀ B, (1 / (d.totient : ℝ)) * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ
    d)).filter DirichletCharacter.IsPrimitive, ‖bilinearTwistedSum α β (hyperbolicRegion U V N) ψ‖)
    ≤ ∑ i ∈ range (Nat.log 2 N + 1), hyperbolicShellCharDispersion α β (dyadicScale U i) V N Q₀ B
    := by
  refine (sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum (g := fun ψ :
    DirichletCharacter ℂ d ↦ ∑ i ∈ range (Nat.log 2 N + 1), ‖∑ m ∈ Ioc (dyadicScale U i) (2 *
    dyadicScale U i), ∑ k ∈ (Ioc V (N / dyadicScale U i)).filter (fun k ↦ m * k ≤ N), α m * β k * ψ
    ((m * k : ℕ) : ZMod d)‖) fun ψ _ ↦ ?_) (by positivity)).trans_eq ?_
  · rw [bilinearTwistedSum_def, sum_hyperbolicRegion_eq_sum_dyadicScale hU V N (fun m k ↦ α m * β k
      * ψ ((m * k : ℕ) : ZMod d))]
    exact (norm_sum_le _ _).trans_eq
      (sum_congr rfl fun _ _ ↦ by rw [dyadicShell_eq_Ioc_dyadicScale])
  · simp_rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ _)).filter _), mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hyperbolicShellCharDispersion_def]
    exact sum_congr rfl fun d _ ↦ by rw [← mul_sum, one_div]

/-- **Master General Large-Conductor Type II Bilinear Dispersion Theorem**. -/
theorem largeConductorBilinearDispersion_le_majorant {α β : ℕ → ℂ} {U V N Q₀ : ℕ} (Q : ℕ) {x Cα Cβ
    : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hQ₀ : 1 ≤ Q₀) (hNx : (N : ℝ) ≤ x) (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ)
    (hα : ∀ i ∈ range (Nat.log 2 N + 1), dyadicScale U i ≤ N → (∑ m ∈ Ioc (dyadicScale U i) (2 *
    dyadicScale U i), ‖α m‖ ^ 2) ≤ Cα * ((dyadicScale U i : ℕ) : ℝ)) (hβ : ∀ i ∈ range (Nat.log 2 N
    + 1), (∑ k ∈ Ioc V (N / dyadicScale U i), ‖β k‖ ^ 2) ≤ Cβ * ((N / dyadicScale U i : ℕ) : ℝ)) :
    largeConductorBilinearDispersion α β U V N Q₀ Q ≤ 48 * (Real.log (Q : ℝ) + 1) * ((Nat.log 2 N +
    1 : ℕ) : ℝ) * (dyadicDepth N : ℝ) * Real.sqrt (Cα * Cβ) * dyadicConductorMajorant (Q₀ : ℝ) (Q :
    ℝ) x (U : ℝ) (V : ℝ) (Nat.log 2 (Q / Q₀) + 1) := by
  let Maj := dyadicConductorMajorant (Q₀ : ℝ) (Q : ℝ) x (U : ℝ) (V : ℝ) (Nat.log 2 (Q / Q₀) + 1)
  have hx_nn : 0 ≤ x := (Nat.cast_nonneg N).trans hNx
  have hMaj_nn : 0 ≤ Maj := by
    dsimp [Maj]
    rw [dyadicConductorMajorant_def]
    positivity
  rw [largeConductorBilinearDispersion_def]
  refine (sum_le_sum (g := fun r : ℕ ↦ (1 / (r.totient : ℝ)) * (4 * ((Nat.log 2 N + 1 : ℕ) : ℝ) *
    (dyadicDepth N : ℝ) * Real.sqrt (Cα * Cβ) * Maj)) fun r _ ↦ mul_le_mul_of_nonneg_left ?_
    (by positivity)).trans ?_
  · refine (sum_Ioc_primitive_bilinearTwistedSum_le_sum_shells (coprimeRestrict α r)
      (coprimeRestrict β r) hU V N Q₀ (Q / r)).trans ((sum_le_sum (g := fun _ ↦ 4 * (dyadicDepth N
      : ℝ) * Real.sqrt (Cα * Cβ) * Maj) fun i hi ↦ ?_).trans_eq (by
          rw [sum_const, card_range, nsmul_eq_mul]
          ring))
    let Mi : ℕ := dyadicScale U i
    by_cases hMiN : Mi ≤ N
    · have hUMi : U ≤ Mi := by
        rw [show Mi = U * 2 ^ i from dyadicScale_def U i]
        exact Nat.le_mul_of_pos_right U (pow_pos Nat.zero_lt_two i)
      have hdepth_r : (dyadicDepth (N / Mi) : ℝ) ≤ (dyadicDepth N : ℝ) := by
        rw [dyadicDepth_def, dyadicDepth_def]
        exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right
          (Nat.div_le_self N Mi) 1)) 1
      exact (hyperbolicShellCharDispersion_mono_right _ _ Mi V N Q₀ (Nat.div_le_self Q r)).trans
        ((hyperbolicShellCharDispersion_le_dyadicConductorMajorant Q hU hV hUMi hQ₀ hNx hCα hCβ
        ((sum_norm_coprimeRestrict_sq_le α _ r).trans (hα i hi hMiN))
        ((sum_norm_coprimeRestrict_sq_le β _ r).trans (hβ i hi))).trans (by gcongr))
    · rw [shell_eq_zero_of_div_le _ _ Q₀ (Q / r) ((Nat.div_eq_of_lt (by omega : N < Mi)).le.trans
        (Nat.zero_le V))]
      positivity
  · rw [← sum_mul]
    have hrec : ∑ r ∈ Icc 1 Q, 1 / (r.totient : ℝ) ≤ 12 * (Real.log (Q : ℝ) + 1) := by
      simp_rw [one_div]
      rw [← recipTotientSum_def]
      exact recipTotientSum_le Q
    exact (mul_le_mul_of_nonneg_right hrec (by positivity)).trans_eq (by ring)

private lemma log_four_and_exp_two : Real.log 4 + 4 ≤ 6 ∧ (4 : ℝ) ≤ Real.exp 2 := by
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hl4 : Real.log 4 ≤ 2 := by
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) he2
  exact ⟨by linarith, he2⟩

private lemma natLog_succ_le_three_mul_log {M : ℕ} {x : ℝ} (hx : 3 ≤ x) (hMx : (M : ℝ) ≤ x) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  rcases Nat.eq_zero_or_pos M with rfl | hpos
  · simp only [Nat.log_zero_right, zero_add, Nat.cast_one]
    linarith
  · have hst := dyadic_step_bound_of_pow_le le_rfl (one_mul ((2 : ℝ) ^ Nat.log 2 M) ▸
      ((by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne' : (2 : ℝ) ^ Nat.log 2 M ≤ (M : ℝ)).trans
        hMx))
    push_cast
    linarith

/-- **Explicit Unconditional Large-Conductor Vaughan Type II Dispersion Bound** (`L = 5`). -/
theorem vaughanTypeII_largeConductorDispersion_le_envelope {U V N Q₀ M_Q : ℕ} {x Q : ℝ} (hU : 1 ≤
    U) (hV : 1 ≤ V) (hQ₀ : 1 ≤ Q₀) (hx : 3 ≤ x) (hN_eq : N = ⌊x⌋₊) (hMQ_le : (M_Q : ℝ) ≤ Q) (hQx :
    Q ≤ x) : largeConductorBilinearDispersion (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) (fun
    k ↦ (typeIIKernel (V : ℝ) k : ℂ)) U V N Q₀ M_Q ≤ 276480 * typeIIEnvelope x Q (Q₀ : ℝ) (U : ℝ)
    (V : ℝ) 5 := by
  have hNx : (N : ℝ) ≤ x := hN_eq ▸ Nat.floor_le (by linarith)
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  rcases eq_or_lt_of_le (Nat.zero_le M_Q) with rfl | hMQ_pos
  · rw [largeConductorBilinearDispersion_zero_Q, typeIIEnvelope_def]
    have hQ0 : 0 ≤ Q := (Nat.cast_nonneg 0).trans hMQ_le
    positivity
  · have hmain := largeConductorBilinearDispersion_le_majorant (Cα := 24 * Real.log x) (Cβ := 8 *
      (Real.log x) ^ 3) M_Q hU hV hQ₀ hNx (by positivity) (by positivity) (fun i _ hMiN ↦ by
        let Mi : ℕ := dyadicScale U i
        have hMi1 : 1 ≤ Mi := dyadicScale_pos hU i
        have hMi_r : (Mi : ℝ) ≤ x := (by exact_mod_cast hMiN : (Mi : ℝ) ≤ (N : ℝ)).trans hNx
        have h2Mi : ((2 * Mi : ℕ) : ℝ) ≤ x ^ 2 := by
          push_cast
          nlinarith
        have hl2 := log_add_le_two_mul_log _ x (by exact_mod_cast (by omega : 1 ≤ 2 * Mi)) h2Mi
        have hc6 := log_four_and_exp_two.1
        have hlnn : 0 ≤ Real.log ((2 * Mi : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * Mi))
        rw [show (∑ m ∈ Ioc Mi (2 * Mi), ‖(ArithmeticFunction.vonMangoldt m : ℂ)‖ ^ 2) = ∑ m ∈ Ioc
          Mi (2 * Mi), (ArithmeticFunction.vonMangoldt m) ^ 2 from
            sum_congr rfl fun _ _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]]
        exact (sum_Ioc_vonMangoldt_sq_le hMi1).trans
          (((by gcongr : _ ≤ 6 * (2 * (Mi : ℝ)) * (2 * Real.log x))).trans_eq (by ring)))
      (fun i _ ↦ by
        let Ki : ℕ := N / dyadicScale U i
        rcases Nat.eq_zero_or_pos Ki with hKi0 | hKi1
        · dsimp only [Ki] at hKi0
          simp [hKi0]
        · have hsub : Ioc V Ki ⊆ Icc 1 Ki := fun k hk ↦ mem_Icc.mpr ⟨Nat.succ_le_of_lt
            (lt_of_le_of_lt (Nat.zero_le V) (mem_Ioc.mp hk).1), (mem_Ioc.mp hk).2⟩
          have hle2 := sum_Icc_sq_le_of_abs_le_divisorCount hKi1 fun k _ ↦ by
            rw [divisorCount_def]
            exact abs_typeIIKernel_le_divisors_card (V : ℝ) k
          have hKi_x : (Ki : ℝ) ≤ x :=
            (by exact_mod_cast Nat.div_le_self N _ : (Ki : ℝ) ≤ (N : ℝ)).trans hNx
          have h1log : 1 + Real.log (Ki : ℝ) ≤ 2 * Real.log x := by
            linarith [Real.log_le_log (Nat.cast_pos.mpr hKi1) hKi_x]
          have h1log_nn : 0 ≤ 1 + Real.log (Ki : ℝ) := by
            linarith [Real.log_nonneg (by exact_mod_cast hKi1 : (1 : ℝ) ≤ (Ki : ℝ))]
          exact (((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans_eq
            (sum_congr rfl fun _ _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])).trans
              hle2).trans ((by gcongr : _ ≤ (Ki : ℝ) * (2 * Real.log x) ^ 3).trans_eq (by ring)))
    have hlogQ1 : Real.log (M_Q : ℝ) + 1 ≤ 2 * Real.log x := by
      linarith [Real.log_le_log (Nat.cast_pos.mpr hMQ_pos) (hMQ_le.trans hQx)]
    have hI_le := natLog_succ_le_three_mul_log hx hNx
    have hN1_x2 : ((N + 1 : ℕ) : ℝ) ≤ x ^ 2 := by
      push_cast
      nlinarith
    have hD_le : (dyadicDepth N : ℝ) ≤ 6 * Real.log x := by
      rw [dyadicDepth_def]
      have hd := natLog_succ_le_three_mul_log (by nlinarith : (3 : ℝ) ≤ x ^ 2) hN1_x2
      rw [Real.log_pow, Nat.cast_ofNat] at hd
      linarith
    have hsqrt_C : Real.sqrt (24 * Real.log x * (8 * (Real.log x) ^ 3)) ≤ 14 * (Real.log x) ^ 2 :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((Real.log x) ^ 2)])).trans_eq
        (Real.sqrt_sq (by positivity))
    have hJ_le := natLog_succ_le_three_mul_log hx
      ((by exact_mod_cast Nat.div_le_self M_Q Q₀ : ((M_Q / Q₀ : ℕ) : ℝ) ≤ (M_Q : ℝ)).trans
        (hMQ_le.trans hQx))
    have hMaj_le : dyadicConductorMajorant (Q₀ : ℝ) (M_Q : ℝ) x (U : ℝ) (V : ℝ) (Nat.log 2 (M_Q /
      Q₀) + 1) ≤ 3 * (2 * (x / (Q₀ : ℝ)) + Real.log x * (x / Real.sqrt (U : ℝ) + x / Real.sqrt (V :
      ℝ)) + 2 * Q * Real.sqrt x) := by
      rw [dyadicConductorMajorant_def]
      have hQ_pos : 0 ≤ Q := (Nat.cast_nonneg M_Q).trans hMQ_le
      have hQ_term : 2 * (M_Q : ℝ) * Real.sqrt x ≤ 2 * Q * Real.sqrt x := by gcongr
      have hJ_term := mul_le_mul_of_nonneg_right hJ_le
        (by positivity : 0 ≤ x / Real.sqrt (U : ℝ) + x / Real.sqrt (V : ℝ))
      linarith [show 0 ≤ x / (Q₀ : ℝ) by positivity, show 0 ≤ Q * Real.sqrt x by positivity]
    have hMaj_nn : 0 ≤ dyadicConductorMajorant (Q₀ : ℝ) (M_Q : ℝ) x (U : ℝ) (V : ℝ) (Nat.log 2 (M_Q
      / Q₀) + 1) := by
      rw [dyadicConductorMajorant_def]
      positivity
    have hnn_lq : 0 ≤ Real.log (M_Q : ℝ) + 1 := add_nonneg (Real.log_nonneg
      (by exact_mod_cast hMQ_pos)) zero_le_one
    have hpref : 48 * (Real.log (M_Q : ℝ) + 1) * ((Nat.log 2 N + 1 : ℕ) : ℝ) * (dyadicDepth N : ℝ)
      * Real.sqrt (24 * Real.log x * (8 * (Real.log x) ^ 3)) ≤ 92160 * (Real.log x) ^ 5 :=
      ((by gcongr : _ ≤ 48 * (2 * Real.log x) * (3 * Real.log x) * (6 * Real.log x) *
        (14 * (Real.log x) ^ 2))).trans (by linarith [show 0 ≤ (Real.log x) ^ 5 by positivity])
    refine hmain.trans ((mul_le_mul hpref hMaj_le hMaj_nn (by positivity)).trans_eq ?_)
    rw [typeIIEnvelope_def, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring

/-! ### Section 3: Complete Vaughan–Davenport Assembly of Bombieri–Vinogradov -/

private lemma natModMaxDiscrepancy_nonneg (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) : 0 ≤
    natModMaxDiscrepancy f S q := by
  rw [natModMaxDiscrepancy_def]
  exact NNReal.coe_nonneg _

private lemma natModMaxDiscrepancy_ofReal_le_of_pairwise {f : ℕ → ℝ} {N q : ℕ} (hq : 1 ≤ q) {B : ℝ}
    (hB : 0 ≤ B) (hpair : ∀ u v : (ZMod q)ˣ, |progressionSum f N q (u : ZMod q) - progressionSum f
    N q (v : ZMod q)| ≤ B) : natModMaxDiscrepancy (fun n ↦ (f n : ℂ)) (Icc 1 N) q ≤ B := by
  have hne : NeZero q := ⟨by omega⟩
  rw [natModMaxDiscrepancy_eq_maxClassDiscrepancy]
  refine maxClassDiscrepancy_le _ _ q hB fun u ↦ ?_
  rw [← ofReal_realClassDiscrepancy, Complex.norm_real, Real.norm_eq_abs, realClassDiscrepancy_def,
    realClassSum_def, ← progressionSum_def]
  have hct : realCoprimeTotal f (Icc 1 N) q / (q.totient : ℝ) = coprimeAvg q (progressionSum f N q)
    := by
    rw [realCoprimeTotal_def, coprimeAvg_progressionSum_eq, div_eq_inv_mul]
    refine congrArg ((q.totient : ℝ)⁻¹ * ·) (sum_congr (ext fun n ↦ ?_) fun _ _ ↦ rfl)
    simp only [mem_filter, isUnit_natCast_zmod_iff_coprime]
  rw [hct]
  exact abs_sub_coprimeAvg_le q (progressionSum f N q) (u : ZMod q) (hpair u)

private lemma natModMaxDiscrepancy_four_part_le {f f₀ f₁ f₂ f₃ : ℕ → ℂ} {S : Finset ℕ} {q : ℕ} (hq
    : 1 ≤ q) (hpt : ∀ n ∈ S, f n = f₀ n + f₁ n - f₂ n + f₃ n) : natModMaxDiscrepancy f S q ≤
    natModMaxDiscrepancy f₀ S q + natModMaxDiscrepancy f₁ S q + natModMaxDiscrepancy f₂ S q +
    natModMaxDiscrepancy f₃ S q := by
  have hne : NeZero q := ⟨by omega⟩
  simp only [natModMaxDiscrepancy_eq_maxClassDiscrepancy]
  refine maxClassDiscrepancy_le _ _ q (add_nonneg (add_nonneg (add_nonneg
    (maxClassDiscrepancy_nonneg _ _ q) (maxClassDiscrepancy_nonneg _ _ q))
    (maxClassDiscrepancy_nonneg _ _ q)) (maxClassDiscrepancy_nonneg _ _ q)) fun u ↦ ?_
  have hcd : classDiscrepancy f S q u = classDiscrepancy f₀ S q u + classDiscrepancy f₁ S q u -
    classDiscrepancy f₂ S q u + classDiscrepancy f₃ S q u := by
    simp only [classDiscrepancy_def, classSum_def, coprimeTotal_eq_sum_filter_coprime]
    rw [sum_congr rfl fun n hn ↦ hpt n (mem_filter.mp hn).1, sum_congr rfl fun n hn ↦ hpt n
      (mem_filter.mp hn).1, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
      sum_sub_distrib, sum_add_distrib]
    ring
  rw [hcd]
  linarith [norm_add_le (classDiscrepancy f₀ S q u + classDiscrepancy f₁ S q u - classDiscrepancy
    f₂ S q u) (classDiscrepancy f₃ S q u), norm_sub_le (classDiscrepancy f₀ S q u +
    classDiscrepancy f₁ S q u) (classDiscrepancy f₂ S q u), norm_add_le (classDiscrepancy f₀ S q u)
    (classDiscrepancy f₁ S q u), norm_classDiscrepancy_le_maxClassDiscrepancy f₀ S q u,
    norm_classDiscrepancy_le_maxClassDiscrepancy f₁ S q u,
    norm_classDiscrepancy_le_maxClassDiscrepancy f₂ S q u,
    norm_classDiscrepancy_le_maxClassDiscrepancy f₃ S q u]

/-- **Unconditional Type 0 + Type I Progression Discrepancy Bound** over `1 ≤ q ≤ M_Q`. -/
theorem vaughan_typeI_discrepancy_sum_le {U V M_Q : ℕ} {x : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hx : 3 ≤
    x) (hMQx : (M_Q : ℝ) ≤ x) : ∑ q ∈ Icc 1 M_Q, (natModMaxDiscrepancy (fun n ↦ (mangoldtLow (U :
    ℝ) n : ℂ)) (Icc 1 ⌊x⌋₊) q + natModMaxDiscrepancy (fun n ↦ (((moebiusLow (V : ℝ) *
    ArithmeticFunction.log) n : ℝ) : ℂ)) (Icc 1 ⌊x⌋₊) q + natModMaxDiscrepancy (fun n ↦
    (((typeIKernel (U : ℝ) (V : ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ))
    (Icc 1 ⌊x⌋₊) q) ≤ (M_Q : ℝ) * (6 * (U : ℝ) + 4 * (V : ℝ) * Real.log x + (U : ℝ) * (V : ℝ) *
    Real.log (((U * V : ℕ) : ℝ) + 1)) := by
  have hx0 : 0 ≤ x := by linarith
  have hlogx1 : 1 < Real.log x := one_lt_log_of_three_le hx
  refine (sum_le_sum (g := fun _ ↦ 6 * (U : ℝ) + 4 * (V : ℝ) * Real.log x + (U : ℝ) * (V : ℝ) *
    Real.log (((U * V : ℕ) : ℝ) + 1)) fun q hq ↦ ?_).trans_eq
    (by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
  rcases mem_Icc.mp hq with ⟨hq1, hqM⟩
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine natModMaxDiscrepancy_ofReal_le_of_pairwise hq1 (by positivity) fun u v ↦ ?_
    have hnn : ∀ n, 0 ≤ mangoldtLow (U : ℝ) n := fun n ↦ by
      rw [mangoldtLow_def]
      exact truncLe_nonneg (U : ℝ) (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg) n
    have hbd : ∀ w : (ZMod q)ˣ, 0 ≤ progressionSum (mangoldtLow (U : ℝ)) ⌊x⌋₊ q (w : ZMod q) ∧
      progressionSum (mangoldtLow (U : ℝ)) ⌊x⌋₊ q (w : ZMod q) ≤ 6 * (U : ℝ) := fun w ↦ by
      refine ⟨progressionSum_nonneg fun n _ _ ↦ hnn n, ?_⟩
      let Fw := (Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ZMod q) = (w : ZMod q))
      rw [progressionSum_def, ← sum_filter_add_sum_filter_not Fw (fun n : ℕ ↦ n ≤ U)]
      have hz : ∑ n ∈ Fw.filter (fun n : ℕ ↦ ¬ n ≤ U), mangoldtLow (U : ℝ) n = 0 := sum_eq_zero fun
        n hn ↦ by
          rw [mangoldtLow_apply, ite_eq_right (by exact_mod_cast (mem_filter.mp hn).2)]
      rw [hz, add_zero]
      have hsub : Fw.filter (fun n : ℕ ↦ n ≤ U) ⊆ Icc 1 U := fun n hn ↦ mem_Icc.mpr ⟨(mem_Icc.mp
        (mem_filter.mp (mem_filter.mp hn).1).1).1, (mem_filter.mp hn).2⟩
      exact (((sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hnn n).trans ((sum_le_sum (g :=
        ArithmeticFunction.vonMangoldt) fun n _ ↦ by
          rw [mangoldtLow_def]
          exact truncLe_le_self (U : ℝ) (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg) n).trans_eq
          (mangoldtEnergyL1_def U).symm)).trans ((mangoldtEnergyL1_le_linear U).trans
            (mul_le_mul_of_nonneg_right log_four_and_exp_two.1 (Nat.cast_nonneg U))))
    exact abs_le.mpr ⟨by linarith [(hbd u).1, (hbd v).2], by linarith [(hbd u).2, (hbd v).1]⟩
  · refine natModMaxDiscrepancy_ofReal_le_of_pairwise hq1 (by positivity) fun u v ↦ ?_
    have hsupp : ∀ m : ℕ, V < m → moebiusLow (V : ℝ) m = 0 := fun m hm ↦ by
      rw [moebiusLow_apply, ite_eq_right (not_le.mpr (by exact_mod_cast hm))]
    have hsum_V : ∑ m ∈ (Icc 1 V).filter (·.Coprime q), |moebiusLow (V : ℝ) m| ≤ (V : ℝ) := by
      refine ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _).trans
        (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun m _ ↦ ?_)).trans_eq (by simp)
      rw [moebiusLow_apply]
      split_ifs
      · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      · simp
    have hqx : (q : ℝ) ≤ x := (by exact_mod_cast hqM : (q : ℝ) ≤ (M_Q : ℝ)).trans hMQx
    have hlog_xq := log_add_le_two_mul_log (x + (q : ℝ) + 2) x (by linarith) (by nlinarith)
    have hlog_nn : 0 ≤ Real.log (x + (q : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
    exact (abs_progressionSum_mul_log_sub_le hq1 hx0 u.isUnit v.isUnit hsupp).trans
      ((by gcongr : _ ≤ 2 * (2 * Real.log x) * (V : ℝ)).trans_eq (by ring))
  · have hlnn : 0 ≤ Real.log (((U * V : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (U * V)])
    refine natModMaxDiscrepancy_ofReal_le_of_pairwise hq1 (mul_nonneg (by positivity) hlnn) fun u v
      ↦ ?_
    have hsupp : ∀ m : ℕ, U * V < m → typeIKernel (U : ℝ) (V : ℝ) m = 0 := fun _ hm ↦
      typeIKernel_natCast_eq_zero_of_gt hm
    rw [progressionSum_mul_zeta_eq_typeIUnweightedProg hx0 u.isUnit hsupp,
      progressionSum_mul_zeta_eq_typeIUnweightedProg hx0 v.isUnit hsupp]
    exact (abs_typeIUnweightedProg_sub_le _ x (U * V) q u v hq1).trans
      (((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _).trans
      (sum_le_sum (g := fun _ ↦ Real.log (((U * V : ℕ) : ℝ) + 1)) fun m hm ↦
      (abs_typeIKernel_le_log (U : ℝ) (V : ℝ) m).trans (Real.log_le_log (Nat.cast_pos.mpr
      (mem_Icc.mp hm).1)
              (by exact_mod_cast Nat.le_succ_of_le (mem_Icc.mp hm).2)))).trans_eq
        (by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul]))

/-- **Non-Principal Character Sum Control via Progression Discrepancy**: for `χ ≠ 1` mod `q`,
`‖twistedSum g S χ‖ ≤ φ(q) * natModMaxDiscrepancy g S q`. -/
theorem norm_twistedSum_le_totient_mul_natModMaxDiscrepancy (g : ℕ → ℂ) (S : Finset ℕ) {q : ℕ}
    [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : ‖twistedSum g S χ‖ ≤ (q.totient : ℝ) *
    natModMaxDiscrepancy g S q := by
  have hzero : ∑ u : (ZMod q)ˣ, (coprimeTotal g S q / (q.totient : ℂ)) * χ (u : ZMod q) = 0 := by
    rw [← mul_sum, sum_units_char_eq, ite_eq_right hχ, mul_zero]
  have hcent : twistedSum g S χ = ∑ u : (ZMod q)ˣ, classDiscrepancy g S q u * χ (u : ZMod q) := by
    rw [twistedSum_eq_sum_units_classSum, ← sub_zero (∑ u : (ZMod q)ˣ, _), ← hzero, ←
      sum_sub_distrib]
    exact sum_congr rfl fun u _ ↦ by rw [classDiscrepancy_def, sub_mul]
  rw [hcent, natModMaxDiscrepancy_eq_maxClassDiscrepancy]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ maxClassDiscrepancy g S q) fun u _ ↦
    ?_).trans_eq (by rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]))
  rw [norm_mul, norm_char_apply_of_isUnit χ u.isUnit, mul_one]
  exact norm_classDiscrepancy_le_maxClassDiscrepancy g S q u

private lemma card_small_conductor_chars_le (q Q₀ : ℕ) [NeZero q] : (((univ : Finset
    (DirichletCharacter ℂ q)).filter (fun χ ↦ 1 < χ.conductor ∧ χ.conductor ≤ Q₀)).card : ℝ) ≤ 2 *
    (Q₀ : ℝ) ^ 2 := by
  classical
  let prim (d : ℕ) := (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  have hcard_d : ∀ d : ℕ, 1 ≤ d → ((prim d).card : ℝ) ≤ 2 * (d : ℝ) := fun d hd1 ↦ by
    have hne_d : NeZero d := ⟨by omega⟩
    have h1 : ((prim d).card : ℝ) ≤ ∑ χ : DirichletCharacter ℂ d, ‖charPoly (fun _ ↦ 1) 0 1 χ‖ ^ 2
      := by
      simp_rw [charPoly_one_length, zero_add, Nat.cast_one, map_one, mul_one, norm_one, one_pow]
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_le _ _
    have hb := single_modulus_bessel_bound (fun _ ↦ 1) 0 1 (q := d)
    rw [show ∑ n ∈ Ioc 0 (0 + 1), ‖(1 : ℂ)‖ ^ 2 = 1 by simp, mul_one] at hb
    have h1d : (1 : ℝ) / (d : ℝ) + 1 ≤ 2 := by
      linarith [(one_div_le_one_div_of_le zero_lt_one
        (by exact_mod_cast hd1 : (1 : ℝ) ≤ (d : ℝ))).trans_eq one_div_one]
    exact h1.trans (hb.trans (by
      nlinarith [Nat.cast_nonneg (α := ℝ) d.totient,
        (by exact_mod_cast Nat.totient_le d : (d.totient : ℝ) ≤ (d : ℝ))]))
  have hset : (univ.erase (1 : DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≤ Q₀) = (univ :
    Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ 1 < χ.conductor ∧ χ.conductor ≤ Q₀) := by
    ext χ
    simp [mem_filter, mem_erase, ne_one_iff_one_lt_conductor]
  rw [show (((univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ 1 < χ.conductor ∧ χ.conductor
    ≤ Q₀)).card : ℝ) = ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), if χ.conductor ≤ Q₀ then (1 :
    ℝ) else 0 by
    rw [← sum_filter, hset, sum_const, nsmul_eq_mul, mul_one]]
  rw [sum_nonprincipal_eq_sum_divisors_primitive q (fun χ ↦ if χ.conductor ≤ Q₀ then (1 : ℝ) else
    0) (fun d _ ↦ if d ≤ Q₀ then (1 : ℝ) else 0) (fun {d} _ ψ hψ ↦ by
      rw [DirichletCharacter.conductor_changeLevel, (DirichletCharacter.isPrimitive_def ψ).mp hψ])]
  have hinner : (∑ d ∈ q.divisors.erase 1, ∑ ψ ∈ @Finset.filter (DirichletCharacter ℂ d)
    DirichletCharacter.IsPrimitive (Classical.decPred _) univ, if d ≤ Q₀ then (1 : ℝ) else 0) = ∑ d
    ∈ (q.divisors.erase 1).filter (· ≤ Q₀), ((prim d).card : ℝ) := by
    refine (sum_congr rfl fun d _ ↦ ?_).trans (sum_filter _ _).symm
    split_ifs
    · rw [sum_const, nsmul_eq_mul, mul_one]
    · simp
  have hsub : (q.divisors.erase 1).filter (· ≤ Q₀) ⊆ Icc 1 Q₀ := fun d hd ↦ mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors (mem_of_mem_erase (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩
  refine (le_of_eq hinner).trans (((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg
    _).trans (sum_le_sum (g := fun _ ↦ 2 * (Q₀ : ℝ)) fun d hd ↦ (hcard_d d (mem_Icc.mp hd).1).trans
    (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (mem_Icc.mp hd).2) (by norm_num)))).trans_eq ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- **Master Vaughan–Davenport Progression Dispersion Decomposition**. -/
theorem vaughan_davenport_dispersion_decomposition (x Q : ℝ) (U V Q₀ : ℕ) : ∑ q ∈ Icc 1 ⌊Q⌋₊,
    natModMaxDiscrepancy (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (Icc 1 ⌊x⌋₊) q ≤
    smallConductorErrorSum x (Q₀ : ℝ) Q + (1 + 2 * (Q₀ : ℝ) ^ 2) * (∑ q ∈ Icc 1 ⌊Q⌋₊,
    (natModMaxDiscrepancy (fun n ↦ (mangoldtLow (U : ℝ) n : ℂ)) (Icc 1 ⌊x⌋₊) q +
    natModMaxDiscrepancy (fun n ↦ (((moebiusLow (V : ℝ) * ArithmeticFunction.log) n : ℝ) : ℂ)) (Icc
    1 ⌊x⌋₊) q + natModMaxDiscrepancy (fun n ↦ (((typeIKernel (U : ℝ) (V : ℝ) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ)) (Icc 1 ⌊x⌋₊) q)) +
    largeConductorBilinearDispersion (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) (fun k ↦
    (typeIIKernel (V : ℝ) k : ℂ)) U V ⌊x⌋₊ Q₀ ⌊Q⌋₊ := by
  classical
  let S : Finset ℕ := Icc 1 ⌊x⌋₊
  let F₀ : ℕ → ℂ := fun n ↦ (mangoldtLow (U : ℝ) n : ℂ)
  let F₁ : ℕ → ℂ := fun n ↦ (((moebiusLow (V : ℝ) * ArithmeticFunction.log) n : ℝ) : ℂ)
  let F₂ : ℕ → ℂ := fun n ↦ (((typeIKernel (U : ℝ) (V : ℝ) * (ArithmeticFunction.zeta :
    ArithmeticFunction ℝ)) n : ℝ) : ℂ)
  let α_II : ℕ → ℂ := fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)
  let β_II : ℕ → ℂ := fun k ↦ (typeIIKernel (V : ℝ) k : ℂ)
  let F_II : ℕ → ℂ := bilinearSeq α_II β_II (hyperbolicRegion U V ⌊x⌋₊)
  let E_I : ℕ → ℝ := fun q ↦ natModMaxDiscrepancy F₀ S q + natModMaxDiscrepancy F₁ S q +
    natModMaxDiscrepancy F₂ S q
  let E_sm : ℕ → ℝ := fun q ↦ (q.totient : ℝ)⁻¹ * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ
    q)).filter (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ (Q₀ : ℝ)), ‖∑ n ∈ S, α_II n * χ n‖
  let P : ℕ → ℕ → ℝ := fun r d ↦ if Q₀ < d then ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ
    d)).filter DirichletCharacter.IsPrimitive, ‖bilinearTwistedSum (coprimeRestrict α_II r)
    (coprimeRestrict β_II r) (hyperbolicRegion U V ⌊x⌋₊) ψ‖ else 0
  let E_lg : ℕ → ℝ := fun q ↦ if 2 ≤ q then (1 / (q.totient : ℝ)) * ∑ d ∈ q.divisors.erase 1, P (q
    / d) d else 0
  have hv_pt : ∀ n ∈ S, α_II n = F₀ n + F₁ n - F₂ n + F_II n := fun n hn ↦ by
    dsimp only [α_II]
    rw [vonMangoldt_apply_four_part (U : ℝ) (V : ℝ) n]
    push_cast
    rw [vaughanTypeII_eq_bilinearSeq_on_Icc U V ⌊x⌋₊ hn]
  have hstep1 : ∑ q ∈ Icc 1 ⌊Q⌋₊, natModMaxDiscrepancy α_II S q ≤ (∑ q ∈ Icc 1 ⌊Q⌋₊, E_I q) + ∑ q ∈
    Icc 1 ⌊Q⌋₊, natModMaxDiscrepancy F_II S q := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun q hq ↦ natModMaxDiscrepancy_four_part_le (mem_Icc.mp hq).1 hv_pt
  have hPS : ∀ mk ∈ hyperbolicRegion U V ⌊x⌋₊, mk.1 * mk.2 ∈ S := fun mk hmk ↦ by
    rcases mem_hyperbolicRegion.mp hmk with ⟨hU, hV, hle⟩
    exact mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), hle⟩
  have hq_bd : ∀ q ∈ Icc 1 ⌊Q⌋₊, natModMaxDiscrepancy F_II S q ≤ E_sm q + 2 * (Q₀ : ℝ) ^ 2 * E_I q
    + E_lg q := fun q hq ↦ by
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    rcases eq_or_lt_of_le hq1 with rfl | hq2
    · have hsm1 : 0 ≤ E_sm 1 := mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)
      dsimp only [E_I, E_lg]
      rw [natModMaxDiscrepancy_one, natModMaxDiscrepancy_one, natModMaxDiscrepancy_one,
        natModMaxDiscrepancy_one, ite_eq_right (by omega : ¬ 2 ≤ 1)]
      linarith
    · have hne : NeZero q := ⟨by omega⟩
      dsimp only [E_lg]
      rw [natModMaxDiscrepancy_eq_maxClassDiscrepancy, ite_eq_left (Nat.succ_le_of_lt hq2)]
      have hch := maxClassDiscrepancy_le_inv_totient_mul_sum_nonprincipal F_II S q
      rw [← sum_filter_add_sum_filter_not (univ.erase (1 : DirichletCharacter ℂ q)) (fun χ ↦
        χ.conductor ≤ Q₀), mul_add] at hch
      have hsm_set : (univ.erase (1 : DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≤ Q₀) =
        (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor :
        ℝ) ≤ (Q₀ : ℝ)) := by
        ext χ
        simp [mem_filter, mem_erase, ne_one_iff_one_lt_conductor]
      have hsm_pt : ∀ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor ≤
        Q₀), ‖twistedSum F_II S χ‖ ≤ ‖∑ n ∈ S, α_II n * χ n‖ + (q.totient : ℝ) * E_I q := fun χ hχ
        ↦ by
        have hχ1 : χ ≠ 1 := (mem_erase.mp (mem_filter.mp hχ).1).1
        let Lχ : ℂ := ∑ n ∈ S, α_II n * χ n
        have htw : twistedSum F_II S χ = Lχ - twistedSum F₀ S χ - twistedSum F₁ S χ + twistedSum F₂
          S χ := by
          simp only [Lχ, twistedSum_def, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun n hn ↦ by
            rw [hv_pt n hn]
            ring
        rw [htw]
        linarith [norm_add_le (Lχ - twistedSum F₀ S χ - twistedSum F₁ S χ) (twistedSum F₂ S χ),
          norm_sub_le (Lχ - twistedSum F₀ S χ) (twistedSum F₁ S χ), norm_sub_le Lχ (twistedSum F₀ S
          χ), norm_twistedSum_le_totient_mul_natModMaxDiscrepancy F₀ S hχ1,
          norm_twistedSum_le_totient_mul_natModMaxDiscrepancy F₁ S hχ1,
          norm_twistedSum_le_totient_mul_natModMaxDiscrepancy F₂ S hχ1]
      have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hsm_sum : (1 / (q.totient : ℝ)) * (∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ
        q)).filter (fun χ ↦ χ.conductor ≤ Q₀), ‖twistedSum F_II S χ‖) ≤ E_sm q + 2 * (Q₀ : ℝ) ^ 2 *
        E_I q := by
        have h1 := sum_le_sum hsm_pt
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, hsm_set] at h1
        have hmul_c : (((univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ 1 < χ.conductor ∧
          (χ.conductor : ℝ) ≤ (Q₀ : ℝ))).card : ℝ) ≤
            2 * (Q₀ : ℝ) ^ 2 := by simpa only [Nat.cast_le] using card_small_conductor_chars_le q Q₀
        have hd_nn : 0 ≤ E_I q := add_nonneg (add_nonneg (natModMaxDiscrepancy_nonneg _ _ _)
          (natModMaxDiscrepancy_nonneg _ _ _)) (natModMaxDiscrepancy_nonneg _ _ _)
        rw [hsm_set]
        dsimp only [E_sm]
        refine (mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right (mul_le_mul_of_nonneg_right
          hmul_c (mul_nonneg htot_pos.le hd_nn)) _)) (one_div_nonneg.mpr htot_pos.le)).trans_eq ?_
        field_simp [htot_pos.ne']
      have hlg_eq : (∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)).filter (fun χ ↦ ¬ χ.conductor
        ≤ Q₀), ‖twistedSum F_II S χ‖) = ∑ d ∈ q.divisors.erase 1, P (q / d) d := by
        rw [sum_filter, sum_nonprincipal_eq_sum_divisors_primitive q (fun χ ↦ if ¬ χ.conductor ≤ Q₀
          then ‖twistedSum F_II S χ‖ else 0) (fun d ψ ↦ if Q₀ < d then ‖bilinearTwistedSum
          (coprimeRestrict α_II (q / d)) (coprimeRestrict β_II (q / d)) (hyperbolicRegion U V ⌊x⌋₊)
          ψ‖ else 0) (fun {d} _ ψ hψ ↦ by
            rw [DirichletCharacter.conductor_changeLevel, (DirichletCharacter.isPrimitive_def ψ).mp
              hψ]
            by_cases hle : d ≤ Q₀
            · rw [ite_eq_right (not_not.mpr hle), ite_eq_right (not_lt.mpr hle)]
            · rw [ite_eq_left hle, ite_eq_left (not_le.mp hle), twistedSum_changeLevel_dvd]
              dsimp only [F_II]
              rw [coprimeRestrict_bilinearSeq, twistedSum_bilinearSeq_eq _ _ _ S hPS])]
        refine sum_congr rfl fun d _ ↦ ?_
        dsimp only [P]
        split_ifs
        · exact sum_congr (filter_prim_eq d _ _) fun _ _ ↦ rfl
        · simp
      rw [hlg_eq] at hch
      linarith
  have hsum_q := sum_le_sum hq_bd
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← smallConductorErrorSum_def] at hsum_q
  have hset2 : (Icc 1 ⌊Q⌋₊).filter (2 ≤ ·) = Icc 2 ⌊Q⌋₊ := by
    ext q
    simp only [mem_filter, mem_Icc]
    omega
  have hlg_sum : (∑ q ∈ Icc 1 ⌊Q⌋₊, E_lg q) ≤ largeConductorBilinearDispersion α_II β_II U V ⌊x⌋₊
    Q₀ ⌊Q⌋₊ := by
    dsimp only [E_lg]
    rw [← sum_filter, hset2]
    refine (sum_Icc_divisors_inv_totient_le_outer_quotient P (fun _ _ ↦ ite_nonneg (sum_nonneg fun
      _ _ ↦ norm_nonneg _) le_rfl) ⌊Q⌋₊).trans ?_
    rw [largeConductorBilinearDispersion_def]
    refine sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp only [P]
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun d hd ↦ mem_Ioc.mpr ⟨(mem_filter.mp hd).2, (mem_Icc.mp
      (mem_filter.mp hd).1).2⟩) fun _ _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦
      norm_nonneg _)
  change ∑ q ∈ Icc 1 ⌊Q⌋₊, natModMaxDiscrepancy α_II S q ≤ smallConductorErrorSum x (Q₀ : ℝ) Q + (1
    + 2 * (Q₀ : ℝ) ^ 2) * (∑ q ∈ Icc 1 ⌊Q⌋₊, E_I q) + largeConductorBilinearDispersion α_II β_II U
    V ⌊x⌋₊ Q₀ ⌊Q⌋₊
  linarith

private lemma half_le_floor_of_one_le {Y : ℝ} (hY : 1 ≤ Y) : Y / 2 ≤ (⌊Y⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast le_natFloor_of_le (le_trans (by norm_num) hY)
  linarith [Nat.lt_floor_add_one Y]

private lemma mul_rpow_log_le_of_le_sqrt {x Q : ℝ} (hx : 3 ≤ x) (hQ : Q ≤ Real.sqrt x) (P A : ℝ) :
    Q * (Real.log x) ^ P ≤ polylogSqrtConst (P + A) * x / (Real.log x) ^ A := by
  have hlog_pos : 0 < Real.log x := lt_trans zero_lt_one (one_lt_log_of_three_le hx)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
  calc
    Q * (Real.log x) ^ P * (Real.log x) ^ A
      ≤ Real.sqrt x * (Real.log x) ^ P * (Real.log x) ^ A := by gcongr
    _ = Real.sqrt x * (Real.log x) ^ (P + A) := by rw [mul_assoc, ← Real.rpow_add hlog_pos]
    _ ≤ Real.sqrt x * (polylogSqrtConst (P + A) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left (rpow_log_le_polylogSqrtConst_mul_sqrt hx (P + A))
          (Real.sqrt_nonneg x)
    _ = polylogSqrtConst (P + A) * (Real.sqrt x * Real.sqrt x) := by ring
    _ = polylogSqrtConst (P + A) * x := by rw [Real.mul_self_sqrt (by linarith)]

private lemma bv_le_sqrt_and_self {x Q A : ℝ} (hx : 3 ≤ x) (hA : 0 < A) (hQ : Q ≤ Real.sqrt x /
    (Real.log x) ^ bvExponent A 5) : Q ≤ Real.sqrt x ∧ Q ≤ x := by
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  have hQs : Q ≤ Real.sqrt x := hQ.trans (div_le_self (Real.sqrt_nonneg x) (Real.one_le_rpow hlog1
    (by linarith [bvExponent_def A 5])))
  exact ⟨hQs, hQs.trans (by
    nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ x), Real.sqrt_nonneg x])⟩

/-- **Vaughan–Davenport Bombieri–Vinogradov Theorem (Coprime Discrepancy Form)** (`B = A + 6`). -/
theorem vaughan_davenport_bombieriVinogradov_vonMangoldt (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀
    x : ℝ, 3 ≤ x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ bvExponent A 5 → ∑ q ∈ Icc 1 ⌊Q⌋₊,
    natModMaxDiscrepancy (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (Icc 1 ⌊x⌋₊) q ≤ C * x /
    (Real.log x) ^ A := by
  let B : ℝ := bvExponent A 5
  have hB_pos : 0 < B := by linarith [bvExponent_def A 5]
  obtain ⟨C_SW, hCSW_pos, hSW⟩ := exists_smallConductorErrorSum_rpow_le hA hB_pos
  let P_exp : ℝ := 6 * B + 2
  have hC_pos : 0 < C_SW + 39 * polylogSqrtConst (P_exp + A) + 3317760 :=
    by linarith [polylogSqrtConst_pos (P_exp + A)]
  refine ⟨C_SW + 39 * polylogSqrtConst (P_exp + A) + 3317760, hC_pos, fun x hx Q hQ ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  by_cases hQ1 : Q < 1
  · rw [Nat.floor_eq_zero.mpr hQ1, Icc_eq_empty (by omega), sum_empty]
    exact div_nonneg (mul_nonneg hC_pos.le (by linarith)) (by positivity)
  · push Not at hQ1
    rcases bv_le_sqrt_and_self hx hA hQ with ⟨hQ_sqrt, hQx⟩
    let Q_log : ℝ := bvConductorCutoff x A 5
    let U_real : ℝ := bvScaleCutoff x A 5
    have hQl_eq : Q_log = (Real.log x) ^ B := by
      simp [Q_log, B, bvConductorCutoff_def, bvExponent_def]
    have hUr_nn : 0 ≤ U_real := by
      rw [show U_real = _ from bvScaleCutoff_def x A 5]
      positivity
    have hsqrt_Ur : Real.sqrt U_real = Q_log := sqrt_bvScaleCutoff_eq hx A 5
    have hUr_eq : U_real = Q_log ^ 2 := (Real.sq_sqrt hUr_nn).symm.trans (by rw [hsqrt_Ur])
    have hQl1 : 1 ≤ Q_log := hQl_eq ▸ Real.one_le_rpow hlog1 hB_pos.le
    have hUr1 : 1 ≤ U_real := hUr_eq ▸ one_le_pow₀ hQl1
    have hQl_sqrt : Q_log ≤ Real.sqrt x := by
      nlinarith [(le_div_iff₀ (by positivity : 0 < Q_log)).mp (hQl_eq ▸ hQ)]
    have hUr_x : U_real ≤ x := hUr_eq ▸ (pow_le_pow_left₀ (by positivity) hQl_sqrt 2).trans_eq
      (Real.sq_sqrt (by linarith))
    let Q₀ : ℕ := ⌊Q_log⌋₊
    let U : ℕ := ⌊U_real⌋₊
    have hQ₀_ge1 : 1 ≤ Q₀ := le_natFloor_of_le (le_trans (by norm_num) hQl1)
    have hU_ge1 : 1 ≤ U := le_natFloor_of_le (le_trans (by norm_num) hUr1)
    refine ((vaughan_davenport_dispersion_decomposition x Q U U Q₀).trans (add_le_add (add_le_add
      (b := C_SW * x / (Real.log x) ^ A) (d := 39 * polylogSqrtConst (P_exp + A) * x / (Real.log x)
      ^ A) ?_ ?_) (d := 3317760 * x / (Real.log x) ^ A) ?_)).trans_eq (by ring)
    · exact (smallConductorErrorSum_mono x (Nat.floor_le (by linarith)) le_rfl).trans (hQl_eq ▸ hSW
        hx hQx)
    · have hMQ_le_Q : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le (by linarith)
      have hU_le : (U : ℝ) ≤ U_real := Nat.floor_le (by linarith)
      have hUx : (U : ℝ) ≤ x := hU_le.trans hUr_x
      have hlog_UV : Real.log (((U * U : ℕ) : ℝ) + 1) ≤ 3 * Real.log x := by
        have hx2 : 9 ≤ x ^ 2 := by nlinarith
        have hu_x3 : ((U * U : ℕ) : ℝ) + 1 ≤ x ^ 3 := by
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) U]
        have hl := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (U * U)]) hu_x3
        rwa [Real.log_pow, Nat.cast_ofNat] at hl
      have hlnn : 0 ≤ Real.log (((U * U : ℕ) : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (U * U)])
      have hbr_le : 6 * (U : ℝ) + 4 * (U : ℝ) * Real.log x + (U : ℝ) * (U : ℝ) * Real.log (((U * U
        : ℕ) : ℝ) + 1) ≤ 13 * U_real ^ 2 * (Real.log x) ^ 2 := by
        have huv_l := mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) U] :
          (U : ℝ) * (U : ℝ) ≤ U_real ^ 2) hlog_UV hlnn (by positivity)
        have hUr2 : U_real ≤ U_real ^ 2 := le_self_pow₀ hUr1 two_ne_zero
        have hlg2 : Real.log x ≤ (Real.log x) ^ 2 := le_self_pow₀ hlog1 two_ne_zero
        have ht1 : (U : ℝ) ≤ U_real ^ 2 * (Real.log x) ^ 2 := (hU_le.trans hUr2).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog1))
        have ht2 : (U : ℝ) * Real.log x ≤ U_real ^ 2 * (Real.log x) ^ 2 := mul_le_mul (hU_le.trans
          hUr2) hlg2 hlog_pos.le (by positivity)
        linarith [mul_le_mul_of_nonneg_left hlg2 (by positivity : 0 ≤ U_real ^ 2)]
      have h1Q0 : 1 + 2 * (Q₀ : ℝ) ^ 2 ≤ 3 * U_real := by
        have hq0 := pow_le_pow_left₀ (Nat.cast_nonneg Q₀) (Nat.floor_le (by linarith : 0 ≤ Q_log)) 2
        linarith [hUr_eq]
      have htI := (vaughan_typeI_discrepancy_sum_le hU_ge1 hU_ge1 hx (hMQ_le_Q.trans hQx)).trans
        (mul_le_mul hMQ_le_Q hbr_le (by positivity) (by linarith))
      have hpow_eq : U_real ^ 3 * (Real.log x) ^ 2 = (Real.log x) ^ P_exp := by
        dsimp [P_exp]
        rw [hUr_eq, hQl_eq, ← pow_mul, ← Real.rpow_natCast _ (2 * 3), ← Real.rpow_mul hlog_pos.le,
          ← Real.rpow_natCast _ 2, ← Real.rpow_add hlog_pos]
        congr 1
        norm_num
        ring
      have hprod := (mul_le_mul h1Q0 htI (sum_nonneg fun _ _ ↦ add_nonneg (add_nonneg
        (natModMaxDiscrepancy_nonneg _ _ _) (natModMaxDiscrepancy_nonneg _ _ _))
        (natModMaxDiscrepancy_nonneg _ _ _)) (by positivity)).trans_eq (show 3 * U_real * (Q * (13
        * U_real ^ 2 * (Real.log x) ^ 2)) = 39 * (Q * (Real.log x) ^ P_exp) by
          rw [← hpow_eq, ← mul_assoc]
          ring)
      exact (hprod.trans (mul_le_mul_of_nonneg_left (mul_rpow_log_le_of_le_sqrt hx hQ_sqrt P_exp A)
        (by norm_num))).trans_eq (by ring)
    · have henv := vaughanTypeII_largeConductorDispersion_le_envelope hU_ge1 hU_ge1 hQ₀_ge1 hx rfl
        (Nat.floor_le (by linarith)) hQx
      have hsqrt_U : Real.sqrt U_real / 2 ≤ Real.sqrt (U : ℝ) := by
        rw [hsqrt_Ur]
        exact Real.le_sqrt_of_sq_le (by linarith [half_le_floor_of_one_le hUr1, hUr_eq])
      have hdiv_Q0 : x / (Q₀ : ℝ) ≤ 2 * (x / Q_log) := by
        rw [div_eq_mul_one_div x (Q₀ : ℝ)]
        exact (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (half_le_floor_of_one_le hQl1)) (by linarith)).trans_eq (by ring)
      have hdiv_U : x / Real.sqrt (U : ℝ) ≤ 2 * (x / Real.sqrt U_real) := by
        rw [div_eq_mul_one_div x (Real.sqrt (U : ℝ))]
        exact (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hsqrt_U)
          (by linarith)).trans_eq (by ring)
      have henv_cmp : typeIIEnvelope x Q (Q₀ : ℝ) (U : ℝ) (U : ℝ) 5 ≤ 2 * typeIIEnvelope x Q Q_log
        U_real U_real 5 := by
        rw [typeIIEnvelope_def, typeIIEnvelope_def]
        have hl_mul := mul_le_mul_of_nonneg_left (add_le_add hdiv_U hdiv_U) hlog_pos.le
        exact (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ Q * Real.sqrt x by positivity])
          (by positivity : 0 ≤ (Real.log x) ^ (5 : ℝ))).trans_eq (mul_left_comm _ 2 _)
      refine ((henv.trans (mul_le_mul_of_nonneg_left henv_cmp (by norm_num))).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (typeIIEnvelope_at_bvParams_le hx hQ)
          (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num : (0 : ℝ) ≤ 276480))).trans_eq ?_
      rw [mul_div_assoc', mul_div_assoc']
      congr 1
      ring

/-- Pointwise bridge from `VaughanMangoldtSplit.coprimeProgDiscrepancy` on a unit residue class
`IsUnit a` to `natModMaxDiscrepancy`. -/
theorem abs_coprimeProgDiscrepancy_le_natModMaxDiscrepancy (f : ℕ → ℝ) (N q : ℕ) [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    |VaughanMangoldtSplit.coprimeProgDiscrepancy f N q a| ≤
      natModMaxDiscrepancy (fun n ↦ (f n : ℂ)) (Icc 1 N) q := by
  have hct : coprimeAvg q (progressionSum f N q) =
      realCoprimeTotal f (Icc 1 N) q / (q.totient : ℝ) := by
    rw [realCoprimeTotal_def, coprimeAvg_progressionSum_eq, div_eq_inv_mul]
    refine congrArg ((q.totient : ℝ)⁻¹ * ·) (sum_congr (ext fun n ↦ ?_) fun _ _ ↦ rfl)
    simp only [mem_filter, isUnit_natCast_zmod_iff_coprime]
  have heq : VaughanMangoldtSplit.coprimeProgDiscrepancy f N q a =
      realClassDiscrepancy f (Icc 1 N) q ha.unit := by
    rw [VaughanMangoldtSplit.coprimeProgDiscrepancy_def, hct, realClassDiscrepancy_def,
      realClassSum_def, IsUnit.unit_spec, progressionSum_def]
  rw [heq, ← Real.norm_eq_abs, ← Complex.norm_real, ofReal_realClassDiscrepancy,
    natModMaxDiscrepancy_eq_maxClassDiscrepancy]
  exact norm_classDiscrepancy_le_maxClassDiscrepancy (fun n ↦ (f n : ℂ)) (Icc 1 N) q ha.unit

/-- **Vaughan–Davenport Bombieri–Vinogradov Corollary for Coprime Progression Sums** (`B = A + 6`),
completing the Type I reduction of `VaughanMangoldtSplit`. -/
theorem vaughan_davenport_bombieriVinogradov_progressionSum (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ Q : ℝ,
      Q ≤ Real.sqrt x / (Real.log x) ^ bvExponent A 5 →
      ∀ a : (q : ℕ) → ZMod q, (∀ q ∈ Icc 1 ⌊Q⌋₊, IsUnit (a q)) →
        ∑ q ∈ Icc 1 ⌊Q⌋₊,
          |progressionSum ArithmeticFunction.vonMangoldt ⌊x⌋₊ q (a q) -
            (q.totient : ℝ)⁻¹ *
              ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (·.Coprime q), ArithmeticFunction.vonMangoldt n| ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C, hC_pos, hBV⟩ := vaughan_davenport_bombieriVinogradov_vonMangoldt A hA
  refine ⟨C, hC_pos, fun x hx Q hQ a ha ↦ (sum_le_sum fun q hq ↦ ?_).trans (hBV x hx Q hQ)⟩
  have hne : NeZero q := ⟨Nat.pos_iff_ne_zero.mp (mem_Icc.mp hq).1⟩
  rw [← @VaughanMangoldtSplit.coprimeProgDiscrepancy_eq_sub_totient_inv_sum
    ArithmeticFunction.vonMangoldt ⌊x⌋₊ q hne (a q)]
  exact @abs_coprimeProgDiscrepancy_le_natModMaxDiscrepancy
    ArithmeticFunction.vonMangoldt ⌊x⌋₊ q hne (a q) (ha q hq)

/-- **Vaughan–Davenport Bombieri–Vinogradov Theorem for `Chebyshev.maxPsiModError`** (`B = A + 6`).
-/
theorem vaughan_davenport_bombieriVinogradov_maxPsiModError (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 3 ≤ x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ bvExponent A 5 → ∑ q ∈ Icc 1 ⌊Q⌋₊,
    Chebyshev.maxPsiModError x q ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C₀, hC₀_pos, hBV₀⟩ := vaughan_davenport_bombieriVinogradov_vonMangoldt A hA
  have hCdef_pos : 0 < 48 * polylogSqrtConst (3 + A) := mul_pos (by norm_num) (polylogSqrtConst_pos
    _)
  refine ⟨C₀ + 48 * polylogSqrtConst (3 + A), add_pos hC₀_pos hCdef_pos, fun x hx Q hQ ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  by_cases hQ1 : Q < 1
  · rw [Nat.floor_eq_zero.mpr hQ1, Icc_eq_empty (by omega), sum_empty]
    exact div_nonneg (mul_nonneg (add_pos hC₀_pos hCdef_pos).le (by linarith)) (by positivity)
  · push Not at hQ1
    rcases bv_le_sqrt_and_self hx hA hQ with ⟨hQ_sqrt, hQx⟩
    let Λℂ : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)
    have hpt_q : ∀ q ∈ Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModError x q ≤ natModMaxDiscrepancy Λℂ (Icc 1
      ⌊x⌋₊) q + 2 * (Real.log x) ^ 2 * (q.totient : ℝ)⁻¹ := by
      intro q hq
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hne : NeZero q := ⟨by omega⟩
      refine Chebyshev.maxPsiModError_le (add_nonneg (natModMaxDiscrepancy_nonneg _ _ _)
        (by positivity)) fun a ha ↦ ?_
      let u : (ZMod q)ˣ := IsUnit.unit ((ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2)
      have hcs : classSum Λℂ (Icc 1 ⌊x⌋₊) q (u : ZMod q) = (Chebyshev.psiIntMod x q a : ℂ) := by
        rw [IsUnit.unit_spec, Chebyshev.psiIntMod_eq_psiMod, Chebyshev.psiMod_def, classSum_def]
        push_cast
        refine sum_congr (ext fun n ↦ ?_) fun _ _ ↦ rfl
        simp only [mem_filter, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨⟨_, hn2⟩, he⟩ ↦ ⟨⟨by omega, hn2⟩, he⟩,
          fun ⟨⟨_, hn2⟩, he⟩ ↦ ⟨⟨by omega, hn2⟩, he⟩⟩
      have hnorm := norm_classSum_sub_div_totient_le Λℂ (Icc 1 ⌊x⌋₊) q u (Chebyshev.psi x : ℂ)
      rw [hcs, ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] at hnorm
      have hqx : (q : ℝ) ≤ x :=
        (by exact_mod_cast (mem_Icc.mp hq).2 : (q : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans
          ((Nat.floor_le (by linarith)).trans hQx)
      have hlq := Real.log_le_log (Nat.cast_pos.mpr hq1) hqx
      have hdef : ‖coprimeTotal Λℂ (Icc 1 ⌊x⌋₊) q - (Chebyshev.psi x : ℂ)‖ ≤ 2 * (Real.log x) ^ 2
        := by
        rw [← twistedSum_one, twistedSum_def]
        exact (norm_sum_vonMangoldt_principal_sub_psi_le (q := q) (by linarith)).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlq (by norm_num))
          hlog_pos.le).trans_eq (by ring))
      have hd_le : ‖classDiscrepancy Λℂ (Icc 1 ⌊x⌋₊) q u‖ ≤ natModMaxDiscrepancy Λℂ (Icc 1 ⌊x⌋₊) q
        := by
        rw [natModMaxDiscrepancy_eq_maxClassDiscrepancy]
        exact norm_classDiscrepancy_le_maxClassDiscrepancy _ _ q u
      linarith [div_eq_mul_inv ‖coprimeTotal Λℂ (Icc 1 ⌊x⌋₊) q - (Chebyshev.psi x : ℂ)‖
        (q.totient : ℝ) ▸ mul_le_mul_of_nonneg_right hdef (by positivity : 0 ≤ (q.totient : ℝ)⁻¹)]
    have hrec : ∑ q ∈ Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ ≤ 24 * Real.log x := by
      rw [← recipTotientSum_def]
      have hMQ_pos : 1 ≤ ⌊Q⌋₊ := le_natFloor_of_le (le_trans (by norm_num) hQ1)
      linarith [recipTotientSum_le ⌊Q⌋₊, Real.log_le_log (Nat.cast_pos.mpr hMQ_pos) ((Nat.floor_le
        (by linarith)).trans hQx)]
    have h1 := mul_rpow_log_le_of_le_sqrt hx
      ((Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)).mpr (by linarith)) 3 A
    rw [one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at h1
    have hdef_sum : ∑ q ∈ Icc 1 ⌊Q⌋₊, 2 * (Real.log x) ^ 2 * (q.totient : ℝ)⁻¹ ≤ 48 *
      polylogSqrtConst (3 + A) * x / (Real.log x) ^ A := by
      rw [← mul_sum]
      exact (((by gcongr : 2 * (Real.log x) ^ 2 * ∑ q ∈ Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ ≤
        2 * (Real.log x) ^ 2 * (24 * Real.log x)).trans_eq (by ring)).trans
          ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 48)).trans_eq (by ring)))
    exact (((sum_le_sum hpt_q).trans_eq sum_add_distrib).trans (add_le_add (hBV₀ x hx Q hQ)
      hdef_sum)).trans_eq (by ring)

/-! ### Section 4: Full-Moduli Equidistribution for `ψ`, `E_ψ^*`, `ϑ`, and BDH Variance -/

/-- **Vaughan–Davenport Bombieri–Vinogradov Theorem for `maxPsiLinearError`** (`B = A + 6`). -/
theorem vaughan_davenport_bombieriVinogradov_maxPsiLinearError (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 <
    C ∧ ∀ x : ℝ, 3 ≤ x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ bvExponent A 5 → ∑ q ∈ Icc 1
    ⌊Q⌋₊, maxPsiLinearError x q ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, hC₁_pos, hBV₁⟩ := vaughan_davenport_bombieriVinogradov_maxPsiModError A hA
  obtain ⟨C₂, hC₂_pos, hPNT⟩ := exists_abs_sum_maxPsiLinearError_sub_le A
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun x hx Q hQ ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  by_cases hQ0 : Q < 1
  · rw [Nat.floor_eq_zero.mpr hQ0, Icc_eq_empty (by omega), sum_empty]
    exact div_nonneg (mul_nonneg (add_pos hC₁_pos hC₂_pos).le (by linarith)) (by positivity)
  · rcases hPNT hx (bv_le_sqrt_and_self hx hA hQ).2 with ⟨hdiff1, hdiff2⟩
    have habs := (abs_le.mp (hdiff1.trans hdiff2)).2
    have hmod := hBV₁ x hx Q hQ
    exact (by linarith : ∑ q ∈ Icc 1 ⌊Q⌋₊, maxPsiLinearError x q ≤
      C₁ * x / (Real.log x) ^ A + C₂ * x / (Real.log x) ^ A).trans_eq (by ring)

/-- **Vaughan–Davenport Bombieri–Vinogradov Theorem for `maxThetaLinearError` &
`Chebyshev.maxThetaModError`** (`B = bvExponent A 5 = A + 6`). -/
theorem vaughan_davenport_bombieriVinogradov_theta (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
    3 ≤ x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ bvExponent A 5 → (∑ q ∈ Icc 1 ⌊Q⌋₊,
    maxThetaLinearError x q ≤ C * x / (Real.log x) ^ A) ∧ (∑ q ∈ Icc 1 ⌊Q⌋₊,
    Chebyshev.maxThetaModError x q ≤ C * x / (Real.log x) ^ A) := by
  obtain ⟨C₁, hC₁_pos, hLin⟩ := vaughan_davenport_bombieriVinogradov_maxPsiLinearError A hA
  obtain ⟨C₂, hC₂_pos, hMod⟩ := vaughan_davenport_bombieriVinogradov_maxPsiModError A hA
  have hC_pos : 0 < C₁ + C₂ + 4 := by linarith
  refine ⟨C₁ + C₂ + 4, hC_pos, fun x hx Q hQ ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  by_cases hQ0 : Q < 0
  · rw [Nat.floor_of_nonpos hQ0.le, Icc_eq_empty (by omega), sum_empty]
    have hnn := div_nonneg (mul_nonneg hC_pos.le (by linarith : 0 ≤ x))
      (by positivity : 0 ≤ (Real.log x) ^ A)
    exact ⟨hnn, hnn⟩
  · push Not at hQ0
    have hQA2 := hQ.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (Real.rpow_pos_of_pos
      hlog_pos (A + 2)) (Real.rpow_le_rpow_of_exponent_le hlog1
      (by linarith [bvExponent_def A 5])))
    exact ⟨(sum_maxThetaLinearError_le_of_sum_maxPsiLinearError_le hx hQ0 hQA2 (hLin x hx Q
      hQ)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by linarith)) (by positivity)), (sum_maxThetaModError_le_of_sum_maxPsiModError_le hx hQ0
      hQA2 (hMod x hx Q hQ)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (by linarith)) (by positivity))⟩

/-- Pointwise dominance `maxPsiLinearError x q ≤ Chebyshev.maxPsiModErrorInterval x q` (`2 ≤ x`).
-/
theorem maxPsiLinearError_le_maxPsiModErrorInterval {x : ℝ} (hx : 2 ≤ x) (q : ℕ) :
    maxPsiLinearError x q ≤ Chebyshev.maxPsiModErrorInterval x q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [maxPsiLinearError_zero_right, Chebyshev.maxPsiModErrorInterval_zero_right]
  · refine maxPsiLinearError_le (Chebyshev.maxPsiModErrorInterval_nonneg x q) fun a ha ↦ ?_
    rw [psiProg_eq_psiIntMod]
    exact Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval hx le_rfl hq (Nat.Coprime.isCoprime
      (mem_filter.mp ha).2)

/-- **Unified Four-Observable Full-Moduli Bombieri–Vinogradov Synthesis**. -/
theorem exists_bombieriVinogradov_four_observables (A : ℝ) (hA : 0 < A) : ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ,
    0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ B → (∑ q ∈ Icc 1 ⌊Q⌋₊,
    Chebyshev.maxPsiModErrorInterval x q ≤ C * x / (Real.log x) ^ A) ∧ (∑ q ∈ Icc 1 ⌊Q⌋₊,
    maxPsiLinearError x q ≤ C * x / (Real.log x) ^ A) ∧ (∑ q ∈ Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModError
    x q ≤ C * x / (Real.log x) ^ A) ∧ (∑ q ∈ Icc 1 ⌊Q⌋₊, maxThetaLinearError x q ≤ C * x /
    (Real.log x) ^ A) := by
  obtain ⟨B₀, hB₀, C₀, hC₀, hInt⟩ := Chebyshev.exists_bombieri_vinogradov_psiIntMod A hA
  obtain ⟨C₁, hC₁, hLin⟩ := vaughan_davenport_bombieriVinogradov_maxPsiLinearError A hA
  obtain ⟨C₂, hC₂, hMod⟩ := vaughan_davenport_bombieriVinogradov_maxPsiModError A hA
  obtain ⟨C₃, hC₃, hTh⟩ := vaughan_davenport_bombieriVinogradov_theta A hA
  refine ⟨max B₀ (bvExponent A 5), lt_of_lt_of_le hB₀ (le_max_left _ _),
    C₀ + C₁ + C₂ + C₃, by positivity, fun x hx Q hQ ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hQB₀ := hQ.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (Real.rpow_pos_of_pos
    hlog_pos B₀) (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)))
  have hQBV := hQ.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (Real.rpow_pos_of_pos
    hlog_pos _) (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)))
  have hmono : ∀ D : ℝ, D ≤ C₀ + C₁ + C₂ + C₃ → D * x / (Real.log x) ^ A ≤ (C₀ + C₁ + C₂ + C₃) * x
    / (Real.log x) ^ A := fun _ hDC ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDC
    (by linarith)) (by positivity)
  exact ⟨(hInt x (by linarith) Q hQB₀).trans (hmono C₀ (by linarith)), (hLin x hx Q hQBV).trans
    (hmono C₁ (by linarith)), (hMod x hx Q hQBV).trans (hmono C₂ (by linarith)), (hTh x hx Q
    hQBV).1.trans (hmono C₃ (by linarith))⟩

/-- Identification of `psiProg` on natural residues with `chebyshevPsiProg`. -/
theorem psiProg_nat_eq_chebyshevPsiProg (x : ℝ) (q a : ℕ) : psiProg x q a = chebyshevPsiProg ⌊x⌋₊ q
    a := by
  rw [psiProg_def, chebyshevPsiProg_def]
  refine sum_congr (ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, mem_Ioc, mem_Icc, Int.natCast_modEq_iff]
  exact ⟨fun ⟨⟨_, h2⟩, hm⟩ ↦ ⟨⟨by omega, h2⟩, hm⟩, fun ⟨⟨_, h2⟩, hm⟩ ↦ ⟨⟨by omega, h2⟩, hm⟩⟩

/-- Elementary Chebyshev upper bound for `maxPsiLinearError` (`x ≥ 3`, `q ≥ 1`). -/
theorem maxPsiLinearError_le_elementary_chebyshev {x : ℝ} (hx : 3 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    maxPsiLinearError x q ≤ (x / (q.totient : ℝ) + 1) * Real.log x := by
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  have hfl1 : 1 ≤ ⌊x⌋₊ := le_natFloor_of_le (le_trans (by norm_num) hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  refine maxPsiLinearError_le (by positivity) fun a _ ↦ ?_
  have hp_nn : 0 ≤ psiProg x q a := psiProg_nonneg x q a
  have hp_ub : psiProg x q a ≤ (x / (q.totient : ℝ) + 1) * Real.log x := by
    rw [psiProg_nat_eq_chebyshevPsiProg]
    have hdiv : (⌊x⌋₊ : ℝ) / (q : ℝ) ≤ x / (q.totient : ℝ) := (div_le_div_of_nonneg_right hfl_le
      (Nat.cast_nonneg q)).trans (div_le_div_of_nonneg_left (by linarith) (Nat.cast_pos.mpr
      (Nat.totient_pos.mpr hq)) (by exact_mod_cast Nat.totient_le q))
    exact (chebyshevPsiProg_le_elementary hfl1 q a).trans (mul_le_mul (by linarith)
      (Real.log_le_log (Nat.cast_pos.mpr hfl1) hfl_le) (Real.log_nonneg (by exact_mod_cast hfl1))
      (by positivity))
  have hm_ub : x / (q.totient : ℝ) ≤ (x / (q.totient : ℝ) + 1) * Real.log x :=
    (by linarith : x / (q.totient : ℝ) ≤ (x / (q.totient : ℝ) + 1) * 1).trans
      (mul_le_mul_of_nonneg_left hlog1 (by positivity))
  have hq_nn : 0 ≤ x / (q.totient : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Barban–Davenport–Halberstam Weighted $L^2$ Variance Theorem** (`B = bvExponent A 5`). -/
theorem barban_davenport_halberstam_variance (A : ℝ) (hA : 0 < A) : ∃ C' : ℝ, 0 < C' ∧ ∀ x : ℝ, 3 ≤
    x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ bvExponent A 5 → weightedModulusVariance
    (maxPsiLinearError x) ⌊Q⌋₊ ≤ C' * x ^ 2 / (Real.log x) ^ (A - 1) := by
  obtain ⟨C, hC_pos, hBV⟩ := vaughan_davenport_bombieriVinogradov_maxPsiLinearError A hA
  refine ⟨2 * C, by positivity, fun x hx Q hQ ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  by_cases hQ0 : Q < 0
  · rw [Nat.floor_of_nonpos hQ0.le, weightedModulusVariance_zero]
    exact div_nonneg (mul_nonneg (by positivity) (sq_nonneg x)) (by positivity)
  · push Not at hQ0
    exact bdh_variance_le_of_chebyshev_bound hx ((Nat.floor_le hQ0).trans (bv_le_sqrt_and_self hx
      hA hQ).1) (fun q _ ↦ maxPsiLinearError_nonneg x q) (fun q hq ↦
      maxPsiLinearError_le_elementary_chebyshev hx (mem_Icc.mp hq).1) (hBV x hx Q hQ)

/-! ### Section 5: Concrete Evaluations, Non-Vacuity Witnesses, and Barrier Sharpness -/

/-- Exact closed-form evaluation of `bilinearProgressionDispersion` on `hyperbolicRegion 1 1 6`
across `1 ≤ q ≤ 4` for arbitrary complex sequences `α, β : ℕ → ℂ`. -/
theorem bilinearProgressionDispersion_one_one_six_four (α β : ℕ → ℂ) :
    bilinearProgressionDispersion α β 1 1 6 4 = ‖α 2 * β 2‖ / 2 := by
  let f := bilinearSeq α β (hyperbolicRegion 1 1 6)
  have hf0 : ∀ n, ({(2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)).filter (fun mk ↦ mk.1 * mk.2 = n) = ∅
    → f n = 0 := fun n h ↦ by
    rw [show f n = _ from bilinearSeq_def α β _ n, hyperbolicRegion_witness_six, h, sum_empty]
  have hf4 : f 4 = α 2 * β 2 := by
    rw [show f 4 = _ from bilinearSeq_def α β _ 4, hyperbolicRegion_witness_six, show ({(2, 2), (2,
      3), (3, 2)} : Finset (ℕ × ℕ)).filter (fun mk ↦ mk.1 * mk.2 = 4) =
        {(2, 2)} by decide, sum_singleton]
  have h1 := hf0 1 (by decide)
  have h2 := hf0 2 (by decide)
  have h3 := hf0 3 (by decide)
  have h5 := hf0 5 (by decide)
  have hd2 : natModMaxDiscrepancy f (Icc 1 6) 2 = 0 := by
    rw [natModMaxDiscrepancy_def, show (range 2).filter (·.Coprime 2) = {1} by decide,
      sup_singleton, classSum_def, coprimeTotal_eq_sum_filter_coprime,
      show (Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 2) = ((1 : ℕ) : ZMod 2)) = {1, 3, 5} by decide,
      show (Icc 1 6).filter (fun n : ℕ ↦ n.Coprime 2) = {1, 3, 5} by decide]
    simp [h1, h3, h5]
  have hd4 : natModMaxDiscrepancy f (Icc 1 6) 4 = 0 := by
    rw [natModMaxDiscrepancy_def, show (range 4).filter (·.Coprime 4) = {1, 3} by decide,
      sup_insert, sup_singleton, NNReal.coe_max, classSum_def, classSum_def,
      show (Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 4) = ((1 : ℕ) : ZMod 4)) = {1, 5} by decide,
      show (Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 4) = ((3 : ℕ) : ZMod 4)) = {3} by decide,
      coprimeTotal_eq_sum_filter_coprime,
      show (Icc 1 6).filter (fun n : ℕ ↦ n.Coprime 4) = {1, 3, 5} by decide]
    simp [h1, h3, h5]
  have hd3 : natModMaxDiscrepancy f (Icc 1 6) 3 = ‖f 4‖ / 2 := by
    rw [natModMaxDiscrepancy_def, show (range 3).filter (·.Coprime 3) = {1, 2} by decide,
      sup_insert, sup_singleton, NNReal.coe_max, classSum_def, classSum_def,
      coprimeTotal_eq_sum_filter_coprime,
      show (Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 3) = ((1 : ℕ) : ZMod 3)) = {1, 4} by decide,
      show (Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 3) = ((2 : ℕ) : ZMod 3)) = {2, 5} by decide,
      show (Icc 1 6).filter (fun n : ℕ ↦ n.Coprime 3) = {1, 2, 4, 5} by decide,
      show (Nat.totient 3 : ℂ) = 2 by
        rw [show Nat.totient 3 = 2 by decide]
        norm_num]
    simp [h1, h2, h5, show f 4 - f 4 / 2 = f 4 / 2 by ring,
      Real.coe_toNNReal _ (div_nonneg (norm_nonneg (f 4)) (by norm_num : (0 : ℝ) ≤ 2))]
  dsimp only [f] at hd2 hd3 hd4 hf4
  rw [bilinearProgressionDispersion_def, show (Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide]
  simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), sum_singleton, natModMaxDiscrepancy_one,
    hd2, hd3, hd4, hf4, zero_add, add_zero]

/-- **Concrete Evaluation 1**: unit-weight `bilinearProgressionDispersion` at `(1, 1, 6, 4)`. -/
theorem bilinearProgressionDispersion_ones_one_one_six_four : bilinearProgressionDispersion (fun _
    ↦ 1) (fun _ ↦ 1) 1 1 6 4 = 1 / 2 ∧ 0 < bilinearProgressionDispersion (fun _ ↦ 1) (fun _ ↦ 1) 1
    1 6 4 := by
  rw [bilinearProgressionDispersion_one_one_six_four, mul_one, norm_one]
  exact ⟨rfl, by norm_num⟩

/-- **Concrete Evaluation 2**: Vaughan Type II `bilinearProgressionDispersion` at `(1, 1, 6, 4)`. -/
theorem bilinearProgressionDispersion_vaughan_one_one_six_four : bilinearProgressionDispersion (fun
    m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) (fun k ↦ (typeIIKernel 1 k : ℂ)) 1 1 6 4 = Real.log
    2 / 2 ∧ 0 < bilinearProgressionDispersion (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) (fun
    k ↦ (typeIIKernel 1 k : ℂ)) 1 1 6 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [bilinearProgressionDispersion_one_one_six_four, ArithmeticFunction.vonMangoldt_apply_prime
    Nat.prime_two, typeIIKernel_prime_of_gt le_rfl Nat.prime_two (by norm_num), ←
    Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, mul_neg_one, abs_neg, Nat.cast_ofNat,
    abs_of_pos hlog2]
  exact ⟨rfl, div_pos hlog2 (by norm_num)⟩

/-- Dual strict-positivity witnesses for `largeConductorBilinearDispersion`. -/
theorem largeConductorBilinearDispersion_witnesses_pos : (1 / 2 : ℝ) ≤
    largeConductorBilinearDispersion (fun _ ↦ 1) (fun _ ↦ 1) 1 1 6 1 4 ∧ Real.log 2 / 2 ≤
    largeConductorBilinearDispersion (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) (fun k ↦
    (typeIIKernel 1 k : ℂ)) 1 1 6 1 4 :=
  ⟨bilinearProgressionDispersion_ones_one_one_six_four.1 ▸
    bilinearProgressionDispersion_le_largeConductor_at_one (fun _ ↦ 1) (fun _ ↦ 1) 1 1 6 4,
    bilinearProgressionDispersion_vaughan_one_one_six_four.1 ▸
    bilinearProgressionDispersion_le_largeConductor_at_one (fun m ↦ (ArithmeticFunction.vonMangoldt
    m : ℂ)) (fun k ↦ (typeIIKernel 1 k : ℂ)) 1 1 6 4⟩

/-- Dual strict-positivity witnesses for `hyperbolicShellCharDispersion` on `D = 2, B = 3`. -/
theorem hyperbolicShellCharDispersion_witnesses_pos : 0 < hyperbolicShellCharDispersion (fun _ ↦ 1)
    (fun _ ↦ 1) 1 1 4 2 3 ∧ 0 < hyperbolicShellCharDispersion (fun m ↦
    (ArithmeticFunction.vonMangoldt m : ℂ)) (fun k ↦ (typeIIKernel 1 k : ℂ)) 1 1 4 2 3 := by
  have hlb : ∀ α β : ℕ → ℂ, bilinearProgressionDispersion α β 1 1 6 4 ≤
    hyperbolicShellCharDispersion α β 1 1 4 2 3 := fun α β ↦ by
    have hprim : quadCharModThree ∈ (univ : Finset (DirichletCharacter ℂ 3)).filter
      DirichletCharacter.IsPrimitive := mem_filter.mpr ⟨mem_univ _, quadCharModThree_isPrimitive⟩
    rw [bilinearProgressionDispersion_one_one_six_four, hyperbolicShellCharDispersion_def,
      show Ioc 2 3 = {3} by decide, sum_singleton, show Nat.totient 3 = 2 by decide]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (single_le_sum (fun _ _ ↦ norm_nonneg _)
      hprim) (by positivity))
    rw [show Ioc 1 (2 * 1) = {2} by decide, sum_singleton,
      show (Ioc 1 (4 / 1)).filter (fun k ↦ 2 * k ≤ 4) = {2} by decide, sum_singleton,
      show ((2 * 2 : ℕ) : ZMod 3) = 1 by decide, quadCharModThree_one, mul_one]
    push_cast
    ring
  exact ⟨lt_of_lt_of_le bilinearProgressionDispersion_ones_one_one_six_four.2 (hlb _ _),
    lt_of_lt_of_le bilinearProgressionDispersion_vaughan_one_one_six_four.2 (hlb _ _)⟩

/-- **Linear Lower Bound at `Q = 2 N` for `maxPsiLinearError` and `maxPsiModErrorInterval`**. -/
theorem half_mul_le_sum_two_mul_maxPsiLinearError {N : ℕ} (hN : 2 ≤ N) : (N : ℝ) / 2 ≤ ∑ q ∈ Icc 1
    (2 * N), maxPsiLinearError (N : ℝ) q ∧ (N : ℝ) / 2 ≤ ∑ q ∈ Icc 1 (2 * N),
    Chebyshev.maxPsiModErrorInterval (N : ℝ) q := by
  have h1 : (N : ℝ) / 2 ≤ ∑ q ∈ Icc 1 (2 * N), maxPsiLinearError (N : ℝ) q := by
    refine (half_mul_le_sum_Icc_two_mul_chebyshevPsiProg_one_error (by omega : 1 ≤ N)).trans
      (sum_le_sum fun q hq ↦ ?_)
    have h := abs_psiProg_sub_le_maxPsiLinearError (N : ℝ) (mem_Icc.mp hq).1 (a := 1)
      isCoprime_one_left
    rwa [← Int.natCast_one, psiProg_nat_eq_chebyshevPsiProg, Nat.floor_natCast] at h
  exact ⟨h1, h1.trans (sum_le_sum fun q _ ↦ maxPsiLinearError_le_maxPsiModErrorInterval
    (by exact_mod_cast hN) q)⟩

/-- **Sharpness Theorem (a)**: Bombieri–Vinogradov polylogarithmic saving fails at `Q = 2 N`. -/
theorem not_exists_polylog_maxPsiLinearError_at_two_mul {A : ℝ} (hA : 0 < A) : (¬ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 3 ≤ N → ∑ q ∈ Icc 1 (2 * N), maxPsiLinearError (N : ℝ) q ≤ C * (N : ℝ) / (Real.log N)
    ^ A) ∧ (¬ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∑ q ∈ Icc 1 (2 * N),
    Chebyshev.maxPsiModErrorInterval (N : ℝ) q ≤ C * (N : ℝ) / (Real.log N) ^ A) := by
  have hpt : ∀ N q : ℕ, 1 ≤ q → |chebyshevPsiProg N q 1 - (N : ℝ) / (q.totient : ℝ)| ≤
    maxPsiLinearError (N : ℝ) q := fun N q hq ↦ by
    have h := abs_psiProg_sub_le_maxPsiLinearError (N : ℝ) hq (a := 1) isCoprime_one_left
    rwa [← Int.natCast_one, psiProg_nat_eq_chebyshevPsiProg, Nat.floor_natCast] at h
  refine ⟨fun ⟨C, hC, hbd⟩ ↦ not_exists_polylog_progression_bound_at_two_mul hA ⟨C, hC, fun N hN ↦
    (sum_le_sum fun q hq ↦ hpt N q (mem_Icc.mp hq).1).trans (hbd N hN)⟩, fun ⟨C, hC, hbd⟩ ↦
    not_exists_polylog_progression_bound_at_two_mul hA ⟨C, hC, fun N hN ↦ (sum_le_sum fun q hq ↦
    (hpt N q (mem_Icc.mp hq).1).trans
      (maxPsiLinearError_le_maxPsiModErrorInterval (by exact_mod_cast (by omega : 2 ≤ N)) q)).trans
        (hbd N hN)⟩⟩

/-- **Sharpness Theorem (b1)**: `dyadicConductorSum` (`J ≥ 1`) fails polylogarithmic saving above
`D = √x` (`θ > 1/2`). -/
theorem not_exists_polylog_dyadicConductorSum_above_sqrt {A θ : ℝ} {J : ℕ} (hA : 0 ≤ A) (hθ : 1 / 2
    < θ) (hJ : 1 ≤ J) : ¬ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → dyadicConductorSum (x ^ θ) (Real.sqrt
    x) (Real.sqrt x) J ≤ C * x / (Real.log x) ^ A := by
  rintro ⟨C, hC, hbd⟩
  refine not_exists_polylog_saving_above_sqrt_barrier hA hθ ⟨C, hC, fun x hx ↦ ?_⟩
  have hbx := hbd x hx
  rw [dyadicConductorSum_def] at hbx
  have h0 := single_le_sum (f := fun j : ℕ ↦ davenportBoxFactor (x ^ θ * (2 : ℝ) ^ j) (Real.sqrt x)
    (Real.sqrt x)) (fun _ _ ↦ davenportBoxFactor_nonneg (by positivity)) (mem_range.mpr hJ)
  exact (by simpa using h0 : davenportBoxFactor (x ^ θ) (Real.sqrt x) (Real.sqrt x) ≤ _).trans hbx

/-- **Sharpness Theorem (b2)**: `dyadicConductorSum` (`J ≥ 1`) fails polylogarithmic saving at unit
cutoff `U = 1`. -/
theorem not_exists_polylog_dyadicConductorSum_unit_cutoff {A : ℝ} {J : ℕ} (hA : 0 < A) (hJ : 1 ≤ J)
    : ¬ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∃ Q₀ : ℝ, 0 < Q₀ ∧ dyadicConductorSum Q₀ 1 x J ≤ C * x /
    (Real.log x) ^ A := by
  rintro ⟨C, hC, hbd⟩
  refine not_exists_polylog_saving_at_unit_cutoff hA ⟨C, hC, fun x hx ↦ ?_⟩
  obtain ⟨Q₀, hQ₀, hle_sum⟩ := hbd x hx
  rw [dyadicConductorSum_def] at hle_sum
  have h0 := single_le_sum (f := fun j : ℕ ↦ davenportBoxFactor (Q₀ * (2 : ℝ) ^ j) 1 x) (fun _ _ ↦
    davenportBoxFactor_nonneg (by positivity)) (mem_range.mpr hJ)
  exact ⟨Q₀, hQ₀, (by simpa using h0 : davenportBoxFactor Q₀ 1 x ≤ _).trans hle_sum⟩

/-- **Exact Closed Form on Non-Coprime Progression `n ≡ 2 (mod 4)`**: for all `2 ≤ x`, `psiProg x 4
2 = log 2 ≤ log 2 * Nat.log 2 ⌊x⌋₊`. -/
theorem psiProg_four_two_eq_log_two {x : ℝ} (hx : 2 ≤ x) : psiProg x 4 2 = Real.log 2 ∧ psiProg x 4
    2 ≤ Real.log 2 * (Nat.log 2 ⌊x⌋₊ : ℝ) := by
  have hfl2 : 2 ≤ ⌊x⌋₊ := le_natFloor_of_le (le_trans (by norm_num) hx)
  have hval : psiProg x 4 2 = Real.log 2 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, psiProg_nat_eq_chebyshevPsiProg, chebyshevPsiProg_def]
    have h2_mem : 2 ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ n ≡ 2 [MOD 4]) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hfl2⟩, by decide⟩
    rw [← add_sum_erase _ _ h2_mem]
    have her : ∑ n ∈ ((Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ n ≡ 2 [MOD 4])).erase 2,
      ArithmeticFunction.vonMangoldt n = 0 := sum_eq_zero fun n hn ↦ by
      rcases mem_erase.mp hn with ⟨hne2, hnF⟩
      have hmod : n % 4 = 2 := (mem_filter.mp hnF).2
      by_contra hvn
      change ArithmeticFunction.vonMangoldt n ≠ 0 at hvn
      rcases ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvn with ⟨p, k, hp_pr, _, rfl⟩
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr.nat_prime).mp
        (Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ p ^ k))).symm
      subst hp2
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · exact hne2 rfl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk2
        rw [pow_add] at hmod
        omega
    rw [her, add_zero, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
  refine ⟨hval, ?_⟩
  rw [hval]
  exact le_mul_of_one_le_right (Real.log_nonneg (by norm_num))
    (by exact_mod_cast (Nat.le_log_of_pow_le (by norm_num) (by omega) : 1 ≤ Nat.log 2 ⌊x⌋₊))

/-- Linear main-term divergence `x / 4 ≤ |psiProg x 4 2 - x / φ(4)|` for `x ≥ 4`. -/
theorem quarter_mul_le_abs_psiProg_four_two_sub {x : ℝ} (hx : 4 ≤ x) : x / 4 ≤ |psiProg x 4 2 - x /
    (Nat.totient 4 : ℝ)| := by
  rw [(psiProg_four_two_eq_log_two (by linarith)).1, totient_four, Nat.cast_ofNat]
  have hlog2_lt1 : Real.log 2 < 1 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num)
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
  exact (by linarith : x / 4 ≤ -(Real.log 2 - x / 2)).trans (neg_le_abs _)

/-- **Sharpness Theorem (c)**: on the non-coprime residue class `a = 2, q = 4`, `psiProg x 4 2 - x
/ φ(4)` fails every polylogarithmic error bound `O(x / (log x)^A)` (`A > 0`). -/
theorem not_exists_polylog_psiProg_noncoprime_four_two {A : ℝ} (hA : 0 < A) : ¬ Nat.Coprime 2 4 ∧ ¬
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → |psiProg x 4 2 - x / (Nat.totient 4 : ℝ)| ≤ C * x / (Real.log
    x) ^ A := by
  refine ⟨by decide, fun ⟨C, hC, hbd⟩ ↦ ?_⟩
  let x : ℝ := Real.exp (max 2 ((5 * C) ^ (1 / A)))
  have hlog_x : Real.log x = max 2 ((5 * C) ^ (1 / A)) := Real.log_exp _
  have hx4 : 4 ≤ x := log_four_and_exp_two.2.trans (Real.exp_le_exp.mpr (le_max_left _ _))
  have hrp : 5 * C ≤ (Real.log x) ^ A := by
    have h := Real.rpow_le_rpow (by positivity) (hlog_x ▸ le_max_right _ _) hA.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hA.ne', Real.rpow_one] at h
  have hdiv : C * x / (Real.log x) ^ A ≤ x / 5 := by
    have hlp : 0 < Real.log x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
      (hlog_x ▸ le_max_left _ _)
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlp A) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hrp (by linarith : 0 ≤ x)]
  linarith [quarter_mul_le_abs_psiProg_four_two_sub hx4, hbd x (by linarith)]

end NumberTheory.SieveMethods.BilinearProgressionSum
