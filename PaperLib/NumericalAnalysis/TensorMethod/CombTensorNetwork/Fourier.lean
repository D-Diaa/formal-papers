module

public import PaperLib.Analysis.Fourier.DiscreteTorus
public import Mathlib.LinearAlgebra.Lagrange

import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Dyadic QTT-DFT Factorization and Spectral Low-Pass Filters for Comb Tensor Networks

Mathematical infrastructure for quantized tensor-train (QTT) discrete Fourier transforms and
separable three-dimensional spectral low-pass filtering on `2^L`-point grids:

1. **Dyadic binary indexing and phase factorization (`DyadicPhase`)**:
   `dyadicBit`, `dyadicNat`, `dyadicFrac`, and exact dyadic factorizations
   (`dyadic_phase_factorization` and `dyadic_idft_phase_factorization`) of the `2^L`-point DFT
   and IDFT phases under bit-reversal pairing `(i_ℓ, \hat{i}_{L - 1 - ℓ})`.
2. **Chebyshev–Lobatto nodes and Lagrange basis (`ChebyshevLobatto`)**:
   `chebyshevLobattoNode` on `[0, 1]` and `chebyshevLagrangeBasis` via Mathlib's
   `Lagrange.basis`, with monotonicity, nodal Kronecker property, and partition of unity.
3. **QTT-DFT cores, exactness, and uniform convergence (`QttDft`)**:
   `qttDftKernel`, `qttDftLeftCore`, `sum_qttDftKernel_eq_qttDftLeftCore`, `qttDftApprox`,
   exactness for `L = 1` (`qttDftApprox_one_eq_dft`) and zero frequency
   (`qttDftApprox_zero_freq_eq_one`), and uniform entrywise convergence `tendsto_qttDftApprox_dft`
   as the QTT rank `M → ∞` via Cauchy–Rolle remainders and the Chebyshev–Lobatto Lebesgue bound.
4. **Periodic spectral filters and 3D $\ell^2$-contraction (`SpectralFilters`)**:
   `periodicFreqDist`, `gaussianFilter`, `sigmoidFilter`, `spectralFilter3D` via `ZMod.piDFT` and
   `ZMod.piIDFT`, and the Plancherel $\ell^2$-contraction theorem
   `sum_norm_sq_spectralFilter3D_le`.

## Main declarations

* `PaperLib.CombTensorNetwork.dyadicBit`, `PaperLib.CombTensorNetwork.dyadicNat`,
  `PaperLib.CombTensorNetwork.dyadicNat_dyadicBit`, `PaperLib.CombTensorNetwork.dyadicFrac`,
  `PaperLib.CombTensorNetwork.dyadicFrac_def`, `PaperLib.CombTensorNetwork.dyadicFrac_last`,
  `PaperLib.CombTensorNetwork.dyadicFrac_castSucc`,
  `PaperLib.CombTensorNetwork.dyadicFrac_mem_Ico`,
  `PaperLib.CombTensorNetwork.dyadic_phase_factorization`,
  `PaperLib.CombTensorNetwork.dyadic_idft_phase_factorization`.
* `PaperLib.CombTensorNetwork.chebyshevLobattoNode`,
  `PaperLib.CombTensorNetwork.chebyshevLobattoNode_def`,
  `PaperLib.CombTensorNetwork.chebyshevLobattoNode_zero`,
  `PaperLib.CombTensorNetwork.chebyshevLobattoNode_last`,
  `PaperLib.CombTensorNetwork.chebyshevLobattoNode_strictMono`,
  `PaperLib.CombTensorNetwork.chebyshevLobattoNode_mem_Icc`,
  `PaperLib.CombTensorNetwork.chebyshevLagrangeBasis`,
  `PaperLib.CombTensorNetwork.eval_chebyshevLagrangeBasis_node`,
  `PaperLib.CombTensorNetwork.sum_eval_chebyshevLagrangeBasis_eq_one`.
* `PaperLib.CombTensorNetwork.qttDftKernel`, `PaperLib.CombTensorNetwork.qttDftLeftCore`,
  `PaperLib.CombTensorNetwork.sum_qttDftKernel_eq_qttDftLeftCore`,
  `PaperLib.CombTensorNetwork.qttDftApprox`, `PaperLib.CombTensorNetwork.qttDftApprox_def`,
  `PaperLib.CombTensorNetwork.qttDftApprox_one_eq_dft`,
  `PaperLib.CombTensorNetwork.qttDftApprox_zero_freq_eq_one`,
  `PaperLib.CombTensorNetwork.tendsto_qttDftApprox_dft`.
* `PaperLib.CombTensorNetwork.periodicFreqDist`, `PaperLib.CombTensorNetwork.gaussianFilter`,
  `PaperLib.CombTensorNetwork.gaussianFilter_eq_of_pos`,
  `PaperLib.CombTensorNetwork.gaussianFilter_pos`,
  `PaperLib.CombTensorNetwork.gaussianFilter_nonneg`,
  `PaperLib.CombTensorNetwork.gaussianFilter_le_one`, `PaperLib.CombTensorNetwork.sigmoidFilter`,
  `PaperLib.CombTensorNetwork.sigmoidFilter_eq_of_pos`,
  `PaperLib.CombTensorNetwork.sigmoidFilter_pos`,
  `PaperLib.CombTensorNetwork.sigmoidFilter_nonneg`,
  `PaperLib.CombTensorNetwork.sigmoidFilter_lt_one`, `PaperLib.CombTensorNetwork.spectralFilter3D`,
  `PaperLib.CombTensorNetwork.sum_norm_sq_spectralFilter3D_le`.

## References

* Wolfgang Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in
  Computational Mathematics 42, Springer, 2012, `doi:10.1007/978-3-642-28027-6`.
* Lloyd N. Trefethen, *Spectral Methods in MATLAB*, SIAM, 2000, `doi:10.1137/1.9780898719598`.
* Sergey Dolgov, Boris Khoromskij, and Dmitry Savostyanov, *Superfast Fourier Transform Using
  QTT Approximation*, Journal of Fourier Analysis and Applications (2012),
  `doi:10.1007/s00041-012-9227-4`.
* Boris N. Khoromskij, *O(d log N)-Quantics Approximation of N-d Tensors in High-Dimensional
  Numerical Modeling*, Constructive Approximation (2011), `doi:10.1007/s00365-011-9131-1`.
* Natalia Chepiga and Steven R. White, *Comb tensor networks*, Physical Review B 99 (2019),
  235426, `doi:10.1103/physrevb.99.235426`.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.CombTensorNetwork

/-! ### Dyadic Binary Indexing and Phase Factorization -/

section DyadicPhase

/-- Most-significant-bit-first dyadic bit `ℓ : Fin L` of `n : ℕ`:
`(n / 2 ^ (L - 1 - ℓ.1)) % 2`. -/
@[expose] def dyadicBit (L n : ℕ) (ℓ : Fin L) : ℕ :=
  (n / 2 ^ (L - 1 - ℓ.1)) % 2

/-- Definitional formula for `dyadicBit`. -/
theorem dyadicBit_def (L n : ℕ) (ℓ : Fin L) :
    dyadicBit L n ℓ = (n / 2 ^ (L - 1 - ℓ.1)) % 2 := rfl

/-- Every dyadic bit is strictly less than `2`. -/
theorem dyadicBit_lt_two (L n : ℕ) (ℓ : Fin L) : dyadicBit L n ℓ < 2 :=
  Nat.mod_lt _ (by norm_num)

/-- Every dyadic bit is either `0` or `1`. -/
theorem dyadicBit_eq_zero_or_one (L n : ℕ) (ℓ : Fin L) :
    dyadicBit L n ℓ = 0 ∨ dyadicBit L n ℓ = 1 := by
  have h := dyadicBit_lt_two L n ℓ
  omega

/-- All dyadic bits of `0` vanish. -/
@[simp, grind =]
theorem dyadicBit_zero (L : ℕ) (ℓ : Fin L) : dyadicBit L 0 ℓ = 0 := by
  simp [dyadicBit_def]

/-- Reconstructs a natural number from its `L`-bit MSB-first binary digit tuple `b : Fin L → ℕ`. -/
@[expose] def dyadicNat {L : ℕ} (b : Fin L → ℕ) : ℕ :=
  ∑ ℓ : Fin L, b ℓ * 2 ^ (L - 1 - ℓ.1)

/-- Definitional formula for `dyadicNat`. -/
theorem dyadicNat_def {L : ℕ} (b : Fin L → ℕ) :
    dyadicNat b = ∑ ℓ : Fin L, b ℓ * 2 ^ (L - 1 - ℓ.1) := rfl

private lemma mod_two_pow_succ (n k : ℕ) :
    n % 2 ^ (k + 1) = 2 ^ k * ((n / 2 ^ k) % 2) + n % 2 ^ k := by
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hdiv : n = (n / 2 ^ (k + 1)) * 2 * 2 ^ k + n % 2 ^ (k + 1) := by
    rw [mul_assoc, mul_comm 2 (2 ^ k), ← pow_succ, Nat.div_add_mod']
  have hsplit : n / 2 ^ k = (n / 2 ^ (k + 1)) * 2 + (n % 2 ^ (k + 1)) / 2 ^ k := by
    conv_lhs => rw [hdiv, add_comm, Nat.add_mul_div_right _ _ hpos, add_comm]
  have hlt : (n % 2 ^ (k + 1)) / 2 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos, mul_comm, ← pow_succ]
    exact Nat.mod_lt n (pow_pos (by norm_num) (k + 1))
  have hdiv2 : (n / 2 ^ k) % 2 = (n % 2 ^ (k + 1)) / 2 ^ k := by
    rw [hsplit, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hmodk : (n % 2 ^ (k + 1)) % 2 ^ k = n % 2 ^ k := by
    rw [pow_succ]; exact Nat.mod_mod_of_dvd n (dvd_mul_right _ 2)
  rw [hdiv2, ← hmodk, Nat.div_add_mod]

private lemma dyadicBit_mod_two_pow {L n : ℕ} (ℓ : Fin L) :
    dyadicBit L (n % 2 ^ L) ℓ = dyadicBit L n ℓ := by
  simp only [dyadicBit_def]
  set k : ℕ := L - 1 - ℓ.1
  have hmod : (n % 2 ^ L) % 2 ^ (k + 1) = n % 2 ^ (k + 1) := by
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show k + 1 ≤ L by omega)
    rw [hq]; exact Nat.mod_mod_of_dvd n (dvd_mul_right _ q)
  have hmk : (n % 2 ^ L) % 2 ^ k = n % 2 ^ k := by
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show k ≤ L by omega)
    rw [hq]; exact Nat.mod_mod_of_dvd n (dvd_mul_right _ q)
  have h1 := mod_two_pow_succ (n % 2 ^ L) k
  have h2 := mod_two_pow_succ n k
  rw [hmod, hmk] at h1
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  nlinarith

/-- MSB-first binary reconstruction recovers any natural number `n < 2 ^ L` from `dyadicBit L n`. -/
theorem dyadicNat_dyadicBit {L n : ℕ} (hn : n < 2 ^ L) :
    dyadicNat (dyadicBit L n) = n := by
  induction L generalizing n with
  | zero =>
      simp only [pow_zero] at hn
      have : n = 0 := by omega
      subst this; simp [dyadicNat_def]
  | succ L ih =>
      rw [dyadicNat_def, Fin.sum_univ_succ]
      have h0 : L + 1 - 1 - (0 : Fin (L + 1)).1 = L := by simp
      have hhi : n / 2 ^ L < 2 := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) L), mul_comm, ← pow_succ]; exact hn
      have hbit0 : dyadicBit (L + 1) n 0 = n / 2 ^ L := by
        rw [dyadicBit_def, h0, Nat.mod_eq_of_lt hhi]
      have hrem : n % 2 ^ L < 2 ^ L := Nat.mod_lt n (pow_pos (by norm_num) L)
      have hsum :
          ∑ x : Fin L, dyadicBit (L + 1) n x.succ * 2 ^ (L + 1 - 1 - x.succ.1) =
            ∑ x : Fin L, dyadicBit L (n % 2 ^ L) x * 2 ^ (L - 1 - x.1) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx : L + 1 - 1 - x.succ.1 = L - 1 - x.1 := by simp [Fin.val_succ]; omega
        rw [hx]; congr 1
        simp only [dyadicBit_def, hx]
        set k : ℕ := L - 1 - x.1
        have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
        have hmod : (n % 2 ^ L) % 2 ^ (k + 1) = n % 2 ^ (k + 1) := by
          obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show k + 1 ≤ L by omega)
          rw [hq]; exact Nat.mod_mod_of_dvd n (dvd_mul_right _ q)
        have hmk : (n % 2 ^ L) % 2 ^ k = n % 2 ^ k := by
          obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show k ≤ L by omega)
          rw [hq]; exact Nat.mod_mod_of_dvd n (dvd_mul_right _ q)
        have h1 := mod_two_pow_succ (n % 2 ^ L) k
        have h2 := mod_two_pow_succ n k
        rw [hmod, hmk] at h1
        nlinarith
      rw [hbit0, h0, hsum, ← dyadicNat_def, ih hrem, Nat.div_add_mod']

/-- The dyadic tail fraction of `n : ℕ` strictly to the right of bit `ℓ : Fin L`,
`(n % 2 ^ (L - 1 - ℓ.1)) / 2 ^ (L - 1 - ℓ.1) ∈ [0, 1)`. -/
@[expose] noncomputable def dyadicFrac (L n : ℕ) (ℓ : Fin L) : ℝ :=
  ((n % 2 ^ (L - 1 - ℓ.1) : ℕ) : ℝ) / (2 : ℝ) ^ (L - 1 - ℓ.1)

/-- Definitional formula for `dyadicFrac`. -/
theorem dyadicFrac_def (L n : ℕ) (ℓ : Fin L) :
    dyadicFrac L n ℓ = ((n % 2 ^ (L - 1 - ℓ.1) : ℕ) : ℝ) / (2 : ℝ) ^ (L - 1 - ℓ.1) := rfl

/-- At the least-significant bit `Fin.last m`, the dyadic tail fraction vanishes. -/
@[simp, grind =]
theorem dyadicFrac_last (m n : ℕ) :
    dyadicFrac (m + 1) n (Fin.last m) = 0 := by
  simp [dyadicFrac_def, Nat.mod_one]

/-- Horner-style recurrence for `dyadicFrac` stepping right-to-left from `j.succ` to
`j.castSucc`. -/
theorem dyadicFrac_castSucc {m : ℕ} (n : ℕ) (j : Fin m) :
    dyadicFrac (m + 1) n j.castSucc =
      ((dyadicBit (m + 1) n j.succ : ℝ) + dyadicFrac (m + 1) n j.succ) / 2 := by
  set k : ℕ := m - 1 - j.1
  have hk1 : m + 1 - 1 - j.castSucc.1 = k + 1 := by simp only [Fin.val_castSucc, k]; omega
  have hk0 : m + 1 - 1 - j.succ.1 = k := by simp only [Fin.val_succ, k]; omega
  rw [dyadicFrac_def, dyadicBit_def, dyadicFrac_def, hk1, hk0, mod_two_pow_succ n k]
  push_cast
  have hk_pos : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [pow_succ]; field_simp

/-- Every dyadic tail fraction lies in `[0, 1)`. -/
theorem dyadicFrac_mem_Ico (L n : ℕ) (ℓ : Fin L) :
    dyadicFrac L n ℓ ∈ Set.Ico (0 : ℝ) 1 := by
  rw [dyadicFrac_def, Set.mem_Ico]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (L - 1 - ℓ.1) := pow_pos zero_lt_two _
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpow.le, ?_⟩
  rw [div_lt_one hpow]
  exact_mod_cast Nat.mod_lt n (pow_pos (by norm_num) _)

/-- **Dyadic DFT phase factorization**: for any bit length `L` and indices `iHat i : ℕ`, the DFT
phase `exp(-2πi * i * iHat / 2^L)` factors over `ℓ : Fin L` with bit-reversed output pairing
`(dyadicBit L i ℓ, dyadicBit L iHat ℓ.rev)`. -/
theorem dyadic_phase_factorization (L iHat i : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * ((i : ℂ) * (iHat : ℂ) / (2 : ℂ) ^ L)) =
      ∏ ℓ : Fin L,
        Complex.exp (-Real.pi * Complex.I * (dyadicBit L iHat ℓ.rev : ℂ) *
          ((dyadicBit L i ℓ : ℂ) + (dyadicFrac L i ℓ : ℂ))) := by
  let m : ℕ := iHat % 2 ^ L
  have hm_lt : m < 2 ^ L := Nat.mod_lt iHat (pow_pos (by norm_num) L)
  have hm_nat : m = ∑ ℓ : Fin L, dyadicBit L m ℓ.rev * 2 ^ ℓ.1 := by
    have hrev := Equiv.sum_comp Fin.revPerm
      (fun r : Fin L ↦ dyadicBit L m r * 2 ^ (L - 1 - r.1))
    rw [← dyadicNat_def, dyadicNat_dyadicBit hm_lt] at hrev
    nth_rw 1 [← hrev]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hval : L - 1 - ℓ.rev.1 = ℓ.1 := by simp only [Fin.val_rev]; omega
    change dyadicBit L m ℓ.rev * 2 ^ (L - 1 - ℓ.rev.1) = _
    rw [hval]
  let K₁ : ℕ := i * (iHat / 2 ^ L)
  let K₂ : ℕ := ∑ ℓ : Fin L, dyadicBit L m ℓ.rev * (i / 2 ^ (L - ℓ.1))
  have hiHat_split : (iHat : ℂ) = ((iHat / 2 ^ L : ℕ) : ℂ) * (2 : ℂ) ^ L + (m : ℂ) := by
    have h' : iHat = (iHat / 2 ^ L) * 2 ^ L + m := (Nat.div_add_mod' iHat (2 ^ L)).symm
    exact_mod_cast h'
  have h2L : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
  have hsplit_term : ∀ ℓ : Fin L,
      ((i : ℂ) * (2 : ℂ) ^ ℓ.1 / (2 : ℂ) ^ L) =
        ((i / 2 ^ (L - ℓ.1) : ℕ) : ℂ) +
          ((dyadicBit L i ℓ : ℂ) + (dyadicFrac L i ℓ : ℂ)) / 2 := by
    intro ℓ
    set k : ℕ := L - 1 - ℓ.1
    have hL : L = k + 1 + ℓ.1 := by omega
    have hLk : L - ℓ.1 = k + 1 := by omega
    have hidiv : i = (i / 2 ^ (k + 1)) * 2 ^ (k + 1) +
        (2 ^ k * dyadicBit L i ℓ + i % 2 ^ k) := by
      rw [dyadicBit_def, ← show L - 1 - ℓ.1 = k from rfl, ← mod_two_pow_succ i k]
      exact (Nat.div_add_mod' i (2 ^ (k + 1))).symm
    have hidivC : (i : ℂ) = ((i / 2 ^ (k + 1) : ℕ) : ℂ) * (2 : ℂ) ^ (k + 1) +
        ((2 : ℂ) ^ k * (dyadicBit L i ℓ : ℂ) + ((i % 2 ^ k : ℕ) : ℂ)) := by exact_mod_cast hidiv
    have h2powL : (2 : ℂ) ^ L = (2 : ℂ) ^ (k + 1 + ℓ.1) := by nth_rw 1 [hL]
    rw [hLk, dyadicFrac_def, show L - 1 - ℓ.1 = k from rfl, h2powL, pow_add, hidivC]
    push_cast
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    have h2l : (2 : ℂ) ^ ℓ.1 ≠ 0 := pow_ne_zero ℓ.1 two_ne_zero
    simp only [pow_succ]; field_simp
  have hphase :
      -2 * Real.pi * Complex.I * ((i : ℂ) * (iHat : ℂ) / (2 : ℂ) ^ L) =
        ((-(K₁ + K₂ : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          ∑ ℓ : Fin L, -Real.pi * Complex.I * (dyadicBit L iHat ℓ.rev : ℂ) *
            ((dyadicBit L i ℓ : ℂ) + (dyadicFrac L i ℓ : ℂ)) := by
    have hmC : (m : ℂ) = ∑ ℓ : Fin L, (dyadicBit L m ℓ.rev : ℂ) * (2 : ℂ) ^ ℓ.1 := by
      exact_mod_cast hm_nat
    have hK₁ : (i : ℂ) * (((iHat / 2 ^ L : ℕ) : ℂ) * (2 : ℂ) ^ L) / (2 : ℂ) ^ L = (K₁ : ℂ) := by
      rw [show (i : ℂ) * (((iHat / 2 ^ L : ℕ) : ℂ) * (2 : ℂ) ^ L) =
          (K₁ : ℂ) * (2 : ℂ) ^ L by simp [K₁]; ring, mul_div_cancel_right₀ _ h2L]
    have hK₂ : (K₂ : ℂ) =
        ∑ ℓ : Fin L, (dyadicBit L m ℓ.rev : ℂ) * ((i / 2 ^ (L - ℓ.1) : ℕ) : ℂ) := by simp [K₂]
    have hsum_eq :
        ∑ ℓ : Fin L, (i : ℂ) * ((dyadicBit L m ℓ.rev : ℂ) * (2 : ℂ) ^ ℓ.1) / (2 : ℂ) ^ L =
          (K₂ : ℂ) + ∑ ℓ : Fin L, (dyadicBit L iHat ℓ.rev : ℂ) *
            ((dyadicBit L i ℓ : ℂ) + (dyadicFrac L i ℓ : ℂ)) / 2 := by
      rw [hK₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [show (i : ℂ) * ((dyadicBit L m ℓ.rev : ℂ) * (2 : ℂ) ^ ℓ.1) / (2 : ℂ) ^ L =
          (dyadicBit L m ℓ.rev : ℂ) * ((i : ℂ) * (2 : ℂ) ^ ℓ.1 / (2 : ℂ) ^ L) by ring,
        hsplit_term ℓ, dyadicBit_mod_two_pow ℓ.rev]
      ring
    rw [hiHat_split, mul_add, add_div, hK₁, hmC, Finset.mul_sum, Finset.sum_div, hsum_eq,
      Int.cast_neg, Int.cast_natCast, Nat.cast_add, mul_add, mul_add, Finset.mul_sum]
    have hfirst : -2 * (Real.pi : ℂ) * Complex.I * ((K₁ : ℂ) + (K₂ : ℂ)) =
        -((K₁ : ℂ) + (K₂ : ℂ)) * (2 * Real.pi * Complex.I) := by ring
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (K₁ : ℂ) +
        (-2 * (Real.pi : ℂ) * Complex.I * (K₂ : ℂ) +
          ∑ ℓ : Fin L, -2 * (Real.pi : ℂ) * Complex.I *
            ((dyadicBit L iHat ℓ.rev : ℂ) *
              ((dyadicBit L i ℓ : ℂ) + (dyadicFrac L i ℓ : ℂ)) / 2)) =
        -2 * (Real.pi : ℂ) * Complex.I * ((K₁ : ℂ) + (K₂ : ℂ)) +
          ∑ ℓ : Fin L, -2 * (Real.pi : ℂ) * Complex.I *
            ((dyadicBit L iHat ℓ.rev : ℂ) *
              ((dyadicBit L i ℓ : ℂ) + (dyadicFrac L i ℓ : ℂ)) / 2) by ring, hfirst]
    congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_sum]

/-- **Dyadic IDFT phase factorization**: inverse DFT counterpart of `dyadic_phase_factorization`. -/
theorem dyadic_idft_phase_factorization (L iHat i : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) * (iHat : ℂ) / (2 : ℂ) ^ L)) =
      ∏ ℓ : Fin L,
        Complex.exp (Real.pi * Complex.I * (dyadicBit L iHat ℓ.rev : ℂ) *
          ((dyadicBit L i ℓ : ℂ) + (dyadicFrac L i ℓ : ℂ))) := by
  have hconj := congrArg (starRingEnd ℂ) (dyadic_phase_factorization L iHat i)
  rw [← Complex.exp_conj, map_prod] at hconj
  have h1 : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * ((i : ℂ) * (iHat : ℂ) / (2 : ℂ) ^ L)) =
      2 * Real.pi * Complex.I * ((i : ℂ) * (iHat : ℂ) / (2 : ℂ) ^ L) := by
    simp [map_div₀, map_ofNat]
  rw [h1] at hconj
  refine hconj.trans (Finset.prod_congr rfl fun ℓ _ ↦ ?_)
  rw [← Complex.exp_conj]
  congr 1; simp

end DyadicPhase

/-! ### Chebyshev–Lobatto Nodes and Lagrange Basis -/

section ChebyshevLobatto

/-- The `d`-th Chebyshev–Lobatto node on `[0, 1]` for degree `M` (`d : Fin (M + 1)`):
`(1 - cos(π d / M)) / 2`. -/
@[expose] noncomputable def chebyshevLobattoNode (M : ℕ) (d : Fin (M + 1)) : ℝ :=
  (1 - Real.cos (Real.pi * (d : ℝ) / M)) / 2

/-- Definitional formula for `chebyshevLobattoNode`. -/
theorem chebyshevLobattoNode_def (M : ℕ) (d : Fin (M + 1)) :
    chebyshevLobattoNode M d = (1 - Real.cos (Real.pi * (d : ℝ) / M)) / 2 := rfl

/-- The initial Chebyshev–Lobatto node (`d = 0`) is always `0`. -/
@[simp, grind =]
theorem chebyshevLobattoNode_zero (M : ℕ) : chebyshevLobattoNode M 0 = 0 := by
  simp [chebyshevLobattoNode_def]

/-- For `1 ≤ M`, the final Chebyshev–Lobatto node (`d = Fin.last M`) is `1`. -/
@[simp, grind =]
theorem chebyshevLobattoNode_last {M : ℕ} (hM : 1 ≤ M) :
    chebyshevLobattoNode M (Fin.last M) = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebyshevLobattoNode_def, Fin.val_last, mul_div_cancel_right₀ _ hM0, Real.cos_pi]
  norm_num

/-- For `1 ≤ M`, the Chebyshev–Lobatto nodes on `[0, 1]` are strictly increasing. -/
theorem chebyshevLobattoNode_strictMono {M : ℕ} (hM : 1 ≤ M) :
    StrictMono (chebyshevLobattoNode M) := by
  intro i j hij
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hi0 : 0 ≤ Real.pi * (i : ℝ) / M := by positivity
  have hj_le : Real.pi * (j : ℝ) / M ≤ Real.pi := by
    rw [div_le_iff₀ hMpos]
    have hjM : (j : ℝ) ≤ M := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    nlinarith [Real.pi_pos]
  have hlt : Real.pi * (i : ℝ) / M < Real.pi * (j : ℝ) / M := by
    gcongr
    exact Nat.cast_lt.mpr hij
  have hcos : Real.cos (Real.pi * (j : ℝ) / M) < Real.cos (Real.pi * (i : ℝ) / M) :=
    Real.strictAntiOn_cos ⟨hi0, hlt.le.trans hj_le⟩ ⟨by positivity, hj_le⟩ hlt
  rw [chebyshevLobattoNode_def, chebyshevLobattoNode_def]
  linarith

/-- For every `M : ℕ`, the Chebyshev–Lobatto nodes are pairwise distinct. -/
theorem chebyshevLobattoNode_injective (M : ℕ) :
    Function.Injective (chebyshevLobattoNode M) := by
  cases M with
  | zero => intro i j _; fin_cases i; fin_cases j; rfl
  | succ m => exact (chebyshevLobattoNode_strictMono (Nat.succ_pos m)).injective

/-- Every Chebyshev–Lobatto node lies in `[0, 1]`. -/
theorem chebyshevLobattoNode_mem_Icc (M : ℕ) (d : Fin (M + 1)) :
    chebyshevLobattoNode M d ∈ Set.Icc (0 : ℝ) 1 := by
  rw [chebyshevLobattoNode_def, Set.mem_Icc]
  have h1 := Real.neg_one_le_cos (Real.pi * (d : ℝ) / M)
  have h2 := Real.cos_le_one (Real.pi * (d : ℝ) / M)
  constructor <;> linarith

/-- The `c`-th degree-`M` Lagrange interpolating basis polynomial on the Chebyshev–Lobatto nodes
`chebyshevLobattoNode M`. -/
@[expose] noncomputable def chebyshevLagrangeBasis (M : ℕ) (c : Fin (M + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (chebyshevLobattoNode M) c

/-- Definitional formula for `chebyshevLagrangeBasis`. -/
theorem chebyshevLagrangeBasis_def (M : ℕ) (c : Fin (M + 1)) :
    chebyshevLagrangeBasis M c = Lagrange.basis Finset.univ (chebyshevLobattoNode M) c := rfl

/-- Kronecker delta property of `chebyshevLagrangeBasis` at the Chebyshev–Lobatto nodes. -/
@[simp, grind =]
theorem eval_chebyshevLagrangeBasis_node (M : ℕ) (c d : Fin (M + 1)) :
    (chebyshevLagrangeBasis M c).eval (chebyshevLobattoNode M d) = if c = d then 1 else 0 := by
  rw [chebyshevLagrangeBasis_def]
  by_cases h : c = d
  · subst h
    simp [Lagrange.eval_basis_self (chebyshevLobattoNode_injective M).injOn (Finset.mem_univ c)]
  · simp [h, Lagrange.eval_basis_of_ne h (Finset.mem_univ d)]

/-- Partition of unity for `chebyshevLagrangeBasis`: the basis polynomials sum to `1`
everywhere. -/
theorem sum_eval_chebyshevLagrangeBasis_eq_one (M : ℕ) (t : ℝ) :
    ∑ c : Fin (M + 1), (chebyshevLagrangeBasis M c).eval t = 1 := by
  simp_rw [chebyshevLagrangeBasis_def, ← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (chebyshevLobattoNode_injective M).injOn Finset.univ_nonempty,
    Polynomial.eval_one]

end ChebyshevLobatto

/-! ### QTT-DFT Cores, Exactness, and Uniform Convergence -/

section QttDft

/-- Interior QTT-DFT core tensor entry `k(a, b, c, d) = P^c((a + α_d)/2) * exp(-πi b (a + α_d))`
for degree-`M` Chebyshev–Lobatto interpolation. -/
@[expose] noncomputable def qttDftKernel (M a b : ℕ) (c d : Fin (M + 1)) : ℂ :=
  (((chebyshevLagrangeBasis M c).eval (((a : ℝ) + chebyshevLobattoNode M d) / 2) : ℝ) : ℂ) *
    Complex.exp (-Real.pi * Complex.I * (b : ℂ) * ((a : ℂ) + (chebyshevLobattoNode M d : ℂ)))

/-- Definitional formula for `qttDftKernel`. -/
theorem qttDftKernel_def (M a b : ℕ) (c d : Fin (M + 1)) :
    qttDftKernel M a b c d =
      (((chebyshevLagrangeBasis M c).eval
        (((a : ℝ) + chebyshevLobattoNode M d) / 2) : ℝ) : ℂ) *
      Complex.exp (-Real.pi * Complex.I * (b : ℂ) *
        ((a : ℂ) + (chebyshevLobattoNode M d : ℂ))) := rfl

/-- Leftmost QTT-DFT core tensor entry `f^1_{a, b, 0, d} = exp(-πi b (a + α_d))`. -/
@[expose] noncomputable def qttDftLeftCore (M a b : ℕ) (d : Fin (M + 1)) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (b : ℂ) * ((a : ℂ) + (chebyshevLobattoNode M d : ℂ)))

/-- Definitional formula for `qttDftLeftCore`. -/
theorem qttDftLeftCore_def (M a b : ℕ) (d : Fin (M + 1)) :
    qttDftLeftCore M a b d =
      Complex.exp (-Real.pi * Complex.I * (b : ℂ) *
        ((a : ℂ) + (chebyshevLobattoNode M d : ℂ))) := rfl

/-- Contracting the left bond index `c` of `qttDftKernel` collapses the Lagrange partition of
unity to `qttDftLeftCore`. -/
theorem sum_qttDftKernel_eq_qttDftLeftCore (M a b : ℕ) (d : Fin (M + 1)) :
    ∑ c : Fin (M + 1), qttDftKernel M a b c d = qttDftLeftCore M a b d := by
  simp_rw [qttDftKernel_def, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_eval_chebyshevLagrangeBasis_eq_one, Complex.ofReal_one, one_mul, qttDftLeftCore_def]

/-- Rank-`M` QTT-DFT matrix entry at `(iHat, i) : Fin (2 ^ L) × Fin (2 ^ L)` obtained by
contracting the `L` bit-reversed QTT cores `qttDftLeftCore` and `qttDftKernel` with boundary
condition `τ_{L+1} = 0`. -/
@[expose] noncomputable def qttDftApprox : (L M : ℕ) → Fin (2 ^ L) → Fin (2 ^ L) → ℂ
  | 0, _, _, _ => 1
  | m + 1, M, iHat, i =>
      ∑ τ : Fin m → Fin (M + 1),
        qttDftLeftCore M (dyadicBit (m + 1) i.1 0)
          (dyadicBit (m + 1) iHat.1 (Fin.last m))
          (if h : 0 < m then τ ⟨0, h⟩ else 0) *
        ∏ k : Fin m,
          qttDftKernel M (dyadicBit (m + 1) i.1 k.succ)
            (dyadicBit (m + 1) iHat.1 k.succ.rev) (τ k)
            (if h : k.1 + 1 < m then τ ⟨k.1 + 1, h⟩ else 0)

/-- Definitional tensor-train contraction formula for `qttDftApprox` (`L = m + 1 ≥ 1`). -/
theorem qttDftApprox_def (m M : ℕ) (iHat i : Fin (2 ^ (m + 1))) :
    qttDftApprox (m + 1) M iHat i =
      ∑ τ : Fin m → Fin (M + 1),
        qttDftLeftCore M (dyadicBit (m + 1) i.1 0)
          (dyadicBit (m + 1) iHat.1 (Fin.last m))
          (if h : 0 < m then τ ⟨0, h⟩ else 0) *
        ∏ k : Fin m,
          qttDftKernel M (dyadicBit (m + 1) i.1 k.succ)
            (dyadicBit (m + 1) iHat.1 k.succ.rev) (τ k)
            (if h : k.1 + 1 < m then τ ⟨k.1 + 1, h⟩ else 0) := rfl

/-- Exactness at `L = 1`: the `2`-point QTT-DFT equals the exact `2`-point DFT for every `M`. -/
theorem qttDftApprox_one_eq_dft (M : ℕ) (iHat i : Fin (2 ^ 1)) :
    qttDftApprox 1 M iHat i =
      Complex.exp (-2 * Real.pi * Complex.I * ((i.1 : ℂ) * (iHat.1 : ℂ) / 2)) := by
  rw [qttDftApprox_def, Fintype.sum_unique]
  simp only [Nat.lt_irrefl, ↓reduceDIte, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    qttDftLeftCore_def, chebyshevLobattoNode_zero, Complex.ofReal_zero, add_zero]
  have hfac : Complex.exp (-2 * Real.pi * Complex.I * ((i.1 : ℂ) * (iHat.1 : ℂ) / 2)) =
      ∏ ℓ : Fin 1, Complex.exp (-Real.pi * Complex.I * (dyadicBit 1 iHat.1 ℓ.rev : ℂ) *
        ((dyadicBit 1 i.1 ℓ : ℂ) + (dyadicFrac 1 i.1 ℓ : ℂ))) := by
    simpa using dyadic_phase_factorization 1 iHat.1 i.1
  have h0last : (0 : Fin 1) = Fin.last 0 := rfl
  rw [hfac, Fin.prod_univ_one, h0last, dyadicFrac_last]
  simp

private noncomputable def qttDftEval (m M iHat i : ℕ) : ℕ → ℝ → ℂ
  | 0, t =>
      Complex.exp (-Real.pi * Complex.I * (dyadicBit (m + 1) iHat (Fin.last m) : ℂ) *
        ((dyadicBit (m + 1) i 0 : ℂ) + (t : ℂ)))
  | r + 1, t =>
      let idx : Fin (m + 1) := ⟨min (r + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
      (∑ c : Fin (M + 1),
        (((chebyshevLagrangeBasis M c).eval
          (((dyadicBit (m + 1) i idx : ℝ) + t) / 2) : ℝ) : ℂ) *
        qttDftEval m M iHat i r (chebyshevLobattoNode M c)) *
      Complex.exp (-Real.pi * Complex.I * (dyadicBit (m + 1) iHat idx.rev : ℂ) *
        ((dyadicBit (m + 1) i idx : ℂ) + (t : ℂ)))

private noncomputable def qttDftExact (m iHat i : ℕ) : ℕ → ℝ → ℂ
  | 0, t =>
      Complex.exp (-Real.pi * Complex.I * (dyadicBit (m + 1) iHat (Fin.last m) : ℂ) *
        ((dyadicBit (m + 1) i 0 : ℂ) + (t : ℂ)))
  | r + 1, t =>
      let idx : Fin (m + 1) := ⟨min (r + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
      qttDftExact m iHat i r (((dyadicBit (m + 1) i idx : ℝ) + t) / 2) *
      Complex.exp (-Real.pi * Complex.I * (dyadicBit (m + 1) iHat idx.rev : ℂ) *
        ((dyadicBit (m + 1) i idx : ℂ) + (t : ℂ)))

private lemma qttDftPartial_eq_eval (m M iHat i : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ m) (d : Fin (M + 1)),
      (∑ τ : Fin r → Fin (M + 1),
        qttDftLeftCore M (dyadicBit (m + 1) i 0) (dyadicBit (m + 1) iHat (Fin.last m))
          (if h : 0 < r then τ ⟨0, h⟩ else d) *
        ∏ k : Fin r,
          qttDftKernel M (dyadicBit (m + 1) i (Fin.castLE (by omega) k.succ))
            (dyadicBit (m + 1) iHat (Fin.castLE (by omega) k.succ).rev) (τ k)
            (if h : k.1 + 1 < r then τ ⟨k.1 + 1, h⟩ else d)) =
        qttDftEval m M iHat i r (chebyshevLobattoNode M d) := by
  intro r
  induction r with
  | zero => intro hr d; rw [Fintype.sum_unique]; simp [qttDftLeftCore_def, qttDftEval]
  | succ r ih =>
      intro hr d
      have hr' : r ≤ m := Nat.le_of_succ_le hr
      let e := Fin.insertNthEquiv (fun _ : Fin (r + 1) ↦ Fin (M + 1)) (Fin.last r)
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hidx : (⟨min (r + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) =
          ⟨r + 1, Nat.lt_succ_of_le hr⟩ := Fin.ext (min_eq_left hr)
      rw [qttDftEval, hidx, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have he_last : ∀ τ' : Fin r → Fin (M + 1), e (c, τ') (Fin.last r) = c := fun τ' ↦ by
        simp [e]
      have he_cast : ∀ (τ' : Fin r → Fin (M + 1)) (k : Fin r),
          e (c, τ') k.castSucc = τ' k := fun τ' k ↦ by
        simp [e]
      have hterm : ∀ τ' : Fin r → Fin (M + 1),
          qttDftLeftCore M (dyadicBit (m + 1) i 0) (dyadicBit (m + 1) iHat (Fin.last m))
            (if h : 0 < r + 1 then e (c, τ') ⟨0, h⟩ else d) *
          ∏ k : Fin (r + 1),
            qttDftKernel M (dyadicBit (m + 1) i ⟨k.1 + 1, by omega⟩)
              (dyadicBit (m + 1) iHat (⟨k.1 + 1, by omega⟩ : Fin (m + 1)).rev)
              (e (c, τ') k)
              (if h : k.1 + 1 < r + 1 then e (c, τ') ⟨k.1 + 1, h⟩ else d) =
          (qttDftLeftCore M (dyadicBit (m + 1) i 0) (dyadicBit (m + 1) iHat (Fin.last m))
            (if h : 0 < r then τ' ⟨0, h⟩ else c) *
          ∏ k : Fin r,
            qttDftKernel M (dyadicBit (m + 1) i ⟨k.1 + 1, by omega⟩)
              (dyadicBit (m + 1) iHat (⟨k.1 + 1, by omega⟩ : Fin (m + 1)).rev)
              (τ' k) (if h : k.1 + 1 < r then τ' ⟨k.1 + 1, h⟩ else c)) *
          qttDftKernel M (dyadicBit (m + 1) i ⟨r + 1, Nat.lt_succ_of_le hr⟩)
            (dyadicBit (m + 1) iHat (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)).rev) c d := by
        intro τ'
        have hleft : (if h : 0 < r + 1 then e (c, τ') ⟨0, h⟩ else d) =
            if h : 0 < r then τ' ⟨0, h⟩ else c := by
          rw [dite_eq_left (Nat.succ_pos r)]
          split_ifs with h2
          · simpa [Fin.castSucc_mk] using he_cast τ' ⟨0, h2⟩
          · have hr0 : r = 0 := by omega
            subst hr0; simpa using he_last τ'
        have hnot : ¬ ((Fin.last r).1 + 1 < r + 1) := by simp
        rw [hleft, Fin.prod_univ_castSucc, he_last τ', dite_eq_right hnot, ← mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_castSucc]
        have hklt : k.1 + 1 < r + 1 := Nat.succ_lt_succ k.isLt
        rw [he_cast τ' k, dite_eq_left hklt]
        by_cases hkr : k.1 + 1 < r
        · rw [dite_eq_left hkr]; exact congrArg _ (he_cast τ' ⟨k.1 + 1, hkr⟩)
        · rw [dite_eq_right hkr]
          have hlast_eq : (⟨k.1 + 1, hklt⟩ : Fin (r + 1)) = Fin.last r := by
            ext; simp only [Fin.val_last]; omega
          rw [hlast_eq, he_last τ']
      calc (∑ τ' : Fin r → Fin (M + 1),
            qttDftLeftCore M (dyadicBit (m + 1) i 0) (dyadicBit (m + 1) iHat (Fin.last m))
              (if h : 0 < r + 1 then e (c, τ') ⟨0, h⟩ else d) *
            ∏ k : Fin (r + 1),
              qttDftKernel M (dyadicBit (m + 1) i (Fin.castLE (by omega) k.succ))
                (dyadicBit (m + 1) iHat (Fin.castLE (by omega) k.succ).rev)
                (e (c, τ') k)
                (if h : k.1 + 1 < r + 1 then e (c, τ') ⟨k.1 + 1, h⟩ else d))
          = ∑ τ' : Fin r → Fin (M + 1),
              (qttDftLeftCore M (dyadicBit (m + 1) i 0) (dyadicBit (m + 1) iHat (Fin.last m))
                (if h : 0 < r then τ' ⟨0, h⟩ else c) *
              ∏ k : Fin r,
                qttDftKernel M (dyadicBit (m + 1) i (Fin.castLE (by omega) k.succ))
                  (dyadicBit (m + 1) iHat (Fin.castLE (by omega) k.succ).rev)
                  (τ' k) (if h : k.1 + 1 < r then τ' ⟨k.1 + 1, h⟩ else c)) *
              qttDftKernel M (dyadicBit (m + 1) i ⟨r + 1, Nat.lt_succ_of_le hr⟩)
                (dyadicBit (m + 1) iHat (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)).rev)
                c d := Finset.sum_congr rfl fun τ' _ ↦ hterm τ'
        _ = qttDftEval m M iHat i r (chebyshevLobattoNode M c) *
              qttDftKernel M (dyadicBit (m + 1) i ⟨r + 1, Nat.lt_succ_of_le hr⟩)
                (dyadicBit (m + 1) iHat (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)).rev)
                c d := by rw [← Finset.sum_mul, ih hr' c]
        _ = _ := by rw [qttDftKernel_def]; ring

private lemma qttDftApprox_eq_qttDftEval (m M : ℕ) (iHat i : Fin (2 ^ (m + 1))) :
    qttDftApprox (m + 1) M iHat i = qttDftEval m M iHat.1 i.1 m 0 := by
  rw [qttDftApprox_def, ← chebyshevLobattoNode_zero M,
    ← qttDftPartial_eq_eval m M iHat.1 i.1 m le_rfl 0]
  rfl

/-- Zero-frequency exactness: for every `L ≥ 1`, `M : ℕ`, and `i : Fin (2 ^ L)`, the QTT-DFT at
frequency `iHat = 0` equals `1`. -/
theorem qttDftApprox_zero_freq_eq_one {L : ℕ} (hL : 1 ≤ L) (M : ℕ) (i : Fin (2 ^ L)) :
    qttDftApprox L M 0 i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [qttDftApprox_eq_qttDftEval]
  have hconst : ∀ r t, qttDftEval m M 0 i.1 r t = 1 := by
    intro r
    induction r with
    | zero => intro t; simp [qttDftEval]
    | succ r ih =>
        intro t
        simp only [qttDftEval, dyadicBit_zero, Nat.cast_zero, mul_zero,
          zero_mul, Complex.exp_zero, mul_one, ih, ← Complex.ofReal_sum,
          sum_eval_chebyshevLagrangeBasis_eq_one, Complex.ofReal_one]
  exact hconst m 0

/-! #### Lebesgue bound on Chebyshev–Lobatto nodes and Cauchy–Rolle uniform convergence -/

private lemma sum_range_two_mul_cos (M : ℕ) (hM : 1 ≤ M) (m : ℤ) :
    (∑ k ∈ Finset.range (2 * M), Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / M)) =
      if (2 * (M : ℤ)) ∣ m then (2 * M : ℝ) else 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0C : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
  let θ : ℝ := Real.pi * (m : ℝ) / M
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hre : (∑ k ∈ Finset.range (2 * M), Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / M)) =
      (∑ k ∈ Finset.range (2 * M), ζ ^ k).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ζ, ← Complex.exp_nat_mul]
    rw [show (k : ℂ) * (Complex.I * (θ : ℂ)) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
    congr 1; dsimp [θ]; ring
  rw [hre]
  by_cases hdvd : (2 * (M : ℤ)) ∣ m
  · have hdvd' : (2 * (M : ℤ)) ∣ m := hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hζ : ζ = 1 := by
      have hmC : (m : ℂ) = 2 * (M : ℂ) * (t : ℂ) := by exact_mod_cast ht
      dsimp [ζ, θ]
      push_cast
      rw [hmC, show Complex.I * (Real.pi * (2 * (M : ℂ) * (t : ℂ)) / M) =
          (t : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hM0C],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hdvd', hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      have him : θ = (t : ℝ) * (2 * Real.pi) := by
        simpa [Complex.mul_im] using congrArg Complex.im ht
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hmeq : (m : ℝ) = ((2 * (M : ℤ) * t : ℤ) : ℝ) := by
        dsimp [θ] at him
        push_cast; field_simp [hM0, hpi] at him ⊢; linarith
      exact hdvd ⟨t, by exact_mod_cast hmeq⟩
    have hζpow : ζ ^ (2 * M) = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      rw [show ((2 * M : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by dsimp [θ]; push_cast; field_simp [hM0C],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hdvd, geom_sum_eq hζ_ne, hζpow]

private lemma sum_Ico_cos_symm (M : ℕ) (hM : 1 ≤ M) (m : ℤ) :
    1 + (-1 : ℝ) ^ m + 2 * ∑ k ∈ Finset.Ico 1 M, Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / M) =
      ∑ k ∈ Finset.range (2 * M), Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / M) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : Finset.range (2 * M) =
      insert 0 (Finset.Ico 1 M ∪ insert M (Finset.Ico (M + 1) (2 * M))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_union (by
    rw [Finset.disjoint_left]; intro k hk; simp only [Finset.mem_insert, Finset.mem_Ico] at hk ⊢
    omega), Finset.sum_insert (by simp)]
  have h0 : Real.cos (Real.pi * ((0 : ℕ) : ℝ) * (m : ℝ) / M) = 1 := by simp
  have hMcos : Real.cos (Real.pi * (M : ℝ) * (m : ℝ) / M) = (-1 : ℝ) ^ m := by
    rw [show Real.pi * (M : ℝ) * (m : ℝ) / M = (m : ℝ) * Real.pi by field_simp [hM0],
      Real.cos_int_mul_pi]
  have htail :
      ∑ k ∈ Finset.Ico (M + 1) (2 * M), Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / M) =
        ∑ j ∈ Finset.Ico 1 M, Real.cos (Real.pi * (j : ℝ) * (m : ℝ) / M) := by
    refine Finset.sum_bij (fun k _ ↦ 2 * M - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj
      exact ⟨2 * M - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      have hcast : ((2 * M - k : ℕ) : ℝ) = 2 * (M : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast, show Real.pi * (2 * (M : ℝ) - (k : ℝ)) * (m : ℝ) / (M : ℝ) =
          ((m : ℤ) : ℝ) * (2 * Real.pi) - Real.pi * (k : ℝ) * (m : ℝ) / (M : ℝ) by
        field_simp [hM0], Real.cos_int_mul_two_pi_sub]
  rw [h0, hMcos, htail]; ring

private noncomputable def chebyshevInterpPoly (M : ℕ) (c : Fin (M + 1)) : ℝ[X] :=
  let ε : ℝ := if c.1 = 0 ∨ c.1 = M then 2 else 1
  (((M : ℝ) * ε)⁻¹ •
    (Polynomial.Chebyshev.T ℝ 0 + ((-1 : ℝ) ^ c.1) • Polynomial.Chebyshev.T ℝ M +
      ∑ k ∈ Finset.Ico 1 M,
        (2 * Real.cos (Real.pi * (k : ℝ) * (c : ℝ) / M)) •
          Polynomial.Chebyshev.T ℝ k)).comp
    (Polynomial.C (1 : ℝ) - Polynomial.C 2 * Polynomial.X)

private lemma chebyshevInterpPoly_eval_node {M : ℕ} (hM : 1 ≤ M) (c d : Fin (M + 1)) :
    (chebyshevInterpPoly M c).eval (chebyshevLobattoNode M d) = if d = c then 1 else 0 := by
  have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < M).ne'
  let ε : Fin (M + 1) → ℝ := fun x ↦ if x.1 = 0 ∨ x.1 = M then 2 else 1
  have harg : (Polynomial.C (1 : ℝ) - Polynomial.C 2 * Polynomial.X).eval
      (chebyshevLobattoNode M d) = Real.cos (Real.pi * (d : ℝ) / M) := by
    simp [chebyshevLobattoNode_def]; ring
  dsimp only [chebyshevInterpPoly]
  rw [Polynomial.eval_comp, harg]
  simp only [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_finsetSum,
    smul_eq_mul, Polynomial.Chebyshev.T_real_cos]
  have hTM : ((M : ℤ) : ℝ) * (Real.pi * (d : ℝ) / M) = (d : ℝ) * Real.pi := by
    push_cast; field_simp [hM0]
  rw [show ((0 : ℤ) : ℝ) * (Real.pi * (d : ℝ) / M) = 0 by ring, Real.cos_zero, hTM,
    Real.cos_nat_mul_pi]
  have hpow_cd : (-1 : ℝ) ^ c.1 * (-1 : ℝ) ^ d.1 = (-1 : ℝ) ^ ((c : ℤ) + (d : ℤ)) := by
    rw [← zpow_natCast (-1 : ℝ) c.1, ← zpow_natCast (-1 : ℝ) d.1,
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  have hpow_neg : (-1 : ℝ) ^ ((c : ℤ) + (d : ℤ)) = (-1 : ℝ) ^ ((c : ℤ) - (d : ℤ)) := by
    rw [show ((c : ℤ) + (d : ℤ)) = ((c : ℤ) - (d : ℤ)) + 2 * (d : ℤ) by omega,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul, zpow_two]; norm_num
  have hprod_cos :
      2 * ∑ k ∈ Finset.Ico 1 M, Real.cos (Real.pi * (k : ℝ) * (c : ℝ) / M) *
          Real.cos ((k : ℤ) * (Real.pi * (d : ℝ) / M)) =
        ∑ k ∈ Finset.Ico 1 M, Real.cos (Real.pi * (k : ℝ) * ((c + d : ℤ) : ℝ) / M) +
        ∑ k ∈ Finset.Ico 1 M, Real.cos (Real.pi * (k : ℝ) * ((c - d : ℤ) : ℝ) / M) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2cos := Real.two_mul_cos_mul_cos (Real.pi * (k : ℝ) * (c : ℝ) / M)
      ((k : ℤ) * (Real.pi * (d : ℝ) / M))
    rw [← mul_assoc, h2cos, add_comm]; congr 1 <;> congr 1 <;> push_cast <;> ring
  have hcomb :
      1 + (-1 : ℝ) ^ c.1 * (-1 : ℝ) ^ d.1 +
          ∑ k ∈ Finset.Ico 1 M,
            2 * Real.cos (Real.pi * (k : ℝ) * (c : ℝ) / M) *
              Real.cos ((k : ℤ) * (Real.pi * (d : ℝ) / M)) =
        ((1 + (-1 : ℝ) ^ ((c : ℤ) + (d : ℤ)) +
            2 * ∑ k ∈ Finset.Ico 1 M,
              Real.cos (Real.pi * (k : ℝ) * (((c : ℤ) + (d : ℤ) : ℤ) : ℝ) / M)) +
          (1 + (-1 : ℝ) ^ ((c : ℤ) - (d : ℤ)) +
            2 * ∑ k ∈ Finset.Ico 1 M,
              Real.cos (Real.pi * (k : ℝ) * (((c : ℤ) - (d : ℤ) : ℤ) : ℝ) / M))) / 2 := by
    rw [show ∑ k ∈ Finset.Ico 1 M, 2 * Real.cos (Real.pi * (k : ℝ) * (c : ℝ) / M) *
        Real.cos ((k : ℤ) * (Real.pi * (d : ℝ) / M)) =
        2 * ∑ k ∈ Finset.Ico 1 M, Real.cos (Real.pi * (k : ℝ) * (c : ℝ) / M) *
        Real.cos ((k : ℤ) * (Real.pi * (d : ℝ) / M)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc 2 _ _]
    rw [hprod_cos, hpow_cd]
    conv_lhs => rw [show (1 : ℝ) + (-1 : ℝ) ^ ((c : ℤ) + (d : ℤ)) =
      ((1 + (-1 : ℝ) ^ ((c : ℤ) + (d : ℤ))) +
        (1 + (-1 : ℝ) ^ ((c : ℤ) - (d : ℤ)))) / 2 by rw [hpow_neg]; ring]
    ring
  rw [hcomb, sum_Ico_cos_symm M hM ((c : ℤ) + (d : ℤ)),
    sum_Ico_cos_symm M hM ((c : ℤ) - (d : ℤ)),
    sum_range_two_mul_cos M hM ((c : ℤ) + (d : ℤ)),
    sum_range_two_mul_cos M hM ((c : ℤ) - (d : ℤ))]
  by_cases hdc : d = c
  · subst hdc
    have hdvd_sub : (2 * (M : ℤ)) ∣ ((d : ℤ) - (d : ℤ)) := by simp
    have hdvd_add_iff : (2 * (M : ℤ)) ∣ ((d : ℤ) + (d : ℤ)) ↔ d.1 = 0 ∨ d.1 = M := by
      constructor
      · rintro ⟨t, ht⟩
        have hd_le : d.1 ≤ M := Nat.lt_succ_iff.mp d.isLt
        have ht0 : 0 ≤ t := by nlinarith
        have ht1 : t ≤ 1 := by nlinarith
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> omega
      · rintro (h0 | hM')
        · exact ⟨0, by omega⟩
        · exact ⟨1, by omega⟩
    by_cases hbd : d.1 = 0 ∨ d.1 = M
    · have hdvd_add := hdvd_add_iff.mpr hbd
      have hεd : ε d = 2 := by dsimp [ε]; simp only [hbd, ↓reduceIte]
      change ((M : ℝ) * ε d)⁻¹ * _ = _; simp only [hdvd_add, hdvd_sub, ↓reduceIte, hεd]
      field_simp [hM0]; norm_num
    · have hndvd_add : ¬ (2 * (M : ℤ)) ∣ ((d : ℤ) + (d : ℤ)) := fun h ↦ hbd (hdvd_add_iff.mp h)
      have hεd : ε d = 1 := by dsimp [ε]; simp only [hbd, ↓reduceIte]
      change ((M : ℝ) * ε d)⁻¹ * _ = _; simp only [hndvd_add, hdvd_sub, ↓reduceIte, hεd]
      field_simp [hM0]; ring
  · have hc_le : (c : ℤ) ≤ M := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp c.isLt)
    have hd_le : (d : ℤ) ≤ M := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp d.isLt)
    have hcd_ne : (c : ℤ) ≠ d := fun h ↦ hdc (Fin.ext (Int.ofNat.inj h).symm)
    have hndvd_add : ¬ (2 * (M : ℤ)) ∣ ((c : ℤ) + (d : ℤ)) := by
      rintro ⟨t, ht⟩
      rcases le_or_gt t 0 with ht0 | ht1
      · have : (c : ℤ) + d ≤ 0 := by nlinarith
        omega
      · have : 2 * (M : ℤ) ≤ c + d := by nlinarith
        omega
    have hndvd_sub : ¬ (2 * (M : ℤ)) ∣ ((c : ℤ) - (d : ℤ)) := by
      rintro ⟨t, ht⟩
      rcases lt_trichotomy t 0 with ht0 | rfl | ht1 <;>
        [nlinarith; exact hcd_ne (by linarith); nlinarith]
    simp [hdc, hndvd_add, hndvd_sub]

private lemma chebyshevLagrangeBasis_eq_chebyshevInterpPoly {M : ℕ} (hM : 1 ≤ M)
    (c : Fin (M + 1)) : chebyshevLagrangeBasis M c = chebyshevInterpPoly M c := by
  have hp_deg : (chebyshevInterpPoly M c).degree < (Finset.univ : Finset (Fin (M + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
    have hq_deg :
        (((M : ℝ) * (if c.1 = 0 ∨ c.1 = M then (2 : ℝ) else 1))⁻¹ •
          (Polynomial.Chebyshev.T ℝ 0 + ((-1 : ℝ) ^ c.1) • Polynomial.Chebyshev.T ℝ M +
            ∑ k ∈ Finset.Ico 1 M,
              (2 * Real.cos (Real.pi * (k : ℝ) * (c : ℝ) / M)) •
                Polynomial.Chebyshev.T ℝ k)).natDegree ≤ M := by
      refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le
          (by rw [Polynomial.Chebyshev.natDegree_T]; simp)
          ((Polynomial.natDegree_smul_le _ _).trans
            (by rw [Polynomial.Chebyshev.natDegree_T]; simp)))) ?_))
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le M, fun k hk ↦ (Polynomial.natDegree_smul_le _ _).trans ?_⟩
      rw [Polynomial.Chebyshev.natDegree_T]
      exact (Finset.mem_Ico.mp hk).2.le
    have hlin : (Polynomial.C (1 : ℝ) - Polynomial.C 2 * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact Nat.lt_succ_of_le
      ((Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)).trans
        (by simpa using hq_deg))
  have hinterp := (Lagrange.eq_interpolate (chebyshevLobattoNode_injective M).injOn hp_deg).symm
  have hbasis_interp :
      Lagrange.interpolate Finset.univ (chebyshevLobattoNode M)
        (fun d ↦ (chebyshevInterpPoly M c).eval (chebyshevLobattoNode M d)) =
        Lagrange.basis Finset.univ (chebyshevLobattoNode M) c := by
    simp_rw [chebyshevInterpPoly_eval_node hM c, Lagrange.interpolate_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    simp only [↓reduceIte, Polynomial.C_1, one_mul]
    rw [Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1], add_zero]
  rw [chebyshevLagrangeBasis_def, ← hbasis_interp]
  exact hinterp

private lemma lebesgueSum_chebyshevLobattoNode_le {M : ℕ} (hM : 1 ≤ M) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Lagrange.lebesgueSum (chebyshevLobattoNode M) s ≤ 2 * ((M : ℝ) + 1) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM0 : (M : ℝ) ≠ 0 := hMpos.ne'
  let ε : Fin (M + 1) → ℝ := fun c ↦ if c.1 = 0 ∨ c.1 = M then 2 else 1
  have hε_ge : ∀ c, 1 ≤ ε c := fun c ↦ by dsimp [ε]; split_ifs <;> norm_num
  have hterm_le : ∀ c : Fin (M + 1), |(chebyshevLagrangeBasis M c).eval s| ≤ 2 := by
    intro c
    rw [chebyshevLagrangeBasis_eq_chebyshevInterpPoly hM c]
    dsimp only [chebyshevInterpPoly]
    rw [Polynomial.eval_comp]
    have hx : |(Polynomial.C (1 : ℝ) - Polynomial.C 2 * Polynomial.X).eval s| ≤ 1 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    simp only [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_finsetSum, smul_eq_mul,
      abs_mul]
    have hinv : |((M : ℝ) * ε c)⁻¹| ≤ (M : ℝ)⁻¹ := by
      have hpos : 0 < (M : ℝ) * ε c := mul_pos hMpos (by linarith [hε_ge c])
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact inv_anti₀ hMpos (le_mul_of_one_le_right hMpos.le (hε_ge c))
    set x : ℝ := (Polynomial.C (1 : ℝ) - Polynomial.C 2 * Polynomial.X).eval s
    set A : ℝ := (Polynomial.Chebyshev.T ℝ 0).eval x +
      (-1 : ℝ) ^ c.1 * (Polynomial.Chebyshev.T ℝ M).eval x
    set B : ℝ := ∑ k ∈ Finset.Ico 1 M,
      2 * Real.cos (Real.pi * (k : ℝ) * (c : ℝ) / M) * (Polynomial.Chebyshev.T ℝ k).eval x
    have hsum_abs : |A + B| ≤ 2 * (M : ℝ) := by
      have hT0 := Polynomial.Chebyshev.abs_eval_T_real_le_one 0 hx
      have hTM := Polynomial.Chebyshev.abs_eval_T_real_le_one M hx
      have hTk : ∀ k ∈ Finset.Ico 1 M,
          |2 * Real.cos (Real.pi * (k : ℝ) * (c : ℝ) / M) *
            (Polynomial.Chebyshev.T ℝ k).eval x| ≤ 2 := fun k _ ↦ by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |Real.cos _| * |(Polynomial.Chebyshev.T ℝ k).eval x|
            ≤ 2 * 1 * 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Polynomial.Chebyshev.abs_eval_T_real_le_one k hx
          _ = 2 := by norm_num
      calc |A + B|
          ≤ |A| + |B| := abs_add_le _ _
        _ ≤ (|(Polynomial.Chebyshev.T ℝ 0).eval x| +
              |(-1 : ℝ) ^ c.1 * (Polynomial.Chebyshev.T ℝ M).eval x|) +
              ∑ k ∈ Finset.Ico 1 M, |2 * Real.cos (Real.pi * (k : ℝ) * (c : ℝ) / M) *
                (Polynomial.Chebyshev.T ℝ k).eval x| :=
            add_le_add (abs_add_le _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (1 + 1) + ∑ _k ∈ Finset.Ico 1 M, (2 : ℝ) := by
            gcongr
            · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hTM
            · exact hTk _ ‹_›
        _ = 2 + ((M - 1 : ℕ) : ℝ) * 2 := by simp [Nat.card_Ico]; ring
        _ = 2 * (M : ℝ) := by rw [Nat.cast_sub hM, Nat.cast_one]; ring
    calc |((M : ℝ) * ε c)⁻¹| * |A + B|
        ≤ (M : ℝ)⁻¹ * (2 * (M : ℝ)) :=
          mul_le_mul hinv hsum_abs (abs_nonneg _) (inv_nonneg.mpr hMpos.le)
      _ = 2 := by field_simp [hM0]
  rw [Lagrange.lebesgueSum_apply]
  calc ∑ c : Fin (M + 1), |(Lagrange.basis Finset.univ (chebyshevLobattoNode M) c).eval s|
      = ∑ c : Fin (M + 1), |(chebyshevLagrangeBasis M c).eval s| := rfl
    _ ≤ ∑ _c : Fin (M + 1), (2 : ℝ) := Finset.sum_le_sum fun c _ ↦ hterm_le c
    _ = 2 * ((M : ℝ) + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; ring

private lemma qttDftExact_exp_form (m iHat i r : ℕ) (hr : r ≤ m) :
    ∃ (c : ℂ) (ω : ℝ), ‖c‖ = 1 ∧ 0 ≤ ω ∧ ω ≤ 2 * Real.pi ∧
      ∀ t : ℝ, qttDftExact m iHat i r t = c * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
  induction r with
  | zero =>
      let b0 := dyadicBit (m + 1) iHat (Fin.last m)
      let a0 := dyadicBit (m + 1) i 0
      refine ⟨Complex.exp (-Real.pi * Complex.I * (b0 : ℂ) * (a0 : ℂ)),
        Real.pi * (b0 : ℝ), ?_, ?_, ?_, fun t ↦ ?_⟩
      · rw [show -Real.pi * Complex.I * (b0 : ℂ) * (a0 : ℂ) =
            ((-(Real.pi * (b0 : ℝ) * (a0 : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      · positivity
      · have hb : b0 = 0 ∨ b0 = 1 := dyadicBit_eq_zero_or_one (m + 1) iHat (Fin.last m)
        rcases hb with h0 | h0
        · rw [h0]; norm_num; positivity
        · rw [h0]; norm_num; linarith [Real.pi_pos]
      · rw [qttDftExact, ← Complex.exp_add]; congr 1; push_cast; ring
  | succ r ih =>
      obtain ⟨c, ω, hc, hω0, hω2, hform⟩ := ih (Nat.le_of_succ_le hr)
      let idx : Fin (m + 1) := ⟨r + 1, Nat.lt_succ_of_le hr⟩
      let a := dyadicBit (m + 1) i idx
      let b := dyadicBit (m + 1) iHat idx.rev
      have hidx : (⟨min (r + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) = idx := by
        ext; simp [idx, min_eq_left hr]
      let c' : ℂ := c * Complex.exp (-Complex.I * (ω : ℂ) * ((a : ℂ) / 2)) *
        Complex.exp (-Real.pi * Complex.I * (b : ℂ) * (a : ℂ))
      let ω' : ℝ := ω / 2 + Real.pi * (b : ℝ)
      refine ⟨c', ω', ?_, by positivity, ?_, fun t ↦ ?_⟩
      · rw [norm_mul, norm_mul, hc, one_mul,
          show -Complex.I * (ω : ℂ) * ((a : ℂ) / 2) =
            ((-(ω * (a : ℝ) / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          show -Real.pi * Complex.I * (b : ℂ) * (a : ℂ) =
            ((-(Real.pi * (b : ℝ) * (a : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]
      · have hb : b = 0 ∨ b = 1 := dyadicBit_eq_zero_or_one (m + 1) iHat idx.rev
        rcases hb with h0 | h0 <;> simp [ω', h0] <;> linarith
      · rw [qttDftExact, hidx, hform]
        dsimp only [c', ω']
        simp only [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring

private lemma qttDftExact_eval_dyadicFrac (m iHat i : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ m),
      qttDftExact m iHat i r (dyadicFrac (m + 1) i ⟨r, Nat.lt_succ_of_le hr⟩) =
        ∏ ℓ : Fin (r + 1),
          Complex.exp (-Real.pi * Complex.I *
            (dyadicBit (m + 1) iHat (⟨ℓ.1, by omega⟩ : Fin (m + 1)).rev : ℂ) *
            ((dyadicBit (m + 1) i ⟨ℓ.1, by omega⟩ : ℂ) +
              (dyadicFrac (m + 1) i ⟨ℓ.1, by omega⟩ : ℂ))) := by
  intro r
  induction r with
  | zero =>
      intro hr
      rw [qttDftExact, Fin.prod_univ_one]
      have h0rev : (0 : Fin (m + 1)).rev = Fin.last m := by ext; simp
      rw [← h0rev]; rfl
  | succ r ih =>
      intro hr
      have hr' : r ≤ m := Nat.le_of_succ_le hr
      have hidx : (⟨min (r + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) =
          ⟨r + 1, Nat.lt_succ_of_le hr⟩ := by ext; simp [min_eq_left hr]
      have hfrac := dyadicFrac_castSucc (m := m) i ⟨r, hr⟩
      have hj_cast : (⟨r, hr⟩ : Fin m).castSucc = ⟨r, Nat.lt_succ_of_le hr'⟩ := rfl
      have hj_succ : (⟨r, hr⟩ : Fin m).succ = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := rfl
      rw [qttDftExact, hidx, ← hj_succ, ← hfrac, hj_cast, ih hr']
      conv_rhs => rw [Fin.prod_univ_castSucc]
      rfl

private lemma iteratedDeriv_complex_exp_linear (c : ℂ) (ω : ℝ) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ c * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) s =
      c * (-Complex.I * (ω : ℂ)) ^ k * Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun t : ℝ ↦ c * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) =
          fun t : ℝ ↦ c * (-Complex.I * (ω : ℂ)) ^ k *
            Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := funext ih
      rw [hfun]
      have hderiv :
          HasDerivAt (fun t : ℝ ↦ c * (-Complex.I * (ω : ℂ)) ^ k *
              Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)))
            (c * (-Complex.I * (ω : ℂ)) ^ k *
              ((-Complex.I * (ω : ℂ)) * Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)))) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (ω : ℂ) * (t : ℂ))
            (-Complex.I * (ω : ℂ) * 1) s :=
          (Complex.ofRealCLM.hasDerivAt).const_mul (-Complex.I * (ω : ℂ))
        have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)))
            ((-Complex.I * (ω : ℂ)) * Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) s :=
          ((Complex.hasDerivAt_exp _).scomp s h1).congr_deriv (by ring)
        exact h2.const_mul (c * (-Complex.I * (ω : ℂ)) ^ k)
      rw [hderiv.deriv, pow_succ]; ring

private lemma qttDftEval_sub_exact_le {m M : ℕ} (hM : 1 ≤ M) (iHat i : ℕ) :
    ∀ (r : ℕ), r ≤ m → ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ‖qttDftEval m M iHat i r t - qttDftExact m iHat i r t‖ ≤
        ∑ j ∈ Finset.range r,
          (2 * ((M : ℝ) + 1)) ^ j * ((2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ)) := by
  intro r
  induction r with
  | zero => intro _ t _; simp [qttDftEval, qttDftExact]
  | succ r ih =>
      intro hr t ht
      have hr' : r ≤ m := Nat.le_of_succ_le hr
      let idx : Fin (m + 1) := ⟨r + 1, Nat.lt_succ_of_le hr⟩
      have hidx : (⟨min (r + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) = idx := by
        ext; simp [idx, min_eq_left hr]
      let s : ℝ := ((dyadicBit (m + 1) i idx : ℝ) + t) / 2
      have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
        rcases dyadicBit_eq_zero_or_one (m + 1) i idx with h0 | h1
        · simp only [s, h0, Nat.cast_zero, zero_add, Set.mem_Icc]
          constructor <;> linarith [ht.1, ht.2]
        · simp only [s, h1, Nat.cast_one, Set.mem_Icc]
          constructor <;> linarith [ht.1, ht.2]
      let φ : ℂ := Complex.exp (-Real.pi * Complex.I * (dyadicBit (m + 1) iHat idx.rev : ℂ) *
        ((dyadicBit (m + 1) i idx : ℂ) + (t : ℂ)))
      have hφ_norm : ‖φ‖ = 1 := by
        rw [show φ = Complex.exp
            (((-(Real.pi * (dyadicBit (m + 1) iHat idx.rev : ℝ) *
              ((dyadicBit (m + 1) i idx : ℝ) + t)) : ℝ) : ℂ) * Complex.I) by
          dsimp [φ]; congr 1; push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hdiff_eq : qttDftEval m M iHat i (r + 1) t - qttDftExact m iHat i (r + 1) t =
          (Lagrange.nodalReconstruct (chebyshevLobattoNode M)
            (fun c ↦ qttDftEval m M iHat i r (chebyshevLobattoNode M c)) s -
            qttDftExact m iHat i r s) * φ := by
        rw [qttDftEval, qttDftExact, hidx, ← sub_mul]
        congr 1
      rw [hdiff_eq, norm_mul, hφ_norm, mul_one]
      let diffVec : Fin (M + 1) → ℂ := fun c ↦
        qttDftEval m M iHat i r (chebyshevLobattoNode M c) -
          qttDftExact m iHat i r (chebyshevLobattoNode M c)
      let exactVec : Fin (M + 1) → ℂ := fun c ↦
        qttDftExact m iHat i r (chebyshevLobattoNode M c)
      have hsplit : Lagrange.nodalReconstruct (chebyshevLobattoNode M)
            (fun c ↦ qttDftEval m M iHat i r (chebyshevLobattoNode M c)) s -
            qttDftExact m iHat i r s =
          Lagrange.nodalReconstruct (chebyshevLobattoNode M) diffVec s +
            (Lagrange.nodalReconstruct (chebyshevLobattoNode M) exactVec s -
              qttDftExact m iHat i r s) := by
        simp only [Lagrange.nodalReconstruct_apply, diffVec, exactVec, smul_sub,
          Finset.sum_sub_distrib]
        abel
      have htri : ‖Lagrange.nodalReconstruct (chebyshevLobattoNode M)
            (fun c ↦ qttDftEval m M iHat i r (chebyshevLobattoNode M c)) s -
            qttDftExact m iHat i r s‖ ≤
          ‖Lagrange.nodalReconstruct (chebyshevLobattoNode M) diffVec s‖ +
            ‖Lagrange.nodalReconstruct (chebyshevLobattoNode M) exactVec s -
              qttDftExact m iHat i r s‖ := by
        rw [hsplit]; exact norm_add_le _ _
      have hstab : ‖Lagrange.nodalReconstruct (chebyshevLobattoNode M) diffVec s‖ ≤
          2 * ((M : ℝ) + 1) * ∑ j ∈ Finset.range r,
            (2 * ((M : ℝ) + 1)) ^ j * ((2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ)) := by
        have hvec : ‖diffVec‖ ≤ ∑ j ∈ Finset.range r,
            (2 * ((M : ℝ) + 1)) ^ j * ((2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ)) := by
          rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
          exact fun c ↦ ih hr' (chebyshevLobattoNode M c) (chebyshevLobattoNode_mem_Icc M c)
        calc ‖Lagrange.nodalReconstruct (chebyshevLobattoNode M) diffVec s‖
            ≤ Lagrange.lebesgueSum (chebyshevLobattoNode M) s * ‖diffVec‖ :=
              Lagrange.norm_nodalReconstruct_le (chebyshevLobattoNode M) diffVec s
          _ ≤ (2 * ((M : ℝ) + 1)) * ∑ j ∈ Finset.range r,
                (2 * ((M : ℝ) + 1)) ^ j * ((2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ)) :=
              mul_le_mul (lebesgueSum_chebyshevLobattoNode_le hM hs) hvec (norm_nonneg _)
                (by positivity)
      obtain ⟨c₀, ω, hc₀, hω0, hω2, hform⟩ := qttDftExact_exp_form m iHat i r hr'
      have hf_cd : ContDiff ℝ ⊤ (fun t : ℝ ↦ qttDftExact m iHat i r t) := by
        rw [show (fun t : ℝ ↦ qttDftExact m iHat i r t) =
            fun t : ℝ ↦ c₀ * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) from funext hform]
        exact contDiff_const.mul ((Complex.contDiff_exp.comp
          (contDiff_const.mul Complex.ofRealCLM.contDiff)))
      have hB : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedDerivWithin (M + 1) (fun t : ℝ ↦ qttDftExact m iHat i r t)
            (Set.Icc 0 1) u‖ ≤ (2 * Real.pi) ^ (M + 1) := by
        intro u hu
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
          (hf_cd.contDiffAt.of_le le_top) hu,
          show (fun t : ℝ ↦ qttDftExact m iHat i r t) =
            fun t : ℝ ↦ c₀ * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) from funext hform,
          iteratedDeriv_complex_exp_linear, norm_mul, norm_mul, norm_pow, norm_mul, norm_neg,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hω0, hc₀, one_mul,
          show Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)) =
            Complex.exp (((-(ω * u) : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact pow_le_pow_left₀ hω0 hω2 _
      have hrem := Lagrange.norm_sub_nodalReconstruct_le_pow (M := M) (a := 0) (b := 1)
        (B := (2 * Real.pi) ^ (M + 1)) (by norm_num) (chebyshevLobattoNode_injective M)
        (chebyshevLobattoNode_mem_Icc M) (hf_cd.of_le le_top).contDiffOn hB hs
      rw [sub_zero, one_pow, mul_one] at hrem
      have hrem' : ‖Lagrange.nodalReconstruct (chebyshevLobattoNode M) exactVec s -
          qttDftExact m iHat i r s‖ ≤ (2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ) := by
        simpa [norm_sub_rev, exactVec] using hrem
      calc ‖Lagrange.nodalReconstruct (chebyshevLobattoNode M)
              (fun c ↦ qttDftEval m M iHat i r (chebyshevLobattoNode M c)) s -
              qttDftExact m iHat i r s‖
          ≤ ‖Lagrange.nodalReconstruct (chebyshevLobattoNode M) diffVec s‖ +
              ‖Lagrange.nodalReconstruct (chebyshevLobattoNode M) exactVec s -
                qttDftExact m iHat i r s‖ := htri
        _ ≤ 2 * ((M : ℝ) + 1) * ∑ j ∈ Finset.range r,
              (2 * ((M : ℝ) + 1)) ^ j * ((2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ)) +
            (2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ) := add_le_add hstab hrem'
        _ = ∑ j ∈ Finset.range (r + 1),
              (2 * ((M : ℝ) + 1)) ^ j * ((2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ)) := by
            rw [Finset.sum_range_succ', Finset.mul_sum]
            simp only [pow_zero, one_mul, pow_succ']
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma tendsto_pow_mul_pow_div_factorial (j : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    Filter.Tendsto (fun n : ℕ ↦ (2 * (n : ℝ)) ^ j * (C ^ n / (n.factorial : ℝ)))
      Filter.atTop (nhds 0) := by
  have hbound : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ m : ℕ, N₀ ≤ m →
      (2 * (m : ℝ)) ^ j * (C ^ m / (m.factorial : ℝ)) ≤
        ((2 * (N₀ : ℝ)) ^ j * (C ^ N₀ / (N₀.factorial : ℝ))) * (1 / 2 : ℝ) ^ (m - N₀) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (2 ^ (j + 1) * C))
    have hN₀1 : 1 ≤ N₀ := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN₀).le
    refine ⟨N₀, hN₀1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep :
            (2 * ((N₀ + k + 1 : ℕ) : ℝ)) ^ j * (C ^ (N₀ + k + 1) / ((N₀ + k + 1).factorial : ℝ)) ≤
              (2 * ((N₀ + k : ℕ) : ℝ)) ^ j * (C ^ (N₀ + k) / ((N₀ + k).factorial : ℝ)) *
                (1 / 2 : ℝ) := by
          have hpow_ratio : (2 * ((N₀ + k + 1 : ℕ) : ℝ)) ^ j ≤
              2 ^ j * (2 * ((N₀ + k : ℕ) : ℝ)) ^ j := by
            rw [← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ j
            have : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀1
            push_cast; linarith
          have hN₀_gt : 2 ^ (j + 1) * C < ((N₀ + k + 1 : ℕ) : ℝ) := by
            have h1 := lt_of_le_of_lt (le_max_right _ _) hN₀
            push_cast; linarith
          have hhalf : 2 ^ j * C / ((N₀ + k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            rw [pow_succ'] at hN₀_gt; linarith
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          calc (2 * ((N₀ + k + 1 : ℕ) : ℝ)) ^ j *
                (C ^ (N₀ + k) * C / (((N₀ + k + 1 : ℕ) : ℝ) * ((N₀ + k).factorial : ℝ)))
              ≤ (2 ^ j * (2 * ((N₀ + k : ℕ) : ℝ)) ^ j) *
                  (C ^ (N₀ + k) * C / (((N₀ + k + 1 : ℕ) : ℝ) * ((N₀ + k).factorial : ℝ))) := by
                gcongr
            _ = (2 * ((N₀ + k : ℕ) : ℝ)) ^ j * (C ^ (N₀ + k) / ((N₀ + k).factorial : ℝ)) *
                  (2 ^ j * C / ((N₀ + k + 1 : ℕ) : ℝ)) := by ring
            _ ≤ (2 * ((N₀ + k : ℕ) : ℝ)) ^ j * (C ^ (N₀ + k) / ((N₀ + k).factorial : ℝ)) *
                  (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hhalf (by positivity)
        calc (2 * ((N₀ + (k + 1) : ℕ) : ℝ)) ^ j *
              (C ^ (N₀ + (k + 1)) / ((N₀ + (k + 1)).factorial : ℝ))
            = (2 * ((N₀ + k + 1 : ℕ) : ℝ)) ^ j *
                (C ^ (N₀ + k + 1) / ((N₀ + k + 1).factorial : ℝ)) := by ring_nf
          _ ≤ (2 * ((N₀ + k : ℕ) : ℝ)) ^ j * (C ^ (N₀ + k) / ((N₀ + k).factorial : ℝ)) *
                (1 / 2 : ℝ) := hstep
          _ ≤ ((2 * (N₀ : ℝ)) ^ j * (C ^ N₀ / (N₀.factorial : ℝ))) * (1 / 2 : ℝ) ^ k *
                (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)
          _ = ((2 * (N₀ : ℝ)) ^ j * (C ^ N₀ / (N₀.factorial : ℝ))) * (1 / 2 : ℝ) ^ (k + 1) := by
              rw [pow_succ]; ring
  obtain ⟨N₀, _, hN₀⟩ := hbound
  let A : ℝ := (2 * (N₀ : ℝ)) ^ j * (C ^ N₀ / (N₀.factorial : ℝ))
  have hgeo : Filter.Tendsto (fun m : ℕ ↦ A * (1 / 2 : ℝ) ^ (m - N₀)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ A * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds (A * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul A
    rw [mul_zero] at h0
    exact h0.comp (Filter.tendsto_sub_atTop_nat N₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeo
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.eventually_atTop.mpr ⟨N₀, fun m hm ↦ hN₀ m hm⟩)

/-- **Uniform convergence of the QTT-DFT approximation**: for every bit length `L ≥ 1` and
every pair `(iHat, i) : Fin (2 ^ L) × Fin (2 ^ L)`, the rank-`M` QTT-DFT entry converges to the
exact `2 ^ L`-point DFT entry as `M → ∞`. -/
theorem tendsto_qttDftApprox_dft {L : ℕ} (hL : 1 ≤ L) (iHat i : Fin (2 ^ L)) :
    Filter.Tendsto (fun M ↦ qttDftApprox L M iHat i) Filter.atTop
      (nhds (Complex.exp (-2 * Real.pi * Complex.I *
        ((i.1 : ℂ) * (iHat.1 : ℂ) / (2 : ℂ) ^ L)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have hexact : qttDftExact m iHat.1 i.1 m 0 =
      Complex.exp (-2 * Real.pi * Complex.I * ((i.1 : ℂ) * (iHat.1 : ℂ) / (2 : ℂ) ^ (m + 1))) := by
    have h0 := qttDftExact_eval_dyadicFrac m iHat.1 i.1 m le_rfl
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast, dyadicFrac_last] at h0
    rw [h0, dyadic_phase_factorization (m + 1) iHat.1 i.1]
  rw [← hexact, Metric.tendsto_atTop]
  have hsum_tend : Filter.Tendsto (fun M : ℕ ↦
      ∑ j ∈ Finset.range m,
        (2 * ((M : ℝ) + 1)) ^ j * ((2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ)))
      Filter.atTop (nhds 0) := by
    have hzero : (0 : ℝ) = ∑ _j ∈ Finset.range m, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum (Finset.range m) fun j _ ↦ ?_
    have hcomp : (fun M : ℕ ↦
        (2 * ((M : ℝ) + 1)) ^ j * ((2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ))) =
        (fun n : ℕ ↦ (2 * (n : ℝ)) ^ j * ((2 * Real.pi) ^ n / (n.factorial : ℝ))) ∘
          (fun M : ℕ ↦ M + 1) := by
      ext M; simp
    rw [hcomp]
    exact (tendsto_pow_mul_pow_div_factorial j (2 * Real.pi) (by positivity)).comp
      (Filter.tendsto_add_atTop_nat 1)
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hsum_tend) ε hε
  refine ⟨max 1 N₀, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left 1 N₀).trans hM
  have hMN : N₀ ≤ M := (le_max_right 1 N₀).trans hM
  rw [qttDftApprox_eq_qttDftEval, dist_eq_norm]
  have hle := qttDftEval_sub_exact_le hM1 iHat.1 i.1 m le_rfl 0
    (Set.left_mem_Icc.mpr zero_le_one)
  have hbound : ∑ j ∈ Finset.range m,
      (2 * ((M : ℝ) + 1)) ^ j * ((2 * Real.pi) ^ (M + 1) / ((M + 1).factorial : ℝ)) < ε := by
    have hdist := hN₀ M hMN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hdist
    exact hdist
  exact hle.trans_lt hbound

end QttDft

/-! ### Periodic Spectral Filters and 3D $\ell^2$-Contraction -/

section SpectralFilters

/-- Periodic wrapped frequency distance on `ZMod N` (`N ≠ 0`): `min k.val (N - k.val)`. -/
@[expose] def periodicFreqDist {N : ℕ} [NeZero N] (k : ZMod N) : ℕ :=
  match N, NeZero.ne N with
  | 0, h => absurd rfl h
  | n + 1, _ => min k.val (n + 1 - k.val)

/-- Definitional formula for `periodicFreqDist`. -/
theorem periodicFreqDist_def {N : ℕ} [NeZero N] (k : ZMod N) :
    periodicFreqDist k = min k.val (N - k.val) := by
  cases N <;> [exact absurd rfl (NeZero.ne 0); rfl]

/-- The periodic frequency distance vanishes at `0`. -/
@[simp, grind =]
theorem periodicFreqDist_zero (N : ℕ) [NeZero N] : periodicFreqDist (0 : ZMod N) = 0 := by
  simp [periodicFreqDist_def]

/-- Symmetry of `periodicFreqDist` under frequency negation (`N ≠ 0`). -/
theorem periodicFreqDist_neg {N : ℕ} [NeZero N] (k : ZMod N) :
    periodicFreqDist (-k) = periodicFreqDist k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hval : (-k).val = N - k.val := by simp [ZMod.neg_val, hk]
    rw [periodicFreqDist_def, periodicFreqDist_def, hval,
      Nat.sub_sub_self (ZMod.val_lt k).le, min_comm]

/-- Gaussian low-pass spectral filter on `ZMod N` (`N ≠ 0`) with normalized cutoff `kc`:
`exp(-2 * (periodicFreqDist k)^2 / (N^2 * kc^2))` for `0 < kc`, extended by `0` otherwise. -/
@[expose] noncomputable def gaussianFilter {N : ℕ} [NeZero N] (kc : ℝ) (k : ZMod N) : ℝ :=
  if 0 < kc then Real.exp (-2 * (periodicFreqDist k : ℝ) ^ 2 / ((N : ℝ) ^ 2 * kc ^ 2)) else 0

/-- Definitional formula for `gaussianFilter`. -/
theorem gaussianFilter_def {N : ℕ} [NeZero N] (kc : ℝ) (k : ZMod N) :
    gaussianFilter kc k =
      if 0 < kc then Real.exp (-2 * (periodicFreqDist k : ℝ) ^ 2 / ((N : ℝ) ^ 2 * kc ^ 2))
      else 0 := rfl

/-- Explicit exponential formula for `gaussianFilter` when `0 < kc`. -/
theorem gaussianFilter_eq_of_pos {N : ℕ} [NeZero N] {kc : ℝ} (hkc : 0 < kc) (k : ZMod N) :
    gaussianFilter kc k =
      Real.exp (-2 * (periodicFreqDist k : ℝ) ^ 2 / ((N : ℝ) ^ 2 * kc ^ 2)) := by
  simp [gaussianFilter_def, hkc]

/-- `gaussianFilter` is strictly positive whenever `0 < kc`. -/
theorem gaussianFilter_pos {N : ℕ} [NeZero N] {kc : ℝ} (hkc : 0 < kc) (k : ZMod N) :
    0 < gaussianFilter kc k := by
  rw [gaussianFilter_eq_of_pos hkc]; exact Real.exp_pos _

/-- `gaussianFilter` is non-negative everywhere. -/
theorem gaussianFilter_nonneg {N : ℕ} [NeZero N] (kc : ℝ) (k : ZMod N) :
    0 ≤ gaussianFilter kc k := by
  rw [gaussianFilter_def]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

/-- `gaussianFilter` is bounded above by `1` everywhere. -/
theorem gaussianFilter_le_one {N : ℕ} [NeZero N] (kc : ℝ) (k : ZMod N) :
    gaussianFilter kc k ≤ 1 := by
  rw [gaussianFilter_def]; split_ifs
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity)
  · norm_num

/-- Sigmoid low-pass spectral filter on `ZMod N` (`N ≠ 0`) with normalized cutoff `kc` and
transition width `t`: `(1 + exp((2 * periodicFreqDist k / N - kc) / t))⁻¹` for `0 < t`,
extended by `0` otherwise. -/
@[expose] noncomputable def sigmoidFilter {N : ℕ} [NeZero N] (kc t : ℝ) (k : ZMod N) : ℝ :=
  if 0 < t then (1 + Real.exp ((2 * (periodicFreqDist k : ℝ) / (N : ℝ) - kc) / t))⁻¹ else 0

/-- Definitional formula for `sigmoidFilter`. -/
theorem sigmoidFilter_def {N : ℕ} [NeZero N] (kc t : ℝ) (k : ZMod N) :
    sigmoidFilter kc t k =
      if 0 < t then (1 + Real.exp ((2 * (periodicFreqDist k : ℝ) / (N : ℝ) - kc) / t))⁻¹
      else 0 := rfl

/-- Explicit logistic formula for `sigmoidFilter` when `0 < t`. -/
theorem sigmoidFilter_eq_of_pos {N : ℕ} [NeZero N] (kc : ℝ) {t : ℝ} (ht : 0 < t) (k : ZMod N) :
    sigmoidFilter kc t k =
      (1 + Real.exp ((2 * (periodicFreqDist k : ℝ) / (N : ℝ) - kc) / t))⁻¹ := by
  simp [sigmoidFilter_def, ht]

/-- `sigmoidFilter` is strictly positive whenever `0 < t`. -/
theorem sigmoidFilter_pos {N : ℕ} [NeZero N] (kc : ℝ) {t : ℝ} (ht : 0 < t) (k : ZMod N) :
    0 < sigmoidFilter kc t k := by
  rw [sigmoidFilter_eq_of_pos kc ht]
  exact inv_pos.mpr (by linarith [Real.exp_pos ((2 * (periodicFreqDist k : ℝ) / (N : ℝ) - kc) / t)])

/-- `sigmoidFilter` is non-negative everywhere. -/
theorem sigmoidFilter_nonneg {N : ℕ} [NeZero N] (kc t : ℝ) (k : ZMod N) :
    0 ≤ sigmoidFilter kc t k := by
  rw [sigmoidFilter_def]; split_ifs
  · exact inv_nonneg.mpr
      (by linarith [Real.exp_pos ((2 * (periodicFreqDist k : ℝ) / (N : ℝ) - kc) / t)])
  · exact le_rfl

/-- `sigmoidFilter` is strictly less than `1` everywhere. -/
theorem sigmoidFilter_lt_one {N : ℕ} [NeZero N] (kc t : ℝ) (k : ZMod N) :
    sigmoidFilter kc t k < 1 := by
  rw [sigmoidFilter_def]; split_ifs
  · exact inv_lt_one_of_one_lt₀
      (by linarith [Real.exp_pos ((2 * (periodicFreqDist k : ℝ) / (N : ℝ) - kc) / t)])
  · norm_num

private def torus3Equiv (N : ℕ) : (ZMod N × ZMod N × ZMod N) ≃ (Fin 3 → ZMod N) :=
  ⟨fun x ↦ ![x.1, x.2.1, x.2.2], fun v ↦ (v 0, v 1, v 2),
    fun _ ↦ rfl, fun v ↦ by ext i; fin_cases i <;> rfl⟩

/-- Three-dimensional separable spectral filtering on `ZMod N × ZMod N × ZMod N → ℂ`:
forward 3D DFT (`ZMod.piDFT`), pointwise multiplication by `G₁(k₁) G₂(k₂) G₃(k₃)`, and inverse
3D DFT (`ZMod.piIDFT`). -/
@[expose] noncomputable def spectralFilter3D {N : ℕ} [NeZero N] (G₁ G₂ G₃ : ZMod N → ℂ)
    (T : (ZMod N × ZMod N × ZMod N) → ℂ) : (ZMod N × ZMod N × ZMod N) → ℂ := fun x ↦
  ZMod.piIDFT (fun m : Fin 3 → ZMod N ↦
    G₁ (m 0) * G₂ (m 1) * G₃ (m 2) * ZMod.piDFT (fun v ↦ T (v 0, v 1, v 2)) m) ![x.1, x.2.1, x.2.2]

/-- Definitional formula for `spectralFilter3D`. -/
theorem spectralFilter3D_def {N : ℕ} [NeZero N] (G₁ G₂ G₃ : ZMod N → ℂ)
    (T : (ZMod N × ZMod N × ZMod N) → ℂ) :
    spectralFilter3D G₁ G₂ G₃ T = fun x ↦ ZMod.piIDFT (fun m : Fin 3 → ZMod N ↦
      G₁ (m 0) * G₂ (m 1) * G₃ (m 2) * ZMod.piDFT (fun v ↦ T (v 0, v 1, v 2)) m)
      ![x.1, x.2.1, x.2.2] := rfl

/-- Applying unit spectral filters leaves every 3D tensor unchanged. -/
@[simp]
theorem spectralFilter3D_one {N : ℕ} [NeZero N] (T : (ZMod N × ZMod N × ZMod N) → ℂ) :
    spectralFilter3D (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T = T := by
  ext x; simp only [spectralFilter3D_def, one_mul]
  change ZMod.piIDFT (ZMod.piDFT (fun v ↦ T (v 0, v 1, v 2))) ![x.1, x.2.1, x.2.2] = T x
  rw [ZMod.piIDFT_piDFT]; rfl

/-- **3D spectral filter $\ell^2$-contraction**: if every 1D filter multiplier satisfies
`‖G₁ k‖ ≤ 1`, `‖G₂ k‖ ≤ 1`, and `‖G₃ k‖ ≤ 1` (in particular for `gaussianFilter` and
`sigmoidFilter`), then `spectralFilter3D G₁ G₂ G₃` is an $\ell^2$-contraction on
`ZMod N × ZMod N × ZMod N → ℂ`. -/
theorem sum_norm_sq_spectralFilter3D_le {N : ℕ} [NeZero N] (G₁ G₂ G₃ : ZMod N → ℂ)
    (hG₁ : ∀ k, ‖G₁ k‖ ≤ 1) (hG₂ : ∀ k, ‖G₂ k‖ ≤ 1) (hG₃ : ∀ k, ‖G₃ k‖ ≤ 1)
    (T : (ZMod N × ZMod N × ZMod N) → ℂ) :
    ∑ x : ZMod N × ZMod N × ZMod N, ‖spectralFilter3D G₁ G₂ G₃ T x‖ ^ 2 ≤
      ∑ x : ZMod N × ZMod N × ZMod N, ‖T x‖ ^ 2 := by
  let T' : EuclideanSpace ℂ (Fin 3 → ZMod N) := WithLp.toLp 2 (T ∘ (torus3Equiv N).symm)
  let S' : EuclideanSpace ℂ (Fin 3 → ZMod N) :=
    WithLp.toLp 2 (spectralFilter3D G₁ G₂ G₃ T ∘ (torus3Equiv N).symm)
  have hT' : (⇑T' : (Fin 3 → ZMod N) → ℂ) = fun v ↦ T (v 0, v 1, v 2) := rfl
  have hS'_dft : ZMod.piDFT (⇑S') = fun m : Fin 3 → ZMod N ↦
      G₁ (m 0) * G₂ (m 1) * G₃ (m 2) * ZMod.piDFT (⇑T') m := by
    have hcoe : (⇑S' : (Fin 3 → ZMod N) → ℂ) =
        ZMod.piIDFT (fun m ↦ G₁ (m 0) * G₂ (m 1) * G₃ (m 2) * ZMod.piDFT (⇑T') m) := by
      ext m; change spectralFilter3D G₁ G₂ G₃ T (m 0, m 1, m 2) = _
      have hm3 : ![m 0, m 1, m 2] = m := by ext i; fin_cases i <;> rfl
      rw [spectralFilter3D_def, hT']; dsimp only; rw [hm3]
    rw [hcoe, ZMod.piDFT_piIDFT]
  have hfreq_le :
      ∑ m : Fin 3 → ZMod N, ‖ZMod.piDFT (⇑S') m‖ ^ 2 ≤
        ∑ m : Fin 3 → ZMod N, ‖ZMod.piDFT (⇑T') m‖ ^ 2 := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [hS'_dft, norm_mul, norm_mul, norm_mul, mul_pow]
    have h12 : ‖G₁ (m 0)‖ * ‖G₂ (m 1)‖ ≤ 1 :=
      (mul_le_mul (hG₁ (m 0)) (hG₂ (m 1)) (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hm1 : ‖G₁ (m 0)‖ * ‖G₂ (m 1)‖ * ‖G₃ (m 2)‖ ≤ 1 :=
      (mul_le_mul h12 (hG₃ (m 2)) (norm_nonneg _) zero_le_one).trans (by norm_num)
    calc (‖G₁ (m 0)‖ * ‖G₂ (m 1)‖ * ‖G₃ (m 2)‖) ^ 2 * ‖ZMod.piDFT (⇑T') m‖ ^ 2
        ≤ 1 ^ 2 * ‖ZMod.piDFT (⇑T') m‖ ^ 2 := by gcongr
      _ = ‖ZMod.piDFT (⇑T') m‖ ^ 2 := by ring
  have hplanch_S := ZMod.sum_norm_piDFT_sq_eq S'
  have hplanch_T := ZMod.sum_norm_piDFT_sq_eq T'
  rw [Fintype.card_fin, EuclideanSpace.norm_sq_eq S'] at hplanch_S
  rw [Fintype.card_fin, EuclideanSpace.norm_sq_eq T'] at hplanch_T
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
  have hsum_pi : ∑ m : Fin 3 → ZMod N, ‖S' m‖ ^ 2 ≤ ∑ m : Fin 3 → ZMod N, ‖T' m‖ ^ 2 := by nlinarith
  have hS_eq : ∑ x : ZMod N × ZMod N × ZMod N, ‖spectralFilter3D G₁ G₂ G₃ T x‖ ^ 2 =
      ∑ m : Fin 3 → ZMod N, ‖S' m‖ ^ 2 := Fintype.sum_equiv (torus3Equiv N) _ _ fun x ↦ by simp [S']
  have hT_eq : ∑ x : ZMod N × ZMod N × ZMod N, ‖T x‖ ^ 2 =
      ∑ m : Fin 3 → ZMod N, ‖T' m‖ ^ 2 := Fintype.sum_equiv (torus3Equiv N) _ _ fun x ↦ by simp [T']
  rw [hS_eq, hT_eq]; exact hsum_pi

end SpectralFilters

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete Chebyshev–Lobatto node witness for `M = 2`: nodes `{0, 1/2, 1}` on `[0, 1]`. -/
private theorem chebyshevLobattoNode_two_witness :
    chebyshevLobattoNode 2 0 = 0 ∧
      chebyshevLobattoNode 2 1 = 1 / 2 ∧
      chebyshevLobattoNode 2 2 = 1 := by
  refine ⟨chebyshevLobattoNode_zero 2, ?_, chebyshevLobattoNode_last (by norm_num)⟩
  rw [chebyshevLobattoNode_def]; norm_num [Real.cos_pi_div_two]

/-- Concrete QTT-DFT witness for `L = 1, M = 1`: exact `2 × 2` Walsh–Hadamard DFT matrix. -/
private theorem qttDftApprox_one_witness :
    qttDftApprox 1 1 0 0 = 1 ∧ qttDftApprox 1 1 0 1 = 1 ∧
      qttDftApprox 1 1 1 0 = 1 ∧ qttDftApprox 1 1 1 1 = -1 := by
  refine ⟨by simp [qttDftApprox_one_eq_dft], by simp [qttDftApprox_one_eq_dft],
    by simp [qttDftApprox_one_eq_dft], ?_⟩
  rw [qttDftApprox_one_eq_dft]
  have h1 : ((1 : Fin (2 ^ 1)).1 : ℂ) = 1 := by simp
  rw [h1, show (-2 : ℂ) * Real.pi * Complex.I * (1 * 1 / 2) = -(Real.pi * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- Concrete `ZMod 4` Gaussian low-pass filter witness (`kc = 1`), exhibiting exact values,
frequency wrap symmetry `G(3) = G(1)`, and strict damping `G(1) < 1`. -/
private theorem gaussianFilter_four_witness :
    gaussianFilter (N := 4) 1 0 = 1 ∧ gaussianFilter (N := 4) 1 1 = Real.exp (-1 / 8) ∧
      gaussianFilter (N := 4) 1 2 = Real.exp (-1 / 2) ∧
      gaussianFilter (N := 4) 1 3 = gaussianFilter (N := 4) 1 1 ∧
      gaussianFilter (N := 4) 1 1 < 1 := by
  have h1 : periodicFreqDist (1 : ZMod 4) = 1 := rfl
  have h2 : periodicFreqDist (2 : ZMod 4) = 2 := rfl
  have h3 : periodicFreqDist (3 : ZMod 4) = 1 := rfl
  refine ⟨by simp [gaussianFilter_eq_of_pos zero_lt_one],
    by rw [gaussianFilter_eq_of_pos zero_lt_one, h1]; norm_num,
    by rw [gaussianFilter_eq_of_pos zero_lt_one, h2]; norm_num,
    by rw [gaussianFilter_eq_of_pos zero_lt_one, gaussianFilter_eq_of_pos zero_lt_one, h3, h1],
    by rw [gaussianFilter_eq_of_pos zero_lt_one, h1]; norm_num [Real.exp_lt_one_iff]⟩

/-- Concrete `ZMod 4` Sigmoid low-pass filter witness (`kc = 1/2, t = 1/10`), exhibiting exact
half-height `1/2` at `k = 1`, wrap symmetry `G(3) = G(1)`, and strict low-pass monotonicity
`G(2) < G(1) < G(0)`. -/
private theorem sigmoidFilter_four_witness :
    sigmoidFilter (N := 4) (1 / 2) (1 / 10) 1 = 1 / 2 ∧
      sigmoidFilter (N := 4) (1 / 2) (1 / 10) 3 = sigmoidFilter (N := 4) (1 / 2) (1 / 10) 1 ∧
      sigmoidFilter (N := 4) (1 / 2) (1 / 10) 2 < sigmoidFilter (N := 4) (1 / 2) (1 / 10) 1 ∧
      sigmoidFilter (N := 4) (1 / 2) (1 / 10) 1 < sigmoidFilter (N := 4) (1 / 2) (1 / 10) 0 := by
  have ht : (0 : ℝ) < 1 / 10 := by norm_num
  have h0 : periodicFreqDist (0 : ZMod 4) = 0 := rfl
  have h1 : periodicFreqDist (1 : ZMod 4) = 1 := rfl
  have h2 : periodicFreqDist (2 : ZMod 4) = 2 := rfl
  have h3 : periodicFreqDist (3 : ZMod 4) = 1 := rfl
  refine ⟨by rw [sigmoidFilter_eq_of_pos _ ht, h1]; norm_num,
    by rw [sigmoidFilter_eq_of_pos _ ht, sigmoidFilter_eq_of_pos _ ht, h3, h1], ?_, ?_⟩
  · rw [sigmoidFilter_eq_of_pos _ ht, sigmoidFilter_eq_of_pos _ ht, h2, h1]; norm_num
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by positivity) (by positivity)]
    linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 5)]
  · rw [sigmoidFilter_eq_of_pos _ ht, sigmoidFilter_eq_of_pos _ ht, h1, h0]; norm_num
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by positivity) (by positivity)]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-5 : ℝ) < 0)]

end Witnesses

end PaperLib.CombTensorNetwork
